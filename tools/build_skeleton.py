#!/usr/bin/env python3
"""Parse the source-of-truth Markdown into a normative skeleton.

The skeleton records article numbers, part and item counts, open-texture
keyword hits, and cross-references. It does not restate the statutory prose.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CORPUS = ROOT.parent / "source-of-truth"

ACTS = [
    ("254к-96-вр", "constitution", "Constitution"),
    ("435-15", "civil", "Civil"),
    ("1618-15", "civilProcedure", "CivilProcedure"),
    ("2341-14", "criminal", "Criminal"),
    ("4651-17", "criminalProcedure", "CriminalProcedure"),
    ("2747-15", "administrativeProcedure", "AdministrativeProcedure"),
    ("8073-10", "administrativeOffenses", "AdministrativeOffenses"),
    ("2947-14", "family", "Family"),
    ("322-08", "labor", "Labor"),
    ("2768-14", "land", "Land"),
    ("2755-17", "tax", "Tax"),
    ("4495-17", "customs", "Customs"),
    ("2456-17", "budget", "Budget"),
]
KNOWN_SLUGS = {slug for slug, _lean, _camel in ACTS}

# Longest phrase first so "кримінального процесуального" wins over "кримінального".
NAMED_ACTS = [
    ("кримінального процесуального кодексу", "4651-17"),
    ("цивільного процесуального кодексу", "1618-15"),
    ("кодексу адміністративного судочинства", "2747-15"),
    ("кодексу україни про адміністративні правопорушення", "8073-10"),
    ("кодексу про адміністративні правопорушення", "8073-10"),
    ("кодексу законів про працю", "322-08"),
    ("кримінального кодексу", "2341-14"),
    ("цивільного кодексу", "435-15"),
    ("сімейного кодексу", "2947-14"),
    ("земельного кодексу", "2768-14"),
    ("податкового кодексу", "2755-17"),
    ("митного кодексу", "4495-17"),
    ("бюджетного кодексу", "2456-17"),
    ("конституції україни", "254к-96-вр"),
    ("конституції", "254к-96-вр"),
]

TEXTURE_STEMS = (
    "розумн",
    "істотн",
    "добросовісн",
    "недобросовісн",
    "справедлив",
    "несправедлив",
    "груб",
    "винятков",
    "на власний розсуд",
    "за необхідності",
)

HEADING_RE = re.compile(r"^###### Стаття\s+(\d+(?:\s*-\s*\d+)*)\.?\s*(.*)$")
REF_RE = re.compile(
    r"(?i)статт(ями|ямі|ею|ях|ей|я|і|ю)\s+"
    r"(\d+(?:\s*-\s*\d+)*(?:\s*(?:,|і|та|й|або)\s*\d+(?:\s*-\s*\d+)*)*)"
)
PART_RE = re.compile(r"^(\d+)\\\.(?:\s|$)")
ITEM_RE = re.compile(r"^(\d+)\)(?:\s|$)")
LINK_RE = re.compile(r"\[([^\]]*)\]\(([^)]*)\)")
SAME_ACT_RE = re.compile(r"цього\s+кодексу|цієї\s+конституції|цього\s+закону")
AMENDMENT_RE = re.compile(
    r"згідно\s+із\s+законом.*|на\s+підставі\s+закону.*|в\s+редакції\s+закону.*",
    re.I,
)
# A constitutional-court note names the current article, then says that this
# article conforms to the Constitution. That is not a citation of a constitutional article.
REVIEW_RE = re.compile(
    r"(?:не\s+)?відповідає\s+конституції(?:\s+україни)?(?:\s*\([^)]*\))?|"
    r"є\s+не?конституційн\w*",
    re.I,
)
OTHER_ACT_RE = re.compile(r"закону|кодексу|конституції")
RANGE_LIMIT = 30


def parse_key(raw: str) -> tuple[int, ...]:
    parts = tuple(int(piece) for piece in re.split(r"\s*-\s*", raw))
    if not parts or any(part <= 0 for part in parts) or len(parts) > 3:
        raise ValueError(f"bad article key: {raw}")
    return parts


def code_of(key: tuple[int, ...]) -> int:
    a = key[0]
    b = key[1] if len(key) > 1 else 0
    c = key[2] if len(key) > 2 else 0
    if b >= 100 or c >= 100:
        raise ValueError(f"article key does not fit the code: {key}")
    return a * 10000 + b * 100 + c


def key_text(key: tuple[int, ...]) -> str:
    return "-".join(str(part) for part in key)


def strip_markdown(line: str) -> str:
    line = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", line)
    line = line.replace("\\", "")
    line = re.sub(r"^>\s?", "", line)
    return line


def plural_stem(stem: str) -> bool:
    return stem.lower() in {"ями", "ямі", "ях", "ей", "і"}


def atom_specs(sequence: str, plural: bool) -> list[tuple]:
    """Split a citation into keys and spans.

    Official labels use up to three segments (``96-10-1``). A longer hyphen
    chain is a range whose commas or dashes were flattened inside one link
    label: ``151-2-156-1`` runs from 151-2 through 156-1, ``301-1-303`` from
    301-1 through 303, and ``368-369-2`` from 368 through 369-2.
    """
    specs: list[tuple] = []
    for raw in re.split(r"\s*(?:,|і|та|й|або)\s*", sequence.strip()):
        if not raw:
            continue
        parts = [int(piece) for piece in re.split(r"\s*-\s*", raw)]
        if not parts or any(part <= 0 for part in parts):
            raise ValueError(f"bad article key: {raw}")
        if len(parts) == 1:
            specs.append(("key", (parts[0],)))
        elif len(parts) == 2:
            first, second = parts
            if first < second and (plural or second >= 100):
                specs.append(("span", (first,), (second,)))
            else:
                specs.append(("key", (first, second)))
        elif len(parts) == 3:
            first, second, third = parts
            if second < 100 and third > first:
                specs.append(("span", (first, second), (third,)))
            elif second >= first and third < 100:
                specs.append(("span", (first,), (second, third)))
            elif second < 100 and third < 100:
                specs.append(("key", (first, second, third)))
            else:
                raise ValueError(f"bad article key: {raw}")
        elif len(parts) == 4:
            specs.append(("span", (parts[0], parts[1]), (parts[2], parts[3])))
        else:
            raise ValueError(f"bad article key: {raw}")
    return specs


def expand_span(
    start: tuple[int, ...], end: tuple[int, ...], catalog: list[tuple[int, ...]]
) -> list[tuple[int, ...]]:
    """Articles whose full key sits between the endpoints, inclusive.

    Comparison is lexicographic on the whole key, so a start of ``(151, 2)``
    does not include ``(151,)``, and an end of ``(156, 1)`` does include
    ``(156,)`` because that article stands before ``156-1``.
    """
    found = [key for key in catalog if start <= key <= end]
    if found:
        return found
    if start == end:
        return [start]
    return [start, end]


def atoms_of(
    sequence: str, plural: bool, catalog: list[tuple[int, ...]] | None = None
) -> list[tuple[int, ...]]:
    keys: list[tuple[int, ...]] = []
    for spec in atom_specs(sequence, plural):
        if spec[0] == "key":
            keys.append(spec[1])
            continue
        start, end = spec[1], spec[2]
        if catalog is None:
            if len(start) == 1 and len(end) == 1 and 0 < end[0] - start[0] <= RANGE_LIMIT:
                keys.extend((number,) for number in range(start[0], end[0] + 1))
                continue
            raise ValueError(f"span needs a catalog: {start}..{end}")
        keys.extend(expand_span(start, end, catalog))
    return keys


def prepare_line(line: str) -> tuple[str, list[tuple[int, int, str]]]:
    """Plain text plus link-label spans, aligned with ``strip_markdown``."""
    line = re.sub(r"^>\s?", "", line)
    pieces: list[str] = []
    spans: list[tuple[int, int, str]] = []
    cursor = 0
    for match in LINK_RE.finditer(line):
        pieces.append(line[cursor : match.start()].replace("\\", ""))
        label = match.group(1).replace("\\", "")
        start = sum(len(piece) for piece in pieces)
        pieces.append(label)
        spans.append((start, start + len(label), match.group(2)))
        cursor = match.end()
    pieces.append(line[cursor:].replace("\\", ""))
    return "".join(pieces), spans


def href_covering(spans: list[tuple[int, int, str]], start: int) -> str | None:
    for span_start, span_end, href in spans:
        if span_start <= start < span_end:
            return href
    return None


def target_from_href(href: str) -> str | None:
    """Corpus slug for a Rada link, ``""`` for an in-page anchor, else None.

    An empty string means the link does not name an act; the surrounding
    words decide. None means the citation leaves this corpus.
    """
    if href.startswith("#"):
        return ""
    match = re.search(r"laws/show/([^#)\s]+)", href)
    if not match:
        return None
    slug = unquote(match.group(1)).replace("/", "-")
    if slug in KNOWN_SLUGS:
        return slug
    return None


def classify_target(window: str, current: str) -> str | None:
    cleaned = REVIEW_RE.sub("", AMENDMENT_RE.sub("", window.lower()))
    if SAME_ACT_RE.search(cleaned):
        return current
    for phrase, nreg in NAMED_ACTS:
        if phrase in cleaned:
            return nreg
    if OTHER_ACT_RE.search(cleaned):
        return None
    return current


def texture_hits(text: str) -> list[str]:
    folded = text.lower()
    return [stem for stem in TEXTURE_STEMS if stem in folded]


def article_blocks(lines: list[str]) -> list[dict]:
    headings: list[tuple[int, tuple[int, ...], str]] = []
    for index, line in enumerate(lines):
        match = HEADING_RE.match(line)
        if match:
            headings.append((index, parse_key(match.group(1)), match.group(2).strip()))
    articles = []
    for position, (index, key, title) in enumerate(headings):
        end = headings[position + 1][0] if position + 1 < len(headings) else len(lines)
        body = lines[index + 1 : end]
        parts = sum(1 for line in body if PART_RE.match(line))
        items = sum(1 for line in body if ITEM_RE.match(line))
        plain = "\n".join(strip_markdown(line) for line in body)
        hits = texture_hits(plain)
        articles.append(
            {
                "key": list(key),
                "code": code_of(key),
                "title": strip_markdown(title),
                "parts": parts,
                "items": items,
                "excluded": "виключено" in title.lower(),
                "texture": hits,
            }
        )
    return articles


def references_in(lines: list[str], current: str) -> list[dict]:
    index_by_line: dict[int, tuple[int, ...]] = {}
    current_key: tuple[int, ...] | None = None
    heading_lines = set()
    for index, line in enumerate(lines):
        match = HEADING_RE.match(line)
        if match:
            current_key = parse_key(match.group(1))
            heading_lines.add(index)
        index_by_line[index] = current_key if current_key is not None else ()
    found = []
    for index, line in enumerate(lines):
        if index in heading_lines or line.startswith("#"):
            continue
        plain, spans = prepare_line(line)
        for match in REF_RE.finditer(plain):
            window = plain[match.end() : match.end() + 80]
            href = href_covering(spans, match.start(2))
            linked = target_from_href(href) if href is not None else ""
            if linked == "":
                target_act = classify_target(window, current)
            else:
                target_act = linked
            source = list(index_by_line[index])
            for spec in atom_specs(match.group(2), plural_stem(match.group(1))):
                found.append(
                    {
                        "source": source,
                        "targetAct": target_act,
                        "spec": spec,
                    }
                )
    return found


def catalog_of(articles: list[dict]) -> list[tuple[int, ...]]:
    seen: list[tuple[int, ...]] = []
    known: set[tuple[int, ...]] = set()
    for article in articles:
        key = tuple(article["key"])
        if key not in known:
            seen.append(key)
            known.add(key)
    return seen


def expand_ref(ref: dict, catalogs: dict[str, list[tuple[int, ...]]]) -> list[dict]:
    source = ref["source"]
    target = ref["targetAct"]
    spec = ref["spec"]
    if spec[0] == "span" and target is None:
        return [
            {
                "source": source,
                "targetAct": None,
                "target": list(spec[1]),
                "code": None,
            }
        ]
    if spec[0] == "key":
        keys = [spec[1]]
    else:
        catalog = catalogs.get(target)
        if catalog is None:
            raise ValueError(f"unknown target act: {target}")
        keys = expand_span(spec[1], spec[2], catalog)
    return [
        {
            "source": source,
            "targetAct": target,
            "target": list(key),
            "code": code_of(key) if target else None,
        }
        for key in keys
    ]


def gaps_of(articles: list[dict]) -> list[int]:
    majors = {article["key"][0] for article in articles}
    if not majors:
        return []
    return [number for number in range(1, max(majors) + 1) if number not in majors]


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    digest.update(path.read_bytes())
    return digest.hexdigest()


def corpus_commit(corpus: Path) -> str:
    return subprocess.check_output(["git", "-C", corpus, "rev-parse", "HEAD"], text=True).strip()


def load_corpus(corpus: Path) -> dict:
    commit = corpus_commit(corpus)
    acts = []
    for nreg, lean_name, _camel in ACTS:
        directory = corpus / "acts" / nreg
        meta = json.loads((directory / "meta.json").read_text(encoding="utf-8"))
        source = directory / "source.htm"
        text = (directory / "text.md").read_text(encoding="utf-8")
        lines = text.splitlines()
        articles = article_blocks(lines)
        refs = references_in(lines, nreg)
        acts.append(
            {
                "nreg": meta["nreg"],
                "slug": nreg,
                "lean": lean_name,
                "title": meta["title"],
                "editionDate": meta["edition_date"],
                "sourceSha256": sha256_file(source),
                "metaSha256": meta["sha256"],
                "articles": articles,
                "gaps": gaps_of(articles),
                "refs": refs,
            }
        )
    by_slug = {act["slug"]: act for act in acts}
    catalogs = {act["slug"]: catalog_of(act["articles"]) for act in acts}
    code_counts: dict[tuple[str, int], int] = {}
    for act in acts:
        for article in act["articles"]:
            key = (act["slug"], article["code"])
            code_counts[key] = code_counts.get(key, 0) + 1
        act["refs"] = [row for ref in act["refs"] for row in expand_ref(ref, catalogs)]
    for act in acts:
        resolved = missing = ambiguous = outside = 0
        kept = []
        for ref in act["refs"]:
            target = ref["targetAct"]
            if target is None:
                outside += 1
                ref["status"] = "outside"
                continue
            count = code_counts.get((target, ref["code"]), 0)
            if count == 1:
                ref["status"] = "resolved"
                resolved += 1
                kept.append(ref)
            elif count > 1:
                ref["status"] = "ambiguous"
                ambiguous += 1
            else:
                ref["status"] = "missing"
                missing += 1
        act["refStats"] = {
            "resolved": resolved,
            "missing": missing,
            "ambiguous": ambiguous,
            "outside": outside,
        }
        act["resolvedRefs"] = [
            {"targetAct": ref["targetAct"], "code": ref["code"], "target": ref["target"]}
            for ref in kept
        ]
    return {"commit": commit, "acts": acts, "bySlug": by_slug}


def lean_key(key: list[int]) -> str:
    a = key[0]
    b = key[1] if len(key) > 1 else 0
    c = key[2] if len(key) > 2 else 0
    fields = [f"a := {a}"]
    if b:
        fields.append(f"b := {b}")
    if c:
        fields.append(f"c := {c}")
    return "{ " + ", ".join(fields) + " }"


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def chunked(items: list[int], size: int) -> list[list[int]]:
    return [items[index : index + size] for index in range(0, len(items), size)] or [[]]


def emit_lean(skeleton: dict) -> str:
    lines = [
        "import Skeleton.Basic",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000",
        "",
        "namespace Skeleton.Generated",
        "",
        "open Skeleton",
        "",
        "/-",
        "Generated by tools/build_skeleton.py. Do not edit.",
        f"source-of-truth commit {skeleton['corpusCommit']}",
        "-/",
        "",
    ]
    for act in skeleton["acts"]:
        name = act["lean"]
        lines.append(f"def {name}Articles : List Article := [")
        for article in act["articles"]:
            lines.append(
                "  { key := "
                + lean_key(article["key"])
                + f", parts := {article['parts']}, items := {article['items']}"
                + f", excluded := {lean_bool(article['excluded'])}, texture := {len(article['texture'])} }},"
            )
        lines.append("]")
        lines.append("")
        lines.append(f"def {name}Codes : List Nat := {name}Articles.map Article.code")
        lines.append("")
    for act in skeleton["acts"]:
        name = act["lean"]
        part_sum = sum(article["parts"] for article in act["articles"])
        item_sum = sum(article["items"] for article in act["articles"])
        excluded = sum(1 for article in act["articles"] if article["excluded"])
        texture = sum(len(article["texture"]) for article in act["articles"])
        lines.append(f"theorem {name}_count : {name}Articles.length = {len(act['articles'])} := rfl")
        lines.append(f"theorem {name}_parts : ({name}Articles.map Article.parts).sum = {part_sum} := rfl")
        lines.append(f"theorem {name}_items : ({name}Articles.map Article.items).sum = {item_sum} := rfl")
        lines.append(f"theorem {name}_excluded : ({name}Articles.filter Article.excluded).length = {excluded} := rfl")
        lines.append(f"theorem {name}_texture : ({name}Articles.map Article.texture).sum = {texture} := rfl")
        lines.append(
            f"theorem {name}_codeFits : ({name}Articles.all (fun article => codeFits article.key)) = true := by decide"
        )
        gap_list = ", ".join(str(gap) for gap in act["gaps"])
        lines.append(f"theorem {name}_gaps : gapsExact {name}Codes [{gap_list}] = true := by decide")
        dup_codes = [article["code"] for article in act["articles"]]
        duplicates = sorted({code for code in dup_codes if dup_codes.count(code) > 1})
        if not duplicates:
            lines.append(f"theorem {name}_increasing : increasing {name}Codes = true := by decide")
            lines.append(
                f"theorem {name}_nodup : {name}Codes.Nodup := increasing_nodup {name}Codes {name}_increasing"
            )
        else:
            for code in duplicates:
                count = dup_codes.count(code)
                lines.append(
                    f"theorem {name}_dup_{code} : ({name}Codes.filter (· == {code})).length = {count} := by decide"
                )
            filter_body = " && ".join(f"n != {code}" for code in duplicates)
            lines.append(
                f"theorem {name}_increasing_rest : increasing ({name}Codes.filter (fun n => {filter_body})) = true := by decide"
            )
            lines.append(
                f"theorem {name}_nodup_rest : ({name}Codes.filter (fun n => {filter_body})).Nodup :="
            )
            lines.append(f"  increasing_nodup _ {name}_increasing_rest")
            lines.append(f"theorem {name}_nondecreasing : nondecreasing {name}Codes = true := by decide")
        lines.append("")
        by_target: dict[str, list[int]] = {}
        for ref in act["resolvedRefs"]:
            bucket = by_target.setdefault(ref["targetAct"], [])
            if ref["code"] not in bucket:
                bucket.append(ref["code"])
        lean_by_slug = {item["slug"]: item["lean"] for item in skeleton["acts"]}
        for target_slug, codes in by_target.items():
            target_lean = lean_by_slug[target_slug]
            for index, group in enumerate(chunked(codes, 80)):
                if not group:
                    continue
                rendered = ", ".join(str(code) for code in group)
                lines.append(f"theorem {name}_refs_{target_lean}_{index} :")
                lines.append(f"    ([{rendered}].all ({target_lean}Codes.contains)) = true := by decide")
        lines.append("")
    lines.append("end Skeleton.Generated")
    lines.append("")
    return "\n".join(lines)


def public_skeleton(raw: dict) -> dict:
    acts = []
    for act in raw["acts"]:
        acts.append(
            {
                "nreg": act["nreg"],
                "slug": act["slug"],
                "lean": act["lean"],
                "title": act["title"],
                "editionDate": act["editionDate"],
                "sourceSha256": act["sourceSha256"],
                "metaSha256": act["metaSha256"],
                "articleCount": len(act["articles"]),
                "gaps": act["gaps"],
                "refStats": act["refStats"],
                "articles": act["articles"],
                "resolvedRefs": act["resolvedRefs"],
                "missing": [
                    {"targetAct": ref["targetAct"], "target": ref["target"], "source": ref["source"]}
                    for ref in act["refs"]
                    if ref["status"] == "missing"
                ],
                "ambiguous": [
                    {"targetAct": ref["targetAct"], "target": ref["target"], "source": ref["source"]}
                    for ref in act["refs"]
                    if ref["status"] == "ambiguous"
                ],
            }
        )
    return {"corpusCommit": raw["commit"], "acts": acts}


def self_test() -> None:
    assert atoms_of("122", False) == [(122,)]
    assert atoms_of("209, 369, 369-2", True) == [(209,), (369,), (369, 2)]
    assert atoms_of("437-439", True) == [(437,), (438,), (439,)]
    assert atoms_of("437-439", True, [(437,), (437, 1), (438,), (439,), (439, 1)]) == [
        (437,),
        (437, 1),
        (438,),
        (439,),
    ]
    assert atom_specs("368-369-2", True) == [("span", (368,), (369, 2))]
    assert atom_specs("152-156-1", True) == [("span", (152,), (156, 1))]
    assert atom_specs("258-258-6", True) == [("span", (258,), (258, 6))]
    assert atom_specs("368-3-370", True) == [("span", (368, 3), (370,))]
    assert atom_specs("96-10-1", False) == [("key", (96, 10, 1))]
    assert atoms_of("96-10-1", False) == [(96, 10, 1)]
    assert atoms_of("71 і 72", True) == [(71,), (72,)]
    assert atoms_of("15-2", True) == [(15, 2)]
    assert target_from_href("http://zakon.rada.gov.ua/laws/show/80731-10#n2") is None
    assert target_from_href("http://zakon.rada.gov.ua/laws/show/2341-14#n3649") == "2341-14"
    assert target_from_href("http://zakon.rada.gov.ua/laws/show/254%D0%BA/96-%D0%B2%D1%80") == "254к-96-вр"
    assert target_from_href("#n2799") == ""
    span_catalog = [(151,), (151, 1), (151, 2), (152,), (156,), (156, 1), (157,)]
    assert atoms_of("151-2-156-1", True, span_catalog) == [
        (151, 2),
        (152,),
        (156,),
        (156, 1),
    ]
    suffix_range = [(301,), (301, 1), (302,), (303,), (303, 1)]
    assert atoms_of("301-1-303", True, suffix_range) == [(301, 1), (302,), (303,)]
    assert expand_span((9, 1), (9, 3), []) == [(9, 1), (9, 3)]
    assert atoms_of("279-1-279-3", True, [(279,), (279, 1), (279, 2), (279, 3), (279, 4)]) == [
        (279, 1),
        (279, 2),
        (279, 3),
    ]
    assert (
        classify_target(
            " визнано такою, що відповідає Конституції України (є конституційною), згідно з Рішенням",
            "2341-14",
        )
        == "2341-14"
    )
    assert (
        classify_target(
            " визнано такою, що не відповідає Конституції України (є неконституційною)",
            "322-08",
        )
        == "322-08"
    )
    assert classify_target(" Конституції України", "2341-14") == "254к-96-вр"
    assert classify_target(" цього Кодексу зобов'язана", "435-15") == "435-15"
    assert classify_target(' Закону України "Про банки і банківську діяльність"', "435-15") is None
    assert classify_target(" Кримінального кодексу України", "4651-17") == "2341-14"
    assert (
        classify_target(" доповнено абзацом згідно із Законом № 1 від 01.01.2020", "322-08")
        == "322-08"
    )
    assert code_of((163,)) == 1630000
    assert code_of((96, 10, 1)) == 96 * 10000 + 10 * 100 + 1


def build(corpus: Path) -> dict:
    self_test()
    raw = load_corpus(corpus)
    if raw["acts"][0]["sourceSha256"] != raw["acts"][0]["metaSha256"]:
        raise SystemExit("source.htm hash does not match meta.json")
    for act in raw["acts"]:
        if act["sourceSha256"] != act["metaSha256"]:
            raise SystemExit(f"hash mismatch for {act['slug']}")
    skeleton = public_skeleton(raw)
    data = ROOT / "data"
    data.mkdir(parents=True, exist_ok=True)
    (data / "skeleton.json").write_text(
        json.dumps(skeleton, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    generated = ROOT / "Skeleton" / "Generated.lean"
    generated.parent.mkdir(parents=True, exist_ok=True)
    generated.write_text(emit_lean(skeleton), encoding="utf-8")
    return skeleton


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--corpus", type=Path, default=DEFAULT_CORPUS)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        print("self-test ok")
        return
    skeleton = build(args.corpus)
    for act in skeleton["acts"]:
        stats = act["refStats"]
        print(
            f"{act['slug']:16} articles={act['articleCount']:4} gaps={len(act['gaps']):3} "
            f"resolved={stats['resolved']:5} missing={stats['missing']:4} "
            f"ambiguous={stats['ambiguous']:3} outside={stats['outside']:4}"
        )
    if args.stats:
        return


if __name__ == "__main__":
    main()
