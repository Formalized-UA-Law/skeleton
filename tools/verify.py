#!/usr/bin/env python3
"""Check the skeleton against the pinned corpus.

Re-parses ``text.md``, compares the result with ``data/skeleton.json`` and
``Skeleton/Generated.lean``, and checks that each ``source.htm`` still has
the SHA-256 stored in ``meta.json``. The Lean proofs are ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_skeleton as skeleton


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else skeleton.DEFAULT_CORPUS
    skeleton.self_test()
    saved_path = skeleton.ROOT / "data" / "skeleton.json"
    saved = skeleton.json.loads(saved_path.read_text(encoding="utf-8"))
    fresh = skeleton.public_skeleton(skeleton.load_corpus(corpus))
    for act in fresh["acts"]:
        if act["sourceSha256"] != act["metaSha256"]:
            raise SystemExit(f"hash mismatch for {act['slug']}")
    if fresh["corpusCommit"] != skeleton.corpus_commit(corpus):
        raise SystemExit("corpus commit does not match data/skeleton.json")
    if fresh != saved:
        raise SystemExit("data/skeleton.json does not match a fresh parse")
    generated_path = skeleton.ROOT / "Skeleton" / "Generated.lean"
    generated = generated_path.read_text(encoding="utf-8")
    if skeleton.emit_lean(fresh) != generated:
        raise SystemExit("Skeleton/Generated.lean does not match a fresh parse")
    for path in (skeleton.ROOT / "Skeleton").rglob("*.lean"):
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit)\b", text):
            raise SystemExit(f"sorry or admit in {path}")
    root_text = (skeleton.ROOT / "Skeleton.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit)\b", root_text):
        raise SystemExit("sorry or admit in Skeleton.lean")
    print("verify ok")
    print(fresh["corpusCommit"])


if __name__ == "__main__":
    main()
