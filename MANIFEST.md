# Preprint 1.0.0 · author revision of 20 December 2026

The file-level SHA-256 manifest is [SHA256SUMS](SHA256SUMS). It includes this note and all distributed files other than the checksum list itself.

| Item | Role |
| --- | --- |
| Wang_12n846_v1.0.0.pdf | Original archived PDF |
| 12n846-author-revision.pdf and src/main.tex | English preprint and source |
| certificates/verify.py | Exact integer and prime-field certificate |
| certificates/checks | Negative tests, optional independent calculations and reference outputs |
| lean | Lean sources, version locks, axiom audit and module replay script |
| crosscheck.py and reproduce.sh | Comparison of literal inputs, exact checks and optional extended tests |
| README.md and LICENSE | Reproduction instructions, attribution, limitations and terms |

The directory lean/ contains the conditional formalization. The paper and README specify the external assumptions. The distribution contains no imported dependency cache.
