# The knot 12n846 has infinite topological concordance order

[Zhonghan Wang](https://orcid.org/0009-0005-0318-3804) · Independent Researcher · Preprint 1.0.0 · 14 December 2026

[Paper (PDF)](12n846-author-revision.pdf) · [LaTeX](src/main.tex) · [Exact certificate](certificates/verify.py) · [Lean theorem](lean/Paper.lean) · [External inputs](lean/Paper/External.lean) · [Licenses](LICENSE)

[Zenodo](https://doi.org/10.5281/zenodo.25440615) · [Lean 4 source](https://github.com/Wangzhonghan311/12n846/tree/a1051a9f0e7421ebd2f92eda6d8ef5d04f641c9f) · [Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000305&version=1)

The formalization verifies the algebraic obstruction for the five-layer presentation. It relies on external geometric and topological inputs.

On 20 December 2026 the author attribution was clarified. The mathematical results, proofs and verification code are unchanged. [Original release](https://github.com/Wangzhonghan311/12n846/releases/tag/v1.0.0).

This computer-assisted preprint argues that no positive connected sum of copies of 12n846 bounds a locally flat disk in the four-ball. It has not undergone journal peer review. The mathematical proof uses the Kirk–Livingston slice obstruction. The Lean result is conditional on explicit geometric and topological inputs.

Collins identified the large prime in the five-fold cover in [Chapter 8](https://arxiv.org/pdf/1206.0669#page=100). [Donatone, Kegel, Lewark and Truöl, Section 4](https://arxiv.org/pdf/2606.30422v2#page=12) recorded the unresolved case. Here the computation uses two evaluation points over a quadratic extension of the field with 2,803 elements. A separate argument using the linking form and the parity of supports covers all positive multiples.

## Reproducing the arithmetic

From the root directory, using Python 3.9 or later and Bash, run

~~~sh
python3 -I -B certificates/verify.py
bash reproduce.sh
~~~

No network, input file or third-party Python library is needed. The first command computes the determinant of the integral presentation, checks both eigencharacters, checks ranks 108 and 218 for each simple zero, and checks 2,101 ranks of 110. The second command compares the Python and Lean inputs, repeats the certificate, and runs five negative controls. The expected outputs are in [certificates/checks](certificates/checks). A zero exit code verifies the finite assertions only.

For two further checks using interpolation and a five-strand braid presentation, run the following with a C++17 compiler available as c++.

~~~sh
bash reproduce.sh --extended
~~~

The braid calculation uses different generators and may give different witnesses. None of the Python or C++ programs is invoked by Lean.

## Lean 4

The [toolchain](lean/lean-toolchain) pins Lean 4.37.0-rc2. [Lake](lean/lake-manifest.json) pins Mathlib at 4ff82958b7858075a295783dd7afde928a214438 and locks its dependencies. With elan and the required toolchain available, fetch the public dependencies and cache on a new machine, then run the checks.

~~~sh
cd lean
lake exe cache get
bash check.sh
~~~

If those dependencies and their build cache are already present, only the last command is needed inside lean/. Neither the toolchain nor build products are distributed here. [Audit.lean](lean/Audit.lean) prints the inputs and the axiom dependencies of 83 declarations. [Checks.lean](lean/Checks.lean) exercises boundary cases and mutations. The script checks kernel replay of the 39 project modules in the imported environment.

- [Geometry](lean/Paper/Geometry.lean) defines the embedded loop, locally flat disk and complement group. The identification of the PD code with the actual knot and a marked geometric model are inputs. The model includes the meridian, length, branched filling and linking data and the interpretation of the two concordance groups.
- [External](lean/Paper/External.lean) gives the four additional hypotheses of Paper.infinite_order. They concern a marked Wirtinger presentation, connected-sum inclusions and gluing, the slice obstruction, and the concordance laws. The obstruction includes the comparison between the space invariant and the order from a square presentation of twisted group homology. See [Herald–Kirk–Livingston, Theorem 8.1](https://arxiv.org/pdf/0804.1355#page=11) and [Miller, Theorem 2.1](https://arxiv.org/pdf/1507.01616#page=2).
- [Schreier](lean/Paper/Schreier.lean) proves the lifted relations and the extension and uniqueness properties. [Pairing](lean/Paper/Pairing.lean) transports the linking form. [Fox](lean/Paper/Fox.lean) compares the Laurent order of group homology after localization with the deleted determinant. [Knot846](lean/Knot846.lean) proves the algebraic obstruction for all positive copy counts.
- The formal conclusion uses Mathlib's convention that additive order zero means infinite order. The topology hypotheses are arguments, so an axiom listing alone does not show them. There is no end-to-end geometric instantiation. The one [native_decide](lean/Knot846/Compute.lean) call for the [finite assertion](lean/Knot846/Data.lean) trusts compiled computation. Kernel replay does not remove this dependency. Paper.infinite_order_if_checked takes that assertion as an additional argument and uses only the three standard Lean axioms.

## Inputs and attribution

The PD and braid are from [KnotInfo](https://knotinfo.org/homelinks/database_download.php), row 12n_846. The [archived workbook](https://raw.githubusercontent.com/knotinfo-org/assets/21268f58a85eb059722b8fb2258362b634fc75df/knotinfo_data_complete.xlsx.zip) used during the calculation had uncompressed SHA-256 f106b1cdd7045c1b16e80d1168fe2c2408b6be34221c2465d9439175db16f943. The DT string is from [snappy-manifolds 1.4](https://pypi.org/project/snappy-manifolds/1.4/), HT_links row 2935, K12n846. The numerical conversion follows [Spherogram 2.4.1](https://pypi.org/project/spherogram/2.4.1/). The source datasets are not bundled. The literal inputs needed for the computation are included. The DT comparison checks the encoding and does not prove the geometric identification.

Zhonghan Wang designed the problem search, directed the investigation, reviewed and revised the manuscript, and checked the argument and its finite-field witnesses. The author takes responsibility for the results. OpenAI Codex assisted with the literature search, proof development and finite-field witness search, wrote and ran the verification code, produced the Lean 4 formalization and drafted the manuscript. This preprint has not been peer reviewed.

## Archive

Run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` to check all listed files. To build this revision, run pdfLaTeX three times on src/main.tex.
