# Counterexample to Conjecture 1.12 of Frederickson and Yepremyan: The Punctured Binary 3-Cube Is Not Sidorenko

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:2308.13489](https://arxiv.org/abs/2308.13489)  
**Read:** [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Counterexample to Conjecture 1.12 of Frederickson and Yepremyan: The Punctured Binary 3-Cube Is Not Sidorenko [arXiv:2308.13489] (Research Note + Lean 4 formalization)

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module.
- **Versions.** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Size.** 6 Lean modules (2,510 lines total).

## What is proved

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel build | PASS — verified with `lake build` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=6 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Companion computational sanity check | PASS — [`scripts/verify_sidorenko_f2.py`](scripts/verify_sidorenko_f2.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.33.1` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/frederickson-yepremyan-sidorenko-f2
cd frederickson-yepremyan-sidorenko-f2
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
python3 scripts/verify_sidorenko_f2.py
```

## Repository layout

| path | what |
|---|---|
| [`NOTE.pdf`](NOTE.pdf) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`FredericksonYepremyan/LiveCheck.lean`](FredericksonYepremyan/LiveCheck.lean), [`FredericksonYepremyan/MinSizeProof.lean`](FredericksonYepremyan/MinSizeProof.lean), [`FredericksonYepremyan/Proof.lean`](FredericksonYepremyan/Proof.lean), [`FredericksonYepremyan/SpecSanity.lean`](FredericksonYepremyan/SpecSanity.lean), [`FredericksonYepremyan/Statement.lean`](FredericksonYepremyan/Statement.lean), [`FredericksonYepremyan.lean`](FredericksonYepremyan.lean) | Supporting Lean 4 proof modules |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_sidorenko_f2.py`](scripts/verify_sidorenko_f2.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.33.1` kernel;
- Mathlib (`0df444a360ea`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_frederickson_yepremyan_sidorenko_f2,
  author       = {Linh V. H. Le},
  title        = {Counterexample to Conjecture 1.12 of Frederickson and Yepremyan: The Punctured Binary 3-Cube Is Not Sidorenko},
  year         = {2026},
  url          = {https://github.com/linh-math-proofs/frederickson-yepremyan-sidorenko-f2}
}
```
