# Review guide: Counterexample to Conjecture 1.12 of Frederickson and Yepremyan: The Punctured Binary 3-Cube Is Not Sidorenko

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2308.13489](https://arxiv.org/abs/2308.13489)
- **Pinned toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360ea`

## 1. The trusted specification

This repository uses a single-project Lean 4 layout without a separate `Challenge.lean` split. Audit the top-level theorem statements in the module map below against the paper.

## 2. Dictionary to the paper and mechanization boundary

- **Statement divergences from source paper:** None; formalizes the exact statement from the source paper.

## 3. Proof architecture and module map

Total Lean source: **6 modules** (**2,510 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`FredericksonYepremyan/LiveCheck.lean`](FredericksonYepremyan/LiveCheck.lean) | 67 | 1-Click Zero-Import Browser Check: Disproof of Frederickson–Yepremyan Conjecture 1.12 — `V2` (L9), `sumB` (L10), `sumV2` (L11), `xor2` (L13), `qE` (L14), `qH` (L15), +10 more |
| [`FredericksonYepremyan/MinSizeProof.lean`](FredericksonYepremyan/MinSizeProof.lean) | 1086 | Sharp Size-Minimality: Every Affine Configuration on at Most 6 Points Over `𝔽₂` Is Sidorenko — `zmod2_add_self` (L17), `zmod2_neg_eq_self` (L23), `zmod2_sub_eq_add` (L27), `card_V` (L30), `sq_sum_le_card_mul_sum_sq` (L34), `cube_sum_le_sq_card_mul_sum_cube` (L66), +25 more |
| [`FredericksonYepremyan/Proof.lean`](FredericksonYepremyan/Proof.lean) | 806 | Negative Resolution of Conjecture 1.12 (`arXiv:2308.13489v1`) — `sumPow` (L25), `sumPow_succ` (L29), `sumPow_congr` (L32), `sumPow_mul_const` (L45), `sumPow_const_mul` (L51), `sumPow_shift` (L57), +60 more |
| [`FredericksonYepremyan/SpecSanity.lean`](FredericksonYepremyan/SpecSanity.lean) | 496 | Specification Sanity & Source-Paper Anchor Suite for `frederickson-yepremyan-2308-13489-c112` — `card_V` (L31), `natCard_V` (L34), `card_univ_V` (L37), `zmod2_add_self` (L40), `zmod2_sub_eq_add` (L44), `homAff_univ` (L52), +12 more |
| [`FredericksonYepremyan/Statement.lean`](FredericksonYepremyan/Statement.lean) | 50 | Sidorenko affine configurations over `𝔽₂` (`arXiv:2308.13489v1`, Conjecture 1.12) — `V` (L20), `affRank` (L25), `IsAffHom` (L31), `homAff` (L35), `IsSidorenko` (L41), `Conjecture112` (L47) |
| [`FredericksonYepremyan.lean`](FredericksonYepremyan.lean) | 5 | Supporting module |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel check:** Verified with `lake build` on the pinned toolchain and Mathlib revision.
- **Companion numerical/finite sanity check:** [`scripts/verify_sidorenko_f2.py`](scripts/verify_sidorenko_f2.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`0df444a360`), `plausible` (`b7eb3304ae`), `LeanSearchClient` (`5f4d51b81c`), `importGraph` (`16f02aa764`), `proofwidgets` (`4be2e3d508`), `aesop` (`3448c0bcc5`), `Qq` (`92c15be17b`), `batteries` (`4488d40d07`), `Cli` (`6130a47896`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.33.1` kernel.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies pinned in `lake-manifest.json`.
- The top-level theorem statements and the Mathlib definitions they reference.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module.
