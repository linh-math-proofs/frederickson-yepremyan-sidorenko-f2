# Counterexample to Conjecture 1.12 of Frederickson and Yepremyan: The Punctured Binary 3-Cube Is Not Sidorenko

**Author:** Linh V. H. Le  
**Typeset Note (PDF):** [`NOTE.pdf`](NOTE.pdf)  
**Markdown Source:** [`NOTE.md`](NOTE.md)  
**Lean 4 Problem Statement (51 lines):** [`FredericksonYepremyan/Statement.lean`](FredericksonYepremyan/Statement.lean)  
**Lean 4 Disproof of Conjecture 1.12:** [`FredericksonYepremyan/Proof.lean`](FredericksonYepremyan/Proof.lean) (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`)  
**Lean 4 Sharp Minimality (`|B| ≤ 6`):** [`FredericksonYepremyan/MinSizeProof.lean`](FredericksonYepremyan/MinSizeProof.lean)  
**Lean 4 Source-Paper Sanity Anchors:** [`FredericksonYepremyan/SpecSanity.lean`](FredericksonYepremyan/SpecSanity.lean)  
**Zero-Import 1-Second Core Check:** [`FredericksonYepremyan/LiveCheck.lean`](FredericksonYepremyan/LiveCheck.lean)  
**Standalone Verification Script:** [`scripts/verify_sidorenko_f2.py`](scripts/verify_sidorenko_f2.py)

## Overview

> **Author & AI Disclosure:** The author is not a professional mathematician. Both the counterexample search and the exposition (`NOTE.md`) were developed using AI tools and mechanically verified unconditionally against the 51-line formal problem specification in Lean 4 (`FredericksonYepremyan/Statement.lean`).

This repository contains a self-contained mathematical note (`NOTE.md`), a standalone Python verification script, and an unconditional machine-checked Lean 4 formalization disproving **Conjecture 1.12** of Bryce Frederickson and Liana Yepremyan, *"Vector space Ramsey numbers and weakly Sidorenko affine configurations"*, *The Quarterly Journal of Mathematics* **76**(1) (2025), 77–94 (`doi:10.1093/qmath/haae060`, `arXiv:2308.13489`; restated in Section 1.2 of `arXiv:2610.02177`):

1. **Main Disproof (`FredericksonYepremyan230813489C112.conjecture112_false`):** Let $B_7 = \mathbb{F}_2^3 \setminus \{p^*\}$ ($|B_7| = 7$, $\mathrm{rank}_{\mathrm{aff}}(B_7) = 4$) be the $3$-cube minus a vertex, and let $Q = \{q = 0\} \subseteq \mathbb{F}_2^{2m}$ ($N = 4^m$) be the zero set of any nondegenerate quadratic form with character bias $e = \mathbb{E}_x[(-1)^{q(x)}] = \pm 2^{-m}$ and density $\alpha = (1 + e)/2$. Degree-$2$ cube closure forces $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = \mathrm{hom}_{\mathrm{aff}}(\mathbb{F}_2^3, Q)$, giving the closed form
   $$\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = N^4 \cdot 2^{-7}\bigl(1 + 8e + 35e^2 + 56e^3 + 28e^4\bigr).$$
   For elliptic $q$ ($e = -2^{-m}$) and every $m \ge 4$, this strictly violates $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) \ge \alpha^7 N^4$. At $2m = 8$, $|Q| = 120$ gives $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = 20{,}920{,}320 < 120^7 / 2^{24} = 21{,}357{,}421.875$.
2. **Sharp Size-Minimality (`FredericksonYepremyan230813489C112.isSidorenko_of_card_le_six`):** Every affine configuration $B \subseteq \mathbb{F}_2^m$ with $|B| \le 6$ is Sidorenko, so $|B_7| = 7$ is minimum possible.
3. **Corollaries:** Combined with Cho–Conlon–Lee–Skokan–Versteegen (`arXiv:2411.18389`, Section 9), the $3$-partite $3$-uniform hypergraph $K_{2,2,2}^{(3)}$ minus an edge is not Sidorenko; combined with Versteegen (*J. Combin. Theory Ser. A* **200**, 2023, Art. 105792, Theorem 1.6), $B_7$ is fully common in every $\mathbb{F}_2^n$ yet not Sidorenko.

## Reproducing the Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.1`):

```bash
lake exe cache get
lake build
lake env leanchecker FredericksonYepremyan.Proof
lake env leanchecker FredericksonYepremyan.MinSizeProof
python3 scripts/verify_sidorenko_f2.py
```

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
