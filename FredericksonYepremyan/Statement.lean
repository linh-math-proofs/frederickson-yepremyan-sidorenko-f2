import Mathlib

/-!
# Sidorenko affine configurations over `𝔽₂` (`arXiv:2308.13489v1`, Conjecture 1.12)

Source: Bryce Frederickson and Liana Yepremyan, "Vector space Ramsey numbers and weakly Sidorenko
affine configurations", *The Quarterly Journal of Mathematics* 76(1) (2025), 77–94
(`doi:10.1093/qmath/haae060`; preprint `arXiv:2308.13489v1`, Section 1, PDF page 5,
`main.tex` lines 196–199):

> **Conjecture 1.12.** Every affine configuration over `𝔽₂` is Sidorenko.

Restated by the same authors as an open conjecture in `arXiv:2610.02177v1` (1 Oct 2026),
Section 1.2: "Every affine-type linear configuration in `𝔽₂ⁿ` is Sidorenko."
-/

namespace FredericksonYepremyan230813489C112

/-- The vector space `𝔽₂ⁿ`. -/
abbrev V (n : ℕ) : Type := Fin n → ZMod 2

/-- Affine rank `rank_aff(B)` of an affine configuration `B ⊆ 𝔽₂ᵐ` (`main.tex` line 208): the
size of an affine basis of `B`, i.e. `0` for `B = ∅` and otherwise one more than the dimension
of the direction space of the affine span of `B`. -/
noncomputable def affRank {m : ℕ} (B : Finset (V m)) : ℕ :=
  if B = ∅ then 0 else Module.finrank (ZMod 2) (vectorSpan (ZMod 2) (B : Set (V m))) + 1

/-- Affine homomorphism `φ : B → A` (`main.tex` line 210): a function on `B` with values in `A`
that extends to an affine map `𝔽₂ᵐ → 𝔽₂ⁿ` (the paper's equivalent form of "`φ` preserves
affine relations"). -/
def IsAffHom {m n : ℕ} (B : Finset (V m)) (A : Finset (V n)) (φ : ↥B → V n) : Prop :=
  (∀ b : ↥B, φ b ∈ A) ∧ ∃ f : V m →ᵃ[ZMod 2] V n, ∀ b : ↥B, f b.1 = φ b

/-- `hom_aff(B, A)` (`main.tex` line 171): the number of affine homomorphisms `B → A`. -/
noncomputable def homAff {m n : ℕ} (B : Finset (V m)) (A : Finset (V n)) : ℕ :=
  Nat.card {φ : ↥B → V n // IsAffHom B A φ}

/-- `B` is Sidorenko (`main.tex` lines 173–175): for every `n` and every `A ⊆ 𝔽₂ⁿ` of density
`α = |A| / N`, `N = 2ⁿ`, one has `hom_aff(B, A) ≥ α^{|B|} · N^{rank_aff(B)}`. Denominators are
cleared: `|A|^{|B|} · N^{rank_aff(B)} ≤ hom_aff(B, A) · N^{|B|}`. -/
def IsSidorenko {m : ℕ} (B : Finset (V m)) : Prop :=
  ∀ (n : ℕ) (A : Finset (V n)),
    A.card ^ B.card * (2 ^ n) ^ affRank B ≤ homAff B A * (2 ^ n) ^ B.card

/-- `arXiv:2308.13489v1`, Conjecture 1.12 (PDF page 5): every affine configuration over `𝔽₂`
is Sidorenko. -/
def Conjecture112 : Prop :=
  ∀ (m : ℕ) (B : Finset (V m)), IsSidorenko B

end FredericksonYepremyan230813489C112
