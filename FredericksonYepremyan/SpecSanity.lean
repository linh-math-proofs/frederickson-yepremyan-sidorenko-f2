import Mathlib
import FredericksonYepremyan.Statement

/-!
# Specification Sanity & Source-Paper Anchor Suite for `frederickson-yepremyan-2308-13489-c112`

Machine-checked verification against Section 1 & Section 2 of Frederickson & Yepremyan
(`arXiv:2308.13489v1`, zero `sorry`s, `leanchecker` replayed):

1. **Global Full-Host Anchor (`homAff_univ` & `isSidorenko_eq_at_univ`, Section 2, line 424):**
   For *every* `m, n : ℕ` and *every* `B : Finset (V m)` (including `B = ∅` and arbitrary `B`),
   `homAff B (Finset.univ : Finset (V n)) = (2 ^ n) ^ affRank B`, and the Sidorenko inequality
   holds with exact equality at `A = Finset.univ`.
2. **`𝔽₂¹` Anchor (`homAff_F2_one`, `affRank_F2_one`, `isSidorenko_F2_one`, Lemma 1.10(a)):**
   For `B = Finset.univ : Finset (V 1)`, `affRank B = 2`, `homAff B A = A.card ^ 2` for all `A`,
   and `IsSidorenko B`.
3. **Affinely Independent 3-Point Anchor (`affRank_indep3`, `isSidorenko_indep3`, Section 1):**
   For `indep3 = {0, ![1, 0], ![0, 1]} ⊆ V 2`, `indep3.card = 3`, `affRank indep3 = 3`,
   `homAff indep3 A = A.card ^ 3` for all `A`, and `IsSidorenko indep3`.
4. **4-Circuit / `𝔽₂²` Sidorenko Anchor (`isSidorenko_F2_two`, Lemma 1.10(b) / Theorem 1.11):**
   For `B = Finset.univ : Finset (V 2)` (`4` points, `affRank B = 3`), `IsSidorenko B` holds for
   every `n` and every `A ⊆ 𝔽₂ⁿ` via additive-quadruple Cauchy–Schwarz.
-/

namespace FredericksonYepremyan230813489C112.SpecSanity

open FredericksonYepremyan230813489C112

/-! ### Cardinality Helpers on `V n = Fin n → ZMod 2` -/

lemma card_V (n : ℕ) : Fintype.card (V n) = 2 ^ n := by
  simp [V, ZMod.card]

lemma natCard_V (n : ℕ) : Nat.card (V n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, card_V]

lemma card_univ_V (n : ℕ) : (Finset.univ : Finset (V n)).card = 2 ^ n := by
  rw [Finset.card_univ, card_V]

lemma zmod2_add_self {n : ℕ} (x : V n) : x + x = 0 := by
  ext i
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

lemma zmod2_sub_eq_add {n : ℕ} (x y : V n) : x - y = x + y := by
  ext i
  exact (by decide : ∀ a b : ZMod 2, a - b = a + b) (x i) (y i)

/-! ### 1. Global Full-Host Anchor: `homAff B Finset.univ = (2 ^ n) ^ affRank B` -/

/-- Paper Section 2: For every `m, n` and every configuration `B ⊆ 𝔽₂ᵐ`, there are
exactly `(2 ^ n) ^ (affRank B)` affine homomorphisms `B → 𝔽₂ⁿ`. -/
theorem homAff_univ {m n : ℕ} (B : Finset (V m)) :
    homAff B (Finset.univ : Finset (V n)) = (2 ^ n) ^ affRank B := by
  classical
  by_cases hB : B = ∅
  · subst hB
    have hR : affRank (∅ : Finset (V m)) = 0 := if_pos rfl
    rw [hR, pow_zero, homAff]
    let f₀ : V m →ᵃ[ZMod 2] V n := AffineMap.const (ZMod 2) (V m) 0
    let dflt : {φ : ↥(∅ : Finset (V m)) → V n // IsAffHom ∅ Finset.univ φ} :=
      ⟨fun b => False.elim (Finset.notMem_empty b.1 b.2),
       fun _ => Finset.mem_univ _,
       f₀,
       fun b => False.elim (Finset.notMem_empty b.1 b.2)⟩
    let eqv0 : {φ : ↥(∅ : Finset (V m)) → V n // IsAffHom ∅ Finset.univ φ} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => dflt
        left_inv := fun x => Subtype.ext (funext fun b => False.elim (Finset.notMem_empty b.1 b.2))
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eqv0]
    exact Nat.card_unique
  · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB
    let W : Submodule (ZMod 2) (V m) := vectorSpan (ZMod 2) (B : Set (V m))
    have hR : affRank B = Module.finrank (ZMod 2) W + 1 := if_neg hB
    have hmemW : ∀ b : ↥B, b.1 - b₀ ∈ W := fun b => by
      simpa only [vsub_eq_sub] using
        vsub_mem_vectorSpan (k := ZMod 2) (Finset.mem_coe.mpr b.2) (Finset.mem_coe.mpr hb₀)
    let toPair : {φ : ↥B → V n // IsAffHom B Finset.univ φ} → V n × (W →ₗ[ZMod 2] V n) :=
      fun x => (x.1 ⟨b₀, hb₀⟩, x.2.2.choose.linear.comp W.subtype)
    let ofPair : V n × (W →ₗ[ZMod 2] V n) → {φ : ↥B → V n // IsAffHom B Finset.univ φ} :=
      fun p =>
        ⟨fun b => p.2 ⟨b.1 - b₀, hmemW b⟩ + p.1,
         fun _ => Finset.mem_univ _,
         by
           obtain ⟨G, hG⟩ := LinearMap.exists_extend p.2
           let f : V m →ᵃ[ZMod 2] V n :=
             { toFun := fun x => G (x - b₀) + p.1
               linear := G
               map_vadd' := fun q v => by
                 simp only [vadd_eq_add]
                 rw [show v + q - b₀ = v + (q - b₀) by abel, map_add, add_assoc] }
           refine ⟨f, fun b => ?_⟩
           change G (b.1 - b₀) + p.1 = p.2 ⟨b.1 - b₀, hmemW b⟩ + p.1
           have hGb := LinearMap.congr_fun hG ⟨b.1 - b₀, hmemW b⟩
           simpa using congrArg (· + p.1) hGb⟩
    let eqv : {φ : ↥B → V n // IsAffHom B Finset.univ φ} ≃ V n × (W →ₗ[ZMod 2] V n) :=
      { toFun := toPair
        invFun := ofPair
        left_inv := fun x => by
          apply Subtype.ext
          funext b
          let f := x.2.2.choose
          have hf : ∀ z : ↥B, f z.1 = x.1 z := x.2.2.choose_spec
          change f.linear (b.1 - b₀) + x.1 ⟨b₀, hb₀⟩ = x.1 b
          have hlin : f.linear (b.1 - b₀) = f b.1 - f b₀ := by
            simpa only [vsub_eq_sub] using f.linearMap_vsub b.1 b₀
          rw [hlin, hf b, hf ⟨b₀, hb₀⟩, sub_add_cancel]
        right_inv := fun p => by
          apply Prod.ext
          · change p.2 ⟨b₀ - b₀, hmemW ⟨b₀, hb₀⟩⟩ + p.1 = p.1
            have hz : (⟨b₀ - b₀, hmemW ⟨b₀, hb₀⟩⟩ : W) = 0 := by ext; simp
            rw [hz, map_zero, zero_add]
          · let x := ofPair p
            let f := x.2.2.choose
            have hf : ∀ z : ↥B, f z.1 = p.2 ⟨z.1 - b₀, hmemW z⟩ + p.1 := x.2.2.choose_spec
            obtain ⟨G, hG⟩ := LinearMap.exists_extend p.2
            have hker : W ≤ LinearMap.ker (f.linear - G) := by
              rw [show W = Submodule.span (ZMod 2) ((B : Set (V m)) -ᵥ (B : Set (V m))) from
                vectorSpan_def (ZMod 2) (B : Set (V m))]
              refine Submodule.span_le.mpr ?_
              rintro v ⟨b₁, hb₁, b₂, hb₂, rfl⟩
              have hb₁' : b₁ ∈ B := hb₁
              have hb₂' : b₂ ∈ B := hb₂
              have hf0 : f b₀ = p.1 := by
                have h := hf ⟨b₀, hb₀⟩
                have hz : (⟨b₀ - b₀, hmemW ⟨b₀, hb₀⟩⟩ : W) = 0 := by ext; simp
                rw [hz, map_zero, zero_add] at h
                exact h
              have hfl1 : f.linear (b₁ - b₀) = p.2 ⟨b₁ - b₀, hmemW ⟨b₁, hb₁'⟩⟩ := by
                have hlin : f.linear (b₁ - b₀) = f b₁ - f b₀ := by
                  simpa only [vsub_eq_sub] using f.linearMap_vsub b₁ b₀
                rw [hlin, hf ⟨b₁, hb₁'⟩, hf0, add_sub_cancel_right]
              have hfl2 : f.linear (b₂ - b₀) = p.2 ⟨b₂ - b₀, hmemW ⟨b₂, hb₂'⟩⟩ := by
                have hlin : f.linear (b₂ - b₀) = f b₂ - f b₀ := by
                  simpa only [vsub_eq_sub] using f.linearMap_vsub b₂ b₀
                rw [hlin, hf ⟨b₂, hb₂'⟩, hf0, add_sub_cancel_right]
              have hG1 : G (b₁ - b₀) = p.2 ⟨b₁ - b₀, hmemW ⟨b₁, hb₁'⟩⟩ :=
                LinearMap.congr_fun hG ⟨b₁ - b₀, hmemW ⟨b₁, hb₁'⟩⟩
              have hG2 : G (b₂ - b₀) = p.2 ⟨b₂ - b₀, hmemW ⟨b₂, hb₂'⟩⟩ :=
                LinearMap.congr_fun hG ⟨b₂ - b₀, hmemW ⟨b₂, hb₂'⟩⟩
              change (f.linear - G) (b₁ - b₂) = 0
              rw [LinearMap.sub_apply, show b₁ - b₂ = (b₁ - b₀) - (b₂ - b₀) by abel,
                f.linear.map_sub, G.map_sub, hfl1, hfl2, hG1, hG2, sub_self]
            apply LinearMap.ext
            intro w
            change f.linear w.1 = p.2 w
            have hw : (f.linear - G) w.1 = 0 := hker w.2
            have hGw : G w.1 = p.2 w := LinearMap.congr_fun hG w
            rw [LinearMap.sub_apply, sub_eq_zero] at hw
            exact hw.trans hGw }
    rw [homAff, Nat.card_congr eqv, Nat.card_prod, natCard_V]
    let bW := Module.finBasis (ZMod 2) W
    let linEqv : (W →ₗ[ZMod 2] V n) ≃ (Fin (Module.finrank (ZMod 2) W) → V n) :=
      (bW.constr (ZMod 2)).symm.toEquiv
    rw [Nat.card_congr linEqv, Nat.card_eq_fintype_card, Fintype.card_fun, card_V, Fintype.card_fin,
      hR, pow_succ']

/-- At `A = Finset.univ`, the Sidorenko inequality holds with equality for every `B`. -/
theorem isSidorenko_eq_at_univ {m n : ℕ} (B : Finset (V m)) :
    (Finset.univ : Finset (V n)).card ^ B.card * (2 ^ n) ^ affRank B =
      homAff B (Finset.univ : Finset (V n)) * (2 ^ n) ^ B.card := by
  rw [card_univ_V, homAff_univ, mul_comm]

/-! ### 2. `𝔽₂¹` Anchor (`homAff = |A| ^ 2`, Lemma 1.10(a)) -/

/-- Paper Section 1 & Lemma 1.10(a): `hom_aff(𝔽₂¹, A) = |A| ^ 2` for every `A ⊆ 𝔽₂ⁿ`. -/
theorem homAff_F2_one {n : ℕ} (A : Finset (V n)) :
    homAff (Finset.univ : Finset (V 1)) A = A.card ^ 2 := by
  let v₀ : V 1 := 0
  let v₁ : V 1 := fun _ => 1
  let eqv : {φ : ↥(Finset.univ : Finset (V 1)) → V n // IsAffHom Finset.univ A φ} ≃ ↥A × ↥A :=
    { toFun := fun x =>
        (⟨x.1 ⟨v₀, Finset.mem_univ _⟩, x.2.1 _⟩, ⟨x.1 ⟨v₁, Finset.mem_univ _⟩, x.2.1 _⟩)
      invFun := fun p =>
        let L : V 1 →ₗ[ZMod 2] V n :=
          { toFun := fun u => u 0 • (p.2.1 - p.1.1)
            map_add' := fun u w => by simp [add_smul]
            map_smul' := fun c u => by simp [mul_smul] }
        let f : V 1 →ᵃ[ZMod 2] V n :=
          { toFun := fun u => L u + p.1.1
            linear := L
            map_vadd' := fun q u => by simp only [vadd_eq_add, map_add, add_assoc] }
        ⟨fun b => f b.1,
         fun b => by
           change b.1 0 • (p.2.1 - p.1.1) + p.1.1 ∈ A
           rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (b.1 0) with hEq | hEq
           · rw [hEq, zero_smul, zero_add]
             exact p.1.2
           · rw [hEq, one_smul, sub_add_cancel]
             exact p.2.2,
         f, fun _ => rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext b
        let f := x.2.2.choose
        have hf : ∀ z : ↥(Finset.univ : Finset (V 1)), f z.1 = x.1 z := x.2.2.choose_spec
        change b.1 0 • (x.1 ⟨v₁, Finset.mem_univ _⟩ - x.1 ⟨v₀, Finset.mem_univ _⟩) +
            x.1 ⟨v₀, Finset.mem_univ _⟩ = x.1 b
        have hb_eq : b.1 = b.1 0 • v₁ := by
          ext i; fin_cases i; simp [v₁]
        have hlin : f.linear b.1 = f b.1 - f v₀ := by
          have := f.linearMap_vsub b.1 v₀
          simpa only [vsub_eq_sub, v₀, sub_zero] using this
        have hlin1 : f.linear v₁ = f v₁ - f v₀ := by
          have := f.linearMap_vsub v₁ v₀
          simpa only [vsub_eq_sub, v₀, sub_zero] using this
        have h1 : f.linear b.1 = b.1 0 • (f v₁ - f v₀) := by
          conv_lhs => rw [hb_eq]
          rw [map_smul, hlin1]
        have hfb : f b.1 = b.1 0 • (f v₁ - f v₀) + f v₀ := by
          rw [← sub_add_cancel (f b.1) (f v₀), ← hlin, h1]
        rw [← hf ⟨v₁, Finset.mem_univ _⟩, ← hf ⟨v₀, Finset.mem_univ _⟩, ← hf b]
        exact hfb.symm
      right_inv := fun p => by
        apply Prod.ext <;> apply Subtype.ext
        · change (0 : ZMod 2) • (p.2.1 - p.1.1) + p.1.1 = p.1.1
          simp
        · change (1 : ZMod 2) • (p.2.1 - p.1.1) + p.1.1 = p.2.1
          simp }
  rw [homAff, Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, sq]

theorem affRank_F2_one : affRank (Finset.univ : Finset (V 1)) = 2 := by
  have h1 := homAff_univ (n := 1) (Finset.univ : Finset (V 1))
  have h2 := homAff_F2_one (Finset.univ : Finset (V 1))
  rw [pow_one] at h1
  rw [card_univ_V] at h2
  exact Nat.pow_right_injective (by decide : 1 < 2) (h1.symm.trans h2)

/-- Paper Lemma 1.10(a): `𝔽₂¹` is Sidorenko. -/
theorem isSidorenko_F2_one : IsSidorenko (Finset.univ : Finset (V 1)) := by
  intro n A
  rw [homAff_F2_one, affRank_F2_one, card_univ_V 1]
  exact le_rfl

/-! ### 3. Affinely Independent 3-Point Configuration Anchor (`indep3 ⊆ 𝔽₂²`) -/

def indep3 : Finset (V 2) := {0, ![1, 0], ![0, 1]}

theorem card_indep3 : indep3.card = 3 := by decide

theorem homAff_indep3 {n : ℕ} (A : Finset (V n)) : homAff indep3 A = A.card ^ 3 := by
  have hm0 : (0 : V 2) ∈ indep3 := by decide
  have hm1 : (![1, 0] : V 2) ∈ indep3 := by decide
  have hm2 : (![0, 1] : V 2) ∈ indep3 := by decide
  let eqv : {φ : ↥indep3 → V n // IsAffHom indep3 A φ} ≃ ↥A × ↥A × ↥A :=
    { toFun := fun x =>
        (⟨x.1 ⟨0, hm0⟩, x.2.1 _⟩, ⟨x.1 ⟨![1, 0], hm1⟩, x.2.1 _⟩, ⟨x.1 ⟨![0, 1], hm2⟩, x.2.1 _⟩)
      invFun := fun p =>
        let L : V 2 →ₗ[ZMod 2] V n :=
          { toFun := fun u => u 0 • (p.2.1.1 - p.1.1) + u 1 • (p.2.2.1 - p.1.1)
            map_add' := fun u w => by simp [add_smul]; abel
            map_smul' := fun c u => by simp [mul_smul, smul_add] }
        let f : V 2 →ᵃ[ZMod 2] V n :=
          { toFun := fun u => L u + p.1.1
            linear := L
            map_vadd' := fun q u => by simp only [vadd_eq_add, map_add, add_assoc] }
        ⟨fun b => f b.1,
         fun b => by
           have hb := b.2
           simp only [indep3, Finset.mem_insert, Finset.mem_singleton] at hb
           rcases hb with hb | hb | hb
           · change L b.1 + p.1.1 ∈ A
             rw [hb]; simp [L, p.1.2]
           · change L b.1 + p.1.1 ∈ A
             rw [hb]; simp [L, p.2.1.2]
           · change L b.1 + p.1.1 ∈ A
             rw [hb]; simp [L, p.2.2.2],
         f, fun _ => rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext b
        have hb := b.2
        simp only [indep3, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with hb | hb | hb
        · have hbeq : b = ⟨0, hm0⟩ := Subtype.ext hb
          rw [hbeq]; change (0 : ZMod 2) • _ + (0 : ZMod 2) • _ + x.1 ⟨0, hm0⟩ = x.1 ⟨0, hm0⟩; simp
        · have hbeq : b = ⟨![1, 0], hm1⟩ := Subtype.ext hb
          rw [hbeq]
          change (1 : ZMod 2) • (x.1 ⟨![1, 0], hm1⟩ - x.1 ⟨0, hm0⟩) + (0 : ZMod 2) • _ +
              x.1 ⟨0, hm0⟩ = x.1 ⟨![1, 0], hm1⟩
          simp
        · have hbeq : b = ⟨![0, 1], hm2⟩ := Subtype.ext hb
          rw [hbeq]
          change (0 : ZMod 2) • _ + (1 : ZMod 2) • (x.1 ⟨![0, 1], hm2⟩ - x.1 ⟨0, hm0⟩) +
              x.1 ⟨0, hm0⟩ = x.1 ⟨![0, 1], hm2⟩
          simp
      right_inv := fun p => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Subtype.ext
        · change (0 : ZMod 2) • _ + (0 : ZMod 2) • _ + p.1.1 = p.1.1; simp
        · change (1 : ZMod 2) • (p.2.1.1 - p.1.1) + (0 : ZMod 2) • _ + p.1.1 = p.2.1.1; simp
        · change (0 : ZMod 2) • _ + (1 : ZMod 2) • (p.2.2.1 - p.1.1) + p.1.1 = p.2.2.1; simp }
  rw [homAff, Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  ring

/-- `PROBLEM_SPEC.md` Section 8 Anchor: `affRank` of a 3-point affinely independent set is `3`. -/
theorem affRank_indep3 : affRank indep3 = 3 := by
  have h1 := homAff_univ (n := 1) indep3
  have h2 := homAff_indep3 (Finset.univ : Finset (V 1))
  rw [pow_one] at h1
  rw [card_univ_V] at h2
  exact Nat.pow_right_injective (by decide : 1 < 2) (h1.symm.trans h2)

theorem isSidorenko_indep3 : IsSidorenko indep3 := by
  intro n A
  rw [homAff_indep3, affRank_indep3, card_indep3]

/-! ### 4. 4-Circuit / `𝔽₂²` Sidorenko Anchor (Lemma 1.10(b) `k = 2` / Theorem 1.11) -/

theorem homAff_F2_two {n : ℕ} (A : Finset (V n)) :
    homAff (Finset.univ : Finset (V 2)) A =
      ∑ s : V n, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 := by
  classical
  let e00 : V 2 := 0
  let e10 : V 2 := ![1, 0]
  let e01 : V 2 := ![0, 1]
  let e11 : V 2 := ![1, 1]
  let Quad := {q : (V n × V n) × (V n × V n) //
    q.1 ∈ A ×ˢ A ∧ q.2 ∈ A ×ˢ A ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2}
  let eqv : {φ : ↥(Finset.univ : Finset (V 2)) → V n // IsAffHom Finset.univ A φ} ≃ Quad :=
    { toFun := fun x =>
        let a00 := x.1 ⟨e00, Finset.mem_univ _⟩
        let a10 := x.1 ⟨e10, Finset.mem_univ _⟩
        let a01 := x.1 ⟨e01, Finset.mem_univ _⟩
        let a11 := x.1 ⟨e11, Finset.mem_univ _⟩
        ⟨((a00, a11), (a10, a01)),
         Finset.mem_product.mpr ⟨x.2.1 _, x.2.1 _⟩,
         Finset.mem_product.mpr ⟨x.2.1 _, x.2.1 _⟩,
         by
           let f := x.2.2.choose
           have hf : ∀ z : ↥(Finset.univ : Finset (V 2)), f z.1 = x.1 z := x.2.2.choose_spec
           change x.1 ⟨e00, _⟩ + x.1 ⟨e11, _⟩ = x.1 ⟨e10, _⟩ + x.1 ⟨e01, _⟩
           rw [← hf ⟨e00, _⟩, ← hf ⟨e11, _⟩, ← hf ⟨e10, _⟩, ← hf ⟨e01, _⟩]
           have he11 : e11 = e10 + e01 := by ext i; fin_cases i <;> decide
           have hl1 : f.linear e10 = f e10 + f e00 := by
             have := f.linearMap_vsub e10 e00
             simpa only [vsub_eq_sub, e00, sub_zero, zmod2_sub_eq_add] using this
           have hl2 : f.linear e01 = f e01 + f e00 := by
             have := f.linearMap_vsub e01 e00
             simpa only [vsub_eq_sub, e00, sub_zero, zmod2_sub_eq_add] using this
           have hl3 : f.linear e11 = f e11 + f e00 := by
             have := f.linearMap_vsub e11 e00
             simpa only [vsub_eq_sub, e00, sub_zero, zmod2_sub_eq_add] using this
           have hsum : f e11 + f e00 = (f e10 + f e00) + (f e01 + f e00) := by
             rw [← hl1, ← hl2, ← hl3, he11, map_add]
           ext i
           have hi := congrFun hsum i
           exact (by decide : ∀ u0 u11 u10 u01 : ZMod 2,
             u11 + u0 = (u10 + u0) + (u01 + u0) → u0 + u11 = u10 + u01)
             (f e00 i) (f e11 i) (f e10 i) (f e01 i) hi⟩
      invFun := fun q =>
        let a00 := q.1.1.1
        let a11 := q.1.1.2
        let a10 := q.1.2.1
        let a01 := q.1.2.2
        let L : V 2 →ₗ[ZMod 2] V n :=
          { toFun := fun u => u 0 • (a10 - a00) + u 1 • (a01 - a00)
            map_add' := fun u w => by simp [add_smul]; abel
            map_smul' := fun c u => by simp [mul_smul, smul_add] }
        let f : V 2 →ᵃ[ZMod 2] V n :=
          { toFun := fun u => L u + a00
            linear := L
            map_vadd' := fun p u => by simp only [vadd_eq_add, map_add, add_assoc] }
        have hf00 : f e00 = a00 := by change L e00 + a00 = a00; simp [L, e00]
        have hf10 : f e10 = a10 := by change L e10 + a00 = a10; simp [L, e10]
        have hf01 : f e01 = a01 := by change L e01 + a00 = a01; simp [L, e01]
        have hf11 : f e11 = a11 := by
          change (1 : ZMod 2) • (a10 - a00) + (1 : ZMod 2) • (a01 - a00) + a00 = a11
          simp only [one_smul, zmod2_sub_eq_add]
          have hq : a00 + a11 = a10 + a01 := q.2.2.2
          ext i
          have hi := congrFun hq i
          exact (by decide : ∀ u0 u11 u10 u01 : ZMod 2,
            u0 + u11 = u10 + u01 → (u10 + u0) + (u01 + u0) + u0 = u11)
            (a00 i) (a11 i) (a10 i) (a01 i) hi
        ⟨fun b => f b.1,
         fun b => by
           change f b.1 ∈ A
           rcases (by decide : ∀ u : V 2, u = 0 ∨ u = ![1, 0] ∨ u = ![0, 1] ∨ u = ![1, 1]) b.1 with
             hbe | hbe | hbe | hbe
           · rw [hbe]; exact hf00 ▸ (Finset.mem_product.mp q.2.1).1
           · rw [hbe]; exact hf10 ▸ (Finset.mem_product.mp q.2.2.1).1
           · rw [hbe]; exact hf01 ▸ (Finset.mem_product.mp q.2.2.1).2
           · rw [hbe]; exact hf11 ▸ (Finset.mem_product.mp q.2.1).2,
         f, fun _ => rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext b
        let f := x.2.2.choose
        have hf : ∀ z : ↥(Finset.univ : Finset (V 2)), f z.1 = x.1 z := x.2.2.choose_spec
        change b.1 0 • (x.1 ⟨e10, _⟩ - x.1 ⟨e00, _⟩) + b.1 1 • (x.1 ⟨e01, _⟩ - x.1 ⟨e00, _⟩) +
            x.1 ⟨e00, _⟩ = x.1 b
        rw [← hf ⟨e10, _⟩, ← hf ⟨e00, _⟩, ← hf ⟨e01, _⟩, ← hf b]
        have hb_eq : b.1 = b.1 0 • e10 + b.1 1 • e01 := by
          ext i; fin_cases i <;> simp [e10, e01]
        have hl1 : f.linear e10 = f e10 - f e00 := by
          have := f.linearMap_vsub e10 e00
          simpa only [vsub_eq_sub, e00, sub_zero] using this
        have hl2 : f.linear e01 = f e01 - f e00 := by
          have := f.linearMap_vsub e01 e00
          simpa only [vsub_eq_sub, e00, sub_zero] using this
        have hlb : f.linear b.1 = f b.1 - f e00 := by
          have := f.linearMap_vsub b.1 e00
          simpa only [vsub_eq_sub, e00, sub_zero] using this
        have hlin : f b.1 - f e00 = b.1 0 • (f e10 - f e00) + b.1 1 • (f e01 - f e00) := by
          rw [← hlb]
          conv_lhs => rw [hb_eq]
          rw [map_add, map_smul, map_smul, hl1, hl2]
        rw [← hlin, sub_add_cancel]
      right_inv := fun q => by
        apply Subtype.ext
        apply Prod.ext <;> apply Prod.ext
        · change (0 : ZMod 2) • _ + (0 : ZMod 2) • _ + q.1.1.1 = q.1.1.1; simp
        · change (1 : ZMod 2) • (q.1.2.1 - q.1.1.1) + (1 : ZMod 2) • (q.1.2.2 - q.1.1.1) +
              q.1.1.1 = q.1.1.2
          simp only [one_smul, zmod2_sub_eq_add]
          have hq : q.1.1.1 + q.1.1.2 = q.1.2.1 + q.1.2.2 := q.2.2.2
          ext i
          have hi := congrFun hq i
          exact (by decide : ∀ u0 u11 u10 u01 : ZMod 2,
            u0 + u11 = u10 + u01 → (u10 + u0) + (u01 + u0) + u0 = u11)
            (q.1.1.1 i) (q.1.1.2 i) (q.1.2.1 i) (q.1.2.2 i) hi
        · change (1 : ZMod 2) • (q.1.2.1 - q.1.1.1) + (0 : ZMod 2) • _ + q.1.1.1 = q.1.2.1; simp
        · change (0 : ZMod 2) • _ + (1 : ZMod 2) • (q.1.2.2 - q.1.1.1) + q.1.1.1 = q.1.2.2; simp }
  rw [homAff, Nat.card_congr eqv, Nat.card_eq_fintype_card]
  let Sset : Finset ((V n × V n) × (V n × V n)) :=
    ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  have hcardQ : Fintype.card Quad = Sset.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun q => ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.2.1, q.2.2.1⟩, q.2.2.2⟩⟩
        invFun := fun q =>
          have hm := Finset.mem_filter.mp q.2
          have hp := Finset.mem_product.mp hm.1
          ⟨q.1, hp.1, hp.2, hm.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcardQ]
  let fib (s : V n) : Finset (V n × V n) := (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have hpart : Sset = Finset.univ.biUnion (fun s : V n => fib s ×ˢ fib s) := by
    ext q
    simp only [Sset, fib, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, heq⟩
      exact ⟨q.1.1 + q.1.2, ⟨hq1, rfl⟩, ⟨hq2, heq.symm⟩⟩
    · rintro ⟨s, ⟨hq1, hs1⟩, ⟨hq2, hs2⟩⟩
      exact ⟨⟨hq1, hq2⟩, hs1.trans hs2.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_product, sq]
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hs1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hs2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    exact hne (hs1.symm.trans hs2)

theorem affRank_F2_two : affRank (Finset.univ : Finset (V 2)) = 3 := by
  have h1 := homAff_univ (n := 1) (Finset.univ : Finset (V 2))
  have h2 := homAff_F2_two (Finset.univ : Finset (V 1))
  rw [pow_one] at h1
  have hval : ∑ s : V 1, (((Finset.univ : Finset (V 1)) ×ˢ Finset.univ).filter
      (fun p => p.1 + p.2 = s)).card ^ 2 = 2 ^ 3 := by decide
  rw [hval] at h2
  exact Nat.pow_right_injective (by decide : 1 < 2) (h1.symm.trans h2)

/-- Paper Lemma 1.10(b) (`k = 2`) & Theorem 1.11: `𝔽₂²` (`C_4`) is Sidorenko. -/
theorem isSidorenko_F2_two : IsSidorenko (Finset.univ : Finset (V 2)) := by
  classical
  intro n A
  rw [homAff_F2_two, affRank_F2_two, card_univ_V 2]
  let fib (s : V n) : ℕ := ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card
  have hsum : ∑ s : V n, fib s = A.card ^ 2 := by
    have hbi : A ×ˢ A = Finset.univ.biUnion (fun s : V n => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)) := by
      ext p
      simp
    have hc := congrArg Finset.card hbi
    rw [Finset.card_product, ← sq, Finset.card_biUnion] at hc
    · exact hc.symm
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (Finset.univ : Finset (V n)) (fun _ => 1) fib
  simp only [one_mul, one_pow, Finset.sum_const, card_univ_V, smul_eq_mul, mul_one] at hcs
  rw [hsum, ← pow_mul] at hcs
  change A.card ^ 4 * (2 ^ n) ^ 3 ≤ (∑ s : V n, fib s ^ 2) * (2 ^ n) ^ 4
  calc
    A.card ^ 4 * (2 ^ n) ^ 3 ≤ (2 ^ n * ∑ s : V n, fib s ^ 2) * (2 ^ n) ^ 3 :=
      Nat.mul_le_mul_right ((2 ^ n) ^ 3) hcs
    _ = (∑ s : V n, fib s ^ 2) * (2 ^ n) ^ 4 := by ring

end FredericksonYepremyan230813489C112.SpecSanity
