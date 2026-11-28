import FredericksonYepremyan.Statement

/-!
# Sharp Size-Minimality: Every Affine Configuration on at Most 6 Points Over `𝔽₂` Is Sidorenko

Proves `isSidorenko_of_card_le_six : ∀ {m : ℕ} (B : Finset (V m)), B.card ≤ 6 → IsSidorenko B`,
showing that the 7-point punctured 3-cube `B₇ = 𝔽₂³ \ {p*}` has the minimum possible cardinality
among all non-Sidorenko affine configurations over `𝔽₂`.
-/

namespace FredericksonYepremyan230813489C112

namespace MinSizeInternal

section Moments

lemma zmod2_add_self {n : ℕ} (x : V n) : x + x = 0 := by
  ext i
  have h : (2 : ZMod 2) = 0 := rfl
  calc x i + x i = 2 * x i := (two_mul (x i)).symm
    _ = 0 := by rw [h, zero_mul]

lemma zmod2_neg_eq_self {n : ℕ} (x : V n) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact zmod2_add_self x

lemma zmod2_sub_eq_add {n : ℕ} (x y : V n) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq_self]

lemma card_V (n : ℕ) : Fintype.card (V n) = 2 ^ n := by
  simp [V]

/-- Discrete Cauchy-Schwarz on `ℕ` via pairwise squares over `ℤ`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ a ∈ s, ∑ b ∈ s, ((f a : ℤ) - (f b : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp : (∑ a ∈ s, ∑ b ∈ s, ((f a : ℤ) - (f b : ℤ)) ^ 2) =
      2 * (s.card : ℤ) * (∑ a ∈ s, (f a : ℤ) ^ 2) - 2 * (∑ a ∈ s, (f a : ℤ)) ^ 2 := by
    have h1 : ∀ a ∈ s, (∑ b ∈ s, ((f a : ℤ) - (f b : ℤ)) ^ 2) =
        (s.card : ℤ) * (f a : ℤ) ^ 2 - 2 * (f a : ℤ) * (∑ b ∈ s, (f b : ℤ)) +
          ∑ b ∈ s, (f b : ℤ) ^ 2 := by
      intro a _
      have : (∑ b ∈ s, ((f a : ℤ) - (f b : ℤ)) ^ 2) =
          ∑ b ∈ s, (((f a : ℤ) ^ 2 - 2 * (f a : ℤ) * (f b : ℤ)) + (f b : ℤ) ^ 2) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmul : (∑ x ∈ s, 2 * (f x : ℤ) * ∑ b ∈ s, (f b : ℤ)) =
        2 * (∑ a ∈ s, (f a : ℤ)) ^ 2 := by
      calc (∑ x ∈ s, 2 * (f x : ℤ) * ∑ b ∈ s, (f b : ℤ))
          = ∑ x ∈ s, (f x : ℤ) * (2 * ∑ b ∈ s, (f b : ℤ)) :=
            Finset.sum_congr rfl fun x _ => by ring
        _ = (∑ x ∈ s, (f x : ℤ)) * (2 * ∑ b ∈ s, (f b : ℤ)) := (Finset.sum_mul _ _ _).symm
        _ = 2 * (∑ a ∈ s, (f a : ℤ)) ^ 2 := by ring
    rw [hmul]
    ring
  rw [hexp] at hnonneg
  have h2 : (∑ a ∈ s, (f a : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ a ∈ s, (f a : ℤ) ^ 2 := by linarith
  exact_mod_cast h2

/-- Discrete Chebyshev/Hölder `p = 3` on `ℕ`: `(∑ f)^3 ≤ |s|^2 * ∑ f^3`. -/
lemma cube_sum_le_sq_card_mul_sum_cube {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 3 ≤ s.card ^ 2 * ∑ x ∈ s, f x ^ 3 := by
  have hnonneg : (0 : ℤ) ≤
      ∑ a ∈ s, ∑ b ∈ s, ((f a : ℤ) + (f b : ℤ)) * ((f a : ℤ) - (f b : ℤ)) ^ 2 := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    exact mul_nonneg (by positivity) (sq_nonneg _)
  have hexp : (∑ a ∈ s, ∑ b ∈ s, ((f a : ℤ) + (f b : ℤ)) * ((f a : ℤ) - (f b : ℤ)) ^ 2) =
      2 * (s.card : ℤ) * (∑ a ∈ s, (f a : ℤ) ^ 3) -
        2 * (∑ a ∈ s, (f a : ℤ) ^ 2) * (∑ b ∈ s, (f b : ℤ)) := by
    have h1 : ∀ a ∈ s,
        (∑ b ∈ s, ((f a : ℤ) + (f b : ℤ)) * ((f a : ℤ) - (f b : ℤ)) ^ 2) =
        ((s.card : ℤ) * (f a : ℤ) ^ 3 - (f a : ℤ) ^ 2 * (∑ b ∈ s, (f b : ℤ)) -
          (f a : ℤ) * (∑ b ∈ s, (f b : ℤ) ^ 2)) + ∑ b ∈ s, (f b : ℤ) ^ 3 := by
      intro a _
      have : (∑ b ∈ s, ((f a : ℤ) + (f b : ℤ)) * ((f a : ℤ) - (f b : ℤ)) ^ 2) =
          ∑ b ∈ s, (((f a : ℤ) ^ 3 - (f a : ℤ) ^ 2 * (f b : ℤ) -
            (f a : ℤ) * (f b : ℤ) ^ 2) + (f b : ℤ) ^ 3) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp] at hnonneg
  have hcheb_z : (∑ a ∈ s, (f a : ℤ) ^ 2) * (∑ b ∈ s, (f b : ℤ)) ≤
      (s.card : ℤ) * ∑ a ∈ s, (f a : ℤ) ^ 3 := by linarith
  have hcheb : (∑ a ∈ s, f a ^ 2) * (∑ b ∈ s, f b) ≤ s.card * ∑ a ∈ s, f a ^ 3 := by
    exact_mod_cast hcheb_z
  have hcs := sq_sum_le_card_mul_sum_sq s f
  calc (∑ x ∈ s, f x) ^ 3
      = (∑ x ∈ s, f x) ^ 2 * (∑ x ∈ s, f x) := by ring
    _ ≤ (s.card * ∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, f x) := Nat.mul_le_mul_right _ hcs
    _ = s.card * ((∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, f x)) := by ring
    _ ≤ s.card * (s.card * ∑ x ∈ s, f x ^ 3) := Nat.mul_le_mul_left _ hcheb
    _ = s.card ^ 2 * ∑ x ∈ s, f x ^ 3 := by ring

/-- Representation count `r2 A s = #{x ∈ A | x + s ∈ A}`. -/
def r2 {n : ℕ} (A : Finset (V n)) (s : V n) : ℕ :=
  (A.filter fun x => x + s ∈ A).card

lemma sum_r2 {n : ℕ} (A : Finset (V n)) :
    (∑ s : V n, r2 A s) = A.card ^ 2 := by
  classical
  unfold r2
  have hswap : (∑ s : V n, (A.filter fun x => x + s ∈ A).card) =
      ∑ x ∈ A, (Finset.univ.filter fun s : V n => x + s ∈ A).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hrow : ∀ x ∈ A, (Finset.univ.filter fun s : V n => x + s ∈ A).card = A.card := by
    intro x _
    refine Finset.card_bij (fun s _ => x + s) (fun s hs => (Finset.mem_filter.mp hs).2) ?_ ?_
    · intro s₁ _ s₂ _ h
      exact add_left_cancel h
    · intro y hy
      refine ⟨x + y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← add_assoc, zmod2_add_self, zero_add]; exact hy
      · rw [← add_assoc, zmod2_add_self, zero_add]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, sq]

/-- `C_4` Sidorenko core: `|A|^4 ≤ 2^n * #{(x, y, z) ∈ A^3 : x + y + z ∈ A}`. -/
lemma c4_core {n : ℕ} (A : Finset (V n)) :
    A.card ^ 4 ≤ 2 ^ n *
      ((A ×ˢ (A ×ˢ A)).filter fun t => t.1 + t.2.1 + t.2.2 ∈ A).card := by
  classical
  have hcount : ((A ×ˢ (A ×ˢ A)).filter fun t => t.1 + t.2.1 + t.2.2 ∈ A).card =
      ∑ s : V n, r2 A s ^ 2 := by
    have hsq : ∀ s : V n, r2 A s ^ 2 =
        ((A ×ˢ A).filter fun p => p.1 + s ∈ A ∧ p.2 + s ∈ A).card := by
      intro s
      rw [sq, r2, ← Finset.card_product]
      refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp [Finset.mem_product, Finset.mem_filter, and_left_comm, and_assoc]
    simp_rw [hsq]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun t _ => ⟨t.1 + t.2.1, (t.1, t.2.2)⟩) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htp, hsum⟩
      rcases Finset.mem_product.mp htp with ⟨hx, htp2⟩
      rcases Finset.mem_product.mp htp2 with ⟨hy, hz⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hz⟩, ?_, ?_⟩⟩
      · rw [← add_assoc, zmod2_add_self, zero_add]; exact hy
      · have : t.2.2 + (t.1 + t.2.1) = t.1 + t.2.1 + t.2.2 := by abel
        rw [this]; exact hsum
    · intro t₁ _ t₂ _ h
      rcases t₁ with ⟨x₁, y₁, z₁⟩
      rcases t₂ with ⟨x₂, y₂, z₂⟩
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
      rcases h with ⟨hs, hx, hz⟩
      subst hx; subst hz
      have hy : y₁ = y₂ := add_left_cancel hs
      subst hy; rfl
    · intro ⟨s, x, z⟩ h
      rcases Finset.mem_sigma.mp h with ⟨_, hf⟩
      rcases Finset.mem_filter.mp hf with ⟨hxz, hxs, hzs⟩
      rcases Finset.mem_product.mp hxz with ⟨hx, hz⟩
      refine ⟨(x, (x + s, z)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hxs, hz⟩⟩, ?_⟩, ?_⟩
      · have : x + (x + s) + z = z + s := by
          rw [← add_assoc, zmod2_add_self, zero_add, add_comm]
        rw [this]; exact hzs
      · simp [← add_assoc, zmod2_add_self]
  rw [hcount]
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (V n)) (r2 A)
  rw [Finset.card_univ, card_V, sum_r2] at hcs
  calc A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
    _ ≤ 2 ^ n * ∑ x : V n, r2 A x ^ 2 := hcs

/-- `B_6 = M(K_{2,3})` Sidorenko core: `|A|^6 ≤ (2^n)^2 * ∑_s r2(A, s)^3`. -/
lemma b6_core {n : ℕ} (A : Finset (V n)) :
    A.card ^ 6 ≤ (2 ^ n) ^ 2 * ∑ s : V n, r2 A s ^ 3 := by
  have hhold := cube_sum_le_sq_card_mul_sum_cube (Finset.univ : Finset (V n)) (r2 A)
  rw [Finset.card_univ, card_V, sum_r2] at hhold
  calc A.card ^ 6 = (A.card ^ 2) ^ 3 := by ring
    _ ≤ (2 ^ n) ^ 2 * ∑ x : V n, r2 A x ^ 3 := hhold

/-- Triple-sum count `r3 A s = #{(x, y) ∈ A^2 | x + y + s ∈ A}` (`x + y + z = s` with `x,y,z ∈ A`). -/
def r3 {n : ℕ} (A : Finset (V n)) (s : V n) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 + p.2 + s ∈ A).card

lemma sum_r3 {n : ℕ} (A : Finset (V n)) :
    (∑ s : V n, r3 A s) = A.card ^ 3 := by
  classical
  unfold r3
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hrow : ∀ p ∈ A ×ˢ A, (∑ s : V n, if p.1 + p.2 + s ∈ A then 1 else 0) = A.card := by
    intro p _
    simp_rw [← Finset.card_filter]
    refine Finset.card_bij (fun s _ => p.1 + p.2 + s) (fun s hs => (Finset.mem_filter.mp hs).2) ?_ ?_
    · intro s₁ _ s₂ _ h; exact add_left_cancel h
    · intro y hy
      refine ⟨p.1 + p.2 + y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← add_assoc, zmod2_add_self, zero_add]; exact hy
      · rw [← add_assoc, zmod2_add_self, zero_add]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_product, smul_eq_mul]
  ring

/-- `C_6` Sidorenko core: `|A|^6 ≤ 2^n * ∑_s r3(A, s)^2`. -/
lemma c6_core {n : ℕ} (A : Finset (V n)) :
    A.card ^ 6 ≤ 2 ^ n * ∑ s : V n, r3 A s ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (V n)) (r3 A)
  rw [Finset.card_univ, card_V, sum_r3] at hcs
  calc A.card ^ 6 = (A.card ^ 3) ^ 2 := by ring
    _ ≤ 2 ^ n * ∑ x : V n, r3 A x ^ 2 := hcs

end Moments

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

lemma nsmul_two_V {n : ℕ} (x : V n) : 2 • x = 0 := by
  rw [two_nsmul, zmod2_add_self]

lemma nsmul_three_V {n : ℕ} (x : V n) : 3 • x = x := by
  calc 3 • x = 2 • x + x := succ_nsmul x 2
    _ = 0 + x := by rw [nsmul_two_V]
    _ = x := zero_add x

lemma nsmul_four_V {n : ℕ} (x : V n) : 4 • x = 0 := by
  calc 4 • x = 3 • x + x := succ_nsmul x 3
    _ = x + x := by rw [nsmul_three_V]
    _ = 0 := zmod2_add_self x

/-- The empty configuration is Sidorenko. -/
lemma isSidorenko_empty (m : ℕ) : IsSidorenko (∅ : Finset (V m)) := by
  intro n A
  have hrank : affRank (∅ : Finset (V m)) = 0 := by simp [affRank]
  rw [hrank, Finset.card_empty, pow_zero, pow_zero, mul_one, mul_one]
  let φ₀ : ↥(∅ : Finset (V m)) → V n := fun _ => 0
  have hφ₀ : IsAffHom (∅ : Finset (V m)) A φ₀ := by
    refine ⟨fun b => False.elim (Finset.notMem_empty b.1 b.2), ?_⟩
    exact ⟨AffineMap.const (ZMod 2) (V m) 0, fun b => False.elim (Finset.notMem_empty b.1 b.2)⟩
  have : Finite {φ : ↥(∅ : Finset (V m)) → V n // IsAffHom ∅ A φ} := Subtype.finite
  have : Nonempty {φ : ↥(∅ : Finset (V m)) → V n // IsAffHom ∅ A φ} := ⟨⟨φ₀, hφ₀⟩⟩
  exact Nat.succ_le_of_lt Nat.card_pos

/-- Normalized linear-map model on `V d` for `0 ∈ S` spanning `V d`. -/
noncomputable def homLinear {d n : ℕ} (S : Finset (V d)) (A : Finset (V n)) : ℕ :=
  Nat.card { p : V n × (V d →ₗ[ZMod 2] V n) // ∀ s ∈ S, p.1 + p.2 s ∈ A }

/-- Every nonempty `B : Finset (V m)` reduces to `S : Finset (V d)` (`affRank B = d + 1`)
with `0 ∈ S`, `S.card = B.card`, `span S = ⊤`, and `homAff B A = homLinear S A`. -/
lemma exists_std_model {m : ℕ} (B : Finset (V m)) (hB : B.Nonempty) :
    ∃ (d : ℕ) (S : Finset (V d)),
      affRank B = d + 1 ∧
      S.card = B.card ∧
      (0 : V d) ∈ S ∧
      Submodule.span (ZMod 2) (S : Set (V d)) = ⊤ ∧
      ∀ (n : ℕ) (A : Finset (V n)), homAff B A = homLinear S A := by
  classical
  rcases hB with ⟨b₀, hb₀⟩
  let W : Submodule (ZMod 2) (V m) := vectorSpan (ZMod 2) (B : Set (V m))
  let d : ℕ := Module.finrank (ZMod 2) W
  have hrank : affRank B = d + 1 := by
    have hne : B ≠ ∅ := Finset.ne_empty_of_mem hb₀
    simp [affRank, hne, W, d]
  obtain ⟨e⟩ : Nonempty (W ≃ₗ[ZMod 2] V d) := ⟨(Module.finBasis (ZMod 2) W).equivFun⟩
  have hmemW : ∀ x ∈ B, x - b₀ ∈ W := fun x hx => by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan (ZMod 2) hx hb₀
  let toS : ↥B → V d := fun b => e ⟨b.1 - b₀, hmemW b.1 b.2⟩
  have htoS_inj : Function.Injective toS := by
    intro b₁ b₂ h
    have hw := e.injective h
    have hv : b₁.1 - b₀ = b₂.1 - b₀ := congrArg Subtype.val hw
    exact Subtype.ext (sub_left_injective hv)
  let S : Finset (V d) := Finset.univ.image toS
  have hScard : S.card = B.card := by
    rw [Finset.card_image_of_injective _ htoS_inj, Finset.card_univ, Fintype.card_coe]
  have h0_toS : toS ⟨b₀, hb₀⟩ = 0 := by
    change e ⟨b₀ - b₀, _⟩ = 0
    have hz : (⟨b₀ - b₀, hmemW b₀ hb₀⟩ : W) = 0 := Subtype.ext (sub_self b₀)
    rw [hz, map_zero]
  have h0 : (0 : V d) ∈ S := by
    rw [← h0_toS]
    exact Finset.mem_image_of_mem toS (Finset.mem_univ _)
  have hspan : Submodule.span (ZMod 2) (S : Set (V d)) = ⊤ := by
    rw [eq_top_iff]
    let M : Submodule (ZMod 2) (V d) := Submodule.span (ZMod 2) (S : Set (V d))
    let P : Submodule (ZMod 2) (V m) := (M.comap e.toLinearMap).map W.subtype
    have hsub : ((fun x : V m => x -ᵥ b₀) '' (B : Set (V m))) ⊆ (P : Set (V m)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxB : x ∈ B := hx
      let wx : W := ⟨x - b₀, hmemW x hxB⟩
      have hewx : e wx ∈ S := Finset.mem_image_of_mem toS (Finset.mem_univ ⟨x, hxB⟩)
      have hM : e wx ∈ M := Submodule.subset_span hewx
      exact ⟨wx, hM, vsub_eq_sub x b₀⟩
    have hWle : W ≤ P := by
      have hvs : W = Submodule.span (ZMod 2) ((fun x : V m => x -ᵥ b₀) '' (B : Set (V m))) :=
        vectorSpan_eq_span_vsub_set_right (ZMod 2) hb₀
      rw [hvs]
      exact Submodule.span_le.mpr hsub
    intro v _
    let w : W := e.symm v
    rcases hWle w.2 with ⟨w', hw'M, hw'eq⟩
    have hww : w' = w := Subtype.ext hw'eq
    rw [hww] at hw'M
    have hew : e w = v := e.apply_symm_apply v
    exact hew ▸ hw'M
  have daffine_eval : ∀ {n : ℕ} (f : V m →ᵃ[ZMod 2] V n) (b : ↥B),
      f b₀ + ((f.linear.comp W.subtype).comp e.symm.toLinearMap) (toS b) = f b.1 := by
    intro n f b
    have h1 : ((f.linear.comp W.subtype).comp e.symm.toLinearMap) (toS b) = f.linear (b.1 - b₀) := by
      change f.linear (W.subtype (e.symm (e ⟨b.1 - b₀, hmemW b.1 b.2⟩))) = f.linear (b.1 - b₀)
      rw [e.symm_apply_apply]
      rfl
    rw [h1]
    have hvadd : b.1 = (b.1 -ᵥ b₀) +ᵥ b₀ := (vsub_vadd b.1 b₀).symm
    conv_rhs => rw [hvadd, AffineMap.map_vadd]
    change f b₀ + f.linear (b.1 - b₀) = f.linear (b.1 - b₀) + f b₀
    exact add_comm _ _
  refine ⟨d, S, hrank, hScard, h0, hspan, fun n A => ?_⟩
  unfold homAff homLinear
  let toMap : {φ : ↥B → V n // IsAffHom B A φ} →
      { p : V n × (V d →ₗ[ZMod 2] V n) // ∀ s ∈ S, p.1 + p.2 s ∈ A } :=
    fun ⟨φ, hφA, hex⟩ =>
      let f := Classical.choose hex
      ⟨(φ ⟨b₀, hb₀⟩, (f.linear.comp W.subtype).comp e.symm.toLinearMap), by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨b, _, rfl⟩
        have hf : ∀ b' : ↥B, f b'.1 = φ b' := Classical.choose_spec hex
        rw [← hf ⟨b₀, hb₀⟩, daffine_eval f b, hf b]
        exact hφA b⟩
  let invMap : { p : V n × (V d →ₗ[ZMod 2] V n) // ∀ s ∈ S, p.1 + p.2 s ∈ A } →
      {φ : ↥B → V n // IsAffHom B A φ} :=
    fun ⟨p, hp⟩ =>
      ⟨fun b => p.1 + p.2 (toS b), by
        refine ⟨fun b => hp (toS b) (Finset.mem_image_of_mem toS (Finset.mem_univ b)), ?_⟩
        rcases LinearMap.exists_extend (p.2.comp e.toLinearMap) with ⟨G, hG⟩
        let f : V m →ᵃ[ZMod 2] V n :=
          G.toAffineMap + AffineMap.const (ZMod 2) (V m) (p.1 - G b₀)
        refine ⟨f, fun b => ?_⟩
        have hGb : G (b.1 - b₀) = p.2 (toS b) := LinearMap.congr_fun hG ⟨b.1 - b₀, hmemW b.1 b.2⟩
        calc f b.1 = G b.1 + (p.1 - G b₀) := rfl
          _ = p.1 + (G b.1 - G b₀) := by abel
          _ = p.1 + G (b.1 - b₀) := by rw [map_sub]
          _ = p.1 + p.2 (toS b) := by rw [hGb]⟩
  refine Nat.card_congr
    { toFun := toMap
      invFun := invMap
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨φ, hφA, hex⟩
    apply Subtype.ext
    funext b
    let f := Classical.choose hex
    have hf : ∀ b' : ↥B, f b'.1 = φ b' := Classical.choose_spec hex
    change φ ⟨b₀, hb₀⟩ + ((f.linear.comp W.subtype).comp e.symm.toLinearMap) (toS b) = φ b
    rw [← hf ⟨b₀, hb₀⟩, daffine_eval f b, hf b]
  · intro q
    rcases q with ⟨⟨x, L⟩, hp⟩
    apply Subtype.ext
    have hinv_val : ∀ b : ↥B, (invMap ⟨(x, L), hp⟩).1 b = x + L (toS b) := fun _ => rfl
    let hex := (invMap ⟨(x, L), hp⟩).2.2
    let f := Classical.choose hex
    have hf : ∀ b' : ↥B, f b'.1 = x + L (toS b') := Classical.choose_spec hex
    have hx : x + L (toS ⟨b₀, hb₀⟩) = x := by rw [h0_toS, map_zero, add_zero]
    refine Prod.ext hx ?_
    let L' : V d →ₗ[ZMod 2] V n := (f.linear.comp W.subtype).comp e.symm.toLinearMap
    change L' = L
    have hagree : (S : Set (V d)) ⊆ (LinearMap.eqLocus L' L : Set (V d)) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨b, _, rfl⟩
      change L' (toS b) = L (toS b)
      have hL' : x + L' (toS b) = x + L (toS b) := by
        calc x + L' (toS b) = f b₀ + L' (toS b) := by rw [hf ⟨b₀, hb₀⟩, hx]
          _ = f b.1 := daffine_eval f b
          _ = x + L (toS b) := hf b
      exact add_left_cancel hL'
    have htop : (⊤ : Submodule (ZMod 2) (V d)) ≤ LinearMap.eqLocus L' L := by
      rw [← hspan]
      exact Submodule.span_le.mpr hagree
    apply LinearMap.ext
    intro v
    exact htop Submodule.mem_top

lemma span_erase_zero_eq_top {d : ℕ} {S : Finset (V d)}
    (hspan : Submodule.span (ZMod 2) (S : Set (V d)) = ⊤) :
    Submodule.span (ZMod 2) ((S.erase 0 : Finset (V d)) : Set (V d)) = ⊤ := by
  classical
  rw [eq_top_iff, ← hspan]
  refine Submodule.span_le.mpr ?_
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; exact Submodule.zero_mem _
  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, hx⟩))

/-- Corank 0 (`(S.erase 0).card = d`): `homLinear S A = A.card ^ S.card`. -/
lemma corank_zero_sidorenko {d n : ℕ} (S : Finset (V d)) (A : Finset (V n))
    (h0 : (0 : V d) ∈ S)
    (hspan : Submodule.span (ZMod 2) (S : Set (V d)) = ⊤)
    (hcard : (S.erase 0).card = d) :
    A.card ^ S.card * (2 ^ n) ^ (d + 1) ≤ homLinear S A * (2 ^ n) ^ S.card := by
  classical
  let S₀ : Finset (V d) := S.erase 0
  have hspan0 : Submodule.span (ZMod 2) (S₀ : Set (V d)) = ⊤ := span_erase_zero_eq_top hspan
  have hScard : S.card = d + 1 := by
    have := Finset.card_erase_add_one h0
    omega
  obtain ⟨ℬ, hℬ⟩ : ∃ ℬ : Module.Basis ↥S₀ (ZMod 2) (V d), ∀ t : ↥S₀, ℬ t = t.1 :=
    ⟨basisOfTopLeSpanOfCardEqFinrank (Subtype.val : ↥S₀ → V d)
      (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hspan0])
      (by rw [Fintype.card_coe, hcard, Module.finrank_fin_fun]),
     fun t => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) t⟩
  have hhom : homLinear S A = A.card ^ S.card := by
    unfold homLinear
    have heq : Nat.card { p : V n × (V d →ₗ[ZMod 2] V n) // ∀ s ∈ S, p.1 + p.2 s ∈ A } =
        Nat.card (↥A × (↥S₀ → ↥A)) := by
      refine Nat.card_congr ?_
      refine
        { toFun := fun ⟨⟨x, L⟩, hp⟩ =>
            (⟨x, by simpa using hp 0 h0⟩,
             fun t => ⟨x + L t.1, hp t.1 (Finset.mem_of_mem_erase t.2)⟩)
          invFun := fun ⟨x, g⟩ =>
            ⟨(x.1, ℬ.constr (ZMod 2) fun t => x.1 + (g t).1), ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro s hs
        by_cases hs0 : s = 0
        · subst hs0; simp [x.2]
        · let t : ↥S₀ := ⟨s, Finset.mem_erase.mpr ⟨hs0, hs⟩⟩
          have ht : s = ℬ t := (hℬ t).symm
          rw [ht, ℬ.constr_basis, ← add_assoc, zmod2_add_self, zero_add]
          exact (g t).2
      · rintro ⟨⟨x, L⟩, hp⟩
        ext1
        refine Prod.ext rfl (ℬ.ext fun t => ?_)
        rw [ℬ.constr_basis, hℬ t, ← add_assoc, zmod2_add_self, zero_add]
      · rintro ⟨x, g⟩
        refine Prod.ext rfl (funext fun t => Subtype.ext ?_)
        dsimp only
        have ht : t.1 = ℬ t := (hℬ t).symm
        rw [ht, ℬ.constr_basis, ← add_assoc, zmod2_add_self, zero_add]
    rw [heq, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      hcard, hScard, pow_succ']
  rw [hhom, hScard]

/-- Corank 2 at `(d = 3, S.card = 6)`: every 6-subset of `V 3` containing `0` is `B_6 = M(K_{2,3})`. -/
lemma b6_v3_sidorenko {n : ℕ} (S : Finset (V 3)) (A : Finset (V n))
    (h0 : (0 : V 3) ∈ S) (hcard : S.card = 6) :
    A.card ^ S.card * (2 ^ n) ^ 4 ≤ homLinear S A * (2 ^ n) ^ S.card := by
  classical
  have hcompl_card : ((Finset.univ : Finset (V 3)) \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, card_V, hcard]
    norm_num
  rcases Finset.card_eq_two.mp hcompl_card with ⟨p, q, hpq, hcompl⟩
  have hp_not_S : p ∉ S := by
    have : p ∈ (Finset.univ : Finset (V 3)) \ S := by rw [hcompl]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hq_not_S : q ∉ S := by
    have : q ∈ (Finset.univ : Finset (V 3)) \ S := by rw [hcompl]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hp0 : p ≠ 0 := fun h => hp_not_S (h ▸ h0)
  have hq0 : q ≠ 0 := fun h => hq_not_S (h ▸ h0)
  let H : Finset (V 3) := {0, p, q, p + q}
  have hH_card : H.card ≤ 4 := by
    calc H.card ≤ ({p, q, p + q} : Finset (V 3)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({q, p + q} : Finset (V 3)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({p + q} : Finset (V 3)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  have hUH_pos : 0 < ((Finset.univ : Finset (V 3)) \ H).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ H),
      Finset.card_univ, card_V]
    omega
  rcases Finset.card_pos.mp hUH_pos with ⟨r, hr⟩
  have hr_not_H : r ∉ H := (Finset.mem_sdiff.mp hr).2
  have hr0 : r ≠ 0 := fun h => hr_not_H (by simp [H, h])
  have hrp : r ≠ p := fun h => hr_not_H (by simp [H, h])
  have hrq : r ≠ q := fun h => hr_not_H (by simp [H, h])
  have hrpq : r ≠ p + q := fun h => hr_not_H (by simp [H, h])
  let b₀ : V 3 := p + q
  let b₁ : V 3 := r
  let b₂ : V 3 := r + p
  let B3 := Pi.basisFun (ZMod 2) (Fin 3)
  let F : V 3 →ₗ[ZMod 2] V 3 := B3.constr (ZMod 2) ![b₀, b₁, b₂]
  have hF0 : F (B3 0) = b₀ := B3.constr_basis (ZMod 2) ![b₀, b₁, b₂] 0
  have hF1 : F (B3 1) = b₁ := B3.constr_basis (ZMod 2) ![b₀, b₁, b₂] 1
  have hF2 : F (B3 2) = b₂ := B3.constr_basis (ZMod 2) ![b₀, b₁, b₂] 2
  have hF_apply : ∀ c : V 3, F c = c 0 • b₀ + c 1 • b₁ + c 2 • b₂ := by
    intro c
    have hc : c = c 0 • B3 0 + c 1 • B3 1 + c 2 • B3 2 := by
      ext j; fin_cases j <;> simp [B3, Pi.basisFun_apply]
    conv_lhs => rw [hc]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hF0, hF1, hF2]
  have add_eq_zero_V3 : ∀ u v : V 3, u + v = 0 → u = v := by
    intro u v huv
    calc u = u + (v + v) := by rw [zmod2_add_self, add_zero]
      _ = (u + v) + v := by abel
      _ = v := by rw [huv, zero_add]
  have hF_inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    change F c = 0 at hc
    rw [hF_apply] at hc
    rcases zmod2_cases (c 0) with h0c | h0c <;>
      rcases zmod2_cases (c 1) with h1c | h1c <;>
      rcases zmod2_cases (c 2) with h2c | h2c
    · ext i; fin_cases i <;> assumption
    · simp [h0c, h1c, h2c, b₂] at hc
      exact False.elim (hrp (add_eq_zero_V3 r p hc))
    · simp [h0c, h1c, h2c, b₁] at hc
      exact False.elim (hr0 hc)
    · simp [h0c, h1c, h2c, b₁, b₂] at hc
      have : r + (r + p) = p := by rw [← add_assoc, zmod2_add_self, zero_add]
      rw [this] at hc; exact False.elim (hp0 hc)
    · simp [h0c, h1c, h2c, b₀] at hc
      exact False.elim (hpq (add_eq_zero_V3 p q hc))
    · simp [h0c, h1c, h2c, b₀, b₂] at hc
      have : p + q + (r + p) = r + q := by
        calc p + q + (r + p) = (p + p) + (r + q) := by abel
          _ = r + q := by rw [zmod2_add_self, zero_add]
      rw [this] at hc; exact False.elim (hrq (add_eq_zero_V3 r q hc))
    · simp [h0c, h1c, h2c, b₀, b₁] at hc
      have : p + q + r = r + (p + q) := add_comm _ _
      rw [this] at hc; exact False.elim (hrpq (add_eq_zero_V3 r (p + q) hc))
    · simp [h0c, h1c, h2c, b₀, b₁, b₂] at hc
      have : p + q + r + (r + p) = q := by
        calc p + q + r + (r + p) = (p + p) + (r + r) + q := by abel
          _ = q := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
      rw [this] at hc; exact False.elim (hq0 hc)
  let eF : V 3 ≃ₗ[ZMod 2] V 3 :=
    LinearEquiv.ofBijective F ⟨hF_inj, Finite.surjective_of_injective hF_inj⟩
  have hmem_S : ∀ z : V 3, z ∈ S ↔ z ≠ p ∧ z ≠ q := by
    intro z
    have hz : z ∈ (Finset.univ : Finset (V 3)) \ S ↔ z = p ∨ z = q := by
      rw [hcompl]; simp
    rw [Finset.mem_sdiff] at hz
    simp only [Finset.mem_univ, true_and] at hz
    tauto
  have h6_mem : (0 : V 3) ∈ S ∧ b₀ ∈ S ∧ b₁ ∈ S ∧ b₁ + b₀ ∈ S ∧ b₂ ∈ S ∧ b₂ + b₀ ∈ S := by
    have hFp : F ![0, 1, 1] = p := by
      rw [hF_apply]; simp [b₁, b₂, ← add_assoc, zmod2_add_self]
    have hFq : F ![1, 1, 1] = q := by
      rw [hF_apply]; simp [b₀, b₁, b₂]
      calc p + q + r + (r + p) = (p + p) + (r + r) + q := by abel
        _ = q := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
    have mk_in_S : ∀ c : V 3, c ≠ ![0, 1, 1] → c ≠ ![1, 1, 1] → F c ∈ S := by
      intro c hc1 hc2
      rw [hmem_S]
      exact ⟨fun h => hc1 (hF_inj (h.trans hFp.symm)), fun h => hc2 (hF_inj (h.trans hFq.symm))⟩
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_⟩
    · convert mk_in_S ![1, 0, 0] (by decide) (by decide); rw [hF_apply]; simp
    · convert mk_in_S ![0, 1, 0] (by decide) (by decide); rw [hF_apply]; simp
    · convert mk_in_S ![1, 1, 0] (by decide) (by decide); rw [hF_apply]; simp [add_comm]
    · convert mk_in_S ![0, 0, 1] (by decide) (by decide); rw [hF_apply]; simp
    · convert mk_in_S ![1, 0, 1] (by decide) (by decide); rw [hF_apply]; simp [add_comm]
  have hS_iff : ∀ s : V 3, s ∈ S ↔
      s = 0 ∨ s = b₀ ∨ s = b₁ ∨ s = b₁ + b₀ ∨ s = b₂ ∨ s = b₂ + b₀ := by
    intro s
    constructor
    · intro hs
      rw [hmem_S] at hs
      let c := eF.symm s
      have hsF : F c = s := eF.apply_symm_apply s
      rw [← hsF, hF_apply]
      rcases zmod2_cases (c 0) with h0c | h0c <;>
        rcases zmod2_cases (c 1) with h1c | h1c <;>
        rcases zmod2_cases (c 2) with h2c | h2c
      · left; simp [h0c, h1c, h2c]
      · right; right; right; right; left; simp [h0c, h1c, h2c]
      · right; right; left; simp [h0c, h1c, h2c]
      · exfalso; apply hs.1; rw [← hsF, hF_apply]; simp [h0c, h1c, h2c, b₁, b₂, ← add_assoc, zmod2_add_self]
      · right; left; simp [h0c, h1c, h2c]
      · right; right; right; right; right; simp [h0c, h1c, h2c, add_comm]
      · right; right; right; left; simp [h0c, h1c, h2c, add_comm]
      · exfalso; apply hs.2; rw [← hsF, hF_apply]; simp [h0c, h1c, h2c, b₀, b₁, b₂]
        calc p + q + r + (r + p) = (p + p) + (r + r) + q := by abel
          _ = q := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact h6_mem.1
      · exact h6_mem.2.1
      · exact h6_mem.2.2.1
      · exact h6_mem.2.2.2.1
      · exact h6_mem.2.2.2.2.1
      · exact h6_mem.2.2.2.2.2
  -- Now equate homLinear S A with ∑ t : V n, r2 A t ^ 3!
  let targetFinset : Finset (Σ t : V n, V n × V n × V n) :=
    Finset.univ.sigma fun t =>
      (A.filter fun y => y + t ∈ A) ×ˢ
        ((A.filter fun y => y + t ∈ A) ×ˢ (A.filter fun y => y + t ∈ A))
  have htarget_card : targetFinset.card = ∑ t : V n, r2 A t ^ 3 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_product, Finset.card_product]
    change r2 A t * (r2 A t * r2 A t) = r2 A t ^ 3
    ring
  have hhom : homLinear S A = targetFinset.card := by
    unfold homLinear
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    have heF0 : eF (B3 0) = b₀ := hF0
    have heF1 : eF (B3 1) = b₁ := hF1
    have heF2 : eF (B3 2) = b₂ := hF2
    refine
      { toFun := fun ⟨⟨x, L⟩, hp⟩ =>
          ⟨⟨L b₀, (x, x + L b₁, x + L b₂)⟩, ?_⟩
        invFun := fun ⟨⟨t, y₀, y₁, y₂⟩, hmem⟩ =>
          let L0 : V 3 →ₗ[ZMod 2] V n := B3.constr (ZMod 2) ![t, y₀ + y₁, y₀ + y₂]
          ⟨(y₀, L0.comp eF.symm.toLinearMap), ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · simp only [targetFinset, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨by simpa using hp 0 h6_mem.1, hp b₀ h6_mem.2.1⟩,
        ⟨hp b₁ h6_mem.2.2.1, by simpa [map_add, add_assoc] using hp (b₁ + b₀) h6_mem.2.2.2.1⟩,
        ⟨hp b₂ h6_mem.2.2.2.2.1, by simpa [map_add, add_assoc] using hp (b₂ + b₀) h6_mem.2.2.2.2.2⟩⟩
    · simp only [targetFinset, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_filter] at hmem
      rcases hmem with ⟨⟨hy0, hy0t⟩, ⟨hy1, hy1t⟩, ⟨hy2, hy2t⟩⟩
      let L0 : V 3 →ₗ[ZMod 2] V n := B3.constr (ZMod 2) ![t, y₀ + y₁, y₀ + y₂]
      have hLb0 : (L0.comp eF.symm.toLinearMap) b₀ = t := by
        rw [← heF0, LinearMap.comp_apply, LinearEquiv.coe_coe, eF.symm_apply_apply]
        exact B3.constr_basis (ZMod 2) ![t, y₀ + y₁, y₀ + y₂] 0
      have hLb1 : (L0.comp eF.symm.toLinearMap) b₁ = y₀ + y₁ := by
        rw [← heF1, LinearMap.comp_apply, LinearEquiv.coe_coe, eF.symm_apply_apply]
        exact B3.constr_basis (ZMod 2) ![t, y₀ + y₁, y₀ + y₂] 1
      have hLb2 : (L0.comp eF.symm.toLinearMap) b₂ = y₀ + y₂ := by
        rw [← heF2, LinearMap.comp_apply, LinearEquiv.coe_coe, eF.symm_apply_apply]
        exact B3.constr_basis (ZMod 2) ![t, y₀ + y₁, y₀ + y₂] 2
      intro s hs
      rcases (hS_iff s).mp hs with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hy0
      · rw [hLb0]; exact hy0t
      · rw [hLb1, ← add_assoc, zmod2_add_self, zero_add]; exact hy1
      · rw [map_add, hLb1, hLb0, ← add_assoc y₀, ← add_assoc y₀, zmod2_add_self, zero_add]; exact hy1t
      · rw [hLb2, ← add_assoc, zmod2_add_self, zero_add]; exact hy2
      · rw [map_add, hLb2, hLb0, ← add_assoc y₀, ← add_assoc y₀, zmod2_add_self, zero_add]; exact hy2t
    · rintro ⟨⟨x, L⟩, hp⟩
      ext1
      refine Prod.ext rfl ?_
      let L0 : V 3 →ₗ[ZMod 2] V n := B3.constr (ZMod 2) ![L b₀, x + (x + L b₁), x + (x + L b₂)]
      have hL0_eq : L0 = L.comp eF.toLinearMap := by
        apply B3.ext
        intro i
        rw [B3.constr_basis, LinearMap.comp_apply, LinearEquiv.coe_coe]
        fin_cases i
        · simp [heF0]
        · simp [heF1, ← add_assoc, zmod2_add_self]
        · simp [heF2, ← add_assoc, zmod2_add_self]
      change L0.comp eF.symm.toLinearMap = L
      rw [hL0_eq]
      apply LinearMap.ext
      intro v
      simp
    · rintro ⟨⟨t, y₀, y₁, y₂⟩, hmem⟩
      ext1
      dsimp only
      let L0 : V 3 →ₗ[ZMod 2] V n := B3.constr (ZMod 2) ![t, y₀ + y₁, y₀ + y₂]
      have h0' : (L0.comp eF.symm.toLinearMap) b₀ = t := by
        rw [← heF0, LinearMap.comp_apply, LinearEquiv.coe_coe, eF.symm_apply_apply]
        exact B3.constr_basis (ZMod 2) ![t, y₀ + y₁, y₀ + y₂] 0
      have h1' : y₀ + (L0.comp eF.symm.toLinearMap) b₁ = y₁ := by
        rw [← heF1, LinearMap.comp_apply, LinearEquiv.coe_coe, eF.symm_apply_apply,
          B3.constr_basis (ZMod 2) ![t, y₀ + y₁, y₀ + y₂] 1]
        simp [← add_assoc, zmod2_add_self]
      have h2' : y₀ + (L0.comp eF.symm.toLinearMap) b₂ = y₂ := by
        rw [← heF2, LinearMap.comp_apply, LinearEquiv.coe_coe, eF.symm_apply_apply,
          B3.constr_basis (ZMod 2) ![t, y₀ + y₁, y₀ + y₂] 2]
        simp [← add_assoc, zmod2_add_self]
      rw [h0', h1', h2']
  rw [hcard, hhom, htarget_card]
  have hb6 := b6_core A
  calc A.card ^ 6 * (2 ^ n) ^ 4
      = A.card ^ 6 * (2 ^ n) ^ 4 := rfl
    _ ≤ ((2 ^ n) ^ 2 * ∑ s : V n, r2 A s ^ 3) * (2 ^ n) ^ 4 := Nat.mul_le_mul_right _ hb6
    _ = (∑ s : V n, r2 A s ^ 3) * (2 ^ n) ^ 6 := by ring

def splitFunOnFinset {α β : Type*} [DecidableEq α] [Fintype α]
    (I : Finset α) {r : ℕ} (eI : Fin r ≃ ↥I) :
    (α → β) ≃ (Fin r → β) × (↥(Finset.univ \ I) → β) where
  toFun g := (fun i => g (eI i).1, fun j => g j.1)
  invFun p a :=
    if ha : a ∈ I then p.1 (eI.symm ⟨a, ha⟩)
    else p.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩
  left_inv g := by
    ext a
    by_cases ha : a ∈ I <;> simp [ha]
  right_inv := by
    rintro ⟨u, h⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have hi : (eI i).1 ∈ I := (eI i).2
      simp [hi]
    · have hj : j.1 ∉ I := (Finset.mem_sdiff.mp j.2).2
      simp [hj]

lemma splitFunOnFinset_sum {α β M : Type*} [DecidableEq α] [Fintype α] [AddCommMonoid M]
    (I : Finset α) {r : ℕ} (eI : Fin r ≃ ↥I) (val : β → M)
    (u : Fin r → β) (h : ↥(Finset.univ \ I) → β) :
    (∑ a ∈ I, val ((splitFunOnFinset I eI).symm (u, h) a)) = ∑ i : Fin r, val (u i) := by
  symm
  refine Finset.sum_bij (fun i _ => (eI i).1) (fun i _ => (eI i).2) ?_ ?_ ?_
  · intro i₁ _ i₂ _ heq
    exact eI.injective (Subtype.ext heq)
  · intro a ha
    exact ⟨eI.symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩
  · intro i _
    have hi : (eI i).1 ∈ I := (eI i).2
    simp [splitFunOnFinset, hi]

lemma r2_tuple_bound {n : ℕ} (A : Finset (V n)) :
    A.card ^ 4 ≤ 2 ^ n *
      Nat.card { xu : ↥A × (Fin 2 → ↥A) //
        xu.1.1 + (2 • xu.1.1 + ∑ i : Fin 2, (xu.2 i).1) ∈ A } := by
  classical
  let F := (A ×ˢ (A ×ˢ A)).filter fun t => t.1 + t.2.1 + t.2.2 ∈ A
  have heq : Nat.card { xu : ↥A × (Fin 2 → ↥A) //
      xu.1.1 + (2 • xu.1.1 + ∑ i : Fin 2, (xu.2 i).1) ∈ A } = F.card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨⟨x, u⟩, h⟩ =>
          ⟨(x.1, ((u 0).1, (u 1).1)), ?_⟩
        invFun := fun ⟨⟨x, y, z⟩, h⟩ =>
          let hmem := Finset.mem_filter.mp h
          let hp1 := Finset.mem_product.mp hmem.1
          let hp2 := Finset.mem_product.mp hp1.2
          ⟨(⟨x, hp1.1⟩, ![⟨y, hp2.1⟩, ⟨z, hp2.2⟩]), ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · rw [Fin.sum_univ_two, nsmul_two_V, zero_add, ← add_assoc] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2, Finset.mem_product.mpr ⟨(u 0).2, (u 1).2⟩⟩, h⟩
    · have hsum := (Finset.mem_filter.mp h).2
      rw [Fin.sum_univ_two, nsmul_two_V, zero_add]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [← add_assoc]
      exact hsum
    · rintro ⟨⟨x, u⟩, h⟩
      ext1
      refine Prod.ext rfl (funext fun i => ?_)
      fin_cases i <;> rfl
    · rintro ⟨⟨x, y, z⟩, h⟩; rfl
  rw [heq]
  exact c4_core A

lemma r3_tuple_bound {n : ℕ} (A : Finset (V n)) :
    A.card ^ 5 ≤ 2 ^ n *
      Nat.card { xu : ↥A × (Fin 3 → ↥A) //
        xu.1.1 + (3 • xu.1.1 + ∑ i : Fin 3, (xu.2 i).1) ∈ A } := by
  classical
  let F := (A ×ˢ (A ×ˢ A)).filter fun t => t.1 + t.2.1 + t.2.2 ∈ A
  have heq : Nat.card { xu : ↥A × (Fin 3 → ↥A) //
      xu.1.1 + (3 • xu.1.1 + ∑ i : Fin 3, (xu.2 i).1) ∈ A } = A.card * F.card := by
    have h1 : Nat.card { xu : ↥A × (Fin 3 → ↥A) //
        xu.1.1 + (3 • xu.1.1 + ∑ i : Fin 3, (xu.2 i).1) ∈ A } = Nat.card (↥A × ↥F) := by
      refine Nat.card_congr ?_
      refine
        { toFun := fun ⟨⟨x, u⟩, h⟩ =>
            ⟨x, ⟨((u 0).1, ((u 1).1, (u 2).1)), ?_⟩⟩
          invFun := fun ⟨x, ⟨⟨y₀, y₁, y₂⟩, h⟩⟩ =>
            let hmem := Finset.mem_filter.mp h
            let hp1 := Finset.mem_product.mp hmem.1
            let hp2 := Finset.mem_product.mp hp1.2
            ⟨(x, ![⟨y₀, hp1.1⟩, ⟨y₁, hp2.1⟩, ⟨y₂, hp2.2⟩]), ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · rw [Fin.sum_univ_three, nsmul_three_V, ← add_assoc x.1, zmod2_add_self, zero_add] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(u 0).2, Finset.mem_product.mpr ⟨(u 1).2, (u 2).2⟩⟩, h⟩
      · have hsum := (Finset.mem_filter.mp h).2
        rw [Fin.sum_univ_three, nsmul_three_V, ← add_assoc x.1, zmod2_add_self, zero_add]
        exact hsum
      · rintro ⟨⟨x, u⟩, h⟩
        ext1
        refine Prod.ext rfl (funext fun i => ?_)
        fin_cases i <;> rfl
      · rintro ⟨x, ⟨⟨y₀, y₁, y₂⟩, h⟩⟩; rfl
    rw [h1, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [heq]
  calc A.card ^ 5 = A.card * A.card ^ 4 := by ring
    _ ≤ A.card * (2 ^ n * F.card) := Nat.mul_le_mul_left _ (c4_core A)
    _ = 2 ^ n * (A.card * F.card) := by ring

lemma r4_tuple_bound {n : ℕ} (A : Finset (V n)) :
    A.card ^ 6 ≤ 2 ^ n *
      Nat.card { xu : ↥A × (Fin 4 → ↥A) //
        xu.1.1 + (4 • xu.1.1 + ∑ i : Fin 4, (xu.2 i).1) ∈ A } := by
  classical
  let G : Finset (Σ s : V n, (V n × V n) × (V n × V n)) :=
    Finset.univ.sigma fun s =>
      ((A ×ˢ A).filter fun p => p.1 + p.2 + s ∈ A) ×ˢ
        ((A ×ˢ A).filter fun p => p.1 + p.2 + s ∈ A)
  have hG_card : G.card = ∑ s : V n, r3 A s ^ 2 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_product]
    change r3 A s * r3 A s = r3 A s ^ 2
    ring
  have heq : Nat.card { xu : ↥A × (Fin 4 → ↥A) //
      xu.1.1 + (4 • xu.1.1 + ∑ i : Fin 4, (xu.2 i).1) ∈ A } = G.card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨⟨x, u⟩, h⟩ =>
          ⟨⟨x.1 + (u 0).1 + (u 1).1, ((x.1, (u 0).1), ((u 2).1, (u 3).1))⟩, ?_⟩
        invFun := fun ⟨⟨s, ((x, y₀), (y₂, y₃))⟩, h⟩ =>
          let hs := (Finset.mem_sigma.mp h).2
          let hprod := Finset.mem_product.mp hs
          let hf1 := Finset.mem_filter.mp hprod.1
          let hf2 := Finset.mem_filter.mp hprod.2
          let hp1 := Finset.mem_product.mp hf1.1
          let hp2 := Finset.mem_product.mp hf2.1
          ⟨(⟨x, hp1.1⟩, ![⟨y₀, hp1.2⟩, ⟨x + y₀ + s, hf1.2⟩, ⟨y₂, hp2.1⟩, ⟨y₃, hp2.2⟩]), ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · rw [Fin.sum_univ_four, nsmul_four_V, zero_add] at h
      simp only [G, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨⟨x.2, (u 0).2⟩, ?_⟩, ⟨⟨(u 2).2, (u 3).2⟩, ?_⟩⟩
      · have : x.1 + (u 0).1 + (x.1 + (u 0).1 + (u 1).1) = (u 1).1 := by
          rw [← add_assoc (x.1 + (u 0).1), zmod2_add_self, zero_add]
        rw [this]; exact (u 1).2
      · have : (u 2).1 + (u 3).1 + (x.1 + (u 0).1 + (u 1).1) =
            x.1 + ((u 0).1 + (u 1).1 + (u 2).1 + (u 3).1) := by abel
        rw [this]; exact h
    · have hs := (Finset.mem_sigma.mp h).2
      have hf2 := Finset.mem_filter.mp (Finset.mem_product.mp hs).2
      rw [Fin.sum_univ_four, nsmul_four_V, zero_add]
      change x + (y₀ + (x + y₀ + s) + y₂ + y₃) ∈ A
      have : x + (y₀ + (x + y₀ + s) + y₂ + y₃) = y₂ + y₃ + s := by
        calc x + (y₀ + (x + y₀ + s) + y₂ + y₃)
            = (x + x) + (y₀ + y₀) + (y₂ + y₃ + s) := by abel
          _ = y₂ + y₃ + s := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
      rw [this]; exact hf2.2
    · rintro ⟨⟨x, u⟩, h⟩
      ext1
      refine Prod.ext rfl (funext fun i => ?_)
      fin_cases i
      · rfl
      · apply Subtype.ext; dsimp; rw [← add_assoc (x.1 + (u 0).1), zmod2_add_self, zero_add]
      · rfl
      · rfl
    · rintro ⟨⟨s, ⟨⟨x, y₀⟩, ⟨y₂, y₃⟩⟩⟩, h⟩
      apply Subtype.ext
      have hs_eq : x + y₀ + (x + y₀ + s) = s := by
        rw [← add_assoc (x + y₀), zmod2_add_self, zero_add]
      change (⟨x + y₀ + (x + y₀ + s), ((x, y₀), (y₂, y₃))⟩ : Σ s : V n, (V n × V n) × (V n × V n)) =
        ⟨s, ((x, y₀), (y₂, y₃))⟩
      rw [hs_eq]
  rw [heq, hG_card]
  exact c6_core A

lemma r_tuple_bound {n : ℕ} (A : Finset (V n)) (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    A.card ^ (r + 2) ≤ 2 ^ n *
      Nat.card { xu : ↥A × (Fin r → ↥A) //
        xu.1.1 + (r • xu.1.1 + ∑ i : Fin r, (xu.2 i).1) ∈ A } := by
  rcases hr with rfl | rfl | rfl
  · exact r2_tuple_bound A
  · exact r3_tuple_bound A
  · exact r4_tuple_bound A

/-- Corank 1 (`(S.erase 0).card = d + 1`, `d ≤ 4`): reduces to `C_4` or `C_6` + free variables. -/
lemma corank_one_sidorenko {d n : ℕ} (S : Finset (V d)) (A : Finset (V n))
    (h0 : (0 : V d) ∈ S)
    (hspan : Submodule.span (ZMod 2) (S : Set (V d)) = ⊤)
    (hcard : (S.erase 0).card = d + 1)
    (hd : d ≤ 4) :
    A.card ^ S.card * (2 ^ n) ^ (d + 1) ≤ homLinear S A * (2 ^ n) ^ S.card := by
  classical
  let S₀ : Finset (V d) := S.erase 0
  have hScard : S.card = d + 2 := by
    have := Finset.card_erase_add_one h0
    omega
  have hspan0 : Submodule.span (ZMod 2) (S₀ : Set (V d)) = ⊤ := span_erase_zero_eq_top hspan
  rcases exists_linearIndependent (ZMod 2) (S₀ : Set (V d)) with ⟨b_set, hb_sub, hb_span, hb_ind⟩
  let T : Finset (V d) := b_set.toFinset
  have hT_coe : (T : Set (V d)) = b_set := Set.coe_toFinset b_set
  have hT_sub : T ⊆ S₀ := by rw [← Finset.coe_subset, hT_coe]; exact hb_sub
  have hT_span : Submodule.span (ZMod 2) (T : Set (V d)) = ⊤ := by rw [hT_coe, hb_span, hspan0]
  have hT_card : T.card = d := by
    let B_mk : Module.Basis ↥b_set (ZMod 2) (V d) :=
      Module.Basis.mk hb_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, hspan0])
    have hfr := Module.finrank_eq_card_basis B_mk
    rw [Module.finrank_fin_fun] at hfr
    rw [Set.toFinset_card, ← hfr]
  have hsdiff_card : (S₀ \ T).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hcard, hT_card]
    omega
  rcases Finset.card_eq_one.mp hsdiff_card with ⟨w, hw_sdiff⟩
  have hw_mem : w ∈ S₀ \ T := by rw [hw_sdiff]; exact Finset.mem_singleton_self w
  rcases Finset.mem_sdiff.mp hw_mem with ⟨hwS₀, hw_not_T⟩
  have hw0 : w ≠ 0 := (Finset.mem_erase.mp hwS₀).1
  have hS₀_eq : S₀ = insert w T := by
    calc S₀ = S₀ \ T ∪ T := (Finset.sdiff_union_of_subset hT_sub).symm
      _ = {w} ∪ T := by rw [hw_sdiff]
      _ = insert w T := Finset.singleton_union w T
  have hS_eq : S = insert 0 (insert w T) := by
    rw [← hS₀_eq, Finset.insert_erase h0]
  obtain ⟨ℬ, hℬ⟩ : ∃ ℬ : Module.Basis ↥T (ZMod 2) (V d), ∀ t : ↥T, ℬ t = t.1 :=
    ⟨basisOfTopLeSpanOfCardEqFinrank (Subtype.val : ↥T → V d)
      (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hT_span])
      (by rw [Fintype.card_coe, hT_card, Module.finrank_fin_fun]),
     fun t => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) t⟩
  obtain ⟨I, hI_mem⟩ : ∃ I : Finset ↥T, ∀ t : ↥T, t ∈ I ↔ ℬ.repr w t = 1 :=
    ⟨Finset.univ.filter fun t => ℬ.repr w t = 1, fun t => by simp⟩
  have hsum_repr : ∀ {k : ℕ} (v : ↥T → V k),
      (∑ t : ↥T, (ℬ.repr w t) • v t) = ∑ t ∈ I, v t := by
    intro k v
    have hI_eq : I = Finset.univ.filter fun t => ℬ.repr w t = 1 := by
      ext t; simp [hI_mem]
    rw [hI_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases zmod2_cases (ℬ.repr w t) with h | h <;> simp [h]
  have hw_sum : (∑ t ∈ I, t.1) = w := by
    have h1 := ℬ.sum_repr w
    simp_rw [hℬ] at h1
    rw [hsum_repr (fun t : ↥T => t.1)] at h1
    exact h1
  have hI_ge_2 : 2 ≤ I.card := by
    by_contra hlt
    have h01 : I.card = 0 ∨ I.card = 1 := by omega
    rcases h01 with hI0 | hI1
    · rw [Finset.card_eq_zero.mp hI0, Finset.sum_empty] at hw_sum
      exact hw0 hw_sum.symm
    · rcases Finset.card_eq_one.mp hI1 with ⟨t₀, rfl⟩
      rw [Finset.sum_singleton] at hw_sum
      exact hw_not_T (hw_sum ▸ t₀.2)
  have hI_le_d : I.card ≤ d := by
    calc I.card ≤ (Finset.univ : Finset ↥T).card := Finset.card_le_univ I
      _ = T.card := by rw [Finset.card_univ, Fintype.card_coe]
      _ = d := hT_card
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, I.card = r := ⟨I.card, rfl⟩
  obtain ⟨eI⟩ : Nonempty (Fin r ≃ ↥I) :=
    ⟨(Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hr_eq])).symm⟩
  let J : Finset ↥T := Finset.univ \ I
  have hJ_card : J.card = d - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_coe, hT_card, hr_eq]
  have hhom_fact : homLinear S A =
      Nat.card { xu : ↥A × (Fin r → ↥A) //
        xu.1.1 + (r • xu.1.1 + ∑ i : Fin r, (xu.2 i).1) ∈ A } * A.card ^ (d - r) := by
    have hstep1 : homLinear S A =
        Nat.card { p : ↥A × (↥T → ↥A) //
          p.1.1 + (r • p.1.1 + ∑ t ∈ I, (p.2 t).1) ∈ A } := by
      unfold homLinear
      refine Nat.card_congr ?_
      have hLw : ∀ (x : V n) (g : ↥T → ↥A),
          (ℬ.constr (ZMod 2) fun t => x + (g t).1) w = r • x + ∑ t ∈ I, (g t).1 := by
        intro x g
        conv_lhs => rw [← ℬ.sum_repr w, map_sum]
        have : (∑ t : ↥T, (ℬ.constr (ZMod 2) fun t => x + (g t).1) ((ℬ.repr w t) • ℬ t)) =
            ∑ t : ↥T, (ℬ.repr w t) • (x + (g t).1) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [map_smul, ℬ.constr_basis]
        rw [this, hsum_repr (fun t : ↥T => x + (g t).1), Finset.sum_add_distrib, Finset.sum_const, hr_eq]
      refine
        { toFun := fun ⟨⟨x, L⟩, hp⟩ =>
            ⟨(⟨x, by rw [hS_eq] at hp; simpa using hp 0 (Finset.mem_insert_self _ _)⟩,
              fun t => ⟨x + L t.1, hp t.1 (by rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem t.2))⟩),
             ?_⟩
          invFun := fun ⟨⟨x, g⟩, hcond⟩ =>
            ⟨(x.1, ℬ.constr (ZMod 2) fun t => x.1 + (g t).1), ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · dsimp only
        have hL_eq : ℬ.constr (ZMod 2) (fun t : ↥T => x + (x + L t.1)) = L := by
          apply ℬ.ext; intro t
          rw [ℬ.constr_basis, hℬ t, ← add_assoc, zmod2_add_self, zero_add]
        have hw_val := hLw x (fun t => ⟨x + L t.1, hp t.1 (by rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem t.2))⟩)
        dsimp only at hw_val
        rw [hL_eq] at hw_val
        rw [← hw_val]
        exact hp w (by rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · intro s hs
        rw [hS_eq] at hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp [x.2]
        · rcases Finset.mem_insert.mp hs' with rfl | htT
          · rw [hLw]; exact hcond
          · let t : ↥T := ⟨s, htT⟩
            have ht : s = ℬ t := (hℬ t).symm
            rw [ht, ℬ.constr_basis, ← add_assoc, zmod2_add_self, zero_add]
            exact (g t).2
      · rintro ⟨⟨x, L⟩, hp⟩
        ext1
        refine Prod.ext rfl (ℬ.ext fun t => ?_)
        rw [ℬ.constr_basis, hℬ t, ← add_assoc, zmod2_add_self, zero_add]
      · rintro ⟨⟨x, g⟩, hcond⟩
        ext1
        refine Prod.ext rfl (funext fun t => Subtype.ext ?_)
        dsimp only
        have ht : t.1 = ℬ t := (hℬ t).symm
        rw [ht, ℬ.constr_basis, ← add_assoc, zmod2_add_self, zero_add]
    rw [hstep1]
    have hstep2 : Nat.card { p : ↥A × (↥T → ↥A) //
        p.1.1 + (r • p.1.1 + ∑ t ∈ I, (p.2 t).1) ∈ A } =
        Nat.card ({ xu : ↥A × (Fin r → ↥A) //
          xu.1.1 + (r • xu.1.1 + ∑ i : Fin r, (xu.2 i).1) ∈ A } × (↥J → ↥A)) := by
      refine Nat.card_congr ?_
      let sp := splitFunOnFinset I eI (β := ↥A)
      refine
        { toFun := fun ⟨⟨x, g⟩, hcond⟩ =>
            (⟨(x, (sp g).1), ?_⟩, (sp g).2)
          invFun := fun ⟨⟨⟨x, u⟩, hcond⟩, hrest⟩ =>
            ⟨(x, sp.symm (u, hrest)), ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · have hsum : (∑ t ∈ I, (g t).1) = ∑ i : Fin r, ((sp g).1 i).1 := by
          have hsp := splitFunOnFinset_sum I eI Subtype.val (sp g).1 (sp g).2
          rw [Prod.mk.eta, sp.symm_apply_apply] at hsp
          exact hsp
        rw [← hsum]; exact hcond
      · have hsum := splitFunOnFinset_sum I eI Subtype.val u hrest
        rw [hsum]; exact hcond
      · rintro ⟨⟨x, g⟩, hcond⟩
        ext1; refine Prod.ext rfl ?_; exact sp.symm_apply_apply g
      · rintro ⟨⟨⟨x, u⟩, hcond⟩, hrest⟩
        have happ := sp.apply_symm_apply (u, hrest)
        have h1 : (sp (sp.symm (u, hrest))).1 = u := congrArg Prod.fst happ
        have h2 : (sp (sp.symm (u, hrest))).2 = hrest := congrArg Prod.snd happ
        refine Prod.ext (Subtype.ext (Prod.ext rfl h1)) h2
    rw [hstep2, Nat.card_prod, Nat.card_eq_fintype_card (α := ↥J → ↥A), Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, hJ_card]
  have hr_ge : 2 ≤ r := hr_eq ▸ hI_ge_2
  have hr_le : r ≤ d := hr_eq ▸ hI_le_d
  have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  obtain ⟨C, hC⟩ : ∃ C : ℕ,
      Nat.card { xu : ↥A × (Fin r → ↥A) //
        xu.1.1 + (r • xu.1.1 + ∑ i : Fin r, (xu.2 i).1) ∈ A } = C := ⟨_, rfl⟩
  have hcore : A.card ^ (r + 2) ≤ 2 ^ n * C := by
    rw [← hC]
    exact r_tuple_bound A r hr_cases
  rw [hhom_fact, hC, hScard]
  have hexp_add : (r + 2) + (d - r) = d + 2 := by omega
  calc A.card ^ (d + 2) * (2 ^ n) ^ (d + 1)
      = A.card ^ ((r + 2) + (d - r)) * (2 ^ n) ^ (d + 1) := by rw [← hexp_add]
    _ = A.card ^ (r + 2) * A.card ^ (d - r) * (2 ^ n) ^ (d + 1) := by rw [pow_add]
    _ ≤ (2 ^ n * C) * A.card ^ (d - r) * (2 ^ n) ^ (d + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcore)
    _ = C * A.card ^ (d - r) * ((2 ^ n) ^ (d + 1) * 2 ^ n) := by ring
    _ = C * A.card ^ (d - r) * (2 ^ n) ^ (d + 2) := by rw [← pow_succ]


end MinSizeInternal

open MinSizeInternal in
/-- **Sharp Minimality Theorem:** Every affine configuration `B ⊆ 𝔽₂ᵐ` of cardinality at most `6`
is Sidorenko (`B7` of size `7` is minimum possible). -/
theorem isSidorenko_of_card_le_six {m : ℕ} (B : Finset (V m)) (hB : B.card ≤ 6) :
    IsSidorenko B := by
  classical
  by_cases hBne : B.Nonempty
  · rcases exists_std_model B hBne with ⟨d, S, hrank, hScard, h0, hspan, hhom⟩
    intro n A
    rw [hrank, ← hScard, hhom n A]
    have hspan0 : Submodule.span (ZMod 2) ((S.erase 0 : Finset (V d)) : Set (V d)) = ⊤ :=
      span_erase_zero_eq_top hspan
    have hd_le : d ≤ (S.erase 0).card := by
      rcases exists_linearIndependent (ZMod 2) ((S.erase 0 : Finset (V d)) : Set (V d)) with
        ⟨b_set, hb_sub, hb_span, hb_ind⟩
      let T : Finset (V d) := b_set.toFinset
      have hT_sub : T ⊆ S.erase 0 := by rw [← Finset.coe_subset, Set.coe_toFinset]; exact hb_sub
      let B_mk : Module.Basis ↥b_set (ZMod 2) (V d) :=
        Module.Basis.mk hb_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, hspan0])
      have hfr := Module.finrank_eq_card_basis B_mk
      rw [Module.finrank_fin_fun] at hfr
      have hT_card : T.card = d := by rw [Set.toFinset_card, ← hfr]
      have hle := Finset.card_le_card hT_sub
      omega
    have hS_le_pow : S.card ≤ 2 ^ d := by
      calc S.card ≤ (Finset.univ : Finset (V d)).card := Finset.card_le_univ S
        _ = 2 ^ d := by rw [Finset.card_univ, card_V]
    have hS_eq_S0 : (S.erase 0).card + 1 = S.card := Finset.card_erase_add_one h0
    have hS_le_6 : S.card ≤ 6 := hScard.trans_le hB
    obtain ⟨k, hk⟩ : ∃ k : ℕ, S.card = k := ⟨S.card, rfl⟩
    obtain ⟨s0, hs0⟩ : ∃ s0 : ℕ, (S.erase 0).card = s0 := ⟨(S.erase 0).card, rfl⟩
    rw [hk] at hS_le_pow hS_le_6 hS_eq_S0
    rw [hs0] at hd_le hS_eq_S0
    have hd_lt_6 : d < 6 := by omega
    have hcases : s0 = d ∨ (s0 = d + 1 ∧ d ≤ 4) ∨ (d = 3 ∧ k = 6) := by
      interval_cases d <;> norm_num at hS_le_pow <;> omega
    rcases hcases with hc0 | ⟨hc1, hd4⟩ | ⟨hd3, hc6⟩
    · exact corank_zero_sidorenko S A h0 hspan (hs0.trans hc0)
    · exact corank_one_sidorenko S A h0 hspan (hs0.trans hc1) hd4
    · subst hd3
      exact b6_v3_sidorenko S A h0 (hk.trans hc6)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
    exact isSidorenko_empty m

end FredericksonYepremyan230813489C112
