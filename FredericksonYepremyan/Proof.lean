import FredericksonYepremyan.Statement

/-!
# Negative Resolution of Conjecture 1.12 (`arXiv:2308.13489v1`)

Source: Bryce Frederickson and Liana Yepremyan, "Vector space Ramsey numbers and weakly Sidorenko
affine configurations", *The Quarterly Journal of Mathematics* 76(1) (2025), 77–94
(`doi:10.1093/qmath/haae060`; preprint `arXiv:2308.13489v1`, Section 1, PDF page 5,
`main.tex` lines 196–199).

We prove `conjecture112_false : ¬ Conjecture112` by exhibiting the 7-point punctured cube
`B7 = 𝔽₂³ \ {0}` (`|B7| = 7`, `affRank B7 = 4`) against the 120-point elliptic quadric
`Q = {x ∈ 𝔽₂⁸ : x₀ + x₁ + x₀x₁ + x₂x₃ + x₄x₅ + x₆x₇ = 0}` (`|Q| = 120`), showing via a
choice-free cube recovery injection and 4-block Walsh–Hadamard character factorization into
`(𝔽₂²)⁴` that `homAff B7 Q ≤ 20,920,320`, which strictly violates
`120 ^ 7 * (2 ^ 8) ^ 4 ≤ homAff B7 Q * (2 ^ 8) ^ 7`.
-/

namespace FredericksonYepremyan230813489C112

namespace ProofInternal

/-! ### 1. Binary Divide-and-Conquer Sums and Bitmask Bridges -/

def sumPow : (d : ℕ) → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, base => f base
  | d + 1, f, base => sumPow d f base + sumPow d f (base + 2 ^ d)

lemma sumPow_succ (d : ℕ) (f : ℕ → ℤ) (base : ℕ) :
    sumPow (d + 1) f base = sumPow d f base + sumPow d f (base + 2 ^ d) := rfl

lemma sumPow_congr : ∀ (d : ℕ) {f g : ℕ → ℤ} (base : ℕ),
    (∀ k < 2 ^ d, f (base + k) = g (base + k)) → sumPow d f base = sumPow d g base
  | 0, _, _, base, h => by simpa [sumPow] using h 0 (by decide)
  | d + 1, f, g, base, h => by
    rw [sumPow_succ, sumPow_succ]
    have hl : sumPow d f base = sumPow d g base :=
      sumPow_congr d base fun k hk => h k (by rw [pow_succ]; omega)
    have hr : sumPow d f (base + 2 ^ d) = sumPow d g (base + 2 ^ d) :=
      sumPow_congr d (base + 2 ^ d) fun k hk => by
        rw [add_assoc]
        exact h (2 ^ d + k) (by rw [pow_succ]; omega)
    rw [hl, hr]

lemma sumPow_mul_const : ∀ (d : ℕ) (f : ℕ → ℤ) (c : ℤ) (base : ℕ),
    sumPow d (fun k => f k * c) base = sumPow d f base * c
  | 0, _, _, _ => rfl
  | d + 1, f, c, base => by
    rw [sumPow_succ, sumPow_succ, sumPow_mul_const d, sumPow_mul_const d, add_mul]

lemma sumPow_const_mul : ∀ (d : ℕ) (c : ℤ) (f : ℕ → ℤ) (base : ℕ),
    sumPow d (fun k => c * f k) base = c * sumPow d f base
  | 0, _, _, _ => rfl
  | d + 1, c, f, base => by
    rw [sumPow_succ, sumPow_succ, sumPow_const_mul d, sumPow_const_mul d, mul_add]

lemma sumPow_shift (d s : ℕ) (g : ℕ → ℤ) :
    sumPow d g s = sumPow d (fun k => g (k + s)) 0 := by
  have haux : ∀ (n b : ℕ), sumPow n g (b + s) = sumPow n (fun k => g (k + s)) b := by
    intro n
    induction n with
    | zero => intro b; simp [sumPow]
    | succ n ih =>
      intro b
      rw [sumPow_succ, sumPow_succ, ih b, ← ih (b + 2 ^ n)]
      congr 2
      omega
  simpa using haux d 0

lemma testBit_add_two_pow_lt : ∀ {d m i : ℕ}, m < 2 ^ d → i < d →
    (m + 2 ^ d).testBit i = m.testBit i
  | 0, _, _, _, hi => by omega
  | d + 1, m, 0, _, _ => by
    rw [Nat.testBit_zero, Nat.testBit_zero, pow_succ']
    have hmod : (m + 2 * 2 ^ d) % 2 = m % 2 := by omega
    rw [hmod]
  | d + 1, m, j + 1, hm, hi => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (m + 2 ^ (d + 1)) / 2 = m / 2 + 2 ^ d := by rw [pow_succ']; omega
    rw [hdiv]
    exact testBit_add_two_pow_lt (by rw [pow_succ'] at hm; omega) (Nat.lt_of_succ_lt_succ hi)

lemma testBit_add_two_pow_self : ∀ {d m : ℕ}, m < 2 ^ d →
    (m + 2 ^ d).testBit d = true
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | d + 1, m, hm => by
    rw [Nat.testBit_succ]
    have hdiv : (m + 2 ^ (d + 1)) / 2 = m / 2 + 2 ^ d := by rw [pow_succ']; omega
    rw [hdiv]
    exact testBit_add_two_pow_self (by rw [pow_succ'] at hm; omega)

lemma prod_one_add_eq_sumPow : ∀ (d : ℕ) (f : ℕ → ℤ),
    (∏ i : Fin d, (1 + f i.val)) =
      sumPow d (fun mask => ∏ i : Fin d, if mask.testBit i.val then f i.val else 1) 0
  | 0, _ => by simp [sumPow]
  | d + 1, f => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_one_add_eq_sumPow d f, sumPow_succ, zero_add]
    have hL : sumPow d (fun mask => ∏ i : Fin (d + 1), if mask.testBit i.val then f i.val else 1) 0 =
        sumPow d (fun mask => ∏ i : Fin d, if mask.testBit i.val then f i.val else 1) 0 := by
      refine sumPow_congr d 0 fun k hk => ?_
      simp only [zero_add]
      rw [Fin.prod_univ_castSucc, Fin.val_last, Nat.testBit_lt_two_pow hk]
      simp
    rw [hL, sumPow_shift d (2 ^ d)]
    have hR2 : sumPow d (fun k => ∏ i : Fin (d + 1), if (k + 2 ^ d).testBit i.val then f i.val else 1) 0 =
        sumPow d (fun k => (∏ i : Fin d, if k.testBit i.val then f i.val else 1) * f d) 0 := by
      refine sumPow_congr d 0 fun k hk => ?_
      simp only [zero_add]
      rw [Fin.prod_univ_castSucc, Fin.val_last, testBit_add_two_pow_self hk]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.val_castSucc, testBit_add_two_pow_lt hk i.isLt]
    rw [hR2, sumPow_mul_const]
    ring

def ofMask (d m : ℕ) : V d := fun i => if m.testBit i.val then 1 else 0

lemma sum_V_eq_sumPow : ∀ (d : ℕ) (g : V d → ℤ),
    (∑ v : V d, g v) = sumPow d (fun m => g (ofMask d m)) 0
  | 0, g => by
    have hU : (Finset.univ : Finset (V 0)) = {ofMask 0 0} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact Fin.elim0 i
    rw [hU, Finset.sum_singleton]
    rfl
  | d + 1, g => by
    let eqv : V d × ZMod 2 ≃ V (d + 1) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun v => (Fin.init v, v (Fin.last d))
        left_inv := fun p => by
          apply Prod.ext
          · ext i; simp [Fin.init]
          · simp
        right_inv := fun v => Fin.snoc_init_self v }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have hz : ∀ u : V d, (∑ b : ZMod 2, g (eqv (u, b))) = g (Fin.snoc u 0) + g (Fin.snoc u 1) := by
      intro u
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      rfl
    simp_rw [hz]
    rw [Finset.sum_add_distrib, sum_V_eq_sumPow d, sum_V_eq_sumPow d,
        sumPow_succ, zero_add, sumPow_shift d (2 ^ d)]
    congr 1
    · refine sumPow_congr d 0 fun k hk => ?_
      simp only [zero_add]
      congr 1
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [ofMask, Nat.testBit_lt_two_pow hk]
      · simp [ofMask]
    · refine sumPow_congr d 0 fun k hk => ?_
      simp only [zero_add]
      congr 1
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [ofMask, testBit_add_two_pow_self hk]
      · simp [ofMask, testBit_add_two_pow_lt hk j.isLt]

/-! ### 2. Sign Character on `ZMod 2` and Product-Sum Helpers -/

def sgn (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

lemma sgn_zero : sgn 0 = 1 := rfl
lemma sgn_one : sgn 1 = -1 := rfl

lemma sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  fin_cases x <;> fin_cases y <;> decide

lemma sgn_add4 (a b c d : ZMod 2) :
    sgn (a + b + c + d) = sgn a * sgn b * sgn c * sgn d := by
  rw [sgn_add, sgn_add, sgn_add]

lemma sgn_one_add (x : ZMod 2) : sgn (1 + x) = - sgn x := by
  fin_cases x <;> decide

lemma one_add_sgn_eq (x : ZMod 2) : 1 + sgn x = if x = 0 then 2 else 0 := by
  fin_cases x <;> decide

lemma one_add_sgn_nonneg (x : ZMod 2) : 0 ≤ 1 + sgn x := by
  fin_cases x <;> decide

lemma sum_prod2_mul {A B : Type*} [Fintype A] [Fintype B] (fA : A → ℤ) (fB : B → ℤ) :
    (∑ p : A × B, fA p.1 * fB p.2) = (∑ a : A, fA a) * (∑ b : B, fB b) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma sum_prod4_mul {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (fA : A → ℤ) (fB : B → ℤ) (fC : C → ℤ) (fD : D → ℤ) :
    (∑ p : A × B × C × D, fA p.1 * fB p.2.1 * fC p.2.2.1 * fD p.2.2.2) =
      (∑ a : A, fA a) * (∑ b : B, fB b) * (∑ c : C, fC c) * (∑ d : D, fD d) := by
  have h1 := sum_prod2_mul fA (fun q : B × C × D => fB q.1 * fC q.2.1 * fD q.2.2)
  have h2 := sum_prod2_mul fB (fun r : C × D => fC r.1 * fD r.2)
  have h3 := sum_prod2_mul fC fD
  have hl : (∑ p : A × B × C × D, fA p.1 * fB p.2.1 * fC p.2.2.1 * fD p.2.2.2) =
      ∑ p : A × B × C × D, fA p.1 * (fB p.2.1 * fC p.2.2.1 * fD p.2.2.2) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hm : (∑ q : B × C × D, fB q.1 * fC q.2.1 * fD q.2.2) =
      ∑ q : B × C × D, fB q.1 * (fC q.2.1 * fD q.2.2) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, h1, hm, h2, h3]
  ring

lemma sum_sumPow {α : Type*} [Fintype α] : ∀ (d : ℕ) (F : α → ℕ → ℤ) (base : ℕ),
    (∑ a : α, sumPow d (F a) base) = sumPow d (fun k => ∑ a : α, F a k) base
  | 0, _, _ => rfl
  | d + 1, F, base => by
    simp only [sumPow_succ, Finset.sum_add_distrib, sum_sumPow d]

lemma prod_sgn_eq_sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, sgn (f i)) = sgn (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, sgn_add, ih]

lemma sum_zmod2_sgn_mul (c : ZMod 2) :
    (∑ b : ZMod 2, sgn (b * c)) = if c = 0 then 2 else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  fin_cases c <;> decide

/-! ### 3. Configuration `B7 = 𝔽₂³ \ {0}` (`|B7| = 7`, `affRank B7 = 4`) -/

def B7 : Finset (V 3) := (Finset.univ : Finset (V 3)).erase 0

def wVec : Fin 7 → V 3
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![1, 1, 0]
  | ⟨3, _⟩ => ![0, 0, 1]
  | ⟨4, _⟩ => ![1, 0, 1]
  | ⟨5, _⟩ => ![0, 1, 1]
  | ⟨6, _⟩ => ![1, 1, 1]

lemma wVec_mem_B7 (i : Fin 7) : wVec i ∈ B7 := by
  fin_cases i <;> decide

lemma card_B7 : B7.card = 7 := by
  rw [B7, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  simp [V, ZMod.card]

lemma affRank_B7 : affRank B7 = 4 := by
  have hne : B7 ≠ ∅ := Finset.ne_empty_of_mem (wVec_mem_B7 0)
  have htop : vectorSpan (ZMod 2) (B7 : Set (V 3)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let W := vectorSpan (ZMod 2) (B7 : Set (V 3))
    have hmem : ∀ i j : Fin 7, wVec i - wVec j ∈ W := fun i j => by
      simpa only [vsub_eq_sub] using
        vsub_mem_vectorSpan (k := ZMod 2)
          (Finset.mem_coe.mpr (wVec_mem_B7 i)) (Finset.mem_coe.mpr (wVec_mem_B7 j))
    have he0 : (![1, 0, 0] : V 3) ∈ W := by
      have heq : wVec 5 - wVec 6 = (![1, 0, 0] : V 3) := by ext k; fin_cases k <;> decide
      exact heq ▸ hmem 5 6
    have he1 : (![0, 1, 0] : V 3) ∈ W := by
      have heq : wVec 4 - wVec 6 = (![0, 1, 0] : V 3) := by ext k; fin_cases k <;> decide
      exact heq ▸ hmem 4 6
    have he2 : (![0, 0, 1] : V 3) ∈ W := by
      have heq : wVec 2 - wVec 6 = (![0, 0, 1] : V 3) := by ext k; fin_cases k <;> decide
      exact heq ▸ hmem 2 6
    have hv : v = v 0 • (![1, 0, 0] : V 3) + v 1 • (![0, 1, 0] : V 3) + v 2 • (![0, 0, 1] : V 3) := by
      ext k; fin_cases k <;> simp
    rw [hv]
    exact W.add_mem (W.add_mem (W.smul_mem (v 0) he0) (W.smul_mem (v 1) he1)) (W.smul_mem (v 2) he2)
  rw [affRank, if_neg hne, htop, finrank_top, Module.finrank_fin_fun]

/-! ### 4. Elliptic Quadric Host `Q ⊆ 𝔽₂⁸` and `Q.card = 120` -/

def q0 (u : V 2) : ZMod 2 := u 0 + u 1 + u 0 * u 1
def q1 (u : V 2) : ZMod 2 := u 0 * u 1

def blk (x : V 8) (j : Fin 4) : V 2 :=
  fun r => x ⟨2 * j.val + r.val, by omega⟩

def q8 (x : V 8) : ZMod 2 :=
  q0 (blk x 0) + q1 (blk x 1) + q1 (blk x 2) + q1 (blk x 3)

def Q : Finset (V 8) := Finset.univ.filter (fun x => q8 x = 0)

def blkEquiv : V 8 ≃ (V 2 × V 2 × V 2 × V 2) where
  toFun x := (blk x 0, blk x 1, blk x 2, blk x 3)
  invFun p := fun k =>
    match k.val with
    | 0 => p.1 0
    | 1 => p.1 1
    | 2 => p.2.1 0
    | 3 => p.2.1 1
    | 4 => p.2.2.1 0
    | 5 => p.2.2.1 1
    | 6 => p.2.2.2 0
    | _ => p.2.2.2 1
  left_inv x := by ext k; fin_cases k <;> rfl
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (ext r; fin_cases r <;> rfl)

lemma card_Q : Q.card = 120 := by
  have h2 : (2 * (Q.card : ℤ)) = ∑ x : V 8, (1 + sgn (q8 x)) := by
    rw [Q, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [one_add_sgn_eq]
    by_cases hx : q8 x = 0 <;> simp [hx]
  have hsum : (∑ x : V 8, (1 + sgn (q8 x))) = 240 := by
    rw [Finset.sum_add_distrib]
    have hc : (∑ _x : V 8, (1 : ℤ)) = 256 := by
      simp [V, ZMod.card]
    rw [hc]
    have hq : (∑ x : V 8, sgn (q8 x)) =
        ∑ p : V 2 × V 2 × V 2 × V 2,
          sgn (q0 p.1) * sgn (q1 p.2.1) * sgn (q1 p.2.2.1) * sgn (q1 p.2.2.2) := by
      rw [← Equiv.sum_comp blkEquiv]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact sgn_add4 _ _ _ _
    rw [hq, sum_prod4_mul (fun u => sgn (q0 u)) (fun u => sgn (q1 u))
              (fun u => sgn (q1 u)) (fun u => sgn (q1 u))]
    have hs0 : (∑ u : V 2, sgn (q0 u)) = -2 := by decide
    have hs1 : (∑ u : V 2, sgn (q1 u)) = 2 := by decide
    rw [hs0, hs1]
    norm_num
  omega

/-! ### 5. Choice-Free Injection `{φ // IsAffHom B7 Q φ} ↪ Cube8` -/

abbrev Cube8 := V 8 × V 8 × V 8 × V 8

def evalCube (t : Cube8) (w : V 3) : V 8 :=
  t.1 + w 0 • t.2.1 + w 1 • t.2.2.1 + w 2 • t.2.2.2

def recoverCube (φ : ↥B7 → V 8) : Cube8 :=
  let p0 := φ ⟨wVec 0, wVec_mem_B7 0⟩
  let p1 := φ ⟨wVec 1, wVec_mem_B7 1⟩
  let p2 := φ ⟨wVec 2, wVec_mem_B7 2⟩
  let p4 := φ ⟨wVec 4, wVec_mem_B7 4⟩
  (p0 + p1 + p2, p1 + p2, p0 + p2, p0 + p4)

lemma zmod2_vec_add_self {n : ℕ} (u : V n) : u + u = 0 := by
  ext k
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (u k)

lemma zmod2_vec_sub_eq_add {n : ℕ} (u v : V n) : u - v = u + v := by
  ext k
  exact (by decide : ∀ a b : ZMod 2, a - b = a + b) (u k) (v k)

lemma recoverCube_spec {φ : ↥B7 → V 8} (h : IsAffHom B7 Q φ) :
    ∀ b : ↥B7, evalCube (recoverCube φ) b.1 = φ b := by
  rcases h with ⟨_, f, hf⟩
  have hlin : ∀ u : V 3, f u = f 0 + u 0 • (f (wVec 0) + f 0) +
      u 1 • (f (wVec 1) + f 0) + u 2 • (f (wVec 3) + f 0) := by
    intro u
    have hu : u = u 0 • wVec 0 + u 1 • wVec 1 + u 2 • wVec 3 := by
      ext k; fin_cases k <;> simp [wVec]
    have hfl : ∀ z : V 3, f.linear z = f z + f 0 := fun z => by
      have h := f.linearMap_vsub z 0
      simpa only [vsub_eq_sub, sub_zero, zmod2_vec_sub_eq_add] using h
    have hfu : f u + f 0 = u 0 • (f (wVec 0) + f 0) +
        u 1 • (f (wVec 1) + f 0) + u 2 • (f (wVec 3) + f 0) := by
      rw [← hfl u, ← hfl (wVec 0), ← hfl (wVec 1), ← hfl (wVec 3)]
      conv_lhs => rw [hu]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    ext k
    have hk := congrFun hfu k
    simp only [Pi.add_apply] at hk ⊢
    exact (by decide : ∀ fu f0 a b c : ZMod 2, fu + f0 = a + b + c → fu = f0 + a + b + c)
      (f u k) (f 0 k) ((u 0 • (f (wVec 0) + f 0)) k)
      ((u 1 • (f (wVec 1) + f 0)) k) ((u 2 • (f (wVec 3) + f 0)) k) hk
  have hw2 : f (wVec 2) = f 0 + f (wVec 0) + f (wVec 1) := by
    have h := hlin (wVec 2)
    have hc0 : wVec 2 0 = 1 := rfl
    have hc1 : wVec 2 1 = 1 := rfl
    have hc2 : wVec 2 2 = 0 := rfl
    rw [hc0, hc1, hc2, one_smul, one_smul, zero_smul, add_zero] at h
    rw [h]
    ext k
    exact (by decide : ∀ a b c : ZMod 2, a + (b + a) + (c + a) = a + b + c)
      (f 0 k) (f (wVec 0) k) (f (wVec 1) k)
  have hw4 : f (wVec 4) = f 0 + f (wVec 0) + f (wVec 3) := by
    have h := hlin (wVec 4)
    have hc0 : wVec 4 0 = 1 := rfl
    have hc1 : wVec 4 1 = 0 := rfl
    have hc2 : wVec 4 2 = 1 := rfl
    rw [hc0, hc1, hc2, one_smul, zero_smul, one_smul, add_zero] at h
    rw [h]
    ext k
    exact (by decide : ∀ a b c : ZMod 2, a + (b + a) + (c + a) = a + b + c)
      (f 0 k) (f (wVec 0) k) (f (wVec 3) k)
  have hx : (recoverCube φ).1 = f 0 := by
    change φ ⟨wVec 0, _⟩ + φ ⟨wVec 1, _⟩ + φ ⟨wVec 2, _⟩ = f 0
    rw [← hf ⟨wVec 0, _⟩, ← hf ⟨wVec 1, _⟩, ← hf ⟨wVec 2, _⟩, hw2]
    ext k
    exact (by decide : ∀ x a b : ZMod 2, a + b + (x + a + b) = x)
      (f 0 k) (f (wVec 0) k) (f (wVec 1) k)
  have ha : (recoverCube φ).2.1 = f (wVec 0) + f 0 := by
    change φ ⟨wVec 1, _⟩ + φ ⟨wVec 2, _⟩ = f (wVec 0) + f 0
    rw [← hf ⟨wVec 1, _⟩, ← hf ⟨wVec 2, _⟩, hw2]
    ext k
    exact (by decide : ∀ x a b : ZMod 2, b + (x + a + b) = a + x)
      (f 0 k) (f (wVec 0) k) (f (wVec 1) k)
  have hb : (recoverCube φ).2.2.1 = f (wVec 1) + f 0 := by
    change φ ⟨wVec 0, _⟩ + φ ⟨wVec 2, _⟩ = f (wVec 1) + f 0
    rw [← hf ⟨wVec 0, _⟩, ← hf ⟨wVec 2, _⟩, hw2]
    ext k
    exact (by decide : ∀ x a b : ZMod 2, a + (x + a + b) = b + x)
      (f 0 k) (f (wVec 0) k) (f (wVec 1) k)
  have hc : (recoverCube φ).2.2.2 = f (wVec 3) + f 0 := by
    change φ ⟨wVec 0, _⟩ + φ ⟨wVec 4, _⟩ = f (wVec 3) + f 0
    rw [← hf ⟨wVec 0, _⟩, ← hf ⟨wVec 4, _⟩, hw4]
    ext k
    exact (by decide : ∀ x a c : ZMod 2, a + (x + a + c) = c + x)
      (f 0 k) (f (wVec 0) k) (f (wVec 3) k)
  intro b
  rw [evalCube, hx, ha, hb, hc, ← hlin b.1, hf b]

lemma homAff_B7_Q_le :
    (128 * (homAff B7 Q : ℤ)) ≤
      ∑ t : Cube8, ∏ i : Fin 7, (1 + sgn (q8 (evalCube t (wVec i)))) := by
  classical
  let HomType := {φ : ↥B7 → V 8 // IsAffHom B7 Q φ}
  let emb : HomType ↪ Cube8 :=
    ⟨fun x => recoverCube x.1, fun x₁ x₂ hrec => by
      dsimp only at hrec
      apply Subtype.ext
      funext b
      rw [← recoverCube_spec x₁.2 b, ← recoverCube_spec x₂.2 b, hrec]⟩
  let P (t : Cube8) : ℤ := ∏ i : Fin 7, (1 + sgn (q8 (evalCube t (wVec i))))
  have hP_nonneg : ∀ t : Cube8, 0 ≤ P t := fun t =>
    Finset.prod_nonneg fun i _ => one_add_sgn_nonneg _
  have hP_emb : ∀ x : HomType, P (emb x) = 128 := fun x => by
    have hcongr : P (emb x) = ∏ _i : Fin 7, (2 : ℤ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hev : evalCube (recoverCube x.1) (wVec i) = x.1 ⟨wVec i, wVec_mem_B7 i⟩ :=
        recoverCube_spec x.2 ⟨wVec i, wVec_mem_B7 i⟩
      have hq0 : q8 (x.1 ⟨wVec i, wVec_mem_B7 i⟩) = 0 :=
        (Finset.mem_filter.mp (x.2.1 _)).2
      change 1 + sgn (q8 (evalCube (recoverCube x.1) (wVec i))) = 2
      rw [hev, hq0]
      rfl
    rw [hcongr]
    decide
  have hsub : ∑ t ∈ (Finset.univ : Finset HomType).map emb, P t ≤
      ∑ t ∈ (Finset.univ : Finset Cube8), P t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hP_nonneg t
  have hmap : ∑ t ∈ (Finset.univ : Finset HomType).map emb, P t = 128 * (homAff B7 Q : ℤ) := by
    rw [Finset.sum_map]
    simp_rw [hP_emb]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]
    rfl
  rwa [hmap] at hsub

/-! ### 6. 4-Block Walsh Factorization to 2,048-Step `sumPow` Kernel Evaluation -/

abbrev Block4 := V 2 × V 2 × V 2 × V 2

def evalBlk (t : Block4) (w : V 3) : V 2 :=
  t.1 + w 0 • t.2.1 + w 1 • t.2.2.1 + w 2 • t.2.2.2

def cubeBlkEquiv : Cube8 ≃ (Block4 × Block4 × Block4 × Block4) where
  toFun t :=
    let b (j : Fin 4) : Block4 := (blk t.1 j, blk t.2.1 j, blk t.2.2.1 j, blk t.2.2.2 j)
    (b 0, b 1, b 2, b 3)
  invFun p :=
    let p0 := p.1
    let p1 := p.2.1
    let p2 := p.2.2.1
    let p3 := p.2.2.2
    (blkEquiv.symm (p0.1, p1.1, p2.1, p3.1),
     blkEquiv.symm (p0.2.1, p1.2.1, p2.2.1, p3.2.1),
     blkEquiv.symm (p0.2.2.1, p1.2.2.1, p2.2.2.1, p3.2.2.1),
     blkEquiv.symm (p0.2.2.2, p1.2.2.2, p2.2.2.2, p3.2.2.2))
  left_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> exact blkEquiv.symm_apply_apply _
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (ext r; fin_cases r <;> rfl)

lemma blk_evalCube (t : Cube8) (w : V 3) (j : Fin 4) :
    blk (evalCube t w) j = evalBlk (blk t.1 j, blk t.2.1 j, blk t.2.2.1 j, blk t.2.2.2 j) w := rfl

def blockWalsh (qf : V 2 → ZMod 2) (chi : ℕ) : ℤ :=
  ∑ t : Block4, ∏ i : Fin 7, if chi.testBit i.val then sgn (qf (evalBlk t (wVec i))) else 1

def pop7Parity (x : ℕ) : ℕ :=
  (x &&& 1) ^^^ ((x >>> 1) &&& 1) ^^^ ((x >>> 2) &&& 1) ^^^ ((x >>> 3) &&& 1) ^^^
  ((x >>> 4) &&& 1) ^^^ ((x >>> 5) &&& 1) ^^^ ((x >>> 6) &&& 1)

lemma blockWalsh_q0_eq (chi : ℕ) (hchi : chi < 128) :
    blockWalsh q0 chi = (if pop7Parity chi == 0 then 1 else -1) * blockWalsh q1 chi := by
  let shiftEquiv : Block4 ≃ Block4 :=
    { toFun := fun t => (t.1 + ![1, 1], t.2.1, t.2.2.1, t.2.2.2)
      invFun := fun t => (t.1 + ![1, 1], t.2.1, t.2.2.1, t.2.2.2)
      left_inv := fun t => by
        refine Prod.ext ?_ rfl
        dsimp only
        rw [add_assoc, zmod2_vec_add_self, add_zero]
      right_inv := fun t => by
        refine Prod.ext ?_ rfl
        dsimp only
        rw [add_assoc, zmod2_vec_add_self, add_zero] }
  unfold blockWalsh
  rw [← Equiv.sum_comp shiftEquiv]
  have hq01 : ∀ u : V 2, q0 (u + ![1, 1]) = 1 + q1 u := by decide
  have hterm : ∀ t : Block4,
      (∏ i : Fin 7, if chi.testBit i.val then sgn (q0 (evalBlk (shiftEquiv t) (wVec i))) else 1) =
        (∏ i : Fin 7, if chi.testBit i.val then (-1 : ℤ) else 1) *
          (∏ i : Fin 7, if chi.testBit i.val then sgn (q1 (evalBlk t (wVec i))) else 1) := by
    intro t
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hev : evalBlk (shiftEquiv t) (wVec i) = evalBlk t (wVec i) + ![1, 1] := by
      dsimp [evalBlk, shiftEquiv]
      abel
    by_cases hb : chi.testBit i.val
    · simp only [hb, ↓reduceIte, hev, hq01, sgn_one_add, neg_one_mul]
    · simp [hb]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hfin : ∀ c : Fin 128,
      (∏ i : Fin 7, if c.val.testBit i.val then (-1 : ℤ) else 1) =
        if pop7Parity c.val == 0 then 1 else -1 := by decide
  exact hfin ⟨chi, hchi⟩

def codeWord (m : ℕ) : ℕ :=
  let u := m &&& 1
  let a := (m >>> 1) &&& 1
  let b := (m >>> 2) &&& 1
  let c := (m >>> 3) &&& 1
  (u ^^^ a) |||
  ((u ^^^ b) <<< 1) |||
  ((u ^^^ a ^^^ b) <<< 2) |||
  ((u ^^^ c) <<< 3) |||
  ((u ^^^ a ^^^ c) <<< 4) |||
  ((u ^^^ b ^^^ c) <<< 5) |||
  ((u ^^^ a ^^^ b ^^^ c) <<< 6)

def inDualCode (v : ℕ) : Bool :=
  (pop7Parity (v &&& 127) == 0) &&
  (pop7Parity (v &&& 85) == 0) &&
  (pop7Parity (v &&& 102) == 0) &&
  (pop7Parity (v &&& 120) == 0)

def w1Val (chi : ℕ) : ℤ :=
  16 * sumPow 4 (fun m0 => if inDualCode (chi &&& codeWord m0) then 1 else 0) 0

def linEval (m : V 4) (w : V 3) : ZMod 2 :=
  m 0 + w 0 * m 1 + w 1 * m 2 + w 2 * m 3

def splitCoordEquiv : Block4 ≃ (V 4 × V 4) where
  toFun t :=
    (![t.1 0, t.2.1 0, t.2.2.1 0, t.2.2.2 0],
     ![t.1 1, t.2.1 1, t.2.2.1 1, t.2.2.2 1])
  invFun p :=
    (![p.1 0, p.2 0], ![p.1 1, p.2 1], ![p.1 2, p.2 2], ![p.1 3, p.2 3])
  left_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (ext r; fin_cases r <;> rfl)
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> (ext k; fin_cases k <;> rfl)

lemma codeWord_lt (k : Fin 16) : codeWord k.val < 128 := by
  revert k
  decide

lemma linEval_ofMask_eq (k : Fin 16) (i : Fin 7) :
    linEval (ofMask 4 k.val) (wVec i) = if (codeWord k.val).testBit i.val then 1 else 0 := by
  revert k i
  decide

lemma inDualCode_iff (v : Fin 128) :
    inDualCode v.val = true ↔
      ((∑ i : Fin 7, if v.val.testBit i.val then (1 : ZMod 2) else 0) = 0 ∧
       (∑ i : Fin 7, if v.val.testBit i.val then wVec i 0 else 0) = 0 ∧
       (∑ i : Fin 7, if v.val.testBit i.val then wVec i 1 else 0) = 0 ∧
       (∑ i : Fin 7, if v.val.testBit i.val then wVec i 2 else 0) = 0) := by
  revert v
  decide

lemma blockWalsh_q1_eq_w1Val (chi : ℕ) :
    blockWalsh q1 chi = w1Val chi := by
  unfold blockWalsh
  rw [← Equiv.sum_comp splitCoordEquiv.symm, Fintype.sum_prod_type]
  have hinner : ∀ m0 : V 4,
      (∑ m1 : V 4, ∏ i : Fin 7, if chi.testBit i.val then
        sgn (q1 (evalBlk (splitCoordEquiv.symm (m0, m1)) (wVec i))) else 1) =
      if (∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) else 0) = 0 ∧
         (∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 0 else 0) = 0 ∧
         (∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 1 else 0) = 0 ∧
         (∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 2 else 0) = 0
      then 16 else 0 := by
    intro m0
    have hq1_ev : ∀ (m1 : V 4) (i : Fin 7),
        q1 (evalBlk (splitCoordEquiv.symm (m0, m1)) (wVec i)) =
          linEval m0 (wVec i) * linEval m1 (wVec i) := by
      intro m1 i
      dsimp only [q1, evalBlk, splitCoordEquiv, Equiv.coe_fn_symm_mk, linEval]
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have hprod_eq : ∀ m1 : V 4,
        (∏ i : Fin 7, if chi.testBit i.val then
          sgn (q1 (evalBlk (splitCoordEquiv.symm (m0, m1)) (wVec i))) else 1) =
        sgn (m1 0 * (∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) else 0)) *
        sgn (m1 1 * (∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 0 else 0)) *
        sgn (m1 2 * (∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 1 else 0)) *
        sgn (m1 3 * (∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 2 else 0)) := by
      intro m1
      have hite : ∀ i : Fin 7,
          (if chi.testBit i.val then sgn (linEval m0 (wVec i) * linEval m1 (wVec i)) else 1) =
          sgn (if chi.testBit i.val then linEval m0 (wVec i) * linEval m1 (wVec i) else 0) := fun i => by
        by_cases hb : chi.testBit i.val <;> simp [hb, sgn_zero]
      simp_rw [hq1_ev, hite]
      rw [prod_sgn_eq_sgn_sum, ← sgn_add4]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : chi.testBit i.val
      · simp only [hb, ↓reduceIte, linEval]
        ring
      · simp [hb]
    simp_rw [hprod_eq]
    let v4Equiv : V 4 ≃ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
      { toFun := fun v => (v 0, v 1, v 2, v 3)
        invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
        left_inv := fun v => by ext k; fin_cases k <;> rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp v4Equiv.symm]
    let c0Val : ZMod 2 := ∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) else 0
    let c1Val : ZMod 2 := ∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 0 else 0
    let c2Val : ZMod 2 := ∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 1 else 0
    let c3Val : ZMod 2 := ∑ i : Fin 7, if chi.testBit i.val then linEval m0 (wVec i) * wVec i 2 else 0
    have hcongr : (∑ p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
          sgn (v4Equiv.symm p 0 * c0Val) *
          sgn (v4Equiv.symm p 1 * c1Val) *
          sgn (v4Equiv.symm p 2 * c2Val) *
          sgn (v4Equiv.symm p 3 * c3Val)) =
        ∑ p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
          sgn (p.1 * c0Val) * sgn (p.2.1 * c1Val) * sgn (p.2.2.1 * c2Val) * sgn (p.2.2.2 * c3Val) :=
      rfl
    change (∑ p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
        sgn (v4Equiv.symm p 0 * c0Val) * sgn (v4Equiv.symm p 1 * c1Val) *
        sgn (v4Equiv.symm p 2 * c2Val) * sgn (v4Equiv.symm p 3 * c3Val)) =
      if c0Val = 0 ∧ c1Val = 0 ∧ c2Val = 0 ∧ c3Val = 0 then 16 else 0
    rw [hcongr, sum_prod4_mul (fun b => sgn (b * c0Val)) (fun b => sgn (b * c1Val))
          (fun b => sgn (b * c2Val)) (fun b => sgn (b * c3Val)),
        sum_zmod2_sgn_mul, sum_zmod2_sgn_mul, sum_zmod2_sgn_mul, sum_zmod2_sgn_mul]
    by_cases hc0 : c0Val = 0 <;>
    by_cases hc1 : c1Val = 0 <;>
    by_cases hc2 : c2Val = 0 <;>
    by_cases hc3 : c3Val = 0 <;>
    simp [hc0, hc1, hc2, hc3]
  simp_rw [hinner]
  rw [sum_V_eq_sumPow 4]
  unfold w1Val
  rw [← sumPow_const_mul]
  refine sumPow_congr 4 0 fun k hk => ?_
  simp only [zero_add]
  let kF : Fin 16 := ⟨k, hk⟩
  have hcw_lt : chi &&& codeWord k < 128 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (codeWord_lt kF)
  let vF : Fin 128 := ⟨chi &&& codeWord k, hcw_lt⟩
  have hs0 : (∑ i : Fin 7, if chi.testBit i.val then linEval (ofMask 4 k) (wVec i) else 0) =
      ∑ i : Fin 7, if vF.val.testBit i.val then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if chi.testBit i.val then linEval (ofMask 4 kF.val) (wVec i) else 0) =
      if (chi &&& codeWord k).testBit i.val then 1 else 0
    rw [linEval_ofMask_eq kF i, Nat.testBit_and]
    cases chi.testBit i.val <;> cases (codeWord kF.val).testBit i.val <;> rfl
  have hs1 : (∑ i : Fin 7, if chi.testBit i.val then linEval (ofMask 4 k) (wVec i) * wVec i 0 else 0) =
      ∑ i : Fin 7, if vF.val.testBit i.val then wVec i 0 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if chi.testBit i.val then linEval (ofMask 4 kF.val) (wVec i) * wVec i 0 else 0) =
      if (chi &&& codeWord k).testBit i.val then wVec i 0 else 0
    rw [linEval_ofMask_eq kF i, Nat.testBit_and]
    cases chi.testBit i.val <;> cases (codeWord kF.val).testBit i.val <;> simp
  have hs2 : (∑ i : Fin 7, if chi.testBit i.val then linEval (ofMask 4 k) (wVec i) * wVec i 1 else 0) =
      ∑ i : Fin 7, if vF.val.testBit i.val then wVec i 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if chi.testBit i.val then linEval (ofMask 4 kF.val) (wVec i) * wVec i 1 else 0) =
      if (chi &&& codeWord k).testBit i.val then wVec i 1 else 0
    rw [linEval_ofMask_eq kF i, Nat.testBit_and]
    cases chi.testBit i.val <;> cases (codeWord kF.val).testBit i.val <;> simp
  have hs3 : (∑ i : Fin 7, if chi.testBit i.val then linEval (ofMask 4 k) (wVec i) * wVec i 2 else 0) =
      ∑ i : Fin 7, if vF.val.testBit i.val then wVec i 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if chi.testBit i.val then linEval (ofMask 4 kF.val) (wVec i) * wVec i 2 else 0) =
      if (chi &&& codeWord k).testBit i.val then wVec i 2 else 0
    rw [linEval_ofMask_eq kF i, Nat.testBit_and]
    cases chi.testBit i.val <;> cases (codeWord kF.val).testBit i.val <;> simp
  rw [hs0, hs1, hs2, hs3]
  have hiff := inDualCode_iff vF
  by_cases hd : inDualCode vF.val = true
  · have h4 := hiff.mp hd
    change (if _ then (16 : ℤ) else 0) = 16 * if inDualCode vF.val = true then 1 else 0
    rw [if_pos h4, if_pos hd, mul_one]
  · have h4 : ¬ ((∑ i : Fin 7, if vF.val.testBit i.val then (1 : ZMod 2) else 0) = 0 ∧
        (∑ i : Fin 7, if vF.val.testBit i.val then wVec i 0 else 0) = 0 ∧
        (∑ i : Fin 7, if vF.val.testBit i.val then wVec i 1 else 0) = 0 ∧
        (∑ i : Fin 7, if vF.val.testBit i.val then wVec i 2 else 0) = 0) :=
      fun h => hd (hiff.mpr h)
    change (if _ then (16 : ℤ) else 0) = 16 * if inDualCode vF.val = true then 1 else 0
    rw [if_neg h4, if_neg hd, mul_zero]

def pow4Int : ℤ → ℤ
  | .ofNat n => .ofNat ((n * n) * (n * n))
  | .negSucc n => .ofNat (((n + 1) * (n + 1)) * ((n + 1) * (n + 1)))

lemma pow4Int_eq (x : ℤ) : pow4Int x = x * x * x * x := by
  cases x with
  | ofNat n =>
    simp only [pow4Int, Int.ofNat_eq_natCast]
    push_cast
    ring
  | negSucc n =>
    simp only [pow4Int, Int.ofNat_eq_natCast]
    have hn : Int.negSucc n = - ((n : ℤ) + 1) := rfl
    rw [hn]
    push_cast
    ring

def totalWalshFast : ℤ :=
  sumPow 7 (fun chi =>
    let w4 := pow4Int (w1Val chi)
    if pop7Parity chi == 0 then w4 else -w4) 0

theorem totalWalshFast_eq : totalWalshFast = 128 * 20920320 := by decide

lemma cube_walsh_sum_eq :
    (∑ t : Cube8, ∏ i : Fin 7, (1 + sgn (q8 (evalCube t (wVec i))))) = 128 * 20920320 := by
  have hstep1 : ∀ t : Cube8,
      (∏ i : Fin 7, (1 + sgn (q8 (evalCube t (wVec i))))) =
        sumPow 7 (fun chi => ∏ i : Fin 7, if chi.testBit i.val then sgn (q8 (evalCube t (wVec i))) else 1) 0 :=
    fun t => (prod_one_add_eq_sumPow 7 (fun k =>
      if hk : k < 7 then sgn (q8 (evalCube t (wVec ⟨k, hk⟩))) else 0)).trans
      (sumPow_congr 7 0 fun chi _ => by
        simp only [zero_add]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [i.isLt])
  simp_rw [hstep1]
  rw [sum_sumPow]
  have hfact : ∀ chi < 128,
      (∑ t : Cube8, ∏ i : Fin 7, if chi.testBit i.val then sgn (q8 (evalCube t (wVec i))) else 1) =
        let w4 := pow4Int (w1Val chi)
        if pop7Parity chi == 0 then w4 else -w4 := by
    intro chi hchi
    rw [← Equiv.sum_comp cubeBlkEquiv.symm]
    let g0 (u : Block4) : ℤ := ∏ i : Fin 7, if chi.testBit i.val then sgn (q0 (evalBlk u (wVec i))) else 1
    let g1 (u : Block4) : ℤ := ∏ i : Fin 7, if chi.testBit i.val then sgn (q1 (evalBlk u (wVec i))) else 1
    have heq : ∀ p : Block4 × Block4 × Block4 × Block4,
        (∏ i : Fin 7, if chi.testBit i.val then sgn (q8 (evalCube (cubeBlkEquiv.symm p) (wVec i))) else 1) =
          g0 p.1 * g1 p.2.1 * g1 p.2.2.1 * g1 p.2.2.2 := by
      intro p
      have hp : cubeBlkEquiv (cubeBlkEquiv.symm p) = p := cubeBlkEquiv.apply_symm_apply p
      have hb0 : (blk (cubeBlkEquiv.symm p).1 0, blk (cubeBlkEquiv.symm p).2.1 0,
                  blk (cubeBlkEquiv.symm p).2.2.1 0, blk (cubeBlkEquiv.symm p).2.2.2 0) = p.1 :=
        congrArg Prod.fst hp
      have hb1 : (blk (cubeBlkEquiv.symm p).1 1, blk (cubeBlkEquiv.symm p).2.1 1,
                  blk (cubeBlkEquiv.symm p).2.2.1 1, blk (cubeBlkEquiv.symm p).2.2.2 1) = p.2.1 :=
        congrArg (fun x => x.2.1) hp
      have hb2 : (blk (cubeBlkEquiv.symm p).1 2, blk (cubeBlkEquiv.symm p).2.1 2,
                  blk (cubeBlkEquiv.symm p).2.2.1 2, blk (cubeBlkEquiv.symm p).2.2.2 2) = p.2.2.1 :=
        congrArg (fun x => x.2.2.1) hp
      have hb3 : (blk (cubeBlkEquiv.symm p).1 3, blk (cubeBlkEquiv.symm p).2.1 3,
                  blk (cubeBlkEquiv.symm p).2.2.1 3, blk (cubeBlkEquiv.symm p).2.2.2 3) = p.2.2.2 :=
        congrArg (fun x => x.2.2.2) hp
      dsimp only [g0, g1]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hb : chi.testBit i.val
      · simp only [hb, ↓reduceIte, q8, blk_evalCube, hb0, hb1, hb2, hb3, sgn_add4]
      · simp [hb]
    simp_rw [heq]
    rw [sum_prod4_mul g0 g1 g1 g1]
    change blockWalsh q0 chi * blockWalsh q1 chi * blockWalsh q1 chi * blockWalsh q1 chi = _
    rw [blockWalsh_q0_eq chi hchi, blockWalsh_q1_eq_w1Val chi, pow4Int_eq]
    by_cases hp : (pop7Parity chi == 0) <;> simp [hp] <;> ring
  have htot : sumPow 7 (fun chi => ∑ t : Cube8,
      ∏ i : Fin 7, if chi.testBit i.val then sgn (q8 (evalCube t (wVec i))) else 1) 0 = totalWalshFast := by
    refine sumPow_congr 7 0 fun chi hchi => ?_
    simpa only [zero_add] using hfact chi hchi
  rw [htot, totalWalshFast_eq]

lemma homAff_B7_Q_le_num : homAff B7 Q ≤ 20920320 := by
  have h := homAff_B7_Q_le
  rw [cube_walsh_sum_eq] at h
  omega

end ProofInternal

/-- Negative resolution of Conjecture 1.12: some affine configuration over `𝔽₂` is not
Sidorenko. -/
theorem conjecture112_false : ¬ Conjecture112 := by
  intro hC
  have hSid := hC 3 ProofInternal.B7 8 ProofInternal.Q
  rw [ProofInternal.card_Q, ProofInternal.card_B7, ProofInternal.affRank_B7] at hSid
  have hle := ProofInternal.homAff_B7_Q_le_num
  have hmul : homAff ProofInternal.B7 ProofInternal.Q * (2 ^ 8) ^ 7 ≤ 20920320 * (2 ^ 8) ^ 7 :=
    Nat.mul_le_mul_right ((2 ^ 8) ^ 7) hle
  have hcomb : 120 ^ 7 * (2 ^ 8) ^ 4 ≤ 20920320 * (2 ^ 8) ^ 7 := hSid.trans hmul
  omega

end FredericksonYepremyan230813489C112
