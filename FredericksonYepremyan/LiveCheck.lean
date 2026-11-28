/-!
# 1-Click Zero-Import Browser Check: Disproof of Frederickson–Yepremyan Conjecture 1.12
* Configuration: `B₇ = 𝔽₂³ \ {(1,1,1)}` (7 points, affine rank 4).
* Host: 120-point elliptic quadric `Q = {q = 0} ⊆ 𝔽₂⁸`,
  `q(x) = (x₀ ⊕ x₁ ⊕ x₀x₁) ⊕ x₂x₃ ⊕ x₄x₅ ⊕ x₆x₇`.
* Exact homomorphism count: `hom_aff(B₇, Q) = 20,920,320 < 120⁷ / 2²⁴`.
-/

abbrev V2 := Bool × Bool
def sumB (f : Bool → Int) : Int := f false + f true
def sumV2 (f : V2 → Int) : Int := sumB fun a => sumB fun b => f (a, b)

def xor2 (u v : V2) : V2 := (xor u.1 v.1, xor u.2 v.2)
def qE (u : V2) : Bool := xor (xor u.1 u.2) (u.1 && u.2)
def qH (u : V2) : Bool := u.1 && u.2

/-- `|Q| = 120` points in `𝔽₂⁸ = (𝔽₂²)⁴` (checked over all `4⁴ = 256` vectors). -/
def cardQ : Int :=
  sumV2 fun u0 => sumV2 fun u1 => sumV2 fun u2 => sumV2 fun u3 =>
    if xor (xor (qE u0) (qH u1)) (xor (qH u2) (qH u3)) then 0 else 1

theorem card_Q_eq : cardQ = 120 := by decide

/-- Degree-2 cube closure on each 2-bit block: the 8 vertices of every affine 3-cube sum to `0`,
so 7 vertices in `Q` automatically force the missing 8th vertex `(1,1,1)` onto `Q`. -/
def allB (p : Bool → Bool) : Bool := p false && p true
def allV2 (p : V2 → Bool) : Bool := allB fun a => allB fun b => p (a, b)

def cubeZero (q : V2 → Bool) : Bool :=
  allV2 fun y0 => allV2 fun y1 => allV2 fun y2 => allV2 fun y3 =>
    let y01 := xor2 y0 y1; let y02 := xor2 y0 y2; let y12 := xor2 y1 y2
    !(xor (xor (xor (q y0) (q y1)) (xor (q y2) (q y3)))
          (xor (xor (q (xor2 y01 y2)) (q (xor2 y01 y3)))
               (xor (q (xor2 y02 y3)) (q (xor2 y12 y3)))))

theorem cube_closure_holds : (cubeZero qE && cubeZero qH) = true := by decide

/-- Fast 1-block Walsh sum over `(y0, y1, y2, y3) ∈ (𝔽₂²)⁴` by factoring `𝔽₂² = 𝔽₂ × 𝔽₂`:
for `qH(a,b) = a·b`, summing over the second coordinates `(b0,b1,b2,b3)` tests whether the 4
parity-check equations of the `[7,4]` Hamming code vanish on `(a0,a1,a2,a3)` (`16` steps vs `256`). -/
def walshH (s0 s1 s2 s3 s4 s5 s6 : Bool) : Int :=
  16 * sumB fun a0 => sumB fun a1 => sumB fun a2 => sumB fun a3 =>
    let a01 := xor a0 a1; let a02 := xor a0 a2
    let p0 := xor (xor (s0 && a0) (s4 && xor a01 a2)) (xor (s5 && xor a01 a3) (s6 && xor a02 a3))
    let p1 := xor (s1 && a1) (xor (s4 && xor a01 a2) (s5 && xor a01 a3))
    let p2 := xor (s2 && a2) (xor (s4 && xor a01 a2) (s6 && xor a02 a3))
    let p3 := xor (s3 && a3) (xor (s5 && xor a01 a3) (s6 && xor a02 a3))
    if p0 || p1 || p2 || p3 then 0 else 1

/-- Shifting `(a,b) ↦ (a⊕1, b⊕1)` turns `qE(a,b) = a⊕b⊕ab` into `1 ⊕ ab`, flipping sign on odd `|S|`. -/
def totalWalsh : Int :=
  sumB fun s0 => sumB fun s1 => sumB fun s2 => sumB fun s3 =>
  sumB fun s4 => sumB fun s5 => sumB fun s6 =>
    let w := walshH s0 s1 s2 s3 s4 s5 s6
    let w4 := (w * w) * (w * w)
    let odd := xor (xor (xor s0 s1) (xor s2 s3)) (xor (xor s4 s5) s6)
    if odd then -w4 else w4

/-- Exact count: `2⁷ · hom_aff(B₇, Q) = ∑_{S ⊆ B₇} E_E(S) · E_H(S)³ = 128 × 20,920,320`. -/
theorem exact_hom_count : totalWalsh = 128 * 20920320 := by decide

/-- Strict Sidorenko violation: `|Q|⁷ · (2⁸)⁴ > hom_aff(B₇, Q) · (2⁸)⁷`. -/
theorem sidorenko_violated : 120 ^ 7 * 256 ^ 4 > 20920320 * 256 ^ 7 := by decide

#print axioms card_Q_eq
#print axioms exact_hom_count
#print axioms sidorenko_violated
