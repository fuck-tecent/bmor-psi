import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMarkovBase

/-!
# Decimal Markov Trigonometry, Chebyshev Recurrence & Tangent Tree Soundness

Pure-`Nat` verified trigonometric evaluation (`S = 10^10`), shifted Chebyshev recurrence
for `1 + cos(2 * pi * d * theta)` (`d = 1..9`), weighted AM-GM tangent decision trees,
and symmetric piecewise-linear Markov certificate bridge for Maynard (2019) Lemmas 10.3 and 10.4.
-/

namespace Maynard2019PrimesMissingDecimalDigit

section PureNatTrig

/-- Fixed-point scale `S = 10^10`. -/
def S10 : ℕ := 10000000000

/-- Lower approximation of `pi * 10^10`: `31415926535 < pi * 10^10 < 31415926536`. -/
def PI10_LO : ℕ := 31415926535

/-- Pure-`Nat` degree-10 Taylor approximation of `S10 * cos(x / S10)` for `x / S10 ∈ [0, pi/4]`. -/
def cosNat10 (x : ℕ) : ℕ :=
  let x2 := (x * x) / S10
  let x4 := (x2 * x2) / S10
  let x6 := (x4 * x2) / S10
  let x8 := (x4 * x4) / S10
  let x10 := (x8 * x2) / S10
  S10 + x4 / 24 + x8 / 40320 - x2 / 2 - x6 / 720 - x10 / 3628800

/-- Pure-`Nat` degree-9 Taylor approximation of `S10 * sin(x / S10)` for `x / S10 ∈ [0, pi/4]`. -/
def sinNat10 (x : ℕ) : ℕ :=
  let x2 := (x * x) / S10
  let x3 := (x2 * x) / S10
  let x5 := (x3 * x2) / S10
  let x7 := (x5 * x2) / S10
  let x9 := (x7 * x2) / S10
  x + x5 / 120 + x9 / 362880 - x3 / 6 - x7 / 5040

/-- Pure-`Nat` approximation of `S10 * (1 + cos(2 * pi * m / M))` using octant reduction. -/
def cos1Shifted (m M : ℕ) : ℕ :=
  let r0 := m % M
  let r := match Nat.ble (2 * r0) M with | true => r0 | false => M - r0
  let M2 := M / 2
  let M4 := M / 4
  let M8 := M / 8
  match Nat.ble r M8 with
  | true => S10 + cosNat10 ((2 * PI10_LO * r) / M)
  | false =>
    match Nat.ble r M4 with
    | true => S10 + sinNat10 ((2 * PI10_LO * (M4 - r)) / M)
    | false =>
      match Nat.ble r (M4 + M8) with
      | true => S10 - sinNat10 ((2 * PI10_LO * (r - M4)) / M)
      | false => S10 - cosNat10 ((2 * PI10_LO * (M2 - r)) / M)

/-- Tail-recursive shifted Chebyshev accumulator for `∑ c_k * u_k`. -/
def chebAccum (u1 : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | c :: cs, uk, uprev, acc =>
      chebAccum u1 cs (4 * S10 + (2 * u1 * uk) / S10 - 2 * u1 - 2 * uk - uprev) uk (acc + c * uk)

/-- Pure-`Nat` minimum via `Nat.ble`. -/
def minNat (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => a | false => b

lemma minNat_eq_or (a b : ℕ) : minNat a b = a ∨ minNat a b = b := by
  dsimp only [minNat]; cases Nat.ble a b <;> simp

/-- Pure-`Nat` upper bound on `S10 * (‖digitFactor10 a₀ (m / M)‖ / 9)^2` using ONE
`cos1Shifted` call and the shifted Chebyshev recurrence. -/
def gUpperCheb (c1 c2 c3 c4 c5 c6 c7 c8 c9 m M : ℕ) : ℕ :=
  let u1 := cos1Shifted m M
  let tot := 2 * chebAccum u1 [c1, c2, c3, c4, c5, c6, c7, c8, c9] u1 (2 * S10) 0 + 400000
  let val := (tot - 63 * S10 + 80) / 81
  minNat val S10

end PureNatTrig

section TaylorBounds

/-- Helper: if `Nat.ble a b = false`, then `b < a`. -/
private lemma gt_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  push Not at hle
  have ht : Nat.ble a b = true := Nat.ble_eq.mpr hle
  rw [h] at ht
  exact Bool.noConfusion ht

/-- Helper: if `f 0 = 0` and `f' x ≥ 0` on `[0, ∞)`, then `f x ≥ 0` on `[0, ∞)`. -/
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hderiv y).deriv]; exact hnn y (interior_subset hy))
  have h := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  linarith

lemma sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (by simp) (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) x hx
  linarith

lemma cos_ge_deg2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (by norm_num)
    (fun t => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      convert h1.sub h2 using 1; ring)
    (fun t ht => by linarith [sin_le_self_nonneg ht]) x hx
  linarith

lemma sin_ge_deg3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by norm_num)
    (fun t => by
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by norm_num; ring)
      exact (Real.hasDerivAt_sin t).sub h2)
    (fun t ht => by linarith [cos_ge_deg2 ht]) x hx
  linarith

lemma cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (fun t ht => by linarith [sin_ge_deg3 ht]) x hx
  linarith

lemma sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by norm_num; ring)
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_deg4 ht]) x hx
  linarith

lemma cos_ge_deg6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
          (-(t - t ^ 3 / 6 + t ^ 5 / 120)) t :=
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).congr_deriv
          (by norm_num; ring)
      exact ((Real.hasDerivAt_cos t).sub h1).congr_deriv (by ring))
    (fun t ht => by linarith [sin_le_deg5 ht]) x hx
  linarith

lemma sin_ge_deg7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t :=
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).congr_deriv
          (by norm_num; ring)
      exact (Real.hasDerivAt_sin t).sub h1)
    (fun t ht => by linarith [cos_ge_deg6 ht]) x hx
  linarith

lemma cos_le_deg8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320)
          (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t :=
        (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (fun t ht => by linarith [sin_ge_deg7 ht]) x hx
  linarith

lemma sin_le_deg9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t :=
        (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).congr_deriv (by norm_num; ring)
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => by linarith [cos_le_deg8 ht]) x hx
  linarith

lemma cos_ge_deg10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ =>
            1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800)
          (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880)) t :=
        ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).congr_deriv
          (by norm_num; ring)
      exact ((Real.hasDerivAt_cos t).sub h1).congr_deriv (by ring))
    (fun t ht => by linarith [sin_le_deg9 ht]) x hx
  linarith

lemma sin_ge_deg11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ =>
            u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) t :=
        ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)).congr_deriv
          (by norm_num; ring)
      exact (Real.hasDerivAt_sin t).sub h1)
    (fun t ht => by linarith [cos_ge_deg10 ht]) x hx
  linarith

lemma cos_le_deg12 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 +
      t ^ 9 / 362880 - t ^ 11 / 39916800))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ =>
            1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 -
              u ^ 10 / 3628800 + u ^ 12 / 479001600)
          (-(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800)) t :=
        (((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
          ((hasDerivAt_pow 12 t).div_const 479001600)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (fun t ht => by linarith [sin_ge_deg11 ht]) x hx
  linarith

/-- Clamping a real number at `0` never increases distance to a nonnegative real number. -/
lemma abs_max_zero_sub_le {x y : ℝ} (hy : 0 ≤ y) : |max 0 x - y| ≤ |x - y| := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · push Not at hx
    rw [max_eq_left hx.le, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_neg (by linarith)]
    linarith

/-- Natural division approximation bound: `a / b` as `ℝ` is within `(a/b - 1, a/b]`. -/
lemma nat_div_cast_bounds (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) ∧ ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have hmod : a % b < b := Nat.mod_lt a hb
  have hdivR : (a : ℝ) = (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hmod0 : (0 : ℝ) ≤ ((a % b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmod1 : ((a % b : ℕ) : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hmod
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]; nlinarith
  · rw [le_div_iff₀ hbR]; nlinarith

/-- Fixed-point multiplication error propagation for `((a * b) / S10) / S10` when `u, v ∈ [0, 1]`. -/
private lemma mul_div_S10_bounds {a b : ℕ} {u v ea eb : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hea0 : 0 ≤ ea) (_heb0 : 0 ≤ eb)
    (ha_lo : u - ea / (S10 : ℝ) ≤ (a : ℝ) / (S10 : ℝ)) (ha_hi : (a : ℝ) / (S10 : ℝ) ≤ u)
    (hb_lo : v - eb / (S10 : ℝ) ≤ (b : ℝ) / (S10 : ℝ)) (hb_hi : (b : ℝ) / (S10 : ℝ) ≤ v) :
    u * v - (ea + eb + 1) / (S10 : ℝ) ≤ (((a * b) / S10 : ℕ) : ℝ) / (S10 : ℝ) ∧
    (((a * b) / S10 : ℕ) : ℝ) / (S10 : ℝ) ≤ u * v := by
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by norm_num [S10]
  have ha0 : 0 ≤ (a : ℝ) / (S10 : ℝ) := by positivity
  have hb0 : 0 ≤ (b : ℝ) / (S10 : ℝ) := by positivity
  have hb := nat_div_cast_bounds (a * b) S10 (by norm_num [S10])
  have hmul : ((a * b : ℕ) : ℝ) / (S10 : ℝ) / (S10 : ℝ) =
      ((a : ℝ) / (S10 : ℝ)) * ((b : ℝ) / (S10 : ℝ)) := by
    push_cast; ring
  have hdiv_hi : (((a * b) / S10 : ℕ) : ℝ) / (S10 : ℝ) ≤
      ((a : ℝ) / (S10 : ℝ)) * ((b : ℝ) / (S10 : ℝ)) := by
    rw [← hmul]; exact div_le_div_of_nonneg_right hb.2 hSpos.le
  have hdiv_lo : ((a : ℝ) / (S10 : ℝ)) * ((b : ℝ) / (S10 : ℝ)) - 1 / (S10 : ℝ) ≤
      (((a * b) / S10 : ℕ) : ℝ) / (S10 : ℝ) := by
    rw [← hmul]
    have := div_le_div_of_nonneg_right hb.1.le hSpos.le
    linarith [sub_div (((a * b : ℕ) : ℝ) / (S10 : ℝ)) 1 (S10 : ℝ)]
  have hprod_hi : ((a : ℝ) / (S10 : ℝ)) * ((b : ℝ) / (S10 : ℝ)) ≤ u * v :=
    mul_le_mul ha_hi hb_hi hb0 hu0
  have hprod_lo : u * v - (ea + eb) / (S10 : ℝ) ≤
      ((a : ℝ) / (S10 : ℝ)) * ((b : ℝ) / (S10 : ℝ)) := by
    have hdiff : u * v - ((a : ℝ) / (S10 : ℝ)) * ((b : ℝ) / (S10 : ℝ)) =
        (u - (a : ℝ) / (S10 : ℝ)) * v + ((a : ℝ) / (S10 : ℝ)) * (v - (b : ℝ) / (S10 : ℝ)) := by ring
    have h1 : (u - (a : ℝ) / (S10 : ℝ)) * v ≤ (ea / (S10 : ℝ)) * 1 :=
      mul_le_mul (by linarith) hv1 hv0 (by positivity)
    have h2 : ((a : ℝ) / (S10 : ℝ)) * (v - (b : ℝ) / (S10 : ℝ)) ≤ 1 * (eb / (S10 : ℝ)) :=
      mul_le_mul (le_trans ha_hi hu1) (by linarith) (by linarith) (by norm_num)
    have hadd : (ea / (S10 : ℝ)) * 1 + 1 * (eb / (S10 : ℝ)) = (ea + eb) / (S10 : ℝ) := by ring
    linarith
  constructor
  · have hcomb : (ea + eb) / (S10 : ℝ) + 1 / (S10 : ℝ) = (ea + eb + 1) / (S10 : ℝ) := by ring
    linarith
  · exact le_trans hdiv_hi hprod_hi

/-- Error bound for `cosNat10 x` on `x ≤ 7900000000` (covers `[0, pi/4]`). -/
lemma cosNat10_abs_err {x : ℕ} (hx : x ≤ 7900000000) :
    |((cosNat10 x : ℕ) : ℝ) / (S10 : ℝ) - Real.cos ((x : ℝ) / (S10 : ℝ))| ≤ 10 / (S10 : ℝ) := by
  set t : ℝ := (x : ℝ) / (S10 : ℝ)
  have hS : (S10 : ℝ) = 10000000000 := by norm_num [S10]
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by rw [hS]; norm_num
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 0.79 := by
    have hxR : (x : ℝ) ≤ 7900000000 := by exact_mod_cast hx
    dsimp [t]; rw [div_le_iff₀ hSpos, hS]; linarith
  have ht_le1 : t ≤ 1 := by linarith
  have hx0 : t - 0 / (S10 : ℝ) ≤ (x : ℝ) / (S10 : ℝ) := by simp [t]
  have hx0_hi : (x : ℝ) / (S10 : ℝ) ≤ t := le_rfl
  set x2 := (x * x) / S10
  set x4 := (x2 * x2) / S10
  set x6 := (x4 * x2) / S10
  set x8 := (x4 * x4) / S10
  set x10 := (x8 * x2) / S10
  have hx2 := mul_div_S10_bounds ht0 ht_le1 ht0 ht_le1 le_rfl le_rfl hx0 hx0_hi hx0 hx0_hi
  rw [show t * t = t ^ 2 by ring, show (0 : ℝ) + 0 + 1 = 1 by norm_num] at hx2
  have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
  have hx4 := mul_div_S10_bounds (by positivity) ht2_le1 (by positivity) ht2_le1
    (by norm_num) (by norm_num) hx2.1 hx2.2 hx2.1 hx2.2
  rw [show t ^ 2 * t ^ 2 = t ^ 4 by ring, show (1 : ℝ) + 1 + 1 = 3 by norm_num] at hx4
  have ht4_le1 : t ^ 4 ≤ 1 := by nlinarith [pow_nonneg ht0 2]
  have hx6 := mul_div_S10_bounds (by positivity) ht4_le1 (by positivity) ht2_le1
    (by norm_num) (by norm_num) hx4.1 hx4.2 hx2.1 hx2.2
  rw [show t ^ 4 * t ^ 2 = t ^ 6 by ring, show (3 : ℝ) + 1 + 1 = 5 by norm_num] at hx6
  have hx8 := mul_div_S10_bounds (by positivity) ht4_le1 (by positivity) ht4_le1
    (by norm_num) (by norm_num) hx4.1 hx4.2 hx4.1 hx4.2
  rw [show t ^ 4 * t ^ 4 = t ^ 8 by ring, show (3 : ℝ) + 3 + 1 = 7 by norm_num] at hx8
  have ht8_le1 : t ^ 8 ≤ 1 := by nlinarith [pow_nonneg ht0 4]
  have hx10 := mul_div_S10_bounds (by positivity) ht8_le1 (by positivity) ht2_le1
    (by norm_num) (by norm_num) hx8.1 hx8.2 hx2.1 hx2.2
  rw [show t ^ 8 * t ^ 2 = t ^ 10 by ring, show (7 : ℝ) + 1 + 1 = 9 by norm_num] at hx10
  have hd2 := nat_div_cast_bounds x2 2 (by norm_num)
  have hd4 := nat_div_cast_bounds x4 24 (by norm_num)
  have hd6 := nat_div_cast_bounds x6 720 (by norm_num)
  have hd8 := nat_div_cast_bounds x8 40320 (by norm_num)
  have hd10 := nat_div_cast_bounds x10 3628800 (by norm_num)
  have hx2_leS : (x2 : ℝ) ≤ (S10 : ℝ) := by
    have := le_trans hx2.2 ht2_le1; rwa [div_le_one hSpos] at this
  have hx6_leS : (x6 : ℝ) ≤ (S10 : ℝ) := by
    have ht6 : t ^ 6 ≤ 1 := by nlinarith [pow_nonneg ht0 4, pow_nonneg ht0 2]
    have := le_trans hx6.2 ht6; rwa [div_le_one hSpos] at this
  have hx10_leS : (x10 : ℝ) ≤ (S10 : ℝ) := by
    have ht10 : t ^ 10 ≤ 1 := by nlinarith [pow_nonneg ht0 8, pow_nonneg ht0 2]
    have := le_trans hx10.2 ht10; rwa [div_le_one hSpos] at this
  have hsub_le : x2 / 2 + x6 / 720 + x10 / 3628800 ≤ S10 + x4 / 24 + x8 / 40320 := by
    have hR : ((x2 / 2 + x6 / 720 + x10 / 3628800 : ℕ) : ℝ) ≤
        ((S10 + x4 / 24 + x8 / 40320 : ℕ) : ℝ) := by
      push_cast; linarith [hd2.2, hd6.2, hd10.2, hx2_leS, hx6_leS, hx10_leS,
        Nat.cast_nonneg (α := ℝ) (x4 / 24), Nat.cast_nonneg (α := ℝ) (x8 / 40320)]
    exact_mod_cast hR
  have hcast : ((cosNat10 x : ℕ) : ℝ) =
      (S10 : ℝ) + ((x4 / 24 : ℕ) : ℝ) + ((x8 / 40320 : ℕ) : ℝ) -
      ((x2 / 2 : ℕ) : ℝ) - ((x6 / 720 : ℕ) : ℝ) - ((x10 / 3628800 : ℕ) : ℝ) := by
    have hdef : cosNat10 x =
        S10 + x4 / 24 + x8 / 40320 - (x2 / 2 + x6 / 720 + x10 / 3628800) := by
      have hsub3 : ∀ A B C D : ℕ, A - B - C - D = A - (B + C + D) := by intro A B C D; omega
      exact hsub3 (S10 + x4 / 24 + x8 / 40320) (x2 / 2) (x6 / 720) (x10 / 3628800)
    rw [hdef, Nat.cast_sub hsub_le]; push_cast; ring
  have hcos_hi := cos_le_deg12 ht0
  have hcos_lo := cos_ge_deg10 ht0
  have ht12_small : t ^ 12 / 479001600 ≤ 2 / (S10 : ℝ) := by
    have : t ^ 12 ≤ 0.79 ^ 12 := pow_le_pow_left₀ ht0 ht1 12
    rw [hS]; linarith [show (0.79 : ℝ) ^ 12 / 479001600 ≤ 2 / 10000000000 by norm_num]
  -- Scale hd2..hd10 by 1/S10
  have hs2_lo : (x2 : ℝ) / (S10 : ℝ) / 2 - 1 / (S10 : ℝ) ≤ ((x2 / 2 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd2.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs2_hi : ((x2 / 2 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x2 : ℝ) / (S10 : ℝ) / 2 := by
    have := div_le_div_of_nonneg_right hd2.2 hSpos.le; rwa [div_right_comm] at this
  have hs4_lo : (x4 : ℝ) / (S10 : ℝ) / 24 - 1 / (S10 : ℝ) ≤ ((x4 / 24 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd4.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs4_hi : ((x4 / 24 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x4 : ℝ) / (S10 : ℝ) / 24 := by
    have := div_le_div_of_nonneg_right hd4.2 hSpos.le; rwa [div_right_comm] at this
  have hs6_lo : (x6 : ℝ) / (S10 : ℝ) / 720 - 1 / (S10 : ℝ) ≤ ((x6 / 720 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd6.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs6_hi : ((x6 / 720 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x6 : ℝ) / (S10 : ℝ) / 720 := by
    have := div_le_div_of_nonneg_right hd6.2 hSpos.le; rwa [div_right_comm] at this
  have hs8_lo : (x8 : ℝ) / (S10 : ℝ) / 40320 - 1 / (S10 : ℝ) ≤ ((x8 / 40320 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd8.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs8_hi : ((x8 / 40320 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x8 : ℝ) / (S10 : ℝ) / 40320 := by
    have := div_le_div_of_nonneg_right hd8.2 hSpos.le; rwa [div_right_comm] at this
  have hs10_lo : (x10 : ℝ) / (S10 : ℝ) / 3628800 - 1 / (S10 : ℝ) ≤
      ((x10 / 3628800 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd10.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs10_hi : ((x10 / 3628800 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x10 : ℝ) / (S10 : ℝ) / 3628800 := by
    have := div_le_div_of_nonneg_right hd10.2 hSpos.le; rwa [div_right_comm] at this
  have hcast_div : ((cosNat10 x : ℕ) : ℝ) / (S10 : ℝ) =
      1 + ((x4 / 24 : ℕ) : ℝ) / (S10 : ℝ) + ((x8 / 40320 : ℕ) : ℝ) / (S10 : ℝ) -
      ((x2 / 2 : ℕ) : ℝ) / (S10 : ℝ) - ((x6 / 720 : ℕ) : ℝ) / (S10 : ℝ) -
      ((x10 / 3628800 : ℕ) : ℝ) / (S10 : ℝ) := by
    rw [hcast]; field_simp [hSpos.ne']
  rw [hcast_div, abs_le]
  have hinv_pos : 0 < 1 / (S10 : ℝ) := by positivity
  have he2 : (2 : ℝ) / (S10 : ℝ) = 2 * (1 / (S10 : ℝ)) := by ring
  have he3 : (3 : ℝ) / (S10 : ℝ) = 3 * (1 / (S10 : ℝ)) := by ring
  have he5 : (5 : ℝ) / (S10 : ℝ) = 5 * (1 / (S10 : ℝ)) := by ring
  have he7 : (7 : ℝ) / (S10 : ℝ) = 7 * (1 / (S10 : ℝ)) := by ring
  have he9 : (9 : ℝ) / (S10 : ℝ) = 9 * (1 / (S10 : ℝ)) := by ring
  have he10 : (10 : ℝ) / (S10 : ℝ) = 10 * (1 / (S10 : ℝ)) := by ring
  constructor <;> linarith [hx2.1, hx2.2, hx4.1, hx4.2, hx6.1, hx6.2, hx8.1, hx8.2, hx10.1, hx10.2,
    hs2_lo, hs2_hi, hs4_lo, hs4_hi, hs6_lo, hs6_hi, hs8_lo, hs8_hi, hs10_lo, hs10_hi,
    hcos_hi, hcos_lo, ht12_small, hinv_pos, he2, he3, he5, he7, he9, he10]

/-- Error bound for `sinNat10 x` on `x ≤ 7900000000` (covers `[0, pi/4]`). -/
lemma sinNat10_abs_err {x : ℕ} (hx : x ≤ 7900000000) :
    |((sinNat10 x : ℕ) : ℝ) / (S10 : ℝ) - Real.sin ((x : ℝ) / (S10 : ℝ))| ≤ 23 / (S10 : ℝ) := by
  set t : ℝ := (x : ℝ) / (S10 : ℝ)
  have hS : (S10 : ℝ) = 10000000000 := by norm_num [S10]
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by rw [hS]; norm_num
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 0.79 := by
    have hxR : (x : ℝ) ≤ 7900000000 := by exact_mod_cast hx
    dsimp [t]; rw [div_le_iff₀ hSpos, hS]; linarith
  have ht_le1 : t ≤ 1 := by linarith
  have hx0 : t - 0 / (S10 : ℝ) ≤ (x : ℝ) / (S10 : ℝ) := by simp [t]
  have hx0_hi : (x : ℝ) / (S10 : ℝ) ≤ t := le_rfl
  set x2 := (x * x) / S10
  set x3 := (x2 * x) / S10
  set x5 := (x3 * x2) / S10
  set x7 := (x5 * x2) / S10
  set x9 := (x7 * x2) / S10
  have hx2 := mul_div_S10_bounds ht0 ht_le1 ht0 ht_le1 le_rfl le_rfl hx0 hx0_hi hx0 hx0_hi
  rw [show t * t = t ^ 2 by ring, show (0 : ℝ) + 0 + 1 = 1 by norm_num] at hx2
  have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
  have hx3 := mul_div_S10_bounds (by positivity) ht2_le1 ht0 ht_le1
    (by norm_num) le_rfl hx2.1 hx2.2 hx0 hx0_hi
  rw [show t ^ 2 * t = t ^ 3 by ring, show (1 : ℝ) + 0 + 1 = 2 by norm_num] at hx3
  have ht3_le1 : t ^ 3 ≤ 1 := by nlinarith [pow_nonneg ht0 2]
  have hx5 := mul_div_S10_bounds (by positivity) ht3_le1 (by positivity) ht2_le1
    (by norm_num) (by norm_num) hx3.1 hx3.2 hx2.1 hx2.2
  rw [show t ^ 3 * t ^ 2 = t ^ 5 by ring, show (2 : ℝ) + 1 + 1 = 4 by norm_num] at hx5
  have ht5_le1 : t ^ 5 ≤ 1 := by nlinarith [pow_nonneg ht0 3, pow_nonneg ht0 2]
  have hx7 := mul_div_S10_bounds (by positivity) ht5_le1 (by positivity) ht2_le1
    (by norm_num) (by norm_num) hx5.1 hx5.2 hx2.1 hx2.2
  rw [show t ^ 5 * t ^ 2 = t ^ 7 by ring, show (4 : ℝ) + 1 + 1 = 6 by norm_num] at hx7
  have ht7_le1 : t ^ 7 ≤ 1 := by nlinarith [pow_nonneg ht0 5, pow_nonneg ht0 2]
  have hx9 := mul_div_S10_bounds (by positivity) ht7_le1 (by positivity) ht2_le1
    (by norm_num) (by norm_num) hx7.1 hx7.2 hx2.1 hx2.2
  rw [show t ^ 7 * t ^ 2 = t ^ 9 by ring, show (6 : ℝ) + 1 + 1 = 8 by norm_num] at hx9
  have hd3 := nat_div_cast_bounds x3 6 (by norm_num)
  have hd5 := nat_div_cast_bounds x5 120 (by norm_num)
  have hd7 := nat_div_cast_bounds x7 5040 (by norm_num)
  have hd9 := nat_div_cast_bounds x9 362880 (by norm_num)
  have hsub_le : x3 / 6 + x7 / 5040 ≤ x + x5 / 120 + x9 / 362880 := by
    have hS_nat : S10 = 10000000000 := rfl
    have hx_le_S : x ≤ S10 := by omega
    have hx2_le_x : x2 ≤ x := by
      have hmul : x * x ≤ S10 * x := Nat.mul_le_mul_right x hx_le_S
      exact Nat.div_le_of_le_mul hmul
    have hx2_le_S : x2 ≤ S10 := le_trans hx2_le_x hx_le_S
    have hx3_le_x : x3 ≤ x := by
      have hmul : x2 * x ≤ S10 * x := Nat.mul_le_mul_right x hx2_le_S
      exact Nat.div_le_of_le_mul hmul
    have hx5_le_x : x5 ≤ x := by
      have hmul : x3 * x2 ≤ S10 * x := by
        calc x3 * x2 ≤ x * S10 := Nat.mul_le_mul hx3_le_x hx2_le_S
          _ = S10 * x := mul_comm x S10
      exact Nat.div_le_of_le_mul hmul
    have hx7_le_x : x7 ≤ x := by
      have hmul : x5 * x2 ≤ S10 * x := by
        calc x5 * x2 ≤ x * S10 := Nat.mul_le_mul hx5_le_x hx2_le_S
          _ = S10 * x := mul_comm x S10
      exact Nat.div_le_of_le_mul hmul
    have hd3_le : x3 / 6 ≤ x / 6 := Nat.div_le_div_right hx3_le_x
    have hd7_le : x7 / 5040 ≤ x / 5040 := Nat.div_le_div_right hx7_le_x
    have hx_sum : x / 6 + x / 5040 ≤ x := by omega
    calc x3 / 6 + x7 / 5040 ≤ x / 6 + x / 5040 := Nat.add_le_add hd3_le hd7_le
      _ ≤ x := hx_sum
      _ ≤ x + x5 / 120 + x9 / 362880 := Nat.le_add_right_of_le (Nat.le_add_right x _)
  have hcast : ((sinNat10 x : ℕ) : ℝ) =
      (x : ℝ) + ((x5 / 120 : ℕ) : ℝ) + ((x9 / 362880 : ℕ) : ℝ) -
      ((x3 / 6 : ℕ) : ℝ) - ((x7 / 5040 : ℕ) : ℝ) := by
    have hdef : sinNat10 x = x + x5 / 120 + x9 / 362880 - (x3 / 6 + x7 / 5040) := by
      have hsub2 : ∀ A B C : ℕ, A - B - C = A - (B + C) := by intro A B C; omega
      exact hsub2 (x + x5 / 120 + x9 / 362880) (x3 / 6) (x7 / 5040)
    rw [hdef, Nat.cast_sub hsub_le]; push_cast; ring
  have hsin_hi := sin_le_deg9 ht0
  have hsin_lo := sin_ge_deg11 ht0
  have ht11_small : t ^ 11 / 39916800 ≤ 19 / (S10 : ℝ) := by
    have : t ^ 11 ≤ 0.79 ^ 11 := pow_le_pow_left₀ ht0 ht1 11
    rw [hS]; linarith [show (0.79 : ℝ) ^ 11 / 39916800 ≤ 19 / 10000000000 by norm_num]
  have hs3_lo : (x3 : ℝ) / (S10 : ℝ) / 6 - 1 / (S10 : ℝ) ≤ ((x3 / 6 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd3.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs3_hi : ((x3 / 6 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x3 : ℝ) / (S10 : ℝ) / 6 := by
    have := div_le_div_of_nonneg_right hd3.2 hSpos.le; rwa [div_right_comm] at this
  have hs5_lo : (x5 : ℝ) / (S10 : ℝ) / 120 - 1 / (S10 : ℝ) ≤ ((x5 / 120 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd5.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs5_hi : ((x5 / 120 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x5 : ℝ) / (S10 : ℝ) / 120 := by
    have := div_le_div_of_nonneg_right hd5.2 hSpos.le; rwa [div_right_comm] at this
  have hs7_lo : (x7 : ℝ) / (S10 : ℝ) / 5040 - 1 / (S10 : ℝ) ≤ ((x7 / 5040 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd7.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs7_hi : ((x7 / 5040 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x7 : ℝ) / (S10 : ℝ) / 5040 := by
    have := div_le_div_of_nonneg_right hd7.2 hSpos.le; rwa [div_right_comm] at this
  have hs9_lo : (x9 : ℝ) / (S10 : ℝ) / 362880 - 1 / (S10 : ℝ) ≤
      ((x9 / 362880 : ℕ) : ℝ) / (S10 : ℝ) := by
    have := div_le_div_of_nonneg_right hd9.1.le hSpos.le
    rw [sub_div, div_right_comm] at this; exact this
  have hs9_hi : ((x9 / 362880 : ℕ) : ℝ) / (S10 : ℝ) ≤ (x9 : ℝ) / (S10 : ℝ) / 362880 := by
    have := div_le_div_of_nonneg_right hd9.2 hSpos.le; rwa [div_right_comm] at this
  have hcast_div : ((sinNat10 x : ℕ) : ℝ) / (S10 : ℝ) =
      t + ((x5 / 120 : ℕ) : ℝ) / (S10 : ℝ) + ((x9 / 362880 : ℕ) : ℝ) / (S10 : ℝ) -
      ((x3 / 6 : ℕ) : ℝ) / (S10 : ℝ) - ((x7 / 5040 : ℕ) : ℝ) / (S10 : ℝ) := by
    rw [hcast]; dsimp [t]; field_simp [hSpos.ne']
  rw [hcast_div, abs_le]
  have hinv_pos : 0 < 1 / (S10 : ℝ) := by positivity
  have he2 : (2 : ℝ) / (S10 : ℝ) = 2 * (1 / (S10 : ℝ)) := by ring
  have he4 : (4 : ℝ) / (S10 : ℝ) = 4 * (1 / (S10 : ℝ)) := by ring
  have he6 : (6 : ℝ) / (S10 : ℝ) = 6 * (1 / (S10 : ℝ)) := by ring
  have he8 : (8 : ℝ) / (S10 : ℝ) = 8 * (1 / (S10 : ℝ)) := by ring
  have he19 : (19 : ℝ) / (S10 : ℝ) = 19 * (1 / (S10 : ℝ)) := by ring
  have he23 : (23 : ℝ) / (S10 : ℝ) = 23 * (1 / (S10 : ℝ)) := by ring
  constructor <;> linarith [hx3.1, hx3.2, hx5.1, hx5.2, hx7.1, hx7.2, hx9.1, hx9.2,
    hs3_lo, hs3_hi, hs5_lo, hs5_hi, hs7_lo, hs7_hi, hs9_lo, hs9_hi,
    hsin_hi, hsin_lo, ht11_small, hinv_pos, he2, he4, he6, he8, he19, he23]

end TaylorBounds

section Cos1ShiftedAndChebyshev

/-- Error bound for `cos1Shifted m M` when `8 ∣ M` and `0 < M`. -/
lemma cos1Shifted_abs_err {M : ℕ} (hM8 : 8 ∣ M) (hMpos : 0 < M) (m : ℕ) :
    |((cos1Shifted m M : ℕ) : ℝ) / (S10 : ℝ) - (1 + Real.cos (2 * Real.pi * (m : ℝ) / (M : ℝ)))| ≤
      25 / (S10 : ℝ) := by
  obtain ⟨K, rfl⟩ := hM8
  have hKpos : 0 < K := by omega
  have hMposR : (0 : ℝ) < ((8 * K : ℕ) : ℝ) := Nat.cast_pos.mpr hMpos
  have hS : (S10 : ℝ) = 10000000000 := by norm_num [S10]
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by rw [hS]; norm_num
  have hinv_pos : 0 < 1 / (S10 : ℝ) := by positivity
  have h12_le_25 : 10 / (S10 : ℝ) + 2 / (S10 : ℝ) ≤ 25 / (S10 : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hSpos.le
  have h25_le_25 : 23 / (S10 : ℝ) + 2 / (S10 : ℝ) ≤ 25 / (S10 : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hSpos.le
  have hpi_lo : (PI10_LO : ℝ) / (S10 : ℝ) < Real.pi := by
    have h1 := Real.pi_gt_d20
    dsimp [PI10_LO]; rw [hS]; linarith
  have hpi_hi : Real.pi - (PI10_LO : ℝ) / (S10 : ℝ) ≤ 1 / (S10 : ℝ) := by
    have h1 := Real.pi_lt_d20
    dsimp [PI10_LO]; rw [hS]; linarith
  set r0 := m % (8 * K)
  have hr0_lt : r0 < 8 * K := Nat.mod_lt m hMpos
  have hcos_mod : Real.cos (2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ)) =
      Real.cos (2 * Real.pi * (r0 : ℝ) / ((8 * K : ℕ) : ℝ)) := by
    have hdiv : m = 8 * K * (m / (8 * K)) + r0 := (Nat.div_add_mod m (8 * K)).symm
    have harg : 2 * Real.pi * (m : ℝ) / ((8 * K : ℕ) : ℝ) =
        2 * Real.pi * (r0 : ℝ) / ((8 * K : ℕ) : ℝ) + ((m / (8 * K) : ℕ) : ℝ) * (2 * Real.pi) := by
      have hdivR : (m : ℝ) = ((8 * K : ℕ) : ℝ) * ((m / (8 * K) : ℕ) : ℝ) + (r0 : ℝ) := by
        exact_mod_cast hdiv
      rw [hdivR]; field_simp [hMposR.ne']; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  set r := match Nat.ble (2 * r0) (8 * K) with | true => r0 | false => 8 * K - r0
  have hr_le : r ≤ 4 * K := by
    dsimp [r]; cases h : Nat.ble (2 * r0) (8 * K)
    · simp only; have := gt_of_ble_false h; omega
    · simp only; have : 2 * r0 ≤ 8 * K := Nat.ble_eq.mp h; omega
  have hcos_r : Real.cos (2 * Real.pi * (r0 : ℝ) / ((8 * K : ℕ) : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ)) := by
    dsimp [r]; cases h : Nat.ble (2 * r0) (8 * K)
    · have hle : r0 ≤ 8 * K := hr0_lt.le
      have harg : 2 * Real.pi * ((8 * K - r0 : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ) =
          2 * Real.pi - 2 * Real.pi * (r0 : ℝ) / ((8 * K : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]; field_simp [hMposR.ne']
      rw [harg, Real.cos_two_pi_sub]
    · rfl
  rw [hcos_mod, hcos_r]
  have hangle : ∀ q : ℕ, q ≤ K →
      let x := (2 * PI10_LO * q) / (8 * K)
      x ≤ 7900000000 ∧
      |(x : ℝ) / (S10 : ℝ) - 2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)| ≤ 2 / (S10 : ℝ) := by
    intro q hq
    set x := (2 * PI10_LO * q) / (8 * K)
    have hx_le : x ≤ 7900000000 := by
      have h1 : 2 * PI10_LO * q ≤ 2 * PI10_LO * K := Nat.mul_le_mul_left _ hq
      have h2 : (2 * PI10_LO * q) / (8 * K) ≤ (2 * PI10_LO * K) / (8 * K) :=
        Nat.div_le_div_right h1
      have h3 : (2 * PI10_LO * K) / (8 * K) = (2 * PI10_LO) / 8 := by
        rw [show 2 * PI10_LO * K = (2 * PI10_LO) * K by ring,
          Nat.mul_div_mul_right _ _ hKpos]
      have h4 : (2 * PI10_LO) / 8 ≤ 7900000000 := by decide
      omega
    refine ⟨hx_le, ?_⟩
    have hb := nat_div_cast_bounds (2 * PI10_LO * q) (8 * K) hMpos
    have hqR : (q : ℝ) / ((8 * K : ℕ) : ℝ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hMposR (by norm_num)]
      have : (q : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hq
      push_cast; linarith
    have hq0 : (0 : ℝ) ≤ (q : ℝ) / ((8 * K : ℕ) : ℝ) := by positivity
    have hmul : ((2 * PI10_LO * q : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ) / (S10 : ℝ) =
        2 * ((PI10_LO : ℝ) / (S10 : ℝ)) * ((q : ℝ) / ((8 * K : ℕ) : ℝ)) := by
      push_cast; ring
    have h1 : 2 * ((PI10_LO : ℝ) / (S10 : ℝ)) * ((q : ℝ) / ((8 * K : ℕ) : ℝ)) - 1 / (S10 : ℝ) ≤
        (x : ℝ) / (S10 : ℝ) := by
      rw [← hmul]
      have := div_le_div_of_nonneg_right hb.1.le hSpos.le
      linarith [sub_div (((2 * PI10_LO * q : ℕ) : ℝ) / ((8 * K : ℕ) : ℝ)) 1 (S10 : ℝ)]
    have h2 : (x : ℝ) / (S10 : ℝ) ≤
        2 * ((PI10_LO : ℝ) / (S10 : ℝ)) * ((q : ℝ) / ((8 * K : ℕ) : ℝ)) := by
      rw [← hmul]; exact div_le_div_of_nonneg_right hb.2 hSpos.le
    have h3 : 2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ) =
        2 * Real.pi * ((q : ℝ) / ((8 * K : ℕ) : ℝ)) := by ring
    have h2S : (2 : ℝ) / (S10 : ℝ) = 2 * (1 / (S10 : ℝ)) := by ring
    rw [h3, abs_le]
    constructor <;> nlinarith [hpi_lo, hpi_hi, hqR, hq0, hinv_pos, h2S]
  have hdef : cos1Shifted m (8 * K) =
      match Nat.ble r K with
      | true => S10 + cosNat10 ((2 * PI10_LO * r) / (8 * K))
      | false =>
        match Nat.ble r (2 * K) with
        | true => S10 + sinNat10 ((2 * PI10_LO * (2 * K - r)) / (8 * K))
        | false =>
          match Nat.ble r (3 * K) with
          | true => S10 - sinNat10 ((2 * PI10_LO * (r - 2 * K)) / (8 * K))
          | false => S10 - cosNat10 ((2 * PI10_LO * (4 * K - r)) / (8 * K)) := by
    dsimp [cos1Shifted, r, r0]
    have hM2 : 8 * K / 2 = 4 * K := by omega
    have hM4 : 8 * K / 4 = 2 * K := by omega
    have hM8 : 8 * K / 8 = K := by omega
    rw [hM2, hM4, hM8, show 2 * K + K = 3 * K by omega]
  rw [hdef]
  cases h1 : Nat.ble r K
  · have hr1 : K < r := gt_of_ble_false h1
    cases h2 : Nat.ble r (2 * K)
    · have hr2 : 2 * K < r := gt_of_ble_false h2
      cases h3 : Nat.ble r (3 * K)
      · have hr3 : 3 * K < r := gt_of_ble_false h3
        set q := 4 * K - r
        have hq : q ≤ K := by omega
        obtain ⟨hx_le, hang⟩ := hangle q hq
        have herr := cosNat10_abs_err hx_le
        have hlip : |Real.cos (((2 * PI10_LO * q) / (8 * K) : ℕ) / (S10 : ℝ)) -
            Real.cos (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ))| ≤ 2 / (S10 : ℝ) :=
          le_trans (Real.abs_cos_sub_cos_le _ _) hang
        have htrig : Real.cos (2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ)) =
            -Real.cos (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)) := by
          have harg : 2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ) =
              Real.pi - 2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ) := by
            have hqR : (q : ℝ) = 4 * (K : ℝ) - (r : ℝ) := by
              dsimp [q]; rw [Nat.cast_sub hr_le]; push_cast; ring
            rw [hqR]; push_cast; field_simp [hKpos.ne']; ring
          rw [harg, Real.cos_pi_sub]
        have hsub : ((S10 - cosNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) =
            max 0 (1 - ((cosNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ)) := by
          by_cases hle : cosNat10 ((2 * PI10_LO * q) / (8 * K)) ≤ S10
          · rw [Nat.cast_sub hle, sub_div, div_self hSpos.ne', max_eq_right]
            have : ((cosNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) ≤ (S10 : ℝ) :=
              Nat.cast_le.mpr hle
            rw [sub_nonneg, div_le_one hSpos]; exact this
          · push Not at hle
            rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero, zero_div, max_eq_left]
            have : (S10 : ℝ) ≤ ((cosNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hle.le
            rw [sub_nonpos, one_le_div hSpos]; exact this
        rw [hsub, htrig]
        have hnn : 0 ≤ 1 + -Real.cos (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)) := by
          linarith [Real.cos_le_one (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ))]
        refine le_trans (abs_max_zero_sub_le hnn) ?_
        have htri : |1 - ((cosNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) -
            (1 + -Real.cos (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)))| =
            |((cosNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) -
              Real.cos (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ))| := by
          rw [← abs_neg]; congr 1; ring
        rw [htri]
        exact le_trans (abs_sub_le _ _ _) (le_trans (add_le_add herr hlip) h12_le_25)
      · have hr3 : r ≤ 3 * K := Nat.ble_eq.mp h3
        set q := r - 2 * K
        have hq : q ≤ K := by omega
        obtain ⟨hx_le, hang⟩ := hangle q hq
        have herr := sinNat10_abs_err hx_le
        have hlip : |Real.sin (((2 * PI10_LO * q) / (8 * K) : ℕ) / (S10 : ℝ)) -
            Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ))| ≤ 2 / (S10 : ℝ) :=
          le_trans (Real.abs_sin_sub_sin_le _ _) hang
        have htrig : Real.cos (2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ)) =
            -Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)) := by
          have harg : 2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ) =
              2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ) + Real.pi / 2 := by
            have hqR : (q : ℝ) = (r : ℝ) - 2 * (K : ℝ) := by
              dsimp [q]; rw [Nat.cast_sub hr2.le]; push_cast; ring
            rw [hqR]; push_cast; field_simp [hKpos.ne']; ring
          rw [harg, Real.cos_add_pi_div_two]
        have hsub : ((S10 - sinNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) =
            max 0 (1 - ((sinNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ)) := by
          by_cases hle : sinNat10 ((2 * PI10_LO * q) / (8 * K)) ≤ S10
          · rw [Nat.cast_sub hle, sub_div, div_self hSpos.ne', max_eq_right]
            have : ((sinNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) ≤ (S10 : ℝ) :=
              Nat.cast_le.mpr hle
            rw [sub_nonneg, div_le_one hSpos]; exact this
          · push Not at hle
            rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero, zero_div, max_eq_left]
            have : (S10 : ℝ) ≤ ((sinNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hle.le
            rw [sub_nonpos, one_le_div hSpos]; exact this
        rw [hsub, htrig]
        have hnn : 0 ≤ 1 + -Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)) := by
          linarith [Real.sin_le_one (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ))]
        refine le_trans (abs_max_zero_sub_le hnn) ?_
        have htri : |1 - ((sinNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) -
            (1 + -Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)))| =
            |((sinNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) -
              Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ))| := by
          rw [← abs_neg]; congr 1; ring
        rw [htri]
        exact le_trans (abs_sub_le _ _ _) (le_trans (add_le_add herr hlip) h25_le_25)
    · have hr2 : r ≤ 2 * K := Nat.ble_eq.mp h2
      set q := 2 * K - r
      have hq : q ≤ K := by omega
      obtain ⟨hx_le, hang⟩ := hangle q hq
      have herr := sinNat10_abs_err hx_le
      have hlip : |Real.sin (((2 * PI10_LO * q) / (8 * K) : ℕ) / (S10 : ℝ)) -
          Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ))| ≤ 2 / (S10 : ℝ) :=
        le_trans (Real.abs_sin_sub_sin_le _ _) hang
      have htrig : Real.cos (2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ)) =
          Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)) := by
        have harg : 2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ) =
            Real.pi / 2 - 2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ) := by
          have hqR : (q : ℝ) = 2 * (K : ℝ) - (r : ℝ) := by
            dsimp [q]; rw [Nat.cast_sub hr2]; push_cast; ring
          rw [hqR]; push_cast; field_simp [hKpos.ne']; ring
        rw [harg, Real.cos_pi_div_two_sub]
      rw [Nat.cast_add, add_div, div_self hSpos.ne', htrig]
      have htri : |1 + ((sinNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) -
          (1 + Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ)))| =
          |((sinNat10 ((2 * PI10_LO * q) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) -
            Real.sin (2 * Real.pi * (q : ℝ) / ((8 * K : ℕ) : ℝ))| := by
        congr 1; ring
      rw [htri]
      exact le_trans (abs_sub_le _ _ _) (le_trans (add_le_add herr hlip) h25_le_25)
  · have hr1 : r ≤ K := Nat.ble_eq.mp h1
    obtain ⟨hx_le, hang⟩ := hangle r hr1
    have herr := cosNat10_abs_err hx_le
    have hlip : |Real.cos (((2 * PI10_LO * r) / (8 * K) : ℕ) / (S10 : ℝ)) -
        Real.cos (2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ))| ≤ 2 / (S10 : ℝ) :=
      le_trans (Real.abs_cos_sub_cos_le _ _) hang
    rw [Nat.cast_add, add_div, div_self hSpos.ne']
    have htri : |1 + ((cosNat10 ((2 * PI10_LO * r) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) -
        (1 + Real.cos (2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ)))| =
        |((cosNat10 ((2 * PI10_LO * r) / (8 * K)) : ℕ) : ℝ) / (S10 : ℝ) -
          Real.cos (2 * Real.pi * (r : ℝ) / ((8 * K : ℕ) : ℝ))| := by
      congr 1; ring
    rw [htri]
    exact le_trans (abs_sub_le _ _ _) (le_trans (add_le_add herr hlip) h12_le_25)

/-- One step of the shifted pure-`Nat` Chebyshev recurrence error bound. -/
lemma cheb_step_err {u1 uk uprev : ℕ} {θ : ℝ} {k : ℕ} {e1 ek eprev : ℝ}
    (he1 : |(u1 : ℝ) / (S10 : ℝ) - (1 + Real.cos θ)| ≤ e1)
    (hek : |(uk : ℝ) / (S10 : ℝ) - (1 + Real.cos ((k : ℝ) * θ))| ≤ ek)
    (heprev : |(uprev : ℝ) / (S10 : ℝ) - (1 + Real.cos (((k : ℝ) - 1) * θ))| ≤ eprev) :
    |((4 * S10 + (2 * u1 * uk) / S10 - 2 * u1 - 2 * uk - uprev : ℕ) : ℝ) / (S10 : ℝ) -
        (1 + Real.cos (((k : ℝ) + 1) * θ))| ≤
      2 * ek + eprev + 2 * e1 + 2 * e1 * ek + 1 / (S10 : ℝ) := by
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by norm_num [S10]
  set unext := 4 * S10 + (2 * u1 * uk) / S10 - 2 * u1 - 2 * uk - uprev
  have hcast : (unext : ℝ) / (S10 : ℝ) =
      max 0 (4 + (((2 * u1 * uk) / S10 : ℕ) : ℝ) / (S10 : ℝ) -
        2 * ((u1 : ℝ) / (S10 : ℝ)) - 2 * ((uk : ℝ) / (S10 : ℝ)) - (uprev : ℝ) / (S10 : ℝ)) := by
    have hsub_def : unext = 4 * S10 + (2 * u1 * uk) / S10 - (2 * u1 + 2 * uk + uprev) := by
      dsimp [unext]; omega
    by_cases hle : 2 * u1 + 2 * uk + uprev ≤ 4 * S10 + (2 * u1 * uk) / S10
    · rw [hsub_def, Nat.cast_sub hle]
      have hge : 0 ≤ 4 + (((2 * u1 * uk) / S10 : ℕ) : ℝ) / (S10 : ℝ) -
          2 * ((u1 : ℝ) / (S10 : ℝ)) - 2 * ((uk : ℝ) / (S10 : ℝ)) - (uprev : ℝ) / (S10 : ℝ) := by
        have hR : ((2 * u1 + 2 * uk + uprev : ℕ) : ℝ) ≤
            ((4 * S10 + (2 * u1 * uk) / S10 : ℕ) : ℝ) := Nat.cast_le.mpr hle
        push_cast at hR
        rw [show (4 : ℝ) + (((2 * u1 * uk) / S10 : ℕ) : ℝ) / (S10 : ℝ) -
            2 * ((u1 : ℝ) / (S10 : ℝ)) - 2 * ((uk : ℝ) / (S10 : ℝ)) - (uprev : ℝ) / (S10 : ℝ) =
            (4 * (S10 : ℝ) + (((2 * u1 * uk) / S10 : ℕ) : ℝ) -
              (2 * (u1 : ℝ) + 2 * (uk : ℝ) + (uprev : ℝ))) / (S10 : ℝ) by
          field_simp [hSpos.ne']; ring]
        exact div_nonneg (by linarith) hSpos.le
      rw [max_eq_right hge]; push_cast; field_simp [hSpos.ne']; ring
    · push Not at hle
      rw [hsub_def, Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero, zero_div]
      have hlt : 4 + (((2 * u1 * uk) / S10 : ℕ) : ℝ) / (S10 : ℝ) -
          2 * ((u1 : ℝ) / (S10 : ℝ)) - 2 * ((uk : ℝ) / (S10 : ℝ)) - (uprev : ℝ) / (S10 : ℝ) ≤ 0 := by
        have hR : ((4 * S10 + (2 * u1 * uk) / S10 : ℕ) : ℝ) ≤
            ((2 * u1 + 2 * uk + uprev : ℕ) : ℝ) := Nat.cast_le.mpr hle.le
        push_cast at hR
        rw [show (4 : ℝ) + (((2 * u1 * uk) / S10 : ℕ) : ℝ) / (S10 : ℝ) -
            2 * ((u1 : ℝ) / (S10 : ℝ)) - 2 * ((uk : ℝ) / (S10 : ℝ)) - (uprev : ℝ) / (S10 : ℝ) =
            (4 * (S10 : ℝ) + (((2 * u1 * uk) / S10 : ℕ) : ℝ) -
              (2 * (u1 : ℝ) + 2 * (uk : ℝ) + (uprev : ℝ))) / (S10 : ℝ) by
          field_simp [hSpos.ne']; ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hSpos.le
      rw [max_eq_left hlt]
  rw [hcast]
  have hnn : 0 ≤ 1 + Real.cos (((k : ℝ) + 1) * θ) := by
    linarith [Real.neg_one_le_cos (((k : ℝ) + 1) * θ)]
  refine le_trans (abs_max_zero_sub_le hnn) ?_
  have hcos_id : Real.cos (((k : ℝ) + 1) * θ) =
      2 * Real.cos θ * Real.cos ((k : ℝ) * θ) - Real.cos (((k : ℝ) - 1) * θ) := by
    have h1 := Real.cos_add ((k : ℝ) * θ) θ
    have h2 := Real.cos_sub ((k : ℝ) * θ) θ
    have ha : (k : ℝ) * θ + θ = ((k : ℝ) + 1) * θ := by ring
    have hb : (k : ℝ) * θ - θ = ((k : ℝ) - 1) * θ := by ring
    rw [ha] at h1; rw [hb] at h2; linarith
  have hb := nat_div_cast_bounds (2 * u1 * uk) S10 (by norm_num [S10])
  set d1 := (u1 : ℝ) / (S10 : ℝ) - (1 + Real.cos θ)
  set dk := (uk : ℝ) / (S10 : ℝ) - (1 + Real.cos ((k : ℝ) * θ))
  set dprev := (uprev : ℝ) / (S10 : ℝ) - (1 + Real.cos (((k : ℝ) - 1) * θ))
  set rdiv := (((2 * u1 * uk) / S10 : ℕ) : ℝ) / (S10 : ℝ) -
      2 * ((u1 : ℝ) / (S10 : ℝ)) * ((uk : ℝ) / (S10 : ℝ))
  have hrdiv : |rdiv| ≤ 1 / (S10 : ℝ) := by
    have hmul : ((2 * u1 * uk : ℕ) : ℝ) / (S10 : ℝ) / (S10 : ℝ) =
        2 * ((u1 : ℝ) / (S10 : ℝ)) * ((uk : ℝ) / (S10 : ℝ)) := by
      push_cast; ring
    have hlo : -1 / (S10 : ℝ) ≤ rdiv := by
      dsimp [rdiv]; rw [← hmul]
      have := div_le_div_of_nonneg_right hb.1.le hSpos.le
      rw [sub_div] at this
      linarith [neg_div (S10 : ℝ) (1 : ℝ)]
    have hhi : rdiv ≤ 0 := by
      dsimp [rdiv]; rw [← hmul]
      have := div_le_div_of_nonneg_right hb.2 hSpos.le; linarith
    have hinv_nn : 0 ≤ 1 / (S10 : ℝ) := by positivity
    rw [abs_le, ← neg_div]; constructor <;> linarith
  have halg : 4 + (((2 * u1 * uk) / S10 : ℕ) : ℝ) / (S10 : ℝ) -
      2 * ((u1 : ℝ) / (S10 : ℝ)) - 2 * ((uk : ℝ) / (S10 : ℝ)) - (uprev : ℝ) / (S10 : ℝ) -
      (1 + Real.cos (((k : ℝ) + 1) * θ)) =
      2 * Real.cos θ * dk + 2 * Real.cos ((k : ℝ) * θ) * d1 + 2 * d1 * dk - dprev + rdiv := by
    rw [hcos_id]; dsimp [d1, dk, dprev, rdiv]; ring
  rw [halg]
  have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hck : |Real.cos ((k : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
  calc |2 * Real.cos θ * dk + 2 * Real.cos ((k : ℝ) * θ) * d1 + 2 * d1 * dk - dprev + rdiv|
      ≤ |2 * Real.cos θ * dk| + |2 * Real.cos ((k : ℝ) * θ) * d1| +
          |2 * d1 * dk| + |dprev| + |rdiv| := by
        have h1 := abs_add_le (2 * Real.cos θ * dk + 2 * Real.cos ((k : ℝ) * θ) * d1 + 2 * d1 * dk - dprev) rdiv
        have h2 := abs_sub (2 * Real.cos θ * dk + 2 * Real.cos ((k : ℝ) * θ) * d1 + 2 * d1 * dk) dprev
        have h3 := abs_add_le (2 * Real.cos θ * dk + 2 * Real.cos ((k : ℝ) * θ) * d1) (2 * d1 * dk)
        have h4 := abs_add_le (2 * Real.cos θ * dk) (2 * Real.cos ((k : ℝ) * θ) * d1)
        linarith
    _ ≤ 2 * ek + 2 * e1 + 2 * e1 * ek + eprev + 1 / (S10 : ℝ) := by
        have ha : |2 * Real.cos θ * dk| ≤ 2 * ek := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [abs_nonneg dk]
        have hb' : |2 * Real.cos ((k : ℝ) * θ) * d1| ≤ 2 * e1 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [abs_nonneg d1]
        have hc : |2 * d1 * dk| ≤ 2 * e1 * ek := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [abs_nonneg d1, abs_nonneg dk]
        linarith
    _ = 2 * ek + eprev + 2 * e1 + 2 * e1 * ek + 1 / (S10 : ℝ) := by ring

/-- Pure algebraic combiner for `gUpperCheb_ge` (takes `u1..u9` as plain arguments to avoid
zeta-expansion in the kernel). -/
private lemma gUpperCheb_combine {c1 c2 c3 c4 c5 c6 c7 c8 c9 u1 u2 u3 u4 u5 u6 u7 u8 u9 : ℕ}
    {θ : ℝ}
    (hc_sum : c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 = 36)
    (hc_le : c1 ≤ 9 ∧ c2 ≤ 8 ∧ c3 ≤ 7 ∧ c4 ≤ 6 ∧ c5 ≤ 5 ∧ c6 ≤ 4 ∧ c7 ≤ 3 ∧ c8 ≤ 2 ∧ c9 ≤ 1)
    (he1 : |(u1 : ℝ) / (S10 : ℝ) - (1 + Real.cos θ)| ≤ 25 / (S10 : ℝ))
    (he2 : |(u2 : ℝ) / (S10 : ℝ) - (1 + Real.cos (2 * θ))| ≤ 102 / (S10 : ℝ))
    (he3 : |(u3 : ℝ) / (S10 : ℝ) - (1 + Real.cos (3 * θ))| ≤ 281 / (S10 : ℝ))
    (he4 : |(u4 : ℝ) / (S10 : ℝ) - (1 + Real.cos (4 * θ))| ≤ 716 / (S10 : ℝ))
    (he5 : |(u5 : ℝ) / (S10 : ℝ) - (1 + Real.cos (5 * θ))| ≤ 1765 / (S10 : ℝ))
    (he6 : |(u6 : ℝ) / (S10 : ℝ) - (1 + Real.cos (6 * θ))| ≤ 4298 / (S10 : ℝ))
    (he7 : |(u7 : ℝ) / (S10 : ℝ) - (1 + Real.cos (7 * θ))| ≤ 10413 / (S10 : ℝ))
    (he8 : |(u8 : ℝ) / (S10 : ℝ) - (1 + Real.cos (8 * θ))| ≤ 25176 / (S10 : ℝ))
    (he9 : |(u9 : ℝ) / (S10 : ℝ) - (1 + Real.cos (9 * θ))| ≤ 60817 / (S10 : ℝ)) :
    let tot := 2 * (c1 * u1 + c2 * u2 + c3 * u3 + c4 * u4 + c5 * u5 + c6 * u6 + c7 * u7 + c8 * u8 + c9 * u9) + 400000
    let val := (tot - 63 * S10 + 80) / 81
    (9 + 2 * ((c1 : ℝ) * Real.cos θ + (c2 : ℝ) * Real.cos (2 * θ) +
      (c3 : ℝ) * Real.cos (3 * θ) + (c4 : ℝ) * Real.cos (4 * θ) +
      (c5 : ℝ) * Real.cos (5 * θ) + (c6 : ℝ) * Real.cos (6 * θ) +
      (c7 : ℝ) * Real.cos (7 * θ) + (c8 : ℝ) * Real.cos (8 * θ) +
      (c9 : ℝ) * Real.cos (9 * θ))) / 81 ≤
      ((minNat val S10 : ℕ) : ℝ) / (S10 : ℝ) := by
  intro tot val
  have hS : (S10 : ℝ) = 10000000000 := by norm_num [S10]
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by rw [hS]; norm_num
  have hc_sumR : (c1 : ℝ) + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 = 36 := by exact_mod_cast hc_sum
  rcases minNat_eq_or val S10 with hmin | hmin
  · rw [hmin]
    have hlow : ∀ (c u : ℕ) (x e : ℝ), |(u : ℝ) / (S10 : ℝ) - (1 + x)| ≤ e / (S10 : ℝ) →
        (c : ℝ) * (1 + x) * (S10 : ℝ) ≤ (c : ℝ) * (u : ℝ) + (c : ℝ) * e := by
      intro c u x e h
      have h1 : (1 + x) - e / (S10 : ℝ) ≤ (u : ℝ) / (S10 : ℝ) := by linarith [(abs_le.mp h).1]
      have h2 := mul_le_mul_of_nonneg_right h1 hSpos.le
      have h3 : ((1 + x) - e / (S10 : ℝ)) * (S10 : ℝ) = (1 + x) * (S10 : ℝ) - e := by
        field_simp [hSpos.ne']
      have h4 : ((u : ℝ) / (S10 : ℝ)) * (S10 : ℝ) = (u : ℝ) := div_mul_cancel₀ _ hSpos.ne'
      have h5 : (1 + x) * (S10 : ℝ) ≤ (u : ℝ) + e := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) c)
      linarith
    have hl1 := hlow c1 u1 (Real.cos θ) 25 he1
    have hl2 := hlow c2 u2 (Real.cos (2 * θ)) 102 he2
    have hl3 := hlow c3 u3 (Real.cos (3 * θ)) 281 he3
    have hl4 := hlow c4 u4 (Real.cos (4 * θ)) 716 he4
    have hl5 := hlow c5 u5 (Real.cos (5 * θ)) 1765 he5
    have hl6 := hlow c6 u6 (Real.cos (6 * θ)) 4298 he6
    have hl7 := hlow c7 u7 (Real.cos (7 * θ)) 10413 he7
    have hl8 := hlow c8 u8 (Real.cos (8 * θ)) 25176 he8
    have hl9 := hlow c9 u9 (Real.cos (9 * θ)) 60817 he9
    have herr_sum :
        2 * ((c1 : ℝ) * 25 + (c2 : ℝ) * 102 + (c3 : ℝ) * 281 + (c4 : ℝ) * 716 +
          (c5 : ℝ) * 1765 + (c6 : ℝ) * 4298 + (c7 : ℝ) * 10413 + (c8 : ℝ) * 25176 +
          (c9 : ℝ) * 60817) ≤ 400000 := by
      have h1 : (c1 : ℝ) ≤ 9 := Nat.cast_le.mpr hc_le.1
      have h2 : (c2 : ℝ) ≤ 8 := Nat.cast_le.mpr hc_le.2.1
      have h3 : (c3 : ℝ) ≤ 7 := Nat.cast_le.mpr hc_le.2.2.1
      have h4 : (c4 : ℝ) ≤ 6 := Nat.cast_le.mpr hc_le.2.2.2.1
      have h5 : (c5 : ℝ) ≤ 5 := Nat.cast_le.mpr hc_le.2.2.2.2.1
      have h6 : (c6 : ℝ) ≤ 4 := Nat.cast_le.mpr hc_le.2.2.2.2.2.1
      have h7 : (c7 : ℝ) ≤ 3 := Nat.cast_le.mpr hc_le.2.2.2.2.2.2.1
      have h8 : (c8 : ℝ) ≤ 2 := Nat.cast_le.mpr hc_le.2.2.2.2.2.2.2.1
      have h9 : (c9 : ℝ) ≤ 1 := Nat.cast_le.mpr hc_le.2.2.2.2.2.2.2.2
      linarith
    have htot_ge :
        (9 + 2 * ((c1 : ℝ) * Real.cos θ + (c2 : ℝ) * Real.cos (2 * θ) +
          (c3 : ℝ) * Real.cos (3 * θ) + (c4 : ℝ) * Real.cos (4 * θ) +
          (c5 : ℝ) * Real.cos (5 * θ) + (c6 : ℝ) * Real.cos (6 * θ) +
          (c7 : ℝ) * Real.cos (7 * θ) + (c8 : ℝ) * Real.cos (8 * θ) +
          (c9 : ℝ) * Real.cos (9 * θ))) * (S10 : ℝ) ≤
        (tot : ℝ) - 63 * (S10 : ℝ) := by
      have htotR : (tot : ℝ) =
          2 * ((c1 : ℝ) * u1 + (c2 : ℝ) * u2 + (c3 : ℝ) * u3 + (c4 : ℝ) * u4 +
            (c5 : ℝ) * u5 + (c6 : ℝ) * u6 + (c7 : ℝ) * u7 + (c8 : ℝ) * u8 + (c9 : ℝ) * u9) + 400000 := by
        dsimp [tot]; push_cast; ring
      rw [htotR]
      have hsum_cos : 2 * ((c1 : ℝ) * (1 + Real.cos θ) * (S10 : ℝ) +
          (c2 : ℝ) * (1 + Real.cos (2 * θ)) * (S10 : ℝ) +
          (c3 : ℝ) * (1 + Real.cos (3 * θ)) * (S10 : ℝ) +
          (c4 : ℝ) * (1 + Real.cos (4 * θ)) * (S10 : ℝ) +
          (c5 : ℝ) * (1 + Real.cos (5 * θ)) * (S10 : ℝ) +
          (c6 : ℝ) * (1 + Real.cos (6 * θ)) * (S10 : ℝ) +
          (c7 : ℝ) * (1 + Real.cos (7 * θ)) * (S10 : ℝ) +
          (c8 : ℝ) * (1 + Real.cos (8 * θ)) * (S10 : ℝ) +
          (c9 : ℝ) * (1 + Real.cos (9 * θ)) * (S10 : ℝ)) =
          (9 + 2 * ((c1 : ℝ) * Real.cos θ + (c2 : ℝ) * Real.cos (2 * θ) +
            (c3 : ℝ) * Real.cos (3 * θ) + (c4 : ℝ) * Real.cos (4 * θ) +
            (c5 : ℝ) * Real.cos (5 * θ) + (c6 : ℝ) * Real.cos (6 * θ) +
            (c7 : ℝ) * Real.cos (7 * θ) + (c8 : ℝ) * Real.cos (8 * θ) +
            (c9 : ℝ) * Real.cos (9 * θ))) * (S10 : ℝ) + 63 * (S10 : ℝ) := by
        linear_combination 2 * (S10 : ℝ) * hc_sumR
      linarith [hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, herr_sum, hsum_cos]
    have hval_ge : ((tot : ℝ) - 63 * (S10 : ℝ)) / 81 ≤ (val : ℝ) := by
      have hsub : (tot : ℝ) - 63 * (S10 : ℝ) ≤ ((tot - 63 * S10 : ℕ) : ℝ) := by
        by_cases hle : 63 * S10 ≤ tot
        · rw [Nat.cast_sub hle]; push_cast; linarith
        · push Not at hle
          have : (tot : ℝ) ≤ 63 * (S10 : ℝ) := by exact_mod_cast hle.le
          linarith [Nat.cast_nonneg (α := ℝ) (tot - 63 * S10)]
      have hceil : tot - 63 * S10 ≤ 81 * val := by
        dsimp [val]; omega
      have hceilR : ((tot - 63 * S10 : ℕ) : ℝ) ≤ 81 * (val : ℝ) := by exact_mod_cast hceil
      linarith
    rw [le_div_iff₀ hSpos]
    linarith [htot_ge, hval_ge]
  · rw [hmin, div_self hSpos.ne']
    have h1 : (c1 : ℝ) * Real.cos θ ≤ c1 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    have h2 : (c2 : ℝ) * Real.cos (2 * θ) ≤ c2 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    have h3 : (c3 : ℝ) * Real.cos (3 * θ) ≤ c3 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    have h4 : (c4 : ℝ) * Real.cos (4 * θ) ≤ c4 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    have h5 : (c5 : ℝ) * Real.cos (5 * θ) ≤ c5 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    have h6 : (c6 : ℝ) * Real.cos (6 * θ) ≤ c6 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    have h7 : (c7 : ℝ) * Real.cos (7 * θ) ≤ c7 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    have h8 : (c8 : ℝ) * Real.cos (8 * θ) ≤ c8 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    have h9 : (c9 : ℝ) * Real.cos (9 * θ) ≤ c9 := mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.cos_le_one _)
    linarith

/-- Soundness of `gUpperCheb`. -/
lemma gUpperCheb_ge {a₀ c1 c2 c3 c4 c5 c6 c7 c8 c9 M : ℕ}
    (hM8 : 8 ∣ M) (hMpos : 0 < M)
    (hc_eq : ∀ θ : ℝ,
      ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
        Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
      9 + 2 * ((c1 : ℝ) * Real.cos (2 * Real.pi * θ) +
        (c2 : ℝ) * Real.cos (4 * Real.pi * θ) +
        (c3 : ℝ) * Real.cos (6 * Real.pi * θ) +
        (c4 : ℝ) * Real.cos (8 * Real.pi * θ) +
        (c5 : ℝ) * Real.cos (10 * Real.pi * θ) +
        (c6 : ℝ) * Real.cos (12 * Real.pi * θ) +
        (c7 : ℝ) * Real.cos (14 * Real.pi * θ) +
        (c8 : ℝ) * Real.cos (16 * Real.pi * θ) +
        (c9 : ℝ) * Real.cos (18 * Real.pi * θ)))
    (hc_sum : c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 = 36)
    (hc_le : c1 ≤ 9 ∧ c2 ≤ 8 ∧ c3 ≤ 7 ∧ c4 ≤ 6 ∧ c5 ≤ 5 ∧ c6 ≤ 4 ∧ c7 ≤ 3 ∧ c8 ≤ 2 ∧ c9 ≤ 1)
    (m : ℕ) :
    (‖digitFactor10 a₀ ((m : ℝ) / (M : ℝ))‖ / 9) ^ 2 ≤
      ((gUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 m M : ℕ) : ℝ) / (S10 : ℝ) := by
  have hS : (S10 : ℝ) = 10000000000 := by norm_num [S10]
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by rw [hS]; norm_num
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (M : ℝ)
  have hstep_acc : ∀ {u1 c : ℕ} {cs : List ℕ} {uk uprev acc unext : ℕ},
      unext = 4 * S10 + (2 * u1 * uk) / S10 - 2 * u1 - 2 * uk - uprev →
      chebAccum u1 (c :: cs) uk uprev acc = chebAccum u1 cs unext uk (acc + c * uk) := by
    intro u1 c cs uk uprev acc unext h; rw [h]; rfl
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = cos1Shifted m M := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = 4 * S10 + (2 * u1 * u1) / S10 - 2 * u1 - 2 * u1 - 2 * S10 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ u3, u3 = 4 * S10 + (2 * u1 * u2) / S10 - 2 * u1 - 2 * u2 - u1 := ⟨_, rfl⟩
  obtain ⟨u4, hu4⟩ : ∃ u4, u4 = 4 * S10 + (2 * u1 * u3) / S10 - 2 * u1 - 2 * u3 - u2 := ⟨_, rfl⟩
  obtain ⟨u5, hu5⟩ : ∃ u5, u5 = 4 * S10 + (2 * u1 * u4) / S10 - 2 * u1 - 2 * u4 - u3 := ⟨_, rfl⟩
  obtain ⟨u6, hu6⟩ : ∃ u6, u6 = 4 * S10 + (2 * u1 * u5) / S10 - 2 * u1 - 2 * u5 - u4 := ⟨_, rfl⟩
  obtain ⟨u7, hu7⟩ : ∃ u7, u7 = 4 * S10 + (2 * u1 * u6) / S10 - 2 * u1 - 2 * u6 - u5 := ⟨_, rfl⟩
  obtain ⟨u8, hu8⟩ : ∃ u8, u8 = 4 * S10 + (2 * u1 * u7) / S10 - 2 * u1 - 2 * u7 - u6 := ⟨_, rfl⟩
  obtain ⟨u9, hu9⟩ : ∃ u9, u9 = 4 * S10 + (2 * u1 * u8) / S10 - 2 * u1 - 2 * u8 - u7 := ⟨_, rfl⟩
  have hacc_eq :
      chebAccum u1 [c1, c2, c3, c4, c5, c6, c7, c8, c9] u1 (2 * S10) 0 =
      c1 * u1 + c2 * u2 + c3 * u3 + c4 * u4 + c5 * u5 + c6 * u6 + c7 * u7 + c8 * u8 + c9 * u9 := by
    rw [hstep_acc hu2, hstep_acc hu3, hstep_acc hu4, hstep_acc hu5,
      hstep_acc hu6, hstep_acc hu7, hstep_acc hu8, hstep_acc hu9]
    dsimp [chebAccum]
    omega
  have hg_eq : gUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 m M =
      (let tot := 2 * (c1 * u1 + c2 * u2 + c3 * u3 + c4 * u4 + c5 * u5 + c6 * u6 + c7 * u7 + c8 * u8 + c9 * u9) + 400000
       let val := (tot - 63 * S10 + 80) / 81
       minNat val S10) := by
    dsimp only [gUpperCheb]
    rw [← hu1, hacc_eq]
  have he1 : |(u1 : ℝ) / (S10 : ℝ) - (1 + Real.cos θ)| ≤ 25 / (S10 : ℝ) := by
    rw [hu1]; exact cos1Shifted_abs_err hM8 hMpos m
  have he0 : |((2 * S10 : ℕ) : ℝ) / (S10 : ℝ) - (1 + Real.cos (((1 : ℕ) - 1 : ℝ) * θ))| ≤ 0 := by
    push_cast
    rw [mul_div_cancel_right₀ _ hSpos.ne', sub_self, zero_mul, Real.cos_zero]
    norm_num
  have he1_1 : |(u1 : ℝ) / (S10 : ℝ) - (1 + Real.cos ((1 : ℕ) * θ))| ≤ 25 / (S10 : ℝ) := by
    rw [Nat.cast_one, one_mul]; exact he1
  have he2 : |(u2 : ℝ) / (S10 : ℝ) - (1 + Real.cos (2 * θ))| ≤ 102 / (S10 : ℝ) := by
    rw [hu2]
    have h := cheb_step_err (k := 1) (θ := θ) he1 he1_1 he0
    have h2 : (((1 : ℕ) : ℝ) + 1) * θ = 2 * θ := by ring
    rw [h2] at h; rw [hS] at h ⊢; linarith
  have he3 : |(u3 : ℝ) / (S10 : ℝ) - (1 + Real.cos (3 * θ))| ≤ 281 / (S10 : ℝ) := by
    rw [hu3]
    have he2' : |(u2 : ℝ) / (S10 : ℝ) - (1 + Real.cos (((2 : ℕ) : ℝ) * θ))| ≤ 102 / (S10 : ℝ) := by
      simpa using he2
    have he1' : |(u1 : ℝ) / (S10 : ℝ) - (1 + Real.cos ((((2 : ℕ) : ℝ) - 1) * θ))| ≤ 25 / (S10 : ℝ) := by
      rw [show (((2 : ℕ) : ℝ) - 1) * θ = θ by norm_num]; exact he1
    have h := cheb_step_err (k := 2) (θ := θ) he1 he2' he1'
    have h3 : (((2 : ℕ) : ℝ) + 1) * θ = 3 * θ := by ring
    rw [h3] at h; rw [hS] at h ⊢; linarith
  have he4 : |(u4 : ℝ) / (S10 : ℝ) - (1 + Real.cos (4 * θ))| ≤ 716 / (S10 : ℝ) := by
    rw [hu4]
    have he3' : |(u3 : ℝ) / (S10 : ℝ) - (1 + Real.cos (((3 : ℕ) : ℝ) * θ))| ≤ 281 / (S10 : ℝ) := by
      simpa using he3
    have he2' : |(u2 : ℝ) / (S10 : ℝ) - (1 + Real.cos ((((3 : ℕ) : ℝ) - 1) * θ))| ≤ 102 / (S10 : ℝ) := by
      rw [show (((3 : ℕ) : ℝ) - 1) * θ = 2 * θ by norm_num]; exact he2
    have h := cheb_step_err (k := 3) (θ := θ) he1 he3' he2'
    have h4 : (((3 : ℕ) : ℝ) + 1) * θ = 4 * θ := by ring
    rw [h4] at h; rw [hS] at h ⊢; linarith
  have he5 : |(u5 : ℝ) / (S10 : ℝ) - (1 + Real.cos (5 * θ))| ≤ 1765 / (S10 : ℝ) := by
    rw [hu5]
    have he4' : |(u4 : ℝ) / (S10 : ℝ) - (1 + Real.cos (((4 : ℕ) : ℝ) * θ))| ≤ 716 / (S10 : ℝ) := by
      simpa using he4
    have he3' : |(u3 : ℝ) / (S10 : ℝ) - (1 + Real.cos ((((4 : ℕ) : ℝ) - 1) * θ))| ≤ 281 / (S10 : ℝ) := by
      rw [show (((4 : ℕ) : ℝ) - 1) * θ = 3 * θ by norm_num]; exact he3
    have h := cheb_step_err (k := 4) (θ := θ) he1 he4' he3'
    have h5 : (((4 : ℕ) : ℝ) + 1) * θ = 5 * θ := by ring
    rw [h5] at h; rw [hS] at h ⊢; linarith
  have he6 : |(u6 : ℝ) / (S10 : ℝ) - (1 + Real.cos (6 * θ))| ≤ 4298 / (S10 : ℝ) := by
    rw [hu6]
    have he5' : |(u5 : ℝ) / (S10 : ℝ) - (1 + Real.cos (((5 : ℕ) : ℝ) * θ))| ≤ 1765 / (S10 : ℝ) := by
      simpa using he5
    have he4' : |(u4 : ℝ) / (S10 : ℝ) - (1 + Real.cos ((((5 : ℕ) : ℝ) - 1) * θ))| ≤ 716 / (S10 : ℝ) := by
      rw [show (((5 : ℕ) : ℝ) - 1) * θ = 4 * θ by norm_num]; exact he4
    have h := cheb_step_err (k := 5) (θ := θ) he1 he5' he4'
    have h6 : (((5 : ℕ) : ℝ) + 1) * θ = 6 * θ := by ring
    rw [h6] at h; rw [hS] at h ⊢; linarith
  have he7 : |(u7 : ℝ) / (S10 : ℝ) - (1 + Real.cos (7 * θ))| ≤ 10413 / (S10 : ℝ) := by
    rw [hu7]
    have he6' : |(u6 : ℝ) / (S10 : ℝ) - (1 + Real.cos (((6 : ℕ) : ℝ) * θ))| ≤ 4298 / (S10 : ℝ) := by
      simpa using he6
    have he5' : |(u5 : ℝ) / (S10 : ℝ) - (1 + Real.cos ((((6 : ℕ) : ℝ) - 1) * θ))| ≤ 1765 / (S10 : ℝ) := by
      rw [show (((6 : ℕ) : ℝ) - 1) * θ = 5 * θ by norm_num]; exact he5
    have h := cheb_step_err (k := 6) (θ := θ) he1 he6' he5'
    have h7 : (((6 : ℕ) : ℝ) + 1) * θ = 7 * θ := by ring
    rw [h7] at h; rw [hS] at h ⊢; linarith
  have he8 : |(u8 : ℝ) / (S10 : ℝ) - (1 + Real.cos (8 * θ))| ≤ 25176 / (S10 : ℝ) := by
    rw [hu8]
    have he7' : |(u7 : ℝ) / (S10 : ℝ) - (1 + Real.cos (((7 : ℕ) : ℝ) * θ))| ≤ 10413 / (S10 : ℝ) := by
      simpa using he7
    have he6' : |(u6 : ℝ) / (S10 : ℝ) - (1 + Real.cos ((((7 : ℕ) : ℝ) - 1) * θ))| ≤ 4298 / (S10 : ℝ) := by
      rw [show (((7 : ℕ) : ℝ) - 1) * θ = 6 * θ by norm_num]; exact he6
    have h := cheb_step_err (k := 7) (θ := θ) he1 he7' he6'
    have h8 : (((7 : ℕ) : ℝ) + 1) * θ = 8 * θ := by ring
    rw [h8] at h; rw [hS] at h ⊢; linarith
  have he9 : |(u9 : ℝ) / (S10 : ℝ) - (1 + Real.cos (9 * θ))| ≤ 60817 / (S10 : ℝ) := by
    rw [hu9]
    have he8' : |(u8 : ℝ) / (S10 : ℝ) - (1 + Real.cos (((8 : ℕ) : ℝ) * θ))| ≤ 25176 / (S10 : ℝ) := by
      simpa using he8
    have he7' : |(u7 : ℝ) / (S10 : ℝ) - (1 + Real.cos ((((8 : ℕ) : ℝ) - 1) * θ))| ≤ 10413 / (S10 : ℝ) := by
      rw [show (((8 : ℕ) : ℝ) - 1) * θ = 7 * θ by norm_num]; exact he7
    have h := cheb_step_err (k := 8) (θ := θ) he1 he8' he7'
    have h9 : (((8 : ℕ) : ℝ) + 1) * θ = 9 * θ := by ring
    rw [h9] at h; rw [hS] at h ⊢; linarith
  rw [hg_eq, sq_norm_digitFactor10_div9_eq_cos_sum, hc_eq]
  have h_angles :
      2 * Real.pi * ((m : ℝ) / (M : ℝ)) = θ ∧
      4 * Real.pi * ((m : ℝ) / (M : ℝ)) = 2 * θ ∧
      6 * Real.pi * ((m : ℝ) / (M : ℝ)) = 3 * θ ∧
      8 * Real.pi * ((m : ℝ) / (M : ℝ)) = 4 * θ ∧
      10 * Real.pi * ((m : ℝ) / (M : ℝ)) = 5 * θ ∧
      12 * Real.pi * ((m : ℝ) / (M : ℝ)) = 6 * θ ∧
      14 * Real.pi * ((m : ℝ) / (M : ℝ)) = 7 * θ ∧
      16 * Real.pi * ((m : ℝ) / (M : ℝ)) = 8 * θ ∧
      18 * Real.pi * ((m : ℝ) / (M : ℝ)) = 9 * θ := by
    dsimp [θ]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  rw [h_angles.1, h_angles.2.1, h_angles.2.2.1, h_angles.2.2.2.1, h_angles.2.2.2.2.1,
    h_angles.2.2.2.2.2.1, h_angles.2.2.2.2.2.2.1, h_angles.2.2.2.2.2.2.2.1,
    h_angles.2.2.2.2.2.2.2.2]
  rw [one_div_mul_eq_div]
  exact gUpperCheb_combine hc_sum hc_le he1 he2 he3 he4 he5 he6 he7 he8 he9

end Cos1ShiftedAndChebyshev

section TangentTrees

/-- Weighted AM-GM linear upper bound for `y ^ (p_num / p_den)` certified by a single `Nat`
power inequality. -/
lemma rpow_le_linear_of_pow_ge {p_num p_den an bn D : ℕ}
    (hp0 : 0 < p_num) (hp1 : p_num < p_den) (han : 0 < an) (hbn : 0 < bn) (hD : 0 < D)
    (hcert : (p_den - p_num) ^ (p_den - p_num) * p_num ^ p_num * D ^ p_den ≤
      (p_den * an) ^ (p_den - p_num) * (p_den * bn) ^ p_num)
    {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((p_num : ℝ) / (p_den : ℝ)) ≤ (an : ℝ) / (D : ℝ) + ((bn : ℝ) / (D : ℝ)) * y := by
  set p : ℝ := (p_num : ℝ) / (p_den : ℝ)
  set q : ℝ := ((p_den - p_num : ℕ) : ℝ) / (p_den : ℝ)
  have hpd_pos : (0 : ℝ) < (p_den : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpn_pos : (0 : ℝ) < (p_num : ℝ) := Nat.cast_pos.mpr hp0
  have hqn_pos : (0 : ℝ) < ((p_den - p_num : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos hpn_pos hpd_pos
  have hq_pos : 0 < q := div_pos hqn_pos hpd_pos
  have hpq : p + q = 1 := by
    dsimp [p, q]
    rw [← add_div, Nat.cast_sub hp1.le]
    field_simp [hpd_pos.ne']; ring
  set A : ℝ := (an : ℝ) / (D : ℝ)
  set B : ℝ := (bn : ℝ) / (D : ℝ)
  have hA_pos : 0 < A := div_pos (Nat.cast_pos.mpr han) (Nat.cast_pos.mpr hD)
  have hB_pos : 0 < B := div_pos (Nat.cast_pos.mpr hbn) (Nat.cast_pos.mpr hD)
  have hgm := Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le
    (p₁ := B * y / p) (p₂ := A / q) (by positivity) (by positivity) hpq
  have hrhs : p * (B * y / p) + q * (A / q) = A + B * y := by
    field_simp [hp_pos.ne', hq_pos.ne']; ring
  rw [hrhs] at hgm
  have hpow_ge : 1 ≤ ((B / p) ^ p * (A / q) ^ q) ^ (p_den : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((B / p) ^ p), ← Real.rpow_natCast ((A / q) ^ q),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have hp_mul : p * (p_den : ℝ) = (p_num : ℝ) := by dsimp [p]; field_simp [hpd_pos.ne']
    have hq_mul : q * (p_den : ℝ) = ((p_den - p_num : ℕ) : ℝ) := by
      dsimp [q]; field_simp [hpd_pos.ne']
    rw [hp_mul, hq_mul, Real.rpow_natCast, Real.rpow_natCast]
    have hB_eq : B / p = ((p_den * bn : ℕ) : ℝ) / ((p_num * D : ℕ) : ℝ) := by
      dsimp [B, p]; push_cast; field_simp [hpd_pos.ne', hpn_pos.ne', (Nat.cast_pos.mpr hD).ne']
    have hA_eq : A / q = ((p_den * an : ℕ) : ℝ) / (((p_den - p_num) * D : ℕ) : ℝ) := by
      dsimp [A, q]; push_cast; field_simp [hpd_pos.ne', hqn_pos.ne', (Nat.cast_pos.mpr hD).ne']
    have hden_pos : (0 : ℝ) <
        ((p_num * D : ℕ) : ℝ) ^ p_num * (((p_den - p_num) * D : ℕ) : ℝ) ^ (p_den - p_num) := by
      push_cast
      exact mul_pos (pow_pos (mul_pos hpn_pos (Nat.cast_pos.mpr hD)) _)
        (pow_pos (mul_pos hqn_pos (Nat.cast_pos.mpr hD)) _)
    rw [hB_eq, hA_eq, div_pow, div_pow, div_mul_div_comm, one_le_div hden_pos]
    have hcertR : (((p_den - p_num) ^ (p_den - p_num) * p_num ^ p_num * D ^ p_den : ℕ) : ℝ) ≤
        (((p_den * an) ^ (p_den - p_num) * (p_den * bn) ^ p_num : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcert
    have hden : (((p_num * D : ℕ) : ℝ) ^ p_num * (((p_den - p_num) * D : ℕ) : ℝ) ^ (p_den - p_num)) =
        (((p_den - p_num) ^ (p_den - p_num) * p_num ^ p_num * D ^ p_den : ℕ) : ℝ) := by
      push_cast
      rw [mul_pow, mul_pow]
      have hDpow : (D : ℝ) ^ p_num * (D : ℝ) ^ (p_den - p_num) = (D : ℝ) ^ p_den := by
        rw [← pow_add, Nat.add_sub_of_le hp1.le]
      calc (p_num : ℝ) ^ p_num * (D : ℝ) ^ p_num *
            (((p_den - p_num : ℕ) : ℝ) ^ (p_den - p_num) * (D : ℝ) ^ (p_den - p_num))
          = ((p_den - p_num : ℕ) : ℝ) ^ (p_den - p_num) * (p_num : ℝ) ^ p_num *
            ((D : ℝ) ^ p_num * (D : ℝ) ^ (p_den - p_num)) := by ring
        _ = ((p_den - p_num : ℕ) : ℝ) ^ (p_den - p_num) * (p_num : ℝ) ^ p_num * (D : ℝ) ^ p_den := by
            rw [hDpow]
    rw [hden]
    push_cast at hcertR ⊢
    linarith
  have hcoef_ge : 1 ≤ (B / p) ^ p * (A / q) ^ q := by
    by_contra hlt
    push Not at hlt
    have hlt_pow : ((B / p) ^ p * (A / q) ^ q) ^ (p_den : ℕ) < 1 ^ (p_den : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by omega)
    rw [one_pow] at hlt_pow
    linarith
  have hlhs : y ^ p ≤ (B * y / p) ^ p * (A / q) ^ q := by
    have hsplit : (B * y / p) ^ p = (B / p) ^ p * y ^ p := by
      rw [mul_div_right_comm, Real.mul_rpow (by positivity) hy]
    rw [hsplit]
    calc y ^ p = 1 * y ^ p := (one_mul _).symm
      _ ≤ ((B / p) ^ p * (A / q) ^ q) * y ^ p :=
          mul_le_mul_of_nonneg_right hcoef_ge (Real.rpow_nonneg hy _)
      _ = (B / p) ^ p * y ^ p * (A / q) ^ q := by ring
  exact le_trans hlhs hgm

/-- Binary decision tree of certified linear tangents `(an, bn)` with scale `D = 10^8`. -/
inductive TangentTree where
  | leaf (an bn : ℕ) : TangentTree
  | node (thresh : ℕ) (l r : TangentTree) : TangentTree

/-- O(depth) pure-`Nat` evaluation of `TangentTree` at `g ∈ [0, S10]` (`S10 / 10^8 = 100`). -/
def TangentTree.eval : TangentTree → ℕ → ℕ
  | .leaf an bn, g =>
    let v := an * 100 + (bn * g + 99999999) / 100000000
    minNat v S10
  | .node th l r, g =>
    match Nat.ble g th with | true => l.eval g | false => r.eval g

/-- Pure-`Nat` validity check of all leaves in a `TangentTree` for exponent `p_num / p_den`
and scale `D = 10^8`. -/
def TangentTree.valid (p_num p_den : ℕ) : TangentTree → Bool
  | .leaf an bn =>
    Nat.ble 1 an && Nat.ble 1 bn &&
    Nat.ble ((p_den - p_num) ^ (p_den - p_num) * p_num ^ p_num * 100000000 ^ p_den)
      ((p_den * an) ^ (p_den - p_num) * (p_den * bn) ^ p_num)
  | .node _ l r => l.valid p_num p_den && r.valid p_num p_den

/-- Soundness of `TangentTree.eval`. -/
lemma TangentTree.eval_ge_rpow {p_num p_den : ℕ} (hp0 : 0 < p_num) (hp1 : p_num < p_den) :
    ∀ (tr : TangentTree), tr.valid p_num p_den = true →
      ∀ (g : ℕ) (y : ℝ), 0 ≤ y → y ≤ 1 → y ≤ (g : ℝ) / (S10 : ℝ) →
        y ^ ((p_num : ℝ) / (p_den : ℝ)) ≤ ((tr.eval g : ℕ) : ℝ) / (S10 : ℝ) := by
  intro tr
  induction tr with
  | leaf an bn =>
    intro hval g y hy0 hy1 hyg
    simp only [TangentTree.valid, Bool.and_eq_true, Nat.ble_eq] at hval
    have han : 0 < an := by omega
    have hbn : 0 < bn := by omega
    have hcert := hval.2
    have hS : (S10 : ℝ) = 10000000000 := by norm_num [S10]
    have hSpos : (0 : ℝ) < (S10 : ℝ) := by rw [hS]; norm_num
    dsimp only [TangentTree.eval]
    set v := an * 100 + (bn * g + 99999999) / 100000000
    rcases minNat_eq_or v S10 with hmin | hmin
    · rw [hmin]
      have hlin := rpow_le_linear_of_pow_ge hp0 hp1 han hbn (D := 100000000) (by norm_num) hcert hy0
      have hmono : (an : ℝ) / 100000000 + ((bn : ℝ) / 100000000) * y ≤
          (an : ℝ) / 100000000 + ((bn : ℝ) / 100000000) * ((g : ℝ) / (S10 : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) bn]
      have hv : (an : ℝ) / 100000000 + ((bn : ℝ) / 100000000) * ((g : ℝ) / (S10 : ℝ)) ≤
          (v : ℝ) / (S10 : ℝ) := by
        have hceil : bn * g ≤ 100000000 * ((bn * g + 99999999) / 100000000) := by omega
        have hceilR : (bn : ℝ) * (g : ℝ) ≤
            100000000 * (((bn * g + 99999999) / 100000000 : ℕ) : ℝ) := by
          exact_mod_cast hceil
        have hdiv : ((bn : ℝ) / 100000000) * ((g : ℝ) / 10000000000) ≤
            (((bn * g + 99999999) / 100000000 : ℕ) : ℝ) / 10000000000 := by
          rw [div_mul_div_comm]
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
          linarith
        dsimp [v]; push_cast; rw [hS]; linarith
      exact le_trans hlin (le_trans hmono hv)
    · rw [hmin, div_self hSpos.ne']
      exact Real.rpow_le_one hy0 hy1 (by positivity)
  | node th l r ihl ihr =>
    intro hval g y hy0 hy1 hyg
    simp only [TangentTree.valid, Bool.and_eq_true] at hval
    dsimp [TangentTree.eval]
    cases Nat.ble g th
    · exact ihr hval.2 g y hy0 hy1 hyg
    · exact ihl hval.1 g y hy0 hy1 hyg

end TangentTrees

section PiecewiseLinearAndSymmetry

/-- Piecewise-linear evaluation of a knot table `knots` at state `s` with grid step `step`. -/
def pwlinEval (knots : Array ℕ) (step s : ℕ) : ℕ :=
  let idx := s / step
  let rem := s % step
  knots.getD idx 1 * (step - rem) + knots.getD (idx + 1) 1 * rem

/-- Symmetric state index on `0 .. 10^J - 1`. -/
def symState (N s : ℕ) : ℕ :=
  match Nat.ble (2 * s + 1) N with | true => s | false => N - 1 - s

/-- Symmetric interval index on `0 .. 10^(J+1) - 1`. -/
def symInterval (M m : ℕ) : ℕ :=
  match Nat.ble (2 * m + 1) M with | true => m | false => M - 1 - m

/-- Reflection of a subinterval `[m/M, (m+1)/M]` under `θ ↦ 1 - θ` preserves `‖digitFactor10 a₀ θ‖`. -/
lemma norm_digitFactor10_symm_interval {a₀ M m : ℕ} (hm : m < M) {θ : ℝ}
    (hlo : (m : ℝ) / (M : ℝ) ≤ θ) (hhi : θ ≤ ((m + 1 : ℕ) : ℝ) / (M : ℝ)) :
    ((M - 1 - m : ℕ) : ℝ) / (M : ℝ) ≤ 1 - θ ∧
    1 - θ ≤ (((M - 1 - m) + 1 : ℕ) : ℝ) / (M : ℝ) ∧
    ‖digitFactor10 a₀ (1 - θ)‖ = ‖digitFactor10 a₀ θ‖ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ((M - 1 - m : ℕ) : ℝ) = (M : ℝ) - ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : (((M - 1 - m) + 1 : ℕ) : ℝ) = (M : ℝ) - (m : ℝ) := by
    rw [show M - 1 - m + 1 = M - m by omega, Nat.cast_sub hm.le]
  refine ⟨?_, ?_, norm_digitFactor10_one_sub a₀ θ⟩
  · rw [h1, sub_div, div_self hMpos.ne']; linarith
  · rw [h2, sub_div, div_self hMpos.ne']; linarith

/-- Master symmetric Markov bridge. -/
theorem markov_symm_cert {a₀ J : ℕ} (hJ : 1 ≤ J)
    {W_nat v_nat : ℕ → ℕ} {lam_nat v_min_nat v_max_nat : ℕ} {t : ℝ}
    (hv_min_pos : 0 < v_min_nat)
    (ht_nn : 0 ≤ t)
    (hv_bounds : ∀ s : ℕ, s < 10 ^ J / 2 → v_min_nat ≤ v_nat s ∧ v_nat s ≤ v_max_nat)
    (hW_bound : ∀ m : ℕ, m < 10 ^ (J + 1) / 2 → ∀ θ : ℝ,
      (m : ℝ) / ((10 ^ (J + 1) : ℕ) : ℝ) ≤ θ →
      θ ≤ ((m + 1 : ℕ) : ℝ) / ((10 ^ (J + 1) : ℕ) : ℝ) →
      (‖digitFactor10 a₀ θ‖ / 9) ^ t ≤ (W_nat m : ℝ) / (S10 : ℝ))
    (hcheck : ∀ s : ℕ, s < 10 ^ J / 2 →
      ∑ d₀ ∈ Finset.range 10,
        W_nat (symInterval (10 ^ (J + 1)) (d₀ * 10 ^ J + s)) *
          v_nat (symState (10 ^ J) (d₀ * 10 ^ (J - 1) + s / 10)) ≤
      lam_nat * v_nat s)
    (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ t ≤
      ((v_max_nat : ℝ) / (v_min_nat : ℝ)) * ((lam_nat : ℝ) / (S10 : ℝ)) ^ k := by
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by norm_num [S10]
  have hN_even : 2 * (10 ^ J / 2) = 10 ^ J := by
    have h1 : 2 ∣ 10 ^ J := dvd_pow_self 2 (by omega) |>.trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) J)
    omega
  have hM_even : 2 * (10 ^ (J + 1) / 2) = 10 ^ (J + 1) := by
    have h1 : 2 ∣ 10 ^ (J + 1) :=
      dvd_pow_self 2 (by omega) |>.trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) (J + 1))
    omega
  let W : ℕ → ℝ := fun m => (W_nat (symInterval (10 ^ (J + 1)) m) : ℝ) / (S10 : ℝ)
  let v : ℕ → ℝ := fun s => (v_nat (symState (10 ^ J) s) : ℝ)
  have hsymS_lt : ∀ s : ℕ, s < 10 ^ J → symState (10 ^ J) s < 10 ^ J / 2 := by
    intro s hs; dsimp only [symState]; cases h : Nat.ble (2 * s + 1) (10 ^ J) <;> dsimp only
    · have := gt_of_ble_false h; omega
    · have : 2 * s + 1 ≤ 10 ^ J := Nat.ble_eq.mp h; omega
  have hsymS_refl : ∀ s : ℕ, s < 10 ^ J → symState (10 ^ J) (10 ^ J - 1 - s) = symState (10 ^ J) s := by
    intro s hs; dsimp only [symState]
    cases h1 : Nat.ble (2 * (10 ^ J - 1 - s) + 1) (10 ^ J) <;>
    cases h2 : Nat.ble (2 * s + 1) (10 ^ J) <;> dsimp only
    · have := gt_of_ble_false h1; have := gt_of_ble_false h2; omega
    · omega
    · have := Nat.ble_eq.mp h1; have := Nat.ble_eq.mp h2; omega
  have hsymM_refl : ∀ m : ℕ, m < 10 ^ (J + 1) →
      symInterval (10 ^ (J + 1)) (10 ^ (J + 1) - 1 - m) = symInterval (10 ^ (J + 1)) m := by
    intro m hm; dsimp only [symInterval]
    cases h1 : Nat.ble (2 * (10 ^ (J + 1) - 1 - m) + 1) (10 ^ (J + 1)) <;>
    cases h2 : Nat.ble (2 * m + 1) (10 ^ (J + 1)) <;> dsimp only
    · have := gt_of_ble_false h1; have := gt_of_ble_false h2; omega
    · omega
    · have := Nat.ble_eq.mp h1; have := Nat.ble_eq.mp h2; omega
  refine markov_sum_rpow_le hJ (W := W) (v := v)
    (v_min := (v_min_nat : ℝ)) (v_max := (v_max_nat : ℝ))
    (lam := (lam_nat : ℝ) / (S10 : ℝ)) (t := t)
    (Nat.cast_pos.mpr hv_min_pos)
    (fun s hs => Nat.cast_le.mpr (hv_bounds _ (hsymS_lt s hs)).1)
    (fun s hs => Nat.cast_le.mpr (hv_bounds _ (hsymS_lt s hs)).2)
    (by positivity) ht_nn ?_ ?_ k β
  · intro m hm θ hlo hhi
    dsimp [W, symInterval]
    cases hble : Nat.ble (2 * m + 1) (10 ^ (J + 1))
    · have := gt_of_ble_false hble
      have hm' : 10 ^ (J + 1) - 1 - m < 10 ^ (J + 1) / 2 := by omega
      obtain ⟨hlo', hhi', hnorm⟩ := norm_digitFactor10_symm_interval hm hlo hhi
      rw [← hnorm]
      exact hW_bound (10 ^ (J + 1) - 1 - m) hm' (1 - θ) hlo' hhi'
    · have := Nat.ble_eq.mp hble
      exact hW_bound m (by omega) θ hlo hhi
  · intro s hs
    by_cases hhalf : s < 10 ^ J / 2
    · have hsym_s : symState (10 ^ J) s = s := by
        dsimp [symState]
        have : Nat.ble (2 * s + 1) (10 ^ J) = true := Nat.ble_eq.mpr (by omega)
        rw [this]
      have hnat := hcheck s hhalf
      have hR : (∑ d₀ ∈ Finset.range 10,
          (W_nat (symInterval (10 ^ (J + 1)) (d₀ * 10 ^ J + s)) : ℝ) *
            (v_nat (symState (10 ^ J) (d₀ * 10 ^ (J - 1) + s / 10)) : ℝ)) ≤
          (lam_nat : ℝ) * (v_nat s : ℝ) := by
        exact_mod_cast hnat
      dsimp [W, v]
      rw [hsym_s]
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hSpos.le
      convert hR using 2
    · set s' := 10 ^ J - 1 - s
      have hs' : s' < 10 ^ J / 2 := by omega
      have hsym_eq : v s = v s' := by
        dsimp [v]; rw [hsymS_refl s hs]
      rw [hsym_eq]
      have hpow_split : 10 ^ J = 10 * 10 ^ (J - 1) := by
        cases J with | zero => omega | succ j => simp [pow_succ, mul_comm]
      have hpow_split1 : 10 ^ (J + 1) = 10 * 10 ^ J := by simp [pow_succ, mul_comm]
      have hsum_rev :
          ∑ d₀ ∈ Finset.range 10, W (d₀ * 10 ^ J + s) * v (d₀ * 10 ^ (J - 1) + s / 10) =
          ∑ d₀ ∈ Finset.range 10, W (d₀ * 10 ^ J + s') * v (d₀ * 10 ^ (J - 1) + s' / 10) := by
        refine Finset.sum_bij (fun d₀ _ => 9 - d₀) ?_ ?_ ?_ ?_
        · intro d₀ hd₀; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hd₀; omega)
        · intro a₁ ha₁ a₂ ha₂ h
          have := Finset.mem_range.mp ha₁; have := Finset.mem_range.mp ha₂; omega
        · intro b hb
          have hb' := Finset.mem_range.mp hb
          exact ⟨9 - b, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d₀ hd₀
          have hd₀' := Finset.mem_range.mp hd₀
          have hm_lt : d₀ * 10 ^ J + s < 10 ^ (J + 1) := by nlinarith [hpow_split1]
          have hm_eq : (9 - d₀) * 10 ^ J + s' = 10 ^ (J + 1) - 1 - (d₀ * 10 ^ J + s) := by
            have h1 : (9 - d₀) * 10 ^ J + d₀ * 10 ^ J = 9 * 10 ^ J := by
              rw [← add_mul, Nat.sub_add_cancel (by omega)]
            omega
          have hns_lt : d₀ * 10 ^ (J - 1) + s / 10 < 10 ^ J := by
            have : s / 10 < 10 ^ (J - 1) := by omega
            nlinarith [hpow_split]
          have hdiv_compl : s' / 10 = 10 ^ (J - 1) - 1 - s / 10 := by omega
          have hns_eq : (9 - d₀) * 10 ^ (J - 1) + s' / 10 =
              10 ^ J - 1 - (d₀ * 10 ^ (J - 1) + s / 10) := by
            rw [hdiv_compl]
            have h1 : (9 - d₀) * 10 ^ (J - 1) + d₀ * 10 ^ (J - 1) = 9 * 10 ^ (J - 1) := by
              rw [← add_mul, Nat.sub_add_cancel (by omega)]
            have : s / 10 < 10 ^ (J - 1) := by omega
            omega
          have hW_eq : W (d₀ * 10 ^ J + s) = W ((9 - d₀) * 10 ^ J + s') := by
            dsimp [W]; rw [hm_eq, hsymM_refl _ hm_lt]
          have hv_eq : v (d₀ * 10 ^ (J - 1) + s / 10) = v ((9 - d₀) * 10 ^ (J - 1) + s' / 10) := by
            dsimp [v]; rw [hns_eq, hsymS_refl _ hns_lt]
          rw [hW_eq, hv_eq]
      rw [hsum_rev]
      have hsym_s' : symState (10 ^ J) s' = s' := by
        dsimp [symState]
        have : Nat.ble (2 * s' + 1) (10 ^ J) = true := Nat.ble_eq.mpr (by omega)
        rw [this]
      have hnat := hcheck s' hs'
      have hR : (∑ d₀ ∈ Finset.range 10,
          (W_nat (symInterval (10 ^ (J + 1)) (d₀ * 10 ^ J + s')) : ℝ) *
            (v_nat (symState (10 ^ J) (d₀ * 10 ^ (J - 1) + s' / 10)) : ℝ)) ≤
          (lam_nat : ℝ) * (v_nat s' : ℝ) := by
        exact_mod_cast hnat
      dsimp [W, v]
      rw [hsym_s']
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hSpos.le
      convert hR using 2

end PiecewiseLinearAndSymmetry

end Maynard2019PrimesMissingDecimalDigit
