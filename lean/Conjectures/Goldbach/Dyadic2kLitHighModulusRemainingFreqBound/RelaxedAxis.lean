import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part056

section
open Finset Filter ArithmeticFunction
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus.RemFreq
open Goldbach.Dyadic2k.HighModulus
noncomputable section

structure R4ScaleRel (H N Q D R : ℕ) : Prop where
  qpos : 0 < Q
  dpos : 0 < D
  rpos : 0 < R
  qmax : (Q : ℝ) ≤ (H : ℝ) ^ (r6Log H N - 24 / 1000000)
  dmax : (D : ℝ) ≤ r3Y H
  rmax : (R : ℝ) ≤ (H : ℝ) ^ (14 / 25 - r6Log H N + 26 / 1000000)
  qrmax : (Q : ℝ) * (R : ℝ) ≤ (H : ℝ) ^ (14 / 25 : ℝ)
  lower : (H : ℝ) ^ (49999 / 100000 : ℝ) < 8 * (Q : ℝ) * D * R

theorem r4_scale_rel_of_box {H N Q D R : ℕ} {x ν : ℝ} (hH : (1 : ℝ) ≤ H)
    (hx : x = ν - 25 / 1000000) (hν : |r6Log H N - ν| ≤ 1 / 1000000)
    (hs : R4Scale H x Q D R) : R4ScaleRel H N Q D R := by
  have hH₀ : (0 : ℝ) < H := zero_lt_one.trans_le hH
  obtain ⟨hlo, hhi⟩ := abs_le.mp hν
  refine ⟨hs.qpos, hs.dpos, hs.rpos, ?_, hs.dmax, ?_, ?_, hs.lower⟩
  · exact hs.qmax.trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
  · exact hs.rmax.trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
  · calc
      (Q : ℝ) * (R : ℝ) ≤ (H : ℝ) ^ x * (H : ℝ) ^ (14 / 25 - x) :=
        mul_le_mul hs.qmax hs.rmax (Nat.cast_nonneg _) (by positivity)
      _ = (H : ℝ) ^ (x + (14 / 25 - x)) := (Real.rpow_add hH₀ x (14 / 25 - x)).symm
      _ = (H : ℝ) ^ (14 / 25 : ℝ) := by ring_nf

structure R6AxisRel where
  n : ℝ
  q : ℝ
  d : ℝ
  r : ℝ
  w : ℝ
  t : ℝ
  a : ℝ
  u : ℝ
  nr : 333 / 1000 ≤ n ∧ n ≤ 1 / 2
  q0 : 0 ≤ q
  d0 : 0 ≤ d
  r0 : 0 ≤ r
  q1 : q ≤ n - 24 / 1000000
  d1 : d ≤ r6η
  r1 : r ≤ 14 / 25 - n + 26 / 1000000
  qr1 : q + r ≤ 14 / 25
  high : 49999 / 100000 ≤ r6ι + q + d + r
  cut : (n < 4399 / 10000 ∧ w = r ∧ t = 0 ∧ a = 0 ∧ u = 11 * r6η) ∨
    (4399 / 10000 ≤ n ∧ w = 0 ∧ t = r ∧ a = 4 * r6η ∧ u = 0)

def R6AxisRel.f (x : R6AxisRel) := x.n - x.q - x.d - x.a + 2 * r6ι
def R6AxisRel.b (x : R6AxisRel) := x.q + x.d + 2 * x.r + x.n - 1 + r6η + x.u + 5 * r6ι
def R6AxisRel.y (x : R6AxisRel) := r6η + x.a + x.r + x.t + 5 * r6ι
def R6AxisRel.l (x : R6AxisRel) := 1 / 10000 + 2 * (x.n + x.w - x.r) / 9 + 2 * r6ι
def R6AxisRel.z (x : R6AxisRel) := 2 * x.n + 4 * x.r - x.d - x.a - x.w
def R6AxisRel.v (x : R6AxisRel) := 1 + x.n - x.q - x.d
def R6AxisRel.quarter (x : R6AxisRel) := 1 / 10000 + 2 * (x.n + x.w - x.r) / 4 + 2 * r6ι
def R6AxisRel.wide (x : R6AxisRel) := x.r + x.t
def R6AxisRel.cheap (x : R6AxisRel) : Prop :=
  x.n + x.r - x.a + x.y / 2 + x.r + x.t + x.quarter + x.f / 2 + x.b + x.r + x.t + 50 * r6ι ≤
    x.z - 1600 * r6ι
def R6AxisRel.middle (x : R6AxisRel) : Prop :=
  (x.n < 401 / 1000 ∨ (4399 / 10000 ≤ x.n ∧ x.n < 481 / 1000)) ∧ ¬ x.cheap
def R6AxisRel.amplify (x : R6AxisRel) (β f₁ δ : ℝ) :=
  if 0 ≤ δ then x.wide - (β - δ) / 2 - 3 * f₁ / 2 else x.wide - f₁ - δ
def R6AxisRel.price16 (x : R6AxisRel) (β f₁ δ γ u ζ : ℝ) :=
  x.n + x.r - x.a + 2 * x.wide + (u + 3 * x.a) / 2 +
    (1 - (2 * x.wide - γ) - x.amplify β f₁ δ + (x.y - γ - u) + (x.f - f₁) + (β - δ)) / 4 +
    (f₁ + β + max 0 δ + γ + ζ) / 2

section AxisLemmas
variable (x : R6AxisRel)

theorem R6AxisRel.wt : x.w + x.t = x.r := by
  rcases x.cut with ⟨_, hw, ht, _, _⟩ | ⟨_, hw, ht, _, _⟩ <;> linarith

theorem R6AxisRel.w0 : 0 ≤ x.w := by
  have hr := x.r0
  rcases x.cut with ⟨_, hw, _, _, _⟩ | ⟨_, hw, _, _, _⟩ <;> linarith

theorem R6AxisRel.t0 : 0 ≤ x.t := by
  have hr := x.r0
  rcases x.cut with ⟨_, _, ht, _, _⟩ | ⟨_, _, ht, _, _⟩ <;> linarith

theorem R6AxisRel.a0 : 0 ≤ x.a := by
  rcases x.cut with ⟨_, _, _, ha, _⟩ | ⟨_, _, _, ha, _⟩ <;> unfold r6η at * <;> linarith

theorem R6AxisRel.u0 : 0 ≤ x.u := by
  rcases x.cut with ⟨_, _, _, _, hu⟩ | ⟨_, _, _, _, hu⟩ <;> unfold r6η at * <;> linarith

theorem R6AxisRel.a1 : x.a ≤ 4 * r6η := by
  rcases x.cut with ⟨_, _, _, ha, _⟩ | ⟨_, _, _, ha, _⟩ <;> unfold r6η at * <;> linarith

theorem R6AxisRel.n1 : x.n - x.a ≥ 0 := by
  have hn := x.nr
  rcases x.cut with ⟨_, _, _, ha, _⟩ | ⟨_, _, _, ha, _⟩ <;> unfold r6η at * <;> linarith

theorem R6AxisRel.q2 : x.q ≤ 1 / 2 := by
  linarith [x.nr.2, x.q1]

theorem R6AxisRel.r2 : x.r ≤ 1 / 4 := by
  linarith [x.nr.1, x.r1]

theorem R6AxisRel.f2 : x.f ≤ 1 := by
  have hn := x.nr
  have hq := x.q0
  have hd := x.d0
  have ha := x.a0
  simp only [R6AxisRel.f, r6ι]
  linarith

theorem R6AxisRel.b2 : x.b ≤ x.r + x.t := by
  have hq := x.q1; have hr := x.r1; have hd := x.d1; have hn := x.nr
  have hqr := x.qr1
  rcases x.cut with ⟨h, hw, ht, ha, hu⟩ | ⟨h, hw, ht, ha, hu⟩ <;>
    simp only [R6AxisRel.b, r6ι, r6η] at * <;> linarith

theorem R6AxisRel.b_lower : 2 * r6ι ≤ x.b := by
  have hq := x.q1; have hr := x.r1; have hd := x.d1; have hn := x.nr
  have hs := x.high
  rcases x.cut with ⟨h, hw, ht, ha, hu⟩ | ⟨h, hw, ht, ha, hu⟩ <;>
    simp only [R6AxisRel.b, r6ι, r6η] at * <;> linarith

theorem R6AxisRel.b0 : r6ι ≤ x.b := by
  linarith [x.b_lower, r6_ιpos]

theorem R6AxisRel.z0 : 1 / 2 ≤ x.z := by
  have hd := x.d1; have hn := x.nr; have hr := x.r0
  rcases x.cut with ⟨_, hw, _, ha, _⟩ | ⟨_, hw, _, ha, _⟩ <;>
    simp only [R6AxisRel.z, r6η] at * <;> linarith

theorem R6AxisRel.v0 : 1 / 2 ≤ x.v - x.d - x.a := by
  have hq := x.q1; have hd := x.d1; have hn := x.nr
  rcases x.cut with ⟨_, _, _, ha, _⟩ | ⟨_, _, _, ha, _⟩ <;>
    simp only [R6AxisRel.v, r6η] at * <;> linarith

theorem R6AxisRel.diag : x.f + x.b + x.r + x.t + (x.n + x.w) + x.n - x.a + 30 * r6ι ≤ x.z - 1600 * r6ι := by
  have hq := x.q1; have hr := x.r1; have hd := x.d1; have hn := x.nr
  rcases x.cut with ⟨h, hw, ht, ha, hu⟩ | ⟨h, hw, ht, ha, hu⟩ <;>
    simp only [R6AxisRel.f, R6AxisRel.b, R6AxisRel.z, r6ι, r6η] at * <;> linarith

theorem R6AxisRel.zero : x.f + 2 * x.b + 2 * x.r + 2 * x.t + x.n - x.a + 30 * r6ι ≤ x.z - 1600 * r6ι := by
  have hq := x.q1; have hr := x.r1; have hd := x.d1; have hn := x.nr; have hqr := x.qr1
  rcases x.cut with ⟨h, hw, ht, ha, hu⟩ | ⟨h, hw, ht, ha, hu⟩ <;>
    simp only [R6AxisRel.f, R6AxisRel.b, R6AxisRel.z, r6ι, r6η] at * <;> linarith

theorem R6AxisRel.spectral :
    x.n + x.r - x.a + x.y / 2 + x.r + x.t + x.l + x.f / 2 + x.b + x.r + x.t + 50 * r6ι ≤
      x.z - 1600 * r6ι := by
  have hq := x.q1; have hr := x.r1; have hd := x.d1; have hn := x.nr
  have hq0 := x.q0; have hr0 := x.r0; have hd0 := x.d0; have hs := x.high; have hqr := x.qr1
  rcases x.cut with ⟨h, hw, ht, ha, hu⟩ | ⟨h, hw, ht, ha, hu⟩ <;>
    simp only [R6AxisRel.f, R6AxisRel.b, R6AxisRel.y, R6AxisRel.l, R6AxisRel.z, r6ι, r6η] at * <;>
    linarith

set_option maxHeartbeats 1000000 in
theorem R6AxisRel.cheap_of_far
    (hf : 401 / 1000 ≤ x.n ∧ x.n < 4399 / 10000 ∨ 481 / 1000 ≤ x.n) : x.cheap := by
  have hq := x.q1; have hr := x.r1; have hd := x.d1; have hn := x.nr; have hqr := x.qr1
  rcases x.cut with ⟨h, hw, ht, ha, hu⟩ | ⟨h, hw, ht, ha, hu⟩
  · simp only [R6AxisRel.cheap, R6AxisRel.quarter, R6AxisRel.f, R6AxisRel.b, R6AxisRel.y,
      R6AxisRel.z, r6ι, r6η] at *
    rcases hf with h' | h' <;> linarith
  · simp only [R6AxisRel.cheap, R6AxisRel.quarter, R6AxisRel.f, R6AxisRel.b, R6AxisRel.y,
      R6AxisRel.z, r6ι, r6η] at *
    rcases hf with h' | h' <;> linarith

theorem R6AxisRel.middle_of_not_cheap (h : ¬ x.cheap) : x.middle := by
  refine ⟨?_, h⟩
  have hf := mt x.cheap_of_far h
  push Not at hf
  by_cases h' : x.n < 401 / 1000
  · exact Or.inl h'
  exact Or.inr ⟨hf.1 (not_lt.mp h'), hf.2⟩

theorem R6AxisRel.middle_lengths {x : R6AxisRel} (h : x.middle) :
    x.f + 1 / 100 ≤ x.r ∧ x.b + x.f / 2 + 1 / 100 ≤ x.wide ∧
    x.b / 2 + 3 * x.f / 2 + 1 / 100 ≤ x.wide ∧ 4 * x.wide ≤ 97 / 100 := by
  have hq := x.q1; have hr := x.r1; have hd := x.d1; have hn := x.nr
  have hx := x.high; have hi := x.d0; have hqr := x.qr1; have hs := h.1
  rcases x.cut with ⟨hc, hw, ht, ha, hu⟩ | ⟨hc, hw, ht, ha, hu⟩ <;>
    simp only [R6AxisRel.f, R6AxisRel.b, R6AxisRel.wide, r6ι, r6η] at * <;>
    (rcases hs with h' | h' <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

theorem R6AxisRel.available {x : R6AxisRel} {β f₁ δ γ : ℝ} (h : x.middle)
    (hβ : β ≤ x.b + 10 * r6ι) (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β)
    (hg : 0 ≤ γ) (hv : 0 ≤ f₁ + x.wide - γ + δ) :
    1 / 200 ≤ x.amplify β f₁ δ ∧
    2 * x.wide - γ + x.amplify β f₁ δ ≤ 97 / 100 ∧
    δ ≤ x.amplify β f₁ δ + f₁ ∧
    x.amplify β f₁ δ + f₁ - x.wide + δ ≤ max 0 δ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := R6AxisRel.middle_lengths h
  have h₅ := x.t0
  have h₆ := x.r0
  have h₇ : x.wide = x.r + x.t := rfl
  unfold r6ι at hβ
  unfold R6AxisRel.amplify
  split
  · rename_i hh
    rw [max_eq_right hh]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rename_i hh
    rw [max_eq_left (le_of_not_ge hh)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem R6AxisRel.paid {β f₁ δ γ u ζ : ℝ} (_hβ₀ : 0 ≤ β) (hβ : β ≤ x.b + 10 * r6ι)
    (_hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β) (hg : 0 ≤ γ) (hz : 0 ≤ ζ)
    (hu : u ≤ x.y - γ + 10 * r6ι) :
    x.price16 β f₁ δ γ u ζ + 7 / 1000 ≤ x.z - 1600 * r6ι + γ + ζ := by
  have hq := x.q1; have hr := x.r1; have hd := x.d1; have hn := x.nr; have hqr := x.qr1
  rcases x.cut with ⟨hc, hw, ht, ha, hw'⟩ | ⟨hc, hw, ht, ha, hw'⟩
  · simp only [R6AxisRel.price16, R6AxisRel.amplify, R6AxisRel.f, R6AxisRel.b, R6AxisRel.y,
      R6AxisRel.z, R6AxisRel.wide, r6ι, r6η] at *
    split <;> rename_i hx
    · rw [max_eq_right hx]; linarith
    · rw [max_eq_left (le_of_not_ge hx)]; linarith
  · simp only [R6AxisRel.price16, R6AxisRel.amplify, R6AxisRel.f, R6AxisRel.b, R6AxisRel.y,
      R6AxisRel.z, R6AxisRel.wide, r6ι, r6η] at *
    split <;> rename_i hx
    · rw [max_eq_right hx]; linarith
    · rw [max_eq_left (le_of_not_ge hx)]; linarith

end AxisLemmas

structure R6FitRel (H M N Q D R : ℕ) (s : Bool) (x : R6AxisRel) : Prop where
  n : (H : ℝ) ^ x.n = N
  q : (H : ℝ) ^ x.q = Q
  d : (H : ℝ) ^ x.d = D
  r : (H : ℝ) ^ x.r = R
  w : (H : ℝ) ^ x.w = r5WSize s R
  t : (H : ℝ) ^ x.t = r5WSize (!s) R
  e : (H : ℝ) ^ x.a ≤ r4ZeroE H N
  e' : R6Up H (r4ZeroE H N) (x.a + r6ι)
  ml : (H : ℝ) ^ (1 - x.n - r6ι) ≤ M
  mu : R6Up H M (1 - x.n)

theorem r4_zero_scales_rel :
    ∀ᶠ H : ℕ in atTop, ∀ N Q D R : ℕ, 0 < N →
    (333 / 1000 ≤ Real.log N / Real.log H ∧ Real.log N / Real.log H ≤ 1 / 2) →
    R4ScaleRel H N Q D R →
    ((Q * D * r4ZeroE H N : ℕ) : ℝ) * (H : ℝ) ^ (1 / 1000000 : ℝ) ≤ (N : ℝ) ∧ 2 * R ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1 / 1000000 : ℝ) by norm_num)).eventually_ge_atTop 2)]
    with H hH hu N Q D R hn hν h
  change 1 < (H : ℝ) at hH
  change 2 ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) at hu
  have h₀ := zero_lt_one.trans hH
  let ν := r6Log H N
  have hν' : 333 / 1000 ≤ ν := hν.1
  have he : (r4ZeroE H N : ℝ) ≤ (H : ℝ) ^ (5 / 1000000 : ℝ) := by
    unfold r4ZeroE
    split
    · simpa only [Nat.cast_one] using Real.one_le_rpow hH.le (show 0 ≤ (5 / 1000000 : ℝ) by norm_num)
    · have h₁ := Real.one_le_rpow hH.le (show 0 ≤ (4 / 1000000 : ℝ) by norm_num)
      have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
      refine h₂.le.trans ?_
      calc
        _ ≤ 2 * (H : ℝ) ^ (4 / 1000000 : ℝ) := by linarith
        _ ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) * (H : ℝ) ^ (4 / 1000000 : ℝ) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add h₀, show (1 / 1000000 + 4 / 1000000 : ℝ) = 5 / 1000000 by norm_num]
  have hd : (D : ℝ) ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) := h.dmax
  constructor
  · rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ (H : ℝ) ^ (ν - 24 / 1000000) * (H : ℝ) ^ (1 / 1000000 : ℝ) *
          (H : ℝ) ^ (5 / 1000000 : ℝ) * (H : ℝ) ^ (1 / 1000000 : ℝ) := by
        have hq := h.qmax; gcongr
      _ ≤ (H : ℝ) ^ ν := by
        repeat rw [← Real.rpow_add h₀]
        apply Real.rpow_le_rpow_of_exponent_le hH.le
        linarith
      _ = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  · have hr : (2 : ℝ) * R ≤ (H : ℝ) := by
      calc
        _ ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) * (H : ℝ) ^ (14 / 25 - ν + 26 / 1000000) :=
          mul_le_mul hu h.rmax (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_add h₀]
          apply Real.rpow_le_self_of_one_le hH.le
          linarith
    exact_mod_cast hr

theorem r6_R2_rel {H P M N Q D R : ℕ} {A₀ A : ℕ → ℝ} (hH : (1 : ℝ) ≤ H)
    (hp : R4Physical H P M N A₀ A) (hs : R4ScaleRel H N Q D R) :
    (R : ℝ) ^ 2 ≤ (H : ℝ) ^ (46 / 100 : ℝ) := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs.rmax 2).trans ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le hH
  change (14 / 25 - Real.log N / Real.log H + 26 / 1000000) * (2 : ℕ) ≤ 46 / 100
  have := hp.exponent.1
  norm_num at *
  linarith

theorem r6_level_scale_rel {H P M N Q D R : ℕ} {A₀ A : ℕ → ℝ} (hH : (1 : ℝ) ≤ H)
    (hp : R4Physical H P M N A₀ A) (hs : R4ScaleRel H N Q D R) :
    (R : ℝ) * r5WSize (!(r5DispShort H N)) R ≤ (H : ℝ) ^ (242 / 1000 : ℝ) := by
  by_cases ht : Real.log N / Real.log H < 4399 / 10000
  · simp only [r5DispShort, decide_eq_true ht, Bool.not_true, r5WSize, Bool.false_eq_true,
      ite_false, Nat.cast_one, mul_one]
    exact hs.rmax.trans (Real.rpow_le_rpow_of_exponent_le hH
      (by have := hp.exponent.1; unfold r6Log; linarith))
  · simp only [r5DispShort, decide_eq_false ht, Bool.not_false, r5WSize, ite_true, ← sq]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs.rmax 2).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le hH
    have hge : 4399 / 10000 ≤ r6Log H N := le_of_not_gt ht
    norm_num
    linarith

theorem r6_level_cap_rel {H P M N Q D R e ρ σ : ℕ} {A₀ A : ℕ → ℝ}
    (hH : (1 : ℝ) ≤ H) (hx : 2000 ≤ (H : ℝ) ^ (1 / 1000 : ℝ))
    (hp : R4Physical H P M N A₀ A) (hs : R4ScaleRel H N Q D R)
    (he : e ∈ r4Aux H N) (hρ : ρ ≤ 4 * R ^ 2)
    (hσ : σ ≤ 4 * (r5WSize (!(r5DispShort H N)) R) ^ 2) :
    ((ρ * (e * σ) : ℕ) : ℝ) ^ 2 ≤ (H : ℝ) / 4 := by
  let T := r5WSize (!(r5DispShort H N)) R
  have h := zero_lt_one.trans_le hH
  have ht : ρ * (e * σ) ≤ 16 * e * (R * T) ^ 2 :=
    (Nat.mul_le_mul hρ (Nat.mul_le_mul_left e hσ)).trans_eq (by unfold T; ring)
  have hm := r6_level_scale_rel hH hp hs
  have he' := r6_e_upper hH he
  have h₀ : ((ρ * (e * σ) : ℕ) : ℝ) ≤ 64 * (H : ℝ) ^ (485 / 1000 : ℝ) := by
    refine (Nat.cast_le.mpr ht).trans ?_
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 16 * (4 * (H : ℝ) ^ (1 / 1000 : ℝ)) * ((H : ℝ) ^ (242 / 1000 : ℝ)) ^ 2 := by
        unfold T; gcongr
      _ = _ := by
        rw [← Real.rpow_mul_natCast h.le, mul_assoc (16 : ℝ), mul_assoc (4 : ℝ), ← Real.rpow_add h]
        norm_num
        ring
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ (64 * (H : ℝ) ^ (485 / 1000 : ℝ)) ^ 2 * 4 := by gcongr
    _ = (128 : ℝ) ^ 2 * ((H : ℝ) ^ (485 / 1000 : ℝ)) ^ 2 := by ring
    _ ≤ ((H : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * ((H : ℝ) ^ (485 / 1000 : ℝ)) ^ 2 := by gcongr; linarith
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le, ← Real.rpow_add h]
      exact Real.rpow_le_self_of_one_le hH (by norm_num)

theorem r6_height_cap_rel {H P M N Q D R E : ℕ} {A₀ A : ℕ → ℝ} {δ : ℝ}
    (hH : (1 : ℝ) ≤ H) (hx : 2000 ≤ (H : ℝ) ^ (1 / 1000 : ℝ))
    (hp : R4Physical H P M N A₀ A) (hs : R4ScaleRel H N Q D R)
    (h₀ : Q * D * E ≤ N) (he : 0 < E)
    (hd : 0 < δ) (hu : δ ≤ (H : ℝ) ^ (1 / 1000 : ℝ)) (s : Bool) :
    4 * r6DispF N Q D E * r6DispB M Q D R δ * r5WSize s R * (4 * (r5WSize (!s) R) ^ 2) ≤ H := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  let F := r6DispF N Q D E
  let B := r6DispB M Q D R δ
  have hf := r6_fb_upper hn hp.order hs.qpos hs.dpos he h₀ hd R
  have hv := (r6_T_size s hs.rpos).2.2
  have hx' : 16 * ((F : ℝ) * B) * ((r5WSize s R : ℝ) * (r5WSize (!s) R : ℝ) ^ 2) ≤ (H : ℝ) := by
    refine LE.le.trans ?_ (r6_freq_cap hH hx hp.half (r6_R2_rel hH hp hs) hd hu)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num))
      (by exact_mod_cast hv) (by positivity) (by positivity)
  have hy : 16 * (F * B) * (r5WSize s R * (r5WSize (!s) R) ^ 2) ≤ H := by exact_mod_cast hx'
  refine le_trans (le_of_eq ?_) hy
  unfold F B
  ring

theorem r6_disp_ranges_rel :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
    R4Physical H P M N A₀ A → R4ScaleRel H N Q D R →
    ∀ δ : ℝ, 0 < δ → δ ≤ (H : ℝ) ^ (1 / 1000 : ℝ) → R6DispRanges H M N Q D R δ := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r4_zero_scales_rel, ht.eventually_ge_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1 / 1000 : ℝ) by norm_num)).eventually_ge_atTop 2000),
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1 / 1000000 : ℝ) by norm_num)).eventually_ge_atTop 20)]
    with H hscale hH hx hy P M N Q D R A₀ A hp hs δ hd hu
  change (1 : ℝ) ≤ H at hH
  change 2000 ≤ (H : ℝ) ^ (1 / 1000 : ℝ) at hx
  change 20 ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) at hy
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  obtain ⟨hf, hr⟩ := hscale N Q D R hn hp.exponent hs
  have he := r4_zero_e_pos (by exact_mod_cast hH : 0 < H) N
  have hprod : 0 < Q * D * r4ZeroE H N := Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) he
  have hf' : Q * D * r4ZeroE H N ≤ N := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith :
      (1 : ℝ) ≤ (H : ℝ) ^ (1 / 1000000 : ℝ))).trans hf
  have hn' : 20 ≤ N := by
    have h : (1 : ℝ) ≤ ((Q * D * r4ZeroE H N : ℕ) : ℝ) := by exact_mod_cast hprod
    exact_mod_cast hy.trans ((le_mul_of_one_le_left (by positivity) h).trans hf)
  have hx' := hn'.trans (Nat.le_mul_of_pos_right N (r5_wsize_pos (r5DispShort H N) hs.rpos))
  refine ⟨hx', r6_f_lower hs.qpos hs.dpos he N, r6_f_upper hs.qpos hs.dpos he hf',
    Nat.le_ceil _, r6_height_cap_rel hH hx hp hs hf' he hd hu _, ?_, ?_, hf', hr⟩
  · intro e he' C hc
    have h := r6_second_length (e := e) _ hn hs.rpos hd (r5_centers_range hx' hc).2.2
    exact Nat.cast_le.mp (h.trans (r6_second_cap hH hx (r6_R2_rel hH hp hs) he' hd hu))
  · intro e he' ρ hρ σ hσ
    exact r6_level_cap_rel hH hx hp hs he' hρ hσ

theorem r6_box_qd_rel {H N Q D R : ℕ} (hH : 1 < (H : ℝ)) (hn : 0 < N)
    (hs : R4ScaleRel H N Q D R) :
    (Q : ℝ) * D * (r6BoxU H) ^ 9 ≤ (N : ℝ) := by
  let ν := r6Log H N
  have h₀ := zero_lt_one.trans hH
  have hn' : (H : ℝ) ^ ν = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  have hd : (D : ℝ) ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) := hs.dmax
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hs.qmax hd (Nat.cast_nonneg D) (by positivity))
    (by unfold r6BoxU; positivity : 0 ≤ r6BoxU H ^ 9)).trans ?_
  rw [r6_box_pow, ← Real.rpow_add h₀, ← Real.rpow_add h₀]
  refine (Real.rpow_le_rpow_of_exponent_le hH.le ?_).trans_eq hn'
  norm_num
  linarith

theorem r6_box_round_rel {H N Q D R : ℕ} (hH : 1 < (H : ℝ)) (hn : 0 < N)
    (hs : R4ScaleRel H N Q D R) :
    (H : ℝ) ≤ 64 * r6BoxU H ^ 11 * N * ((Q : ℝ) * D) * (R : ℝ) ^ 2 := by
  have h₀ := zero_lt_one.trans hH
  have hu : 0 < r6BoxU H := by unfold r6BoxU; positivity
  calc
    _ = r6BoxU H ^ 11 * (((H : ℝ) ^ (49999 / 100000 : ℝ)) ^ 2 * r6BoxU H ^ 9) := by
      rw [r6_box_pow, r6_box_pow, ← Real.rpow_mul_natCast h₀.le,
        ← Real.rpow_add h₀, ← Real.rpow_add h₀]
      norm_num
    _ ≤ r6BoxU H ^ 11 * ((8 * (Q : ℝ) * D * R) ^ 2 * r6BoxU H ^ 9) := by
      have := hs.lower.le
      gcongr
    _ = 64 * r6BoxU H ^ 11 * ((Q : ℝ) * D * r6BoxU H ^ 9) * ((Q : ℝ) * D) * (R : ℝ) ^ 2 := by ring
    _ ≤ _ := by have := r6_box_qd_rel hH hn hs; gcongr

theorem r6_box_NK_rel {P H M N Q D R : ℕ} {A₀ A : ℕ → ℝ} (hH : 1 < (H : ℝ))
    (hp : R4Physical H P M N A₀ A) (hs : R4ScaleRel H N Q D R) :
    (N : ℝ) ^ 2 * r5WSize (r5DispShort H N) R ≤ (H : ℝ) := by
  have h₀ := zero_lt_one.trans hH
  have hn : 0 < N := by have := hp.short; omega
  let ν := r6Log H N
  have hn' : (H : ℝ) ^ ν = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  by_cases h : Real.log N / Real.log H < 4399 / 10000
  · simp only [r5DispShort, decide_eq_true h, r5WSize, ite_true]
    refine (mul_le_mul_of_nonneg_left hs.rmax (sq_nonneg _)).trans ?_
    rw [← hn', ← Real.rpow_mul_natCast h₀.le, ← Real.rpow_add h₀]
    apply Real.rpow_le_self_of_one_le hH.le
    change ν * (2 : ℕ) + (14 / 25 - ν + 26 / 1000000) ≤ 1
    change ν < 4399 / 10000 at h
    norm_num
    linarith
  · simp only [r5DispShort, decide_eq_false h, r5WSize, Bool.false_eq_true, ite_false,
      Nat.cast_one, mul_one]
    exact_mod_cast (show N ^ 2 ≤ H from by rw [sq]; exact (Nat.mul_le_mul_right _ hp.order).trans hp.upper)

theorem r6_box_fb_rel {P H M N Q D R E : ℕ} {A₀ A : ℕ → ℝ} (hH : 1 < (H : ℝ))
    (hu : 1 ≤ r6BoxU H) (hmn : (H : ℝ) ≤ r6BoxU H * M * N)
    (hp : R4Physical H P M N A₀ A) (hs : R4ScaleRel H N Q D R)
    (he : 0 < E) (h₀ : Q * D * E ≤ N) :
    (H : ℝ) * r6DispF N Q D E * r6DispB M Q D R (r6BoxU H) * E ≤
      288 * (r6BoxU H) ^ 11 * (N : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hq := hs.qpos
  have hd := hs.dpos
  have hu₀ := zero_lt_one.trans_le hu
  refine r6_box_fb_core (zero_lt_one.trans hH) hu (by positivity) (by positivity)
    (by positivity) (by positivity) (Nat.cast_nonneg _) (r6_f_upper hq hd he h₀)
    ?_ hmn (r6_box_round_rel hH hn hs)
  refine (Nat.ceil_lt_add_one (by unfold r5LengthCap; positivity)).le.trans_eq ?_
  unfold r5LengthCap
  ring

section FitLemmas
variable {H M N P Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6AxisRel}
  [hh : R6Large H] {A₀ A : ℕ → ℝ} {Z : ℝ} {d : ℕ}

include hh in
theorem r6_fit_rel (hp : R4Physical H P M N A₀ A) (hs : R4ScaleRel H N Q D R)
    (hl : 4 * (Real.log H) ^ P ≤ (H : ℝ) ^ r6ι) :
    ∃ x : R6AxisRel, R6FitRel H M N Q D R (r5DispShort H N) x := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN := r6_log_eq (H := H) hn
  have hQ := r6_log_eq (H := H) hs.qpos
  have hD := r6_log_eq (H := H) hs.dpos
  have hR := r6_log_eq (H := H) hs.rpos
  have hq := r6_exp_le (hQ.le.trans hs.qmax)
  have hd := r6_exp_le (hD.le.trans hs.dmax)
  have hr := r6_exp_le (hR.le.trans hs.rmax)
  have hqr : r6Log H Q + r6Log H R ≤ 14 / 25 := by
    apply r6_exp_le (H := H)
    rw [Real.rpow_add r6_pos, hQ, hR]
    exact hs.qrmax
  have ht := (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 8) (by norm_num)).times
    (r6_up hs.qpos)).times (r6_up hs.dpos)).times (r6_up hs.rpos)
  have hhigh := r6_exp_le (hs.lower.le.trans ht.le)
  have hm : (H : ℝ) ^ (1 - r6Log H N - r6ι) ≤ M := by
    rw [Real.rpow_sub r6_pos, Real.rpow_sub r6_pos, Real.rpow_one, hN]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
    apply (div_le_iff₀ (by positivity : 0 < (N : ℝ))).mpr
    exact hp.lower.trans (by
      rw [show 4 * (M : ℝ) * N * (Real.log H) ^ P = M * (4 * (Real.log H) ^ P) * N by ring]
      gcongr)
  have hm' : R6Up H M (1 - r6Log H N) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_sub r6_pos, Real.rpow_one, hN, le_div_iff₀ (by positivity : 0 < (N : ℝ))]
    exact_mod_cast hp.upper
  by_cases ht' : Real.log N / Real.log H < 4399 / 10000
  · let y : R6AxisRel := ⟨r6Log H N, r6Log H Q, r6Log H D, r6Log H R, r6Log H R, 0, 0, 11 * r6η,
      hp.exponent, r6_log_nn hs.qpos, r6_log_nn hs.dpos, r6_log_nn hs.rpos, hq, hd, hr, hqr, hhigh,
      Or.inl ⟨ht', rfl, rfl, rfl, rfl⟩⟩
    refine ⟨y, hN, hQ, hD, hR, ?_, ?_, ?_, ?_, hm, hm'⟩
    · simpa [r5DispShort, ht', r5WSize, y] using hR
    · simp [r5DispShort, ht', r5WSize, y]
    · simp [r4ZeroE, ht', y]
    · simp only [r4ZeroE, ht', ↓reduceIte, y, Nat.cast_one, zero_add]
      exact r6_cst zero_le_one (by norm_num)
  · let y : R6AxisRel := ⟨r6Log H N, r6Log H Q, r6Log H D, r6Log H R, 0, r6Log H R, 4 * r6η, 0,
      hp.exponent, r6_log_nn hs.qpos, r6_log_nn hs.dpos, r6_log_nn hs.rpos, hq, hd, hr, hqr, hhigh,
      Or.inr ⟨le_of_not_gt ht', rfl, rfl, rfl, rfl⟩⟩
    refine ⟨y, hN, hQ, hD, hR, ?_, ?_, ?_, ?_, hm, hm'⟩
    · simp [r5DispShort, ht', r5WSize, y]
    · simpa [r5DispShort, ht', r5WSize, y] using hR
    · simp only [r4ZeroE, r4E, ht', ↓reduceIte, y, r6η]
      rw [show (4 : ℝ) * (1 / 1000000) = 4 / 1000000 by norm_num]
      exact Nat.le_ceil _
    · simp only [r4ZeroE, r4E, ht', ↓reduceIte, y, r6η]
      rw [show (4 : ℝ) * (1 / 1000000) = 4 / 1000000 by norm_num]
      exact ((r6_exact H (4 / 1000000)).plus (r6_unit H) le_rfl (by norm_num)).of_le
        (by positivity) (Nat.ceil_lt_add_one (by positivity)).le

theorem r6_fit_rel_e (h : R6FitRel H M N Q D R s x) (he : e ∈ r4Aux H N) :
    (H : ℝ) ^ x.a ≤ e ∧ R6Up H e (x.a + 2 * r6ι) := by
  have ha := r4_zero_aux_mem he
  refine ⟨h.e.trans (Nat.cast_le.mpr ha.1), ?_⟩
  have ht := (r6_cst (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).times h.e'
  exact (ht.of_le (Nat.cast_nonneg e) (by exact_mod_cast ha.2)).raise (by linarith)

theorem r6_fit_rel_F (h : R6FitRel H M N Q D R s x) (hg : R6DispRanges H M N Q D R ((H : ℝ) ^ r6η)) :
    R6Up H (r6DispF N Q D (r4ZeroE H N)) x.f := by
  have hc := (r6_cst (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)).times (r6_from_eq h.n)
  have hv := hc.over (r6_lower_mul (r6_lower_mul h.q.le h.d.le) h.e)
  exact (hv.of_le (by positivity) hg.f_upper).raise (by unfold R6AxisRel.f r6ι; linarith)

theorem r6_fit_rel_B (h : R6FitRel H M N Q D R s x) :
    R6Up H (r6DispB M Q D R ((H : ℝ) ^ r6η)) x.b := by
  have hc := (r6_cst (by norm_num : (0 : ℝ) ≤ 32) (by norm_num)).times (r6_from_eq h.q)
  have hv := (r6_exact H r6η).times
    ((((hc.times (r6_from_eq h.d)).times (r6_from_eq h.r)).times (r6_from_eq h.r)).over h.ml)
  have h' := hv.plus (r6_unit H) (c := x.b - r6ι)
    (by unfold R6AxisRel.b; linarith [x.u0, r6_ιpos]) (by linarith [x.b0])
  exact (h'.of_le (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hv.nn).le).raise (by linarith)

theorem r17_fit_rel_double (h : R6FitRel H M N Q D R s x) :
    R6Up H ((2 * r6DispB M Q D R ((H : ℝ) ^ r6η) : ℕ) : ℝ) x.b := by
  have hc := (r6_cst (by norm_num : (0 : ℝ) ≤ 32) (by norm_num)).times (r6_from_eq h.q)
  have hv := (r6_exact H r6η).times
    ((((hc.times (r6_from_eq h.d)).times (r6_from_eq h.r)).times (r6_from_eq h.r)).over h.ml)
  have h' := hv.plus (r6_unit H) (c := x.b - 2 * r6ι)
    (by unfold R6AxisRel.b; linarith [x.u0, r6_ιpos]) (by linarith [x.b_lower])
  have h₂ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact (h₂.times (h'.of_le (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hv.nn).le)).raise (by linarith)

theorem r17_second_unit_rel (_h : R6FitRel H M N Q D R s x) (hb : R6Up H B x.b) : B ≤ H := by
  have hx : x.b ≤ 1 := by linarith [x.b2, x.wt, x.r2, x.w0]
  have hu := (hb.raise hx).le
  rw [Real.rpow_one] at hu
  exact Nat.cast_le.mp hu

theorem r6_fit_rel_M' (h : R6FitRel H M N Q D R s x)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3 * (N * r5WSize s R)) :
    R6Up H (r6DispM N e C (r5WSize (!s) R) ((H : ℝ) ^ r6η)) x.y := by
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  have h₀ := (r6_cst (by norm_num : (0 : ℝ) ≤ 24) (by norm_num)).times (r6_exact H r6η)
  have hv := ((h₀.times (r6_fit_rel_e h he).2).times (r6_from_eq h.r)).times (r6_from_eq h.t)
  exact (hv.of_le (Nat.cast_nonneg _) (r6_secondary_sharp s hn
    (Real.rpow_pos_of_pos r6_pos _) hc)).raise (by unfold R6AxisRel.y r6ι; linarith)

theorem r6_fit_rel_C (h : R6FitRel H M N Q D R s x) (hc : C ≤ 3 * (N * r5WSize s R)) :
    R6Up H C (x.n + x.w + r6ι) := by
  have hv := (r6_cst (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)).times
    ((r6_from_eq h.n).times (r6_from_eq h.w))
  exact (hv.of_le (Nat.cast_nonneg _) (by exact_mod_cast hc)).raise (by linarith)

theorem r16_fit_rel_box (h : R6FitRel H M N Q D R s x) (hc : C ≤ 3 * (N * r5WSize s R)) :
    R6Up H (r16BoxL H R C) x.quarter := by
  have hR : (H : ℝ) ^ (x.r * 2) ≤ (R : ℝ) ^ 2 := by
    rw [mul_two, Real.rpow_add r6_pos, h.r, sq]
  have hv := (r6_exact H (1 / 10000)).times
    ((((r6_fit_rel_C h hc).power 2).over hR).realPower (by norm_num : (0 : ℝ) ≤ 1 / 4))
  exact hv.raise (by unfold R6AxisRel.quarter r6ι; norm_num; linarith)

theorem r6_real_height_rel (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hr : R6Up H R x.r) (ht : R6Up H T x.t) (hw : R6Up H K x.w) :
    R6Up H (r3Height B F R T K) 8 := by
  have h₁ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num))).times (hr.power 2)
  have h₂ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num))).times (ht.power 2)
  have h₃ := ((((((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num))).times hf).times hb).times hw).times h₂)
  have ht' : x.t ≤ 1 / 4 := by linarith [x.r2, x.w0, x.wt]
  have h₄ := h₁.plus h₂ (c := 2) (by norm_num [r6ι]; linarith [x.r2]) (by norm_num [r6ι]; linarith)
  have h₅ := h₄.plus h₃ (c := 7) (by norm_num [r6ι])
    (by norm_num [r6ι]; linarith [x.r2, x.b2, x.f2, x.wt, x.t0])
  unfold r3Height
  push_cast
  exact h₅.raise (by norm_num [r6ι])

theorem r6_energy_rel (hl : R6Slow H k J) (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hr : (H : ℝ) ^ x.r = R) (ht : (H : ℝ) ^ x.t = T) (hw : R6Up H K x.w) :
    R6Up H (Real.sqrt (r3Energy B F R T K)) (x.f / 2 + x.b + x.r + x.t + 15 * r6ι) := by
  have hR := r6_from_eq hr
  have hT := r6_from_eq ht
  have hX := hl.tau _ ((r6_real_height_rel hf hb hR hT hw).raise (by norm_num))
  have h₁ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hR
  have h₂ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hT
  have h₃ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hb
  have hr' : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq hr)
  have ht' : 0 < T := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq ht)
  have h₄ := r6_log_factor (X := 2 * R) hl (by positivity)
    (by push_cast; exact h₁.raise (by unfold r6ι; linarith [x.r2]))
  have h₅ := r6_log_factor (X := 2 * T) hl (by positivity)
    (by push_cast; exact h₂.raise (by unfold r6ι; linarith [x.r2, x.w0, x.wt]))
  have h₆ := (h₁.power 2).times (h₂.power 2)
  have h₇ := ((h₃.over (r6_lower_mul hr.le ht.le)).times
    ((h₁.power 2).times h₄)).times ((h₂.power 2).times h₅)
  have h₈ := h₆.plus h₇ (c := 2 * x.r + 2 * x.t + 9 * r6ι)
    (by norm_num; linarith [r6_ιpos]) (by norm_num; linarith [x.b2])
  have h₉ := ((hX.power 4).times ((hf.times (h₃.power 2)).times h₈)).root
  exact h₉.raise (by norm_num; linarith [r6_ιpos])

theorem r6_color_cost_rel (hk : H = 2 ^ k) (hl : R6Slow H k J) (h : R6FitRel H M N Q D R s x)
    (e : ℕ) : R6Up H (r5ColorCost s H R e) (4 * r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hτ := hl.tau (4 * R * r5WSize (!s) R)
    (by push_cast; exact ((((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num))).times hR).times hT).raise (by unfold r6ι; linarith [x.r2, x.wt, x.w0]))
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have hr' : R ≤ H := Nat.cast_le.mp (by
    simpa only [Real.rpow_one] using (hR.raise (b := 1) (by linarith [x.r2])).le)
  have hp : (r5PhysP s H R e).card ≤ 2 ^ (2 * k) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, mul_comm 2 k, pow_mul, ← hk, sq]
    exact Nat.mul_le_mul ((r6_W_card true H R hr).trans hr') ((r6_W_card (!s) H R hr).trans hr')
  have hi := Nat.log_mono_right (b := 2) hp
  rw [Nat.log_pow (by decide)] at hi
  have hi' := hl.index.of_le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (r5PhysP s H R e).card + 1))
    (by exact_mod_cast Nat.add_le_add_right hi 1)
  unfold r5ColorCost
  rw [Nat.cast_mul]
  exact ((hτ.times hi').power 2).raise (by norm_num; linarith)

theorem r6_disp_uv_rel (hl : R6Slow H k J) (h : R6FitRel H M N Q D R s x) :
    R6Up H ((r5DispU H N) ^ 2 * (r5DispV J D R) ^ 2) (24 * r6ι) := by
  have hn := hl.tau (2 * N) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.n)).raise (by unfold r6ι; linarith [x.nr.2]))
  have hd := hl.tauJ (2 * D) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.d)).raise (by have := x.d1; unfold r6η at this; unfold r6ι; linarith))
  have hr := hl.tauJ (2 * R) (by push_cast; exact (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.r)).raise (by unfold r6ι; linarith [x.r2]))
  have hu := (r6_unit H).plus ((hl.log.times hn).power 4)
    (by norm_num; linarith [r6_ιpos]) le_rfl
  have hv := (r6_unit H).plus (hd.times hr) (by linarith [r6_ιpos]) le_rfl
  exact ((hu.power 2).times (hv.power 2)).raise (by norm_num; linarith)

set_option maxHeartbeats 1000000 in
theorem r6_cost_cs_rel (hl : R6Slow H k J) (h : R6FitRel H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (x.z - 1591 * r6ι)) :
    R6Up H (r5CSCost (4 * N * r5WSize s R) d M ((R : ℝ) * r5WSize (!s) R) ((Q : ℝ) * r5WSize s R)
      ((H : ℝ) / ((M : ℝ) * N)) Z (Icc 1 F) (r4Band Q) (Ioc N (2 * N)) (r5W s H R))
      (x.v - x.d - x.a - 780 * r6ι) := by
  have hN := r6_from_eq h.n
  have hW := r6_from_eq h.w
  have hτ := hl.tau (4 * N * r5WSize s R)
    (by push_cast; exact ((((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num))).times hN).times hW).raise (by unfold r6ι; linarith [x.nr.2, x.wt, x.t0, x.r2]))
  have h₁ := hf.of_le (Nat.cast_nonneg (Icc 1 F).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega))
  have h₂ := (r6_from_eq h.q).of_le (Nat.cast_nonneg (r4Band Q).card)
    (Nat.cast_le.mpr (r6_band_card Q))
  have h₃ := hN.of_le (Nat.cast_nonneg (Ioc N (2 * N)).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Ioc]; omega))
  have h₄ := hW.of_le (Nat.cast_nonneg (r5W s H R).card)
    (Nat.cast_le.mpr (r6_slot_card s H R))
  have h₅ := ((((h₁.times h₂).times h₃).times h₄).times (hτ.times hz)).root
  have hD : (H : ℝ) ^ x.d ≤ d :=
    h.d.le.trans (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have h₆ := h.mu.over (r6_lower_mul hD (r6_lower_mul h.r.le h.t.le))
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b := r6ι) (by linarith)
  have h₇ := (r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 5) (by norm_num)).plus
    (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hY) (by linarith [r6_ιpos]) le_rfl
  have h₈ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times (h₇.over (r6_lower_mul h.q.le h.w.le))
  exact ((h₆.times h₈).times h₅).raise (by
    unfold R6AxisRel.v R6AxisRel.f R6AxisRel.z
    linarith only [x.wt, r6_ιpos])

theorem r6_cost_phys_rel (hl : R6Slow H k J) (h : R6FitRel H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (x.z - 1591 * r6ι)) :
    R6Up H (2 * r6PhysCost s H M N Q R d F (r5DispU H N) (r5DispV J D R)
      (1 / (H : ℝ) ^ 2) Z) (x.v - x.d - x.a - 750 * r6ι) := by
  have h₁ := r6_cost_cs_rel hl h hf hd hz
  have h₂ : R6Up H (1 / (H : ℝ) ^ 2) (0 - 2) :=
    (r6_unit H).over (by norm_num : (H : ℝ) ^ (2 : ℝ) ≤ (H : ℝ) ^ 2)
  have h₃ := h₁.plus h₂ le_rfl (by unfold r6ι; linarith [x.v0])
  exact (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times ((r6_disp_uv_rel hl h).times h₃)).raise
    (by linarith only [r6_ιpos])

theorem r6_cost_pay_rel (h : R6FitRel H M N Q D R s x) {a : ℕ}
    (ha : (Real.log H) ^ a ≤ (H : ℝ) ^ r6ι) : (H : ℝ) ^ (x.v - 740 * r6ι) ≤ r4V0 H M N Q D a := by
  have hQ := r6_from_eq h.q
  have hD := r6_from_eq h.d
  have hL : R6Up H ((Real.log H) ^ a) r6ι := ⟨pow_nonneg (Real.log_pos hh.large).le _, ha⟩
  have hv := (r6_exact H (x.v - 740 * r6ι)).times ((hQ.times hD).times hL)
  have hN := r6_lower_mul h.n.le h.n.le
  have hQ' := (Real.rpow_pos_of_pos r6_pos _).trans_eq h.q
  have hD' := (Real.rpow_pos_of_pos r6_pos _).trans_eq h.d
  have hL' := Real.log_pos hh.large
  unfold r4V0
  apply (le_div_iff₀ (by positivity : 0 < (Q : ℝ) * D * (Real.log H) ^ a)).mpr
  rw [sq]
  exact hv.le.trans ((r6_mono (by unfold R6AxisRel.v; linarith only [r6_ιpos])).trans
    (r6_lower_mul h.ml hN))

end FitLemmas

end
end Goldbach.Dyadic2k.HighModulus.RemFreq
end
