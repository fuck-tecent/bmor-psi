import Conjectures.Goldbach.GmxRoughFifthMass.DirectedReal

/-!
Directed bounds for logarithms of positive integers. If `m ≤ n ≤ 2m`,
the variable `t = (n-m)/(n+m)` is in [0,1/3]. After summing r positive
odd terms for `2 atanh t`, the outward remainder is at most `3 t^(2r+1)`.
The number of terms for the mantissa is a parameter so that a large
table can use cheaper bounds while keeping full precision for log 2.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Directed
open Real Finset

namespace Log

structure State where
  power : Bounds
  total : Bounds

def steps (a b : ℕ) : ℕ → State
  | 0 => ⟨(Bounds.point Q).scale a b, .point 0⟩
  | r+1 =>
    let z := steps a b r
    ⟨z.power.scale (a*a) (b*b), z.total.add (z.power.scale 2 (2*r+1))⟩

theorem steps_spec (a : ℕ) {b : ℕ} (hb : 0 < b) (r : ℕ) :
    let t := (a : ℝ)/b
    (steps a b r).power.Encloses (t^(2*r+1)) ∧
    (steps a b r).total.Encloses (2 * ∑ i ∈ range r, t^(2*i+1) / (2*(i:ℝ)+1)) := by
  dsimp only
  induction r with
  | zero =>
    simp only [steps, Nat.zero_add, pow_one, range_zero, sum_empty, mul_zero]
    exact ⟨by simpa only [one_mul] using Bounds.encloses_one.scale a hb, Bounds.encloses_zero⟩
  | succ j ih =>
    have hp := ih.1.scale (a*a) (Nat.mul_pos hb hb)
    have ht := ih.1.scale 2 (Nat.succ_pos (2*j))
    have he : ((a : ℝ)/b)^(2*(j+1)+1) =
        ((a : ℝ)/b)^(2*j+1) * (((a*a : ℕ) : ℝ) / ((b*b : ℕ) : ℝ)) := by
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, pow_two, div_mul_div_comm,
        Nat.cast_mul, Nat.cast_mul]
    have ht' : ((a : ℝ)/b)^(2*j+1) * ((2:ℕ) / ((2*j+1 : ℕ) : ℝ)) =
        2 * (((a : ℝ)/b)^(2*j+1) / (2*(j:ℝ)+1)) := by
      push_cast
      ring
    rw [ht'] at ht
    rw [steps, he, sum_range_succ, mul_add]
    exact ⟨hp, ih.2.add ht⟩

def atanh2 (a b r : ℕ) : Bounds :=
  let z := steps a b r
  ⟨z.total.lo, z.total.hi + 3*z.power.hi⟩

theorem atanh_error {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/3) (r : ℕ) :
    let s := 2 * ∑ i ∈ range r, t^(2*i+1) / (2*(i:ℝ)+1)
    s ≤ log ((1+t)/(1-t)) ∧ log ((1+t)/(1-t)) ≤ s + 3*t^(2*r+1) := by
  have ht1 : t < 1 := by linarith
  have h := Real.sum_range_le_log_div ht ht1 r
  have h' := Real.log_div_le_sum_range_add ht ht1 r
  have h2 : 2/3 ≤ 1-t^2 := by nlinarith
  have h3 : t^(2*r+1)/(1-t^2) ≤ t^(2*r+1)/(2/3) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
  dsimp only
  constructor <;> linarith

theorem atanh2_spec {a b : ℕ} (hb : 0 < b) (ha : 3*a ≤ b) (r : ℕ) :
    let t := (a : ℝ)/b
    (atanh2 a b r).Encloses (log ((1+t)/(1-t))) := by
  have h : (a : ℝ)/b ≤ 1/3 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (by norm_num), one_mul, mul_comm]
    exact_mod_cast ha
  obtain ⟨hl,hu⟩ := atanh_error (by positivity) h r
  obtain ⟨hp,hs⟩ := steps_spec a hb r
  refine ⟨hs.1.trans hl, hu.trans ?_⟩
  simp only [atanh2, val_add, val_mul_left, Nat.cast_ofNat]
  exact add_le_add hs.2 (mul_le_mul_of_nonneg_left hp.2 (by norm_num))

theorem mantissa_spec {n m : ℕ} (hm : 0 < m) (hl : m ≤ n) (hu : n ≤ 2*m) (r : ℕ) :
    (atanh2 (n-m) (n+m) r).Encloses (log n - log m) := by
  have hn := hm.trans_le hl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := atanh2_spec (a := n-m) (b := n+m) (by omega) (by omega) r
  have he : (1 + ((n-m : ℕ) : ℝ) / ((n+m : ℕ) : ℝ)) /
      (1 - ((n-m : ℕ) : ℝ) / ((n+m : ℕ) : ℝ)) = n / (m : ℝ) := by
    rw [Nat.cast_sub hl, Nat.cast_add]
    have h0 : 0 < 1 - ((n : ℝ)-m)/(n+m) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    rw [div_eq_iff h0.ne']
    field_simp
    ring
  dsimp only at h
  rw [he, Real.log_div hn'.ne' hm'.ne'] at h
  exact h

def two : Bounds := atanh2 1 3 30

theorem two_spec : two.Encloses (log 2) := by
  have h := mantissa_spec (m := 1) (n := 2) (by decide) (by decide) (by decide) 30
  rw [Nat.cast_one, Real.log_one, sub_zero, Nat.cast_ofNat] at h
  exact h

/-- A checker may supply k explicitly if several entries share a binade. -/
def binary (n k r : ℕ) : Bounds :=
  let m := 2^k
  (two.times k).add (atanh2 (n-m) (n+m) r)

theorem binary_spec {n k : ℕ} (hl : 2^k ≤ n) (hu : n ≤ 2*2^k) (r : ℕ) :
    (binary n k r).Encloses (log n) := by
  have h := (two_spec.times k).add (mantissa_spec (Nat.two_pow_pos k) hl hu r)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, add_sub_cancel] at h
  exact h

end Log

def lnTerms (n r : ℕ) : Bounds := Log.binary n n.log2 r

/-- Full precision, with the same thirty terms for log 2 and the mantissa. -/
def ln (n : ℕ) : Bounds := lnTerms n 30

theorem lnTerms_enclosed {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (lnTerms n r).Encloses (log n) := by
  obtain ⟨h₁,h₂⟩ := (Nat.log2_eq_iff hn.ne').mp rfl
  rw [pow_succ'] at h₂
  exact Log.binary_spec h₁ h₂.le r

theorem log_enclosed {n : ℕ} (hn : 0 < n) :
    (ln n).Encloses (log n) := lnTerms_enclosed hn 30

theorem log_interval {n m : ℕ} {x : ℝ} (hn : 0 < n) (hl : n ≤ x) (hu : x ≤ m) :
    val (ln n).lo ≤ log x ∧ log x ≤ val (ln m).hi := by
  have hx := (Nat.cast_pos.mpr hn).trans_le hl
  have hm : 0 < m := Nat.cast_pos.mp (hx.trans_le hu)
  exact ⟨(log_enclosed hn).1.trans (Real.log_le_log (Nat.cast_pos.mpr hn) hl),
    (Real.log_le_log hx hu).trans (log_enclosed hm).2⟩

end Conjectures.Goldbach.GmxRoughFifthMass.Directed
