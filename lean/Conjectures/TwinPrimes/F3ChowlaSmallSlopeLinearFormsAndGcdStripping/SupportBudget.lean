import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportAxisShort
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProduct

/- AxisScale -/
namespace Chowla02

/-- Convert a fixed real lower bound on the axis length into uniform
integer budgets for the number of blocks and the moment order. -/
theorem axisScale {η : ℝ} (hη : 0 < η) :
    ∃ (K l n₀ : ℕ), 0 < K ∧ 0 < l ∧ ∀ {n d e r : ℕ}, n₀ ≤ n → Window n d e r →
      η * n / 2000 ≤ (r : ℝ) → 100 ≤ r ∧ 200*n ≤ r*r ∧ 2*n+2*r ≤ K*(r/2) ∧
      2*Window.m n d e r ≤ l*(r/10) ∧ 2*n+2*r ≤ l*(r/10) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2000 / η)
  have hk₀ : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  refine ⟨(2*k+2)*3, (2*k+2)*11, k*(200*k), by positivity, by positivity, ?_⟩
  intro n d e r hn H hr
  have hnr : n ≤ k*r := by
    have h₁ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2000)).mp hr
    have h₂ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hk).le (Nat.cast_nonneg r)
    have h : (n : ℝ) ≤ (k : ℝ)*r := by
      apply (mul_le_mul_iff_right₀ hη).mp
      linarith only [h₁,h₂]
    exact_mod_cast h
  have hrk : 200*k ≤ r := Nat.le_of_mul_le_mul_left (hn.trans hnr) hk₀
  have hr₀ : 100 ≤ r := by omega
  have hsq : 200*n ≤ r*r := by
    refine (Nat.mul_le_mul_left 200 hnr).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right r hrk
  have hbase : 2*n+2*r ≤ (2*k+2)*r := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hK : 2*n+2*r ≤ (2*k+2)*3*(r/2) := by
    rw [Nat.mul_assoc]
    exact hbase.trans (Nat.mul_le_mul_left _ (by omega))
  have hl : 2*n+2*r ≤ (2*k+2)*11*(r/10) := by
    rw [Nat.mul_assoc]
    exact hbase.trans (Nat.mul_le_mul_left _ (by omega))
  have hm := H.rounding.2.2.2.2.1
  exact ⟨hr₀,hsq,hK,le_trans (by omega) hl,hl⟩

end Chowla02

/- AxisRate -/
namespace Chowla02

def axisRateDen (k l : ℕ) := 8*(4*l*l*2^(k+1))

theorem axisRateDen_pos (k l : ℕ) (hl : 0 < l) : 0 < axisRateDen k l := by
  unfold axisRateDen
  positivity

/-- The window leaves at least one quarter of the full degree for the
short sum, so two copies of the rounded saving fit into its exponent. -/
theorem axisRate (k l : ℕ) (hl : 0 < l) {n d e r : ℕ} (H : Window n d e r) :
    2*(n/axisRateDen k l) ≤ shortGain (Window.m n d e r) k l := by
  have hm : n ≤ 4 * Window.m n d e r := by
    have := H.budget
    unfold Window.m
    omega
  rw [shortGain, Nat.div_div_eq_div_mul]
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*l*l*2^(k+1))).mpr
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 4)).mp
  calc
    _ = n/axisRateDen k l * axisRateDen k l := by unfold axisRateDen; ring
    _ ≤ n := Nat.div_mul_le_self _ _
    _ ≤ _ := hm

/-- Replacing the integer quotient by the real exponent costs at most a
single factor of three, uniformly in the positive denominator. -/
theorem axisRate_real {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ((3:ℝ)^(n/q))⁻¹ ≤ 3*(3:ℝ)^(-((q:ℝ)⁻¹ * n)) := by
  have hn : n < (n/q + 1)*q :=
    (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (n/q))
  have he : (q:ℝ)⁻¹ * n ≤ ((n/q : ℕ) : ℝ) + 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr
    exact_mod_cast hn.le
  calc
    _ = (3:ℝ)^(-((n/q : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), Real.rpow_natCast]
    _ ≤ (3:ℝ)^(1 + -((q:ℝ)⁻¹ * n)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 3), Real.rpow_one]

end Chowla02

/- AxisEnergy -/
namespace Chowla02

/-- After clearing the common denominator, each part of the spectrum
uses at most one third of the squared target. -/
theorem axisEnergy {n r t v u i : ℕ} {A α : ℝ}
    (hr : 0 < r) (ht1 : 12*t+4+2*u+4*v+4 ≤ r) (ht2 : 2*u+2*v+2 ≤ t)
    (hi : i ≤ 3^r) (hn : 2*n/r ≤ 3^v) (ha : 0 ≤ A) (hal : 0 ≤ α)
    (hA : A*3^r ≤ 3^v) (hα : α*3^r ≤ 3^v) :
    (3:ℝ)^(12*t+4)*(α+((2*n/r:ℕ):ℝ)*A)^2 +
      (3:ℝ)^(r-t)*((i:ℝ)*A^2) ≤ (((3:ℝ)^u)⁻¹)^2 := by
  have hi' : (i:ℝ) ≤ 3^r := by exact_mod_cast hi
  have hn' : ((2*n/r:ℕ):ℝ) ≤ 3^v := by exact_mod_cast hn
  let B := α + ((2*n/r:ℕ):ℝ)*A
  have hb : 0 ≤ B := by unfold B; positivity
  have hB : B*3^r ≤ 3^(v+v+1) := by
    unfold B
    rw [add_mul, mul_assoc, pow_succ, pow_add]
    refine (add_le_add hα (mul_le_mul hn' hA (by positivity) (by positivity))).trans ?_
    have h₁ : (3:ℝ)^v ≤ 3^v * 3^v :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    linarith only [h₁, sq_nonneg ((3:ℝ)^v)]
  have hlow : (3:ℝ)^(12*t+4)*B^2 * (3^u)^2 * (3^r)^2 * 3 ≤ (3^r)^2 := by
    calc
      _ = (3:ℝ)^(12*t+4)*(B*3^r)^2 * (3^u)^2 * 3 := by ring
      _ ≤ (3:ℝ)^(12*t+4)*(3^(v+v+1))^2 * (3^u)^2 * 3 := by
        gcongr
      _ ≤ _ := by
        simp only [← pow_mul, ← pow_add, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hhigh : (3:ℝ)^(r-t)*((i:ℝ)*A^2) * (3^u)^2 * (3^r)^2 * 3 ≤ (3^r)^2 := by
    calc
      _ = (3:ℝ)^(r-t)*(i:ℝ)*(A*3^r)^2*(3^u)^2*3 := by ring
      _ ≤ (3:ℝ)^(r-t)*3^r*(3^v)^2*(3^u)^2*3 := by
        gcongr
      _ ≤ _ := by
        simp only [← pow_mul, ← pow_add, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  change (3:ℝ)^(12*t+4)*B^2 + 3^(r-t)*((i:ℝ)*A^2) ≤ (((3:ℝ)^u)⁻¹)^2
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < (3^r)^2)).mp
  linarith only [hlow, hhigh, sq_nonneg ((3:ℝ)^r)]

end Chowla02

/- AxisNumeric -/
namespace Chowla02
open Finset Polynomial

def mainDen (k l : ℕ) := 2*axisRateDen k l + 10000*k + 1

theorem mainDen_pos (k l : ℕ) : 0 < mainDen k l := by unfold mainDen; omega

variable {k l n d e r u : ℕ}

theorem mainGain (H : Window n d e r) (hk : 2*n+2*r ≤ k*(r/2)) (hl : 0 < l)
    (hu : u = n/mainDen k l) :
    3*u ≤ shortGain (Window.m n d e r) k l ∧ 10000*u ≤ r := by
  have hu' : u*mainDen k l ≤ n := by rw [hu]; exact Nat.div_mul_le_self _ _
  constructor
  · have hi : 2*u ≤ n/axisRateDen k l := by
      apply (Nat.le_div_iff_mul_le (axisRateDen_pos k l hl)).mpr
      rw [show 2*u*axisRateDen k l = u*(2*axisRateDen k l) by ring]
      exact (Nat.mul_le_mul_left u (show 2*axisRateDen k l ≤ mainDen k l by
        unfold mainDen; omega)).trans hu'
    have := axisRate k l hl H
    omega
  · have hr := H.pos
    have hk' : 0 < k := by
      by_contra! hh
      have h : k = 0 := by omega
      rw [h,zero_mul] at hk
      omega
    apply (Nat.mul_le_mul_right_iff hk').mp
    calc
      _ = u*(10000*k) := by ring
      _ ≤ n := (Nat.mul_le_mul_left u (show 10000*k ≤ mainDen k l by
        unfold mainDen; omega)).trans hu'
      _ ≤ k*(r/2) := by omega
      _ ≤ k*r := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = r*k := Nat.mul_comm _ _

theorem shortToEnergy {A : ℝ} {i m : ℕ}
    (hi : i ≤ 3^r) (h₁ : 3*u ≤ shortGain m k l)
    (ha : 0 ≤ A) (ha' : A*3^r ≤ 3^u)
    (hc : shortCostConst k l + k ≤ 3^u) :
    (i:ℝ)*A*(shortCostConst k l+k) ≤ ((3:ℝ)^u)⁻¹ * 3^shortGain m k l := by
  have hi' : (i:ℝ) ≤ 3^r := by exact_mod_cast hi
  have hcost : 0 ≤ shortCostConst k l + k := by
    exact add_nonneg (shortCostConst_pos k l).le (Nat.cast_nonneg _)
  have hI : (i:ℝ)*A ≤ 3^u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hi' ha).trans ha'
  refine (mul_le_mul hI hc hcost (by positivity)).trans ?_
  rw [← pow_add, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 3^u)).mpr
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem mainCost (k l : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      k ≤ 3^(n/mainDen k l) ∧ shortCostConst k l + k ≤ 3^(n/mainDen k l) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (shortCostConst k l + k)
  refine ⟨(L+k)*mainDen k l, ?_⟩
  intro n hn
  have h := (Nat.le_div_iff_mul_le (mainDen_pos k l)).mpr hn
  have h₁ := h.trans (Nat.lt_pow_self (by decide : 1 < 3)).le
  exact ⟨by omega,hL.le.trans (by exact_mod_cast (show L ≤ 3^(n/mainDen k l) by omega))⟩

end Chowla02

/- AxisChange -/
namespace Chowla02
open Finset

variable {N : ℕ} {S : Finset R3} {mu : R3 → ℤ} {M L a b : R3}
    {ψ : R3 → ℂ} {ε : ℝ}

/-- Exchanging the two affine forms also exchanges the two Wronskian inputs
to the weight. The same axes and the same shift box still work. -/
theorem AxisEstimate.swap (H : AxisEstimate N S mu M L a b ψ ε) :
    AxisEstimate N S mu L M b a ψ ε := by
  obtain ⟨I,B,ρ,hB,hd,he,hs⟩ := H
  refine ⟨I,B,fun p y z => ρ p z y,hB,hd,he,?_⟩
  have hw (p x : R3) :
      shortSum mu L M b a ψ B p x = shortSum mu M L a b ψ B p x := by
    unfold shortSum
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp_rw [hw]
  exact hs

theorem AxisEstimate.mono (H : AxisEstimate N S mu M L a b ψ ε)
    {δ : ℝ} (he : 0 ≤ ε) (h : ε ≤ δ) : AxisEstimate N S mu M L a b ψ δ := by
  obtain ⟨I,B,ρ,hB,hd,hcover,hs⟩ := H
  refine ⟨I,B,ρ,hB,hd,hcover.trans ?_,hs.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he h 2) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem Window.swap {n d e r : ℕ} (H : Window n d e r) : Window n e d r := by
  refine ⟨H.pos,?_⟩
  rw [Nat.add_comm e d, min_comm e d]
  exact H.budget

end Chowla02

/- Local source credit: Chowla02, Task02Budget.lean. The proof text is included here. -/
