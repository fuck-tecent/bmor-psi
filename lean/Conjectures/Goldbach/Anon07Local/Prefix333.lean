import Conjectures.Goldbach.Anon07Local.Prefix333Transfer
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform
namespace Sq333

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted the two-coordinate pushforward from Joint2DDyadicHelpers.lean
-- to primes not dividing the shift and the interval [1,X].
private theorem scalesPrefix :
    ∀ᶠ X : ℕ in atTop, 1 < (X:ℝ) ∧ 16 ≤ v X ∧ v X ≤ log X / 8 ∧ 2 ≤ cut X := by
  have hu : Tendsto U atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hv : Tendsto v atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/64 by norm_num)).comp hu
  filter_upwards [eventually_ge_atTop 2,hu.eventually (eventually_ge_atTop 1),
    hv.eventually (eventually_ge_atTop 16)] with X hx hU hvX
  have h1 : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have h2 : (v X)^2 ≤ log X := calc
    _ = U X ^ ((1:ℝ)/64 * 2) := by
      unfold v
      rw [Real.rpow_mul (by linarith : 0 ≤ U X),Real.rpow_two]
    _ ≤ U X ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hU (by norm_num)
    _ ≤ log X := by rw [Real.rpow_one]; exact Real.log_le_self (Real.log_pos h1).le
  refine ⟨h1,hvX,by nlinarith only [h2,hvX,sq_nonneg (v X-16)],?_⟩
  unfold cut
  apply Nat.le_floor
  rw [Real.rpow_def_of_pos (zero_lt_one.trans h1)]
  have hp : 0 < v X := by linarith
  have hmul : 1 ≤ log X * (1 / v X ^ 2) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (sq_pos_of_pos hp),one_mul]
    exact h2
  push_cast
  exact le_trans (by linarith only [hmul]) (Real.add_one_le_exp _)

private theorem prefixCoords {z n h : ℕ} (hn : 0 < n) :
    let T := shiftedPrimes z 1 h
    let x := shiftedSmoothState z 1 h (shiftedSmoothPair z 1 h n)
    ((∑ p : T, (pairCoord .total (-(x p)).toNat : ℤ)),
      (∑ p : T, (pairCoord .total (x p).toNat : ℤ))) =
    ((primeBandCount .total T n:ℤ),(primeBandCount .total T (n+h):ℤ)) := by
  intro T x
  have hcoord (p : T) : (-(x p)).toNat = n.factorization p ∧
      (x p).toNat = (n+h).factorization p := by
    have hnd : ¬ (p:ℕ) ∣ h := by simpa using (mem_filter.mp p.2).2
    have hst : x p = ((n+h).factorization p : ℤ) - (n.factorization p : ℤ) := by
      change ((smoothPartOn T (n+h)).factorization p : ℤ) - (smoothPartOn T n).factorization p = _
      rw [smoothPartOn_factorization (by omega : n+h ≠ 0),
        smoothPartOn_factorization hn.ne',ite_eq_left p.2,ite_eq_left p.2]
    have hzero : n.factorization p = 0 ∨ (n+h).factorization p = 0 := by
      by_cases hpn : (p:ℕ) ∣ n
      · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd fun ha =>
          hnd ((Nat.dvd_add_iff_right hpn).mpr ha))
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hpn)
    rw [hst]
    rcases hzero with h0 | h0 <;> rw [h0] <;> constructor <;> omega
  apply Prod.ext
  · dsimp only
    rw [primeBandCount, Nat.cast_sum, ← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun p _ => by rw [(hcoord p).1]; rfl
  · dsimp only
    rw [primeBandCount, Nat.cast_sum, ← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun p _ => by rw [(hcoord p).2]; rfl

theorem transfer :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h ≤ X →
    ∀ (G : ℤ × ℤ → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖G x‖ ≤ B) →
    ‖(∑ n ∈ Icc 1 X, G (subval X h n, subval X h (n+h))) -
      (X : ℂ) * ∫ x, G x ∂primeModel2D .total .total (band X h)‖ ≤ B * K * X * exp (-c * v X) := by
  obtain ⟨K,hK,c,hc,ht⟩ := Pre.prefix_test proved_fundamental_sieve_input
    proved_smooth_number_tail_input
  refine ⟨K,c,hK,hc,?_⟩
  filter_upwards [scalesPrefix] with X hx
  obtain ⟨hX,hv,hvl,hz⟩ := hx
  intro h hh hhX G B hB hG
  let T := shiftedPrimes (cut X) 1 h
  let φ (x : T → ℤ) : ℤ × ℤ :=
    (∑ p : T, (pairCoord .total (-x p).toNat : ℤ),
     ∑ p : T, (pairCoord .total (x p).toNat : ℤ))
  have hband : band X h = T := by simp [band,T,shiftedPrimes]
  have hI : (Icc 1 X).filter (fun n : ℕ => Int.ModEq ((1:ℕ):ℤ) n 0) = Icc 1 X :=
    filter_true_of_mem (fun _ _ => Int.modEq_one)
  have hbound := ht (M := 1) (b := 0) hX hv hvl hz (Nat.floor_le (by positivity))
    le_rfl (by rw [Nat.cast_one]; exact Real.one_le_rpow hX.le (by norm_num))
    hh hhX (fun x => G (φ x)) hB (fun _ => hG _)
  have hpush : (∫ x, G (φ x) ∂independentJumpLaw .total (fun p : T => (p : ℕ))) =
      ∫ y, G y ∂primeModel2D .total .total T := by
    unfold primeModel2D
    rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have heq : (∑ n ∈ Icc 1 X, G (subval X h n,subval X h (n+h))) =
      ∑ n ∈ Icc 1 X, G (φ (shiftedSmoothState (cut X) 1 h (shiftedSmoothPair (cut X) 1 h n))) := by
    refine sum_congr rfl fun n hn => ?_
    unfold subval
    rw [hband]
    exact congrArg G (prefixCoords (z := cut X) (h := h) (mem_Icc.mp hn).1).symm
  rw [heq,hband,← hpush]
  dsimp only at hbound
  rw [hI,Nat.cast_one,div_one] at hbound
  exact hbound
end Sq333
end
