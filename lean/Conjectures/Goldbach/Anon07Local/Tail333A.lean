import Conjectures.Goldbach.Anon07Local.Base333
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform
namespace Sq333

/- Uses the prime count truncation and Mertens input of
OurGoldbachProofs/anon-manuscript (aeb26a667, Apache-2.0), as ported in
Ogp00Joint. The estimate below also removes the primes dividing h. -/

def omitted333 (X h : ℕ) := (cut X).primesLE.filter (· ∣ h)

theorem omitted333_sub (X : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    omitted333 X h ⊆ h.primeFactors := by
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
    (mem_filter.mp hp).2, by omega⟩

theorem omitted333_mass {X h : ℕ} (hh : 1 ≤ h) (hhX : h ≤ X) (hX : 1 < (X:ℝ)) :
    primeMass (omitted333 X h) ≤ primeMass (primesTo (log X)) + 1 / log 2 := by
  let S := omitted333 X h
  have hsub : S ⊆ h.primeFactors := omitted333_sub X hh
  have hpow : 2 ^ S.card ≤ X := by
    calc
      _ = ∏ _p ∈ S, 2 := by simp
      _ ≤ ∏ p ∈ S, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).two_le
      _ ≤ h := Nat.le_of_dvd hh ((prod_dvd_prod_of_subset _ _ id hsub).trans
        (Nat.prod_primeFactors_dvd h))
      _ ≤ X := hhX
  have hlog := Real.log_pos hX
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc : (S.card:ℝ) * log 2 ≤ log X := by
    rw [← show log ((2:ℝ)^S.card) = (S.card:ℝ) * log 2 from Real.log_pow ..]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  unfold primeMass
  change (∑ p ∈ S, (p:ℝ)⁻¹) ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun p : ℕ => (p:ℝ) ≤ log X)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)) ?_
  · intro p hp
    obtain ⟨hs,ht⟩ := mem_filter.mp hp
    exact mem_primesTo.mpr ⟨Nat.prime_of_mem_primeFactors (hsub hs),ht⟩
  · let T := S.filter (fun p : ℕ => ¬ (p:ℝ) ≤ log X)
    calc
      _ ≤ ∑ _p ∈ T, (log X)⁻¹ := sum_le_sum fun p hp =>
        inv_anti₀ hlog (le_of_not_ge (mem_filter.mp hp).2)
      _ = (T.card:ℝ) / log X := by rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ (S.card:ℝ) / log X :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) hlog.le
      _ ≤ 1 / log 2 := (div_le_div_iff₀ hlog h2).mpr (by simpa using hc)

private theorem val_factorial333 (p Y : ℕ) :
    ∑ n ∈ Icc 1 Y, n.factorization p = Y.factorial.factorization p := by
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_pos Y).ne', Finsupp.add_apply, add_comm]

private theorem val_mean333 {p : ℕ} (hp : p.Prime) (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, (n.factorization p : ℝ)) ≤ 2 * (Y:ℝ) * (p:ℝ)⁻¹ := by
  have h2 := hp.two_le
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast h2
  have hpp : 0 < (p:ℝ) := by linarith
  have hpm : 0 < (p:ℝ) - 1 := by linarith
  rw [← Nat.cast_sum, val_factorial333]
  refine (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp Y)).trans
    (Nat.cast_div_le.trans ?_)
  rw [Nat.cast_sub (by omega), Nat.cast_one, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hpm hpp).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) Y]

theorem val_loss333 {X h : ℕ} (hh : 1 ≤ h) (hz : 1 < cut X)
    (hcost : log (2*(X:ℝ)) / log (cut X) ≤ 4 * (v X)^2)
    (hS : primeMass (omitted333 X h) ≤ (v X)^2) :
    (∑ n ∈ Icc 1 (2*X), |(val n : ℝ) - (subval X h n : ℝ)|) ≤ 12 * X * (v X)^2 := by
  let S := omitted333 X h
  let T := Icc 1 (2*X)
  have hsub : S ⊆ h.primeFactors := omitted333_sub X hh
  have hsum (n : ℕ) :
      primeBandCount .total (cut X).primesLE n =
        (∑ p ∈ S, n.factorization p) + primeBandCount .total (band X h) n := by
    exact (sum_filter_add_sum_filter_not (cut X).primesLE (fun p => p ∣ h)
      (fun p => n.factorization p)).symm
  have hper (n : ℕ) (hn : n ∈ T) :
      |(val n:ℝ) - (subval X h n:ℝ)| ≤ 4 * (v X)^2 + ∑ p ∈ S, (n.factorization p:ℝ) := by
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    have ha := modeCount_truncation hn1 hz .total
    change primeBandCount .total (cut X).primesLE n ≤ primeCountVal .total n ∧
      (primeCountVal .total n:ℝ) - primeBandCount .total (cut X).primesLE n ≤
        log n / log (cut X) at ha
    have hb := Nat.cast_le (α := ℝ) |>.mpr ha.1
    have hc := ha.2.trans ((div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hn1) (show (n:ℝ) ≤ 2*(X:ℝ) by exact_mod_cast hn2))
      (Real.log_pos (by exact_mod_cast hz : 1 < (cut X:ℝ))).le).trans hcost)
    rw [hsum, Nat.cast_add, Nat.cast_sum] at hb hc
    simp only [val, subval, Int.cast_natCast]
    have hd : 0 ≤ ∑ p ∈ S, (n.factorization p:ℝ) := sum_nonneg fun _ _ => by positivity
    exact (abs_le.mpr ⟨by linarith [sq_nonneg (v X)], by linarith⟩)
  refine (sum_le_sum hper).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  have ht : (T.card:ℝ) = 2 * (X:ℝ) := by simp [T]
  rw [ht]
  have ha : (∑ p ∈ S, ∑ n ∈ T, (n.factorization p:ℝ)) ≤
      2 * ((2*X:ℕ):ℝ) * primeMass S := by
    rw [primeMass, mul_sum]
    exact sum_le_sum fun p hp => val_mean333 (Nat.prime_of_mem_primeFactors (hsub hp)) _
  refine (add_le_add le_rfl (ha.trans
    (mul_le_mul_of_nonneg_left hS (by positivity)))).trans_eq ?_
  push_cast
  ring

end Sq333
end
