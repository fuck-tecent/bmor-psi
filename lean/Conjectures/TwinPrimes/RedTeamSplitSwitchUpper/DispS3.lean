import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPoisson

open Finset BigOperators SwitchSqrt
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- A pair of switched progression conditions with the smooth weight in the long variable. -/
def jointCount (N M : ℕ) (q r s i j : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 N).filter (fun m : ℕ =>
    (m*i) ≡ 2 [MOD q*r] ∧ (m*j) ≡ 2 [MOD q*s]), bumpC ((m : ℝ)/M)

lemma coprime_left_of_mul_modEq_two {m n q : ℕ} (hq : 0 < q) (hodd : Odd q)
    (h : m*n ≡ 2 [MOD q]) : Nat.Coprime m q := by
  let : NeZero q := ⟨hq.ne'⟩
  have h₂ : IsUnit ((2 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_left.mpr hodd)
  have he : ((m*n : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul] at he
  exact (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left (he.symm ▸ h₂))

lemma short_congruence_of_joint {m q r s i j : ℕ} (hq : 0 < q) (hqodd : Odd q)
    (h₁ : m*i ≡ 2 [MOD q*r]) (h₂ : m*j ≡ 2 [MOD q*s]) : i ≡ j [MOD q] := by
  have h₁q := h₁.of_dvd (dvd_mul_right q r)
  have h₂q := h₂.of_dvd (dvd_mul_right q s)
  exact Nat.ModEq.cancel_left_of_coprime (coprime_left_of_mul_modEq_two hq hqodd h₁q).symm.gcd_eq_one
    (h₁q.trans h₂q.symm)

lemma jointCount_eq_zero_of_ne {N M q r s i j : ℕ} (hq : 0 < q) (hqodd : Odd q)
    (hij : ¬ i ≡ j [MOD q]) : jointCount N M q r s i j = 0 := by
  unfold jointCount
  rw [show (Icc 1 N).filter (fun m : ℕ => (m*i) ≡ 2 [MOD q*r] ∧ (m*j) ≡ 2 [MOD q*s]) = ∅ by
    apply Finset.filter_eq_empty_iff.mpr
    intro m _ hm
    exact hij (short_congruence_of_joint hq hqodd hm.1 hm.2), Finset.sum_empty]

lemma countRow_indicator (I : Finset ℕ) (d m : ℕ) :
    countRow I d m = ∑ n ∈ I, if m*n ≡ 2 [MOD d] then (1 : ℂ) else 0 := by
  unfold countRow
  exact card_eq_sum_indicators I _

lemma conj_countRow (I : Finset ℕ) (d m : ℕ) :
    (starRingEnd ℂ) (countRow I d m) = countRow I d m := by
  simp [countRow]

lemma jointCount_eq_product_count (I : Finset ℕ) (q r s N M : ℕ) :
    (∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) * countRow I (q*r) m * countRow I (q*s) m) =
      ∑ i ∈ I, ∑ j ∈ I, jointCount N M q r s i j := by
  classical
  simp only [countRow_indicator, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold jointCount
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h₁ : m*j ≡ 2 [MOD q*r] <;> by_cases h₂ : m*i ≡ 2 [MOD q*s] <;> simp [h₁,h₂]

lemma sum_s3_expand (I T : Finset ℕ) (β : ℕ → ℂ) (q N M : ℕ) :
    (∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) *
        ((∑ r ∈ T, β r * countRow I (q*r) m) *
          (starRingEnd ℂ) (∑ s ∈ T, β s * countRow I (q*s) m))) =
      ∑ r ∈ T, ∑ s ∈ T, (β r * (starRingEnd ℂ) (β s)) *
        ∑ i ∈ I, ∑ j ∈ I, jointCount N M q r s i j := by
  classical
  simp_rw [lin_comb_expand, conj_countRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc _ = (β r * (starRingEnd ℂ) (β s)) *
      ∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) * countRow I (q*r) m * countRow I (q*s) m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by rw [jointCount_eq_product_count]; simp only [Finset.mul_sum]

/-- The common local density of the three zero frequencies for coprime secondary moduli. -/
lemma totient_shared_factor {q r s : ℕ} (hq : 0 < q) (hrs : Nat.Coprime r s) :
    q.totient * (q*r*s).totient = (q*r).totient * (q*s).totient := by
  have hφ := Nat.totient_gcd_mul_totient_mul (q*r) (q*s)
  have hg : (q*r).gcd (q*s) = q := by rw [Nat.gcd_mul_left, hrs.gcd_eq_one, mul_one]
  have hm : (q*r)*(q*s) = q*(q*r*s) := by ring
  rw [hg, hm, Nat.totient_mul_of_dvd (show q ∣ q*r*s from ⟨r*s, by ring⟩)] at hφ
  apply Nat.eq_of_mul_eq_mul_left hq
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hφ

end
end TwinSwitch.Disp
