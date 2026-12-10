import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat

/- Adapted from the published Erdos P12 proof, with its original authorship and
Apache-2.0 provenance retained. Only the interval argument is translated;
the existing translated_sifted_dual_bound supplies the required majorant. -/
namespace KcNpcShift

open Erdos12Proof
open scoped ComplexConjugate

noncomputable section

variable {ι κ : Type*} [Fintype ι] (m : ι → ℕ)

theorem logarithmic_sifted_dual_bound_shifted (S : Finset κ) (c : κ → ℂ) (a : κ → ℝ)
    (T : Finset ℤ) (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hc : 0 < coefficientEnergy S c)
    (N δ z L : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      dualRestrictionConstant * ((N + δ⁻¹) / sieveMass m z) *
        Real.log (2 * coefficientRatio S c) * coefficientEnergy S c := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(hprime i).ne_zero⟩
  have hC := intervalMajorantConstant_pos
  let R := coefficientRatio S c
  let x := sieveRemovalCutoff R
  let small := Finset.univ.filter (fun i => (m i : ℝ) ≤ x)
  let mBig : {i // i ∉ small} → ℕ := fun i => m i
  have hR : 1 ≤ R := coefficientRatio_ge_one S c hc
  have hx25 : 25 ≤ x := by exact le_max_left 25 ((2 * R) ^ 2)
  have hxq : (2 * R) ^ 2 ≤ x := by exact le_max_right 25 ((2 * R) ^ 2)
  have hq : 0 < 2 * R := by linarith
  have hm1 : ∀ i, 1 < m i := fun i => (hprime i).one_lt
  have hinj : Function.Injective m := by
    intro i j hij
    by_contra hne
    have hself := hcop i j hne
    rw [← hij] at hself
    have hone : m i = 1 := by simpa only [Nat.coprime_self] using hself
    have := hm1 i
    omega
  have hbig (i : {i // i ∉ small}) : x < (mBig i : ℝ) := by
    have hi := i.property
    simpa only [small, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hi
  have hbig25 : ∀ i, 25 ≤ mBig i := by
    intro i
    exact_mod_cast hx25.trans (hbig i).le
  have hbigq : ∀ i, (2 * R) ^ 2 ≤ (mBig i : ℝ) := fun i => hxq.trans (hbig i).le
  have hbigcop : ∀ i j, i ≠ j → (mBig i).Coprime (mBig j) := by
    intro i j hij
    exact hcop i j (fun hval => hij (Subtype.ext hval))
  have hbase := Erdos12Proof.translated_sifted_dual_bound mBig S c a T hbig25 hbigcop
    (2 * R) hq hbigq N δ z L hδ hz hN hinterval (fun n hn i => hsifted n hn i) hsep
  have hG := sieveMass_pos hm1 hz
  have hGbig := sieveMass_pos (m := mBig) (fun i => hm1 i) hz
  have hremove := sieveMass_small_prime_removal m hm1 small hinj.injOn
    (fun i _ => hprime i) x z (by linarith) hz
      (fun i hi => (Finset.mem_filter.mp hi).2)
  have hlog := sieveRemovalCutoff_log_bound hR
  have hcompare : sieveMass m z ≤
      (5 * primeRemovalConstant * Real.log (2 * R)) * sieveMass mBig z := by
    apply hremove.trans
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog primeRemovalConstant_pos.le) hGbig.le
    convert h using 1
    ring
  have hinverse : 1 / sieveMass mBig z ≤
      (5 * primeRemovalConstant * Real.log (2 * R)) / sieveMass m z := by
    apply (div_le_div_iff₀ hGbig hG).mpr
    simpa only [one_mul] using hcompare
  have hA : 0 ≤ N + δ⁻¹ := by
    have hN0 := (pow_nonneg (by linarith : (0 : ℝ) ≤ z) 4).trans hN
    exact add_nonneg hN0 (inv_nonneg.mpr hδ.le)
  have hfactor : 0 ≤ 5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z := by
    positivity
  have hbase2 : (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      (5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z) *
        (2 * coefficientEnergy S c) := by
    apply hbase.trans
    exact mul_le_mul_of_nonneg_left (coefficient_correction_bound S c hc) hfactor
  calc
    _ ≤ (5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass mBig z) *
        (2 * coefficientEnergy S c) := hbase2
    _ = (5 * intervalMajorantConstant * (N + δ⁻¹) * (2 * coefficientEnergy S c)) *
        (1 / sieveMass mBig z) := by ring
    _ ≤ (5 * intervalMajorantConstant * (N + δ⁻¹) * (2 * coefficientEnergy S c)) *
        ((5 * primeRemovalConstant * Real.log (2 * R)) / sieveMass m z) :=
      mul_le_mul_of_nonneg_left hinverse (by positivity)
    _ = _ := by unfold dualRestrictionConstant R; ring

theorem fourier_level_set_bound_shifted (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (N δ z L t : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N) (ht : 0 < t)
    (hS : S.Nonempty)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle))
    (hlevel : ∀ i ∈ S, t ≤ ‖finiteFourierSum T b (a i)‖) :
    t ^ 2 * S.card ≤ dualRestrictionConstant * ((N + δ⁻¹) / sieveMass m z) *
      Real.log (2 * (S.card : ℝ)) * coefficientEnergy T b := by
  classical
  let F := fun i => finiteFourierSum T b (a i)
  let c := fun i => aligningPhase (F i)
  have hunit : ∀ i ∈ S, ‖c i‖ = 1 := by
    intro i hi
    apply aligningPhase_norm
    exact norm_ne_zero_iff.mp (ne_of_gt (ht.trans_le (hlevel i hi)))
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have henergy := coefficientEnergy_unit S c hunit
  have hratio := coefficientRatio_unit S c hS hunit
  have hdu := logarithmic_sifted_dual_bound_shifted m S c a T hprime hcop
    (by rw [henergy]; exact hcard) N δ z L hδ hz hN hinterval hsifted hsep
  rw [henergy, hratio] at hdu
  have hnorm : ‖∑ i ∈ S, c i * F i‖ = ∑ i ∈ S, ‖F i‖ := by
    have heq : (∑ i ∈ S, c i * F i) = ((∑ i ∈ S, ‖F i‖ : ℝ) : ℂ) := by
      simp only [c, aligningPhase_mul, Complex.ofReal_sum]
    rw [heq]
    exact Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (F i))
  have hcs := finite_pairing_cauchy_sq T b (fun n => trigPolynomial S c a n)
  rw [← finiteFourier_pairing S c a T b] at hcs
  change ‖∑ i ∈ S, c i * F i‖ ^ 2 ≤ coefficientEnergy T b *
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) at hcs
  rw [hnorm] at hcs
  have hlower : t * (S.card : ℝ) ≤ ∑ i ∈ S, ‖F i‖ := by
    calc
      _ = ∑ i ∈ S, t := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hlevel
  have hfull := (pow_le_pow_left₀ (mul_nonneg ht.le hcard.le) hlower 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hdu (coefficientEnergy_nonneg T b)))
  apply (mul_le_mul_iff_of_pos_right hcard).mp
  calc
    (t ^ 2 * (S.card : ℝ)) * (S.card : ℝ) = (t * (S.card : ℝ)) ^ 2 := by ring
    _ ≤ _ := hfull
    _ = _ := by ring

end
end KcNpcShift
