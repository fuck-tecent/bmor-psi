import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Part03

/-!
# Erdős problem 12: all three questions

Call an infinite set A of positive integers good if no a in A divides b + c for distinct
b, c in A that are both larger than a. Then: (i) some good set has at least a constant times
sqrt N elements up to N; (ii) no fixed power saving N ^ (1 - c) holds for all good sets;
(iii) the reciprocals of every good set have a finite sum.

This file is a port to the pinned Mathlib of the single-file development
https://github.com/JENW1N/erdos12-proof (commit 91e9d493ed79404a5e329a614fd29888d79dbfce).
As recorded there: parts (i) and (ii) are prior results of AlphaProof Nexus / Google DeepMind
(Tsoukalas, Kovsharov, Shirobokov et al., arXiv:2605.22763), adapted from
google-deepmind/alphaproof-nexus-results, Copyright 2025 Google LLC, Apache License 2.0;
part (iii) and its formal proof are by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam
Kruer, whose copyright in that argument is unchanged; the Euler-Maclaurin and Mertens
material originates in AlexKontorovich/PrimeNumberTheoremAnd via lixiang90/chen_theorem
(Apache-2.0), and the large sieve in subfish-zhou/goldbach-lean (Apache-2.0).
Changes made here: comments removed, about ten proof steps repaired for interface changes
in the pinned Mathlib, one identifier renamed, and the final bridge to the frozen statement.
-/

open scoped Classical

/- Own compatibility transplant from P12 source SHA256 a7b63611e7b3c6a9f580770c6551546b450dedb81cbce7905763c12032e9e389.
Layout targeted; original complete scopes retained in source order.
Additional change details are in the accompanying manifest. -/


section

namespace Erdos12Proof

theorem coefficientEnergy_unit {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (hc : ∀ i ∈ S, ‖c i‖ = 1) : coefficientEnergy S c = (S.card : ℝ) := by
  unfold coefficientEnergy
  calc
    _ = ∑ i ∈ S, (1 : ℝ) := Finset.sum_congr rfl (fun i hi => by rw [hc i hi, one_pow])
    _ = _ := by simp

theorem coefficientMass_unit {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (hc : ∀ i ∈ S, ‖c i‖ = 1) : coefficientMass S c = (S.card : ℝ) := by
  unfold coefficientMass
  calc
    _ = ∑ i ∈ S, (1 : ℝ) := Finset.sum_congr rfl hc
    _ = _ := by simp

theorem coefficientRatio_unit {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (hS : S.Nonempty) (hc : ∀ i ∈ S, ‖c i‖ = 1) : coefficientRatio S c = (S.card : ℝ) := by
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
  unfold coefficientRatio
  rw [coefficientEnergy_unit S c hc, coefficientMass_unit S c hc]
  field_simp

variable {ι κ : Type*} [Fintype ι] (m : ι → ℕ)

theorem fourier_level_set_bound (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (N δ z t : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N) (ht : 0 < t)
    (hS : S.Nonempty)
    (hinterval : ∀ n ∈ T, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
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
  have hdu := logarithmic_sifted_dual_bound m S c a T hprime hcop
    (by rw [henergy]; exact hcard) N δ z hδ hz hN hinterval hsifted hsep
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

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def logarithmicTailConstant (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - 1 / p) / (1 - 1 / p)

theorem logarithmicTailConstant_pos {p : ℝ} (hp : 1 < p) :
    0 < logarithmicTailConstant p := by
  have hp0 : 0 < p := by linarith
  have hε : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hε

theorem logarithmic_level_power_bound {p m t : ℝ} (hp : 1 < p) (hm : 0 < m) (ht : 0 < t)
    (hlevel : t * m ≤ Real.log (2 * m)) :
    m ≤ (logarithmicTailConstant p / t) ^ p := by
  let ε := 1 - 1 / p
  have hp0 : 0 < p := by linarith
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hsplit : ε + 1 / p = 1 := by dsimp [ε]; ring
  have hlog : Real.log (2 * m) ≤ m ^ ε * logarithmicTailConstant p := by
    calc
      _ ≤ (2 * m) ^ ε / ε := Real.log_le_rpow_div (by positivity) hε
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) hm.le]
        dsimp [logarithmicTailConstant, ε]
        ring
  have hscaled : m ^ ε * (t * m ^ (1 / p)) ≤ m ^ ε * logarithmicTailConstant p := by
    calc
      _ = t * (m ^ ε * m ^ (1 / p)) := by ring
      _ = t * m := by rw [← Real.rpow_add hm, hsplit, Real.rpow_one]
      _ ≤ _ := hlevel.trans hlog
  have hroot : m ^ (1 / p) ≤ logarithmicTailConstant p / t := by
    apply (le_div_iff₀ ht).mpr
    simpa only [mul_comm t] using
      (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hm ε)).mp hscaled
  have hpower := Real.rpow_le_rpow (Real.rpow_nonneg hm.le _) hroot hp0.le
  rw [← Real.rpow_mul hm.le, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpower
  exact hpower

theorem logarithmic_threshold_le_one {m t : ℝ} (hm : 0 < m)
    (hlevel : t * m ≤ Real.log (2 * m)) : t ≤ 1 := by
  have hlog : Real.log (2 * m) ≤ m := by
    rw [Real.log_mul (by norm_num) hm.ne']
    linarith [Real.log_le_sub_one_of_pos hm,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_iff_of_pos_right hm).mp (by simpa only [one_mul] using hlevel.trans hlog)

end Erdos12Proof
end

section

namespace Erdos12Proof

def HasLogarithmicLevels {κ : Type*} (S : Finset κ) (v : κ → ℝ) : Prop :=
  ∀ E : Finset κ, E ⊆ S → E.Nonempty → ∀ t : ℝ, 0 < t →
    (∀ i ∈ E, t ≤ v i) → t * E.card ≤ Real.log (2 * (E.card : ℝ))

theorem HasLogarithmicLevels.le_one {κ : Type*} {S : Finset κ} {v : κ → ℝ}
    (h : HasLogarithmicLevels S v) {i : κ} (hi : i ∈ S) : v i ≤ 1 := by
  classical
  by_cases hpos : 0 < v i
  · have hlevel := h {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)
      (v i) hpos (by intro j hj; have hij := Finset.mem_singleton.mp hj; subst j; exact le_rfl)
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hlevel
    apply hlevel.trans
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at htwo
    exact htwo
  · exact (le_of_not_gt hpos).trans zero_le_one

theorem HasLogarithmicLevels.card_power_bound {κ : Type*} {S : Finset κ} {v : κ → ℝ}
    (h : HasLogarithmicLevels S v) {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    ((S.filter (fun i => t ≤ v i)).card : ℝ) ≤ (logarithmicTailConstant p / t) ^ p := by
  classical
  let E := S.filter (fun i => t ≤ v i)
  by_cases hE : E.Nonempty
  · have hm : 0 < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE
    exact logarithmic_level_power_bound hp hm ht
      (h E (Finset.filter_subset _ _) hE t ht (fun i hi => (Finset.mem_filter.mp hi).2))
  · have hempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    change (E.card : ℝ) ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (div_nonneg (logarithmicTailConstant_pos hp).le ht.le) _

end Erdos12Proof
end

section

open MeasureTheory Set

namespace Erdos12Proof

theorem logarithmic_level_moment {κ : Type*} [Fintype κ] (v : κ → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hlevels : HasLogarithmicLevels Finset.univ v)
    {p r : ℝ} (hp : 1 < p) (hpr : p < r) :
    (∑ i, (v i) ^ r) ≤ (logarithmicTailConstant p) ^ p / (1 - p / r) := by
  classical
  let : MeasurableSpace κ := ⊤
  have hr : 0 < r := by linarith
  have hC := logarithmicTailConstant_pos hp
  have hnonneg : ∀ i, 0 ≤ (v i) ^ r := fun i => Real.rpow_nonneg (hv i) r
  have hbounded : ∀ i, (v i) ^ r ≤ 1 := fun i =>
    Real.rpow_le_one (hv i) (hlevels.le_one (Finset.mem_univ i)) hr.le
  have htail (x : ℝ) (hx : 0 < x) :
      (Measure.count : Measure κ).real {i | x ≤ (v i) ^ r} ≤
        (logarithmicTailConstant p) ^ p * x ^ (-p / r) := by
    let t := x ^ r⁻¹
    have ht : 0 < t := Real.rpow_pos_of_pos hx _
    have hsets : {i | x ≤ (v i) ^ r} =
        (↑(Finset.univ.filter (fun i => t ≤ v i)) : Set κ) := by
      ext i
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
      exact (Real.rpow_inv_le_iff_of_pos hx.le (hv i) hr).symm
    rw [hsets, measureReal_def, Measure.count_apply_finset]
    simp only [ENNReal.toReal_natCast]
    apply (hlevels.card_power_bound hp ht).trans_eq
    dsimp [t]
    rw [Real.div_rpow hC.le (Real.rpow_nonneg hx.le _) p, ← Real.rpow_mul hx.le]
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le]
    congr 1
    ring
  have hexp : -1 < -p / r := by
    have : p / r < 1 := (div_lt_one hr).mpr hpr
    rw [neg_div]
    linarith
  have hupper : IntegrableOn
      (fun x : ℝ => (logarithmicTailConstant p) ^ p * x ^ (-p / r)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' hexp (a := 0) (b := 1)).1.const_mul _
  have hcake := (Integrable.of_finite (f := fun i : κ => (v i) ^ r)
    (μ := Measure.count)).integral_eq_integral_Ioc_meas_le
      (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hbounded)
  rw [integral_count] at hcake
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, (Measure.count : Measure κ).real {i | x ≤ (v i) ^ r} := hcake
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, (logarithmicTailConstant p) ^ p * x ^ (-p / r) := by
      apply setIntegral_mono_of_nonneg
      · intro x _
        positivity
      · intro x hx
        exact htail x hx.1
      · exact hupper
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_rpow (Or.inl hexp)]
      rw [Real.one_rpow, Real.zero_rpow (by linarith : -p / r + 1 ≠ 0), sub_zero]
      ring

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem HasLogarithmicLevels.on_subtype {κ : Type*} {S : Finset κ} {v : κ → ℝ}
    (h : HasLogarithmicLevels S v) :
    HasLogarithmicLevels (Finset.univ : Finset S) (fun i => v i) := by
  classical
  intro E _ hE t ht hbound
  let E' := E.map (Function.Embedding.subtype (fun i => i ∈ S))
  have hsub : E' ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hnonempty : E'.Nonempty := by
    obtain ⟨i, hi⟩ := hE
    exact ⟨i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  have hbound' : ∀ i ∈ E', t ≤ v i := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hbound j hj
  have hlevel := h E' hsub hnonempty t ht hbound'
  simpa only [E', Finset.card_map] using hlevel

theorem finite_logarithmic_level_moment {κ : Type*} (S : Finset κ) (v : κ → ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hlevels : HasLogarithmicLevels S v)
    {p r : ℝ} (hp : 1 < p) (hpr : p < r) :
    (∑ i ∈ S, (v i) ^ r) ≤ (logarithmicTailConstant p) ^ p / (1 - p / r) := by
  have h := logarithmic_level_moment (fun i : S => v i) (fun i => hv i i.property)
    hlevels.on_subtype hp hpr
  rw [Finset.sum_coe_sort (s := S) (f := fun i : κ => (v i) ^ r)] at h
  exact h

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {ι : Type*} [Fintype ι]

noncomputable def fourierEnergyScale (m : ι → ℕ) (T : Finset ℤ) (b : ℤ → ℂ)
    (N δ z : ℝ) : ℝ :=
  dualRestrictionConstant * ((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b

theorem fourierEnergyScale_pos (m : ι → ℕ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hb : 0 < coefficientEnergy T b)
    (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N) :
    0 < fourierEnergyScale m T b N δ z := by
  have hG := sieveMass_pos (fun i => (hprime i).one_lt) hz
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos (by linarith : (0 : ℝ) < z) 4) hN
  exact mul_pos (mul_pos dualRestrictionConstant_pos
    (div_pos (add_pos hN0 (inv_pos.mpr hδ)) hG)) hb

theorem fourier_normalized_log_levels {κ : Type*} (m : ι → ℕ)
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hb : 0 < coefficientEnergy T b)
    (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    HasLogarithmicLevels S
      (fun i => ‖finiteFourierSum T b (a i)‖ ^ 2 / fourierEnergyScale m T b N δ z) := by
  have hK := fourierEnergyScale_pos m T b hprime hb N δ z hδ hz hN
  intro E hES hE t ht hbound
  let level := Real.sqrt (fourierEnergyScale m T b N δ z * t)
  have hlevelpos : 0 < level := Real.sqrt_pos.mpr (mul_pos hK ht)
  have hlarge : ∀ i ∈ E, level ≤ ‖finiteFourierSum T b (a i)‖ := by
    intro i hi
    apply (Real.sqrt_le_left (norm_nonneg _)).mpr
    have h := (le_div_iff₀ hK).mp (hbound i hi)
    simpa only [mul_comm] using h
  have hlevel := fourier_level_set_bound m E a T b hprime hcop N δ z level hδ hz hN
    hlevelpos hE hinterval hsifted (fun i hi j hj hij => hsep i (hES hi) j (hES hj) hij) hlarge
  apply (mul_le_mul_iff_of_pos_left hK).mp
  calc
    fourierEnergyScale m T b N δ z * (t * E.card) = level ^ 2 * E.card := by
      dsimp [level]
      rw [Real.sq_sqrt (mul_nonneg hK.le ht.le)]
      ring
    _ ≤ _ := hlevel
    _ = _ := by unfold fourierEnergyScale; ring

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def normalizedMomentConstant (q : ℝ) : ℝ :=
  let r := q / 2
  let p := (r + 1) / 2
  (logarithmicTailConstant p) ^ p / (1 - p / r)

theorem normalizedMomentConstant_pos {q : ℝ} (hq : 2 < q) :
    0 < normalizedMomentConstant q := by
  have hr : 1 < q / 2 := by linarith
  have hp : 1 < (q / 2 + 1) / 2 := by linarith
  have hpr : (q / 2 + 1) / 2 < q / 2 := by linarith
  unfold normalizedMomentConstant
  exact div_pos (Real.rpow_pos_of_pos (logarithmicTailConstant_pos hp) _)
    (sub_pos.mpr ((div_lt_one (by linarith)).mpr hpr))

noncomputable def restrictionMomentConstant (q : ℝ) : ℝ :=
  normalizedMomentConstant q * dualRestrictionConstant ^ (q / 2)

theorem restrictionMomentConstant_pos {q : ℝ} (hq : 2 < q) :
    0 < restrictionMomentConstant q :=
  mul_pos (normalizedMomentConstant_pos hq) (Real.rpow_pos_of_pos dualRestrictionConstant_pos _)

variable {ι : Type*} [Fintype ι]

theorem sifted_restriction_positive_energy {κ : Type*} (m : ι → ℕ)
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hb : 0 < coefficientEnergy T b) (q : ℝ) (hq : 2 < q)
    (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ i ∈ S, ‖finiteFourierSum T b (a i)‖ ^ q) ≤
      normalizedMomentConstant q * (fourierEnergyScale m T b N δ z) ^ (q / 2) := by
  let K := fourierEnergyScale m T b N δ z
  let v := fun i => ‖finiteFourierSum T b (a i)‖ ^ 2 / K
  let r := q / 2
  let p := (r + 1) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hp : 1 < p := by dsimp [p]; linarith
  have hpr : p < r := by dsimp [p]; linarith
  have hK : 0 < K := fourierEnergyScale_pos m T b hprime hb N δ z hδ hz hN
  have hv : ∀ i ∈ S, 0 ≤ v i := fun i _ => div_nonneg (sq_nonneg _) hK.le
  have hlevels : HasLogarithmicLevels S v :=
    fourier_normalized_log_levels m S a T b hprime hcop hb N δ z hδ hz hN hinterval hsifted hsep
  have hmoment := finite_logarithmic_level_moment S v hv hlevels hp hpr
  have hterm (i : κ) : ‖finiteFourierSum T b (a i)‖ ^ q = (v i) ^ r * K ^ r := by
    calc
      _ = (‖finiteFourierSum T b (a i)‖ ^ 2) ^ r := by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        dsimp [r]
        ring
      _ = (v i * K) ^ r := by rw [div_mul_cancel₀ _ hK.ne']
      _ = _ := Real.mul_rpow (div_nonneg (sq_nonneg _) hK.le) hK.le
  calc
    _ = (∑ i ∈ S, (v i) ^ r) * K ^ r := by simp only [hterm, Finset.sum_mul]
    _ ≤ ((logarithmicTailConstant p) ^ p / (1 - p / r)) * K ^ r :=
      mul_le_mul_of_nonneg_right hmoment (Real.rpow_nonneg hK.le _)
    _ = _ := rfl

theorem sifted_restriction_moment {κ : Type*} (m : ι → ℕ)
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 2 < q) (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ i ∈ S, ‖finiteFourierSum T b (a i)‖ ^ q) ≤
      restrictionMomentConstant q *
        (((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b) ^ (q / 2) := by
  classical
  have hG := sieveMass_pos (fun i => (hprime i).one_lt) hz
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos (by linarith : (0 : ℝ) < z) 4) hN
  have hX : 0 ≤ ((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b :=
    mul_nonneg (div_nonneg (add_nonneg hN0.le (inv_nonneg.mpr hδ.le)) hG.le)
      (coefficientEnergy_nonneg T b)
  by_cases hb : 0 < coefficientEnergy T b
  · have h := sifted_restriction_positive_energy m S a T b hprime hcop hb q hq
      N δ z hδ hz hN hinterval hsifted hsep
    convert h using 1
    unfold fourierEnergyScale restrictionMomentConstant
    rw [mul_assoc dualRestrictionConstant ((N + δ⁻¹) / sieveMass m z) (coefficientEnergy T b),
      Real.mul_rpow dualRestrictionConstant_pos.le hX]
    ring
  · have hzero : coefficientEnergy T b = 0 := le_antisymm (le_of_not_gt hb) (coefficientEnergy_nonneg T b)
    have hbzero : ∀ n ∈ T, b n = 0 := by
      intro n hn
      have hle := Finset.single_le_sum (fun i _ => sq_nonneg ‖b i‖) hn
      have hs : ‖b n‖ ^ 2 = 0 := by
        change ‖b n‖ ^ 2 ≤ coefficientEnergy T b at hle
        linarith [sq_nonneg ‖b n‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have hFzero : ∀ x, finiteFourierSum T b x = 0 := by
      intro x
      exact Finset.sum_eq_zero (fun n hn => by rw [hbzero n hn, zero_mul])
    simp only [hFzero, norm_zero, Real.zero_rpow (by linarith : q ≠ 0), Finset.sum_const_zero]
    exact mul_nonneg (restrictionMomentConstant_pos hq).le (Real.rpow_nonneg hX _)

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem sifted_restriction_lq {ι κ : Type*} [Fintype ι] (m : ι → ℕ)
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 2 < q) (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ i ∈ S, ‖finiteFourierSum T b (a i)‖ ^ q) ^ (1 / q) ≤
      (restrictionMomentConstant q) ^ (1 / q) *
        Real.sqrt (((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b) := by
  have hq0 : 0 < q := by linarith
  have hG := sieveMass_pos (fun i => (hprime i).one_lt) hz
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos (by linarith : (0 : ℝ) < z) 4) hN
  have hX : 0 ≤ ((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b :=
    mul_nonneg (div_nonneg (add_nonneg hN0.le (inv_nonneg.mpr hδ.le)) hG.le)
      (coefficientEnergy_nonneg T b)
  have hmoment := sifted_restriction_moment m S a T b hprime hcop q hq
    N δ z hδ hz hN hinterval hsifted hsep
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) q)) hmoment
    (one_div_pos.mpr hq0).le
  have hexponent : (q / 2) * (1 / q) = (1 / 2 : ℝ) := by field_simp
  rw [Real.mul_rpow (restrictionMomentConstant_pos hq).le (Real.rpow_nonneg hX (q / 2)),
    ← Real.rpow_mul hX, hexponent, ← Real.sqrt_eq_rpow] at h
  exact h

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def finiteLqNorm {κ : Type*} (S : Finset κ) (f : κ → ℂ) (q : ℝ) : ℝ :=
  (∑ i ∈ S, ‖f i‖ ^ q) ^ (1 / q)

theorem finiteLqNorm_nonneg {κ : Type*} (S : Finset κ) (f : κ → ℂ) (q : ℝ) :
    0 ≤ finiteLqNorm S f q :=
  Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (f i)) _)) _

theorem finiteLqNorm_holder {κ : Type*} (S : Finset κ) (f g : κ → ℂ)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖∑ i ∈ S, f i * g i‖ ≤ finiteLqNorm S f p * finiteLqNorm S g q := by
  calc
    _ ≤ ∑ i ∈ S, ‖f i * g i‖ := norm_sum_le _ _
    _ = ∑ i ∈ S, ‖f i‖ * ‖g i‖ := by simp only [norm_mul]
    _ ≤ _ := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S)
      hpq (fun i _ => norm_nonneg (f i)) (fun i _ => norm_nonneg (g i))

theorem finiteLqNorm_interpolate {κ : Type*} (S : Finset κ) (f : κ → ℂ)
    {p q U : ℝ} (hq : 0 < q) (hpq : q < p) (hU : 0 ≤ U)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ U) :
    finiteLqNorm S f p ≤ U ^ (1 - q / p) * (finiteLqNorm S f q) ^ (q / p) := by
  have hp : 0 < p := hq.trans hpq
  have hqsum : 0 ≤ ∑ i ∈ S, ‖f i‖ ^ q :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hsum : (∑ i ∈ S, ‖f i‖ ^ p) ≤ U ^ (p - q) * ∑ i ∈ S, ‖f i‖ ^ q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hsplit : ‖f i‖ ^ p = ‖f i‖ ^ (p - q) * ‖f i‖ ^ q := by
      by_cases hzero : ‖f i‖ = 0
      · simp [hzero, hp.ne', hq.ne', (sub_pos.mpr hpq).ne']
      · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)), sub_add_cancel]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hf i hi) (sub_pos.mpr hpq).le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hroot := Real.rpow_le_rpow
    (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)) hsum (one_div_pos.mpr hp).le
  have hexpU : (p - q) * (1 / p) = 1 - q / p := by field_simp
  have hexpSum : (1 / q) * (q / p) = 1 / p := by field_simp
  rw [Real.mul_rpow (Real.rpow_nonneg hU _) hqsum, ← Real.rpow_mul hU, hexpU] at hroot
  calc
    _ ≤ U ^ (1 - q / p) * (∑ i ∈ S, ‖f i‖ ^ q) ^ (1 / p) := hroot
    _ = _ := by unfold finiteLqNorm; rw [← Real.rpow_mul hqsum, hexpSum]

theorem norm_le_finiteLqNorm {κ : Type*} (S : Finset κ) (f : κ → ℂ) {q : ℝ}
    (hq : 0 < q) {i : κ} (hi : i ∈ S) : ‖f i‖ ≤ finiteLqNorm S f q := by
  have hsum := Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (f j)) q) hi
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (f i)) q) hsum
    (one_div_pos.mpr hq).le
  rw [← Real.rpow_mul (norm_nonneg (f i)), mul_one_div_cancel hq.ne', Real.rpow_one] at h
  exact h

theorem finiteLqNorm_mono_exponent {κ : Type*} (S : Finset κ) (f : κ → ℂ)
    {p q : ℝ} (hq : 0 < q) (hpq : q < p) : finiteLqNorm S f p ≤ finiteLqNorm S f q := by
  have h := finiteLqNorm_interpolate S f hq hpq (finiteLqNorm_nonneg S f q)
    (fun i hi => norm_le_finiteLqNorm S f hq hi)
  have hexp : 1 - q / p + q / p = (1 : ℝ) := by ring
  rw [← Real.rpow_add' (finiteLqNorm_nonneg S f q) (by rw [hexp]; norm_num),
    hexp, Real.rpow_one] at h
  exact h

theorem finiteLqNorm_sub_le {κ : Type*} (S : Finset κ) (f g : κ → ℂ)
    {q : ℝ} (hq : 1 ≤ q) :
    finiteLqNorm S (fun i => f i - g i) q ≤ finiteLqNorm S f q + finiteLqNorm S g q := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  calc
    _ ≤ (∑ i ∈ S, (‖f i‖ + ‖g i‖) ^ q) ^ (1 / q) := by
      apply Real.rpow_le_rpow
      · exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
      · exact Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq0.le)
      · exact (one_div_pos.mpr hq0).le
    _ ≤ _ := Real.Lp_add_le_of_nonneg (s := S) hq
      (fun i _ => norm_nonneg (f i)) (fun i _ => norm_nonneg (g i))

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {M : ℕ} [NeZero M]

noncomputable def cyclicFrequency (k : ZMod M) : ℝ := -(k.val : ℝ) / M

theorem cyclicFrequency_circle (k : ZMod M) :
    (cyclicFrequency k : UnitAddCircle) = -ZMod.toAddCircle k := by
  rw [ZMod.toAddCircle_apply, cyclicFrequency, neg_div, AddCircle.coe_neg]

theorem cyclicFrequency_separated {k l : ZMod M} (hkl : k ≠ l) :
    1 / (M : ℝ) ≤ dist (cyclicFrequency k : UnitAddCircle) (cyclicFrequency l : UnitAddCircle) := by
  have hval : 0 < (k - l).val := by
    apply Nat.pos_of_ne_zero
    intro h
    have hz : k - l = 0 := (ZMod.val_eq_zero _).mp h
    exact hkl (sub_eq_zero.mp hz)
  have hnot : ¬M ∣ (k - l).val := Nat.not_dvd_of_pos_of_lt hval (ZMod.val_lt _)
  have h := circle_norm_nat_fraction (NeZero.pos M) hnot
  rw [cyclicFrequency_circle, cyclicFrequency_circle, dist_neg_neg, dist_eq_norm,
    ← map_sub, ZMod.toAddCircle_apply]
  exact h

theorem cyclicCharacter_integer (n : ℤ) (k : ZMod M) :
    ZMod.stdAddChar (-((n : ZMod M) * k)) = unitExp ((n : ℝ) * cyclicFrequency k) := by
  have hcast : -((n : ZMod M) * k) = ((-n * (k.val : ℤ) : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  unfold unitExp cyclicFrequency
  congr 1
  push_cast
  ring

noncomputable def integerCyclicLift (T : Finset ℤ) (b : ℤ → ℂ) : ZMod M → ℂ :=
  finitePushforward (fun n : T => (n.val : ZMod M)) (fun n : T => b n)

theorem integerCyclicLift_fourier (T : Finset ℤ) (b : ℤ → ℂ) (k : ZMod M) :
    cyclicFourier (integerCyclicLift T b) k =
      (M : ℂ)⁻¹ * finiteFourierSum T b (cyclicFrequency k) := by
  classical
  unfold cyclicFourier integerCyclicLift
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul]
  rw [finitePushforward_weighted_sum]
  congr 1
  simp only [cyclicCharacter_integer]
  rw [Finset.sum_coe_sort (s := T)
    (f := fun n : ℤ => unitExp ((n : ℝ) * cyclicFrequency k) * b n)]
  unfold finiteFourierSum
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_comm (n : ℝ), mul_comm]

theorem integerCyclicLift_fourier_norm (T : Finset ℤ) (b : ℤ → ℂ) (k : ZMod M) :
    ‖cyclicFourier (integerCyclicLift T b) k‖ =
      (M : ℝ)⁻¹ * ‖finiteFourierSum T b (cyclicFrequency k)‖ := by
  rw [integerCyclicLift_fourier, norm_mul, norm_inv]
  simp only [Complex.norm_natCast]

theorem finiteLqNorm_const_mul {κ : Type*} (S : Finset κ) (f : κ → ℂ)
    (c : ℂ) {q : ℝ} (hq : 0 < q) :
    finiteLqNorm S (fun i => c * f i) q = ‖c‖ * finiteLqNorm S f q := by
  unfold finiteLqNorm
  simp only [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) q)
    (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (f i)) q)),
    ← Real.rpow_mul (norm_nonneg c)]
  rw [mul_one_div_cancel hq.ne', Real.rpow_one]

theorem integerCyclicLift_fourier_lq (T : Finset ℤ) (b : ℤ → ℂ)
    (S : Finset (ZMod M)) {q : ℝ} (hq : 0 < q) :
    finiteLqNorm S (cyclicFourier (integerCyclicLift T b)) q =
      (M : ℝ)⁻¹ * finiteLqNorm S (fun k => finiteFourierSum T b (cyclicFrequency k)) q := by
  have hfun : cyclicFourier (integerCyclicLift (M := M) T b) =
      fun k => (M : ℂ)⁻¹ * finiteFourierSum T b (cyclicFrequency k) := by
    funext k
    exact integerCyclicLift_fourier T b k
  rw [hfun, finiteLqNorm_const_mul S _ _ hq, norm_inv]
  simp only [Complex.norm_natCast]

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem circle_norm_int_fraction {a : ℤ} {d : ℕ} (hd : 0 < d)
    (hnot : ¬(d : ℤ) ∣ a) :
    1 / (d : ℝ) ≤ ‖(((a : ℝ) / d : ℝ) : UnitAddCircle)‖ := by
  let : NeZero d := ⟨hd.ne'⟩
  have hx : (a : ZMod d) ≠ 0 := by
    intro hzero
    exact hnot ((ZMod.intCast_zmod_eq_zero_iff_dvd a d).mp hzero)
  have hval : 0 < (a : ZMod d).val := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hx ((ZMod.val_eq_zero _).mp hz)
  have hndvd : ¬d ∣ (a : ZMod d).val :=
    Nat.not_dvd_of_pos_of_lt hval (ZMod.val_lt _)
  rw [← ZMod.toAddCircle_intCast, ZMod.toAddCircle_apply]
  exact circle_norm_nat_fraction hd hndvd

theorem circle_norm_rational_mul (q : ℚ) {h : ℕ} (hh : 0 < h) (hhd : h < q.den) :
    1 / (q.den : ℝ) ≤ ‖(((h : ℝ) * q : ℝ) : UnitAddCircle)‖ := by
  have hnot : ¬(q.den : ℤ) ∣ (h : ℤ) * q.num := by
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
    intro hdiv
    have hdh := q.reduced.symm.dvd_of_dvd_mul_right hdiv
    exact (Nat.not_dvd_of_pos_of_lt hh hhd) hdh
  have hbase := circle_norm_int_fraction q.den_pos hnot
  simpa only [Int.cast_mul, Int.cast_natCast, Rat.cast_def, mul_div_assoc] using hbase

theorem reduced_approximation_of_short_return {h : ℕ} (hh : 0 < h) (θ ε : ℝ)
    (hreturn : ‖(((h : ℝ) * θ : ℝ) : UnitAddCircle)‖ ≤ ε) :
    ∃ q : ℚ, q.den ≤ h ∧ |θ - (q : ℝ)| ≤ ε / q.den := by
  let r : ℤ := round ((h : ℝ) * θ)
  let q : ℚ := Rat.divInt r (h : ℤ)
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hdenDvd : q.den ∣ h := by
    have hdiv := Rat.den_dvd r (h : ℤ)
    exact_mod_cast hdiv
  have hden : q.den ≤ h := Nat.le_of_dvd hh hdenDvd
  have hε : 0 ≤ ε := (norm_nonneg _).trans hreturn
  have hqcast : (q : ℝ) = (r : ℝ) / h := by
    simp only [q, Rat.cast_divInt, Int.cast_natCast]
  have herror : |θ - (q : ℝ)| = ‖(((h : ℝ) * θ : ℝ) : UnitAddCircle)‖ / h := by
    rw [hqcast, UnitAddCircle.norm_eq]
    have hid : θ - (r : ℝ) / h = ((h : ℝ) * θ - r) / h := by field_simp
    rw [hid, abs_div, abs_of_pos hhR]
  refine ⟨q, hden, ?_⟩
  rw [herror]
  exact (div_le_div_of_nonneg_right hreturn hhR.le).trans
    (div_le_div_of_nonneg_left hε (by exact_mod_cast q.den_pos) (by exact_mod_cast hden))

theorem reduced_rational_orbit_spacing (q : ℚ) {h : ℕ} (hh : 0 < h)
    (hhd : h < q.den) {β : ℝ} (hβ : |β| ≤ 1 / (2 * (q.den : ℝ) ^ 2)) :
    1 / (2 * (q.den : ℝ)) ≤
      ‖(((h : ℝ) * ((q : ℝ) + β) : ℝ) : UnitAddCircle)‖ := by
  have hdR : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hbase := circle_norm_rational_mul q hh hhd
  have herror : |(h : ℝ) * β| ≤ 1 / (2 * (q.den : ℝ)) := by
    calc
      _ = (h : ℝ) * |β| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
      _ ≤ (q.den : ℝ) * (1 / (2 * (q.den : ℝ) ^ 2)) :=
        mul_le_mul (by exact_mod_cast hhd.le) hβ (abs_nonneg _) hdR.le
      _ = _ := by field_simp
  have htri := circle_norm_perturbation ((h : ℝ) * q) ((h : ℝ) * β)
  rw [← mul_add] at htri
  have hhalf : 1 / (q.den : ℝ) = 2 * (1 / (2 * (q.den : ℝ))) := by ring
  rw [hhalf] at hbase
  linarith

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem finiteMean_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℂ) :
    finiteMean (fun x => f x - g x) = finiteMean f - finiteMean g := by
  simp only [finiteMean, Finset.sum_sub_distrib, sub_div]

theorem finiteMean_product {K α β : Type*} [Field K] [Fintype α] [Fintype β] (f : α → β → K) :
    finiteMean (fun p : α × β => f p.1 p.2) = finiteMean (fun x => finiteMean (f x)) := by
  simp only [finiteMean, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul,
    Finset.sum_div, div_div]
  rw [mul_comm (Fintype.card α : K)]

theorem norm_finiteMean_le {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) :
    ‖finiteMean f‖ ≤ finiteMean (fun x => ‖f x‖) := by
  unfold finiteMean
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem norm_finiteMean_le_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℂ) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) : ‖finiteMean f‖ ≤ C := by
  calc
    _ ≤ finiteMean (fun x => ‖f x‖) := norm_finiteMean_le f
    _ ≤ finiteMean (fun _ : Ω => C) := finiteMean_mono hf
    _ = C := finiteMean_const C

theorem unitExp_mean_norm_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (t : Ω → ℝ) : ‖finiteMean (fun x => unitExp (t x))‖ ≤ 1 := by
  exact norm_finiteMean_le_bound _ (fun x => (unitExp_norm (t x)).le)

theorem unitExp_mean_close_to_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (t : Ω → ℝ) {A : ℝ} (hA : ∀ x, |t x| ≤ A) :
    ‖finiteMean (fun x => unitExp (t x)) - 1‖ ≤ 2 * Real.pi * A := by
  rw [← finiteMean_const (Ω := Ω) (1 : ℂ), ← finiteMean_sub]
  apply norm_finiteMean_le_bound
  intro x
  exact (unitExp_sub_one_bound (t x)).trans
    (mul_le_mul_of_nonneg_left (hA x) (by positivity))

noncomputable def gridPhaseAverage (a start length : ℕ) (t : ℝ) : ℂ :=
  finiteMean (fun k : Fin length => unitExp (((a * (start + k.val) : ℕ) : ℝ) * t))

noncomputable def cellPhaseAverage (a start length : ℕ) (t : ℝ) : ℂ :=
  finiteMean (fun k : Fin length => finiteMean (fun j : Fin a =>
    unitExp (((a * (start + k.val) + j.val : ℕ) : ℝ) * t)))

theorem cellPhaseAverage_factor (a start length : ℕ) (t : ℝ) :
    cellPhaseAverage a start length t = gridPhaseAverage a start length t *
      finiteMean (fun j : Fin a => unitExp ((j.val : ℝ) * t)) := by
  have hphase (k : Fin length) (j : Fin a) :
      unitExp (((a * (start + k.val) + j.val : ℕ) : ℝ) * t) =
        unitExp (((a * (start + k.val) : ℕ) : ℝ) * t) * unitExp ((j.val : ℝ) * t) := by
    rw [Nat.cast_add, add_mul, unitExp_add]
  simp only [cellPhaseAverage, hphase, finiteMean_const_mul, finiteMean_mul_const,
    gridPhaseAverage]

theorem gridPhaseAverage_norm_le_one (a start : ℕ) {length : ℕ} (hL : 0 < length) (t : ℝ) :
    ‖gridPhaseAverage a start length t‖ ≤ 1 := by
  let : NeZero length := ⟨hL.ne'⟩
  exact unitExp_mean_norm_le_one _

theorem cellPhaseAverage_close (start : ℕ) {a length : ℕ} (ha : 0 < a) (hL : 0 < length)
    (t : ℝ) :
    ‖gridPhaseAverage a start length t - cellPhaseAverage a start length t‖ ≤
      2 * Real.pi * (a : ℝ) * |t| := by
  let : NeZero a := ⟨ha.ne'⟩
  have hsmall := unitExp_mean_close_to_one (fun j : Fin a => (j.val : ℝ) * t)
    (A := (a : ℝ) * |t|) (fun j => by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (abs_nonneg t))
  rw [cellPhaseAverage_factor]
  rw [show gridPhaseAverage a start length t -
      gridPhaseAverage a start length t * finiteMean (fun j : Fin a => unitExp ((j.val : ℝ) * t)) =
      gridPhaseAverage a start length t *
        (1 - finiteMean (fun j : Fin a => unitExp ((j.val : ℝ) * t))) by ring,
    norm_mul, norm_sub_rev]
  calc
    _ ≤ 1 * (2 * Real.pi * ((a : ℝ) * |t|)) :=
      mul_le_mul (gridPhaseAverage_norm_le_one a start hL t) hsmall (norm_nonneg _) zero_le_one
    _ = _ := by ring

theorem cellPhaseAverage_eq_interval (a start length : ℕ) (t : ℝ) :
    cellPhaseAverage a start length t =
      finiteMean (fun n : Fin (length * a) => unitExp (((a * start + n.val : ℕ) : ℝ) * t)) := by
  rw [cellPhaseAverage, ← finiteMean_product]
  have h := finiteMean_equiv (finProdFinEquiv : Fin length × Fin a ≃ Fin (length * a))
    (fun n => unitExp (((a * start + n.val : ℕ) : ℝ) * t))
  rw [← h]
  congr 1
  funext p
  congr 2
  change ((a * (start + p.1.val) + p.2.val : ℕ) : ℝ) =
    ((a * start + (p.2.val + a * p.1.val) : ℕ) : ℝ)
  push_cast
  ring

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def intervalPhaseMean (start length : ℕ) (t : ℝ) : ℂ :=
  finiteMean (fun k : Fin length => unitExp (((start + k.val : ℕ) : ℝ) * t))

theorem intervalPhaseMean_factor (start length : ℕ) (t : ℝ) :
    intervalPhaseMean start length t = unitExp ((start : ℝ) * t) *
      finiteMean (fun k : Fin length => unitExp ((k.val : ℝ) * t)) := by
  simp only [intervalPhaseMean, Nat.cast_add, add_mul, unitExp_add, finiteMean_const_mul]

theorem intervalPhaseMean_far (start : ℕ) {length : ℕ} (hL : 0 < length)
    (t : ℝ) (ht : 0 < ‖(t : UnitAddCircle)‖) :
    ‖intervalPhaseMean start length t‖ ≤
      1 / (2 * (length : ℝ) * ‖(t : UnitAddCircle)‖) := by
  have hnot : ¬∃ n : ℤ, (n : ℝ) = t := by
    rintro ⟨n, hn⟩
    have hdist : 0 < AnalyticNumberTheory.LargeSieve.distToInt t := by
      simpa only [distToInt_eq_circle_norm] using ht
    rw [← hn] at hdist
    simp [AnalyticNumberTheory.LargeSieve.distToInt] at hdist
  have hsum := AnalyticNumberTheory.LargeSieve.geomSum_exp_bound_far length hnot
  simp only [← unitExp_eq_charReal, distToInt_eq_circle_norm] at hsum
  rw [intervalPhaseMean_factor, norm_mul, unitExp_norm, one_mul, finiteMean,
    norm_div, Complex.norm_natCast, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun k => unitExp ((k : ℝ) * t))]
  have h := div_le_div_of_nonneg_right hsum
    (show (0 : ℝ) ≤ (length : ℝ) by exact_mod_cast hL.le)
  convert h using 1
  ring

theorem gridPhaseAverage_eq_interval (a start length : ℕ) (t : ℝ) :
    gridPhaseAverage a start length t = intervalPhaseMean start length ((a : ℝ) * t) := by
  unfold gridPhaseAverage intervalPhaseMean
  congr 1
  funext k
  congr 1
  push_cast
  ring

theorem gridPhaseAverage_far (a start : ℕ) {length : ℕ} (hL : 0 < length)
    (t : ℝ) (ht : 0 < ‖(((a : ℝ) * t : ℝ) : UnitAddCircle)‖) :
    ‖gridPhaseAverage a start length t‖ ≤
      1 / (2 * (length : ℝ) * ‖(((a : ℝ) * t : ℝ) : UnitAddCircle)‖) := by
  rw [gridPhaseAverage_eq_interval]
  exact intervalPhaseMean_far start hL _ ht

theorem cellPhaseAverage_eq_intervalMean (a start length : ℕ) (t : ℝ) :
    cellPhaseAverage a start length t = intervalPhaseMean (a * start) (length * a) t :=
  cellPhaseAverage_eq_interval a start length t

theorem cellPhaseAverage_far (start : ℕ) {a length : ℕ} (ha : 0 < a) (hL : 0 < length)
    (t : ℝ) (ht : 0 < ‖(t : UnitAddCircle)‖) :
    ‖cellPhaseAverage a start length t‖ ≤
      1 / (2 * (length : ℝ) * a * ‖(t : UnitAddCircle)‖) := by
  rw [cellPhaseAverage_eq_intervalMean]
  have h := intervalPhaseMean_far (a * start) (Nat.mul_pos hL ha) t ht
  simpa only [Nat.cast_mul, mul_assoc] using h

theorem gridPhaseAverage_small_phase (start : ℕ) {a length : ℕ}
    (ha : 0 < a) (hL : 0 < length) (t : ℝ) (ht : 0 < |t|)
    (hsmall : (a : ℝ) * |t| ≤ 1 / 2) :
    ‖gridPhaseAverage a start length t‖ ≤ 1 / (2 * (length : ℝ) * a * |t|) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have habs : |(a : ℝ) * t| = (a : ℝ) * |t| := by
    rw [abs_mul, abs_of_pos haR]
  have hnorm : ‖(((a : ℝ) * t : ℝ) : UnitAddCircle)‖ = (a : ℝ) * |t| := by
    rw [(AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).mpr (by simpa only [abs_one, habs] using hsmall)]
    exact habs
  have h := gridPhaseAverage_far a start hL t (by rw [hnorm]; exact mul_pos haR ht)
  simpa only [hnorm, mul_assoc] using h

end Erdos12Proof
end

section

namespace Erdos12Proof

def Rough (D : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → D < p

def Smooth (D : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ D

theorem rough_one (D : ℝ) : Rough D 1 := by
  intro p hp hdiv
  exact False.elim (hp.not_dvd_one hdiv)

theorem smooth_one (D : ℝ) : Smooth D 1 := by
  intro p hp hdiv
  exact False.elim (hp.not_dvd_one hdiv)

theorem Rough.of_dvd {D : ℝ} {a b : ℕ} (hb : Rough D b) (hab : a ∣ b) : Rough D a := by
  intro p hp hpa
  exact hb p hp (dvd_trans hpa hab)

theorem Smooth.of_dvd {D : ℝ} {a b : ℕ} (hb : Smooth D b) (hab : a ∣ b) : Smooth D a := by
  intro p hp hpa
  exact hb p hp (dvd_trans hpa hab)

theorem Smooth.mul {D : ℝ} {a b : ℕ} (ha : Smooth D a) (hb : Smooth D b) :
    Smooth D (a * b) := by
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with hpa | hpb
  · exact ha p hp hpa
  · exact hb p hp hpb

theorem smooth_of_le {D : ℝ} {a : ℕ} (ha : 0 < a) (hD : (a : ℝ) ≤ D) : Smooth D a := by
  intro p _ hpa
  exact le_trans (by exact_mod_cast Nat.le_of_dvd ha hpa) hD

theorem Rough.coprime_smooth {D : ℝ} {a b : ℕ} (ha : Rough D a) (hb : Smooth D b) :
    a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  exact (not_lt_of_ge (hb p hp hpb)) (ha p hp hpa)

theorem eq_one_of_rough_smooth {D : ℝ} {a : ℕ} (ha : Rough D a) (ha' : Smooth D a) :
    a = 1 := by
  have hcop := ha.coprime_smooth ha'
  simpa only [Nat.coprime_self] using hcop

theorem rough_factor_unique {D : ℝ} {a b d e : ℕ}
    (ha : Rough D a) (hb : Rough D b) (hd : Smooth D d) (he : Smooth D e)
    (ha0 : 0 < a) (hb0 : 0 < b) (hprod : d * a = e * b) : a = b := by
  have hab : a ∣ b := by
    apply (ha.coprime_smooth he).dvd_of_dvd_mul_left
    rw [← hprod]
    exact dvd_mul_left a d
  have hba : b ∣ a := by
    apply (hb.coprime_smooth hd).dvd_of_dvd_mul_left
    rw [hprod]
    exact dvd_mul_left b e
  exact Nat.le_antisymm (Nat.le_of_dvd hb0 hab) (Nat.le_of_dvd ha0 hba)

theorem forbidden_smooth_multiple_sum {D : ℝ} {A : Set ℕ} (hA : PropertyP A)
    {a x y k : ℕ} (ha : a ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (hax : a < x) (hay : a < y) (hk : 1 < k)
    (hxRough : Rough D x) (hkSmooth : Smooth D k) : x + y ≠ 2 * k * a := by
  intro hsum
  have haSum : a ∣ x + y := by
    rw [hsum]
    exact dvd_mul_left a (2 * k)
  have hxy := hA ha hx hy haSum hax hay
  have hxmul : x = k * a := by
    rw [← hxy] at hsum
    nlinarith
  have hkx : k ∣ x := by
    rw [hxmul]
    exact dvd_mul_right k a
  have hkOne := eq_one_of_rough_smooth (hxRough.of_dvd hkx) hkSmooth
  omega

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem circle_norm_rational_unit_mul (q : ℚ) {a : ℕ}
    (ha : a.Coprime q.den) (hd : 1 < q.den) :
    1 / (q.den : ℝ) ≤ ‖(((a : ℝ) * q : ℝ) : UnitAddCircle)‖ := by
  have hnot : ¬(q.den : ℤ) ∣ (a : ℤ) * q.num := by
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
    intro hdiv
    have hda := q.reduced.symm.dvd_of_dvd_mul_right hdiv
    have hdone := Nat.eq_one_of_dvd_coprimes ha hda (dvd_refl q.den)
    omega
  have hbase := circle_norm_int_fraction q.den_pos hnot
  simpa only [Int.cast_mul, Int.cast_natCast, Rat.cast_def, mul_div_assoc] using hbase

theorem circle_norm_rational_unit_perturbation (q : ℚ) {a : ℕ}
    (ha : a.Coprime q.den) (hd : 1 < q.den) (β : ℝ)
    (hβ : |(a : ℝ) * β| ≤ 1 / (2 * (q.den : ℝ))) :
    1 / (2 * (q.den : ℝ)) ≤
      ‖(((a : ℝ) * ((q : ℝ) + β) : ℝ) : UnitAddCircle)‖ := by
  have hbase := circle_norm_rational_unit_mul q ha hd
  have htri := circle_norm_perturbation ((a : ℝ) * q) ((a : ℝ) * β)
  rw [← mul_add] at htri
  have hhalf : 1 / (q.den : ℝ) = 2 * (1 / (2 * (q.den : ℝ))) := by ring
  rw [hhalf] at hbase
  linarith

theorem gridPhaseAverage_of_norm_lower (a start : ℕ) {length : ℕ} (hL : 0 < length)
    (t δ : ℝ) (hδ : 0 < δ)
    (ht : δ ≤ ‖(((a : ℝ) * t : ℝ) : UnitAddCircle)‖) :
    ‖gridPhaseAverage a start length t‖ ≤ 1 / (2 * (length : ℝ) * δ) := by
  have hLR : 0 < (length : ℝ) := by exact_mod_cast hL
  exact (gridPhaseAverage_far a start hL t (hδ.trans_le ht)).trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity)))

theorem gridPhaseAverage_near_rational {D : ℝ} {a length : ℕ} (ha : Rough D a)
    (hL : 0 < length) (start : ℕ) (q : ℚ) (hd : 1 < q.den)
    (hden : (q.den : ℝ) ≤ D) (β : ℝ)
    (hβ : |(a : ℝ) * β| ≤ 1 / (2 * (q.den : ℝ))) :
    ‖gridPhaseAverage a start length ((q : ℝ) + β)‖ ≤ (q.den : ℝ) / length := by
  have hdR : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hcop := ha.coprime_smooth (smooth_of_le q.den_pos hden)
  have hnorm := circle_norm_rational_unit_perturbation q hcop hd β hβ
  have h := gridPhaseAverage_of_norm_lower a start hL ((q : ℝ) + β)
    (1 / (2 * (q.den : ℝ))) (by positivity) hnorm
  convert h using 1
  field_simp

theorem cellPhaseAverage_of_norm_lower (start : ℕ) {a length : ℕ}
    (ha : 0 < a) (hL : 0 < length) (t δ : ℝ) (hδ : 0 < δ)
    (ht : δ ≤ ‖(t : UnitAddCircle)‖) :
    ‖cellPhaseAverage a start length t‖ ≤ 1 / (2 * (length : ℝ) * a * δ) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hLR : 0 < (length : ℝ) := by exact_mod_cast hL
  exact (cellPhaseAverage_far start ha hL t (hδ.trans_le ht)).trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity)))

theorem cellPhaseAverage_near_rational (start : ℕ) {a length : ℕ}
    (ha : 0 < a) (hL : 0 < length) (q : ℚ) (hd : 1 < q.den)
    (β : ℝ) (hβ : |β| ≤ 1 / (2 * (q.den : ℝ))) :
    ‖cellPhaseAverage a start length ((q : ℝ) + β)‖ ≤
      (q.den : ℝ) / ((length : ℝ) * a) := by
  have hdR : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hnorm := circle_norm_rational_unit_perturbation q (a := 1)
    (Nat.coprime_one_left _) hd β (by simpa only [Nat.cast_one, one_mul] using hβ)
  simp only [Nat.cast_one, one_mul] at hnorm
  have h := cellPhaseAverage_of_norm_lower start ha hL ((q : ℝ) + β)
    (1 / (2 * (q.den : ℝ))) (by positivity) hnorm
  convert h using 1
  field_simp

theorem unitExp_nat_mul_add_int (a : ℕ) (t : ℝ) (n : ℤ) :
    unitExp ((a : ℝ) * (t + n)) = unitExp ((a : ℝ) * t) := by
  rw [mul_add, unitExp_add]
  have hprod : (a : ℝ) * n = ((a : ℤ) * n : ℤ) := by push_cast; rfl
  rw [hprod, unitExp_int, mul_one]

theorem gridPhaseAverage_add_int (a start length : ℕ) (t : ℝ) (n : ℤ) :
    gridPhaseAverage a start length (t + n) = gridPhaseAverage a start length t := by
  unfold gridPhaseAverage
  simp only [unitExp_nat_mul_add_int]

theorem cellPhaseAverage_add_int (a start length : ℕ) (t : ℝ) (n : ℤ) :
    cellPhaseAverage a start length (t + n) = cellPhaseAverage a start length t := by
  unfold cellPhaseAverage
  simp only [unitExp_nat_mul_add_int]

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def blockMass (E : Finset ℕ) (c : ℝ) : ℝ := c * E.card

noncomputable def blockGridFourier (E : Finset ℕ) (c : ℝ) (start length : ℕ) (t : ℝ) : ℂ :=
  (c : ℂ) * ∑ a ∈ E, gridPhaseAverage a start length t

noncomputable def blockCellFourier (E : Finset ℕ) (c : ℝ) (start length : ℕ) (t : ℝ) : ℂ :=
  (c : ℂ) * ∑ a ∈ E, cellPhaseAverage a start length t

theorem norm_weighted_sum_le {κ : Type*} (S : Finset κ) (f : κ → ℂ)
    {c C : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, ‖f i‖ ≤ C) :
    ‖(c : ℂ) * ∑ i ∈ S, f i‖ ≤ c * S.card * C := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, C := Finset.sum_le_sum hf
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem blockGridFourier_near_rational (E : Finset ℕ) {c D : ℝ} (hc : 0 ≤ c)
    (hE : ∀ a ∈ E, Rough D a) (start : ℕ) {length : ℕ} (hL : 0 < length)
    (q : ℚ) (hd : 1 < q.den) (hden : (q.den : ℝ) ≤ D) (β : ℝ)
    (hβ : ∀ a ∈ E, |(a : ℝ) * β| ≤ 1 / (2 * (q.den : ℝ))) :
    ‖blockGridFourier E c start length ((q : ℝ) + β)‖ ≤
      blockMass E c * (q.den : ℝ) / length := by
  unfold blockGridFourier blockMass
  have h := norm_weighted_sum_le E
    (fun a => gridPhaseAverage a start length ((q : ℝ) + β)) hc
    (fun a ha => gridPhaseAverage_near_rational (hE a ha) hL start q hd hden β (hβ a ha))
  simpa only [mul_div_assoc] using h

theorem blockCellFourier_far (E : Finset ℕ) {c X δ : ℝ} (hc : 0 ≤ c)
    (hX : 0 < X) (hE : ∀ a ∈ E, X ≤ (a : ℝ)) (start : ℕ)
    {length : ℕ} (hL : 0 < length) (t : ℝ) (hδ : 0 < δ)
    (ht : δ ≤ ‖(t : UnitAddCircle)‖) :
    ‖blockCellFourier E c start length t‖ ≤
      blockMass E c / (2 * (length : ℝ) * X * δ) := by
  have hLR : 0 < (length : ℝ) := by exact_mod_cast hL
  unfold blockCellFourier blockMass
  have h := norm_weighted_sum_le E (fun a => cellPhaseAverage a start length t) hc
    (C := 1 / (2 * (length : ℝ) * X * δ)) (fun a ha => by
      have haR : 0 < (a : ℝ) := hX.trans_le (hE a ha)
      have haN : 0 < a := by exact_mod_cast haR
      exact (cellPhaseAverage_of_norm_lower start haN hL t δ hδ ht).trans
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE a ha) (by positivity)) hδ.le)))
  simpa only [div_eq_mul_inv, one_mul] using h

theorem blockGridFourier_small_phase (E : Finset ℕ) {c X : ℝ} (hc : 0 ≤ c)
    (hX : 0 < X) (hE : ∀ a ∈ E, X ≤ (a : ℝ)) (start : ℕ)
    {length : ℕ} (hL : 0 < length) (t : ℝ) (ht : 0 < |t|)
    (hsmall : ∀ a ∈ E, (a : ℝ) * |t| ≤ 1 / 2) :
    ‖blockGridFourier E c start length t‖ ≤
      blockMass E c / (2 * (length : ℝ) * X * |t|) := by
  have hLR : 0 < (length : ℝ) := by exact_mod_cast hL
  unfold blockGridFourier blockMass
  have h := norm_weighted_sum_le E (fun a => gridPhaseAverage a start length t) hc
    (C := 1 / (2 * (length : ℝ) * X * |t|)) (fun a ha => by
      have haR : 0 < (a : ℝ) := hX.trans_le (hE a ha)
      have haN : 0 < a := by exact_mod_cast haR
      exact (gridPhaseAverage_small_phase start haN hL t ht (hsmall a ha)).trans
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE a ha) (by positivity)) ht.le)))
  simpa only [div_eq_mul_inv, one_mul] using h

theorem blockGridCellFourier_close (E : Finset ℕ) {c A : ℝ} (hc : 0 ≤ c)
    (hE : ∀ a ∈ E, 0 < a ∧ (a : ℝ) ≤ A) (start : ℕ)
    {length : ℕ} (hL : 0 < length) (t : ℝ) :
    ‖blockGridFourier E c start length t - blockCellFourier E c start length t‖ ≤
      blockMass E c * (2 * Real.pi * A * |t|) := by
  have heq : blockGridFourier E c start length t - blockCellFourier E c start length t =
      (c : ℂ) * ∑ a ∈ E, (gridPhaseAverage a start length t - cellPhaseAverage a start length t) := by
    unfold blockGridFourier blockCellFourier
    rw [Finset.sum_sub_distrib, mul_sub]
  rw [heq]
  apply norm_weighted_sum_le E _ hc
  intro a ha
  exact (cellPhaseAverage_close start (hE a ha).1 hL t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE a ha).2 (by positivity)) (abs_nonneg t))

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem finiteMean_comm {K α β : Type*} [Field K] [Fintype α] [Fintype β] (f : α → β → K) :
    finiteMean (fun x => finiteMean (f x)) = finiteMean (fun y => finiteMean (fun x => f x y)) := by
  simp only [finiteMean, Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card β : K)]

variable {M : ℕ} [NeZero M]

noncomputable def cyclicPointMass (n x : ZMod M) : ℝ := if x = n then 1 else 0

theorem cyclicPointMass_mean (n : ZMod M) :
    finiteMean (cyclicPointMass n) = 1 / (M : ℝ) := by
  simp [finiteMean, cyclicPointMass, ZMod.card]

theorem cyclicFourier_pointMass (n k : ZMod M) :
    cyclicFourier (fun x => (cyclicPointMass n x : ℂ)) k =
      (M : ℂ)⁻¹ * ZMod.stdAddChar (-(n * k)) := by
  unfold cyclicFourier
  congr 1
  simp [ZMod.dft_apply, cyclicPointMass, apply_ite]

theorem cyclicFourier_natPointMass (n : ℕ) (k : ZMod M) :
    cyclicFourier (fun x => (cyclicPointMass (n : ZMod M) x : ℂ)) k =
      (M : ℂ)⁻¹ * unitExp ((n : ℝ) * cyclicFrequency k) := by
  rw [cyclicFourier_pointMass]
  have h := cyclicCharacter_integer (n : ℤ) k
  simpa only [Int.cast_natCast] using congrArg (fun z => (M : ℂ)⁻¹ * z) h

theorem cyclicFourier_mean {Ω : Type*} [Fintype Ω] (f : Ω → ZMod M → ℂ) (k : ZMod M) :
    cyclicFourier (fun x => finiteMean (fun ω => f ω x)) k =
      finiteMean (fun ω => cyclicFourier (f ω) k) := by
  calc
    _ = finiteMean (fun x => finiteMean (fun ω => f ω x * ZMod.stdAddChar (-(x * k)))) := by
      simp only [cyclicFourier_asMean, finiteMean_mul_const]
    _ = finiteMean (fun ω => finiteMean (fun x => f ω x * ZMod.stdAddChar (-(x * k)))) :=
      finiteMean_comm _
    _ = _ := by simp only [cyclicFourier_asMean]

noncomputable def cyclicSetDensity (E : Finset ℕ) (w : ℝ) (x : ZMod M) : ℝ :=
  w * ∑ a ∈ E, cyclicPointMass (a : ZMod M) x

noncomputable def cyclicGridDensity (E : Finset ℕ) (w : ℝ) (start length : ℕ) (x : ZMod M) : ℝ :=
  w * ∑ a ∈ E, finiteMean (fun k : Fin length =>
    cyclicPointMass ((2 * a * (start + k.val) : ℕ) : ZMod M) x)

noncomputable def cyclicCellDensity (E : Finset ℕ) (w : ℝ) (start length : ℕ) (x : ZMod M) : ℝ :=
  w * ∑ a ∈ E, finiteMean (fun k : Fin length => finiteMean (fun j : Fin a =>
    cyclicPointMass ((2 * (a * (start + k.val) + j.val) : ℕ) : ZMod M) x))

theorem cyclicSetDensity_fourier (E : Finset ℕ) (w : ℝ) (k : ZMod M) :
    cyclicFourier (fun x => (cyclicSetDensity E w x : ℂ)) k =
      ((w / M : ℝ) : ℂ) * ∑ a ∈ E, unitExp ((a : ℝ) * cyclicFrequency k) := by
  have hfun : (fun x : ZMod M => (cyclicSetDensity E w x : ℂ)) =
      fun x => (w : ℂ) * ∑ a ∈ E, (cyclicPointMass (a : ZMod M) x : ℂ) := by
    funext x
    unfold cyclicSetDensity
    push_cast
    rfl
  rw [hfun, cyclicFourier_const_mul, cyclicFourier_sum]
  simp only [cyclicFourier_natPointMass, ← Finset.mul_sum]
  push_cast
  ring

theorem cyclicGridDensity_fourier (E : Finset ℕ) (w : ℝ) (start length : ℕ) (k : ZMod M) :
    cyclicFourier (fun x => (cyclicGridDensity E w start length x : ℂ)) k =
      blockGridFourier E (w / M) start length (2 * cyclicFrequency k) := by
  have hfun : (fun x : ZMod M => (cyclicGridDensity E w start length x : ℂ)) =
      fun x => (w : ℂ) * ∑ a ∈ E, finiteMean (fun j : Fin length =>
        (cyclicPointMass ((2 * a * (start + j.val) : ℕ) : ZMod M) x : ℂ)) := by
    funext x
    unfold cyclicGridDensity finiteMean
    push_cast
    rfl
  rw [hfun, cyclicFourier_const_mul, cyclicFourier_sum]
  simp only [cyclicFourier_mean, cyclicFourier_natPointMass, finiteMean_const_mul,
    ← Finset.mul_sum]
  have hphase (a : ℕ) (j : Fin length) :
      ((2 * a * (start + j.val) : ℕ) : ℝ) * cyclicFrequency k =
        ((a * (start + j.val) : ℕ) : ℝ) * (2 * cyclicFrequency k) := by
    push_cast
    ring
  simp only [hphase]
  unfold blockGridFourier gridPhaseAverage
  push_cast
  ring

theorem cyclicCellDensity_fourier (E : Finset ℕ) (w : ℝ) (start length : ℕ) (k : ZMod M) :
    cyclicFourier (fun x => (cyclicCellDensity E w start length x : ℂ)) k =
      blockCellFourier E (w / M) start length (2 * cyclicFrequency k) := by
  have hfun : (fun x : ZMod M => (cyclicCellDensity E w start length x : ℂ)) =
      fun x => (w : ℂ) * ∑ a ∈ E, finiteMean (fun i : Fin length => finiteMean (fun j : Fin a =>
        (cyclicPointMass ((2 * (a * (start + i.val) + j.val) : ℕ) : ZMod M) x : ℂ))) := by
    funext x
    unfold cyclicCellDensity finiteMean
    push_cast
    rfl
  rw [hfun, cyclicFourier_const_mul, cyclicFourier_sum]
  simp only [cyclicFourier_mean, cyclicFourier_natPointMass, finiteMean_const_mul,
    ← Finset.mul_sum]
  have hphase (a : ℕ) (i : Fin length) (j : Fin a) :
      ((2 * (a * (start + i.val) + j.val) : ℕ) : ℝ) * cyclicFrequency k =
        ((a * (start + i.val) + j.val : ℕ) : ℝ) * (2 * cyclicFrequency k) := by
    push_cast
    ring
  simp only [hphase]
  unfold blockCellFourier cellPhaseAverage
  push_cast
  ring

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem rough_smooth_product_unique {D : ℝ} {a b d e : ℕ}
    (ha : Rough D a) (hb : Rough D b) (hd : Smooth D d) (he : Smooth D e)
    (ha0 : 0 < a) (hb0 : 0 < b) (hprod : d * a = e * b) : a = b ∧ d = e := by
  have hab := rough_factor_unique ha hb hd he ha0 hb0 hprod
  refine ⟨hab, ?_⟩
  apply mul_right_cancel₀ ha0.ne'
  simpa only [← hab] using hprod

theorem rough_smooth_pairs_injective {D : ℝ} (E K : Finset ℕ)
    (hrough : ∀ a ∈ E, Rough D a) (hpos : ∀ a ∈ E, 0 < a)
    (hsmooth : ∀ k ∈ K, Smooth D k) :
    Set.InjOn (fun p : ℕ × ℕ => p.2 * p.1) (E ×ˢ K : Finset (ℕ × ℕ)) := by
  intro x hx y hy hxy
  obtain ⟨hxE, hxK⟩ := Finset.mem_product.mp hx
  obtain ⟨hyE, hyK⟩ := Finset.mem_product.mp hy
  obtain ⟨hfirst, hsecond⟩ := rough_smooth_product_unique
    (hrough x.1 hxE) (hrough y.1 hyE) (hsmooth x.2 hxK) (hsmooth y.2 hyK)
    (hpos x.1 hxE) (hpos y.1 hyE) hxy
  exact Prod.ext hfirst hsecond

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {M : ℕ}

theorem cyclicPointMass_nonneg (n x : ZMod M) : 0 ≤ cyclicPointMass n x := by
  unfold cyclicPointMass
  split_ifs <;> norm_num

theorem cyclicSetDensity_nonneg (E : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) (x : ZMod M) :
    0 ≤ cyclicSetDensity E w x := by
  exact mul_nonneg hw (Finset.sum_nonneg (fun a _ => cyclicPointMass_nonneg _ _))

theorem cyclicGridDensity_nonneg (E : Finset ℕ) {w : ℝ} (hw : 0 ≤ w)
    (start length : ℕ) (x : ZMod M) : 0 ≤ cyclicGridDensity E w start length x := by
  exact mul_nonneg hw (Finset.sum_nonneg (fun a _ =>
    finiteMean_nonneg (fun _ => cyclicPointMass_nonneg _ _)))

theorem cyclicCellDensity_nonneg (E : Finset ℕ) {w : ℝ} (hw : 0 ≤ w)
    (start length : ℕ) (x : ZMod M) : 0 ≤ cyclicCellDensity E w start length x := by
  exact mul_nonneg hw (Finset.sum_nonneg (fun a _ =>
    finiteMean_nonneg (fun _ => finiteMean_nonneg (fun _ => cyclicPointMass_nonneg _ _))))

theorem cyclicSetDensity_zero (E : Finset ℕ) (w : ℝ) (x : ZMod M)
    (h : ∀ a ∈ E, x ≠ (a : ZMod M)) : cyclicSetDensity E w x = 0 := by
  unfold cyclicSetDensity
  have hz : ∀ a ∈ E, cyclicPointMass (a : ZMod M) x = 0 := by
    intro a ha
    simp only [cyclicPointMass, ite_eq_right (h a ha)]
  rw [Finset.sum_eq_zero hz, mul_zero]

theorem cyclicSetDensity_support (E : Finset ℕ) (w : ℝ) (x : ZMod M)
    (hx : cyclicSetDensity E w x ≠ 0) : ∃ a ∈ E, x = (a : ZMod M) := by
  classical
  by_contra h
  apply hx
  apply cyclicSetDensity_zero
  intro a ha hxa
  exact h ⟨a, ha, hxa⟩

theorem cyclicGridDensity_zero (E : Finset ℕ) (w : ℝ) (start length : ℕ) (x : ZMod M)
    (h : ∀ a ∈ E, ∀ k : Fin length, x ≠ ((2 * a * (start + k.val) : ℕ) : ZMod M)) :
    cyclicGridDensity E w start length x = 0 := by
  unfold cyclicGridDensity
  have hz : ∀ a ∈ E, finiteMean (fun k : Fin length =>
      cyclicPointMass ((2 * a * (start + k.val) : ℕ) : ZMod M) x) = 0 := by
    intro a ha
    have hpoint (k : Fin length) :
        cyclicPointMass ((2 * a * (start + k.val) : ℕ) : ZMod M) x = 0 := by
      simp only [cyclicPointMass, ite_eq_right (h a ha k)]
    simp only [hpoint, finiteMean_zero]
  rw [Finset.sum_eq_zero hz, mul_zero]

theorem cyclicGridDensity_support (E : Finset ℕ) (w : ℝ) (start length : ℕ) (x : ZMod M)
    (hx : cyclicGridDensity E w start length x ≠ 0) :
    ∃ a ∈ E, ∃ k : Fin length, x = ((2 * a * (start + k.val) : ℕ) : ZMod M) := by
  classical
  by_contra h
  apply hx
  apply cyclicGridDensity_zero
  intro a ha k hxa
  exact h ⟨a, ha, k, hxa⟩

theorem nat_eq_of_cyclic_eq {a b : ℕ} (ha : a < M) (hb : b < M)
    (hab : (a : ZMod M) = (b : ZMod M)) : a = b := by
  have h := congrArg ZMod.val hab
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using h

theorem rough_grid_correlation_zero [NeZero M] {A : Set ℕ} (hA : PropertyP A) (E T : Finset ℕ)
    (hE : ∀ a ∈ E, a ∈ A) (hT : ∀ n ∈ T, n ∈ A) (D : ℝ)
    (hrough : ∀ n ∈ T, Rough D n) (start length : ℕ) (hstart : 1 < start)
    (hsmooth : ∀ k : Fin length, Smooth D (start + k.val))
    (hless : ∀ a ∈ E, ∀ n ∈ T, a < n)
    (hsum : ∀ n ∈ T, ∀ m ∈ T, n + m < M)
    (hgrid : ∀ a ∈ E, ∀ k : Fin length, 2 * a * (start + k.val) < M)
    (wt wb : ℝ) :
    cyclicCorrelation (fun x : ZMod M => (cyclicSetDensity T wt x : ℂ))
      (fun x => (cyclicSetDensity T wt x : ℂ))
      (fun x => (cyclicGridDensity E wb start length x : ℂ)) = 0 := by
  have hpoint (x y : ZMod M) :
      (cyclicSetDensity T wt x : ℂ) * (cyclicSetDensity T wt y : ℂ) *
        (cyclicGridDensity E wb start length (x + y) : ℂ) = 0 := by
    by_cases hx : cyclicSetDensity T wt x = 0
    · simp only [hx, Complex.ofReal_zero, zero_mul]
    by_cases hy : cyclicSetDensity T wt y = 0
    · simp only [hy, Complex.ofReal_zero, mul_zero, zero_mul]
    by_cases hb : cyclicGridDensity E wb start length (x + y) = 0
    · simp only [hb, Complex.ofReal_zero, mul_zero]
    obtain ⟨n, hn, hxn⟩ := cyclicSetDensity_support T wt x hx
    obtain ⟨m, hm, hym⟩ := cyclicSetDensity_support T wt y hy
    obtain ⟨a, ha, k, hprod⟩ := cyclicGridDensity_support E wb start length (x + y) hb
    have hcast : ((n + m : ℕ) : ZMod M) = ((2 * a * (start + k.val) : ℕ) : ZMod M) := by
      simpa only [Nat.cast_add, hxn, hym] using hprod
    have heq := nat_eq_of_cyclic_eq (hsum n hn m hm) (hgrid a ha k) hcast
    have hforbid := forbidden_smooth_multiple_sum hA (hE a ha) (hT n hn) (hT m hm)
      (hless a ha n hn) (hless a ha m hm) (by omega : 1 < start + k.val)
      (hrough n hn) (hsmooth k)
    apply False.elim
    apply hforbid
    calc
      n + m = 2 * a * (start + k.val) := heq
      _ = 2 * (start + k.val) * a := by ring
  simp only [cyclicCorrelation, hpoint, finiteMean_zero]

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {M : ℕ}

theorem finiteMean_pointMass_lower {Ω : Type*} [Fintype Ω] (f : Ω → ZMod M)
    (x : ZMod M) (hx : ∃ i, f i = x) :
    1 / (Fintype.card Ω : ℝ) ≤ finiteMean (fun i => cyclicPointMass (f i) x) := by
  obtain ⟨i, hi⟩ := hx
  have hsingle := Finset.single_le_sum
    (fun j _ => cyclicPointMass_nonneg (f j) x) (Finset.mem_univ i)
  have hval : cyclicPointMass (f i) x = 1 := by simp [cyclicPointMass, hi]
  rw [hval] at hsingle
  exact div_le_div_of_nonneg_right hsingle (Nat.cast_nonneg _)

theorem finiteMean_pointMass_upper {Ω : Type*} [Fintype Ω] (f : Ω → ZMod M)
    (hf : Function.Injective f) (x : ZMod M) :
    finiteMean (fun i => cyclicPointMass (f i) x) ≤ 1 / (Fintype.card Ω : ℝ) := by
  classical
  have hsum : (∑ i, cyclicPointMass (f i) x) ≤ 1 := by
    by_cases hx : ∃ i, f i = x
    · obtain ⟨i, hi⟩ := hx
      have heq : (∑ j, cyclicPointMass (f j) x) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [cyclicPointMass, hi]
        · intro j _ hji
          have hne : x ≠ f j := by
            intro hxj
            exact hji (hf (hxj.symm.trans hi.symm))
          simp only [cyclicPointMass, ite_eq_right hne]
        · simp
      exact heq.le
    · have hz : ∀ i, cyclicPointMass (f i) x = 0 := by
        intro i
        have hne : x ≠ f i := fun h => hx ⟨i, h.symm⟩
        simp only [cyclicPointMass, ite_eq_right hne]
      simp only [hz, Finset.sum_const_zero, zero_le_one]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

theorem cellPointMean_eq_interval (a start length : ℕ) (x : ZMod M) :
    finiteMean (fun i : Fin length => finiteMean (fun j : Fin a =>
      cyclicPointMass ((2 * (a * (start + i.val) + j.val) : ℕ) : ZMod M) x)) =
      finiteMean (fun n : Fin (length * a) =>
        cyclicPointMass ((2 * (a * start + n.val) : ℕ) : ZMod M) x) := by
  rw [← finiteMean_product]
  have h := finiteMean_equiv (finProdFinEquiv : Fin length × Fin a ≃ Fin (length * a))
    (fun n => cyclicPointMass ((2 * (a * start + n.val) : ℕ) : ZMod M) x)
  rw [← h]
  congr 1
  funext p
  change cyclicPointMass ((2 * (a * (start + p.1.val) + p.2.val) : ℕ) : ZMod M) x =
    cyclicPointMass ((2 * (a * start + (p.2.val + a * p.1.val)) : ℕ) : ZMod M) x
  congr 1
  push_cast
  ring

theorem cellPointMean_lower (a start length ℓ : ℕ) (hlo : a * start ≤ ℓ)
    (hhi : ℓ < a * (start + length)) :
    1 / ((length * a : ℕ) : ℝ) ≤
      finiteMean (fun i : Fin length => finiteMean (fun j : Fin a =>
        cyclicPointMass ((2 * (a * (start + i.val) + j.val) : ℕ) : ZMod M)
          ((2 * ℓ : ℕ) : ZMod M))) := by
  have hn : ℓ - a * start < length * a := by
    rw [Nat.mul_add, Nat.mul_comm a length] at hhi
    omega
  let n : Fin (length * a) := ⟨ℓ - a * start, hn⟩
  have hnval : a * start + n.val = ℓ := Nat.add_sub_of_le hlo
  rw [cellPointMean_eq_interval]
  simpa only [Fintype.card_fin] using finiteMean_pointMass_lower
    (fun i : Fin (length * a) => ((2 * (a * start + i.val) : ℕ) : ZMod M))
    ((2 * ℓ : ℕ) : ZMod M) ⟨n, by rw [hnval]⟩

theorem cellPointMean_upper (a start length : ℕ) (x : ZMod M)
    (hbound : ∀ n : Fin (length * a), 2 * (a * start + n.val) < M) :
    finiteMean (fun i : Fin length => finiteMean (fun j : Fin a =>
      cyclicPointMass ((2 * (a * (start + i.val) + j.val) : ℕ) : ZMod M) x)) ≤
      1 / ((length * a : ℕ) : ℝ) := by
  have hinj : Function.Injective
      (fun i : Fin (length * a) => ((2 * (a * start + i.val) : ℕ) : ZMod M)) := by
    intro i j hij
    have hnat := nat_eq_of_cyclic_eq (hbound i) (hbound j) hij
    apply Fin.ext
    omega
  rw [cellPointMean_eq_interval]
  simpa only [Fintype.card_fin] using finiteMean_pointMass_upper _ hinj x

theorem cyclicCellDensity_lower (E : Finset ℕ) {w A : ℝ} (hw : 0 ≤ w)
    (hE : ∀ a ∈ E, 0 < a ∧ (a : ℝ) ≤ A) (start : ℕ) {length : ℕ} (hL : 0 < length)
    (ℓ : ℕ) (hwindow : ∀ a ∈ E, a * start ≤ ℓ ∧ ℓ < a * (start + length)) :
    blockMass E w / ((length : ℝ) * A) ≤ cyclicCellDensity E w start length ((2 * ℓ : ℕ) : ZMod M) := by
  have hLR : 0 < (length : ℝ) := by exact_mod_cast hL
  have heach (a : ℕ) (ha : a ∈ E) :
      1 / ((length : ℝ) * A) ≤ finiteMean (fun i : Fin length => finiteMean (fun j : Fin a =>
        cyclicPointMass ((2 * (a * (start + i.val) + j.val) : ℕ) : ZMod M)
          ((2 * ℓ : ℕ) : ZMod M))) := by
    have haR : 0 < (a : ℝ) := by exact_mod_cast (hE a ha).1
    have hlow := cellPointMean_lower (M := M) a start length ℓ (hwindow a ha).1 (hwindow a ha).2
    rw [Nat.cast_mul] at hlow
    exact (one_div_le_one_div_of_le (mul_pos hLR haR)
      (mul_le_mul_of_nonneg_left (hE a ha).2 hLR.le)).trans hlow
  calc
    _ = w * ∑ _a ∈ E, (1 / ((length : ℝ) * A)) := by
      simp only [blockMass, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum heach) hw

theorem cyclicCellDensity_upper (E : Finset ℕ) {w X : ℝ} (hw : 0 ≤ w) (hX : 0 < X)
    (hE : ∀ a ∈ E, X ≤ (a : ℝ)) (start : ℕ) {length : ℕ} (hL : 0 < length)
    (hbound : ∀ a ∈ E, ∀ n : Fin (length * a), 2 * (a * start + n.val) < M) (x : ZMod M) :
    cyclicCellDensity E w start length x ≤ blockMass E w / ((length : ℝ) * X) := by
  have hLR : 0 < (length : ℝ) := by exact_mod_cast hL
  have heach (a : ℕ) (ha : a ∈ E) :
      finiteMean (fun i : Fin length => finiteMean (fun j : Fin a =>
        cyclicPointMass ((2 * (a * (start + i.val) + j.val) : ℕ) : ZMod M) x)) ≤
          1 / ((length : ℝ) * X) := by
    have hupper := cellPointMean_upper a start length x (hbound a ha)
    rw [Nat.cast_mul] at hupper
    exact hupper.trans (one_div_le_one_div_of_le (mul_pos hLR hX)
      (mul_le_mul_of_nonneg_left (hE a ha) hLR.le))
  calc
    _ ≤ w * ∑ _a ∈ E, (1 / ((length : ℝ) * X)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum heach) hw
    _ = _ := by
      simp only [blockMass, Finset.sum_const, nsmul_eq_mul]
      ring

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {M : ℕ} [NeZero M]

theorem cyclicSetDensity_mean (E : Finset ℕ) (w : ℝ) :
    finiteMean (cyclicSetDensity (M := M) E w) = blockMass E (w / M) := by
  unfold cyclicSetDensity
  rw [finiteMean_const_mul, finiteMean_sum]
  simp only [cyclicPointMass_mean, Finset.sum_const, nsmul_eq_mul, blockMass]
  ring

theorem cyclicGridDensity_mean (E : Finset ℕ) (w : ℝ) (start : ℕ) {length : ℕ}
    (hL : 0 < length) :
    finiteMean (cyclicGridDensity (M := M) E w start length) = blockMass E (w / M) := by
  let : NeZero length := ⟨hL.ne'⟩
  have hinner (a : ℕ) : finiteMean (fun x : ZMod M => finiteMean (fun j : Fin length =>
      cyclicPointMass ((2 * a * (start + j.val) : ℕ) : ZMod M) x)) = 1 / (M : ℝ) := by
    rw [finiteMean_comm]
    simp only [cyclicPointMass_mean, finiteMean_const]
  unfold cyclicGridDensity
  rw [finiteMean_const_mul, finiteMean_sum]
  simp only [hinner, Finset.sum_const, nsmul_eq_mul, blockMass]
  ring

theorem cyclicCellDensity_mean (E : Finset ℕ) (w : ℝ) (hE : ∀ a ∈ E, 0 < a)
    (start : ℕ) {length : ℕ} (hL : 0 < length) :
    finiteMean (cyclicCellDensity (M := M) E w start length) = blockMass E (w / M) := by
  let : NeZero length := ⟨hL.ne'⟩
  have hinner (a : ℕ) (ha : a ∈ E) :
      finiteMean (fun x : ZMod M => finiteMean (fun i : Fin length => finiteMean (fun j : Fin a =>
        cyclicPointMass ((2 * (a * (start + i.val) + j.val) : ℕ) : ZMod M) x))) =
          1 / (M : ℝ) := by
    let : NeZero a := ⟨(hE a ha).ne'⟩
    have hsecond (i : Fin length) :
        finiteMean (fun x : ZMod M => finiteMean (fun j : Fin a =>
          cyclicPointMass ((2 * (a * (start + i.val) + j.val) : ℕ) : ZMod M) x)) =
            1 / (M : ℝ) := by
      rw [finiteMean_comm]
      simp only [cyclicPointMass_mean, finiteMean_const]
    rw [finiteMean_comm]
    simp only [hsecond, finiteMean_const]
  unfold cyclicCellDensity
  rw [finiteMean_const_mul, finiteMean_sum]
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_const, nsmul_eq_mul, blockMass]
  ring

theorem cyclic_real_l2_bound (f : ZMod M → ℝ) (C : ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hfC : ∀ x, f x ≤ C) :
    finiteLqNorm Finset.univ (cyclicFourier (fun x => (f x : ℂ))) 2 ≤
      Real.sqrt (C * finiteMean f) := by
  unfold finiteLqNorm
  simp only [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, cyclicFourier_parseval, ← finiteMean_const_mul]
  apply Real.sqrt_le_sqrt
  apply finiteMean_mono
  intro x
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [hf0 x, hfC x]

theorem cyclic_real_lq_bound (f : ZMod M → ℝ) (C : ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hfC : ∀ x, f x ≤ C) {q : ℝ} (hq : 2 < q) :
    finiteLqNorm Finset.univ (cyclicFourier (fun x => (f x : ℂ))) q ≤
      Real.sqrt (C * finiteMean f) := by
  exact (finiteLqNorm_mono_exponent Finset.univ (cyclicFourier (fun x => (f x : ℂ)))
    (by norm_num : (0 : ℝ) < 2) hq).trans (cyclic_real_l2_bound f C hf0 hfC)

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem finiteFourierSum_filter_nonzero (T : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) :
    finiteFourierSum (T.filter (fun n => b n ≠ 0)) b x = finiteFourierSum T b x := by
  classical
  unfold finiteFourierSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hb : b n = 0 <;> simp [hb]

theorem coefficientEnergy_filter_nonzero {κ : Type*} (T : Finset κ) (b : κ → ℂ) :
    coefficientEnergy (T.filter (fun n => b n ≠ 0)) b = coefficientEnergy T b := by
  classical
  unfold coefficientEnergy
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hb : b n = 0 <;> simp [hb]

theorem sifted_coefficient_support_restriction {ι κ : Type*} [Fintype ι] (m : ι → ℕ)
    (S : Finset κ) (a : κ → ℝ) (T : Finset ℤ) (b : ℤ → ℂ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 2 < q) (N δ z : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hsifted : ∀ n ∈ T, b n ≠ 0 → ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ i ∈ S, ‖finiteFourierSum T b (a i)‖ ^ q) ^ (1 / q) ≤
      (restrictionMomentConstant q) ^ (1 / q) *
        Real.sqrt (((N + δ⁻¹) / sieveMass m z) * coefficientEnergy T b) := by
  classical
  have h := sifted_restriction_lq m S a (T.filter (fun n => b n ≠ 0)) b
    hprime hcop q hq N δ z hδ hz hN
    (fun n hn => hinterval n (Finset.mem_filter.mp hn).1)
    (fun n hn => hsifted n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2)
    hsep
  simpa only [finiteFourierSum_filter_nonzero, coefficientEnergy_filter_nonzero] using h

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {M : ℕ} [NeZero M]

noncomputable def cyclicIntegerDomain : Finset ℤ :=
  Finset.univ.image (fun x : ZMod M => (x.val : ℤ))

theorem cyclicIntegerDomain_sum {K : Type*} [AddCommMonoid K] (f : ℤ → K) :
    (∑ n ∈ cyclicIntegerDomain (M := M), f n) = ∑ x : ZMod M, f x.val := by
  unfold cyclicIntegerDomain
  rw [Finset.sum_image]
  intro x _ y _ hxy
  apply ZMod.val_injective M
  change (x.val : ℤ) = (y.val : ℤ) at hxy
  exact_mod_cast hxy

theorem cyclicIntegerDomain_interval {n : ℤ} (hn : n ∈ cyclicIntegerDomain (M := M)) :
    0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ M := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
  exact ⟨by positivity, by exact_mod_cast (ZMod.val_lt x).le⟩

theorem cyclicIntegerDomain_energy (f : ZMod M → ℂ) :
    coefficientEnergy (cyclicIntegerDomain (M := M)) (fun n => f (n : ZMod M)) =
      (M : ℝ) * finiteMean (fun x => ‖f x‖ ^ 2) := by
  unfold coefficientEnergy
  rw [cyclicIntegerDomain_sum]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold finiteMean
  rw [ZMod.card]
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp

theorem cyclicIntegerDomain_fourier (f : ZMod M → ℂ) (k : ZMod M) :
    finiteFourierSum (cyclicIntegerDomain (M := M)) (fun n => f (n : ZMod M))
      (cyclicFrequency k) = (M : ℂ) * cyclicFourier f k := by
  unfold finiteFourierSum
  rw [cyclicIntegerDomain_sum, ← cyclicFourier_unscaled]
  apply Finset.sum_congr rfl
  intro x _
  have hchar : ZMod.stdAddChar (-(x * k)) = unitExp ((x.val : ℝ) * cyclicFrequency k) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using cyclicCharacter_integer (x.val : ℤ) k
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hchar]
  rw [mul_comm (cyclicFrequency k)]

theorem cyclic_function_sifted_restriction {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (f : ZMod M → ℂ) (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 2 < q) (z : ℝ) (hz : 1 < z) (hzM : z ^ 4 ≤ M)
    (hsifted : ∀ x, f x ≠ 0 → ∀ i, (x.val : ZMod (m i)) ≠ 0) :
    finiteLqNorm Finset.univ (cyclicFourier f) q ≤
      (restrictionMomentConstant q) ^ (1 / q) *
        Real.sqrt ((2 / sieveMass m z) * finiteMean (fun x => ‖f x‖ ^ 2)) := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hq0 : 0 < q := by linarith
  have h := sifted_coefficient_support_restriction m Finset.univ cyclicFrequency
    (cyclicIntegerDomain (M := M)) (fun n => f (n : ZMod M)) hprime hcop q hq
    (M : ℝ) (1 / M) z (one_div_pos.mpr hM) hz hzM
    (fun _ hn => cyclicIntegerDomain_interval hn)
    (fun n hn hfn => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hfn ⊢
      exact hsifted x hfn)
    (fun i _ j _ hij => cyclicFrequency_separated hij)
  change finiteLqNorm Finset.univ
    (fun k => finiteFourierSum (cyclicIntegerDomain (M := M)) (fun n => f (n : ZMod M))
      (cyclicFrequency k)) q ≤ _ at h
  have hfun : (fun k => finiteFourierSum (cyclicIntegerDomain (M := M))
      (fun n => f (n : ZMod M)) (cyclicFrequency k)) =
        fun k => (M : ℂ) * cyclicFourier f k := funext (cyclicIntegerDomain_fourier f)
  rw [hfun, finiteLqNorm_const_mul Finset.univ _ _ hq0, Complex.norm_natCast,
    cyclicIntegerDomain_energy] at h
  simp only [one_div, inv_inv] at h
  have hradicand : (((M : ℝ) + M) / sieveMass m z) *
      ((M : ℝ) * finiteMean (fun x => ‖f x‖ ^ 2)) =
        (M : ℝ) ^ 2 * ((2 / sieveMass m z) * finiteMean (fun x => ‖f x‖ ^ 2)) := by ring
  rw [hradicand, Real.sqrt_mul (sq_nonneg (M : ℝ)), Real.sqrt_sq_eq_abs,
    abs_of_pos hM] at h
  apply (mul_le_mul_iff_right₀ hM).mp
  simpa only [one_div, mul_left_comm] using h

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {M : ℕ}

theorem sum_pointMass_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ZMod M) (hf : Function.Injective f) (x : ZMod M) :
    (∑ i, cyclicPointMass (f i) x) ≤ 1 := by
  have h := finiteMean_pointMass_upper f hf x
  have hcard : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (div_le_div_iff_of_pos_right hcard).mp h

theorem roughGrid_points_injective (E : Finset ℕ) (D : ℝ)
    (hE : ∀ a ∈ E, Rough D a) (hpos : ∀ a ∈ E, 0 < a) (start length : ℕ)
    (hsmooth : ∀ j : Fin length, Smooth D (2 * (start + j.val)))
    (hbound : ∀ a ∈ E, ∀ j : Fin length, 2 * a * (start + j.val) < M) :
    Function.Injective (fun p : E × Fin length =>
      ((2 * p.1.val * (start + p.2.val) : ℕ) : ZMod M)) := by
  intro x y hxy
  have hnat := nat_eq_of_cyclic_eq (hbound x.1 x.1.property x.2)
    (hbound y.1 y.1.property y.2) hxy
  have hproduct : (2 * (start + x.2.val)) * x.1.val =
      (2 * (start + y.2.val)) * y.1.val := by nlinarith [hnat]
  obtain ⟨ha, hd⟩ := rough_smooth_product_unique (hE x.1 x.1.property) (hE y.1 y.1.property)
    (hsmooth x.2) (hsmooth y.2) (hpos x.1 x.1.property) (hpos y.1 y.1.property) hproduct
  apply Prod.ext
  · exact Subtype.ext ha
  · apply Fin.ext
    omega

theorem cyclicGridDensity_upper_of_injective (E : Finset ℕ) {w : ℝ} (hw : 0 ≤ w)
    (start : ℕ) {length : ℕ} (hL : 0 < length)
    (hinj : Function.Injective (fun p : E × Fin length =>
      ((2 * p.1.val * (start + p.2.val) : ℕ) : ZMod M))) (x : ZMod M) :
    cyclicGridDensity E w start length x ≤ w / length := by
  classical
  by_cases hE : E.Nonempty
  · let : Nonempty E := hE.to_subtype
    let : NeZero length := ⟨hL.ne'⟩
    have hsum := sum_pointMass_le_one _ hinj x
    rw [Fintype.sum_prod_type] at hsum
    rw [Finset.sum_coe_sort (s := E) (f := fun a : ℕ =>
      ∑ j : Fin length, cyclicPointMass ((2 * a * (start + j.val) : ℕ) : ZMod M) x)] at hsum
    have heq : cyclicGridDensity E w start length x =
        (w / length) * ∑ a ∈ E, ∑ j : Fin length,
          cyclicPointMass ((2 * a * (start + j.val) : ℕ) : ZMod M) x := by
      unfold cyclicGridDensity finiteMean
      simp only [Fintype.card_fin]
      rw [← Finset.sum_div, ← mul_div_assoc, div_mul_eq_mul_div]
    rw [heq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum
      (div_nonneg hw (by exact_mod_cast hL.le))
  · have hempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    simp only [hempty, cyclicGridDensity, Finset.sum_empty, mul_zero]
    exact div_nonneg hw (Nat.cast_nonneg length)

theorem roughGrid_sifted_at_prime (E : Finset ℕ) (D H : ℝ)
    (hE : ∀ a ∈ E, Rough D a) (w : ℝ) (start length : ℕ)
    (hsmooth : ∀ j : Fin length, Smooth H (2 * (start + j.val)))
    (hbound : ∀ a ∈ E, ∀ j : Fin length, 2 * a * (start + j.val) < M)
    (p : ℕ) (hp : p.Prime) (hHp : H < p) (hpD : (p : ℝ) ≤ D)
    (x : ZMod M) (hx : cyclicGridDensity E w start length x ≠ 0) :
    (x.val : ZMod p) ≠ 0 := by
  obtain ⟨a, ha, j, hxprod⟩ := cyclicGridDensity_support E w start length x hx
  have hval : x.val = 2 * a * (start + j.val) := by
    rw [hxprod, ZMod.val_natCast_of_lt (hbound a ha j)]
  intro hzero
  have hdiv : p ∣ (2 * (start + j.val)) * a := by
    have hd := (ZMod.natCast_eq_zero_iff x.val p).mp hzero
    rw [hval] at hd
    convert hd using 1
    ring
  rcases hp.dvd_mul.mp hdiv with hmult | hab
  · exact (not_le_of_gt hHp) (hsmooth j p hp hmult)
  · exact (not_lt_of_ge hpD) (hE a ha p hp hab)

theorem roughGrid_restriction [NeZero M] {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (E : Finset ℕ) (D H : ℝ) (hHD : H ≤ D) (hE : ∀ a ∈ E, Rough D a)
    (hpos : ∀ a ∈ E, 0 < a) (w : ℝ) (hw : 0 ≤ w) (start : ℕ)
    {length : ℕ} (hL : 0 < length)
    (hsmooth : ∀ j : Fin length, Smooth H (2 * (start + j.val)))
    (hbound : ∀ a ∈ E, ∀ j : Fin length, 2 * a * (start + j.val) < M)
    (hband : ∀ i, H < m i ∧ (m i : ℝ) ≤ D)
    (q : ℝ) (hq : 2 < q) (z : ℝ) (hz : 1 < z) (hzM : z ^ 4 ≤ M) :
    finiteLqNorm Finset.univ
      (cyclicFourier (fun x : ZMod M => (cyclicGridDensity E w start length x : ℂ))) q ≤
        (restrictionMomentConstant q) ^ (1 / q) *
          Real.sqrt ((2 / sieveMass m z) * ((w / length) * blockMass E (w / M))) := by
  have hsmoothD : ∀ j : Fin length, Smooth D (2 * (start + j.val)) := by
    intro j p hp hdiv
    exact (hsmooth j p hp hdiv).trans hHD
  have hinj := roughGrid_points_injective E D hE hpos start length hsmoothD hbound
  have hupper := cyclicGridDensity_upper_of_injective E hw start hL hinj
  have hrestrict := cyclic_function_sifted_restriction m
    (fun x => (cyclicGridDensity E w start length x : ℂ)) hprime hcop q hq z hz hzM
    (fun x hx i => roughGrid_sifted_at_prime E D H hE w start length hsmooth hbound (m i)
      (hprime i) (hband i).1 (hband i).2 x (by exact_mod_cast hx))
  have henergy : finiteMean (fun x : ZMod M => ‖(cyclicGridDensity E w start length x : ℂ)‖ ^ 2) ≤
      (w / length) * blockMass E (w / M) := by
    calc
      _ ≤ finiteMean (fun x => (w / length) * cyclicGridDensity E w start length x) := by
        apply finiteMean_mono
        intro x
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        nlinarith [cyclicGridDensity_nonneg E hw start length x, hupper x]
      _ = _ := by rw [finiteMean_const_mul, cyclicGridDensity_mean E w start hL]
  have hG := sieveMass_pos (fun i => (hprime i).one_lt) hz
  exact hrestrict.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left henergy (by positivity)))
    (Real.rpow_nonneg (restrictionMomentConstant_pos hq).le _))

end Erdos12Proof
end

section

namespace Erdos12Proof

variable {M : ℕ}

theorem cyclicSetDensity_upper (E : Finset ℕ) {w : ℝ} (hw : 0 ≤ w)
    (hbound : ∀ a ∈ E, a < M) (x : ZMod M) : cyclicSetDensity E w x ≤ w := by
  classical
  by_cases hE : E.Nonempty
  · let : Nonempty E := hE.to_subtype
    have hinj : Function.Injective (fun a : E => (a.val : ZMod M)) := by
      intro a b hab
      apply Subtype.ext
      exact nat_eq_of_cyclic_eq (hbound a a.property) (hbound b b.property) hab
    have hsum := sum_pointMass_le_one (fun a : E => (a.val : ZMod M)) hinj x
    rw [Finset.sum_coe_sort (s := E) (f := fun a : ℕ => cyclicPointMass (a : ZMod M) x)] at hsum
    exact (mul_le_mul_of_nonneg_left hsum hw).trans_eq (mul_one w)
  · have hempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    simpa only [hempty, cyclicSetDensity, Finset.sum_empty, mul_zero] using hw

theorem roughSet_sifted_at_prime (E : Finset ℕ) (D : ℝ)
    (hE : ∀ a ∈ E, Rough D a) (hbound : ∀ a ∈ E, a < M)
    (w : ℝ) (p : ℕ) (hp : p.Prime) (hpD : (p : ℝ) ≤ D)
    (x : ZMod M) (hx : cyclicSetDensity E w x ≠ 0) : (x.val : ZMod p) ≠ 0 := by
  obtain ⟨a, ha, hxa⟩ := cyclicSetDensity_support E w x hx
  have hval : x.val = a := by rw [hxa, ZMod.val_natCast_of_lt (hbound a ha)]
  intro hzero
  have hdiv := (ZMod.natCast_eq_zero_iff x.val p).mp hzero
  rw [hval] at hdiv
  exact (not_lt_of_ge hpD) (hE a ha p hp hdiv)

theorem roughSet_restriction [NeZero M] {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hprime : ∀ i, (m i).Prime) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (E : Finset ℕ) (D : ℝ) (hE : ∀ a ∈ E, Rough D a)
    (hmD : ∀ i, (m i : ℝ) ≤ D) (hbound : ∀ a ∈ E, a < M)
    (w : ℝ) (hw : 0 ≤ w) (q : ℝ) (hq : 2 < q)
    (z : ℝ) (hz : 1 < z) (hzM : z ^ 4 ≤ M) :
    finiteLqNorm Finset.univ (cyclicFourier (fun x : ZMod M => (cyclicSetDensity E w x : ℂ))) q ≤
      (restrictionMomentConstant q) ^ (1 / q) *
        Real.sqrt ((2 / sieveMass m z) * (w * blockMass E (w / M))) := by
  have hupper := cyclicSetDensity_upper E hw hbound
  have hrestrict := cyclic_function_sifted_restriction m
    (fun x : ZMod M => (cyclicSetDensity E w x : ℂ)) hprime hcop q hq z hz hzM
    (fun x hx i => roughSet_sifted_at_prime E D hE hbound w (m i) (hprime i) (hmD i) x
      (by exact_mod_cast hx))
  have henergy : finiteMean (fun x : ZMod M => ‖(cyclicSetDensity E w x : ℂ)‖ ^ 2) ≤
      w * blockMass E (w / M) := by
    calc
      _ ≤ finiteMean (fun x => w * cyclicSetDensity E w x) := by
        apply finiteMean_mono
        intro x
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        nlinarith [cyclicSetDensity_nonneg E hw x, hupper x]
      _ = _ := by rw [finiteMean_const_mul, cyclicSetDensity_mean]
  have hG := sieveMass_pos (fun i => (hprime i).one_lt) hz
  exact hrestrict.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left henergy (by positivity)))
    (Real.rpow_nonneg (restrictionMomentConstant_pos hq).le _))

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem sieve_sqrt_scale {G g U A : ℝ} (hg : 0 < g) (hU : 0 < U)
    (hA : 0 ≤ A) (hG : g * U ≤ G) :
    Real.sqrt ((2 / G) * (U * A)) ≤ Real.sqrt (2 / g) * Real.sqrt A := by
  have hG0 : 0 < G := (mul_pos hg hU).trans_le hG
  have hratio : 2 / G ≤ 2 / (g * U) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hg hU) hG
  calc
    _ ≤ Real.sqrt ((2 / (g * U)) * (U * A)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hratio (mul_nonneg hU.le hA))
    _ = Real.sqrt ((2 / g) * A) := by congr 1; field_simp
    _ = _ := Real.sqrt_mul (by positivity) A

theorem band_sqrt_scale {G g U α u K L H : ℝ}
    (hg : 0 < g) (hU : 0 < U) (hα : 0 ≤ α) (hu : 0 ≤ u)
    (hK : 0 < K) (hKL : K ≤ L) (hH : 0 < H)
    (hαu : α ≤ u / K) (hG : g * U / H ≤ G) :
    Real.sqrt ((2 / G) * ((U / L) * α)) ≤
      Real.sqrt (2 / g) * (Real.sqrt u / K) * Real.sqrt H := by
  have hL : 0 < L := hK.trans_le hKL
  have hG0 : 0 < G := (div_pos (mul_pos hg hU) hH).trans_le hG
  have hratio : 2 / G ≤ 2 * H / (g * U) := by
    calc
      _ ≤ 2 / (g * U / H) :=
        div_le_div_of_nonneg_left (by norm_num) (div_pos (mul_pos hg hU) hH) hG
      _ = _ := by field_simp
  have henergy : (U / L) * α ≤ U * u / K ^ 2 := by
    calc
      _ ≤ (U / L) * (u / K) := mul_le_mul_of_nonneg_left hαu (div_nonneg hU.le hL.le)
      _ ≤ (U / K) * (u / K) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hU.le hK hKL) (div_nonneg hu hK.le)
      _ = _ := by ring
  have hraw : (2 / G) * ((U / L) * α) ≤ (2 / g) * (u / K ^ 2) * H := by
    calc
      _ ≤ (2 * H / (g * U)) * (U * u / K ^ 2) :=
        mul_le_mul hratio henergy (mul_nonneg (div_nonneg hU.le hL.le) hα) (by positivity)
      _ = _ := by field_simp
  have h2g : 0 ≤ 2 / g := by positivity
  have huK : 0 ≤ u / K ^ 2 := div_nonneg hu (sq_nonneg K)
  have hroot : Real.sqrt ((2 / g) * (u / K ^ 2) * H) =
      Real.sqrt (2 / g) * (Real.sqrt u / K) * Real.sqrt H := by
    rw [Real.sqrt_mul (mul_nonneg h2g huK), Real.sqrt_mul h2g,
      Real.sqrt_div hu, Real.sqrt_sq_eq_abs, abs_of_pos hK]
  exact (Real.sqrt_le_sqrt hraw).trans_eq hroot

theorem cell_sqrt_scale {α : ℝ} (hα : 0 ≤ α) : Real.sqrt ((64 * α) * α) = 8 * α := by
  rw [show (64 * α) * α = (8 * α) ^ 2 by ring, Real.sqrt_sq (by positivity)]

end Erdos12Proof
end

section

namespace Erdos12Proof

def blockGridStart (K : ℕ) : ℕ := K / 4

def blockGridLength (K : ℕ) : ℕ := 4 * K + 1 - K / 4

def blockModulus (X K : ℕ) : ℕ := 32 * K * X

theorem blockGrid_stop (K : ℕ) : blockGridStart K + blockGridLength K = 4 * K + 1 := by
  unfold blockGridStart blockGridLength
  omega

theorem blockGrid_start_ge_four {K : ℕ} (hK : 16 ≤ K) : 4 ≤ blockGridStart K := by
  unfold blockGridStart
  omega

theorem blockGrid_length_bounds {K : ℕ} (hK : 1 ≤ K) :
    3 * K ≤ blockGridLength K ∧ blockGridLength K ≤ 5 * K := by
  unfold blockGridLength
  omega

theorem blockGrid_length_pos {K : ℕ} (hK : 1 ≤ K) : 0 < blockGridLength K := by
  have h := (blockGrid_length_bounds hK).1
  omega

theorem blockModulus_pos {X K : ℕ} (hX : 0 < X) (hK : 0 < K) : 0 < blockModulus X K := by
  unfold blockModulus
  positivity

theorem blockGrid_multiplier_bound {K : ℕ} (j : Fin (blockGridLength K)) :
    blockGridStart K + j.val ≤ 4 * K := by
  have hstop := blockGrid_stop K
  have hj := j.isLt
  omega

theorem blockGrid_multiplier_smooth {K : ℕ} {D : ℝ} (hK : 16 ≤ K)
    (hD : (4 * K : ℕ) ≤ D) (j : Fin (blockGridLength K)) :
    Smooth D (blockGridStart K + j.val) := by
  have hstart := blockGrid_start_ge_four hK
  apply smooth_of_le (by omega)
  exact le_trans (by exact_mod_cast blockGrid_multiplier_bound j) hD

theorem blockCell_no_wrap {X K a n : ℕ} (hX : 0 < X) (hK : 1 ≤ K)
    (ha : a < 2 * X) (hn : n < blockGridLength K * a) :
    2 * (a * blockGridStart K + n) < blockModulus X K := by
  have hcell : a * blockGridStart K + n < a * (4 * K + 1) := by
    calc
      _ < a * blockGridStart K + blockGridLength K * a := Nat.add_lt_add_left hn _
      _ = a * (blockGridStart K + blockGridLength K) := by ring
      _ = _ := by rw [blockGrid_stop]
  have hproduct := Nat.mul_lt_mul_of_pos_right ha (by omega : 0 < 4 * K + 1)
  have hmax : (2 * X) * (4 * K + 1) ≤ 10 * K * X := by
    calc
      _ ≤ (2 * X) * (5 * K) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hpos : 0 < K * X := Nat.mul_pos (by omega) hX
  unfold blockModulus
  nlinarith

theorem blockGrid_no_wrap {X K a : ℕ} (hX : 0 < X) (hK : 1 ≤ K)
    (hXa : X ≤ a) (ha : a < 2 * X) (j : Fin (blockGridLength K)) :
    2 * a * (blockGridStart K + j.val) < blockModulus X K := by
  have ha0 : 0 < a := hX.trans_le hXa
  have hn : a * j.val < blockGridLength K * a := by
    simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left j.isLt ha0
  calc
    _ = 2 * (a * blockGridStart K + a * j.val) := by ring
    _ < _ := blockCell_no_wrap hX hK ha hn

theorem blockCell_covers_middle {X K a ℓ : ℕ} (hX : 0 < X)
    (hXa : X ≤ a) (ha : a < 2 * X) (hlo : K * X ≤ ℓ) (hhi : ℓ ≤ 2 * (K * X)) :
    a * blockGridStart K ≤ ℓ ∧ ℓ < a * (blockGridStart K + blockGridLength K) := by
  constructor
  · calc
      _ ≤ (2 * X) * blockGridStart K := Nat.mul_le_mul_right _ ha.le
      _ = X * (2 * blockGridStart K) := by ring
      _ ≤ X * K := Nat.mul_le_mul_left _ (by unfold blockGridStart; omega)
      _ = K * X := Nat.mul_comm _ _
      _ ≤ ℓ := hlo
  · calc
      ℓ ≤ 2 * (K * X) := hhi
      _ = (2 * K) * X := by ring
      _ < (4 * K + 1) * X := Nat.mul_lt_mul_of_pos_right (by omega) hX
      _ = X * (blockGridStart K + blockGridLength K) := by rw [blockGrid_stop]; ring
      _ ≤ a * (blockGridStart K + blockGridLength K) := Nat.mul_le_mul_right _ hXa

theorem block_earlier_lt_later {X K a n : ℕ} (hK : 2 ≤ K)
    (ha : a < 2 * X) (hn : K * X ≤ n) : a < n := by
  exact ha.trans_le ((Nat.mul_le_mul_right X hK).trans hn)

theorem block_later_sum_no_wrap {X K n m : ℕ} (hX : 0 < X) (hK : 0 < K)
    (hn : n < 2 * (K * X)) (hm : m < 2 * (K * X)) : n + m < blockModulus X K := by
  have hpos := Nat.mul_pos hK hX
  unfold blockModulus
  nlinarith

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def finitePrimeSieveMass (P : Finset ℕ) (z : ℝ) : ℝ :=
  selbergMass sieveLocalWeight
    (P.powerset.filter (fun s => ((∏ p ∈ s, p : ℕ) : ℝ) < z))

theorem finitePrimeSieveMass_eq (P : Finset ℕ) (z : ℝ) :
    sieveMass (fun p : P => (p : ℕ)) z = finitePrimeSieveMass P z := by
  unfold sieveMass finitePrimeSieveMass selbergMass
  apply Finset.sum_bij (fun s _ => s.map (Function.Embedding.subtype (fun p => p ∈ P)))
  · intro s hs
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro p hp
      exact Finset.property_of_mem_map_subtype s hp
    · have hbound := (Finset.mem_filter.mp hs).2
      simpa only [Finset.prod_map, Function.Embedding.subtype_apply] using hbound
  · intro s _ t _ hst
    exact Finset.map_injective _ hst
  · intro s hs
    obtain ⟨hsP, hsbound⟩ := Finset.mem_filter.mp hs
    have hsub := Finset.mem_powerset.mp hsP
    refine ⟨s.subtype (fun p => p ∈ P), ?_, Finset.subtype_map_of_mem hsub⟩
    simp only [sieveSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.prod_subtype_of_mem (fun p : ℕ => p) hsub]
    exact hsbound
  · intro s _
    simp only [tensorWeight, Finset.prod_map, Function.Embedding.subtype_apply]

theorem finitePrimeSieveMass_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (hprime : ∀ p ∈ Q, p.Prime) (z : ℝ) :
    finitePrimeSieveMass P z ≤ finitePrimeSieveMass Q z := by
  unfold finitePrimeSieveMass selbergMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨hsP, hbound⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsP).trans hPQ), hbound⟩
  · intro s hs _
    apply Finset.prod_nonneg
    intro p hp
    have hpQ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp
    exact (sieveLocalWeight_pos (hprime p hpQ).one_lt).le

theorem primeBand_mono {x X y : ℝ} (hxX : x ≤ X) : primeBand y x ⊆ primeBand y X := by
  intro p hp
  obtain ⟨hpx, hpy⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨primesThrough_mono hxX hpx, hpy⟩

theorem finitePrimeSieveMass_band_mono {x X y : ℝ} (hxX : x ≤ X) (z : ℝ) :
    finitePrimeSieveMass (primeBand y x) z ≤ finitePrimeSieveMass (primeBand y X) z := by
  apply finitePrimeSieveMass_mono (primeBand_mono hxX)
  intro p hp
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem sieveLocalWeight_probability {p : ℕ} (hp : 1 < p) :
    sieveLocalWeight p / (1 + sieveLocalWeight p) = (1 / p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp
    linarith
  unfold sieveLocalWeight
  field_simp
  simp [hp0]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem log_modulus_product (m : ι → ℕ) (hm : ∀ i, 0 < m i) (t : Finset ι) :
    Real.log ((∏ i ∈ t, m i : ℕ) : ℝ) = ∑ i ∈ t, Real.log (m i : ℝ) := by
  rw [Nat.cast_prod]
  exact Real.log_prod (fun i _ => by exact_mod_cast (Nat.ne_of_gt (hm i)))

theorem sieveMass_ge_half_euler_product (m : ι → ℕ) (hm : ∀ i, 1 < m i)
    (z : ℝ) (hz : 1 < z)
    (hmean : (∑ i, Real.log (m i : ℝ) / (m i : ℝ)) ≤ Real.log z / 2) :
    (1 / 2 : ℝ) * (∏ i, (1 + sieveLocalWeight (m i))) ≤ sieveMass m z := by
  let w := fun i => sieveLocalWeight (m i)
  let a := fun i => Real.log (m i : ℝ)
  have hw : ∀ i, 0 ≤ w i := fun i => (sieveLocalWeight_pos (hm i)).le
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    exact Real.log_nonneg (by exact_mod_cast (hm i).le)
  have hmoment : subsetMoment w a Finset.univ ≤
      (Real.log z / 2) * ∑ t ∈ (Finset.univ : Finset ι).powerset, tensorWeight w t := by
    rw [subsetMoment_eq w a hw, subsetWeight_sum]
    have hprob : (∑ i, (w i / (1 + w i)) * a i) =
        ∑ i, Real.log (m i : ℝ) / (m i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show w i / (1 + w i) = (1 / (m i) : ℝ) from sieveLocalWeight_probability (hm i)]
      dsimp only [a]
      ring
    rw [hprob]
    have hprod : 0 ≤ ∏ i, (1 + w i) :=
      Finset.prod_nonneg (fun i _ => by have := hw i; linarith)
    nlinarith [mul_le_mul_of_nonneg_left hmean hprod]
  have hmarkov := finite_weighted_markov (Finset.univ : Finset ι).powerset
    (tensorWeight w) (fun t => ∑ i ∈ t, a i)
    (fun t _ => Finset.prod_nonneg (fun i _ => hw i))
    (fun t _ => Finset.sum_nonneg (fun i _ => ha i))
    (Real.log_pos hz) hmoment
  have hfilter : (Finset.univ : Finset ι).powerset.filter (fun t => (∑ i ∈ t, a i) < Real.log z) =
      sieveSupport m z := by
    ext t
    simp only [Finset.powerset_univ, sieveSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [a]
    rw [← log_modulus_product m (fun i => Nat.zero_lt_of_lt (hm i)) t]
    exact Real.log_lt_log_iff
      (by exact_mod_cast Finset.prod_pos (fun i _ => Nat.zero_lt_of_lt (hm i))) (by linarith)
  rw [hfilter, subsetWeight_sum] at hmarkov
  exact hmarkov

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def primeLogWeightConstant : ℝ := Classical.choose prime_log_reciprocal_bound

theorem primeLogWeightConstant_pos : 0 < primeLogWeightConstant :=
  (Classical.choose_spec prime_log_reciprocal_bound).1

theorem primeLogWeightConstant_bound {x : ℝ} (hx : 2 ≤ x) :
    primeLogReciprocalSum x ≤ primeLogWeightConstant * Real.log x :=
  (Classical.choose_spec prime_log_reciprocal_bound).2 x hx

theorem primeBand_log_moment (x y : ℝ) :
    (∑ p : primeBand y x, Real.log (p : ℕ) / (p : ℕ)) ≤ primeLogReciprocalSum x := by
  rw [Finset.sum_coe_sort (s := primeBand y x) (f := fun p : ℕ => Real.log p / (p : ℝ))]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p hp _
  have hprime := (Finset.mem_filter.mp hp).2
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (Nat.cast_nonneg p)

theorem primeBand_mass_ge_half_euler (x y z : ℝ) (hx : 2 ≤ x) (hz : 1 < z)
    (hmean : primeLogWeightConstant * Real.log x ≤ Real.log z / 2) :
    (1 / 2 : ℝ) * primeBandEulerProduct y x ≤ finitePrimeSieveMass (primeBand y x) z := by
  have hm : ∀ p : primeBand y x, 1 < (p : ℕ) := fun p =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2.one_lt
  have hlog : (∑ p : primeBand y x, Real.log (p : ℕ) / (p : ℕ)) ≤ Real.log z / 2 :=
    (primeBand_log_moment x y).trans ((primeLogWeightConstant_bound hx).trans hmean)
  have h := sieveMass_ge_half_euler_product (fun p : primeBand y x => (p : ℕ)) hm z hz hlog
  rw [Finset.prod_coe_sort (s := primeBand y x) (f := fun p : ℕ => 1 + sieveLocalWeight p)] at h
  rwa [finitePrimeSieveMass_eq] at h

theorem primeBand_mass_lower_bound :
    ∃ c > (0 : ℝ), ∀ x y z : ℝ, 2 ≤ y → y ≤ x → 1 < z →
      primeLogWeightConstant * Real.log x ≤ Real.log z / 2 →
      c * Real.log x / Real.log y ≤ finitePrimeSieveMass (primeBand y x) z := by
  obtain ⟨c, hc, hbound⟩ := primeBandEulerProduct_lower_bound
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro x y z hy hyx hz hmean
  calc
    _ = (1 / 2 : ℝ) * (c * Real.log x / Real.log y) := by ring
    _ ≤ (1 / 2 : ℝ) * primeBandEulerProduct y x :=
      mul_le_mul_of_nonneg_left (hbound x y hy hyx) (by norm_num)
    _ ≤ _ := primeBand_mass_ge_half_euler x y z (hy.trans hyx) hz hmean

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def sieveMassExponent : ℝ := 1 / (4 * (primeLogWeightConstant + 1))

theorem sieveMassExponent_pos : 0 < sieveMassExponent := by
  have hC := primeLogWeightConstant_pos
  unfold sieveMassExponent
  positivity

theorem sieveMassExponent_le_one : sieveMassExponent ≤ 1 := by
  have hC := primeLogWeightConstant_pos
  unfold sieveMassExponent
  apply (div_le_one (by positivity)).mpr
  linarith

theorem primeLogWeight_mul_sieveMassExponent_le_half :
    primeLogWeightConstant * sieveMassExponent ≤ 1 / 2 := by
  have hC := primeLogWeightConstant_pos
  unfold sieveMassExponent
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

noncomputable def primeBandDensityConstant : ℝ :=
  Classical.choose primeBand_mass_lower_bound * sieveMassExponent

theorem primeBandDensityConstant_pos : 0 < primeBandDensityConstant :=
  mul_pos (Classical.choose_spec primeBand_mass_lower_bound).1 sieveMassExponent_pos

theorem primeBand_density_bound (z y : ℝ) (hz : 1 < z) (hy : 2 ≤ y)
    (hyz : y ≤ z ^ sieveMassExponent) :
    primeBandDensityConstant * Real.log z / Real.log y ≤
      finitePrimeSieveMass (primeBand y z) z := by
  have hz0 : 0 < z := by linarith
  have hlog : Real.log (z ^ sieveMassExponent) = sieveMassExponent * Real.log z :=
    Real.log_rpow hz0 _
  have hmean : primeLogWeightConstant * Real.log (z ^ sieveMassExponent) ≤ Real.log z / 2 := by
    rw [hlog]
    have h := mul_le_mul_of_nonneg_right primeLogWeight_mul_sieveMassExponent_le_half
      (Real.log_pos hz).le
    nlinarith
  have h := (Classical.choose_spec primeBand_mass_lower_bound).2
    (z ^ sieveMassExponent) y z hy hyz hz hmean
  have hxz : z ^ sieveMassExponent ≤ z :=
    Real.rpow_le_self_of_one_le hz.le sieveMassExponent_le_one
  calc
    _ = (Classical.choose primeBand_mass_lower_bound) *
        Real.log (z ^ sieveMassExponent) / Real.log y := by
      unfold primeBandDensityConstant
      rw [hlog]
      ring
    _ ≤ finitePrimeSieveMass (primeBand y (z ^ sieveMassExponent)) z := h
    _ ≤ _ := finitePrimeSieveMass_band_mono hxz z

noncomputable def fullSieveDensityConstant : ℝ := primeBandDensityConstant / Real.log 2

theorem fullSieveDensityConstant_pos : 0 < fullSieveDensityConstant :=
  div_pos primeBandDensityConstant_pos (Real.log_pos (by norm_num))

theorem fullSieve_density_bound (z : ℝ) (hz : 1 < z) (hlarge : 2 ≤ z ^ sieveMassExponent) :
    fullSieveDensityConstant * Real.log z ≤ finitePrimeSieveMass (primesThrough z) z := by
  calc
    _ = primeBandDensityConstant * Real.log z / Real.log 2 := by
      unfold fullSieveDensityConstant
      ring
    _ ≤ finitePrimeSieveMass (primeBand 2 z) z := primeBand_density_bound z 2 hz le_rfl hlarge
    _ ≤ _ := finitePrimeSieveMass_mono (Finset.filter_subset _ _)
      (fun p hp => (Finset.mem_filter.mp hp).2) z

theorem fullSieve_density_eventually :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z →
      fullSieveDensityConstant * Real.log z ≤ finitePrimeSieveMass (primesThrough z) z := by
  refine ⟨max 2 ((2 : ℝ) ^ sieveMassExponent⁻¹), le_max_left _ _, ?_⟩
  intro z hz
  have hz2 : 2 ≤ z := (le_max_left _ _).trans hz
  have hroot : ((2 : ℝ) ^ sieveMassExponent⁻¹) ^ sieveMassExponent = 2 := by
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ sieveMassExponent_pos.ne', Real.rpow_one]
  apply fullSieve_density_bound z (by linarith)
  rw [← hroot]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) ((le_max_right _ _).trans hz)
    sieveMassExponent_pos.le

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def restrictionSieveLevel (D N : ℝ) : ℝ := min D (N ^ (1 / 4 : ℝ)) / 2

theorem restrictionSieveLevel_properties (D N : ℝ) (hD : 0 < D) (hDN : D ≤ N)
    (hlogD : 16 ≤ Real.log D) :
    1 < restrictionSieveLevel D N ∧ restrictionSieveLevel D N ≤ D ∧
      (restrictionSieveLevel D N) ^ 4 ≤ N ∧ Real.log D / 8 ≤ Real.log (restrictionSieveLevel D N) := by
  have hN : 0 < N := lt_of_lt_of_le hD hDN
  have hD1 : 1 ≤ D := (Real.log_pos_iff hD.le).mp (by linarith) |>.le
  have hrootD : 0 < D ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hD _
  have hrootN : 0 < N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN _
  have hrootle : D ^ (1 / 4 : ℝ) ≤ min D (N ^ (1 / 4 : ℝ)) := le_min
    (Real.rpow_le_self_of_one_le hD1 (by norm_num))
    (Real.rpow_le_rpow hD.le hDN (by norm_num))
  have hzpos : 0 < restrictionSieveLevel D N :=
    div_pos (lt_min hD hrootN) (by norm_num)
  have hlower : D ^ (1 / 4 : ℝ) / 2 ≤ restrictionSieveLevel D N :=
    div_le_div_of_nonneg_right hrootle (by norm_num)
  have hloglower := Real.log_le_log (div_pos hrootD (by norm_num)) hlower
  rw [Real.log_div (ne_of_gt hrootD) (by norm_num), Real.log_rpow hD] at hloglower
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogz : Real.log D / 8 ≤ Real.log (restrictionSieveLevel D N) := by
    linarith
  have hz : 1 < restrictionSieveLevel D N := (Real.log_pos_iff hzpos.le).mp (by linarith)
  have hzD : restrictionSieveLevel D N ≤ D := by
    unfold restrictionSieveLevel
    have := min_le_left D (N ^ (1 / 4 : ℝ))
    linarith
  have hzroot : restrictionSieveLevel D N ≤ N ^ (1 / 4 : ℝ) := by
    unfold restrictionSieveLevel
    have := min_le_right D (N ^ (1 / 4 : ℝ))
    linarith
  have hrootpower : (N ^ (1 / 4 : ℝ)) ^ 4 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hzpower := (pow_le_pow_left₀ hzpos.le hzroot 4).trans_eq hrootpower
  exact ⟨hz, hzD, hzpower, hlogz⟩

noncomputable def roughSieveExponent : ℝ := sieveMassExponent / 32

theorem roughSieveExponent_pos : 0 < roughSieveExponent := div_pos sieveMassExponent_pos (by norm_num)

noncomputable def roughSieveThreshold : ℝ := Real.exp (max 16 (128 / sieveMassExponent))

theorem roughSieveThreshold_pos : 0 < roughSieveThreshold := Real.exp_pos _

theorem roughSieveThreshold_log {D : ℝ} (hD : roughSieveThreshold ≤ D) :
    16 ≤ Real.log D ∧ 128 ≤ sieveMassExponent * Real.log D := by
  have hD0 : 0 < D := lt_of_lt_of_le roughSieveThreshold_pos hD
  have h := Real.log_le_log roughSieveThreshold_pos hD
  rw [roughSieveThreshold, Real.log_exp] at h
  refine ⟨(le_max_left _ _).trans h, ?_⟩
  have hlarge := (le_max_right (16 : ℝ) (128 / sieveMassExponent)).trans h
  simpa only [mul_comm] using (div_le_iff₀ sieveMassExponent_pos).mp hlarge

theorem roughSieve_prime_band_fits {D N K : ℝ} (hD : roughSieveThreshold ≤ D) (hDN : D ≤ N)
    (hK : 16 ≤ K) (hKD : K ≤ D ^ roughSieveExponent) :
    4 * K ≤ (restrictionSieveLevel D N) ^ sieveMassExponent := by
  have hD0 : 0 < D := lt_of_lt_of_le roughSieveThreshold_pos hD
  have hK0 : 0 < K := by linarith
  have hlogs := roughSieveThreshold_log hD
  obtain ⟨hz, _, _, hlogz⟩ := restrictionSieveLevel_properties D N hD0 hDN hlogs.1
  have hlogK := Real.log_le_log hK0 hKD
  rw [Real.log_rpow hD0] at hlogK
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h
    exact h
  have hlogband : Real.log (4 * K) ≤ sieveMassExponent * Real.log (restrictionSieveLevel D N) := by
    rw [Real.log_mul (by norm_num) hK0.ne']
    have hscaled := mul_le_mul_of_nonneg_left hlogz sieveMassExponent_pos.le
    unfold roughSieveExponent at hlogK
    nlinarith [hlogs.2]
  apply (Real.log_le_log_iff (by positivity)
    (Real.rpow_pos_of_pos (by linarith) sieveMassExponent)).mp
  rw [Real.log_rpow (by linarith : 0 < restrictionSieveLevel D N)]
  exact hlogband

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem fullSieve_density_rough (D N : ℝ) (hD : roughSieveThreshold ≤ D) (hDN : D ≤ N) :
    (fullSieveDensityConstant / 8) * Real.log D ≤
      finitePrimeSieveMass (primesThrough D) (restrictionSieveLevel D N) := by
  have hD0 : 0 < D := lt_of_lt_of_le roughSieveThreshold_pos hD
  have hlogs := roughSieveThreshold_log hD
  obtain ⟨hz, hzD, _, hlogz⟩ := restrictionSieveLevel_properties D N hD0 hDN hlogs.1
  have hscaled := mul_le_mul_of_nonneg_left hlogz sieveMassExponent_pos.le
  have hlarge : 2 ≤ (restrictionSieveLevel D N) ^ sieveMassExponent := by
    apply (Real.log_le_log_iff (by norm_num)
      (Real.rpow_pos_of_pos (by linarith) sieveMassExponent)).mp
    rw [Real.log_rpow (by linarith : 0 < restrictionSieveLevel D N)]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    nlinarith [hlogs.2]
  calc
    _ = fullSieveDensityConstant * (Real.log D / 8) := by ring
    _ ≤ fullSieveDensityConstant * Real.log (restrictionSieveLevel D N) :=
      mul_le_mul_of_nonneg_left hlogz fullSieveDensityConstant_pos.le
    _ ≤ finitePrimeSieveMass (primesThrough (restrictionSieveLevel D N))
        (restrictionSieveLevel D N) := fullSieve_density_bound _ hz hlarge
    _ ≤ _ := finitePrimeSieveMass_mono (primesThrough_mono hzD)
      (fun p hp => (Finset.mem_filter.mp hp).2) _

theorem primeBand_density_rough (D N K : ℝ) (hD : roughSieveThreshold ≤ D) (hDN : D ≤ N)
    (hK : 16 ≤ K) (hKD : K ≤ D ^ roughSieveExponent) :
    (primeBandDensityConstant / 16) * Real.log D / Real.log (2 * K) ≤
      finitePrimeSieveMass (primeBand (4 * K) D) (restrictionSieveLevel D N) := by
  have hD0 : 0 < D := lt_of_lt_of_le roughSieveThreshold_pos hD
  have hK0 : 0 < K := by linarith
  have hlogs := roughSieveThreshold_log hD
  obtain ⟨hz, hzD, _, hlogz⟩ := restrictionSieveLevel_properties D N hD0 hDN hlogs.1
  have hlog2K : 0 < Real.log (2 * K) := Real.log_pos (by linarith)
  have hlog4K : 0 < Real.log (4 * K) := Real.log_pos (by linarith)
  have hlogcomp : Real.log (4 * K) ≤ 2 * Real.log (2 * K) := by
    rw [show 4 * K = 2 * (2 * K) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * K)
    linarith
  have hfit := roughSieve_prime_band_fits hD hDN hK hKD
  have hbase := primeBand_density_bound (restrictionSieveLevel D N) (4 * K) hz (by linarith) hfit
  have hlogz0 : 0 < Real.log (restrictionSieveLevel D N) := Real.log_pos hz
  calc
    _ = primeBandDensityConstant * (Real.log D / 8) / (2 * Real.log (2 * K)) := by ring
    _ ≤ primeBandDensityConstant * Real.log (restrictionSieveLevel D N) /
        (2 * Real.log (2 * K)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlogz primeBandDensityConstant_pos.le
    _ ≤ primeBandDensityConstant * Real.log (restrictionSieveLevel D N) /
        Real.log (4 * K) := div_le_div_of_nonneg_left
      (mul_pos primeBandDensityConstant_pos hlogz0).le hlog4K hlogcomp
    _ ≤ finitePrimeSieveMass (primeBand (4 * K) (restrictionSieveLevel D N))
        (restrictionSieveLevel D N) := hbase
    _ ≤ _ := finitePrimeSieveMass_band_mono hzD _

end Erdos12Proof
end

section

namespace Erdos12Proof

def naturalIntegerSet (E : Finset ℕ) : Finset ℤ :=
  E.map ⟨fun n : ℕ => (n : ℤ), Int.ofNat_injective⟩

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem finitePrimeSieveMass_remove (P R : Finset ℕ) (hRP : R ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (z : ℝ) :
    finitePrimeSieveMass P z ≤ finitePrimeSieveMass (P \ R) z *
      ∏ p ∈ R, (1 + sieveLocalWeight p) := by
  let w : ℕ → ℝ := fun p => max 0 (sieveLocalWeight p)
  let F : Finset (Finset ℕ) := P.powerset.filter (fun s => ((∏ p ∈ s, p : ℕ) : ℝ) < z)
  have hw : ∀ p, 0 ≤ w p := fun p => le_max_left _ _
  have hagree (p : ℕ) (hp : p ∈ P) : w p = sieveLocalWeight p :=
    max_eq_right (sieveLocalWeight_pos (hP p hp).one_lt).le
  have hweight (s : Finset ℕ) (hs : s ⊆ P) : tensorWeight w s = tensorWeight sieveLocalWeight s := by
    apply Finset.prod_congr rfl
    intro p hp
    exact hagree p (hs hp)
  have hmass (Q : Finset ℕ) (hQ : Q ⊆ P) :
      selbergMass w (Q.powerset.filter (fun s => ((∏ p ∈ s, p : ℕ) : ℝ) < z)) =
        finitePrimeSieveMass Q z := by
    unfold selbergMass finitePrimeSieveMass
    apply Finset.sum_congr rfl
    intro s hs
    exact hweight s ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1).trans hQ)
  have hdown : ∀ s ∈ F, ∀ t : Finset ℕ, t ⊆ s → t ∈ F := by
    intro s hs t hts
    obtain ⟨hsP, hsbound⟩ := Finset.mem_filter.mp hs
    have hsP' := Finset.mem_powerset.mp hsP
    have hprod : (∏ p ∈ t, p : ℕ) ≤ ∏ p ∈ s, p :=
      Finset.prod_le_prod_of_subset_of_one_le hts (fun p hp _ => (hP p (hsP' hp)).one_lt.le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hts.trans hsP'),
      lt_of_le_of_lt (by exact_mod_cast hprod) hsbound⟩
  have hfilter : F.filter (fun s => Disjoint s R) =
      (P \ R).powerset.filter (fun s => ((∏ p ∈ s, p : ℕ) : ℝ) < z) := by
    ext s
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsP, hprod⟩, hdis⟩
      exact ⟨fun p hp => Finset.mem_sdiff.mpr ⟨hsP hp,
        fun hpR => Finset.disjoint_left.mp hdis hp hpR⟩, hprod⟩
    · rintro ⟨hsPR, hprod⟩
      refine ⟨⟨fun p hp => (Finset.mem_sdiff.mp (hsPR hp)).1, hprod⟩, ?_⟩
      exact Finset.disjoint_left.mpr (fun p hp hpR => (Finset.mem_sdiff.mp (hsPR hp)).2 hpR)
  have h := selbergMass_remove_bound w hw F R hdown
  rw [hfilter] at h
  dsimp only [F] at h
  rw [hmass P Finset.Subset.rfl, hmass (P \ R) Finset.sdiff_subset] at h
  have hproduct : (∏ p ∈ R, (1 + w p)) = ∏ p ∈ R, (1 + sieveLocalWeight p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hagree p (hRP hp)]
  rwa [hproduct] at h

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def primeSieveEulerCost (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 + sieveLocalWeight p)

theorem primeSieveEulerCost_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 < primeSieveEulerCost P := by
  apply Finset.prod_pos
  intro p hp
  exact add_pos_of_pos_of_nonneg zero_lt_one (sieveLocalWeight_pos (hP p hp).one_lt).le

theorem primeSieveEulerCost_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (hQ : ∀ p ∈ Q, p.Prime) : primeSieveEulerCost P ≤ primeSieveEulerCost Q := by
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hPQ
  · intro p hp
    exact add_nonneg zero_le_one (sieveLocalWeight_pos (hQ p (hPQ hp)).one_lt).le
  · intro p hp _
    exact le_add_of_nonneg_right (sieveLocalWeight_pos (hQ p hp).one_lt).le

theorem primeSieveEulerCost_ratio (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeSieveEulerCost P = ((∏ p ∈ P, p : ℕ) : ℝ) / (∏ p ∈ P, ((p : ℝ) - 1)) := by
  unfold primeSieveEulerCost
  rw [Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpR : 1 < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
  have hden : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold sieveLocalWeight
  field_simp
  ring

theorem finitePrimeSieveMass_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) :
    0 ≤ finitePrimeSieveMass P z := by
  unfold finitePrimeSieveMass selbergMass
  apply Finset.sum_nonneg
  intro s hs
  apply Finset.prod_nonneg
  intro p hp
  have hpP := (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp
  exact (sieveLocalWeight_pos (hP p hpP).one_lt).le

theorem finitePrimeSieveMass_remove_extrnal (P R : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hR : ∀ p ∈ R, p.Prime) (z : ℝ) :
    finitePrimeSieveMass P z ≤ finitePrimeSieveMass (P \ R) z * primeSieveEulerCost R := by
  have h := finitePrimeSieveMass_remove P (P ∩ R) Finset.inter_subset_left hP z
  have hset : P \ (P ∩ R) = P \ R := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hset] at h
  have hcost := primeSieveEulerCost_mono (P := P ∩ R) (Q := R) Finset.inter_subset_right hR
  have hnonneg := finitePrimeSieveMass_nonneg (P \ R) (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) z
  exact h.trans (mul_le_mul_of_nonneg_left hcost hnonneg)

theorem finitePrimeSieveMass_remove_two (P R S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hR : ∀ p ∈ R, p.Prime) (hS : ∀ p ∈ S, p.Prime) (z : ℝ) :
    finitePrimeSieveMass P z ≤ finitePrimeSieveMass ((P \ R) \ S) z *
      (primeSieveEulerCost R * primeSieveEulerCost S) := by
  have hfirst := finitePrimeSieveMass_remove_extrnal P R hP hR z
  have hsecond := finitePrimeSieveMass_remove_extrnal (P \ R) S
    (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) hS z
  calc
    _ ≤ finitePrimeSieveMass (P \ R) z * primeSieveEulerCost R := hfirst
    _ ≤ (finitePrimeSieveMass ((P \ R) \ S) z * primeSieveEulerCost S) * primeSieveEulerCost R :=
      mul_le_mul_of_nonneg_right hsecond (primeSieveEulerCost_pos R hR).le
    _ = _ := by ring

theorem finitePrimeSieveMass_exclusion_lower (P R S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hR : ∀ p ∈ R, p.Prime) (hS : ∀ p ∈ S, p.Prime)
    (z c : ℝ) (hc : c ≤ finitePrimeSieveMass P z) :
    c / (primeSieveEulerCost R * primeSieveEulerCost S) ≤ finitePrimeSieveMass ((P \ R) \ S) z := by
  apply (div_le_iff₀ (mul_pos (primeSieveEulerCost_pos R hR) (primeSieveEulerCost_pos S hS))).mpr
  exact hc.trans (finitePrimeSieveMass_remove_two P R S hP hR hS z)

noncomputable def smallPrimeSieveCost : ℝ := primeSieveEulerCost (primesThrough 24)

theorem smallPrimeSieveCost_pos : 0 < smallPrimeSieveCost := by
  apply primeSieveEulerCost_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2

end Erdos12Proof
end

section

namespace Erdos12Proof

noncomputable def progressionSievePrimes (D : ℝ) (R : Finset ℕ) : Finset ℕ :=
  (primesThrough D \ primesThrough 24) \ R

theorem progressionSievePrimes_properties {D : ℝ} (hD : 0 ≤ D) (R : Finset ℕ)
    {p : ℕ} (hp : p ∈ progressionSievePrimes D R) :
    p.Prime ∧ 25 ≤ p ∧ (p : ℝ) ≤ D ∧ p ∉ R := by
  obtain ⟨hpSmall, hpR⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpD, hp24⟩ := Finset.mem_sdiff.mp hpSmall
  obtain ⟨hprime, hbound⟩ := (mem_primesThrough hD).mp hpD
  have hlarge : 25 ≤ p := by
    by_contra! hsmall
    apply hp24
    apply (mem_primesThrough (by norm_num : (0 : ℝ) ≤ 24)).mpr
    refine ⟨hprime, ?_⟩
    exact_mod_cast (show p ≤ 24 by omega)
  exact ⟨hprime, hlarge, hbound, hpR⟩

theorem prime_dvd_prime_product_iff (R : Finset ℕ) (hR : ∀ q ∈ R, q.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ ∏ q ∈ R, q ↔ p ∈ R := by
  constructor
  · intro hdiv
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (S := R) hp.prime (fun q : ℕ => q)).mp hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq hp (hR q hq)).mp hpq
    simpa only [heq] using hq
  · intro hpR
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpR

theorem progressionSievePrimes_not_dvd {D : ℝ} (hD : 0 ≤ D) (R : Finset ℕ)
    (hR : ∀ q ∈ R, q.Prime) {p : ℕ} (hp : p ∈ progressionSievePrimes D R) :
    ¬p ∣ ∏ q ∈ R, q := by
  have hprops := progressionSievePrimes_properties hD R hp
  exact fun hdiv => hprops.2.2.2 ((prime_dvd_prime_product_iff R hR hprops.1).mp hdiv)

theorem progression_sieve_mass_lower (D N : ℝ) (hD : roughSieveThreshold ≤ D)
    (hDN : D ≤ N) (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) :
    ((fullSieveDensityConstant / 8) * Real.log D) /
      (smallPrimeSieveCost * primeSieveEulerCost R) ≤
        finitePrimeSieveMass (progressionSievePrimes D R) (restrictionSieveLevel D N) := by
  apply finitePrimeSieveMass_exclusion_lower (primesThrough D) (primesThrough 24) R
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => (Finset.mem_filter.mp hp).2) hR
  exact fullSieve_density_rough D N hD hDN

end Erdos12Proof
end

section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace Erdos12Proof

theorem exists_translated_interval_majorant (N η a : ℝ) (hN : 0 ≤ N) (hη : 0 < η) :
    ∃ f : 𝓢(ℝ, ℂ), (∀ x, (f x).im = 0) ∧ (∀ x, 0 ≤ (f x).re) ∧
      (∀ x, a ≤ x → x ≤ a + N → 1 ≤ (f x).re) ∧
      (∀ ξ, η < |ξ| → 𝓕 f ξ = 0) ∧
      (∫ x, (f x).re) ≤ intervalMajorantConstant * (N + η⁻¹) := by
  obtain ⟨f, hreal, hpos, hmajorant, hband, hintegral⟩ :=
    (Classical.choose_spec exists_interval_majorant).2 N η hN hη
  let g : 𝓢(ℝ, ℂ) := f.compSubConstCLM ℂ a
  have hg (x : ℝ) : g x = f (x - a) := rfl
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hg]
    exact hreal (x - a)
  · intro x
    rw [hg]
    exact hpos (x - a)
  · intro x hax hxa
    rw [hg]
    exact hmajorant (x - a) (by linarith) (by linarith)
  · intro ξ hξ
    rw [SchwartzMap.fourier_coe]
    change 𝓕 (fun x : ℝ => f (x - a)) ξ = 0
    rw [fourier_translate]
    have hf : 𝓕 (fun x : ℝ => f x) ξ = 0 := by
      simpa only [SchwartzMap.fourier_coe] using hband ξ hξ
    rw [hf, smul_zero]
  · calc
      (∫ x, (g x).re) = ∫ x, (f (x - a)).re := rfl
      _ = ∫ x, (f x).re := integral_sub_right_eq_self (fun x : ℝ => (f x).re) a
      _ ≤ _ := hintegral

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

theorem translated_sifted_dual_bound (S : Finset κ) (c : κ → ℂ) (a : κ → ℝ)
    (T : Finset ℤ) (hm : ∀ i, 25 ≤ m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℝ) (hq : 0 < q) (hmq : ∀ i, q ^ 2 ≤ (m i : ℝ))
    (N δ z L : ℝ) (hδ : 0 < δ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle)) :
    (∑ n ∈ T, ‖trigPolynomial S c a n‖ ^ 2) ≤
      (5 * intervalMajorantConstant * (N + δ⁻¹) / sieveMass m z) *
        ((∑ i ∈ S, ‖c i‖ ^ 2) + (∑ i ∈ S, ‖c i‖) ^ 2 / q) := by
  obtain ⟨η, hη, hηhalf, hspacing, hηδ, hmass⟩ := exists_dual_bandwidth N δ z hδ hz hN
  have hN0 : 0 ≤ N := (pow_nonneg (by linarith : (0 : ℝ) ≤ z) 4).trans hN
  obtain ⟨f, hreal, hpos, hmajorant, hband, hintegral⟩ :=
    exists_translated_interval_majorant N η L hN0 hη
  have hbase := sifted_dual_bound m S c a T hm hcop q hq hmq z η hz hηhalf hspacing
    f hband hreal hpos (fun n hn => hmajorant n (hinterval n hn).1 (hinterval n hn).2)
      hsifted (fun i hi j hj hij => hηδ.trans_le (hsep i hi j hj hij))
  have hm1 : ∀ i, 1 < m i := by intro i; have := hm i; omega
  have hG := sieveMass_pos hm1 hz
  have hI : (∫ x, (f x).re) ≤ 5 * intervalMajorantConstant * (N + δ⁻¹) := by
    calc
      _ ≤ intervalMajorantConstant * (N + η⁻¹) := hintegral
      _ ≤ intervalMajorantConstant * (5 * (N + δ⁻¹)) :=
        mul_le_mul_of_nonneg_left hmass intervalMajorantConstant_pos.le
      _ = _ := by ring
  apply hbase.trans
  apply mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hG).mpr hI)
  exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg ‖c i‖)
    (div_nonneg (sq_nonneg _) hq.le)

end Erdos12Proof
end
