import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part24b2AB1
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part15aMod8HenselAndInfCancel
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part15cEulerFactorBridge
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17fGlobalPhaseClosure
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part20a1OddLocalization
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part24b1MultiFibreVdC

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part24b2B2Regime2Density + Part24b2CFibreFactorization) for the Goldbach proof bundle.

section Merged_Part24b2B2Regime2Density

namespace Char2Chowla.Part24b2B2

open Polynomial Finset
open Char2Chowla.Part24b2B1
open scoped Classical

noncomputable def eulerFacSq (A : (ZMod 2)[X]) : ℝ :=
  (∏ P ∈ (Char2Chowla.Part17a.irredSupp A).filter (fun P => 2 ≤ P.natDegree),
    (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2

theorem eulerFacSq_nonneg (A : (ZMod 2)[X]) : 0 ≤ eulerFacSq A := sq_nonneg _

theorem sum_euler_factor_le (a : ℕ) :
    (1 / (2 : ℝ) ^ a) * ∑ A : Char2Chowla.Part16.MonicDeg a, eulerFacSq A.1 ≤ Real.exp (3 / 2) := by
  set U := (Char2Chowla.Part17a.smoothPrimes a).filter (fun P => 2 ≤ P.natDegree)
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    Char2Chowla.Part17a.prime_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP =>
    Char2Chowla.Part17a.monic_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1
  have hpt : ∀ A : Char2Chowla.Part16.MonicDeg a, eulerFacSq A.1 ≤
      ∑ S ∈ U.powerset, if (∏ P ∈ S, P) ∣ A.1 then ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) else 0 := by
    intro A
    set SA := (Char2Chowla.Part17a.irredSupp A.1).filter (fun P => 2 ≤ P.natDegree)
    have hSA_U : SA ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP; have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1
      have hPA : P ∣ A.1 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr A.2.1.ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hm.1)
      exact Finset.mem_filter.mpr ⟨Char2Chowla.Part17a.mem_smoothPrimes.mpr
        ⟨hPr.irreducible, by rw [← A.2.2]; exact Polynomial.natDegree_le_of_dvd hPA A.2.1.ne_zero⟩, hm.2⟩
    calc eulerFacSq A.1 = ∏ P ∈ SA, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) ^ 2 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ P ∈ SA, (1 + 3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => ?_)
          have hle1 : (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ 1 := by
            rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by positivity
          nlinarith
      _ = ∑ S ∈ SA.powerset, ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) := Finset.prod_one_add SA
      _ ≤ _ := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun _ _ _ => by positivity)
          have hSSA := Finset.mem_powerset.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSSA.trans hSA_U), ?_⟩
          rw [Char2Chowla.Part17a.prod_primes_dvd_iff S (fun P hP => hUpr P (hSA_U (hSSA hP)))]
          intro P hP
          exact (Char2Chowla.Part17a.dvd_iff_mult_pos (hUpr P (hSA_U (hSSA hP))) A.2.1.ne_zero).mpr
            (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Finset.mem_filter.mp (hSSA hP)).1)
  calc (1 / (2 : ℝ) ^ a) * ∑ A : Char2Chowla.Part16.MonicDeg a, eulerFacSq A.1
      ≤ (1 / (2 : ℝ) ^ a) * ∑ A : Char2Chowla.Part16.MonicDeg a,
          ∑ S ∈ U.powerset, if (∏ P ∈ S, P) ∣ A.1 then ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun A _ => hpt A)) (by positivity)
    _ = ∑ S ∈ U.powerset, (1 / (2 : ℝ) ^ a) * ((Char2Chowla.Part17a.dvdFinset a (∏ P ∈ S, P)).card : ℝ) *
          ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        unfold Char2Chowla.Part17a.dvdFinset; ring
    _ ≤ ∑ S ∈ U.powerset, ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))) := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        have hSU := Finset.mem_powerset.mp hS
        have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
        have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
          Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
        rw [Char2Chowla.Part17a.card_monicDeg_dvd a (∏ P ∈ S, P) hDmon]
        by_cases hle : (∏ P ∈ S, P).natDegree ≤ a
        · rw [ite_eq_left hle]; push_cast
          have hfac : (1 / (2 : ℝ) ^ a) * (2 : ℝ) ^ (a - (∏ P ∈ S, P).natDegree) =
              ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
            simp_rw [zpow_neg, zpow_natCast]
            rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hDdeg,
              show (2 : ℝ) ^ a = (2 : ℝ) ^ (a - (∏ P ∈ S, P).natDegree) * (2 : ℝ) ^ (∏ P ∈ S, P).natDegree by
                rw [← pow_add, Nat.sub_add_cancel hle]]
            field_simp
          rw [hfac, ← Finset.prod_mul_distrib]
          refine le_of_eq (Finset.prod_congr rfl (fun P _ => ?_))
          rw [show -(2 * (P.natDegree : ℤ)) = -((2 * P.natDegree : ℕ) : ℤ) by push_cast; ring]
          simp_rw [zpow_neg, zpow_natCast]
          rw [show (2 : ℝ) ^ (2 * P.natDegree) = (2 : ℝ) ^ P.natDegree * (2 : ℝ) ^ P.natDegree by
            rw [← pow_add, two_mul]]; ring
        · rw [ite_eq_right hle, Nat.cast_zero, mul_zero, zero_mul]
          exact Finset.prod_nonneg (fun _ _ => by positivity)
    _ = ∏ P ∈ U, (1 + 3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))) := (Finset.prod_one_add U).symm
    _ ≤ Real.exp (∑ P ∈ U, 3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by
          have := Real.add_one_le_exp (3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))); linarith)
    _ ≤ Real.exp (3 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hpart : U = (Finset.Icc 2 a).biUnion (fun k => Char2Chowla.Part17a.monicIrredFinset k) := by
          ext P; simp only [U, Finset.mem_filter, Char2Chowla.Part17a.mem_smoothPrimes,
            Finset.mem_biUnion, Finset.mem_Icc, Char2Chowla.Part17a.mem_monicIrredFinset]
          exact ⟨fun ⟨⟨hIrr, hle⟩, h2⟩ => ⟨P.natDegree, ⟨h2, hle⟩, hIrr, rfl⟩,
            fun ⟨k, ⟨h2, ha⟩, hIrr, hdeg⟩ => ⟨⟨hIrr, hdeg ▸ ha⟩, hdeg ▸ h2⟩⟩
        rw [hpart, Finset.sum_biUnion]
        · calc ∑ k ∈ Finset.Icc 2 a, ∑ P ∈ Char2Chowla.Part17a.monicIrredFinset k,
                3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))
              ≤ ∑ k ∈ Finset.Icc 2 a, 3 * (1 / 2 : ℝ) ^ k := by
                refine Finset.sum_le_sum (fun k hk => ?_)
                have hk2 := (Finset.mem_Icc.mp hk).1
                have hcongr : (∑ P ∈ Char2Chowla.Part17a.monicIrredFinset k, 3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))) =
                    (Char2Chowla.Part17a.I2 k : ℝ) * (3 * (2 : ℝ) ^ (-(2 * k : ℤ))) := by
                  rw [Finset.sum_congr rfl (fun P hP => by rw [(Char2Chowla.Part17a.mem_monicIrredFinset.mp hP).2]),
                    Finset.sum_const, nsmul_eq_mul]; rfl
                rw [hcongr]
                have hI2 : (Char2Chowla.Part17a.I2 k : ℝ) ≤ (2 : ℝ) ^ k := by
                  have hup := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ k)
                  rw [Real.rpow_natCast] at hup
                  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
                  nlinarith [show (0 : ℝ) ≤ (Char2Chowla.Part17a.I2 k : ℝ) by positivity]
                calc (Char2Chowla.Part17a.I2 k : ℝ) * (3 * (2 : ℝ) ^ (-(2 * k : ℤ)))
                    ≤ (2 : ℝ) ^ k * (3 * (2 : ℝ) ^ (-(2 * k : ℤ))) := mul_le_mul_of_nonneg_right hI2 (by positivity)
                  _ = 3 * (1 / 2 : ℝ) ^ k := by
                      rw [show (-(2 * k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; rfl,
                        zpow_neg, zpow_natCast, one_div, inv_pow,
                        show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← pow_add, two_mul]]
                      field_simp
            _ ≤ 3 / 2 := by
                rw [← Finset.mul_sum]
                have hgeom : (∑ k ∈ Finset.Icc 2 a, (1 / 2 : ℝ) ^ k) ≤ 1 / 2 := by
                  by_cases ha2 : 2 ≤ a
                  · have hshift : (∑ k ∈ Finset.Icc 2 a, (1 / 2 : ℝ) ^ k) =
                        (1 / 4 : ℝ) * ∑ j ∈ Finset.range (a - 1), (1 / 2 : ℝ) ^ j := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_bij (fun k _ => k - 2)
                        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
                        (fun k₁ hk₁ k₂ hk₂ h => by
                          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
                        (fun j hj => ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                        (fun k hk => by
                          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_add,
                            Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1])
                    rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a - 1) := by positivity
                    have hrew : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (a - 1) - 1) / (1 / 2 - 1)) =
                        1 / 2 - 1 / 2 * (1 / 2 : ℝ) ^ (a - 1) := by ring
                    rw [hrew]; linarith
                  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
                linarith
        · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
          exact hij ((Char2Chowla.Part17a.mem_monicIrredFinset.mp hi).2.symm.trans
            (Char2Chowla.Part17a.mem_monicIrredFinset.mp hj).2)

private theorem one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem prod_le_prod_subset_real {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ i ∈ t, (1 : ℝ) ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℝ) ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real _ f (fun i hi => hf i (Finset.sdiff_subset hi))
  have h2 : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => by linarith [hf i (hst hi)])
  nlinarith

private theorem eulerFacSq_mul_le {A B : (ZMod 2)[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    eulerFacSq (A * B) ≤ eulerFacSq A * eulerFacSq B := by
  set SA := (Char2Chowla.Part17a.irredSupp A).filter (fun P => 2 ≤ P.natDegree)
  set SB := (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree)
  have hsub : (Char2Chowla.Part17a.irredSupp (A * B)).filter (fun P => 2 ≤ P.natDegree) ⊆ SA ∪ SB := by
    intro P hP
    have hm := Finset.mem_filter.mp hP; have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1
    have hPAB : P ∣ A * B := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hm.1)
    rcases hPr.dvd_or_dvd hPAB with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA).mp h1)), hm.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mp h2)), hm.2⟩)
  have h1ge : ∀ P : (ZMod 2)[X], (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)) := fun P => by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by positivity
    linarith
  have hprod : (∏ P ∈ (Char2Chowla.Part17a.irredSupp (A * B)).filter (fun P => 2 ≤ P.natDegree),
      (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      (∏ P ∈ SA, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) *
      (∏ P ∈ SB, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) := by
    calc _ ≤ ∏ P ∈ SA ∪ SB, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
          prod_le_prod_subset_real hsub _ (fun P _ => h1ge P)
      _ ≤ _ := by
          rw [← Finset.prod_union_inter]
          have hge1 : (1 : ℝ) ≤ ∏ P ∈ SA ∩ SB, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
            one_le_prod_real _ _ (fun P _ => h1ge P)
          have hnn : (0 : ℝ) ≤ ∏ P ∈ SA ∪ SB, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
            Finset.prod_nonneg (fun _ _ => by positivity)
          nlinarith
  unfold eulerFacSq; rw [← mul_pow]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) hprod 2

private theorem eulerFacSq_dvd_le {A B : (ZMod 2)[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hdvd : A ∣ B) :
    eulerFacSq A ≤ eulerFacSq B := by
  have hsub : (Char2Chowla.Part17a.irredSupp A).filter (fun P => 2 ≤ P.natDegree) ⊆
      (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree) := fun P hP => by
    have hm := Finset.mem_filter.mp hP; have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1
    have hPA := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hm.1)
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mp (dvd_trans hPA hdvd))), hm.2⟩
  unfold eulerFacSq
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity))
    (prod_le_prod_subset_real hsub _ (fun P _ => by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by positivity
      linarith)) 2

noncomputable def regime2Fiber (v₁ v₂ : (ZMod 2)[X]) (d Bcap : ℕ) (G A1' A2' : (ZMod 2)[X]) :
    Finset (Char2Chowla.Part16.MonicDeg d) :=
  (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
    ∃ P₁ P₂ : (ZMod 2)[X], F₁.1 + v₁ = G * A1' * P₁ ∧ F₁.1 + v₂ = G * A2' * P₂ ∧
      Irreducible P₁ ∧ d - Bcap ≤ P₁.natDegree ∧ Irreducible P₂ ∧ d - Bcap ≤ P₂.natDegree)

private theorem regime2_fiber_bound {v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (_hv2 : v₂.natDegree < d) (hcap : 2 * Bcap + 12 ≤ d)
    {G : (ZMod 2)[X]} (hG0 : G ≠ 0) (hGΔ : G ∣ v₁ + v₂)
    {a₁ a₂ : ℕ} (ha₁ : a₁ ≤ Bcap) (ha₂ : a₂ ≤ Bcap)
    (A1' : Char2Chowla.Part16.MonicDeg a₁) (A2' : Char2Chowla.Part16.MonicDeg a₂)
    (hcpr : IsCoprime A1'.1 A2'.1) :
    ((regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ) ≤
      (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ (v₁ + v₂).natDegree * 64 *
        eulerFacSq A1'.1 * eulerFacSq A2'.1 * eulerFacSq (v₁ + v₂) /
        (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  set Δ := v₁ + v₂
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  have hGm := Char2Chowla.Part17a.monic_of_ne_zero hG0
  by_cases hemp : (regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).Nonempty
  · obtain ⟨F₀, hF₀⟩ := hemp
    obtain ⟨P₁₀, P₂₀, hE1, hE2, hI1₀, hd1₀, _, _⟩ := (Finset.mem_filter.mp hF₀).2
    have hdegM1 : (F₀.1 + v₁).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₀.2.2]; exact hv1), F₀.2.2]
    have hP1₀_deg : P₁₀.natDegree = d - G.natDegree - a₁ := by
      have h1 : (G * A1'.1 * P₁₀).natDegree = d := hE1 ▸ hdegM1
      rw [Polynomial.natDegree_mul (hGm.mul A1'.2.1).ne_zero hI1₀.ne_zero,
        Polynomial.natDegree_mul hGm.ne_zero A1'.2.1.ne_zero, A1'.2.2] at h1; omega
    have hGa1 : G.natDegree + a₁ ≤ Bcap := by omega
    set N := d - G.natDegree - a₁ - a₂; set z := (d - 2 * Bcap) / 2
    have hz4 : 4 ≤ z := by omega
    have hzN : 2 * z ≤ N := by omega
    have hlin_sum : A1'.1 * P₁₀ + A2'.1 * P₂₀ = Δ /ₘ G := by
      have hmul : G * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = Δ := by
        calc G * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = (G * A1'.1 * P₁₀) + (G * A2'.1 * P₂₀) := by ring
          _ = (F₀.1 + v₁) + (F₀.1 + v₂) := by rw [← hE1, ← hE2]
          _ = Δ := by
            dsimp only [Δ]
            calc F₀.1 + v₁ + (F₀.1 + v₂) = (F₀.1 + F₀.1) + (v₁ + v₂) := by ring
              _ = v₁ + v₂ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
      have hdiv := Polynomial.modByMonic_add_div Δ G
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add] at hdiv
      exact mul_left_cancel₀ hGm.ne_zero (hmul.trans hdiv.symm)
    have hΔG0 : Δ /ₘ G ≠ 0 := fun h0 => by
      have hdiv := Polynomial.modByMonic_add_div Δ G
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add, h0, mul_zero] at hdiv
      exact hΔ0 hdiv.symm
    have hB0 : A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀) ≠ 0 := by
      rw [hlin_sum]; exact mul_ne_zero (mul_ne_zero A1'.2.1.ne_zero A2'.2.1.ne_zero) hΔG0
    have hex_t : ∀ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1,
        ∃ t : Polynomial.degreeLT (ZMod 2) N,
          F₁.1 + v₁ = G * A1'.1 * (A2'.1 * t.1 + P₁₀) ∧
          Irreducible (A2'.1 * t.1 + P₁₀) ∧ z < (A2'.1 * t.1 + P₁₀).natDegree ∧
          Irreducible (A1'.1 * t.1 + P₂₀) ∧ z < (A1'.1 * t.1 + P₂₀).natDegree := by
      intro F₁ hF₁
      obtain ⟨P₁, P₂, h1, h2, hI1, hd1, hI2, hd2⟩ := (Finset.mem_filter.mp hF₁).2
      have hdiff : A1'.1 * (P₁ + P₁₀) = A2'.1 * (P₂ + P₂₀) := by
        apply mul_left_cancel₀ hGm.ne_zero
        calc G * (A1'.1 * (P₁ + P₁₀)) = (F₁.1 + v₁) + (F₀.1 + v₁) := by rw [h1, hE1]; ring
          _ = F₁.1 + F₀.1 + (v₁ + v₁) := by ring
          _ = F₁.1 + F₀.1 + (v₂ + v₂) := by
              rw [Char2Chowla.Part17d.add_self_eq_zero_poly, Char2Chowla.Part17d.add_self_eq_zero_poly]
          _ = (F₁.1 + v₂) + (F₀.1 + v₂) := by ring
          _ = G * (A2'.1 * (P₂ + P₂₀)) := by rw [h2, hE2]; ring
      obtain ⟨t, ht⟩ := hcpr.symm.dvd_of_dvd_mul_left ⟨P₂ + P₂₀, hdiff⟩
      have ht_mem : t ∈ Polynomial.degreeLT (ZMod 2) N := by
        rw [Polynomial.mem_degreeLT]
        by_cases ht0 : t = 0
        · rw [ht0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hP1m := Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero
          have hP1₀m := Char2Chowla.Part17a.monic_of_ne_zero hI1₀.ne_zero
          have hP1deg : P₁.natDegree = d - G.natDegree - a₁ := by
            have hdm : (F₁.1 + v₁).natDegree = d := by
              rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv1), F₁.2.2]
            have h1' : (G * A1'.1 * P₁).natDegree = d := h1 ▸ hdm
            rw [Polynomial.natDegree_mul (hGm.mul A1'.2.1).ne_zero hP1m.ne_zero,
              Polynomial.natDegree_mul hGm.ne_zero A1'.2.1.ne_zero, A1'.2.2] at h1'; omega
          have hlt_add : (P₁ + P₁₀).natDegree < d - G.natDegree - a₁ := by
            rw [Polynomial.natDegree_lt_iff_degree_lt (fun h0 =>
              mul_ne_zero A2'.2.1.ne_zero ht0 (ht.symm.trans h0)), Polynomial.degree_lt_iff_coeff_zero]
            intro k hk; rw [Polynomial.coeff_add]
            by_cases hkeq : k = d - G.natDegree - a₁
            · subst hkeq; rw [← hP1deg, Polynomial.coeff_natDegree, hP1m.leadingCoeff,
                hP1deg, ← hP1₀_deg, Polynomial.coeff_natDegree, hP1₀m.leadingCoeff]; decide
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
          rw [ht, Polynomial.natDegree_mul A2'.2.1.ne_zero ht0, A2'.2.2] at hlt_add
          have htnat : t.natDegree < N := by omega
          rw [Polynomial.degree_eq_natDegree ht0]; exact WithBot.coe_lt_coe.mpr htnat
      have hP1_eq : A2'.1 * t + P₁₀ = P₁ := by
        rw [← ht, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      have hP2_eq : A1'.1 * t + P₂₀ = P₂ := by
        have hsum := mul_left_cancel₀ A2'.2.1.ne_zero (show A2'.1 * (P₂ + P₂₀) = A2'.1 * (A1'.1 * t) by
          rw [← hdiff, ht]; ring)
        rw [← hsum, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact ⟨⟨t, ht_mem⟩, by rw [hP1_eq, h1], by rw [hP1_eq]; exact hI1, by rw [hP1_eq]; omega,
        by rw [hP2_eq]; exact hI2, by rw [hP2_eq]; omega⟩
    have hinj : (regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).card ≤
        ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
          (fun t => Irreducible (A2'.1 * t.1 + P₁₀) ∧ z < (A2'.1 * t.1 + P₁₀).natDegree ∧
            Irreducible (A1'.1 * t.1 + P₂₀) ∧ z < (A1'.1 * t.1 + P₂₀).natDegree)).card := by
      let f : Char2Chowla.Part16.MonicDeg d → Polynomial.degreeLT (ZMod 2) N :=
        fun F₁ => if h : F₁ ∈ regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1 then Classical.choose (hex_t F₁ h) else 0
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro F₁ hF₁
        have hm := Finset.mem_coe.mp hF₁
        have hf : f F₁ = Classical.choose (hex_t F₁ hm) := dite_eq_left hm
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [hf]; exact (Classical.choose_spec (hex_t F₁ hm)).2
      · intro F₁ hF₁ F₂ hF₂ heq
        have hm1 := Finset.mem_coe.mp hF₁; have hm2 := Finset.mem_coe.mp hF₂
        have h1 := (Classical.choose_spec (hex_t F₁ hm1)).1; have h2 := (Classical.choose_spec (hex_t F₂ hm2)).1
        have hfeq : Classical.choose (hex_t F₁ hm1) = Classical.choose (hex_t F₂ hm2) := by
          simpa [f, hm1, hm2] using heq
        rw [hfeq, ← h2] at h1; exact Subtype.ext (add_right_cancel h1)
    have hsieve := selberg_two_linear_sieve hz4 hzN hB0
    have heul_le : eulerFacSq (A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀)) ≤
        eulerFacSq A1'.1 * eulerFacSq A2'.1 * eulerFacSq Δ := by
      rw [hlin_sum]
      have hΔGdvd : Δ /ₘ G ∣ Δ := by
        have hdiv := Polynomial.modByMonic_add_div Δ G
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add] at hdiv
        exact ⟨G, by rw [mul_comm, hdiv]⟩
      calc eulerFacSq (A1'.1 * A2'.1 * (Δ /ₘ G))
          ≤ eulerFacSq (A1'.1 * A2'.1) * eulerFacSq (Δ /ₘ G) :=
            eulerFacSq_mul_le (mul_ne_zero A1'.2.1.ne_zero A2'.2.1.ne_zero) hΔG0
        _ ≤ (eulerFacSq A1'.1 * eulerFacSq A2'.1) * eulerFacSq Δ :=
            mul_le_mul (eulerFacSq_mul_le A1'.2.1.ne_zero A2'.2.1.ne_zero)
              (eulerFacSq_dvd_le hΔG0 hΔ0 hΔGdvd) (eulerFacSq_nonneg _) (mul_nonneg (eulerFacSq_nonneg _) (eulerFacSq_nonneg _))
    have h2N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show z / 2 = (d - 2 * Bcap) / 4 by dsimp only [z]; omega] at hsieve
    calc ((regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ)
        ≤ _ := (by exact_mod_cast hinj : ((regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ) ≤ _).trans hsieve
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          calc (2 : ℝ) ^ N * 64 * eulerFacSq (A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀))
              ≤ ((2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree) * 64 *
                (eulerFacSq A1'.1 * eulerFacSq A2'.1 * eulerFacSq Δ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h2N (by norm_num)) heul_le (eulerFacSq_nonneg _) (by positivity)
            _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; have _ := eulerFacSq_nonneg Δ
    positivity

private theorem one_le_sum_of_mem {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) {a : α} (ha : a ∈ s) (h1 : (1 : ℝ) ≤ f a) :
    (1 : ℝ) ≤ ∑ x ∈ s, f x :=
  h1.trans (Finset.single_le_sum hf ha)

private theorem regime2_bad_cover {v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (hv2 : v₂.natDegree < d) :
    let Δ := v₁ + v₂
    let DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter
      (fun G => G.1 ≠ 0 ∧ G.1 ∣ Δ)
    let Bad := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
      (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))
    (Bad.card : ℝ) ≤
      ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
        ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
          if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0 := by
  intro Δ DivΔ Bad
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  have hpt : ∀ F₁ ∈ Bad, (1 : ℝ) ≤
      ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
        ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
          if IsCoprime A1'.1 A2'.1 ∧ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1 then (1 : ℝ) else 0 := by
    intro F₁ hF₁
    have hF1' : (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree) := by
      simpa [Bad] using hF₁
    obtain ⟨⟨P₁, hP₁, hd1⟩, ⟨P₂, hP₂, hd2⟩⟩ := hF1'
    have hM1d : (F₁.1 + v₁).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv1), F₁.2.2]
    have hM2d : (F₁.1 + v₂).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv2), F₁.2.2]
    have hM10 : F₁.1 + v₁ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hM1d; omega
    have hM20 : F₁.1 + v₂ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hM2d; omega
    have hP1pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₁
    have hP2pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₂
    obtain ⟨A1, hA1⟩ := (Char2Chowla.Part17a.dvd_iff_mult_pos hP1pr hM10).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₁)
    obtain ⟨A2, hA2⟩ := (Char2Chowla.Part17a.dvd_iff_mult_pos hP2pr hM20).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₂)
    have hA10 : A1 ≠ 0 := fun h0 => hM10 (by rw [hA1, h0, mul_zero])
    have hA20 : A2 ≠ 0 := fun h0 => hM20 (by rw [hA2, h0, mul_zero])
    set G := EuclideanDomain.gcd A1 A2
    have hG0 : G ≠ 0 := fun h0 => hA10 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hGA1 : G ∣ A1 := EuclideanDomain.gcd_dvd_left A1 A2
    have hGA2 : G ∣ A2 := EuclideanDomain.gcd_dvd_right A1 A2
    have hGΔ : G ∣ Δ := by
      have hsum : Δ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
        dsimp only [Δ]; linear_combination -F₁.1 * Char2Chowla.Part17d.two_eq_zero_poly
      rw [hsum]
      exact dvd_add (dvd_trans hGA1 ⟨P₁, by rw [hA1]; ring⟩) (dvd_trans hGA2 ⟨P₂, by rw [hA2]; ring⟩)
    have hGmem : G ∈ Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hG0]
      have hle : G.natDegree < Δ.natDegree + 1 := Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hGΔ hΔ0)
      exact WithBot.coe_lt_coe.mpr hle
    obtain ⟨A1', hA1'⟩ := hGA1; obtain ⟨A2', hA2'⟩ := hGA2
    have hA1'0 : A1' ≠ 0 := fun h0 => hA10 (by rw [hA1', h0, mul_zero])
    have hA2'0 : A2' ≠ 0 := fun h0 => hA20 (by rw [hA2', h0, mul_zero])
    have hA1'd : A1'.natDegree ≤ Bcap := le_trans (Polynomial.natDegree_le_of_dvd ⟨G, by rw [hA1']; ring⟩ hA10) (by
      have := congrArg Polynomial.natDegree hA1; rw [hM1d, Polynomial.natDegree_mul hP1pr.ne_zero hA10] at this; omega)
    have hA2'd : A2'.natDegree ≤ Bcap := le_trans (Polynomial.natDegree_le_of_dvd ⟨G, by rw [hA2']; ring⟩ hA20) (by
      have := congrArg Polynomial.natDegree hA2; rw [hM2d, Polynomial.natDegree_mul hP2pr.ne_zero hA20] at this; omega)
    have hcpr : IsCoprime A1' A2' := by
      refine ⟨EuclideanDomain.gcdA A1 A2, EuclideanDomain.gcdB A1 A2, mul_left_cancel₀ hG0 ?_⟩
      calc G * (EuclideanDomain.gcdA A1 A2 * A1' + EuclideanDomain.gcdB A1 A2 * A2')
          = A1 * EuclideanDomain.gcdA A1 A2 + A2 * EuclideanDomain.gcdB A1 A2 := by rw [hA1', hA2']; ring
        _ = G * 1 := by rw [mul_one]; exact (EuclideanDomain.gcd_eq_gcd_ab A1 A2).symm
    have hfib_mem : F₁ ∈ regime2Fiber v₁ v₂ d Bcap G A1' A2' := Finset.mem_filter.mpr
      ⟨Finset.mem_univ F₁, P₁, P₂, by rw [hA1, hA1']; ring, by rw [hA2, hA2']; ring,
        hP1pr.irreducible, hd1, hP2pr.irreducible, hd2⟩
    let term : ∀ (G0 : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1)) (b1 b2 : ℕ)
        (M1 : Char2Chowla.Part16.MonicDeg b1) (M2 : Char2Chowla.Part16.MonicDeg b2), ℝ :=
      fun G0 _ _ M1 M2 => if IsCoprime M1.1 M2.1 ∧ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G0.1 M1.1 M2.1 then 1 else 0
    have htnn : ∀ G0 b1 b2 M1 M2, 0 ≤ term G0 b1 b2 M1 M2 := fun _ _ _ _ _ => by
      dsimp only [term]; split_ifs <;> norm_num
    let G0 : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := ⟨G, hGmem⟩
    let M1 : Char2Chowla.Part16.MonicDeg A1'.natDegree := ⟨A1', Char2Chowla.Part17a.monic_of_ne_zero hA1'0, rfl⟩
    let M2 : Char2Chowla.Part16.MonicDeg A2'.natDegree := ⟨A2', Char2Chowla.Part17a.monic_of_ne_zero hA2'0, rfl⟩
    have h5 : (1 : ℝ) ≤ ∑ A2m : Char2Chowla.Part16.MonicDeg A2'.natDegree, term G0 A1'.natDegree A2'.natDegree M1 A2m :=
      one_le_sum_of_mem (fun _ _ => htnn _ _ _ _ _) (Finset.mem_univ M2) (by
        dsimp only [term, G0, M1, M2]; rw [ite_eq_left ⟨hcpr, hfib_mem⟩])
    have h4 : (1 : ℝ) ≤ ∑ A1m : Char2Chowla.Part16.MonicDeg A1'.natDegree,
        ∑ A2m : Char2Chowla.Part16.MonicDeg A2'.natDegree, term G0 A1'.natDegree A2'.natDegree A1m A2m :=
      one_le_sum_of_mem (fun _ _ => Finset.sum_nonneg (fun _ _ => htnn _ _ _ _ _)) (Finset.mem_univ M1) h5
    have h3 : (1 : ℝ) ≤ ∑ b2 ∈ Finset.range (Bcap + 1), ∑ A1m : Char2Chowla.Part16.MonicDeg A1'.natDegree,
        ∑ A2m : Char2Chowla.Part16.MonicDeg b2, term G0 A1'.natDegree b2 A1m A2m :=
      one_le_sum_of_mem (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => htnn _ _ _ _ _)))
        (Finset.mem_range.mpr (by omega)) h4
    have h2 : (1 : ℝ) ≤ ∑ b1 ∈ Finset.range (Bcap + 1), ∑ b2 ∈ Finset.range (Bcap + 1),
        ∑ A1m : Char2Chowla.Part16.MonicDeg b1, ∑ A2m : Char2Chowla.Part16.MonicDeg b2, term G0 b1 b2 A1m A2m :=
      one_le_sum_of_mem (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => htnn _ _ _ _ _)))) (Finset.mem_range.mpr (by omega)) h3
    exact one_le_sum_of_mem (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => htnn _ _ _ _ _)))))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ G0, hG0, hGΔ⟩) h2
  calc (Bad.card : ℝ) = ∑ _F₁ ∈ Bad, (1 : ℝ) := by simp
    _ ≤ ∑ F₁ ∈ Bad, ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
          ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
            if IsCoprime A1'.1 A2'.1 ∧ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1 then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ F₁ : Char2Chowla.Part16.MonicDeg d, ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
          ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
            if IsCoprime A1'.1 A2'.1 ∧ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1 then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))))
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun G _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a₁ _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a₂ _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun A1' _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun A2' _ => ?_)
        by_cases hc : IsCoprime A1'.1 A2'.1
        · simp only [hc, true_and, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext F₁; simp
        · simp [hc]

theorem regime2_density_bound {v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (hv2 : v₂.natDegree < d)
    (hcap : 2 * Bcap + 12 ≤ d) :
    let Δ := v₁ + v₂
    let CΔ : ℝ := 64 * Real.exp 3 *
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).card : ℝ) *
      (2 : ℝ) ^ Δ.natDegree * eulerFacSq Δ
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))).card : ℝ) /
      (2 : ℝ) ^ d ≤
      CΔ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  intro Δ CΔ
  set DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter
    (fun G => G.1 ≠ 0 ∧ G.1 ∣ Δ)
  have hcover := regime2_bad_cover hne hv1 hv2 (Bcap := Bcap)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
  have hDiv_card : (DivΔ.card : ℝ) ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hinner_a : ∀ G ∈ DivΔ, ∀ a₁ ∈ Finset.range (Bcap + 1), ∀ a₂ ∈ Finset.range (Bcap + 1),
      (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
      (2 : ℝ) ^ d * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
        (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) := by
    intro G hG a₁ ha₁ a₂ ha₂
    have ha1le : a₁ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
    have ha2le : a₂ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
    have hGm := Finset.mem_filter.mp hG
    set K := (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree * 64 * eulerFacSq Δ /
      (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2
    have hKnn : 0 ≤ K := by have _ := eulerFacSq_nonneg Δ; positivity
    have hsum2 : (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
        K * (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, eulerFacSq A1'.1) *
          (∑ A2' : Char2Chowla.Part16.MonicDeg a₂, eulerFacSq A2'.1) := by
      have hrew : K * (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, eulerFacSq A1'.1) *
          (∑ A2' : Char2Chowla.Part16.MonicDeg a₂, eulerFacSq A2'.1) =
          ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
            K * eulerFacSq A1'.1 * eulerFacSq A2'.1 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrew]; refine Finset.sum_le_sum (fun A1' _ => Finset.sum_le_sum (fun A2' _ => ?_))
      by_cases hc : IsCoprime A1'.1 A2'.1
      · rw [ite_eq_left hc]
        exact (regime2_fiber_bound hne hv1 hv2 hcap hGm.2.1 hGm.2.2 ha1le ha2le A1' A2' hc).trans_eq
          (by dsimp only [K]; ring)
      · rw [ite_eq_right hc]; have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; positivity
    have hE1 : (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, eulerFacSq A1'.1) ≤ (2 : ℝ) ^ a₁ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₁; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₁)] at h
    have hE2 : (∑ A2' : Char2Chowla.Part16.MonicDeg a₂, eulerFacSq A2'.1) ≤ (2 : ℝ) ^ a₂ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₂; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₂)] at h
    have h2eq : (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ a₁ * (2 : ℝ) ^ a₂ = (2 : ℝ) ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hexp3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by rw [← Real.exp_add]; congr 1; norm_num
    calc _ ≤ K * ((2 : ℝ) ^ a₁ * Real.exp (3 / 2)) * ((2 : ℝ) ^ a₂ * Real.exp (3 / 2)) :=
          hsum2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hKnn) hE2
            (Finset.sum_nonneg (fun _ _ => eulerFacSq_nonneg _)) (by positivity))
      _ = _ := by dsimp only [K]; rw [← hexp3, ← h2eq]; ring
  calc _ ≤ ∑ _G ∈ DivΔ, ∑ _a₁ ∈ Finset.range (Bcap + 1), ∑ _a₂ ∈ Finset.range (Bcap + 1),
          (2 : ℝ) ^ d * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) :=
        hcover.trans (Finset.sum_le_sum (fun G hG => Finset.sum_le_sum (fun a₁ ha₁ =>
          Finset.sum_le_sum (fun a₂ ha₂ => hinner_a G hG a₁ ha₁ a₂ ha₂))))
    _ = (DivΔ.card : ℝ) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ d * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).card : ℝ) *
          ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ d * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiv_card (sq_nonneg _))
          (by have _ := eulerFacSq_nonneg Δ; positivity)
    _ = CΔ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d := by
        dsimp only [CΔ]; ring

end Char2Chowla.Part24b2B2

end Merged_Part24b2B2Regime2Density

section Merged_Part24b2CFibreFactorization

namespace Char2Chowla.Part24b2C

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1
open scoped Classical

noncomputable def fibreShifts {L : ℕ} (h : Fin L → (ZMod 2)[X]) : Finset (ZMod 2)[X] :=
  Finset.univ.image (fun i => Char2Chowla.Part5.split1 (h i))

noncomputable def uShiftsAt {L : ℕ} (h : Fin L → (ZMod 2)[X]) (v : (ZMod 2)[X]) :
    Finset (ZMod 2)[X] :=
  (Finset.univ.filter (fun i => Char2Chowla.Part5.split1 (h i) = v)).image
    (fun i => Char2Chowla.Part5.split0 (h i))

noncomputable def shiftMaxDeg {L : ℕ} (h : Fin L → (ZMod 2)[X]) : ℕ :=
  Finset.univ.sup (fun i => max (Char2Chowla.Part5.split0 (h i)).natDegree
    (Char2Chowla.Part5.split1 (h i)).natDegree)

noncomputable def badShiftPoly {L : ℕ} (h : Fin L → (ZMod 2)[X]) : (ZMod 2)[X] :=
  (∏ p ∈ (fibreShifts h ×ˢ fibreShifts h).filter (fun p => p.1 ≠ p.2), (p.1 + p.2)) *
    ∏ v ∈ fibreShifts h, ∏ p ∈ (uShiftsAt h v ×ˢ uShiftsAt h v).filter (fun p => p.1 ≠ p.2),
      (p.1 + p.2)

theorem fibreShifts_card_pos {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) :
    1 ≤ (fibreShifts h).card := by
  have hmem : Char2Chowla.Part5.split1 (h ⟨0, by omega⟩) ∈ fibreShifts h :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  exact Finset.card_pos.mpr ⟨_, hmem⟩

theorem fibreShifts_card_le {L : ℕ} (h : Fin L → (ZMod 2)[X]) :
    (fibreShifts h).card ≤ L := by
  unfold fibreShifts
  simpa using (Finset.card_image_le (f := fun i => Char2Chowla.Part5.split1 (h i)) (s := Finset.univ))

theorem uShiftsAt_card_pos {L : ℕ} {h : Fin L → (ZMod 2)[X]} {v : (ZMod 2)[X]}
    (hv : v ∈ fibreShifts h) : 1 ≤ (uShiftsAt h v).card := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
  exact Finset.card_pos.mpr ⟨Char2Chowla.Part5.split0 (h i),
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩⟩

theorem uShiftsAt_card_le {L : ℕ} (h : Fin L → (ZMod 2)[X]) (v : (ZMod 2)[X]) :
    (uShiftsAt h v).card ≤ L := by
  calc (uShiftsAt h v).card
      ≤ (Finset.univ.filter (fun i : Fin L => Char2Chowla.Part5.split1 (h i) = v)).card :=
        Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = L := by simp

theorem split_deg_le_shiftMaxDeg {L : ℕ} (h : Fin L → (ZMod 2)[X]) (i : Fin L) :
    (Char2Chowla.Part5.split0 (h i)).natDegree ≤ shiftMaxDeg h ∧
    (Char2Chowla.Part5.split1 (h i)).natDegree ≤ shiftMaxDeg h := by
  have hle : max (Char2Chowla.Part5.split0 (h i)).natDegree
      (Char2Chowla.Part5.split1 (h i)).natDegree ≤ shiftMaxDeg h :=
    Finset.le_sup (f := fun j => max (Char2Chowla.Part5.split0 (h j)).natDegree
      (Char2Chowla.Part5.split1 (h j)).natDegree) (Finset.mem_univ i)
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

theorem badShiftPoly_ne_zero {L : ℕ} (h : Fin L → (ZMod 2)[X]) : badShiftPoly h ≠ 0 := by
  unfold badShiftPoly
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => ?_))
    (Finset.prod_ne_zero_iff.mpr (fun v _ => Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)))
  · intro h0; exact (Finset.mem_filter.mp hp).2 (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  · intro h0; exact (Finset.mem_filter.mp hp).2 (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)

theorem badShiftPoly_monic {L : ℕ} (h : Fin L → (ZMod 2)[X]) : (badShiftPoly h).Monic :=
  Char2Chowla.Part17a.monic_of_ne_zero (badShiftPoly_ne_zero h)

theorem dvd_badShiftPoly_of_ne_fibre {L : ℕ} {h : Fin L → (ZMod 2)[X]} {v₁ v₂ : (ZMod 2)[X]}
    (hv₁ : v₁ ∈ fibreShifts h) (hv₂ : v₂ ∈ fibreShifts h) (hne : v₁ ≠ v₂) :
    v₁ + v₂ ∣ badShiftPoly h := by
  unfold badShiftPoly
  have hmem : (v₁, v₂) ∈ (fibreShifts h ×ˢ fibreShifts h).filter (fun p => p.1 ≠ p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun p : (ZMod 2)[X] × (ZMod 2)[X] => p.1 + p.2) hmem) _

theorem dvd_badShiftPoly_of_ne_uShift {L : ℕ} {h : Fin L → (ZMod 2)[X]} {v u₁ u₂ : (ZMod 2)[X]}
    (hv : v ∈ fibreShifts h) (hu₁ : u₁ ∈ uShiftsAt h v) (hu₂ : u₂ ∈ uShiftsAt h v) (hne : u₁ ≠ u₂) :
    u₁ + u₂ ∣ badShiftPoly h := by
  unfold badShiftPoly
  have hmem : (u₁, u₂) ∈ (uShiftsAt h v ×ˢ uShiftsAt h v).filter (fun p => p.1 ≠ p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hne⟩
  exact dvd_mul_of_dvd_right (dvd_trans (Finset.dvd_prod_of_mem
    (fun p : (ZMod 2)[X] × (ZMod 2)[X] => p.1 + p.2) hmem)
    (Finset.dvd_prod_of_mem (fun w => ∏ p ∈ (uShiftsAt h w ×ˢ uShiftsAt h w).filter (fun p => p.1 ≠ p.2), (p.1 + p.2)) hv)) _

theorem prod_muZMod2_eq_prod_fibres {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (F₀ F₁ : (ZMod 2)[X]) :
    (∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) =
      ∏ v ∈ fibreShifts h, ∏ u ∈ uShiftsAt h v,
        Char2Chowla.Part5.muZMod2 ((F₀ + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin L)), Char2Chowla.Part5.split1 (h i) ∈ fibreShifts h :=
    fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  unfold uShiftsAt
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hv : Char2Chowla.Part5.split1 (h i) = v := (Finset.mem_filter.mp hi).2
    congr 1
    rw [← hv, CharTwo.add_sq, CharTwo.add_sq]
    have hsp := (Char2Chowla.Part5.frobenius_split_exists (h i)).symm
    calc F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i
        = F₀ ^ 2 + Polynomial.X * F₁ ^ 2 +
            (Char2Chowla.Part5.split0 (h i) ^ 2 + Polynomial.X * Char2Chowla.Part5.split1 (h i) ^ 2) := by rw [hsp]
      _ = _ := by ring
  · intro i hi j hj heq
    dsimp only at heq
    have hv1 : Char2Chowla.Part5.split1 (h i) = v := (Finset.mem_filter.mp hi).2
    have hv2 : Char2Chowla.Part5.split1 (h j) = v := (Finset.mem_filter.mp hj).2
    apply hinj
    rw [Char2Chowla.Part5.frobenius_split_exists (h i), Char2Chowla.Part5.frobenius_split_exists (h j),
      heq, hv1, hv2]

private lemma zmod8_mul_sign_split (a b c : ZMod 8)
    (ha : a = 1 ∨ a = 5) (hb : b = 1 ∨ b = 5) (heq : a = b * c) :
    (if a = 1 then (1 : ℤ) else -1) =
      (if c = 1 then (1 : ℤ) else -1) * (if b = 1 then (1 : ℤ) else -1) := by
  revert a b c; decide

private lemma liftZMod2'_props_local (p : (ZMod 2)[X]) :
    (Char2Chowla.Part15b.liftZMod2' p).map (Int.castRingHom (ZMod 2)) = p ∧
    (Char2Chowla.Part15b.liftZMod2' p).natDegree ≤ p.natDegree := by
  refine ⟨?_, ?_⟩
  · ext k
    rw [Polynomial.coeff_map, Int.coe_castRingHom]
    unfold Char2Chowla.Part15b.liftZMod2'
    rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; rw [ite_eq_right (by omega : ¬ (k = j)), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero (fun j hj => by
        have := Finset.mem_range.mp hj; rw [ite_eq_right (by omega : ¬ (k = j)), mul_zero]),
        Int.cast_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · unfold Char2Chowla.Part15b.liftZMod2'
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
    have hlt := Finset.mem_range.mp hj
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

private lemma liftZMod2'_monic_deg_local {p : (ZMod 2)[X]} (hp : p.Monic) :
    (Char2Chowla.Part15b.liftZMod2' p).Monic ∧
    (Char2Chowla.Part15b.liftZMod2' p).natDegree = p.natDegree := by
  obtain ⟨hmap, hle⟩ := liftZMod2'_props_local p
  have hge : p.natDegree ≤ (Char2Chowla.Part15b.liftZMod2' p).natDegree := by
    have h := Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod 2))
      (p := Char2Chowla.Part15b.liftZMod2' p)
    rwa [hmap] at h
  have hdeg : (Char2Chowla.Part15b.liftZMod2' p).natDegree = p.natDegree := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
  have hval : (Char2Chowla.Part15b.liftZMod2' p).coeff p.natDegree = ((p.coeff p.natDegree).val : ℤ) := by
    unfold Char2Chowla.Part15b.liftZMod2'
    rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single p.natDegree]
    · simp
    · intro j _ hjk; rw [ite_eq_right (by omega : ¬ (p.natDegree = j)), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hval, Polynomial.coeff_natDegree, hp.leadingCoeff]; decide

noncomputable def evenInfSign (F₀_base M : (ZMod 2)[X]) : ℤ :=
  if ((-1 : ZMod 8) ^ F₀_base.natDegree *
      ((Char2Chowla.Part10.polyRes
        (Char2Chowla.Part15a.frobLift (Char2Chowla.Part15b.liftZMod2' F₀_base)
          (Char2Chowla.Part15b.liftZMod2' M))
        (Char2Chowla.Part15a.henselB (Char2Chowla.Part15b.liftZMod2' F₀_base)
          (Char2Chowla.Part15b.liftZMod2' M)) : ℤ) : ZMod 8)) = 1
  then 1 else -1

noncomputable def oddInfSign (m : ℕ) : ℤ :=
  -(if ((-1 : ZMod 8) ^ ((2 * m + 1) * (2 * m) / 2) *
      ((2 * (m : ℤ) + 1) ^ (2 * m + 1) : ZMod 8)) = 1 then 1 else -1)

theorem abs_evenInfSign (F₀_base M : (ZMod 2)[X]) : |evenInfSign F₀_base M| = 1 := by
  unfold evenInfSign; split_ifs <;> decide

theorem abs_oddInfSign (m : ℕ) : |oddInfSign m| = 1 := by
  unfold oddInfSign; split_ifs <;> decide

theorem muZMod2_frob_single_even {m : ℕ} {F₀_base δ M W : (ZMod 2)[X]}
    (hFb : F₀_base.Monic) (hFbd : F₀_base.natDegree = m)
    (hMm : M.Monic) (hd1 : 1 ≤ M.natDegree) (hdm : M.natDegree < m)
    (hδdeg : m + δ.natDegree ≤ 2 * M.natDegree)
    (hcop : IsCoprime (F₀_base + δ) M) (hW : M ^ 2 ∣ (F₀_base + δ) * W - 1) :
    Char2Chowla.Part5.muZMod2 ((F₀_base + δ) ^ 2 + Polynomial.X * M ^ 2) =
      evenInfSign F₀_base M * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17c.phiDF M (F₀_base + δ) W) := by
  set F₀ := F₀_base + δ
  set R := F₀ %ₘ M; set q := F₀ /ₘ M
  have hF₀eq : F₀ = R + M * q := (Polynomial.modByMonic_add_div F₀ M).symm
  have hcopR : IsCoprime R M := by
    obtain ⟨u, v, huv⟩ := hcop; exact ⟨u, v + q * u, by rw [hF₀eq] at huv; linear_combination huv⟩
  obtain ⟨V, hV⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv M R hcopR
  set W' := V + M * q * V ^ 2
  have hW' : M ^ 2 ∣ F₀ * W' - 1 := by rw [hF₀eq]; exact Char2Chowla.Part17f.sq_dvd_mul_W_sub_one hV
  have hWdiff : M ^ 2 ∣ W - W' := Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcop.pow_right (n := 2))
    (by rw [show F₀ * (W - W') = (F₀ * W - 1) - (F₀ * W' - 1) by ring]; exact dvd_sub hW hW')
  have hphiW : Char2Chowla.Part17c.phiDF M F₀ W = Char2Chowla.Part15b.finTrace M R V q := by
    rw [Char2Chowla.Part17f.phiDF_congr hMm hd1 hWdiff, hF₀eq, ← Char2Chowla.Part17f.finTrace_eq_phiDF hMm hd1 hV]
  set Ft0 := Char2Chowla.Part15b.liftZMod2' F₀_base
  set ht0 := Char2Chowla.Part15b.liftZMod2' δ
  set Mt := Char2Chowla.Part15b.liftZMod2' M
  have hFt0m : Ft0.Monic := (liftZMod2'_monic_deg_local hFb).1
  have hFt0d : Ft0.natDegree = F₀_base.natDegree := (liftZMod2'_monic_deg_local hFb).2
  have hMtm : Mt.Monic := (liftZMod2'_monic_deg_local hMm).1
  have hMtd : Mt.natDegree = M.natDegree := (liftZMod2'_monic_deg_local hMm).2
  have hhtle : ht0.natDegree ≤ δ.natDegree := (liftZMod2'_props_local δ).2
  have hdegb : Ft0.natDegree + ht0.natDegree ≤ 2 * Mt.natDegree := by omega
  have hlt_ht : ht0.natDegree < Ft0.natDegree := by omega
  have hFt_mon : (Ft0 + ht0).Monic := hFt0m.add_of_left
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (by rw [Polynomial.degree_eq_natDegree hFt0m.ne_zero]; exact WithBot.coe_lt_coe.mpr hlt_ht))
  have hFt_deg : (Ft0 + ht0).natDegree = m := by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_ht, hFt0d, hFbd]
  set Fint := Char2Chowla.Part15a.frobLift (Ft0 + ht0) Mt
  have hFint_m : Fint.Monic := Char2Chowla.Part15a.frobLift_monic hFt_mon hMtm (by omega)
  have hFint_d : Fint.natDegree = 2 * m := by rw [Char2Chowla.Part15a.frobLift_natDegree hMtm (by omega), hFt_deg]
  have hFint_map : Fint.map (Int.castRingHom (ZMod 2)) = F₀ ^ 2 + Polynomial.X * M ^ 2 := by
    unfold Fint Char2Chowla.Part15a.frobLift
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow,
      Polynomial.map_add, (liftZMod2'_props_local F₀_base).1, (liftZMod2'_props_local δ).1,
      (liftZMod2'_props_local M).1]
  have hsq : Squarefree (Fint.map (Int.castRingHom (ZMod 2))) := by
    rw [hFint_map]; exact (Char2Chowla.Part17c.squarefree_frob_iff_isCoprime F₀ M).mpr hcop
  have hmu := Char2Chowla.Part13.stickelberger_moebius_from_signedDisc_mod8 Fint hFint_m hsq
  rw [hFint_d, show (-1 : ℤ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, mul_one, hFint_map] at hmu
  have hswan := Char2Chowla.Part13.stickelberger_swan_mod8_unconditional Fint hFint_m hsq
  have ha15 : ((Char2Chowla.Part13.signedDisc Fint : ℤ) : ZMod 8) = 1 ∨
      ((Char2Chowla.Part13.signedDisc Fint : ℤ) : ZMod 8) = 5 := by
    rw [hswan]; split_ifs <;> simp
  have hphi : ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (Ft0 + ht0) Mt) Fint : ℤ) : ZMod 8) =
      if Char2Chowla.Part15b.finTrace M R V q = 0 then 1 else 5 :=
    Char2Chowla.Part15c.finite_place_euler_factor_bridge (Ft0 + ht0) Mt M R q V
      hFt_mon hMtm hMm hd1 (liftZMod2'_props_local M).1
      (by rw [Polynomial.map_add, (liftZMod2'_props_local F₀_base).1, (liftZMod2'_props_local δ).1]; exact hF₀eq) hcopR hV
  have hsplit := Char2Chowla.Part15a.signedDisc13_mod8_hensel_split hFt_mon hMtm (by omega)
  have hcancel := Char2Chowla.Part15a.infinity_place_resultant_mod8_cancel hFt0m hMtm (by omega) (by omega) hdegb
  have hswap : Char2Chowla.Part10.polyRes Fint (Char2Chowla.Part15a.henselA (Ft0 + ht0) Mt) =
      Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (Ft0 + ht0) Mt) Fint :=
    (Char2Chowla.Part10.polyRes_swap_even_deg (Char2Chowla.Part15a.henselA_monic hMtm (by omega)) hFint_m
      (by rw [Char2Chowla.Part15a.henselA_natDegree hMtm (by omega)]; exact ⟨Mt.natDegree, by ring⟩)).symm
  have heq8 : ((Char2Chowla.Part13.signedDisc Fint : ℤ) : ZMod 8) =
      ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (Ft0 + ht0) Mt) Fint : ℤ) : ZMod 8) *
      ((-1 : ZMod 8) ^ F₀_base.natDegree *
        ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.frobLift Ft0 Mt)
          (Char2Chowla.Part15a.henselB Ft0 Mt) : ℤ) : ZMod 8)) := by
    rw [hsplit, hcancel, hswap, hFt_deg, hFbd]; ring
  have hb15 : ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (Ft0 + ht0) Mt) Fint : ℤ) : ZMod 8) = 1 ∨
      ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (Ft0 + ht0) Mt) Fint : ℤ) : ZMod 8) = 5 := by
    rw [hphi]; split_ifs <;> simp
  change UniqueFactorizationMonoid.moebius (F₀ ^ 2 + Polynomial.X * M ^ 2) = _
  rw [← hmu, zmod8_mul_sign_split _ _ _ ha15 hb15 heq8]
  unfold evenInfSign; rw [hphi, hphiW]
  congr 1; unfold Char2Chowla.Part2.signZ2
  by_cases hz : Char2Chowla.Part15b.finTrace M R V q = 0
  · simp [hz]
  · simp [hz]; decide

theorem muZMod2_frob_single_odd {m : ℕ} (hm : 1 ≤ m) {F₀ M W : (ZMod 2)[X]}
    (hF₀ : F₀.natDegree ≤ m) (hMm : M.Monic) (hMd : M.natDegree = m)
    (hcop : IsCoprime F₀ M) (hW : M ^ 2 ∣ F₀ * W - 1) :
    Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * M ^ 2) =
      oddInfSign m * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17c.phiDF M F₀ W) := by
  have hd1 : 1 ≤ M.natDegree := by omega
  set R := F₀ %ₘ M; set q := F₀ /ₘ M
  have hF₀eq : F₀ = R + M * q := (Polynomial.modByMonic_add_div F₀ M).symm
  have hcopR : IsCoprime R M := by
    obtain ⟨u, v, huv⟩ := hcop; exact ⟨u, v + q * u, by rw [hF₀eq] at huv; linear_combination huv⟩
  obtain ⟨V, hV⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv M R hcopR
  set W' := V + M * (q + M ^ 5) * V ^ 2
  have hW' : M ^ 2 ∣ (F₀ + M ^ 6) * W' - 1 := by
    rw [show F₀ + M ^ 6 = R + M * (q + M ^ 5) by rw [hF₀eq]; ring]
    exact Char2Chowla.Part17f.sq_dvd_mul_W_sub_one hV
  have hWdiff : M ^ 2 ∣ W - W' := Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcop.pow_right (n := 2))
    (by rw [show F₀ * (W - W') = (F₀ * W - 1) - ((F₀ + M ^ 6) * W' - 1) + M ^ 6 * W' by ring]
        exact dvd_add (dvd_sub hW hW') (dvd_mul_of_dvd_left ⟨M ^ 4, by ring⟩ _))
  have hphi_pow6 : Char2Chowla.Part17c.phiDF M (F₀ + M ^ 6) W' = Char2Chowla.Part17c.phiDF M F₀ W' := by
    have hs1 : Char2Chowla.Part5.split1 (M ^ 6) = 0 :=
      (Char2Chowla.Part5.frobenius_split_unique (F := M ^ 6)
        (A := Char2Chowla.Part5.split0 (M ^ 6)) (B := Char2Chowla.Part5.split1 (M ^ 6))
        (A' := M ^ 3) (B' := 0)
        (by rw [← Char2Chowla.Part5.frobenius_split_exists (M ^ 6)]; ring)).2
    unfold Char2Chowla.Part17c.phiDF; rw [(Char2Chowla.Part17f.split_add F₀ (M ^ 6)).2, hs1, add_zero]
  have hphiW : Char2Chowla.Part17c.phiDF M F₀ W = Char2Chowla.Part15b.finTrace M R V (q + M ^ 5) := by
    rw [Char2Chowla.Part17f.phiDF_congr hMm hd1 hWdiff, ← hphi_pow6,
      show F₀ + M ^ 6 = R + M * (q + M ^ 5) by rw [hF₀eq]; ring,
      ← Char2Chowla.Part17f.finTrace_eq_phiDF hMm hd1 hV]
  set Ft0 := Char2Chowla.Part15b.liftZMod2' F₀
  set Mt := Char2Chowla.Part15b.liftZMod2' M
  have hMtm : Mt.Monic := (liftZMod2'_monic_deg_local hMm).1
  have hMtd : Mt.natDegree = M.natDegree := (liftZMod2'_monic_deg_local hMm).2
  have hFt0le : Ft0.natDegree ≤ Mt.natDegree := by rw [hMtd, hMd]; exact le_trans (liftZMod2'_props_local F₀).2 hF₀
  set Fint := Char2Chowla.Part15a.frobLift Ft0 Mt
  have hFint_m : Fint.Monic := by
    unfold Fint Char2Chowla.Part15a.frobLift
    have hXm : (Polynomial.X * Mt ^ 2).Monic := Polynomial.monic_X.mul (hMtm.pow 2)
    have hlt_nat : (Ft0 ^ 2).natDegree < (Polynomial.X * Mt ^ 2).natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.Monic.natDegree_mul Polynomial.monic_X (hMtm.pow 2),
        Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
    exact hXm.add_of_right (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by rw [Polynomial.degree_eq_natDegree hXm.ne_zero]; exact WithBot.coe_lt_coe.mpr hlt_nat))
  have hFint_d : Fint.natDegree = 2 * m + 1 := by
    unfold Fint Char2Chowla.Part15a.frobLift
    have hXd : (Polynomial.X * Mt ^ 2).natDegree = 2 * m + 1 := by
      rw [Polynomial.Monic.natDegree_mul Polynomial.monic_X (hMtm.pow 2), Polynomial.natDegree_X,
        Polynomial.natDegree_pow, hMtd, hMd]; ring
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [Polynomial.natDegree_pow, hXd]; omega), hXd]
  have hFint_map : Fint.map (Int.castRingHom (ZMod 2)) = F₀ ^ 2 + Polynomial.X * M ^ 2 := by
    unfold Fint Char2Chowla.Part15a.frobLift
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow,
      (liftZMod2'_props_local F₀).1, (liftZMod2'_props_local M).1]
  have hsq : Squarefree (Fint.map (Int.castRingHom (ZMod 2))) := by
    rw [hFint_map]; exact (Char2Chowla.Part17c.squarefree_frob_iff_isCoprime F₀ M).mpr hcop
  have hmu := Char2Chowla.Part13.stickelberger_moebius_from_signedDisc_mod8 Fint hFint_m hsq
  rw [hFint_d, show (-1 : ℤ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, hFint_map] at hmu
  have ha15 : ((Char2Chowla.Part13.signedDisc Fint : ℤ) : ZMod 8) = 1 ∨
      ((Char2Chowla.Part13.signedDisc Fint : ℤ) : ZMod 8) = 5 := by
    rw [Char2Chowla.Part13.stickelberger_swan_mod8_unconditional Fint hFint_m hsq]; split_ifs <;> simp
  have hphi : ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA Ft0 Mt) Fint : ℤ) : ZMod 8) =
      if Char2Chowla.Part15b.finTrace M R V (q + M ^ 5) = 0 then 1 else 5 :=
    Char2Chowla.Part20a1.odd_finite_place_euler_factor_bridge hMtm (by omega) hFt0le
      hMm hd1 (liftZMod2'_props_local M).1 (by rw [(liftZMod2'_props_local F₀).1, hF₀eq]) hcopR hV
  have hs1 : ((Char2Chowla.Part13.signedDisc Fint : ℤ) : ZMod 8) =
      ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA Ft0 Mt) Fint : ℤ) : ZMod 8) *
      ((-1 : ZMod 8) ^ ((2 * m + 1) * (2 * m) / 2) * ((2 * (m : ℤ) + 1) ^ (2 * m + 1) : ZMod 8)) := by
    rw [Char2Chowla.Part15a.signedDisc13_eq_signedDisc10 hFint_m (by omega)]
    unfold Char2Chowla.Part10.signedDisc
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Char2Chowla.Part15a.polyRes_derivative_frobLift_mod8,
      Char2Chowla.Part20a1.odd_henselB_eq hMtm (by omega) hFt0le,
      Char2Chowla.Part10.polyRes_C_right, hFint_d, hMtd, hMd,
      (Char2Chowla.Part10.polyRes_swap_even_deg (Char2Chowla.Part15a.henselA_monic hMtm (by omega)) hFint_m
        (by rw [Char2Chowla.Part15a.henselA_natDegree hMtm (by omega)]; exact ⟨Mt.natDegree, by ring⟩)).symm]
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have hb15 : ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA Ft0 Mt) Fint : ℤ) : ZMod 8) = 1 ∨
      ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA Ft0 Mt) Fint : ℤ) : ZMod 8) = 5 := by
    rw [hphi]; split_ifs <;> simp
  have hmu' : Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * M ^ 2) =
      -(if ((Char2Chowla.Part13.signedDisc Fint : ℤ) : ZMod 8) = 1 then (1 : ℤ) else -1) := by
    change UniqueFactorizationMonoid.moebius (F₀ ^ 2 + Polynomial.X * M ^ 2) = _; linarith
  rw [hmu', zmod8_mul_sign_split _ _ _ ha15 hb15 hs1, hphi, hphiW]
  unfold oddInfSign Char2Chowla.Part2.signZ2
  by_cases hz : Char2Chowla.Part15b.finTrace M R V (q + M ^ 5) = 0
  · simp [hz]
  · have h51 : ((5 : ZMod 8) = 1) ↔ False := by decide
    simp [hz, h51]

noncomputable def chiSingleHcan (M u : (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) : ℤ :=
  let H := Char2Chowla.Part17a.sqfullPart M
  let G := frobNormMap x + u
  if IsCoprime G H then
    Char2Chowla.Part2.signZ2 (Char2Chowla.Part17c.phiH M G (Char2Chowla.Part17f.invHsq H G))
  else 0

theorem abs_chiSingleHcan_le_one (M u : (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    |chiSingleHcan M u x| ≤ 1 := by
  unfold chiSingleHcan; dsimp only; split_ifs
  · rw [Char2Chowla.Part2.abs_signZ2]
  · simp

theorem chiSingleHcan_periodic {M u R : (ZMod 2)[X]} (hHR : Char2Chowla.Part17a.sqfullPart M ∣ R)
    (x δ : (ZMod 2)[X] × (ZMod 2)[X]) (h1 : R ∣ δ.1) (h2 : R ∣ δ.2) :
    chiSingleHcan M u (x + δ) = chiSingleHcan M u x := by
  set H := Char2Chowla.Part17a.sqfullPart M
  have hH1 : H ∣ δ.1 := dvd_trans hHR h1
  have hH2 : H ∣ δ.2 := dvd_trans hHR h2
  have hHsq : H ^ 2 ∣ (frobNormMap (x + δ) + u) - (frobNormMap x + u) := by
    rw [frobNormMap_add]
    have heq : frobNormMap x + frobNormMap δ + u - (frobNormMap x + u) = δ.1 ^ 2 + Polynomial.X * δ.2 ^ 2 := by
      unfold frobNormMap; ring
    rw [heq]; exact dvd_add (pow_dvd_pow_of_dvd hH1 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hH2 2) _)
  have hcop_iff : IsCoprime (frobNormMap (x + δ) + u) H ↔ IsCoprime (frobNormMap x + u) H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans ⟨H, by ring⟩ hHsq)
  unfold chiSingleHcan; dsimp only
  by_cases hc : IsCoprime (frobNormMap x + u) H
  · have hc' : IsCoprime (frobNormMap (x + δ) + u) H := hcop_iff.mpr hc
    rw [ite_eq_left hc', ite_eq_left hc]
    have hWdiff : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H (frobNormMap (x + δ) + u) -
        Char2Chowla.Part17f.invHsq H (frobNormMap x + u) := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hc.pow_right (n := 2)) ?_
      have heq : (frobNormMap x + u) * (Char2Chowla.Part17f.invHsq H (frobNormMap (x + δ) + u) -
          Char2Chowla.Part17f.invHsq H (frobNormMap x + u)) =
          ((frobNormMap (x + δ) + u) * Char2Chowla.Part17f.invHsq H (frobNormMap (x + δ) + u) - 1) -
          ((frobNormMap x + u) * Char2Chowla.Part17f.invHsq H (frobNormMap x + u) - 1) -
          ((frobNormMap (x + δ) + u) - (frobNormMap x + u)) *
            Char2Chowla.Part17f.invHsq H (frobNormMap (x + δ) + u) := by ring
      rw [heq]
      exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec hc') (Char2Chowla.Part17f.invHsq_spec hc))
        (dvd_mul_of_dvd_left hHsq _)
    exact congrArg Char2Chowla.Part2.signZ2 (Char2Chowla.Part17c.phiH_congr hHsq hWdiff)
  · rw [ite_eq_right (fun h => hc (hcop_iff.mp h)), ite_eq_right hc]

theorem prod_chiMultiP_singleton (M : (ZMod 2)[X]) {U : Finset (ZMod 2)[X]} (hU : U.Nonempty)
    (P : (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    (∏ u ∈ U, chiMultiP M {u} P x) = chiMultiP M U P x := by
  unfold chiMultiP
  split_ifs with hIrr
  · have hP : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
    unfold chiMultiPaux
    by_cases hp : poleCoord P x ∈ poleSet P U
    · rw [ite_eq_left hp]
      obtain ⟨u, huU, hueq⟩ := Finset.mem_image.mp hp
      refine Finset.prod_eq_zero huU ?_
      rw [ite_eq_left (by simp [poleSet, hueq])]
    · rw [ite_eq_right hp]
      have hne : ∀ u ∈ U, poleCoord P x ∉ poleSet P {u} := fun u hu hmem => by
        have hmem' : poleCoord P x = Char2Chowla.Part17b.etaLocal P u := by simpa [poleSet] using hmem
        exact hp (Finset.mem_image.mpr ⟨u, hu, hmem'.symm⟩)
      rw [Finset.prod_congr rfl (fun u hu => by rw [ite_eq_right (hne u hu), Finset.sum_singleton]),
        Char2Chowla.Part17f.prod_signZ2]
  · obtain ⟨u₀, hu₀⟩ := hU
    exact Finset.prod_eq_zero hu₀ rfl

theorem single_crt_split_of_sign {M u : (ZMod 2)[X]} (hMm : M.Monic) (hd1 : 1 ≤ M.natDegree)
    (x : (ZMod 2)[X] × (ZMod 2)[X]) (ε : ℤ)
    (hcop_eq : ∀ W : (ZMod 2)[X], IsCoprime (frobNormMap x + u) M → M ^ 2 ∣ (frobNormMap x + u) * W - 1 →
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * M ^ 2) =
        ε * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17c.phiDF M (frobNormMap x + u) W)) :
    Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * M ^ 2) =
      ε * chiSingleHcan M u x *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart M), chiMultiP M {u} P x := by
  have hM0 : M ≠ 0 := hMm.ne_zero
  set G := frobNormMap x + u
  set H := Char2Chowla.Part17a.sqfullPart M
  have hMsplit := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hM0
  by_cases hcop : IsCoprime G M
  · obtain ⟨W, hW⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv M G hcop
    rw [hcop_eq W hcop hW]
    have hcopH : IsCoprime G H := by
      obtain ⟨a, b, hab⟩ := hcop
      exact ⟨a, b * Char2Chowla.Part17a.sqfreePart M, by rw [hMsplit] at hab; linear_combination hab⟩
    have hHsq : H ^ 2 ∣ M ^ 2 := ⟨(Char2Chowla.Part17a.sqfreePart M) ^ 2, by
      have hsq := congrArg (· ^ 2) hMsplit
      rw [mul_pow, mul_comm] at hsq; exact hsq⟩
    have hHval : chiSingleHcan M u x = Char2Chowla.Part2.signZ2 (Char2Chowla.Part17c.phiH M G W) := by
      unfold chiSingleHcan; dsimp only; rw [ite_eq_left hcopH]
      have hWdiff : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H G - W :=
        Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcopH.pow_right (n := 2))
          (by rw [show G * (Char2Chowla.Part17f.invHsq H G - W) = (G * Char2Chowla.Part17f.invHsq H G - 1) - (G * W - 1) by ring]
              exact dvd_sub (Char2Chowla.Part17f.invHsq_spec hcopH) (dvd_trans hHsq hW))
      rw [Char2Chowla.Part17c.phiH_congr (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) G) hWdiff]
    have hPval : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart M),
        chiMultiP M {u} P x = Char2Chowla.Part2.signZ2 (Char2Chowla.Part17c.phiP M G W P) := by
      intro P hPmem
      have hPrime := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
      have hIrrP := Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hPrime
      have hPmon := Char2Chowla.Part17a.monic_of_ne_zero hIrrP.ne_zero
      have hP1 : P ∣ M := (Char2Chowla.Part17a.dvd_iff_mult_pos hPrime hM0).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).1)
      have hnd : ¬ (P ∣ G) := fun ⟨s, hs⟩ => by
        obtain ⟨a, b, hab⟩ := hcop; obtain ⟨t, ht⟩ := hP1
        exact hPrime.not_dvd_one ⟨a * s + b * t, by rw [hs, ht] at hab; linear_combination -hab⟩
      let _ : Fact (Irreducible P) := ⟨hIrrP⟩
      let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrrP
      let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPmon
      have hnotpole : poleCoord P x ∉ poleSet P {u} := by
        simp only [poleSet, Finset.image_singleton, Finset.mem_singleton]
        intro heq
        have h0 : poleCoord P (x + splitPair u) = 0 := by
          rw [poleCoord_add, heq]; exact CharTwo.add_self_eq_zero _
        have hdvd := (poleCoord_eq_zero_iff P _).mp h0
        rw [frobNormMap_add, frobNormMap_splitPair] at hdvd; exact hnd hdvd
      unfold chiMultiP; rw [dite_eq_left hIrrP]; unfold chiMultiPaux
      rw [ite_eq_right hnotpole, Finset.sum_singleton]
      have hspG : Char2Chowla.Part5.split0 G = x.1 + Char2Chowla.Part5.split0 u ∧
          Char2Chowla.Part5.split1 G = x.2 + Char2Chowla.Part5.split1 u := by
        have h1 : (Char2Chowla.Part5.split0 G) ^ 2 + Polynomial.X * (Char2Chowla.Part5.split1 G) ^ 2 =
            (x.1 + Char2Chowla.Part5.split0 u) ^ 2 + Polynomial.X * (x.2 + Char2Chowla.Part5.split1 u) ^ 2 := by
          rw [← Char2Chowla.Part5.frobenius_split_exists G, CharTwo.add_sq, CharTwo.add_sq]
          dsimp only [G]; unfold frobNormMap
          conv_lhs => rw [Char2Chowla.Part5.frobenius_split_exists u]
          ring
        exact Char2Chowla.Part5.frobenius_split_unique (F := G) h1
      rw [Char2Chowla.Part17f.phiP_eq_localPhiSimple hM0 hd1 hPmem hPmon hIrrP hcop hW, hspG.1, hspG.2]
    rw [hHval, Finset.prod_congr rfl hPval, Char2Chowla.Part17f.prod_signZ2, mul_assoc,
      ← Char2Chowla.Part2.signZ2_add, Char2Chowla.Part17c.phiDF_crt_split M G W hM0 hd1]
  · rw [Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime G M hcop]; symm
    by_cases hcopH : IsCoprime G H
    · obtain ⟨P, hIrrP, hPmem, hdvd⟩ := Char2Chowla.Part17f.exists_mem_irredSupp_sqfreePart_dvd hM0 hcopH hcop
      have hchi0 : chiMultiP M {u} P x = 0 := by
        unfold chiMultiP; rw [dite_eq_left hIrrP]; unfold chiMultiPaux
        have hPmon := Char2Chowla.Part17a.monic_of_ne_zero hIrrP.ne_zero
        let _ : Fact (Irreducible P) := ⟨hIrrP⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrrP
        have hpc : poleCoord P x = Char2Chowla.Part17b.etaLocal P u := by
          have h0 : poleCoord P (x + splitPair u) = 0 :=
            (poleCoord_eq_zero_iff P _).mpr (by rw [frobNormMap_add, frobNormMap_splitPair]; exact hdvd)
          rw [poleCoord_add] at h0
          exact (Char2Chowla.Part17b.add_eq_zero_iff_eq _ _).mp h0
        rw [ite_eq_left (by simp only [poleSet, Finset.image_singleton, Finset.mem_singleton]; exact hpc)]
      rw [Finset.prod_eq_zero hPmem hchi0, mul_zero]
    · unfold chiSingleHcan; dsimp only; rw [ite_eq_right hcopH, mul_zero, zero_mul]

private theorem list_prod_monic_of_forall {Bs : List (ZMod 2)[X]}
    (hBs_mon : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih =>
    exact (hBs_mon B List.mem_cons_self).mul (ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)))

private theorem list_prod_isCoprime_of_forall {Bs : List (ZMod 2)[X]} {M : (ZMod 2)[X]}
    (hBsM : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih =>
    exact (hBsM B List.mem_cons_self).mul_left (ih (fun Q hQ => hBsM Q (List.mem_cons_of_mem B hQ)))

private theorem chiProd_mul (Mof : (ZMod 2)[X] → (ZMod 2)[X])
    (Uof : (ZMod 2)[X] → Finset (ZMod 2)[X]) {A B : (ZMod 2)[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    chiProd Mof Uof (A * B) x = chiProd Mof Uof A x * chiProd Mof Uof B x := by
  unfold chiProd
  have hdisj : Disjoint (Char2Chowla.Part17a.irredSupp A) (Char2Chowla.Part17a.irredSupp B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPA))
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPB)))
  have hun : Char2Chowla.Part17a.irredSupp (A * B) =
      Char2Chowla.Part17a.irredSupp A ∪ Char2Chowla.Part17a.irredSupp B := by
    ext P; simp only [Finset.mem_union]
    constructor
    · intro hP; have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have hAB := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
      rcases hPr.dvd_or_dvd hAB with h1 | h2
      · exact Or.inl (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA).mp h1)))
      · exact Or.inr (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mp h2)))
    · rintro (hPA | hPB)
      · have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPA
        have h1 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPA)
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mp (dvd_mul_of_dvd_left h1 B)))
      · have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPB
        have h2 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPB)
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mp (dvd_mul_of_dvd_right h2 A)))
  rw [hun, Finset.prod_union hdisj]

private theorem abs_finset_prod_le_one_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

private theorem chiProd_list_prod (Mof : (ZMod 2)[X] → (ZMod 2)[X])
    (Uof : (ZMod 2)[X] → Finset (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X])
    {Bs : List (ZMod 2)[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProd Mof Uof Bs.prod x = (Bs.map (fun B => chiProd Mof Uof B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProd]
    have h1 : Char2Chowla.Part17a.irredSupp (1 : (ZMod 2)[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false]; intro hP
      have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      exact hPr.not_dvd_one ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr one_ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP))
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_of_forall (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_of_forall (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProd_mul Mof Uof hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

private theorem multi_fibre_nonR_prod_eq {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    {F₁ R Qstar : (ZMod 2)[X]} {Bs : List (ZMod 2)[X]}
    (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    (hbadR : badShiftPoly h ∣ R)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hQmon : Qstar.Monic)
    (hBs_pw : Bs.Pairwise IsCoprime) (hBsR : ∀ B ∈ Bs, IsCoprime B R)
    (hQR : IsCoprime Qstar R) (hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar)
    (hcover : ∀ v ∈ fibreShifts h, ∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)),
      P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar)
    (hsub : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Bs.prod * Qstar),
      ∃ v ∈ fibreShifts h, P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)))
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    let vOf : (ZMod 2)[X] → (ZMod 2)[X] := fun P =>
      if hex : ∃ v ∈ fibreShifts h, P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))
      then Classical.choose hex else 0
    let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + vOf P
    let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (vOf P)
    (∏ v ∈ fibreShifts h,
      ∏ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiP (F₁ + v) (uShiftsAt h v) P x) =
      (Bs.map (fun B => chiProd Mof Uof B x)).prod * chiProd Mof Uof Qstar x := by
  intro vOf Mof Uof
  have hBpm := list_prod_monic_of_forall hBs_mon
  have hcop_all : IsCoprime (Bs.prod * Qstar) R := (list_prod_isCoprime_of_forall hBsR).mul_left hQR
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPoly h) → ∀ v₁ ∈ fibreShifts h, ∀ v₂ ∈ fibreShifts h,
      P ∣ F₁ + v₁ → P ∣ F₁ + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁ + v₁) + (F₁ + v₂) := by
      linear_combination -F₁ * Char2Chowla.Part17d.two_eq_zero_poly
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPoly_of_ne_fibre hv₁ hv₂ hne))
  have hdisj : ∀ v₁ ∈ fibreShifts h, ∀ v₂ ∈ fibreShifts h, v₁ ≠ v₂ →
      Disjoint ((Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v₁))).filter (fun P => ¬ (P ∣ R)))
               ((Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v₂))).filter (fun P => ¬ (P ∣ R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp h1).1
    have hd1 : P ∣ F₁ + v₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hM_pos v₁ hv₁).1.ne_zero).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp h1).1).1)
    have hd2 : P ∣ F₁ + v₂ := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hM_pos v₂ hv₂).1.ne_zero).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp h2).1).1)
    exact hne (hv_uniq P (fun hdb => (Finset.mem_filter.mp h1).2 (dvd_trans hdb hbadR)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShifts h).biUnion (fun v =>
      (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R))) =
      Char2Chowla.Part17a.irredSupp (Bs.prod * Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
      have hdvd : P ∣ Bs.prod * Qstar := by
        rcases hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
        ((Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hBpm.mul hQmon).ne_zero).mp hdvd))
    · intro hP
      obtain ⟨v, hv, hPmem⟩ := hsub P hP
      have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have hPdvd : P ∣ Bs.prod * Qstar := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hBpm.mul hQmon).ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShifts h, ∀ P ∈ (Char2Chowla.Part17a.irredSupp
      (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R)), vOf P = v := by
    intro v hv P hP
    have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShifts h, P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + w)) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    have hveq : vOf P = Classical.choose hex := by dsimp only [vOf]; rw [dite_eq_left hex]
    rw [hveq]
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1
    exact hv_uniq P (fun hdb => hm.2 (dvd_trans hdb hbadR)) (Classical.choose hex) hspec.1 v hv
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hM_pos _ hspec.1).1.ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hspec.2).1))
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hM_pos v hv).1.ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hm.1).1))
  have h1 : (∏ v ∈ fibreShifts h,
      ∏ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiP (F₁ + v) (uShiftsAt h v) P x) = chiProd Mof Uof (Bs.prod * Qstar) x := by
    unfold chiProd
    rw [← hunion, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
      dsimp only [Mof, Uof]; rw [hv_eq v hv P hP]))
  rw [h1, chiProd_mul Mof Uof hBpm.ne_zero hQmon.ne_zero (list_prod_isCoprime_of_forall hBsQ),
    chiProd_list_prod Mof Uof x hBs_mon hBs_pw]

private noncomputable def multiFibreR {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ R : (ZMod 2)[X])
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : ℤ :=
  ∏ v ∈ fibreShifts h,
    (∏ u ∈ uShiftsAt h v, chiSingleHcan (F₁ + v) u x) *
    (∏ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => P ∣ R),
      chiMultiP (F₁ + v) (uShiftsAt h v) P x)

private theorem abs_multiFibreR_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ R : (ZMod 2)[X])
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : |multiFibreR h F₁ R x| ≤ 1 := by
  unfold multiFibreR
  refine abs_finset_prod_le_one_int (fibreShifts h) _ (fun v _ => ?_)
  rw [abs_mul]
  set SR := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => P ∣ R)
  have h1 := abs_finset_prod_le_one_int (uShiftsAt h v) (fun u => chiSingleHcan (F₁ + v) u x)
    (fun u _ => abs_chiSingleHcan_le_one _ _ _)
  have h2 := abs_finset_prod_le_one_int SR (fun P => chiMultiP (F₁ + v) (uShiftsAt h v) P x)
    (fun P _ => abs_chiMultiP_le_one _ _ _ _)
  nlinarith [abs_nonneg (∏ u ∈ uShiftsAt h v, chiSingleHcan (F₁ + v) u x),
    abs_nonneg (∏ P ∈ SR, chiMultiP (F₁ + v) (uShiftsAt h v) P x)]

private theorem multiFibreR_periodic {L : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ R : (ZMod 2)[X]}
    (hsqfR : ∀ v ∈ fibreShifts h, Char2Chowla.Part17a.sqfullPart (F₁ + v) ∣ R)
    (x δ : (ZMod 2)[X] × (ZMod 2)[X]) (h1 : R ∣ δ.1) (h2 : R ∣ δ.2) :
    multiFibreR h F₁ R (x + δ) = multiFibreR h F₁ R x := by
  have hsub1 : (x + δ).1 - x.1 = δ.1 := add_sub_cancel_left x.1 δ.1
  have hsub2 : (x + δ).2 - x.2 = δ.2 := add_sub_cancel_left x.2 δ.2
  unfold multiFibreR; refine Finset.prod_congr rfl (fun v hv => congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl (fun u _ => chiSingleHcan_periodic (hsqfR v hv) x δ h1 h2)
  · refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPR := (Finset.mem_filter.mp hP).2
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
    have hPmon := Char2Chowla.Part17a.monic_of_ne_zero hPpr.ne_zero
    rw [chiMultiP_modByMonic, chiMultiP_modByMonic _ _ P x]
    exact congrArg (chiMultiP (F₁ + v) (uShiftsAt h v) P) (Prod.ext
      (Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon (hsub1.symm ▸ dvd_trans hPR h1))
      (Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon (hsub2.symm ▸ dvd_trans hPR h2)))

theorem multi_fibre_crt_split {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {F₁ : (ZMod 2)[X]} (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {Sbox : Finset ((ZMod 2)[X] × (ZMod 2)[X])}
    (εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ Sbox, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcan (F₁ + v) u x *
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)),
            chiMultiP (F₁ + v) {u} P x)
    {R Qstar : (ZMod 2)[X]} {Bs : List (ZMod 2)[X]}
    (hbadR : badShiftPoly h ∣ R)
    (hsqfR : ∀ v ∈ fibreShifts h, Char2Chowla.Part17a.sqfullPart (F₁ + v) ∣ R)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hQmon : Qstar.Monic)
    (hBs_pw : Bs.Pairwise IsCoprime) (hBsR : ∀ B ∈ Bs, IsCoprime B R)
    (hQR : IsCoprime Qstar R) (hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar)
    (hcover : ∀ v ∈ fibreShifts h, ∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)),
      P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar)
    (hsub : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Bs.prod * Qstar),
      ∃ v ∈ fibreShifts h, P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))) :
    let vOf : (ZMod 2)[X] → (ZMod 2)[X] := fun P =>
      if hex : ∃ v ∈ fibreShifts h, P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))
      then Classical.choose hex else 0
    let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + vOf P
    let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (vOf P)
    ∃ (ε : ℤ) (fR : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ),
      |ε| = 1 ∧ (∀ x, |fR x| ≤ 1) ∧
      (∀ x δ, R ∣ δ.1 → R ∣ δ.2 → fR (x + δ) = fR x) ∧
      (∀ P ∈ Char2Chowla.Part17a.irredSupp (Bs.prod * Qstar),
        P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ 1 ≤ (Uof P).card ∧ (Uof P).card ≤ L ∧
        (∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))) ∧
      (∀ x ∈ Sbox,
        (∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) =
          ε * fR x * (Bs.map (fun B => chiProd Mof Uof B x)).prod * chiProd Mof Uof Qstar x) := by
  intro vOf Mof Uof
  have hBpm := list_prod_monic_of_forall hBs_mon
  have hcop_all : IsCoprime (Bs.prod * Qstar) R := (list_prod_isCoprime_of_forall hBsR).mul_left hQR
  have hPnb_of_mem : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Bs.prod * Qstar), ¬ (P ∣ badShiftPoly h) := by
    intro P hP hd
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    have hPdvd : P ∣ Bs.prod * Qstar := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hBpm.mul hQmon).ne_zero).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
    exact hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd (dvd_trans hd hbadR))
  let ε : ℤ := ∏ v ∈ fibreShifts h, ∏ u ∈ uShiftsAt h v, εof v u
  have hε1 : |ε| = 1 := by
    unfold ε; rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun v _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun u _ => hε_abs v u))
  have hloc : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Bs.prod * Qstar),
      P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ 1 ≤ (Uof P).card ∧ (Uof P).card ≤ L ∧
      (∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) := by
    intro P hP
    have hex := hsub P hP
    have hspec : vOf P ∈ fibreShifts h ∧ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + vOf P)) := by
      dsimp only [vOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    have hM0 := (hM_pos (vOf P) hspec.1).1.ne_zero
    have hmem := Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hspec.2
    refine ⟨(Char2Chowla.Part17a.dvd_iff_mult_pos hPpr hM0).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hmem.1),
      fun hsq => ?_, uShiftsAt_card_pos hspec.1, uShiftsAt_card_le h (vOf P), fun u₁ hu₁ u₂ hu₂ hne hd =>
        hPnb_of_mem P hP (dvd_trans hd (dvd_badShiftPoly_of_ne_uShift hspec.1 hu₁ hu₂ hne))⟩
    have hm1 : Char2Chowla.Part17a.mult (Mof P) P = 1 := hmem.2
    have hm2 : 2 ≤ Char2Chowla.Part17a.mult (Mof P) P := (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPpr hM0 2).mp hsq
    omega
  refine ⟨ε, multiFibreR h F₁ R, hε1, abs_multiFibreR_le_one h F₁ R, multiFibreR_periodic hsqfR, hloc, fun x hx => ?_⟩
  rw [prod_muZMod2_eq_prod_fibres hinj]
  have hfib_eq : ∀ v ∈ fibreShifts h,
      (∏ u ∈ uShiftsAt h v, Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2)) =
      (∏ u ∈ uShiftsAt h v, εof v u) * (∏ u ∈ uShiftsAt h v, chiSingleHcan (F₁ + v) u x) *
      (∏ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => P ∣ R),
        chiMultiP (F₁ + v) (uShiftsAt h v) P x) *
      (∏ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiP (F₁ + v) (uShiftsAt h v) P x) := fun v hv => by
    rw [Finset.prod_congr rfl (fun u hu => hsingle x hx v hv u hu), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_comm,
      Finset.prod_congr rfl (fun P _ => prod_chiMultiP_singleton (F₁ + v) (Finset.card_pos.mp (uShiftsAt_card_pos hv)) P x),
      ← Finset.prod_filter_mul_prod_filter_not (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))) (fun P => P ∣ R)]
    simp only [mul_assoc]
  rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    multi_fibre_nonR_prod_eq hM_pos hbadR hBs_mon hQmon hBs_pw hBsR hQR hBsQ hcover hsub x]
  have hfR_eq : multiFibreR h F₁ R x = (∏ v ∈ fibreShifts h, ∏ u ∈ uShiftsAt h v, chiSingleHcan (F₁ + v) u x) *
      (∏ v ∈ fibreShifts h, ∏ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter (fun P => P ∣ R),
        chiMultiP (F₁ + v) (uShiftsAt h v) P x) := by
    unfold multiFibreR; rw [Finset.prod_mul_distrib]
  have hε_eq : ε = ∏ v ∈ fibreShifts h, ∏ u ∈ uShiftsAt h v, εof v u := rfl
  rw [hfR_eq, ← hε_eq]; simp only [mul_assoc]; rfl

theorem abs_sum_monicDeg_le_subBox_avg {m K : ℕ} (hK1 : 1 ≤ K) (hKm : 2 * K ≤ m)
    (g : (ZMod 2)[X] → ℤ) (B : ℝ)
    (hsub : ∀ F₀_base : Char2Chowla.Part16.MonicDeg m,
      (|∑ x ∈ subBox ((m - (2 * K - 1) + 1) / 2) ((m - (2 * K - 1)) / 2) (splitPair F₀_base.1),
          g (frobNormMap x)| : ℝ) ≤ B * (2 : ℝ) ^ (m - (2 * K - 1))) :
    (|∑ F₀ : Char2Chowla.Part16.MonicDeg m, g F₀.1| : ℝ) / (2 : ℝ) ^ m ≤ B := by
  set α := (m - (2 * K - 1) + 1) / 2
  set β := (m - (2 * K - 1)) / 2
  have hαβ : α + β = m - (2 * K - 1) := by dsimp only [α, β]; omega
  have hαβ_lt : α + β < m := by omega
  
  let mkF₀ : Char2Chowla.Part16.MonicDeg (2 * K - 1) × Polynomial.degreeLT (ZMod 2) (α + β) →
      Char2Chowla.Part16.MonicDeg m := fun p =>
    ⟨p.1.1 * Polynomial.X ^ (α + β) + p.2.1, by
      have hm1 : (p.1.1 * Polynomial.X ^ (α + β)).Monic := p.1.2.1.mul (Polynomial.monic_X_pow _)
      have hd1 : (p.1.1 * Polynomial.X ^ (α + β)).natDegree = m := by
        rw [Polynomial.natDegree_mul p.1.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
          Polynomial.natDegree_X_pow, p.1.2.2]; omega
      have hlt : p.2.1.degree < (p.1.1 * Polynomial.X ^ (α + β)).degree := by
        rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]
        exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2.2) (WithBot.coe_le_coe.mpr (le_of_lt hαβ_lt))
      have hnat_lt : p.2.1.natDegree < m := by
        by_cases h0 : p.2.1 = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have hlt_d := Polynomial.mem_degreeLT.mp p.2.2
          rw [Polynomial.degree_eq_natDegree h0] at hlt_d
          have h1 : p.2.1.natDegree < α + β := by exact_mod_cast hlt_d
          omega
      exact ⟨hm1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hd1]; exact hnat_lt), hd1]⟩⟩
  have hbij : (∑ F₀ : Char2Chowla.Part16.MonicDeg m, g F₀.1) =
      ∑ top : Char2Chowla.Part16.MonicDeg (2 * K - 1),
        ∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), g (mkF₀ (top, rem)).1 := by
    rw [← Fintype.sum_prod_type']
    symm; refine Finset.sum_bij (fun p _ => mkF₀ p) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ⟨t₁, r₁⟩ _ ⟨t₂, r₂⟩ _ heq
      have hval : t₁.1 * Polynomial.X ^ (α + β) + r₁.1 = t₂.1 * Polynomial.X ^ (α + β) + r₂.1 :=
        congrArg Subtype.val heq
      have hrem : r₁.1 = r₂.1 := by
        have h1 : (t₁.1 * Polynomial.X ^ (α + β) + r₁.1) %ₘ Polynomial.X ^ (α + β) = r₁.1 := by
          have hm0 : (t₁.1 * Polynomial.X ^ (α + β)) %ₘ Polynomial.X ^ (α + β) = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr (dvd_mul_left _ _)
          rw [Polynomial.add_modByMonic, hm0, zero_add,
            (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr
              (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp r₁.2)]
        have h2 : (t₂.1 * Polynomial.X ^ (α + β) + r₂.1) %ₘ Polynomial.X ^ (α + β) = r₂.1 := by
          have hm0 : (t₂.1 * Polynomial.X ^ (α + β)) %ₘ Polynomial.X ^ (α + β) = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr (dvd_mul_left _ _)
          rw [Polynomial.add_modByMonic, hm0, zero_add,
            (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr
              (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp r₂.2)]
        rw [← h1, ← h2, hval]
      have htop : t₁.1 = t₂.1 := mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) (by rw [hrem] at hval; exact add_right_cancel hval)
      exact Prod.ext (Subtype.ext htop) (Subtype.ext hrem)
    · intro F₀ _
      set t := F₀.1 /ₘ Polynomial.X ^ (α + β); set r := F₀.1 %ₘ Polynomial.X ^ (α + β)
      have hdiv : r + Polynomial.X ^ (α + β) * t = F₀.1 := Polynomial.modByMonic_add_div F₀.1 (Polynomial.X ^ (α + β))
      have hrm : r ∈ Polynomial.degreeLT (ZMod 2) (α + β) := by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt F₀.1 (Polynomial.monic_X_pow (α + β))
        rwa [Polynomial.degree_X_pow] at this
      have ht0 : t ≠ 0 := fun h0 => by
        rw [h0, mul_zero, add_zero] at hdiv
        have hlt : F₀.1.degree < (α + β : WithBot ℕ) := hdiv ▸ Polynomial.mem_degreeLT.mp hrm
        rw [Polynomial.degree_eq_natDegree F₀.2.1.ne_zero, F₀.2.2] at hlt
        have h1 : m < α + β := by exact_mod_cast hlt
        omega
      have htd : t.natDegree = 2 * K - 1 := by
        have hlt : r.degree < (Polynomial.X ^ (α + β) * t).degree := by
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ht0),
            Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow]
          exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hrm) (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
        have hd : F₀.1.natDegree = (Polynomial.X ^ (α + β) * t).natDegree := by
          rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt)]
        rw [F₀.2.2, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0,
          Polynomial.natDegree_X_pow] at hd; omega
      refine ⟨(⟨t, Char2Chowla.Part17a.monic_of_ne_zero ht0, htd⟩, ⟨r, hrm⟩), Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only [mkF₀]; rw [mul_comm, add_comm]; exact hdiv
  have hbox_eq : ∀ top : Char2Chowla.Part16.MonicDeg (2 * K - 1),
      (∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), g (mkF₀ (top, rem)).1) =
        ∑ x ∈ subBox α β (splitPair (mkF₀ (top, 0)).1), g (frobNormMap x) := by
    intro top
    have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
    refine Finset.sum_bij (fun rem _ => splitPair (mkF₀ (top, 0)).1 + splitPair rem.1) ?_ ?_ ?_ ?_
    · intro rem _
      have hmem0 : splitPair rem.1 ∈ subBox α β 0 :=
        (mem_subBox_zero_iff_frobNormMap_mem hcase _).mpr (by rw [frobNormMap_splitPair]; exact rem.2)
      obtain ⟨δ, hδ, heq⟩ := Finset.mem_image.mp hmem0
      have hdeq : (δ.1.1, δ.2.1) = splitPair rem.1 := by
        simpa only [Prod.fst_zero, Prod.snd_zero, zero_add] using heq
      rw [← hdeq]
      exact Finset.mem_image.mpr ⟨δ, hδ, rfl⟩
    · intro r₁ _ r₂ _ heq
      have hsp := add_left_cancel heq
      exact Subtype.ext (by rw [← frobNormMap_splitPair r₁.1, ← frobNormMap_splitPair r₂.1, hsp])
    · intro x hx
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hx
      have hδ0 : (δ.1.1, δ.2.1) ∈ subBox α β 0 := Finset.mem_image.mpr ⟨δ, hδ, by simp⟩
      have hrem_m : frobNormMap (δ.1.1, δ.2.1) ∈ Polynomial.degreeLT (ZMod 2) (α + β) :=
        (mem_subBox_zero_iff_frobNormMap_mem hcase _).mp hδ0
      exact ⟨⟨frobNormMap (δ.1.1, δ.2.1), hrem_m⟩, Finset.mem_univ _, by rw [splitPair_frobNormMap]; rfl⟩
    · intro rem _
      rw [frobNormMap_add, frobNormMap_splitPair, frobNormMap_splitPair]
      dsimp only [mkF₀]; simp
  have hbijR : (∑ F₀ : Char2Chowla.Part16.MonicDeg m, (g F₀.1 : ℝ)) =
      ∑ top : Char2Chowla.Part16.MonicDeg (2 * K - 1),
        ∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), (g (mkF₀ (top, rem)).1 : ℝ) := by
    exact_mod_cast hbij
  rw [hbijR, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  calc |∑ top : Char2Chowla.Part16.MonicDeg (2 * K - 1),
          ∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), (g (mkF₀ (top, rem)).1 : ℝ)|
      ≤ ∑ top : Char2Chowla.Part16.MonicDeg (2 * K - 1),
          |∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), (g (mkF₀ (top, rem)).1 : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _top : Char2Chowla.Part16.MonicDeg (2 * K - 1), B * (2 : ℝ) ^ (m - (2 * K - 1)) :=
        Finset.sum_le_sum (fun top _ => by
          have hbR : (∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), (g (mkF₀ (top, rem)).1 : ℝ)) =
              ∑ x ∈ subBox α β (splitPair (mkF₀ (top, 0)).1), (g (frobNormMap x) : ℝ) := by
            exact_mod_cast hbox_eq top
          rw [hbR]; exact hsub (mkF₀ (top, 0)))
    _ = B * (2 : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2, nsmul_eq_mul]
        push_cast; rw [mul_comm _ (B * _), mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

end Char2Chowla.Part24b2C

end Merged_Part24b2CFibreFactorization
