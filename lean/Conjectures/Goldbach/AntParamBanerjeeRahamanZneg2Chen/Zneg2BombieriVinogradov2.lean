import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LargeSieve
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LFunctions
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Siegel
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2SiegelWalfisz
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BilinearBV
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BombieriVinogradov1

namespace Zneg2Chen

noncomputable section

open scoped BigOperators
open Finset Filter Topology
open Classical

/-- Type I_1 congruence error summed over `d ∈ (gPrimaryBall Q).filter (IsCoprime a)`. -/
lemma typeI_S1_bv_error {X Q U : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hU : 1 ≤ U) (hUX : U ≤ X)
    (a : ZInt) :
    ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| ≤
      (2 * Real.log ((X : ℝ) + 1) + 3) *
        (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
          12000 * (Q : ℝ) * (U : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4) := by
  have hlogX_nn : 0 ≤ Real.log ((X : ℝ) + 1) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X + 1))
  -- Rewrite both inner sums by factoring z = primary(m * k) with m ∈ gPrimaryBall U, k ∈ gPrimaryBall (X / N(m))
  have hper_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| ≤
      (2 * Real.log ((X : ℝ) + 1) + 3) *
        ∑ m ∈ gPrimaryBall U,
          ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
            ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) := by
    intro d hd_mem
    rcases Finset.mem_filter.1 hd_mem with ⟨hdb, had⟩
    have hdp : IsPrimary d := (mem_gPrimaryBall.1 hdb).1
    have hd0 : d ≠ 0 := isPrimary_ne_zero hdp
    have hL : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
        ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
          (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) =
        ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          (gMu m : ℝ) * ∑ p ∈ (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
            (fun p => d ∣ a - p.1 * m * p.2), Real.log (gnorm p.2 : ℝ) := by
      -- Bijection between {(u, z, m) | u ∈ gUnits, z ∈ gPrimaryBall X, d ∣ a - u*z, m ∈ gDivisors z, N(m) ≤ U}
      -- and {(m, (u, k)) | m ∈ gPrimaryBall U, IsCoprime m d, u ∈ gUnits, k ∈ gPrimaryBall (X/N(m)), d ∣ a - u*m*k}
      have h1 : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) =
          ∑ t ∈ ((gUnits ×ˢ (gPrimaryBall X).filter (fun z => True)).filter
            (fun p => d ∣ a - p.1 * p.2)).sigma (fun p => (gDivisors p.2).filter (fun m => gnorm m ≤ U)),
            (gMu t.2 : ℝ) * Real.log (gnorm (primary (t.1.2 / t.2)) : ℝ) := by
        rw [Finset.sum_sigma, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Finset.filter_true, ← Finset.sum_filter]
      have h2 : ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          (gMu m : ℝ) * ∑ p ∈ (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
            (fun p => d ∣ a - p.1 * m * p.2), Real.log (gnorm p.2 : ℝ) =
          ∑ s ∈ ((gPrimaryBall U).filter (fun m => IsCoprime m d)).sigma
            (fun m => (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter (fun p => d ∣ a - p.1 * m * p.2)),
            (gMu s.1 : ℝ) * Real.log (gnorm s.2.2 : ℝ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      rw [h1, h2]
      refine Finset.sum_bij
        (fun t _ => ⟨t.2, (t.1.1 * (primaryUnit_isUnit (t.2 * primary (t.1.2 / t.2))).unit.val, primary (t.1.2 / t.2))⟩)
        ?_ ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_sigma.1 ht with ⟨hp, hm⟩
        rcases Finset.mem_filter.1 hp with ⟨hprod, hdvd⟩
        rcases Finset.mem_product.1 hprod with ⟨hu, hz⟩
        have hzb := (Finset.mem_filter.1 hz).1
        rcases Finset.mem_filter.1 hm with ⟨hmd_div, hmU⟩
        have hmp := (mem_gDivisors.1 hmd_div).2.1
        have hm0 := isPrimary_ne_zero hmp
        have hzp := (mem_gPrimaryBall.1 hzb).1
        have hzX := (mem_gPrimaryBall.1 hzb).2
        have hu_unit := (mem_gUnits_iff t.1.1).1 hu
        let k := primary (t.1.2 / t.2)
        have hkp := (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1
        have hmk : primary (t.2 * k) = t.1.2 := by
          rw [primary_mul_cofactor hmd_div, primary_eq_self hzp]
        have hmk_eq : (primaryUnit_isUnit (t.2 * k)).unit.val * (t.2 * k) = t.1.2 := by
          simpa [primary] using hmk
        have hu'_unit : IsUnit (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) :=
          hu_unit.mul (primaryUnit_isUnit (t.2 * k)).unit.isUnit
        have hprod_eq : (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) * t.2 * k = t.1.1 * t.1.2 := by
          rw [← hmk_eq]; ring
        have hmd_cop : IsCoprime t.2 d := by
          have hdvd_a : d ∣ a - t.1.1 * t.1.2 := hdvd
          have hm_dvd_z : t.2 ∣ t.1.2 := (mem_gDivisors.1 hmd_div).2.2
          have : IsCoprime (t.1.1 * t.1.2) d := by
            rcases hdvd_a with ⟨q, hq⟩
            have ha_eq : a = t.1.1 * t.1.2 + d * q := by linear_combination hq
            rw [ha_eq] at had
            exact (IsCoprime.add_mul_left_left_iff (y := d) (z := q)).1 (by simpa [mul_comm] using had)
          exact isCoprime_of_dvd_left hm_dvd_z this.of_mul_left_right
        have hk_norm : gnorm k ≤ X / gnorm t.2 := by
          rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff t.2).2 hm0), mul_comm]
          rw [← gnorm_eq_mul_cofactor hmd_div]; exact hzX
        refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmp, hmU⟩, hmd_cop⟩,
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(mem_gUnits_iff _).2 hu'_unit,
            mem_gPrimaryBall.2 ⟨hkp, hk_norm⟩⟩, by rw [hprod_eq]; exact hdvd⟩⟩
      · intro t1 ht1 t2 ht2 heq
        have hm_eq : t1.2 = t2.2 := by simpa using congrArg Sigma.fst heq
        have hsnd : (t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val,
            primary (t1.1.2 / t1.2)) =
            (t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val,
            primary (t2.1.2 / t2.2)) := by
          have := (Sigma.mk.inj_iff.1 heq).2
          simpa [hm_eq] using this
        have hk_eq : primary (t1.1.2 / t1.2) = primary (t2.1.2 / t2.2) := congrArg Prod.snd hsnd
        have hu_eq : t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val =
            t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val := congrArg Prod.fst hsnd
        rcases Finset.mem_sigma.1 ht1 with ⟨hp1, hm1⟩
        rcases Finset.mem_sigma.1 ht2 with ⟨hp2, hm2⟩
        have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1).1).2).1).1
        have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2).1).2).1).1
        have hz_eq : t1.1.2 = t2.1.2 := by
          have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
          have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
          rw [primary_eq_self hz1p] at h1
          rw [primary_eq_self hz2p] at h2
          rw [← h1, ← h2, hk_eq, hm_eq]
        have hu1_eq : t1.1.1 = t2.1.1 := by
          rw [hk_eq, hm_eq] at hu_eq
          exact mul_right_cancel₀ (primaryUnit_isUnit _).unit.ne_zero hu_eq
        rcases t1 with ⟨⟨u1, z1⟩, m1⟩
        rcases t2 with ⟨⟨u2, z2⟩, m2⟩
        simp only at hm_eq hz_eq hu1_eq
        subst hm_eq; subst hz_eq; subst hu1_eq; rfl
      · intro s hs
        rcases Finset.mem_sigma.1 hs with ⟨hmf, hpf⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmb, _⟩
        rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmU⟩
        rcases Finset.mem_filter.1 hpf with ⟨hpr, hdvd⟩
        rcases Finset.mem_product.1 hpr with ⟨hu, hk⟩
        rcases mem_gPrimaryBall.1 hk with ⟨hkp, hk_norm⟩
        have hu_unit := (mem_gUnits_iff s.2.1).1 hu
        have hm0 := isPrimary_ne_zero hmp
        have hk0 := isPrimary_ne_zero hkp
        let z := primary (s.1 * s.2.2)
        have hz0 : z ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hm0 hk0))
        have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
        have hzX : gnorm z ≤ X := by
          rw [gnorm_primary, gnorm_mul, mul_comm]
          exact (Nat.le_div_iff_mul_le ((gnorm_pos_iff s.1).2 hm0)).1 hk_norm
        have hmd_div : s.1 ∈ gDivisors z :=
          mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
        have hcof : primary (z / s.1) = s.2.2 := by
          have h1 := primary_mul_cofactor hmd_div
          rw [primary_eq_self hzp] at h1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1 hkp
            (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
        let u0 := s.2.1 * (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val
        have hu0_unit : IsUnit u0 := hu_unit.mul (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.isUnit
        have huz : u0 * z = s.2.1 * s.1 * s.2.2 := by
          dsimp only [u0, z, primary]
          have hinv := primaryUnit_inv_mul (s.1 * s.2.2)
          calc s.2.1 * (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val *
                (primaryUnit (s.1 * s.2.2) * (s.1 * s.2.2))
              = s.2.1 * ((primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val *
                  primaryUnit (s.1 * s.2.2)) * (s.1 * s.2.2) := by ring
            _ = s.2.1 * 1 * (s.1 * s.2.2) := by rw [hinv]
            _ = s.2.1 * s.1 * s.2.2 := by ring
        refine ⟨⟨(u0, z), s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨(mem_gUnits_iff u0).2 hu0_unit, Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, trivial⟩⟩,
          by rw [huz]; exact hdvd⟩, Finset.mem_filter.2 ⟨hmd_div, hmU⟩⟩, ?_⟩
        rcases s with ⟨m, ⟨u, k⟩⟩
        simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
        refine Prod.ext ?_ hcof
        rw [hcof]
        dsimp only [u0]
        rw [mul_assoc, primaryUnit_inv_mul_unit (m * k), mul_one]
      · intro _ _; rfl
    have hR : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
        ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
          (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) =
        ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          (gMu m : ℝ) * ∑ k ∈ (gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d),
            Real.log (gnorm k : ℝ) := by
      have h1 : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) =
          ∑ t ∈ ((gPrimaryBall X).filter (fun z => IsCoprime z d)).sigma
            (fun z => (gDivisors z).filter (fun m => gnorm m ≤ U)),
            (gMu t.2 : ℝ) * Real.log (gnorm (primary (t.1 / t.2)) : ℝ) := by rw [Finset.sum_sigma]
      have h2 : ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          (gMu m : ℝ) * ∑ k ∈ (gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d),
            Real.log (gnorm k : ℝ) =
          ∑ s ∈ ((gPrimaryBall U).filter (fun m => IsCoprime m d)).sigma
            (fun m => (gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)),
            (gMu s.1 : ℝ) * Real.log (gnorm s.2 : ℝ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      rw [h1, h2]
      refine Finset.sum_bij (fun t _ => ⟨t.2, primary (t.1 / t.2)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        rcases Finset.mem_sigma.1 ht with ⟨hzf, hmf⟩
        rcases Finset.mem_filter.1 hzf with ⟨hzb, hzc⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmd_div, hmU⟩
        have hmp := (mem_gDivisors.1 hmd_div).2.1
        have hm0 := isPrimary_ne_zero hmp
        have hmd_cop : IsCoprime t.2 d := isCoprime_of_dvd_left (mem_gDivisors.1 hmd_div).2.2 hzc
        have hkd_cop : IsCoprime (primary (t.1 / t.2)) d :=
          isCoprime_of_dvd_left (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.2 hzc
        have hk_norm : gnorm (primary (t.1 / t.2)) ≤ X / gnorm t.2 := by
          rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff t.2).2 hm0), mul_comm, ← gnorm_eq_mul_cofactor hmd_div]
          exact (mem_gPrimaryBall.1 hzb).2
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmp, hmU⟩, hmd_cop⟩,
          Finset.mem_filter.2 ⟨mem_gPrimaryBall.2
            ⟨(mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1, hk_norm⟩, hkd_cop⟩⟩
      · intro t1 ht1 t2 ht2 heq
        have hm_eq : t1.2 = t2.2 := by simpa using congrArg Sigma.fst heq
        have hk_eq : primary (t1.1 / t1.2) = primary (t2.1 / t2.2) := by
          have := (Sigma.mk.inj_iff.1 heq).2
          simpa [hm_eq] using this
        rcases Finset.mem_sigma.1 ht1 with ⟨hz1, hm1⟩
        rcases Finset.mem_sigma.1 ht2 with ⟨hz2, hm2⟩
        have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz1).1).1
        have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz2).1).1
        have hz_eq : t1.1 = t2.1 := by
          have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
          have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
          rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
          rw [← h1, ← h2, hk_eq, hm_eq]
        cases t1; cases t2; simp only at hm_eq hz_eq; subst hm_eq; subst hz_eq; rfl
      · intro s hs
        rcases Finset.mem_sigma.1 hs with ⟨hmf, hkf⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmb, hmc⟩
        rcases Finset.mem_filter.1 hkf with ⟨hkb, hkc⟩
        rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmU⟩
        rcases mem_gPrimaryBall.1 hkb with ⟨hkp, hk_norm⟩
        have hm0 := isPrimary_ne_zero hmp
        have hk0 := isPrimary_ne_zero hkp
        let z := primary (s.1 * s.2)
        have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
        have hz0 : z ≠ 0 := isPrimary_ne_zero hzp
        have hzX : gnorm z ≤ X := by
          rw [gnorm_primary, gnorm_mul, mul_comm]
          exact (Nat.le_div_iff_mul_le ((gnorm_pos_iff s.1).2 hm0)).1 hk_norm
        have hzc : IsCoprime z d := by
          dsimp only [z, primary]
          exact (isCoprime_unit_mul_left_iff (primaryUnit_isUnit _)).2 (hmc.mul_left hkc)
        have hmd_div : s.1 ∈ gDivisors z :=
          mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
        have hcof : primary (z / s.1) = s.2 := by
          have h1 := primary_mul_cofactor hmd_div
          rw [primary_eq_self hzp] at h1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1 hkp
            (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
        refine ⟨⟨z, s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, hzc⟩,
          Finset.mem_filter.2 ⟨hmd_div, hmU⟩⟩, ?_⟩
        cases s; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; exact hcof
    rw [hL, hR, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          ((gMu m : ℝ) * ∑ p ∈ (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
              (fun p => d ∣ a - p.1 * m * p.2), Real.log (gnorm p.2 : ℝ) -
            (2 / (gPhi d : ℝ)) * ((gMu m : ℝ) * ∑ k ∈ (gPrimaryBall (X / gnorm m)).filter
              (fun k => IsCoprime k d), Real.log (gnorm k : ℝ)))|
        ≤ ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
            |(gMu m : ℝ) * ((∑ p ∈ (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
              (fun p => d ∣ a - p.1 * m * p.2), Real.log (gnorm p.2 : ℝ)) -
              (2 / (gPhi d : ℝ)) * ∑ k ∈ (gPrimaryBall (X / gnorm m)).filter
                (fun k => IsCoprime k d), Real.log (gnorm k : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun m _ => by congr 1; ring
      _ ≤ ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
            (2 * Real.log ((X : ℝ) + 1) + 3) *
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmc := (Finset.mem_filter.1 hm).2
          have hmu_le : |(gMu m : ℝ)| ≤ 1 := by unfold gMu; split_ifs <;> simp
          have hb := cong_sub_main_log_bound (X / gnorm m) hdp hmc (a := a)
          have hlog_le : Real.log (((X / gnorm m : ℕ) : ℝ) + 1) ≤ Real.log ((X : ℝ) + 1) := by
            refine Real.log_le_log (by positivity) ?_
            have : X / gnorm m ≤ X := Nat.div_le_self X _
            have : ((X / gnorm m : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
            linarith only [this]
          rw [abs_mul]
          calc |(gMu m : ℝ)| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hmu_le (abs_nonneg _)
            _ = _ := one_mul _
            _ ≤ (2 * Real.log (((X / gnorm m : ℕ) : ℝ) + 1) + 3) * _ := hb
            _ ≤ (2 * Real.log ((X : ℝ) + 1) + 3) * _ :=
                mul_le_mul_of_nonneg_right (by linarith only [hlog_le]) (by positivity)
      _ ≤ ∑ m ∈ gPrimaryBall U,
            (2 * Real.log ((X : ℝ) + 1) + 3) *
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (2 * Real.log ((X : ℝ) + 1) + 3) * ∑ m ∈ gPrimaryBall U, _ := (Finset.mul_sum _ _ _).symm
  -- Sum over d ∈ (gPrimaryBall Q).filter (IsCoprime a)
  have hsqrt_m : ∀ m ∈ gPrimaryBall U,
      Real.sqrt ((X / gnorm m : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / Real.sqrt (gnorm m : ℝ) := by
    intro m hm
    have hm0 : m ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hm).1
    have hgn_pos : (0 : ℝ) < (gnorm m : ℝ) := by exact_mod_cast (gnorm_pos_iff m).2 hm0
    rw [← Real.sqrt_div (Nat.cast_nonneg X)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hgn_pos]
    exact_mod_cast Nat.div_mul_le_self X (gnorm m)
  have hsum_m_inv : ∑ m ∈ gPrimaryBall U, (1 : ℝ) / Real.sqrt (gnorm m : ℝ) ≤ 80 * Real.sqrt (U : ℝ) :=
    sum_inv_sqrt_gnorm_le hU
  have hsum_d_inv : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) ≤ 80 * Real.sqrt (Q : ℝ) :=
    sum_inv_sqrt_gnorm_le hQ
  have hcard_U : ((gPrimaryBall U).card : ℝ) ≤ 20 * (U : ℝ) := card_gPrimaryBall_le_twenty hU
  have hcard_Q : ((gPrimaryBall Q).card : ℝ) ≤ 20 * (Q : ℝ) := card_gPrimaryBall_le_twenty hQ
  have htau_phi : ∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ) ≤
      (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := by
    calc ∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)
        ≤ ∑ d ∈ gPrimaryBall Q, ((gTau d : ℝ) ^ 2) / (gnorm d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hd).1
          have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd0
          have h := gnorm_div_gPhi_le_gTau hd0
          have heq : (gTau d : ℝ) / (gPhi d : ℝ) =
              ((gTau d : ℝ) * ((gnorm d : ℝ) / (gPhi d : ℝ))) / (gnorm d : ℝ) := by
            field_simp [hgn_pos.ne']
          rw [heq, sq]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) hgn_pos.le
      _ ≤ (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := sum_gTau_sq_div_gnorm_le hQ
  have hsum_m_sqrt : ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ) ≤
      80 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) := by
    calc ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)
        ≤ ∑ m ∈ gPrimaryBall U, Real.sqrt (X : ℝ) * ((1 : ℝ) / Real.sqrt (gnorm m : ℝ)) :=
          Finset.sum_le_sum fun m hm => by simpa [div_eq_mul_inv] using hsqrt_m m hm
      _ = Real.sqrt (X : ℝ) * ∑ m ∈ gPrimaryBall U, (1 : ℝ) / Real.sqrt (gnorm m : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt (X : ℝ) * (80 * Real.sqrt (U : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_m_inv (Real.sqrt_nonneg _)
      _ = 80 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) := by ring
  calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
      ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          (2 * Real.log ((X : ℝ) + 1) + 3) * ∑ m ∈ gPrimaryBall U,
            ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
              ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) :=
        Finset.sum_le_sum hper_d
    _ ≤ ∑ d ∈ gPrimaryBall Q,
          (2 * Real.log ((X : ℝ) + 1) + 3) * ∑ m ∈ gPrimaryBall U,
            ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
              ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = (2 * Real.log ((X : ℝ) + 1) + 3) *
        (10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
            (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
          30 * ((gPrimaryBall Q).card : ℝ) * ((gPrimaryBall U).card : ℝ) +
          (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
            (10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall U).card : ℝ))) := by
        rw [← Finset.mul_sum]
        congr 1
        have hrew : ∀ d ∈ gPrimaryBall Q,
            ∑ m ∈ gPrimaryBall U,
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) =
            10 * ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
              (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
            30 * ((gPrimaryBall U).card : ℝ) +
            ((gTau d : ℝ) / (gPhi d : ℝ)) *
              (10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
                30 * ((gPrimaryBall U).card : ℝ)) := by
          intro d _
          have h1 : ∀ m ∈ gPrimaryBall U,
              Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) =
                ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) * Real.sqrt ((X / gnorm m : ℕ) : ℝ) := by
            intro m _; rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have h2 : ∑ m ∈ gPrimaryBall U, Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) =
              ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
                ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => h1 m hm
          rw [h2]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (2 * Real.log ((X : ℝ) + 1) + 3) *
        (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
          12000 * (Q : ℝ) * (U : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hlogX_nn])
        have ht1 : 10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
            (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) ≤
            64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) := by
          have hnn1 : 0 ≤ ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn2 : 0 ≤ ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          calc 10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
                (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ))
              ≤ 10 * (80 * Real.sqrt (Q : ℝ)) * (80 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ)) := by
                have hmul := mul_le_mul hsum_d_inv hsum_m_sqrt hnn2 (by positivity)
                linarith only [hmul]
            _ = 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) := by ring
        have ht2 : 30 * ((gPrimaryBall Q).card : ℝ) * ((gPrimaryBall U).card : ℝ) ≤
            12000 * (Q : ℝ) * (U : ℝ) := by
          have hmul := mul_le_mul hcard_Q hcard_U (Nat.cast_nonneg _) (by positivity)
          linarith only [hmul]
        have ht3 : (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
            (10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall U).card : ℝ)) ≤
            (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := by
          have hnn : 0 ≤ 10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall U).card : ℝ) := by
            have hsm : 0 ≤ ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            positivity
          have h2 : 10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall U).card : ℝ) ≤
              800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ) := by
            linarith only [hsum_m_sqrt, hcard_U]
          calc (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
                (10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
                  30 * ((gPrimaryBall U).card : ℝ))
              ≤ (20 * (Real.log (Q : ℝ) + 1)) ^ 4 *
                  (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) :=
                mul_le_mul htau_phi h2 hnn (by positivity)
            _ = (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
                  (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := mul_comm _ _
        linarith only [ht1, ht2, ht3]

/-- Type I_2 congruence error summed over `d ∈ (gPrimaryBall Q).filter (IsCoprime a)`. -/
lemma typeI_S2_bv_error {X Q U V : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUVX : U * V ≤ X) (a : ZInt) :
    ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m| ≤
      Real.log (X : ℝ) *
        (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) +
          12000 * (Q : ℝ) * ((U * V : ℕ) : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4) := by
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hUV1 : 1 ≤ U * V := Nat.mul_pos hU hV
  have hper_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m| ≤
      Real.log (X : ℝ) *
        ∑ m ∈ gPrimaryBall (U * V),
          ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
            ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) := by
    intro d hd_mem
    rcases Finset.mem_filter.1 hd_mem with ⟨hdb, had⟩
    have hdp : IsPrimary d := (mem_gPrimaryBall.1 hdb).1
    have hL : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
        ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
        ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
          vaughanC U V m *
            (((gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
              (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) := by
      have h1 : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
          ∑ t ∈ ((gUnits ×ˢ (gPrimaryBall X).filter (fun _ => True)).filter
            (fun p => d ∣ a - p.1 * p.2)).sigma (fun p => (gDivisors p.2).filter (fun m => gnorm m ≤ U * V)),
            vaughanC U V t.2 := by
        rw [Finset.sum_sigma, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => by simp only [Finset.filter_true, ← Finset.sum_filter]
      have h2 : ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
          vaughanC U V m *
            (((gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
              (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) =
          ∑ s ∈ ((gPrimaryBall (U * V)).filter (fun m => IsCoprime m d)).sigma
            (fun m => (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter (fun p => d ∣ a - p.1 * m * p.2)),
            vaughanC U V s.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1, h2]
      refine Finset.sum_bij
        (fun t _ => ⟨t.2, (t.1.1 * (primaryUnit_isUnit (t.2 * primary (t.1.2 / t.2))).unit.val, primary (t.1.2 / t.2))⟩)
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        rcases Finset.mem_sigma.1 ht with ⟨hp, hm⟩
        rcases Finset.mem_filter.1 hp with ⟨hprod, hdvd⟩
        rcases Finset.mem_product.1 hprod with ⟨hu, hz⟩
        have hzb := (Finset.mem_filter.1 hz).1
        rcases Finset.mem_filter.1 hm with ⟨hmd_div, hmUV⟩
        have hmp := (mem_gDivisors.1 hmd_div).2.1
        have hm0 := isPrimary_ne_zero hmp
        have hzp := (mem_gPrimaryBall.1 hzb).1
        have hzX := (mem_gPrimaryBall.1 hzb).2
        have hu_unit := (mem_gUnits_iff t.1.1).1 hu
        let k := primary (t.1.2 / t.2)
        have hkp := (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1
        have hmk : primary (t.2 * k) = t.1.2 := by
          rw [primary_mul_cofactor hmd_div, primary_eq_self hzp]
        have hmk_eq : (primaryUnit_isUnit (t.2 * k)).unit.val * (t.2 * k) = t.1.2 := by
          simpa [primary] using hmk
        have hu'_unit : IsUnit (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) :=
          hu_unit.mul (primaryUnit_isUnit (t.2 * k)).unit.isUnit
        have hprod_eq : (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) * t.2 * k = t.1.1 * t.1.2 := by
          rw [← hmk_eq]; ring
        have hmd_cop : IsCoprime t.2 d := by
          rcases hdvd with ⟨q, hq⟩
          have ha_eq : a = t.1.1 * t.1.2 + d * q := by linear_combination hq
          rw [ha_eq] at had
          have hcop := (IsCoprime.add_mul_left_left_iff (y := d) (z := q)).1 (by simpa [mul_comm] using had)
          exact isCoprime_of_dvd_left (mem_gDivisors.1 hmd_div).2.2 hcop.of_mul_left_right
        have hk_norm : gnorm k ≤ X / gnorm t.2 := by
          rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff t.2).2 hm0), mul_comm, ← gnorm_eq_mul_cofactor hmd_div]
          exact hzX
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmp, hmUV⟩, hmd_cop⟩,
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(mem_gUnits_iff _).2 hu'_unit,
            mem_gPrimaryBall.2 ⟨hkp, hk_norm⟩⟩, by rw [hprod_eq]; exact hdvd⟩⟩
      · intro t1 ht1 t2 ht2 heq
        have hm_eq : t1.2 = t2.2 := by simpa using congrArg Sigma.fst heq
        have hsnd : (t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val,
            primary (t1.1.2 / t1.2)) =
            (t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val,
            primary (t2.1.2 / t2.2)) := by
          have := (Sigma.mk.inj_iff.1 heq).2; simpa [hm_eq] using this
        have hk_eq : primary (t1.1.2 / t1.2) = primary (t2.1.2 / t2.2) := congrArg Prod.snd hsnd
        have hu_eq : t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val =
            t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val := congrArg Prod.fst hsnd
        rcases Finset.mem_sigma.1 ht1 with ⟨hp1, hm1⟩
        rcases Finset.mem_sigma.1 ht2 with ⟨hp2, hm2⟩
        have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1).1).2).1).1
        have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2).1).2).1).1
        have hz_eq : t1.1.2 = t2.1.2 := by
          have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
          have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
          rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
          rw [← h1, ← h2, hk_eq, hm_eq]
        have hu1_eq : t1.1.1 = t2.1.1 := by
          rw [hk_eq, hm_eq] at hu_eq
          exact mul_right_cancel₀ (primaryUnit_isUnit _).unit.ne_zero hu_eq
        rcases t1 with ⟨⟨u1, z1⟩, m1⟩
        rcases t2 with ⟨⟨u2, z2⟩, m2⟩
        simp only at hm_eq hz_eq hu1_eq; subst hm_eq; subst hz_eq; subst hu1_eq; rfl
      · intro s hs
        rcases Finset.mem_sigma.1 hs with ⟨hmf, hpf⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmb, _⟩
        rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmUV⟩
        rcases Finset.mem_filter.1 hpf with ⟨hpr, hdvd⟩
        rcases Finset.mem_product.1 hpr with ⟨hu, hk⟩
        rcases mem_gPrimaryBall.1 hk with ⟨hkp, hk_norm⟩
        have hu_unit := (mem_gUnits_iff s.2.1).1 hu
        have hm0 := isPrimary_ne_zero hmp
        have hk0 := isPrimary_ne_zero hkp
        let z := primary (s.1 * s.2.2)
        have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
        have hz0 : z ≠ 0 := isPrimary_ne_zero hzp
        have hzX : gnorm z ≤ X := by
          rw [gnorm_primary, gnorm_mul, mul_comm]
          exact (Nat.le_div_iff_mul_le ((gnorm_pos_iff s.1).2 hm0)).1 hk_norm
        have hmd_div : s.1 ∈ gDivisors z :=
          mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
        have hcof : primary (z / s.1) = s.2.2 := by
          have h1 := primary_mul_cofactor hmd_div
          rw [primary_eq_self hzp] at h1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1 hkp
            (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
        let u0 := s.2.1 * (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val
        have hu0_unit : IsUnit u0 := hu_unit.mul (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.isUnit
        have huz : u0 * z = s.2.1 * s.1 * s.2.2 := by
          dsimp only [u0, z, primary]
          have hinv := primaryUnit_inv_mul (s.1 * s.2.2)
          calc s.2.1 * (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val *
                (primaryUnit (s.1 * s.2.2) * (s.1 * s.2.2))
              = s.2.1 * ((primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val *
                  primaryUnit (s.1 * s.2.2)) * (s.1 * s.2.2) := by ring
            _ = s.2.1 * 1 * (s.1 * s.2.2) := by rw [hinv]
            _ = s.2.1 * s.1 * s.2.2 := by ring
        refine ⟨⟨(u0, z), s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨(mem_gUnits_iff u0).2 hu0_unit, Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, trivial⟩⟩,
          by rw [huz]; exact hdvd⟩, Finset.mem_filter.2 ⟨hmd_div, hmUV⟩⟩, ?_⟩
        rcases s with ⟨m, ⟨u, k⟩⟩
        simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
        refine Prod.ext ?_ hcof
        rw [hcof]
        dsimp only [u0]
        rw [mul_assoc, primaryUnit_inv_mul_unit (m * k), mul_one]
    have hR : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
        ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
        ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
          vaughanC U V m * (((gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)).card : ℝ) := by
      have h1 : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
          ∑ t ∈ ((gPrimaryBall X).filter (fun z => IsCoprime z d)).sigma
            (fun z => (gDivisors z).filter (fun m => gnorm m ≤ U * V)), vaughanC U V t.2 := by
        rw [Finset.sum_sigma]
      have h2 : ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
          vaughanC U V m * (((gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)).card : ℝ) =
          ∑ s ∈ ((gPrimaryBall (U * V)).filter (fun m => IsCoprime m d)).sigma
            (fun m => (gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)),
            vaughanC U V s.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1, h2]
      refine Finset.sum_bij (fun t _ => ⟨t.2, primary (t.1 / t.2)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        rcases Finset.mem_sigma.1 ht with ⟨hzf, hmf⟩
        rcases Finset.mem_filter.1 hzf with ⟨hzb, hzc⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmd_div, hmUV⟩
        have hmp := (mem_gDivisors.1 hmd_div).2.1
        have hm0 := isPrimary_ne_zero hmp
        have hk_norm : gnorm (primary (t.1 / t.2)) ≤ X / gnorm t.2 := by
          rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff t.2).2 hm0), mul_comm, ← gnorm_eq_mul_cofactor hmd_div]
          exact (mem_gPrimaryBall.1 hzb).2
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmp, hmUV⟩,
            isCoprime_of_dvd_left (mem_gDivisors.1 hmd_div).2.2 hzc⟩,
          Finset.mem_filter.2 ⟨mem_gPrimaryBall.2
            ⟨(mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1, hk_norm⟩,
            isCoprime_of_dvd_left (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.2 hzc⟩⟩
      · intro t1 ht1 t2 ht2 heq
        have hm_eq : t1.2 = t2.2 := by simpa using congrArg Sigma.fst heq
        have hk_eq : primary (t1.1 / t1.2) = primary (t2.1 / t2.2) := by
          have := (Sigma.mk.inj_iff.1 heq).2; simpa [hm_eq] using this
        rcases Finset.mem_sigma.1 ht1 with ⟨hz1, hm1⟩
        rcases Finset.mem_sigma.1 ht2 with ⟨hz2, hm2⟩
        have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz1).1).1
        have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz2).1).1
        have hz_eq : t1.1 = t2.1 := by
          have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
          have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
          rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
          rw [← h1, ← h2, hk_eq, hm_eq]
        cases t1; cases t2; simp only at hm_eq hz_eq; subst hm_eq; subst hz_eq; rfl
      · intro s hs
        rcases Finset.mem_sigma.1 hs with ⟨hmf, hkf⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmb, hmc⟩
        rcases Finset.mem_filter.1 hkf with ⟨hkb, hkc⟩
        rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmUV⟩
        rcases mem_gPrimaryBall.1 hkb with ⟨hkp, hk_norm⟩
        have hm0 := isPrimary_ne_zero hmp
        have hk0 := isPrimary_ne_zero hkp
        let z := primary (s.1 * s.2)
        have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
        have hz0 : z ≠ 0 := isPrimary_ne_zero hzp
        have hzX : gnorm z ≤ X := by
          rw [gnorm_primary, gnorm_mul, mul_comm]
          exact (Nat.le_div_iff_mul_le ((gnorm_pos_iff s.1).2 hm0)).1 hk_norm
        have hzc : IsCoprime z d := by
          dsimp only [z, primary]
          exact (isCoprime_unit_mul_left_iff (primaryUnit_isUnit _)).2 (hmc.mul_left hkc)
        have hmd_div : s.1 ∈ gDivisors z :=
          mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
        have hcof : primary (z / s.1) = s.2 := by
          have h1 := primary_mul_cofactor hmd_div
          rw [primary_eq_self hzp] at h1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1 hkp
            (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
        refine ⟨⟨z, s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, hzc⟩,
          Finset.mem_filter.2 ⟨hmd_div, hmUV⟩⟩, ?_⟩
        cases s; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; exact hcof
    rw [hL, hR, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d), _|
        ≤ ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
            |vaughanC U V m * ((((gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
                (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
              (2 / (gPhi d : ℝ)) * (((gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)).card : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun m _ => by congr 1; ring
      _ ≤ ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
            Real.log (X : ℝ) *
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rcases Finset.mem_filter.1 hm with ⟨hmb, hmc⟩
          rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmUV⟩
          have hm0 := isPrimary_ne_zero hmp
          have hc_le : |vaughanC U V m| ≤ Real.log (X : ℝ) := by
            calc |vaughanC U V m| ≤ Real.log (gnorm m : ℝ) := abs_vaughanC_le U V hm0
              _ ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast (gnorm_pos_iff m).2 hm0)
                  (by exact_mod_cast (le_trans hmUV hUVX) : (gnorm m : ℝ) ≤ (X : ℝ))
          rw [abs_mul]
          exact mul_le_mul hc_le (cong_sub_main_card_bound (X / gnorm m) hdp hmc (a := a))
            (abs_nonneg _) hlogX_nn
      _ ≤ ∑ m ∈ gPrimaryBall (U * V), Real.log (X : ℝ) * _ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = Real.log (X : ℝ) * ∑ m ∈ gPrimaryBall (U * V), _ := (Finset.mul_sum _ _ _).symm
  have hsqrt_m : ∀ m ∈ gPrimaryBall (U * V),
      Real.sqrt ((X / gnorm m : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / Real.sqrt (gnorm m : ℝ) := by
    intro m hm
    have hm0 : m ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hm).1
    have hgn_pos : (0 : ℝ) < (gnorm m : ℝ) := by exact_mod_cast (gnorm_pos_iff m).2 hm0
    rw [← Real.sqrt_div (Nat.cast_nonneg X)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hgn_pos]
    exact_mod_cast Nat.div_mul_le_self X (gnorm m)
  have hsum_m_inv := sum_inv_sqrt_gnorm_le hUV1
  have hsum_d_inv := sum_inv_sqrt_gnorm_le hQ
  have hcard_UV := card_gPrimaryBall_le_twenty hUV1
  have hcard_Q := card_gPrimaryBall_le_twenty hQ
  have htau_phi : ∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ) ≤
      (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := by
    calc ∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)
        ≤ ∑ d ∈ gPrimaryBall Q, ((gTau d : ℝ) ^ 2) / (gnorm d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hd).1
          have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd0
          have h := gnorm_div_gPhi_le_gTau hd0
          have heq : (gTau d : ℝ) / (gPhi d : ℝ) =
              ((gTau d : ℝ) * ((gnorm d : ℝ) / (gPhi d : ℝ))) / (gnorm d : ℝ) := by
            field_simp [hgn_pos.ne']
          rw [heq, sq]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) hgn_pos.le
      _ ≤ (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := sum_gTau_sq_div_gnorm_le hQ
  have hsum_m_sqrt : ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ) ≤
      80 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) := by
    calc ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)
        ≤ ∑ m ∈ gPrimaryBall (U * V), Real.sqrt (X : ℝ) * ((1 : ℝ) / Real.sqrt (gnorm m : ℝ)) :=
          Finset.sum_le_sum fun m hm => by simpa [div_eq_mul_inv] using hsqrt_m m hm
      _ = Real.sqrt (X : ℝ) * ∑ m ∈ gPrimaryBall (U * V), (1 : ℝ) / Real.sqrt (gnorm m : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt (X : ℝ) * (80 * Real.sqrt ((U * V : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_m_inv (Real.sqrt_nonneg _)
      _ = 80 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) := by ring
  calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
      ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), Real.log (X : ℝ) * _ :=
        Finset.sum_le_sum hper_d
    _ ≤ ∑ d ∈ gPrimaryBall Q, Real.log (X : ℝ) * _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = Real.log (X : ℝ) *
        (10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
            (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
          30 * ((gPrimaryBall Q).card : ℝ) * ((gPrimaryBall (U * V)).card : ℝ) +
          (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
            (10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall (U * V)).card : ℝ))) := by
        rw [← Finset.mul_sum]
        congr 1
        have hrew : ∀ d ∈ gPrimaryBall Q,
            ∑ m ∈ gPrimaryBall (U * V),
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) =
            10 * ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
              (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
            30 * ((gPrimaryBall (U * V)).card : ℝ) +
            ((gTau d : ℝ) / (gPhi d : ℝ)) *
              (10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
                30 * ((gPrimaryBall (U * V)).card : ℝ)) := by
          intro d _
          have h1 : ∀ m ∈ gPrimaryBall (U * V),
              Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) =
                ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) * Real.sqrt ((X / gnorm m : ℕ) : ℝ) := by
            intro m _; rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have h2 : ∑ m ∈ gPrimaryBall (U * V), Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) =
              ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
                ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => h1 m hm
          rw [h2]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Real.log (X : ℝ) *
        (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) +
          12000 * (Q : ℝ) * ((U * V : ℕ) : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ hlogX_nn
        have ht1 : 10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
            (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) ≤
            64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) := by
          have hnn2 : 0 ≤ ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hmul := mul_le_mul hsum_d_inv hsum_m_sqrt hnn2 (by positivity)
          linarith only [hmul]
        have ht2 : 30 * ((gPrimaryBall Q).card : ℝ) * ((gPrimaryBall (U * V)).card : ℝ) ≤
            12000 * (Q : ℝ) * ((U * V : ℕ) : ℝ) := by
          have hmul := mul_le_mul hcard_Q hcard_UV (Nat.cast_nonneg _) (by positivity)
          linarith only [hmul]
        have ht3 : (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
            (10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall (U * V)).card : ℝ)) ≤
            (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := by
          have hnn : 0 ≤ 10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall (U * V)).card : ℝ) := by
            have hsm : 0 ≤ ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            positivity
          have h2 : 10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall (U * V)).card : ℝ) ≤
              800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ) := by
            linarith only [hsum_m_sqrt, hcard_UV]
          calc (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) * _
              ≤ (20 * (Real.log (Q : ℝ) + 1)) ^ 4 *
                  (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) :=
                mul_le_mul htau_phi h2 hnn (by positivity)
            _ = (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) *
                  (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := mul_comm _ _
        linarith only [ht1, ht2, ht3]

/-! ### Section 3: Uniform Siegel–Walfisz and multiplicative shift bounds -/

/-- Uniform Siegel–Walfisz bound for `gLambda` on `gPrimaryBall T` for all `T ≤ X`. -/
lemma gaussian_sw_gLambda_uniform (E B δ : ℝ) (hE : 0 < E) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ T : ℕ, T ≤ X →
        ∀ c : ZInt, IsPrimary c → (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
          ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
            ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖ ≤
              C * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
              C * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
  obtain ⟨Csw, hCsw, hsw⟩ := gaussian_siegel_walfisz_primitive E (B + 1) hE (by linarith only [hB])
  have hlog_ev : ∀ᶠ x : ℝ in atTop,
      (2 / δ) ^ B ≤ (δ / 2) * Real.log x ∧ Real.exp 2 ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp ((2 / δ) ^ (B + 1)) ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 2 ≤ x := eventually_ge_atTop _
    filter_upwards [h1, h2] with x hx1 hx2
    refine ⟨?_, hx2⟩
    have hlog := Real.log_le_log (Real.exp_pos _) hx1
    rw [Real.log_exp] at hlog
    have hpow : (2 / δ) ^ (B + 1) = (2 / δ) ^ B * (2 / δ) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [hpow] at hlog
    have hmul : (δ / 2) * ((2 / δ) ^ B * (2 / δ)) = (2 / δ) ^ B := by
      field_simp [hδ.ne']
    nlinarith only [hlog, hmul, hδ]
  rw [Filter.eventually_atTop] at hlog_ev
  obtain ⟨X0, hX0⟩ := hlog_ev
  let N0 : ℕ := max 8 ⌈X0⌉₊
  let C1 : ℝ := max 40 (Csw * (2 / δ) ^ E)
  let C2 : ℝ := 20 * (N0 : ℝ) + 1
  refine ⟨max C1 C2, le_trans (by norm_num : (1 : ℝ) ≤ 40) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X hX T hTX c hcp hc_le χ hprim he hχ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (δ / 2) := Real.one_le_rpow hX1 (by linarith only [hδ])
  -- Trivial bound: ‖∑_{k ∈ gPrimaryBall T} Λ(k) χ(k)‖ ≤ 20 * T * (log X + 1)
  have htriv : ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖ ≤
      20 * (T : ℝ) * (Real.log (X : ℝ) + 1) := by
    by_cases hT0 : T = 0
    · subst hT0
      have hempty : gPrimaryBall 0 = ∅ := by
        ext k; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
        rintro ⟨hkp, hk0⟩; have := (gnorm_pos_iff k).2 (isPrimary_ne_zero hkp); omega
      simp [hempty]
    have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 hT0
    calc ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖
        ≤ ∑ k ∈ gPrimaryBall T, ‖(gLambda k : ℂ) * gCharEval χ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ gPrimaryBall T, (Real.log (X : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases mem_gPrimaryBall.1 hk with ⟨hkp, hkT⟩
          have hk0 := isPrimary_ne_zero hkp
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg k)]
          calc gLambda k * ‖gCharEval χ k‖
              ≤ gLambda k * 1 :=
                mul_le_mul_of_nonneg_left (norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ k)
                  (gLambda_nonneg k)
            _ = gLambda k := mul_one _
            _ ≤ Real.log (gnorm k : ℝ) := gLambda_le_log_gnorm hk0
            _ ≤ Real.log (X : ℝ) :=
                Real.log_le_log (by exact_mod_cast (gnorm_pos_iff k).2 hk0)
                  (by exact_mod_cast (le_trans hkT hTX) : (gnorm k : ℝ) ≤ (X : ℝ))
            _ ≤ Real.log (X : ℝ) + 1 := by linarith
      _ = ((gPrimaryBall T).card : ℝ) * (Real.log (X : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (20 * (T : ℝ)) * (Real.log (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (card_gPrimaryBall_le_twenty hT1) (by linarith only [hlogX_pos])
      _ = 20 * (T : ℝ) * (Real.log (X : ℝ) + 1) := by ring
  by_cases hsmall : X ≤ N0
  · have hT_le : (T : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (le_trans hTX hsmall)
    have hC2_le : C2 ≤ max C1 C2 := le_max_right _ _
    have h1 : 20 * (T : ℝ) ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) := by
      calc 20 * (T : ℝ) ≤ 20 * (N0 : ℝ) := by linarith only [hT_le]
        _ ≤ C2 := by dsimp only [C2]; linarith
        _ ≤ max C1 C2 := hC2_le
        _ = max C1 C2 * 1 := (mul_one _).symm
        _ ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) :=
            mul_le_mul_of_nonneg_left hXδ_ge1 (le_trans (by positivity) hC2_le)
    have hnonneg : 0 ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
      have : 0 ≤ max C1 C2 := le_trans (by norm_num : (0 : ℝ) ≤ 40) (le_trans (le_max_left _ _) (le_max_left _ _))
      positivity
    calc ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖
        ≤ 20 * (T : ℝ) * (Real.log (X : ℝ) + 1) := htriv
      _ ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith only [hlogX_pos])
      _ ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
          max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by linarith only [hnonneg]
  · by_cases hTsmall : (T : ℝ) ≤ (X : ℝ) ^ (δ / 2)
    · have h40 : (40 : ℝ) ≤ max C1 C2 := le_trans (le_max_left _ _) (le_max_left _ _)
      have hnonneg : 0 ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        have : 0 ≤ max C1 C2 := by linarith only [h40]
        positivity
      calc ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖
          ≤ 20 * (T : ℝ) * (Real.log (X : ℝ) + 1) := htriv
        _ ≤ 40 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            have : 20 * (T : ℝ) ≤ 40 * (X : ℝ) ^ (δ / 2) := by linarith only [hTsmall, hXδ_ge1]
            exact mul_le_mul_of_nonneg_right this (by linarith only [hlogX_pos])
        _ ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h40 (by positivity))
              (by linarith only [hlogX_pos])
        _ ≤ _ := by linarith only [hnonneg]
    · push_neg at hTsmall
      have hX_ge : X0 ≤ (X : ℝ) := by
        have h1 : ⌈X0⌉₊ ≤ N0 := le_max_right _ _
        have h2 : N0 < X := Nat.lt_of_not_le hsmall
        exact (Nat.le_ceil X0).trans (by exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
      obtain ⟨hlog_big, hX_exp2⟩ := hX0 (X : ℝ) hX_ge
      have hlogT_ge : (δ / 2) * Real.log (X : ℝ) ≤ Real.log (T : ℝ) := by
        have h := Real.log_le_log (by positivity) hTsmall.le
        rwa [Real.log_rpow hXpos] at h
      have hlogT_pos : 0 < Real.log (T : ℝ) := by
        have : 0 < (δ / 2) * Real.log (X : ℝ) := by positivity
        linarith only [this, hlogT_ge]
      have hT2 : 2 ≤ T := by
        have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
          have := Real.log_le_log (Real.exp_pos 2) hX_exp2
          rwa [Real.log_exp] at this
        have hT_gt1 : (1 : ℝ) < (T : ℝ) := lt_of_le_of_lt hXδ_ge1 hTsmall
        have : 1 < T := by exact_mod_cast hT_gt1
        omega
      have hc_T : (gnorm c : ℝ) ≤ (Real.log (T : ℝ)) ^ (B + 1) := by
        have hlogX_le : Real.log (X : ℝ) ≤ (2 / δ) * Real.log (T : ℝ) := by
          calc Real.log (X : ℝ) = (2 / δ) * ((δ / 2) * Real.log (X : ℝ)) := by field_simp [hδ.ne']
            _ ≤ (2 / δ) * Real.log (T : ℝ) := mul_le_mul_of_nonneg_left hlogT_ge (by positivity)
        calc (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B := hc_le
          _ ≤ ((2 / δ) * Real.log (T : ℝ)) ^ B :=
              Real.rpow_le_rpow hlogX_pos.le hlogX_le hB.le
          _ = (2 / δ) ^ B * (Real.log (T : ℝ)) ^ B :=
              Real.mul_rpow (by positivity) hlogT_pos.le
          _ ≤ Real.log (T : ℝ) * (Real.log (T : ℝ)) ^ B :=
              mul_le_mul_of_nonneg_right (le_trans hlog_big hlogT_ge) (by positivity)
          _ = (Real.log (T : ℝ)) ^ (B + 1) := by
              rw [Real.rpow_add hlogT_pos, Real.rpow_one, mul_comm]
      have hb := hsw T hT2 c hcp hc_T χ hprim he hχ
      have hpow_le : ((δ / 2) * Real.log (X : ℝ)) ^ E ≤ (Real.log (T : ℝ)) ^ E :=
        Real.rpow_le_rpow (by positivity) hlogT_ge hE.le
      have hdiv_eq : Csw * (T : ℝ) / ((δ / 2) * Real.log (X : ℝ)) ^ E =
          (Csw * (2 / δ) ^ E) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        rw [Real.mul_rpow (by positivity) hlogX_pos.le]
        have hinv : ((δ / 2) ^ E)⁻¹ = (2 / δ) ^ E := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ E), hinv]
        ring
      have hC_le : Csw * (2 / δ) ^ E ≤ max C1 C2 := le_trans (le_max_right _ _) (le_max_left _ _)
      have hC_nn : 0 ≤ max C1 C2 := le_trans (by positivity) hC_le
      calc ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖
          ≤ Csw * (T : ℝ) / (Real.log (T : ℝ)) ^ E := hb
        _ ≤ Csw * (T : ℝ) / ((δ / 2) * Real.log (X : ℝ)) ^ E :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
        _ = (Csw * (2 / δ) ^ E) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := hdiv_eq
        _ ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg T))
              (by positivity)
        _ ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
            max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            have : 0 ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by positivity
            linarith only [this]

/-- Multiplicative shift bound for `gLambda (primary (h * k'))` when `2 ≤ gnorm h`. -/
lemma gLambda_shifted_sum_bound {X T : ℕ} (hX : 2 ≤ X) (hTX : T ≤ X)
    {h : ZInt} (hhp : IsPrimary h) (hh2 : 2 ≤ gnorm h)
    {c : ZInt} (hcp : IsPrimary c) (χ : GaussianChar c)
    (P : ZInt → Prop) [DecidablePred P] :
    ‖∑ k' ∈ gPrimaryBall (T / gnorm h),
      (if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0) * gCharEval χ k'‖ ≤
      4 * (Real.log (X : ℝ) + 1) ^ 2 := by
  have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  -- If gLambda (primary (h * k')) ≠ 0, then h has a unique prime factor p and k' = primary (p ^ j)
  have hnotu : ¬ IsUnit h := by rw [isUnit_iff_gnorm_eq_one]; omega
  obtain ⟨p0, hp0_mem⟩ : (gPrimeFactors h).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hgn := gnorm_eq_prod_gPrimeFactors hh0
    rw [hempty, Finset.prod_empty] at hgn
    omega
  have hp0 := (mem_gPrimeFactors.1 hp0_mem).2.1
  have hp0_norm : 2 ≤ gnorm p0 := gnorm_prime_ge_two hp0.2
  -- Filter to k' where gLambda (primary (h * k')) ≠ 0
  let S := (gPrimaryBall (T / gnorm h)).filter (fun k' => gLambda (primary (h * k')) ≠ 0)
  have hS_sub : S ⊆ (Finset.range (Nat.log 2 X + 1)).image (fun j => primary (p0 ^ j)) := by
    intro k' hk'
    rcases Finset.mem_filter.1 hk' with ⟨hk'b, hlam_ne⟩
    rcases mem_gPrimaryBall.1 hk'b with ⟨hk'p, hk'norm⟩
    have hk'0 : k' ≠ 0 := isPrimary_ne_zero hk'p
    have hhk'0 : primary (h * k') ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hh0 hk'0))
    -- Extract the prime p with primary(h * k') = primary(p ^ r)
    unfold gLambda at hlam_ne
    have hex : ∃ p ∈ gPrimeFactors (primary (h * k')),
        primary (h * k') = primary (p ^ gVal (primary (h * k')) p) := by
      by_contra hnone
      push_neg at hnone
      apply hlam_ne
      exact Finset.sum_eq_zero fun p hp => by rw [if_neg (hnone p hp)]
    obtain ⟨p, hp_mem, heq⟩ := hex
    have hpp := (mem_gPrimeFactors.1 hp_mem).2.1
    have hp0_in : p0 ∈ gPrimeFactors (primary (h * k')) := by
      refine mem_gPrimeFactors.2 ⟨hhk'0, hp0, ?_⟩
      rw [(primary_associated _).dvd_iff_dvd_right]
      exact dvd_mul_of_dvd_left (mem_gPrimeFactors.1 hp0_mem).2.2 k'
    have hpf_eq : gPrimeFactors (primary (h * k')) = {p} := by
      have hv_pos : 1 ≤ gVal (primary (h * k')) p :=
        (gVal_pos_iff hhk'0 hpp.2).2 (mem_gPrimeFactors.1 hp_mem).2.2
      rw [heq, gPrimeFactors_primary, gPrimeFactors_pow hpp.2.ne_zero hv_pos, gPrimeFactors_prime hpp]
    rw [hpf_eq, Finset.mem_singleton] at hp0_in
    subst hp0_in
    -- Therefore k' only has prime factor p0, so k' = primary (p0 ^ gVal k' p0)
    have hk'_pf : gPrimeFactors k' ⊆ {p0} := by
      intro q hq
      have hq_in : q ∈ gPrimeFactors (primary (h * k')) := by
        refine mem_gPrimeFactors.2 ⟨hhk'0, (mem_gPrimeFactors.1 hq).2.1, ?_⟩
        rw [(primary_associated _).dvd_iff_dvd_right]
        exact dvd_mul_of_dvd_right (mem_gPrimeFactors.1 hq).2.2 h
      rwa [hpf_eq] at hq_in
    have hk'_eq : k' = primary (p0 ^ gVal k' p0) := by
      have hass := associated_prod_gPrimeFactors k' hk'0
      by_cases hp0_k' : p0 ∈ gPrimeFactors k'
      · have hset : gPrimeFactors k' = {p0} :=
          Finset.Subset.antisymm hk'_pf (Finset.singleton_subset_iff.2 hp0_k')
        rw [hset, Finset.prod_singleton] at hass
        have hpeq := associated_iff_primary_eq.1 hass
        rwa [primary_eq_self hk'p] at hpeq
      · have hset : gPrimeFactors k' = ∅ := by
          ext q; simp only [Finset.notMem_empty, iff_false]
          intro hq
          have hqeq : q = p0 := Finset.mem_singleton.1 (hk'_pf hq)
          exact hp0_k' (hqeq ▸ hq)
        have hv0 : gVal k' p0 = 0 := by
          by_contra hne
          have hdvd := (gVal_pos_iff hk'0 hp0.2).1 (Nat.pos_of_ne_zero hne)
          exact hp0_k' (mem_gPrimeFactors.2 ⟨hk'0, hp0, hdvd⟩)
        rw [hset, Finset.prod_empty] at hass
        have hpeq := associated_iff_primary_eq.1 hass
        rw [primary_eq_self hk'p, primary_eq_self isPrimary_one] at hpeq
        rw [hv0, pow_zero, primary_eq_self isPrimary_one]
        exact hpeq
    refine Finset.mem_image.2 ⟨gVal k' p0, Finset.mem_range.2 ?_, hk'_eq.symm⟩
    have h2pow : 2 ^ gVal k' p0 ≤ X := by
      calc 2 ^ gVal k' p0 ≤ gnorm p0 ^ gVal k' p0 := Nat.pow_le_pow_left hp0_norm _
        _ = gnorm k' := by conv_rhs => rw [hk'_eq, gnorm_primary, gnorm_pow]
        _ ≤ T / gnorm h := hk'norm
        _ ≤ T := Nat.div_le_self T _
        _ ≤ X := hTX
    have hlt : gVal k' p0 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) h2pow
    omega
  have hcard_S : (S.card : ℝ) ≤ 2 * (Real.log (X : ℝ) + 1) := by
    have h1 : S.card ≤ Nat.log 2 X + 1 :=
      (Finset.card_le_card hS_sub).trans (Finset.card_image_le.trans (by simp))
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hlog := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at hlog
    have hpow2 : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hlog_nat : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow2
      rwa [Real.log_pow] at h
    have hnat_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      nlinarith only [hlog2_ge, hlog_nat]
    have h1' : (S.card : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h1', hnat_le]
  calc ‖∑ k' ∈ gPrimaryBall (T / gnorm h),
        (if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0) * gCharEval χ k'‖
      ≤ ∑ k' ∈ gPrimaryBall (T / gnorm h),
          ‖(if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0) * gCharEval χ k'‖ :=
        norm_sum_le _ _
    _ = ∑ k' ∈ S,
          ‖(if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0) * gCharEval χ k'‖ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k' hk' hnot => ?_
        have hzero : gLambda (primary (h * k')) = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.2 ⟨hk', hne⟩)
        simp [hzero]
    _ ≤ ∑ _k' ∈ S, (Real.log (X : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k' hk' => ?_
        rcases mem_gPrimaryBall.1 (Finset.mem_filter.1 hk').1 with ⟨hk'p, hk'norm⟩
        have hhk'0 : primary (h * k') ≠ 0 :=
          isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hh0 (isPrimary_ne_zero hk'p)))
        rw [norm_mul]
        have h1 : ‖(if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0)‖ ≤
            Real.log (X : ℝ) + 1 := by
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg _)]
            have hgn_le : gnorm (primary (h * k')) ≤ X := by
              rw [gnorm_primary, gnorm_mul, mul_comm]
              exact ((Nat.le_div_iff_mul_le (by omega : 0 < gnorm h)).1 hk'norm).trans hTX
            calc gLambda (primary (h * k'))
                ≤ Real.log (gnorm (primary (h * k')) : ℝ) := gLambda_le_log_gnorm hhk'0
              _ ≤ Real.log (X : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (gnorm_pos_iff _).2 hhk'0)
                    (by exact_mod_cast hgn_le : (gnorm (primary (h * k')) : ℝ) ≤ (X : ℝ))
              _ ≤ Real.log (X : ℝ) + 1 := by linarith
          · rw [norm_zero]; linarith only [hlogX_pos]
        calc ‖_‖ * ‖gCharEval χ k'‖ ≤ (Real.log (X : ℝ) + 1) * 1 :=
              mul_le_mul h1 (norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ k') (norm_nonneg _)
                (by linarith only [hlogX_pos])
          _ = Real.log (X : ℝ) + 1 := mul_one _
    _ = (S.card : ℝ) * (Real.log (X : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (X : ℝ) + 1)) * (Real.log (X : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hcard_S (by linarith only [hlogX_pos])
    _ ≤ 4 * (Real.log (X : ℝ) + 1) ^ 2 := by nlinarith only [hlogX_pos]

end

end Zneg2Chen
