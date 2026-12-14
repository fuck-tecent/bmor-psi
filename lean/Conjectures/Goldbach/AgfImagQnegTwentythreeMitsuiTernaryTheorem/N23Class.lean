import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMUnits
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMGeometry
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArithmetic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField
open scoped Classical nonZeroDivisors
noncomputable section
namespace CMGold.NP

variable {K : Type} [Field K] [NumberField K]

private theorem class_mults (K : Type) [Field K] [NumberField K] :
    ∃ (d : ℕ) (S : Finset (Ideal (𝓞 K))) (pick : Ideal (𝓞 K) → Ideal (𝓞 K)),
    0 < d ∧ (∀ J ∈ S, J ≠ 0 ∧ J ∣ spanI (d : 𝓞 K) ∧ Ideal.absNorm J ≤ d) ∧
    ∀ I, I ≠ 0 → pick I ∈ S ∧ ∃ y : 𝓞 K, spanI y = I * pick I := by
  let rep : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰ :=
    fun c => (ClassGroup.mk0_surjective c).choose
  have hr (c) : ClassGroup.mk0 (rep c) = c := (ClassGroup.mk0_surjective c).choose_spec
  let S := Finset.univ.image fun c => (rep c).val
  let pick (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
    if h : I ≠ 0 then (rep (ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero h⟩)⁻¹).val else 1
  let d := ∏ J ∈ S, Ideal.absNorm J
  have hs (J) (hJ : J ∈ S) : J ≠ 0 := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hJ
    exact nonZeroDivisors.coe_ne_zero (rep c)
  have hd : 0 < d := Finset.prod_pos fun J hJ => absNorm_pos (hs J hJ)
  refine ⟨d,S,pick,hd,fun J hJ => ?_,fun I hI => ?_⟩
  · have hdv : Ideal.absNorm J ∣ d := Finset.dvd_prod_of_mem Ideal.absNorm hJ
    refine ⟨hs J hJ,Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ?_),
      Nat.le_of_dvd hd hdv⟩
    exact J.mem_of_dvd (map_dvd (Nat.castRingHom (𝓞 K)) hdv) (Ideal.absNorm_mem J)
  · let t : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩
    let c := (ClassGroup.mk0 t)⁻¹
    have he : pick I = (rep c).val := by simp only [pick,dite_eq_left hI];rfl
    rw [he]
    refine ⟨Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,?_⟩
    have h : ClassGroup.mk0 (t * rep c) = 1 := by rw [map_mul,hr]; exact mul_inv_cancel _
    have hp := (ClassGroup.mk0_eq_one_iff (t * rep c).property).mp h
    obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp hp
    exact ⟨z,hz.symm⟩

private theorem balance_products (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ w : 𝓞 K,
      spanI w = spanI x ∧
      ht w ≤ (geoConst K * C) * (nrm w : ℝ) ^ (1 / (deg K : ℝ)) ∧
      ∀ y : 𝓞 K, (nrm w : ℝ) ^ (1 / (deg K : ℝ)) * ht y ≤
        (C * geoConst K ^ 2) * ht (w * y) := by
  obtain ⟨C,hC,hbal⟩ := balance_arch K
  have hp := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun x hx => ?_⟩
  obtain ⟨u,hub⟩ := hbal (emb x) (emb_ne_zero hx)
  let w := (u : 𝓞 K) * x
  have hw : spanI w = spanI x := by
    rw [show w = x * (u : 𝓞 K) by exact mul_comm _ _]
    exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated x (x * (u : 𝓞 K))
      from ⟨u,rfl⟩)).symm
  have hratio (v v') : ‖emb w v‖ ≤ C * ‖emb w v'‖ := by
    simpa only [w,emb_mul,Pi.mul_apply] using hub v v'
  let R := (nrm w : ℝ) ^ (1 / (deg K : ℝ))
  have hR : 0 ≤ R := by unfold R; positivity
  have hpow : R ^ deg K = (nrm w : ℝ) := by
    unfold R
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (deg_pos K).ne'
  have hu (v) : ‖emb w v‖ ≤ C * R := by
    apply (div_le_iff₀' hp).mp
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' hR
    rw [hpow]
    exact nrm_lower_of_le_emb (by positivity) (fun j => (div_le_iff₀' hp).mpr (hratio v j))
  have hl (v) : R / C ≤ ‖emb w v‖ := by
    apply (div_le_iff₀' hp).mpr
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    rw [hpow]
    exact nrm_upper_of_emb_le (by positivity) (fun j => hratio j v)
  refine ⟨w,hw,?_,fun y => ?_⟩
  · rw [mul_assoc]
    refine (ht_le_norm_emb _).trans (mul_le_mul_of_nonneg_left ?_ (geoConst_pos K).le)
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hp.le hR)).mpr hu
  · have h := ht_mul_inverse (y := y) (div_nonneg hR hp.le) hl
    rw [div_mul_eq_mul_div] at h
    rw [mul_assoc, mul_comm C]
    exact (div_le_iff₀ hp).mp h

theorem class_cover (K : Type) [Field K] [NumberField K] :
    ∃ (d : ℕ) (S : Finset (Ideal (𝓞 K))) (pick : Ideal (𝓞 K) → Ideal (𝓞 K))
      (g : Ideal (𝓞 K) → 𝓞 K) (A : ℝ), 0 < d ∧ 1 ≤ A ∧
      (∀ J ∈ S, J ≠ 0 ∧ J ∣ spanI (d : 𝓞 K)) ∧
      (∀ I, I ≠ 0 → pick I ∈ S ∧ spanI (g I) = I * pick I ∧
        ht (g I) ≤ A * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) ∧
        ∀ y : 𝓞 K, (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) * ht y ≤
          A * ht (g I * y)) := by
  obtain ⟨d,S,pick,hd,hS,hpick⟩ := class_mults K
  obtain ⟨C,hC,hbal⟩ := balance_products K
  let e := 1 / (deg K : ℝ)
  have he : 0 ≤ e := by unfold e; positivity
  let L := max ((geoConst K * C) * (d:ℝ)^e) (C * geoConst K ^ 2)
  have hL : 1 ≤ L := (one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (one_le_geoConst K))).trans (le_max_right _ _)
  have main (I : Ideal (𝓞 K)) (hI : I ≠ 0) : ∃ w : 𝓞 K,
      spanI w = I * pick I ∧ ht w ≤ L * (Ideal.absNorm I : ℝ)^e ∧
      ∀ y : 𝓞 K, (Ideal.absNorm I : ℝ)^e * ht y ≤ L * ht (w*y) := by
    obtain ⟨hi,x,hx⟩ := hpick I hI
    obtain ⟨hj,_,hb⟩ := hS _ hi
    have hx0 : x ≠ 0 := by exact fun h => mul_ne_zero hI hj (hx.symm.trans (spanI_eq_zero.mpr h))
    obtain ⟨w,hw,hh,hy⟩ := hbal x hx0
    have ha : (nrm w : ℝ) ^ e = (Ideal.absNorm I : ℝ)^e * (Ideal.absNorm (pick I) : ℝ)^e := by
      rw [← absNorm_spanI, hw, hx, map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    refine ⟨w,hw.trans hx,?_,fun y => ?_⟩
    · calc
        ht w ≤ (geoConst K * C) * (nrm w : ℝ)^e := hh
        _ = ((geoConst K * C) * (Ideal.absNorm (pick I) : ℝ)^e) * (Ideal.absNorm I : ℝ)^e := by
          rw [ha, mul_comm ((Ideal.absNorm I : ℝ)^e), ← mul_assoc]
        _ ≤ L * (Ideal.absNorm I : ℝ)^e := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb) he)
            (mul_nonneg (geoConst_pos K).le (zero_le_one.trans hC))
    · have hlo : (1:ℝ) ≤ Ideal.absNorm (pick I) := by exact_mod_cast absNorm_pos hj
      have hle : (Ideal.absNorm I : ℝ)^e ≤ (nrm w : ℝ)^e := by
        rw [ha]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlo he)
      exact (mul_le_mul_of_nonneg_right hle (ht_nonneg y)).trans ((hy y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht_nonneg _)))
  choose! g hg using main
  exact ⟨d,S,pick,g,L,hd,hL,fun J hJ => ⟨(hS J hJ).1,(hS J hJ).2.1⟩,
    fun I hI => ⟨(hpick I hI).1, hg I hI⟩⟩

end CMGold.NP
end
