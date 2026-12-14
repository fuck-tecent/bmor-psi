import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelfBounds
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSwitchDefs
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomChart

/-!
The mixed-height Cauchy inequality and the passage to the level switch.
The same-variable pairing is nonnegative. No sign is assumed on its
off-diagonal expansion.
-/
noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom

structure Pairing : Prop where
  nonneg : ∀ {F : Point → ℂ} (r : ℕ), ChartTest F → 0 ≤ (dot r F F).re
  sq_le : ∀ {F G : Point → ℂ} (r : ℕ), ChartTest F → ChartTest G →
    ‖dot r F G‖ ^ 2 ≤ (dot r F F).re * (dot r G G).re

lemma chart_fc {M T : ℝ} (hM : 32 ≤ M) (hT : 1 ≤ T) {β : Beta}
    (hβ : GoodBeta β) : ChartTest (seed T (fc M) β) := by
  refine chartTest_seed (by linarith) hβ (Complex.measurable_ofReal.comp
    (f_measurable M)) ⟨2, fun x => ?_⟩
  rw [fc, Complex.norm_real, Real.norm_eq_abs]
  exact f_bound (by linarith) x

lemma mass_eq (M T : ℝ) (r : ℕ) (β : Beta) :
    mass M T r β = (M/T) * (dot r (seed T (fc M) β) (seed T (fc M) β)).re := by
  simp [mass, crossLevel, Complex.mul_re]

lemma Pairing.mass_nonneg (hp : Pairing) {M T : ℝ} (hM : 32 ≤ M) (hT : 1 ≤ T)
    {β : Beta} (hβ : GoodBeta β) (r : ℕ) : 0 ≤ mass M T r β := by
  rw [mass_eq]
  exact mul_nonneg (by positivity) (hp.nonneg r (chart_fc hM hT hβ))

lemma Pairing.selfMass_nonneg (hp : Pairing) {M T : ℝ} (hM : 32 ≤ M) (hT : 1 ≤ T)
    {β : Beta} (hβ : GoodBeta β) (R : ℝ) : 0 ≤ selfMass M R T β :=
  Finset.sum_nonneg fun r _ => hp.mass_nonneg hM hT hβ r

lemma ApproxSelf.lower (ha : ApproxSelf) (hp : Pairing) (M R T : ℝ) (hM : 32 ≤ M)
    (hR : 1 ≤ R) (hT : 1 ≤ T) : R+M ≤ profile M R T := by
  exact (le_add_of_nonneg_right (hp.selfMass_nonneg hM hT β₀_good R)).trans
    (ha.mass_le hM hR hT β₀_good)

lemma ApproxSelf.nonneg (ha : ApproxSelf) (hp : Pairing) (M R T : ℝ) (hM : 32 ≤ M)
    (hR : 1 ≤ R) (hT : 1 ≤ T) : 0 ≤ profile M R T :=
  (show 0 ≤ R + M by positivity).trans (ha.lower hp M R T hM hR hT)

private lemma Pairing.point_cross (hp : Pairing) {M T₁ T₂ T : ℝ}
    (hM : 32 ≤ M) (h₁ : 1 ≤ T₁) (h₂ : 1 ≤ T₂) (hT : T = Real.sqrt T₁ * Real.sqrt T₂)
    {β γ : Beta} (hβ : GoodBeta β) (hγ : GoodBeta γ) (r : ℕ) :
    ‖crossLevel M T₁ T₂ T r β γ‖ ≤ Real.sqrt (mass M T₁ r β) * Real.sqrt (mass M T₂ r γ) := by
  have he : T^2 = T₁*T₂ := by
    rw [hT, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [← Real.sqrt_mul (hp.mass_nonneg hM h₁ hβ r)]
  refine Real.le_sqrt_of_sq_le ?_
  have ht : 0 < T := by rw [hT]; positivity
  rw [crossLevel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity
    : 0 ≤ M/T), mul_pow, mass_eq, mass_eq]
  calc
    _ ≤ (M/T)^2 * ((dot r (seed T₁ (fc M) β) (seed T₁ (fc M) β)).re *
        (dot r (seed T₂ (fc M) γ) (seed T₂ (fc M) γ)).re) :=
      mul_le_mul_of_nonneg_left (hp.sq_le r (chart_fc hM h₁ hβ) (chart_fc hM h₂ hγ))
        (sq_nonneg _)
    _ = _ := by rw [div_pow, he]; ring

lemma ApproxSelf.cross_level_le (ha : ApproxSelf) (hp : Pairing)
    {M R T₁ T₂ T : ℝ} (hM : 32 ≤ M) (hR : 1 ≤ R)
    (h₁ : 1 ≤ T₁) (h₂ : 1 ≤ T₂) (hT : T = Real.sqrt T₁ * Real.sqrt T₂)
    {β γ : Beta} (hβ : GoodBeta β) (hγ : GoodBeta γ) :
    (∑ r ∈ levels R, ‖crossLevel M T₁ T₂ T r β γ‖) ≤
      Real.sqrt (profile M R T₁ * profile M R T₂) := by
  refine (Finset.sum_le_sum (fun r _ => hp.point_cross hM h₁ h₂ hT hβ hγ r)).trans ?_
  refine (Real.sum_sqrt_mul_sqrt_le (levels R)
    (hp.mass_nonneg hM h₁ hβ) (hp.mass_nonneg hM h₂ hγ)).trans ?_
  rw [Real.sqrt_mul (ha.nonneg hp M R T₁ hM hR h₁)]
  have hmr : 0 ≤ R + M := by positivity
  exact mul_le_mul
    (Real.sqrt_le_sqrt ((le_add_of_nonneg_left hmr).trans (ha.mass_le hM hR h₁ hβ)))
    (Real.sqrt_le_sqrt ((le_add_of_nonneg_left hmr).trans (ha.mass_le hM hR h₂ hγ)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem ApproxSelf.sum_off (ha : ApproxSelf) (hp : Pairing) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {M R T₁ T₂ T z : ℝ}, 32 ≤ M → 1 ≤ R →
      1 ≤ T → 1 ≤ T₁ → 1 ≤ T₂ → T = Real.sqrt T₁ * Real.sqrt T₂ →
      1 ≤ z → T/T₁ ≤ z → T/T₂ ≤ z → ∀ {β γ : Beta},
      GoodBeta β → GoodBeta γ →
      (∑ r ∈ levels R, ‖off M T r β γ‖) ≤
        K * (M*R*T)^ε * (R + M*z) + Real.sqrt (profile M R T₁ * profile M R T₂) := by
  obtain ⟨K,hK,hk⟩ := ha.sum_error ε hε
  refine ⟨K,hK,?_⟩
  intro M R T₁ T₂ T z hM hR hT h₁ h₂ he hz hz₁ hz₂ β γ hβ hγ
  have h := hk hM hR hT (by linarith : 0<T₁) (by linarith : 0<T₂) he hz hz₁ hz₂ hβ hγ
    _ (level_range hR)
  refine le_trans ?_ (add_le_add h (ha.cross_level_le hp hM hR h₁ h₂ he hβ hγ))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [norm_sub_rev]
  simpa only [sub_add_cancel] using
    norm_add_le (off M T r β γ - crossLevel M T₁ T₂ T r β γ) (crossLevel M T₁ T₂ T r β γ)

theorem ApproxSelf.off_step (ha : ApproxSelf) (hp : Pairing) : OffStep profile := by
  intro ε hε
  obtain ⟨K,hK,hk⟩ := ha.sum_off hp ε hε
  refine ⟨K+1,by positivity,?_⟩
  intro M R T hM hR hT β γ hβ hγ
  have ht : 0 < T := by linarith
  have h1 : T/T ≤ 1 := (div_self ht.ne').le
  have h := hk hM hR hT hT hT (Real.mul_self_sqrt ht.le).symm le_rfl h1 h1 hβ hγ
  have hn := ha.nonneg hp M R T hM hR hT
  rw [mul_one,Real.sqrt_mul_self hn] at h
  calc
    _ ≤ _ := h
    _ ≤ K*(M*R*T)^ε * profile M R T + (M*R*T)^ε * profile M R T := by
      exact add_le_add (mul_le_mul_of_nonneg_left (ha.lower hp M R T hM hR hT) (by positivity))
        (le_mul_of_one_le_left hn (product_le_rpow hM hR hT hε))
    _ = _ := by ring

theorem ApproxSelf.height_step (ha : ApproxSelf) (hp : Pairing) : HeightStep profile := by
  intro ε hε
  obtain ⟨K,hK,hk⟩ := ha.sum_off hp ε hε
  obtain ⟨D,hD,hd⟩ := ha.ordinary_error ε hε
  refine ⟨K+D+1,by positivity,?_⟩
  intro M R T hM hR hT z hz hzt
  have ht : 0 < T := by linarith
  have hz0 : 0 < z := by linarith
  have h₁ : 1 ≤ T/z := (one_le_div hz0).mpr hzt
  have h₂ : 1 ≤ T*z := one_le_mul_of_one_le_of_one_le hT hz
  have he : T = Real.sqrt (T/z) * Real.sqrt (T*z) := by
    rw [← Real.sqrt_mul (by positivity), show T/z*(T*z)=T*T by field_simp, Real.sqrt_mul_self ht.le]
  have hz₁ : T / (T/z) ≤ z := le_of_eq (by field_simp)
  have hz₂ : T / (T*z) ≤ z := by
    rw [div_le_iff₀ (by positivity : 0 < T*z)]
    calc
      _ ≤ T*z := le_mul_of_one_le_right ht.le hz
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hz
  have hlo : R+M ≤ R+M*z := by gcongr; exact le_mul_of_one_le_right (by positivity) hz
  have hy := product_le_rpow hM hR hT hε
  let W := Real.sqrt (profile M R (T / z) * profile M R (T * z))
  have hw : 0 ≤ W := Real.sqrt_nonneg _
  apply add_sup_le
  intro β hβ
  have hb := sum_le_sum fun r (_ : r ∈ levels R) => mass_norm_le M T r β
  rw [sum_add_distrib] at hb
  have ha₁ := hk hM hR hT h₁ h₂ he hz hz₁ hz₂ hβ hβ
  have ha₂ := hd hM hR hT hβ hβ _ (level_range hR)
  calc
    _ ≤ R+M + ((K*(M*R*T)^ε * (R+M*z)+W) + D*(M*R*T)^ε*(R+M)) := by
      exact add_le_add_right (hb.trans (add_le_add ha₁ ha₂)) _
    _ ≤ (M*R*T)^ε * (R+M*z) +
        ((K*(M*R*T)^ε * (R+M*z)+(M*R*T)^ε*W) + D*(M*R*T)^ε*(R+M*z)) := by
      exact add_le_add (hlo.trans (le_mul_of_one_le_left (by positivity) hy))
        (add_le_add (add_le_add_right (le_mul_of_one_le_left hw hy) _)
          (mul_le_mul_of_nonneg_left hlo (by positivity)))
    _ ≤ _ := by
      change _ ≤ (K+D+1)*(M*R*T)^ε*(R + M*z + W)
      have h : 0 ≤ (K+D)*(M*R*T)^ε*W := by positivity
      linarith only [h]


lemma level_div {R : ℝ} (hR : 1 ≤ R) {r : ℕ} (hr : r ∈ levels R) :
    1 ≤ (r:ℝ)/R ∧ (r:ℝ)/R ≤ 2 := by
  obtain ⟨-,hl,hu⟩ := mem_filter.mp hr
  have hRp : 0 < R := by linarith
  exact ⟨(one_le_div hRp).mpr hl,(div_le_iff₀ hRp).mpr hu.le⟩

private lemma cut_dom {r : ℕ} (A B : ℂ) {ω : ℝ → ℝ} (hw : LevelCut ω) (R : ℝ) :
    ω ((r:ℝ)/R) * A.re ≤ ‖A-B‖ + ((ω ((r:ℝ)/R) : ℂ) * B).re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h := (hw.1 ((r:ℝ)/R))
  have ht := mul_le_mul (Complex.re_le_norm (A-B)) h.2 h.1 (norm_nonneg _)
  rw [Complex.sub_re, mul_one] at ht
  linarith only [ht]

theorem ApproxSelf.cover_step (ha : ApproxSelf) (hp : Pairing) : CoverStep profile := by
  intro ε hε
  obtain ⟨K,hK,hk⟩ := ha.ordinary_error ε hε
  refine ⟨K+2,by positivity,?_⟩
  intro M R T hM hR hT ω hw
  obtain ⟨β,hβ,hprof⟩ := approx_sup (ha.bdd hM hR hT)
  refine ⟨β,hβ,?_⟩
  have hmajor : selfMass M R T β ≤
      ∑ r ∈ Icc 1 ⌊3*R⌋₊, ω ((r:ℝ)/R) * mass M T r β := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (level_range hR)
      (fun r _ _ => mul_nonneg (hw.1 _).1 (hp.mass_nonneg hM hT hβ r)))
    unfold selfMass
    exact le_of_eq (sum_congr rfl fun r hr => by
      rw [hw.2.1 _ (level_div hR hr).1 (level_div hR hr).2, one_mul])
  have hdom := sum_le_sum fun r (_ : r ∈ Icc 1 ⌊3*R⌋₊) =>
    cut_dom (r := r) (crossLevel M T T T r β β) (off M T r β β) hw R
  rw [sum_add_distrib, ← Complex.re_sum] at hdom
  have hcost := hk hM hR hT hβ hβ (Icc 1 ⌊3*R⌋₊) (Finset.Subset.refl _)
  have hm := hmajor.trans (hdom.trans (add_le_add hcost (Complex.re_le_norm _)))
  have hlo := le_mul_of_one_le_left (by positivity : 0 ≤ R + M) (product_le_rpow hM hR hT hε)
  linarith only [hM, hR, hlo, hm, hprof]

end Dwork.Tau.Mean.Geom
