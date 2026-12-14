import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMixed

/-! A disjoint measurable partition unfolds the two integral translations independently.
No regularity of either test, beyond measurability and boundedness, is needed. -/
noncomputable section
open MeasureTheory ComplexConjugate Set

namespace Dwork.Tau.Mean.Geom

def mixedFn (β₁ β₂ : Beta) (φ₁ φ₂ : ℝ → ℂ) (v : ℝ) (x x' : ℝ → ℝ → ℝ)
    (t : (ℝ × ℝ) × ℝ) : ℂ :=
  β₁ (t.1.1, t.2) * conj (β₂ (t.1.2, t.2 - v / (t.1.1 * t.1.2))) *
    (φ₁ (x t.1.1 t.1.2) * conj (φ₂ (x' t.1.1 t.1.2)))

theorem mixed_integrable {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (v : ℝ) (x x' : ℝ → ℝ → ℝ)
    (hx : Measurable (Function.uncurry x)) (hx' : Measurable (Function.uncurry x')) :
    Integrable (mixedFn β₁ β₂ φ₁ φ₂ v x x') := by
  have hm : Measurable (mixedFn β₁ β₂ φ₁ φ₂ v x x') := by
    have h₁ := hb₁.measurable
    have h₂ := hb₂.measurable
    change Measurable (fun t : (ℝ × ℝ) × ℝ =>
      β₁ (t.1.1, t.2) * conj (β₂ (t.1.2, t.2 - v / (t.1.1 * t.1.2))) *
        (φ₁ (Function.uncurry x t.1) * conj (φ₂ (Function.uncurry x' t.1))))
    have hg : Measurable (fun t : (ℝ × ℝ) × ℝ => (t.1.1,t.2)) := by fun_prop
    have hg' : Measurable (fun t : (ℝ × ℝ) × ℝ =>
        (t.1.2, t.2 - v / (t.1.1 * t.1.2))) := by fun_prop
    exact ((h₁.comp hg).mul (Complex.continuous_conj.measurable.comp (h₂.comp hg'))).mul
      ((hf₁.comp (hx.comp measurable_fst)).mul (Complex.continuous_conj.measurable.comp (hf₂.comp (hx'.comp measurable_fst))))
  let S := (Icc (1/8:ℝ) 8 ×ˢ Icc (1/8:ℝ) 8) ×ˢ Icc (-1000:ℝ) 1000
  have hc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨K,hK⟩ := hI
  have hp : 0 ≤ K := (norm_nonneg (φ₁ 0)).trans (hK 0).1
  refine (integrableOn_iff_integrable_of_support_subset (s := S) ?_).mp ?_
  · rintro ⟨⟨u,u'⟩,y⟩ ht
    change β₁ (u,y) * conj (β₂ (u',y-v/(u*u'))) * _ ≠ 0 at ht
    have ht₁ : β₁ (u,y) ≠ 0 := fun h => ht (by rw [h,zero_mul,zero_mul])
    have ht₂ : β₂ (u',y-v/(u*u')) ≠ 0 := fun h => ht (by rw [h,map_zero,mul_zero,zero_mul])
    obtain ⟨hu,hu',hy⟩ := hb₁.support _ ht₁
    obtain ⟨hu₂,hu₂',_⟩ := hb₂.support _ ht₂
    exact ⟨⟨⟨hu,hu'⟩,hu₂,hu₂'⟩,abs_le.mp hy⟩
  · refine IntegrableOn.of_bound hc.measure_lt_top hm.aestronglyMeasurable
      (1 * 1 * (K * K)) (Filter.Eventually.of_forall fun t => ?_)
    simp only [mixedFn, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul (hb₁.bound _) (hb₂.bound _) (norm_nonneg _) zero_le_one)
      (mul_le_mul (hK _).1 (hK _).2 (norm_nonneg _) hp)
      (by positivity) (by norm_num)

theorem mixed_eq_integral {β₁ β₂ : Beta} {φ₁ φ₂ : ℝ → ℂ} {v : ℝ} {x x' : ℝ → ℝ → ℝ}
    (hi : Integrable (mixedFn β₁ β₂ φ₁ φ₂ v x x')) :
    mixed β₁ β₂ φ₁ φ₂ v x x' = ∫ t, mixedFn β₁ β₂ φ₁ φ₂ v x x' t := by
  let F := mixedFn β₁ β₂ φ₁ φ₂ v x x'
  change Integrable F ((volume : Measure (ℝ × ℝ)).prod volume) at hi
  have h₂ : Integrable (fun p => ∫ y : ℝ, F (p,y)) ((volume : Measure ℝ).prod volume) :=
    hi.integral_prod_left
  exact ((integral_prod _ hi).trans (integral_prod _ h₂)).symm

private theorem clip_shift {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) (x : ℝ) (j : ℤ) :
    clip φ (x-j) = if ⌊x⌋ = j then φ x else 0 := by
  have h : 0 ≤ x - ↑j ∧ x - ↑j < 1 ↔ ⌊x⌋ = j := by
    rw [Int.floor_eq_iff]
    constructor
    · rintro ⟨h1,h2⟩
      constructor <;> linarith
    · rintro ⟨h1,h2⟩
      constructor <;> linarith
  have h' : φ (x-j) = φ x := by simpa using hp.sub_int_mul_eq (x := x) j
  simp only [clip,h,h']

private theorem hasSum_tiles {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {F : E → ℂ} (hF : Integrable F ν)
    {i : E → ℤ × ℤ} (hi : Measurable i) :
    HasSum (fun z => ∫ t, (if i t = z then F t else 0) ∂ν) (∫ t, F t ∂ν) := by
  classical
  let S := fun z : ℤ × ℤ => {t | i t = z}
  have hm (z) : MeasurableSet (S z) := measurableSet_eq_fun hi measurable_const
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro j k hj
    exact disjoint_left.mpr (fun _ h1 h2 => hj ((Eq.symm h1).trans h2))
  have hu : (⋃ z, S z) = univ := by ext; simp [S]
  have hsum := hasSum_integral_iUnion (f:=F) hm hd hF.integrableOn
  rw [hu, setIntegral_univ] at hsum
  refine hsum.congr_fun fun z => ?_
  rw [←integral_indicator (hm z)]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : i t = z <;> simp [indicator,S,h]

theorem mixed_hasSum {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (v : ℝ) (x x' : ℝ → ℝ → ℝ)
    (hx : Measurable (Function.uncurry x)) (hx' : Measurable (Function.uncurry x')) :
    HasSum (fun z : ℤ × ℤ => mixed β₁ β₂ (clip φ₁) (clip φ₂) v
      (fun u u' => x u u' - z.2) (fun u u' => x' u u' + z.1))
      (mixed β₁ β₂ φ₁ φ₂ v x x') := by
  have hi := mixed_integrable hb₁ hb₂ hf₁ hf₂ hI v x x' hx hx'
  rw [mixed_eq_integral hi]
  let i := fun t : (ℝ × ℝ) × ℝ =>
    (-⌊Function.uncurry x' t.1⌋, ⌊Function.uncurry x t.1⌋)
  have hi' : Measurable i := by
    exact ((hx'.comp measurable_fst).floor.neg).prodMk ((hx.comp measurable_fst).floor)
  refine (hasSum_tiles hi hi').congr_fun (fun z => ?_)
  have hc : ∃ K : ℝ, ∀ t, ‖clip φ₁ t‖ ≤ K ∧ ‖clip φ₂ t‖ ≤ K := by
    obtain ⟨K,hK⟩ := hI
    exact ⟨K,fun t => ⟨(norm_clip_le _ _).trans (hK t).1, (norm_clip_le _ _).trans (hK t).2⟩⟩
  have hm := mixed_integrable hb₁ hb₂ (clip_measurable hf₁) (clip_measurable hf₂)
    hc v (fun u u' => x u u' - z.2) (fun u u' => x' u u' + z.1)
    (hx.sub measurable_const) (hx'.add measurable_const)
  rw [mixed_eq_integral hm]
  apply integral_congr_ae
  filter_upwards with t
  obtain ⟨j,k⟩ := z
  have hp : i t = (j,k) ↔ ⌊x' t.1.1 t.1.2⌋ = -j ∧ ⌊x t.1.1 t.1.2⌋ = k := by
    simp only [i,Function.uncurry,Prod.mk.injEq,neg_eq_iff_eq_neg]
  simp only [mixedFn, hp, clip_shift hper₁]
  rw [show x' t.1.1 t.1.2 + (j:ℝ) = x' t.1.1 t.1.2 - ((-j:ℤ):ℝ) by simp,
    clip_shift hper₂]
  by_cases hj : ⌊x' t.1.1 t.1.2⌋ = -j <;>
    by_cases hk : ⌊x t.1.1 t.1.2⌋ = k <;> simp [hj,hk]

theorem mixed_eq_zero {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (φ₁ φ₂ : ℝ → ℂ) {v : ℝ} (hv : 200000 < |v|) (x x' : ℝ → ℝ → ℝ) :
    mixed β₁ β₂ φ₁ φ₂ v x x' = 0 := by
  have hh (u u' y : ℝ) : β₁ (u,y) * conj (β₂ (u', y - v/(u*u'))) = 0 := by
    by_cases h₁ : β₁ (u,y) = 0
    · rw [h₁, zero_mul]
    by_cases h₂ : β₂ (u',y-v/(u*u')) = 0
    · rw [h₂,map_zero,mul_zero]
    obtain ⟨ha,hb,hy⟩ := hb₁.support _ h₁
    obtain ⟨ha',hb',hy'⟩ := hb₂.support _ h₂
    dsimp only at ha hb hy ha' hb' hy'
    have hu : 0 < u := by linarith
    have hu' : 0 < u' := by linarith
    have hle : |v / (u*u')| ≤ 2000 := by
      calc
        _ = |y - (y-v/(u*u'))| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
        _ ≤ 2000 := by linarith
    rw [abs_div,abs_of_pos (mul_pos hu hu'),div_le_iff₀ (mul_pos hu hu')] at hle
    have hprod := mul_le_mul hb hb' hu'.le (by norm_num)
    linarith
  simp only [mixed, hh, zero_mul, integral_zero]

end Dwork.Tau.Mean.Geom
