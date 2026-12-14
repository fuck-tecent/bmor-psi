import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomChart
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFubini

/-! A rectangular majorant in the three coordinates bounds the seed mass. -/
noncomputable section
open MeasureTheory Set
namespace Dwork.Tau.Mean.Geom

theorem seed_L2 {T : ℝ} (hT : 0 < T) {β : Beta} (hβ : GoodBeta β)
    {φ : ℝ → ℂ} (hφ : Measurable φ) (hbound : ∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) :
    (∫ w, ‖seed T φ β w‖ ^ 2 ∂μ) ≤ 128000 * T * ∫ x in Ico (0:ℝ) 1, ‖φ x‖^2 := by
  let a := 8 * Real.sqrt T
  have ha : 0 < a := by unfold a; positivity
  let U : ℝ → ℝ := (Icc 0 a).indicator (fun _ => a)
  let Y : ℝ → ℝ := (Icc (-1000) 1000).indicator (fun _ => 1)
  let X : ℝ → ℝ := (Ico 0 1).indicator (fun x => ‖φ x‖ ^ 2)
  have hu : Integrable U := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hy : Integrable Y := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hx : Integrable X := by
    obtain ⟨B,hB⟩ := hbound
    refine (integrable_indicator_iff measurableSet_Ico).mpr
      (IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) (hφ.norm.pow_const 2).aestronglyMeasurable
        (B^2) (Filter.Eventually.of_forall fun x => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) _
  rw [integral_μ_weight]
  calc
    _ ≤ ∫ w : Point, U w.1 * (Y w.2.1 * X w.2.2) := by
      refine integral_mono_of_nonneg ?_ (hu.mul_prod (hy.mul_prod hx)) ?_
      · exact Filter.Eventually.of_forall fun w =>
          mul_nonneg (abs_nonneg w.1) (sq_nonneg _)
      · filter_upwards with w
        rw [smul_eq_mul]
        by_cases hw : seed T φ β w = 0
        · rw [hw,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
          have h₁ : 0 ≤ U w.1 := indicator_nonneg (fun _ _ => ha.le) _
          have h₂ : 0 ≤ Y w.2.1 := indicator_nonneg (fun _ _ => zero_le_one) _
          have h₃ : 0 ≤ X w.2.2 := indicator_nonneg (fun _ _ => sq_nonneg _) _
          exact mul_nonneg h₁ (mul_nonneg h₂ h₃)
        obtain ⟨h₁,h₂,h₃,h₄⟩ := seed_support hT hβ hw
        have hw₁ : 0 ≤ w.1 := le_trans (by positivity) h₁
        unfold U X Y
        rw [indicator_of_mem (show w.1 ∈ Icc 0 a from ⟨hw₁,h₂⟩),
          indicator_of_mem (show w.2.1 ∈ Icc (-1000) 1000 from abs_le.mp h₃),
          indicator_of_mem (show w.2.2 ∈ Ico 0 1 from h₄),one_mul,abs_of_nonneg hw₁]
        exact mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) (norm_seed_le hβ T φ w) 2)
          (sq_nonneg _) ha.le
    _ = _ := by
      rw [Measure.volume_eq_prod,integral_prod_mul U (fun z : ℝ × ℝ => Y z.1 * X z.2),
        Measure.volume_eq_prod,integral_prod_mul Y X]
      unfold U X Y
      rw [integral_indicator measurableSet_Icc,integral_indicator measurableSet_Icc,
        integral_indicator measurableSet_Ico,setIntegral_const,setIntegral_const,
        Real.volume_real_Icc,Real.volume_real_Icc,sub_zero,max_eq_left ha.le,
        smul_eq_mul,smul_eq_mul]
      norm_num
      unfold a
      linear_combination (128000 * (∫ x in Ico (0:ℝ) 1, ‖φ x‖^2)) * Real.sq_sqrt hT.le

/- For a fixed point only boundedly many bottom rows are possible.
The horizontal test at the image fixes the remaining integral translation. -/
open Finset

private def seedIndex {r : ℕ} (w : Point) (γ : Γ r) : ℤ × ℤ :=
  (γ.val 1 0 / (r:ℤ),⌊(γ.val 1 0 : ℝ) * w.2.2⌋ + γ.val 1 1)

private def seedRange (N : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-N) N ×ˢ Finset.Icc 0 64

private theorem seedIndex_mem {N : ℤ} (hN : 128000 ≤ N) {r : ℕ} (hr : 1 ≤ r) {β : Beta} (hβ : GoodBeta β)
    {φ : ℝ → ℂ} {w : Point} (hw : seed r φ β w ≠ 0)
    {γ : Γ r} (hγ : seed r φ β (act (realSL γ) w) ≠ 0) :
    seedIndex w γ ∈ seedRange N := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hs := Real.sqrt_pos.mpr hp
  obtain ⟨hu,hu',hy,_⟩ := seed_support hp hβ hw
  obtain ⟨hv,hv',hz,_⟩ := seed_support hp hβ hγ
  let v := (act (realSL γ) w).1
  let c := (γ.val 1 0:ℝ)
  let d := (γ.val 1 1:ℝ)
  have hu0 : 0 < w.1 := by linarith
  have hv0 : 0 < v := (by positivity : 0 < Real.sqrt (r:ℝ) / 8).trans_le hv
  have he : (c * w.2.2 + d) * w.1 = v := rfl
  have hf : 0 < c * w.2.2 + d := pos_of_mul_pos_left (hv0.trans_eq he.symm) hu0.le
  have hf' : c * w.2.2 + d ≤ 64 := by
    apply le_of_mul_le_mul_right _ hu0
    rw [he]
    change v ≤ _ at hv'
    linarith
  have hy' : |w.2.1 - c / (w.1 * v)| ≤ 1000 := hz
  have hq : |c| ≤ 128000 * (r:ℝ) := by
    have hΔ : |c / (w.1 * v)| ≤ 2000 := by
      calc
        _ = |w.2.1 - (w.2.1 - c / (w.1 * v))| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
        _ ≤ 2000 := by linarith
    rw [abs_div,abs_of_pos (mul_pos hu0 hv0),div_le_iff₀ (mul_pos hu0 hv0)] at hΔ
    refine hΔ.trans ?_
    have hmul : w.1 * v ≤ 8 * Real.sqrt r * (8 * Real.sqrt r) :=
      mul_le_mul hu' hv' hv0.le (by positivity)
    nlinarith [Real.sq_sqrt hp.le]
  refine mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩
  · have heq : (r:ℝ) * ((γ.val 1 0 / (r:ℤ):ℤ):ℝ) = c := by
      unfold c
      exact_mod_cast Int.mul_ediv_cancel' (mem_Γ.mp γ.property)
    rw [← heq,abs_mul,abs_of_pos hp,mul_comm (r:ℝ)] at hq
    have hi : |γ.val 1 0 / (r:ℤ)| ≤ 128000 := by
      exact_mod_cast le_of_mul_le_mul_right hq hp
    exact abs_le.mp (hi.trans hN)
  · change 0 ≤ ⌊c * w.2.2⌋ + γ.val 1 1 ∧ ⌊c * w.2.2⌋ + γ.val 1 1 ≤ 64
    rw [←Int.floor_add_intCast]
    exact ⟨Int.floor_nonneg.mpr hf.le, (Int.floor_le_floor hf').trans_eq (Int.floor_ofNat 64)⟩

private theorem identical_top_row {a b A B c d : ℤ} {x : ℝ}
    (h₁ : a*d-b*c=1) (h₂ : A*d-B*c=1)
    (hx : (c:ℝ)*x + d ≠ 0)
    (hγ : 0 ≤ ((a:ℝ)*x+b)/(c*x+d) ∧ ((a:ℝ)*x+b)/(c*x+d) < 1)
    (hδ : 0 ≤ ((A:ℝ)*x+B)/(c*x+d) ∧ ((A:ℝ)*x+B)/(c*x+d) < 1) :
    a = A ∧ b = B := by
  let k := b*A - a*B
  have hc : k*c = a-A := by
    unfold k
    linear_combination a*h₂ - A*h₁
  have hd : k*d = b-B := by
    unfold k
    linear_combination b*h₂ - B*h₁
  have hc' : (k:ℝ)*c = a-A := by exact_mod_cast hc
  have hd' : (k:ℝ)*d = b-B := by exact_mod_cast hd
  have he : ((a:ℝ)*x+b)/(c*x+d) - ((A:ℝ)*x+B)/(c*x+d) = k := by
    rw [←sub_div,div_eq_iff hx]
    linear_combination -x * hc' - hd'
  have hk : |(k:ℝ)| < 1 := by
    rw [←he,abs_lt]
    constructor <;> linarith
  have hk₀ : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk)
  rw [hk₀, zero_mul] at hc hd
  exact ⟨sub_eq_zero.mp hc.symm,sub_eq_zero.mp hd.symm⟩

private theorem seedIndex_inj {r : ℕ} (hr : 1 ≤ r) {β : Beta} (hβ : GoodBeta β)
    {φ : ℝ → ℂ} {w : Point} {γ δ : Γ r}
    (hγ : seed r φ β (act (realSL γ) w) ≠ 0)
    (hδ : seed r φ β (act (realSL δ) w) ≠ 0) (he : seedIndex w γ = seedIndex w δ) :
    γ = δ := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  obtain ⟨hv,_,_,hx⟩ := seed_support hp hβ hγ
  obtain ⟨_,_,_,hx'⟩ := seed_support hp hβ hδ
  have hv0 : 0 < (act (realSL γ) w).1 :=
    (by positivity : 0 < Real.sqrt (r:ℝ) / 8).trans_le hv
  have hden : (γ.val 1 0:ℝ) * w.2.2 + γ.val 1 1 ≠ 0 := left_ne_zero_of_mul hv0.ne'
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  have hc : γ.val 1 0 = δ.val 1 0 := by
    have h := congrArg ((r:ℤ) * ·) he₁
    exact (Int.mul_ediv_cancel' (mem_Γ.mp γ.property)).symm.trans
      (h.trans (Int.mul_ediv_cancel' (mem_Γ.mp δ.property)))
  rw [hc] at he₂
  have hd : γ.val 1 1 = δ.val 1 1 := add_left_cancel he₂
  have hmat (g : Γ r) : g.val 0 0*g.val 1 1 - g.val 0 1*g.val 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans g.val.property
  have hδ' := hmat δ
  rw [←hc,←hd] at hδ'
  simp only [act,realSL_apply,←hc,←hd] at hx'
  obtain ⟨ha,hb⟩ := identical_top_row (hmat γ) hδ' hden hx hx'
  refine Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ ?_)
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem seed_multiplicity_at (N : ℤ) (hN : 128000 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), 1 ≤ r → ∀ {β : Beta}, GoodBeta β →
      ∀ (φ : ℝ → ℂ) (w : Point), seed r φ β w ≠ 0 →
        ∀ s : Finset (Γ r), (∀ γ ∈ s, seed r φ β (act (realSL γ) w) ≠ 0) → (s.card : ℝ) ≤ C := by
  refine ⟨((seedRange N).card:ℝ)+1, by positivity, ?_⟩
  intro r hr β hβ φ w hw s hs
  have hle : s.card ≤ (seedRange N).card := by
    refine card_le_card_of_injOn (seedIndex w) ?_ ?_
    · exact fun γ hγ => seedIndex_mem hN hr hβ hw (hs γ hγ)
    · exact fun γ hγ δ hδ => seedIndex_inj hr hβ (hs γ hγ) (hs δ hδ)
  exact (Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right zero_le_one)

theorem seed_multiplicity :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), 1 ≤ r → ∀ {β : Beta}, GoodBeta β →
      ∀ (φ : ℝ → ℂ) (w : Point), seed r φ β w ≠ 0 →
        ∀ s : Finset (Γ r), (∀ γ ∈ s, seed r φ β (act (realSL γ) w) ≠ 0) → (s.card : ℝ) ≤ C :=
  seed_multiplicity_at 128000 le_rfl

end Dwork.Tau.Mean.Geom
