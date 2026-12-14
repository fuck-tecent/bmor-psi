import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerEvents
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerGeometry

section PartSieveMeshOrderedIntegral

open MeasureTheory Set Finset
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

private theorem point_lt_point {N i j : ℕ} (hN : 0 < N) :
    point N i < point N j ↔ i < j := by
  unfold point
  rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hN)]
  exact Nat.cast_lt

private theorem sum_cut {lo i hi : ℕ} (hi' : i ≤ hi) (F : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico lo hi, if j < i then F j else 0) = ∑ j ∈ Finset.Ico lo i, F j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_Ico]
  omega

theorem meshRound_ordered_three {N lo hi : ℕ} (hN : 0 < N) (hlo : lo ≤ hi)
    (F : ℝ → ℝ → ℝ → ℝ) :
    (∫ x in point N lo..point N hi, ∫ y in point N lo..point N hi,
      ∫ z in point N lo..point N hi, let x' := meshRound N x
        let y' := meshRound N y
        let z' := meshRound N z
        if z' < y' ∧ y' < x' then F x' y' z' else 0) =
      ∑ i ∈ Finset.Ico lo hi, (∑ j ∈ Finset.Ico lo i,
        (∑ k ∈ Finset.Ico lo j, F (point N i) (point N j) (point N k)/(N:ℝ))/(N:ℝ))/(N:ℝ) := by
  rw [meshRound_integral_three hN hlo (fun x y z => if z < y ∧ y < x then F x y z else 0)]
  apply Finset.sum_congr rfl
  intro i hi'
  congr 1
  have hiD := (Finset.mem_Ico.mp hi').2.le
  rw [← sum_cut hiD]
  apply Finset.sum_congr rfl
  intro j hj
  have hjD := (Finset.mem_Ico.mp hj).2.le
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    congr 1
    simp only [point_lt_point hN,hji,and_true,ite_div,zero_div]
    exact sum_cut hjD _
  · simp [point_lt_point hN,hji]

theorem meshRound_ordered_four {N lo hi : ℕ} (hN : 0 < N) (hlo : lo ≤ hi)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) :
    (∫ x in point N lo..point N hi, ∫ y in point N lo..point N hi,
      ∫ z in point N lo..point N hi, ∫ w in point N lo..point N hi,
        let x' := meshRound N x
        let y' := meshRound N y
        let z' := meshRound N z
        let w' := meshRound N w
        if w' < z' ∧ z' < y' ∧ y' < x' then F x' y' z' w' else 0) =
      ∑ i ∈ Finset.Ico lo hi, (∑ j ∈ Finset.Ico lo i,
        (∑ k ∈ Finset.Ico lo j, (∑ s ∈ Finset.Ico lo k,
          F (point N i) (point N j) (point N k) (point N s)/(N:ℝ))/(N:ℝ))/(N:ℝ))/(N:ℝ) := by
  rw [meshRound_integral_four hN hlo (fun x y z w => if w < z ∧ z < y ∧ y < x then F x y z w else 0)]
  apply Finset.sum_congr rfl
  intro i hi'
  congr 1
  have hiD := (Finset.mem_Ico.mp hi').2.le
  rw [← sum_cut hiD]
  apply Finset.sum_congr rfl
  intro j hj
  have hjD := (Finset.mem_Ico.mp hj).2.le
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    congr 1
    simp only [point_lt_point hN,hji,and_true]
    rw [← sum_cut hjD]
    apply Finset.sum_congr rfl
    intro k hk
    have hkD := (Finset.mem_Ico.mp hk).2.le
    by_cases hkj : k < j
    · rw [ite_eq_left hkj]
      congr 1
      simp only [hkj,and_true,ite_div,zero_div]
      exact sum_cut hkD _
    · simp [hkj]
  · simp [point_lt_point hN,hji]

end

end Tri.LayerPolicy

end PartSieveMeshOrderedIntegral

section PartSieveMeshDensitySum

open MeasureTheory Finset
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def meshThirdDensity (a b c L x y z : ℝ) : ℝ :=
  if ¬LayerRect L x y z a b c then thirdLevelKernel (x+y) z L/(x*y)
  else 0

def meshFourthDensity (N : ℕ) (a b c L x y z w : ℝ) : ℝ :=
  if x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c ∧
      ¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c then
    fourthLevelKernel (x+y+z) w L/(x*y*z)
  else 0

def meshThirdIntegral (N lo hi : ℕ) (a b c : ℝ) : ℝ :=
  ∫ x in point N lo..point N hi, ∫ y in point N lo..point N hi,
    ∫ z in point N lo..point N hi,
      let x' := meshRound N x
      let y' := meshRound N y
      let z' := meshRound N z
      if z' < y' ∧ y' < x' then
        ∫ L in (4/7:ℝ)..5/8, meshThirdDensity a b c L x' y' z'
      else 0

def meshFourthIntegral (N lo hi : ℕ) (a b c : ℝ) : ℝ :=
  ∫ x in point N lo..point N hi, ∫ y in point N lo..point N hi,
    ∫ z in point N lo..point N hi, ∫ w in point N lo..point N hi,
      let x' := meshRound N x
      let y' := meshRound N y
      let z' := meshRound N z
      let w' := meshRound N w
      if w' < z' ∧ z' < y' ∧ y' < x' then
        ∫ L in (4/7:ℝ)..5/8, meshFourthDensity N a b c L x' y' z' w'
      else 0

private theorem meshThirdIntegral_cell (N i j k : ℕ) (a b c : ℝ) (hN : 0 < N) :
    (∫ L in (4/7:ℝ)..5/8, meshThirdDensity a b c L
        (point N i) (point N j) (point N k))/(N:ℝ)^3 =
      (1/(i:ℝ))*(1/(j:ℝ))*meshLevelThird N (point N i) (point N j) (point N k) a b c := by
  have he (L : ℝ) :
      meshThirdDensity a b c L (point N i) (point N j) (point N k) =
      (1/(point N i*point N j))*(if LayerRect L (point N i) (point N j) (point N k) a b c
        then 0 else thirdLevelKernel (point N i+point N j) (point N k) L) := by
    unfold meshThirdDensity
    by_cases h : LayerRect L (point N i) (point N j) (point N k) a b c
    · simp [h]
    · simp only [h,not_false_eq_true,ite_true,ite_false]
      ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  unfold meshLevelThird point
  have hN' : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  by_cases h₀ : i=0
  · simp [h₀]
  by_cases h₁ : j=0
  · simp [h₁]
  have h₀' : (i:ℝ) ≠ 0 := by exact_mod_cast h₀
  have h₁' : (j:ℝ) ≠ 0 := by exact_mod_cast h₁
  field_simp

private theorem meshFourthIntegral_cell (N i j k s : ℕ) (a b c : ℝ) (hN : 0 < N) :
    (∫ L in (4/7:ℝ)..5/8, meshFourthDensity N a b c L
        (point N i) (point N j) (point N k) (point N s))/(N:ℝ)^4 =
      (1/(i:ℝ))*(1/(j:ℝ))*(1/(k:ℝ))*
        (if point N i+point N j+3*point N k+5/(N:ℝ) ≤
            rectThird (point N i) (point N j) (point N k) a b c then
          meshLevelFourth N (point N i) (point N j) (point N k) (point N s) a b c else 0) := by
  let x := point N i
  let y := point N j
  let z := point N k
  let w := point N s
  change (∫ L in (4/7:ℝ)..5/8, meshFourthDensity N a b c L x y z w)/(N:ℝ)^4 = _
  by_cases h : x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c
  · rw [ite_eq_left h]
    have he (L : ℝ) :
        meshFourthDensity N a b c L x y z w =
          (1/(x*y*z))*(if ¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c
            then fourthLevelKernel (x+y+z) w L else 0) := by
      unfold meshFourthDensity
      simp only [h,true_and]
      split_ifs <;> ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul]
    unfold meshLevelFourth x y z w point
    have hN' : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    by_cases h₀ : i=0
    · simp [h₀]
    by_cases h₁ : j=0
    · simp [h₁]
    by_cases h₂ : k=0
    · simp [h₂]
    have h₀' : (i:ℝ) ≠ 0 := by exact_mod_cast h₀
    have h₁' : (j:ℝ) ≠ 0 := by exact_mod_cast h₁
    have h₂' : (k:ℝ) ≠ 0 := by exact_mod_cast h₂
    field_simp
  · have h' : ¬ point N i+point N j+3*point N k+5/(N:ℝ) ≤
        rectThird (point N i) (point N j) (point N k) a b c := h
    simp [meshFourthDensity,h,h']

theorem rectGrid_eq_meshIntegrals {N lo hi : ℕ} (hN : 0 < N) (hl : 0 < lo) (hhi : lo ≤ hi)
    (a b c : ℝ) :
    (rectPolicy a b c).gridSurcharge N lo hi =
      meshThirdIntegral N lo hi a b c-meshFourthIntegral N lo hi a b c := by
  rw [meshThirdIntegral,meshRound_ordered_three hN hhi (fun x y z =>
    ∫ L in (4/7:ℝ)..5/8, meshThirdDensity a b c L x y z),
    meshFourthIntegral,meshRound_ordered_four hN hhi (fun x y z w =>
    ∫ L in (4/7:ℝ)..5/8, meshFourthDensity N a b c L x y z w)]
  simp only [gridSurcharge]
  push_cast
  simp_rw [Finset.sum_div]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi'
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := (mem_Ico.mp hk).1
  let x := point N i
  let y := point N j
  let z := point N k
  rw [← mul_assoc, mul_assoc (1/(i:ℝ)),meshLevel_loss_eq hN hl hk']
  rw [mul_sub,mul_sub]
  congr 1
  · convert (meshThirdIntegral_cell N i j k a b c hN).symm using 1 <;> ring
  · by_cases h : x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c
    · rw [ite_eq_left h]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have he := meshFourthIntegral_cell N i j k s a b c hN
      rw [ite_eq_left h] at he
      convert he.symm using 1 <;> ring
    · rw [ite_eq_right h]
      simp only [mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro s _
      have he := meshFourthIntegral_cell N i j k s a b c hN
      rw [ite_eq_right h,mul_zero] at he
      convert he using 1 <;> ring

end

end Tri.LayerPolicy

end PartSieveMeshDensitySum

section PartSieveMeshProduct

open MeasureTheory Set Filter
open scoped Classical

namespace Tri.LayerPolicy

abbrev MeshCube₃ := ℝ × ℝ × ℝ × ℝ
abbrev MeshCube₄ := ℝ × ℝ × ℝ × ℝ × ℝ

noncomputable def meshAxis (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

instance (a b : ℝ) : IsFiniteMeasure (meshAxis a b) := by
  unfold meshAxis
  infer_instance

noncomputable def meshBox₃ (cut : ℝ) : Set MeshCube₃ :=
  Icc cut (5/24) ×ˢ (Icc cut (5/24) ×ˢ (Icc cut (5/24) ×ˢ Icc (4/7) (5/8)))

noncomputable def meshBox₄ (cut : ℝ) : Set MeshCube₄ :=
  Icc cut (5/24) ×ˢ meshBox₃ cut

noncomputable def meshMeasure₃ (cut : ℝ) : Measure MeshCube₃ :=
  let m := meshAxis cut (5/24)
  m.prod (m.prod (m.prod (meshAxis (4/7) (5/8))))

noncomputable def meshMeasure₄ (cut : ℝ) : Measure MeshCube₄ :=
  (meshAxis cut (5/24)).prod (meshMeasure₃ cut)

instance (cut : ℝ) : IsFiniteMeasure (meshMeasure₃ cut) := by unfold meshMeasure₃; infer_instance
instance (cut : ℝ) : IsFiniteMeasure (meshMeasure₄ cut) := by unfold meshMeasure₄; infer_instance

theorem meshMeasure₃_restrict (cut : ℝ) :
    meshMeasure₃ cut = volume.restrict (meshBox₃ cut) := by
  simp only [meshMeasure₃,meshAxis,meshBox₃,Measure.prod_restrict]
  rfl

theorem meshMeasure₄_restrict (cut : ℝ) :
    meshMeasure₄ cut = volume.restrict (meshBox₄ cut) := by
  rw [meshMeasure₄,meshAxis,meshMeasure₃_restrict,Measure.prod_restrict,meshBox₄]
  rfl

theorem meshMeasure₃_ae (cut : ℝ) : ∀ᵐ x ∂meshMeasure₃ cut, x ∈ meshBox₃ cut := by
  rw [meshMeasure₃_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod
      (measurableSet_Icc.prod measurableSet_Icc)))

theorem meshMeasure₄_ae (cut : ℝ) : ∀ᵐ x ∂meshMeasure₄ cut, x ∈ meshBox₄ cut := by
  rw [meshMeasure₄_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod (measurableSet_Icc.prod
      (measurableSet_Icc.prod measurableSet_Icc))))

theorem meshMeasure₃_ac (cut : ℝ) : meshMeasure₃ cut ≪ volume := by
  rw [meshMeasure₃_restrict]
  exact Measure.restrict_le_self.absolutelyContinuous

theorem meshMeasure₄_ac (cut : ℝ) : meshMeasure₄ cut ≪ volume := by
  rw [meshMeasure₄_restrict]
  exact Measure.restrict_le_self.absolutelyContinuous

private theorem meshAxis_integral (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x, f x ∂meshAxis a b) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab,restrict_Ioc_eq_restrict_Icc,meshAxis]

theorem meshMeasure₃_integral {cut : ℝ} (hc : cut ≤ 5/24)
    (f : MeshCube₃ → ℝ) (hf : Integrable f (meshMeasure₃ cut)) :
    (∫ e, f e ∂meshMeasure₃ cut) =
      ∫ x in cut..(5/24:ℝ), ∫ y in cut..(5/24:ℝ), ∫ z in cut..(5/24:ℝ),
        ∫ L in (4/7:ℝ)..5/8, f (x,y,z,L) := by
  let m := meshAxis cut (5/24)
  let n := meshAxis (4/7) (5/8)
  change Integrable f (m.prod (m.prod (m.prod n))) at hf
  change (∫ e, f e ∂m.prod (m.prod (m.prod n))) = _
  rw [integral_prod f hf,← meshAxis_integral _ hc]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  change (∫ e, f (x,e) ∂m.prod (m.prod n)) = _
  rw [integral_prod _ hx,← meshAxis_integral _ hc]
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with y hy
  change (∫ e, f (x,y,e) ∂m.prod n) = _
  rw [integral_prod _ hy,← meshAxis_integral _ hc]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => meshAxis_integral _ (by norm_num)

theorem meshMeasure₄_integral {cut : ℝ} (hc : cut ≤ 5/24)
    (f : MeshCube₄ → ℝ) (hf : Integrable f (meshMeasure₄ cut)) :
    (∫ e, f e ∂meshMeasure₄ cut) =
      ∫ x in cut..(5/24:ℝ), ∫ y in cut..(5/24:ℝ), ∫ z in cut..(5/24:ℝ),
        ∫ w in cut..(5/24:ℝ), ∫ L in (4/7:ℝ)..5/8, f (x,y,z,w,L) := by
  change Integrable f ((meshAxis cut (5/24)).prod (meshMeasure₃ cut)) at hf
  change (∫ e, f e ∂(meshAxis cut (5/24)).prod (meshMeasure₃ cut)) = _
  rw [integral_prod f hf,← meshAxis_integral _ hc]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  exact meshMeasure₃_integral hc (fun e => f (x,e)) hx

end Tri.LayerPolicy

end PartSieveMeshProduct

section PartSieveLayerAffineLimit

open MeasureTheory Set Filter
open scoped Topology

namespace Tri.LayerPolicy

theorem affine_ne_zero_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] (f : E →ᵃ[ℝ] ℝ)
    (h : ∃ x, f x ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  let S := ({0} : AffineSubspace ℝ ℝ).comap f
  have hS (x : E) : x ∈ S ↔ f x = 0 := by
    simp only [S,AffineSubspace.mem_comap,AffineSubspace.mem_singleton_iff]
  have hne : S ≠ ⊤ := by
    obtain ⟨x,hx⟩ := h
    intro he
    exact hx ((hS x).mp (he ▸ AffineSubspace.mem_top ℝ E x))
  have hz := Measure.addHaar_affineSubspace μ S hne
  rw [ae_iff]
  have he : {x : E | ¬ f x ≠ 0} = (S : Set E) := by
    ext x
    change (¬ f x ≠ 0) ↔ x ∈ S
    rw [hS,not_not]
  rwa [he]

theorem affine_sign_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ ν : Measure E} [Measure.IsAddHaarMeasure μ] (hν : ν ≪ μ)
    (f : E →ᵃ[ℝ] ℝ) (g : ℕ → E → ℝ)
    (hf : ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hdeg : (∀ x, f x = 0) → ∀ᵐ x ∂ν, ∀ᶠ n in atTop, g n x = 0) :
    ∀ᵐ x ∂ν, ∀ᶠ n in atTop, g n x ≤ 0 ↔ f x ≤ 0 := by
  by_cases he : ∀ x, f x = 0
  · filter_upwards [hdeg he] with x hx
    filter_upwards [hx] with n hn
    simp [hn,he x]
  · have hne : ∃ x, f x ≠ 0 := not_forall.mp he
    filter_upwards [hf,hν.ae_le (affine_ne_zero_ae f hne)] with x hlim hx
    rcases lt_or_gt_of_ne hx with hp|hp
    · filter_upwards [(tendsto_order.mp hlim).2 0 hp] with n hn
      simp [hn.le,hp.le]
    · filter_upwards [(tendsto_order.mp hlim).1 0 hp] with n hn
      simp [hn.not_ge,hp.not_ge]

inductive AffineDecision (ι : Type*) where
  | atom : ι → AffineDecision ι
  | both : AffineDecision ι → AffineDecision ι → AffineDecision ι
  | either : AffineDecision ι → AffineDecision ι → AffineDecision ι
  | neg : AffineDecision ι → AffineDecision ι

def AffineDecision.holds {ι : Type*} (f : ι → Prop) : AffineDecision ι → Prop
  | .atom i => f i
  | .both p q => p.holds f ∧ q.holds f
  | .either p q => p.holds f ∨ q.holds f
  | .neg p => ¬p.holds f

theorem AffineDecision.eventually {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (T : AffineDecision ι) (p : ι → Ω → Prop) (q : ι → ℕ → Ω → Prop)
    (ha : ∀ i, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, q i n x ↔ p i x) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, T.holds (fun i => q i n x) ↔ T.holds (fun i => p i x) := by
  induction T with
  | atom i => exact ha i
  | both T₀ T₁ h₀ h₁ =>
    filter_upwards [h₀,h₁] with x hx₀ hx₁
    filter_upwards [hx₀,hx₁] with n hn₀ hn₁
    exact and_congr hn₀ hn₁
  | either T₀ T₁ h₀ h₁ =>
    filter_upwards [h₀,h₁] with x hx₀ hx₁
    filter_upwards [hx₀,hx₁] with n hn₀ hn₁
    exact or_congr hn₀ hn₁
  | neg T₀ h₀ =>
    filter_upwards [h₀] with x hx₀
    filter_upwards [hx₀] with n hn₀
    exact not_congr hn₀

theorem integral_masked_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {P : Ω → Prop} {Q : ℕ → Ω → Prop}
    [DecidablePred P] [∀ n, DecidablePred (Q n)]
    (g : Ω → ℝ) (gN : ℕ → Ω → ℝ) (C : ℝ)
    (hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun x => if Q n x then gN n x else 0) μ)
    (hBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |if Q n x then gN n x else 0| ≤ C)
    (hMask : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, Q n x ↔ P x)
    (hLim : ∀ᵐ x ∂μ, P x → Tendsto (fun n => gN n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, (if Q n x then gN n x else 0) ∂μ) atTop
      (𝓝 (∫ x, (if P x then g x else 0) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C) hMeas
    (hBound.mono (fun n h => h.mono (fun x hx => by simpa only [Real.norm_eq_abs] using hx)))
    (integrable_const C)
  filter_upwards [hMask,hLim] with x hx hlim
  by_cases hp : P x
  · rw [ite_eq_left hp]
    apply (hlim hp).congr'
    filter_upwards [hx] with n hn
    simp only [ite_eq_left (hn.mpr hp)]
  · rw [ite_eq_right hp]
    have h₀ : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    apply h₀.congr'
    filter_upwards [hx] with n hn
    simp only [ite_eq_right (fun h => hp (hn.mp h))]

end Tri.LayerPolicy

end PartSieveLayerAffineLimit

section PartSieveLayerRoundLimit

open MeasureTheory Set Filter
open scoped Topology

namespace Tri.LayerPolicy

theorem meshRound_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => meshRound N x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlim := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
  refine ⟨max 1 N, ?_⟩
  intro n hn
  have hn' : 0 < n := zero_lt_one.trans_le ((le_max_left 1 N).trans hn)
  have h := meshRound_bounds hn' hx
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h.1)]
  simpa only [neg_sub] using h.2.trans (hN n ((le_max_right 1 N).trans hn))

theorem meshRound_fixed_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => meshRound (3000*N) x) atTop (𝓝 x) :=
  (meshRound_tendsto hx).comp (tendsto_atTop_mono (fun n => by change n ≤ 3000*n; omega) tendsto_id)

inductive AffineRegion (E : Type*) [AddCommGroup E] [Module ℝ E] where
  | le : (E →ᵃ[ℝ] ℝ) → AffineRegion E
  | lt : (E →ᵃ[ℝ] ℝ) → AffineRegion E
  | both : AffineRegion E → AffineRegion E → AffineRegion E
  | either : AffineRegion E → AffineRegion E → AffineRegion E
  | neg : AffineRegion E → AffineRegion E

def AffineRegion.mem {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) : AffineRegion E → Prop
  | .le f => f x ≤ 0
  | .lt f => f x < 0
  | .both p q => p.mem x ∧ q.mem x
  | .either p q => p.mem x ∨ q.mem x
  | .neg p => ¬p.mem x

theorem AffineRegion.ae_stable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ ν : Measure E} [Measure.IsAddHaarMeasure μ] (hν : ν ≪ μ)
    (R : AffineRegion E) (q : ℕ → E → E)
    (hq : ∀ᵐ x ∂ν, Tendsto (fun n => q n x) atTop (𝓝 x)) :
    ∀ᵐ x ∂ν, ∀ᶠ n in atTop, R.mem (q n x) ↔ R.mem x := by
  have hweak (f : E →ᵃ[ℝ] ℝ) :
      ∀ᵐ x ∂ν, ∀ᶠ n in atTop, f (q n x) ≤ 0 ↔ f x ≤ 0 := by
    apply affine_sign_eventually hν f (fun n x => f (q n x))
    · filter_upwards [hq] with x hx
      exact f.continuous_of_finiteDimensional.continuousAt.tendsto.comp hx
    · intro he
      exact Eventually.of_forall fun _ => Eventually.of_forall fun n => he (q n _)
  induction R with
  | le f => exact hweak f
  | lt f =>
    filter_upwards [hweak (-f)] with x hx
    filter_upwards [hx] with n hn
    have ht : 0 ≤ f (q n x) ↔ 0 ≤ f x := by simpa only [FunLike.coe_neg,Pi.neg_apply,
      neg_nonpos] using hn
    simpa only [AffineRegion.mem,not_le] using not_congr ht
  | both p r hp hr =>
    filter_upwards [hp,hr] with x hx hy
    filter_upwards [hx,hy] with n hn hn'
    exact and_congr hn hn'
  | either p r hp hr =>
    filter_upwards [hp,hr] with x hx hy
    filter_upwards [hx,hy] with n hn hn'
    exact or_congr hn hn'
  | neg p hp =>
    filter_upwards [hp] with x hx
    filter_upwards [hx] with n hn
    exact not_congr hn


def AffineRegion.ForAtoms {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : (E →ᵃ[ℝ] ℝ) → Prop) : AffineRegion E → Prop
  | .le f => p f
  | .lt f => p f
  | .both x y => x.ForAtoms p ∧ y.ForAtoms p
  | .either x y => x.ForAtoms p ∧ y.ForAtoms p
  | .neg x => x.ForAtoms p

theorem AffineRegion.ForAtoms.mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q : (E →ᵃ[ℝ] ℝ) → Prop} (h : ∀ f, p f → q f)
    {R : AffineRegion E} (hp : R.ForAtoms p) : R.ForAtoms q := by
  induction R with
  | le f => exact h f hp
  | lt f => exact h f hp
  | both x y hx hy => exact ⟨hx hp.1,hy hp.2⟩
  | either x y hx hy => exact ⟨hx hp.1,hy hp.2⟩
  | neg x hx => exact hx hp

theorem AffineRegion.ae_stable_along {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ ν : Measure E} [Measure.IsAddHaarMeasure μ] (hν : ν ≪ μ)
    (R : AffineRegion F) (q : ℕ → E → F) (f : E →ᵃ[ℝ] F)
    (hq : ∀ᵐ e ∂ν, Tendsto (fun n => q n e) atTop (𝓝 (f e)))
    (hr : R.ForAtoms (fun g => ∃ e, g (f e) ≠ 0)) :
    ∀ᵐ e ∂ν, ∀ᶠ n in atTop, R.mem (q n e) ↔ R.mem (f e) := by
  have hweak (g : F →ᵃ[ℝ] ℝ) (hg : ∃ e, g (f e) ≠ 0) :
      ∀ᵐ e ∂ν, ∀ᶠ n in atTop, g (q n e) ≤ 0 ↔ g (f e) ≤ 0 := by
    apply affine_sign_eventually hν (g.comp f) (fun n e => g (q n e))
    · filter_upwards [hq] with e he
      exact g.continuous_of_finiteDimensional.continuousAt.tendsto.comp he
    · intro hvan
      obtain ⟨e,he⟩ := hg
      exact False.elim (he (hvan e))
  induction R with
  | le g => exact hweak g hr
  | lt g =>
    obtain ⟨e,he⟩ := hr
    filter_upwards [hweak (-g) ⟨e,by exact neg_ne_zero.mpr he⟩]
      with x hx
    filter_upwards [hx] with n hn
    have h : 0 ≤ g (q n x) ↔ 0 ≤ g (f x) := by
      simpa only [FunLike.coe_neg,Pi.neg_apply,neg_nonpos] using hn
    simpa only [AffineRegion.mem,not_le] using not_congr h
  | both p r hp hR =>
    filter_upwards [hp hr.1,hR hr.2] with x hx hy
    filter_upwards [hx,hy] with n hn hn'
    exact and_congr hn hn'
  | either p r hp hR =>
    filter_upwards [hp hr.1,hR hr.2] with x hx hy
    filter_upwards [hx,hy] with n hn hn'
    exact or_congr hn hn'
  | neg p hp =>
    filter_upwards [hp hr] with x hx
    filter_upwards [hx] with n hn
    exact not_congr hn

end Tri.LayerPolicy

end PartSieveLayerRoundLimit

section PartSieveLayerDecisions

open MeasureTheory Filter
open scoped Topology

namespace Tri.LayerPolicy

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private abbrev scalar (x : ℝ) : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E x

private def compare (f g : E →ᵃ[ℝ] ℝ) : AffineRegion E := .le (f-g)

private theorem compare_mem (f g : E →ᵃ[ℝ] ℝ) (e : E) :
    (compare f g).mem e ↔ f e ≤ g e := by
  change (f-g) e ≤ 0 ↔ _
  exact sub_nonpos

private def between (a b c : E →ᵃ[ℝ] ℝ) : AffineRegion E :=
  .both (compare a b) (compare b c)

private theorem between_mem (a b c : E →ᵃ[ℝ] ℝ) (e : E) :
    (between a b c).mem e ↔ a e ≤ b e ∧ b e ≤ c e := by
  simp only [between,AffineRegion.mem,compare_mem]

private def regionR (L r : E →ᵃ[ℝ] ℝ) : AffineRegion E :=
  between ((2:ℝ) • L-scalar 1) r ((2/3:ℝ) • (scalar 1-L))

private theorem regionR_mem (L r : E →ᵃ[ℝ] ℝ) (e : E) :
    (regionR L r).mem e ↔ LayerR (L e) (r e) := by
  simp only [regionR,between_mem,LayerR,FunLike.coe_sub,Pi.sub_apply,
    FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,AffineMap.const_apply]
  rw [show (2/3:ℝ)*(1-L e) = 2*(1-L e)/3 by ring]

private def regionQ (L q : E →ᵃ[ℝ] ℝ) (t : ℝ) : AffineRegion E :=
  .both (between q (scalar t) (q+scalar (5/8)-L))
    (compare (scalar t) ((1/2:ℝ) • (q+scalar 1-L)))

private theorem regionQ_mem (L q : E →ᵃ[ℝ] ℝ) (t : ℝ) (e : E) :
    (regionQ L q t).mem e ↔ LayerQ (L e) (q e) t := by
  simp only [regionQ,AffineRegion.mem,between_mem,compare_mem,LayerQ,le_min_iff,
    FunLike.coe_sub,Pi.sub_apply,FunLike.coe_add,Pi.add_apply,
    FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,AffineMap.const_apply]
  rw [show (q e+5/8-L e) = q e+(5/8-L e) by ring,
    show (1/2:ℝ)*(q e+1-L e) = (q e+1-L e)/2 by ring]
  exact and_assoc

private def sourceFlat (L p q : E →ᵃ[ℝ] ℝ) : AffineRegion E :=
  .both (between ((1/3:ℝ) • ((5:ℝ) • L-scalar 2)) q (scalar 1-L))
    (compare q (scalar (1/2)-(1/4:ℝ) • p))

private theorem sourceFlat_mem (L p q : E →ᵃ[ℝ] ℝ) (e : E) :
    (sourceFlat L p q).mem e ↔
      (5*L e-2)/3 ≤ q e ∧ q e ≤ min (1-L e) (1/2-p e/4) := by
  simp only [sourceFlat,AffineRegion.mem,between_mem,compare_mem,le_min_iff,
    FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,AffineMap.const_apply]
  rw [show (1/3:ℝ)*(5*L e-2) = (5*L e-2)/3 by ring,
    show (1/4:ℝ)*p e = p e/4 by ring]
  exact and_assoc

private def sourceMid (L p : E →ᵃ[ℝ] ℝ) (t : ℝ) : AffineRegion E :=
  .both (compare p (scalar t)) (between ((1/3:ℝ) • ((5:ℝ) • L-scalar 2))
    (scalar t) (scalar 1-L))

private theorem sourceMid_mem (L p : E →ᵃ[ℝ] ℝ) (t : ℝ) (e : E) :
    (sourceMid L p t).mem e ↔ max (p e) ((5*L e-2)/3) ≤ t ∧ t ≤ 1-L e := by
  simp only [sourceMid,AffineRegion.mem,between_mem,compare_mem,max_le_iff,
    FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,AffineMap.const_apply]
  rw [show (1/3:ℝ)*(5*L e-2) = (5*L e-2)/3 by ring]
  exact and_assoc.symm

private def regionT (L p z : E →ᵃ[ℝ] ℝ) (t : ℝ) : AffineRegion E :=
  .either (sourceFlat L p (scalar t)) (.either (sourceMid L p t)
    (.either (sourceFlat L p (scalar t+z)) (.either (regionQ L p t) (regionQ L (p+z) t))))

private theorem regionT_mem (L p z : E →ᵃ[ℝ] ℝ) (t : ℝ) (e : E) :
    (regionT L p z t).mem e ↔ LayerT (L e) (p e) (z e) t := by
  simp only [regionT,AffineRegion.mem,sourceFlat_mem,sourceMid_mem,regionQ_mem,
    FunLike.coe_add,Pi.add_apply,AffineMap.const_apply,LayerT]

private def regionX (L x y z : E →ᵃ[ℝ] ℝ) : AffineRegion E :=
  .either (regionR L x) (.either (regionR L (x+y)) (.either (regionR L (x+z))
    (.either (regionR L (y+z)) (regionR L (x+y+z)))))

private theorem regionX_mem (L x y z : E →ᵃ[ℝ] ℝ) (e : E) :
    (regionX L x y z).mem e ↔ LayerX (L e) (x e) (y e) (z e) := by
  simp only [regionX,AffineRegion.mem,regionR_mem,FunLike.coe_add,Pi.add_apply,LayerX]

private theorem angles_iff (f : ℝ → Prop) (a b c : ℝ) :
    (∃ t, (t=a ∨ t=b ∨ t=c) ∧ f t) ↔ f a ∨ f b ∨ f c := by
  aesop

def layerRectRegion (L x y z : E →ᵃ[ℝ] ℝ) (a b c : ℝ) : AffineRegion E :=
  .either (regionX L x y z) (.either (regionT L (x+y) z a)
    (.either (regionT L (x+y) z b) (regionT L (x+y) z c)))

theorem layerRectRegion_mem (L x y z : E →ᵃ[ℝ] ℝ) (a b c : ℝ) (e : E) :
    (layerRectRegion L x y z a b c).mem e ↔ LayerRect (L e) (x e) (y e) (z e) a b c := by
  simp only [layerRectRegion,AffineRegion.mem,regionX_mem,regionT_mem,
    FunLike.coe_add,Pi.add_apply,LayerRect,angles_iff]

private def fourthRRegion (L P r : E →ᵃ[ℝ] ℝ) : AffineRegion E :=
  .both (compare (P-scalar (2/7)) r) (regionR L r)

private theorem fourthRRegion_mem (L P r : E →ᵃ[ℝ] ℝ) (e : E) :
    (fourthRRegion L P r).mem e ↔ FourthR (L e) (P e) (r e) := by
  simp only [fourthRRegion,AffineRegion.mem,compare_mem,regionR_mem,LayerR,FourthR,
    max_le_iff,FunLike.coe_sub,Pi.sub_apply,AffineMap.const_apply]
  tauto

private def fourthXRegion (L x y z w : E →ᵃ[ℝ] ℝ) : AffineRegion E :=
  let F := fourthRRegion L (x+y+z+w)
  let r₁ := F (x+w)
  let r₂ := F (y+w)
  let r₃ := F (z+w)
  let r₄ := F (x+y+w)
  let r₅ := F (x+z+w)
  let r₆ := F (y+z+w)
  let r₇ := F (x+y+z+w)
  .either r₁ (.either r₂ (.either r₃ (.either r₄ (.either r₅ (.either r₆ r₇)))))

private theorem fourthXRegion_mem (L x y z w : E →ᵃ[ℝ] ℝ) (e : E) :
    (fourthXRegion L x y z w).mem e ↔ FourthX (L e) (x e) (y e) (z e) (w e) := by
  simp only [fourthXRegion,AffineRegion.mem,fourthRRegion_mem,FunLike.coe_add,Pi.add_apply,FourthX]

private def fourthTRegion (L p z w : E →ᵃ[ℝ] ℝ) (t : ℝ) : AffineRegion E :=
  .either (sourceFlat L p (scalar t+w)) (.either (sourceFlat L p (scalar t+(z+w)))
    (.either (regionQ L (p+w) t) (regionQ L (p+z+w) t)))

private theorem fourthTRegion_mem (L p z w : E →ᵃ[ℝ] ℝ) (t : ℝ) (e : E) :
    (fourthTRegion L p z w t).mem e ↔ FourthT (L e) (p e) (z e) (w e) t := by
  simp only [fourthTRegion,AffineRegion.mem,sourceFlat_mem,regionQ_mem,
    FunLike.coe_add,Pi.add_apply,AffineMap.const_apply,FourthT]

def fourthTestRegion (L x y z w : E →ᵃ[ℝ] ℝ) (a b c : ℝ) : AffineRegion E :=
  .either (fourthXRegion L x y z w) (.either (fourthTRegion L (x+y) z w a)
    (.either (fourthTRegion L (x+y) z w b) (fourthTRegion L (x+y) z w c)))

theorem fourthTestRegion_mem (L x y z w : E →ᵃ[ℝ] ℝ) (a b c : ℝ) (e : E) :
    (fourthTestRegion L x y z w a b c).mem e ↔ FourthTest (L e) (x e) (y e) (z e) (w e) a b c := by
  simp only [fourthTestRegion,AffineRegion.mem,fourthXRegion_mem,fourthTRegion_mem,
    FunLike.coe_add,Pi.add_apply,FourthTest,angles_iff]

def layerSafeRegion (x y z δ : E →ᵃ[ℝ] ℝ) (a b c : ℝ) : AffineRegion E :=
  let L := x+y+(3:ℝ) • z+δ
  .either (compare L (scalar (4/7))) (layerRectRegion L x y z a b c)

theorem layerSafeRegion_mem (x y z δ : E →ᵃ[ℝ] ℝ) (a b c : ℝ) (e : E) :
    let L := x e+y e+3*z e+δ e
    (layerSafeRegion x y z δ a b c).mem e ↔
      L ≤ 4/7 ∨ LayerRect L (x e) (y e) (z e) a b c := by
  simp only [layerSafeRegion,AffineRegion.mem,compare_mem,layerRectRegion_mem,
    FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,AffineMap.const_apply]

set_option maxHeartbeats 2000000 in
theorem layerSafeRegion_atoms_change (x y z δ : E →ᵃ[ℝ] ℝ) (a b c : ℝ)
    (e₀ e₁ : E) (hx : x e₁-x e₀=1) (hy : y e₁-y e₀=3) (hz : z e₁-z e₀=10)
    (hδ : δ e₁=δ e₀) :
    (layerSafeRegion x y z δ a b c).ForAtoms (fun f => f e₁ ≠ f e₀) := by
  simp only [layerSafeRegion,layerRectRegion,regionX,regionR,regionT,regionQ,sourceFlat,
    sourceMid,between,compare,AffineRegion.ForAtoms,FunLike.coe_add,Pi.add_apply,
    FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,AffineMap.const_apply]
  repeat' apply And.intro
  all_goals intro h; linarith only [h,hx,hy,hz,hδ]

theorem layerSafety_rounded_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ ν : Measure V} [Measure.IsAddHaarMeasure μ] (hν : ν ≪ μ)
    (x y z : V →ᵃ[ℝ] ℝ) (a b c : ℝ) (e₀ e₁ : V)
    (hx : x e₁-x e₀=1) (hy : y e₁-y e₀=3) (hz : z e₁-z e₀=10)
    (q : ℕ → V → V) (δ : ℕ → ℝ)
    (hq : ∀ᵐ e ∂ν, Tendsto (fun n => q n e) atTop (𝓝 e))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ e ∂ν, ∀ᶠ n in atTop,
      let L := x (q n e)+y (q n e)+3*z (q n e)+δ n
      let L₀ := x e+y e+3*z e
      (L ≤ 4/7 ∨ LayerRect L (x (q n e)) (y (q n e)) (z (q n e)) a b c) ↔
        (L₀ ≤ 4/7 ∨ LayerRect L₀ (x e) (y e) (z e) a b c) := by
  let incl := (AffineMap.id ℝ V).prod (AffineMap.const ℝ V (0:ℝ))
  let x' := x.comp (AffineMap.fst : V × ℝ →ᵃ[ℝ] V)
  let y' := y.comp (AffineMap.fst : V × ℝ →ᵃ[ℝ] V)
  let z' := z.comp (AffineMap.fst : V × ℝ →ᵃ[ℝ] V)
  let v' : V × ℝ →ᵃ[ℝ] ℝ := AffineMap.snd
  let R := layerSafeRegion x' y' z' v' a b c
  have hf : R.ForAtoms (fun f => f (incl e₁) ≠ f (incl e₀)) := by
    exact layerSafeRegion_atoms_change x' y' z' v' a b c (incl e₀) (incl e₁) hx hy hz rfl
  have hf' : R.ForAtoms (fun f => ∃ e, f (incl e) ≠ 0) := hf.mono (fun f hf => by
    by_cases he : f (incl e₁) = 0
    · exact ⟨e₀,fun hn => hf (he.trans hn.symm)⟩
    · exact ⟨e₁,he⟩)
  have hq' : ∀ᵐ e ∂ν, Tendsto (fun n => (q n e,δ n)) atTop (𝓝 (incl e)) := by
    filter_upwards [hq] with e he
    exact Filter.Tendsto.prodMk_nhds he hδ
  filter_upwards [R.ae_stable_along hν (fun n e => (q n e,δ n)) incl hq' hf'] with e he
  filter_upwards [he] with n hn
  have hn' := ((layerSafeRegion_mem x' y' z' v' a b c (q n e,δ n)).symm.trans hn).trans
    (layerSafeRegion_mem x' y' z' v' a b c (incl e))
  simpa only [x',y',z',v',incl,AffineMap.comp_apply,AffineMap.prod_apply,AffineMap.id_apply,
    AffineMap.const_apply,AffineMap.coe_fst,AffineMap.coe_snd,Prod.fst,Prod.snd,add_zero] using hn'

end

end Tri.LayerPolicy

end PartSieveLayerDecisions
