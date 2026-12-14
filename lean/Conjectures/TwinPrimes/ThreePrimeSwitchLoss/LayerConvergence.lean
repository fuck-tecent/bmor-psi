import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.Pointwise
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerEvents
import Mathlib.MeasureTheory.Function.Floor

section PartSieveMeshMasks

open MeasureTheory Set Filter
open scoped Topology Classical

namespace Tri.LayerPolicy

noncomputable section

instance meshCube₃Haar : Measure.IsAddHaarMeasure (volume : Measure MeshCube₃) := by
  let h₂ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  let h₃ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ × ℝ))

instance meshCube₄Haar : Measure.IsAddHaarMeasure (volume : Measure MeshCube₄) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure MeshCube₃)

abbrev cube3X : MeshCube₃ →ᵃ[ℝ] ℝ := AffineMap.fst
abbrev cube3Y : MeshCube₃ →ᵃ[ℝ] ℝ := AffineMap.fst.comp AffineMap.snd
abbrev cube3Z : MeshCube₃ →ᵃ[ℝ] ℝ := AffineMap.fst.comp (AffineMap.snd.comp AffineMap.snd)
abbrev cube3L : MeshCube₃ →ᵃ[ℝ] ℝ := AffineMap.snd.comp (AffineMap.snd.comp AffineMap.snd)

abbrev cube4X : MeshCube₄ →ᵃ[ℝ] ℝ := AffineMap.fst
abbrev cube4Y : MeshCube₄ →ᵃ[ℝ] ℝ := cube3X.comp AffineMap.snd
abbrev cube4Z : MeshCube₄ →ᵃ[ℝ] ℝ := cube3Y.comp AffineMap.snd
abbrev cube4W : MeshCube₄ →ᵃ[ℝ] ℝ := cube3Z.comp AffineMap.snd
abbrev cube4L : MeshCube₄ →ᵃ[ℝ] ℝ := cube3L.comp AffineMap.snd

def roundCube₃ (N : ℕ) (e : MeshCube₃) : MeshCube₃ :=
  (meshRound N e.1,meshRound N e.2.1,meshRound N e.2.2.1,e.2.2.2)

def roundCube₄ (N : ℕ) (e : MeshCube₄) : MeshCube₄ :=
  (meshRound N e.1,roundCube₃ N e.2)

theorem roundCube₃_ae {cut : ℝ} (hcut : 0 ≤ cut) :
    ∀ᵐ e ∂meshMeasure₃ cut, Tendsto (fun n : ℕ => roundCube₃ (3000*n) e) atTop (𝓝 e) := by
  filter_upwards [meshMeasure₃_ae cut] with e he
  obtain ⟨hx,hy,hz,hL⟩ := he
  exact Filter.Tendsto.prodMk_nhds (meshRound_fixed_tendsto (hcut.trans hx.1))
    (Filter.Tendsto.prodMk_nhds (meshRound_fixed_tendsto (hcut.trans hy.1))
      (Filter.Tendsto.prodMk_nhds (meshRound_fixed_tendsto (hcut.trans hz.1)) tendsto_const_nhds))

theorem roundCube₄_ae {cut : ℝ} (hcut : 0 ≤ cut) :
    ∀ᵐ e ∂meshMeasure₄ cut, Tendsto (fun n : ℕ => roundCube₄ (3000*n) e) atTop (𝓝 e) := by
  filter_upwards [meshMeasure₄_ae cut] with e he
  obtain ⟨hx,hy,hz,hw,hL⟩ := he
  exact Filter.Tendsto.prodMk_nhds (meshRound_fixed_tendsto (hcut.trans hx.1))
    (Filter.Tendsto.prodMk_nhds (meshRound_fixed_tendsto (hcut.trans hy.1))
      (Filter.Tendsto.prodMk_nhds (meshRound_fixed_tendsto (hcut.trans hz.1))
        (Filter.Tendsto.prodMk_nhds (meshRound_fixed_tendsto (hcut.trans hw.1)) tendsto_const_nhds)))

def thirdLive (a b c : ℝ) (e : MeshCube₃) : Prop :=
  e.2.2.1 < e.2.1 ∧ e.2.1 < e.1 ∧ e.1+e.2.1+3*e.2.2.1 ≤ e.2.2.2 ∧
    ¬ LayerRect e.2.2.2 e.1 e.2.1 e.2.2.1 a b c

def fourthLive (a b c : ℝ) (e : MeshCube₄) : Prop :=
  e.2.2.2.1 < e.2.2.1 ∧ e.2.2.1 < e.2.1 ∧ e.2.1 < e.1 ∧
    e.1+e.2.1+3*e.2.2.1 ≤ e.2.2.2.2 ∧
    ¬ LayerRect e.2.2.2.2 e.1 e.2.1 e.2.2.1 a b c ∧
    FourthTest e.2.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2.1 a b c

def fourthSafe (δ a b c : ℝ) (e : MeshCube₄) : Prop :=
  let C := e.1+e.2.1+3*e.2.2.1+δ
  C ≤ 4/7 ∨ LayerRect C e.1 e.2.1 e.2.2.1 a b c

theorem thirdLive_stable {cut : ℝ} (hcut : 0 ≤ cut) (a b c : ℝ) :
    ∀ᵐ e ∂meshMeasure₃ cut, ∀ᶠ n in atTop,
      thirdLive a b c (roundCube₃ (3000*n) e) ↔ thirdLive a b c e := by
  let r : AffineRegion MeshCube₃ :=
    .both (.lt (cube3Z-cube3Y)) (.both (.lt (cube3Y-cube3X))
      (.both (.le (cube3X+cube3Y+(3:ℝ) • cube3Z-cube3L))
        (.neg (layerRectRegion cube3L cube3X cube3Y cube3Z a b c))))
  have he (e : MeshCube₃) : r.mem e ↔ thirdLive a b c e := by
    simp only [r,AffineRegion.mem,thirdLive,layerRectRegion_mem,
      FunLike.coe_add,Pi.add_apply,FunLike.coe_sub,Pi.sub_apply,
      FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,sub_nonpos,sub_neg]
    rfl
  filter_upwards [r.ae_stable (meshMeasure₃_ac cut) (fun n => roundCube₃ (3000*n))
      (roundCube₃_ae hcut)] with e hx
  filter_upwards [hx] with n hn
  exact ((he _).symm.trans hn).trans (he _)

theorem fourthLive_stable {cut : ℝ} (hcut : 0 ≤ cut) (a b c : ℝ) :
    ∀ᵐ e ∂meshMeasure₄ cut, ∀ᶠ n in atTop,
      (fourthLive a b c (roundCube₄ (3000*n) e) ∧
        fourthSafe (5/((3000*n:ℕ):ℝ)) a b c (roundCube₄ (3000*n) e)) ↔
      (fourthLive a b c e ∧ fourthSafe 0 a b c e) := by
  let r : AffineRegion MeshCube₄ :=
    .both (.lt (cube4W-cube4Z)) (.both (.lt (cube4Z-cube4Y))
      (.both (.lt (cube4Y-cube4X)) (.both (.le (cube4X+cube4Y+(3:ℝ) • cube4Z-cube4L))
        (.both (.neg (layerRectRegion cube4L cube4X cube4Y cube4Z a b c))
          (fourthTestRegion cube4L cube4X cube4Y cube4Z cube4W a b c)))))
  have he (e : MeshCube₄) : r.mem e ↔ fourthLive a b c e := by
    simp only [r,AffineRegion.mem,fourthLive,layerRectRegion_mem,fourthTestRegion_mem,
      FunLike.coe_add,Pi.add_apply,FunLike.coe_sub,Pi.sub_apply,
      FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,sub_nonpos,sub_neg]
    rfl
  let q := fun n : ℕ => roundCube₄ (3000*n)
  have hδ : Tendsto (fun n : ℕ => 5/((3000*n:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (5:ℝ)).comp
      (tendsto_atTop_mono (fun n => by change n ≤ 3000*n; omega) tendsto_id)
  have hs := layerSafety_rounded_ae (meshMeasure₄_ac cut) cube4X cube4Y cube4Z a b c
    (0,0,0,0,0) (1,3,10,0,0) (by change (1:ℝ)-0=1; norm_num)
    (by change (3:ℝ)-0=3; norm_num)
    (by change (10:ℝ)-0=10; norm_num) q
    (fun n => 5/((3000*n:ℕ):ℝ)) (roundCube₄_ae hcut) hδ
  filter_upwards [r.ae_stable (meshMeasure₄_ac cut) q (roundCube₄_ae hcut),hs] with e hx hy
  filter_upwards [hx,hy] with n hn hm
  refine and_congr (((he _).symm.trans hn).trans (he _)) ?_
  simpa only [fourthSafe,add_zero,q,cube4X,cube4Y,cube4Z,cube3X,cube3Y,
    AffineMap.coe_fst,AffineMap.coe_snd,AffineMap.comp_apply] using hm

end

end Tri.LayerPolicy

end PartSieveMeshMasks

section PartSieveMeshSamples

open MeasureTheory Set Filter BuchstabSwitching intervalIntegral
open scoped Topology Classical

namespace Tri.LayerPolicy

noncomputable section

theorem meshRound_measurable (N : ℕ) : Measurable (meshRound N) := by
  exact (measurable_of_countable (point N)).comp
    (Nat.measurable_floor.comp (measurable_id.mul measurable_const))

def meshThirdSample (N : ℕ) (a b c : ℝ) (e : MeshCube₃) : ℝ :=
  let r := roundCube₃ N e
  if r.2.2.1 < r.2.1 ∧ r.2.1 < r.1 then
    meshThirdDensity a b c r.2.2.2 r.1 r.2.1 r.2.2.1 else 0

def meshFourthSample (N : ℕ) (a b c : ℝ) (e : MeshCube₄) : ℝ :=
  let r := roundCube₄ N e
  if r.2.2.2.1 < r.2.2.1 ∧ r.2.2.1 < r.2.1 ∧ r.2.1 < r.1 then
    meshFourthDensity N a b c r.2.2.2.2 r.1 r.2.1 r.2.2.1 r.2.2.2.1 else 0

theorem meshThirdSample_measurable (N : ℕ) (a b c : ℝ) :
    Measurable (meshThirdSample N a b c) := by
  let x := fun e : MeshCube₃ => meshRound N e.1
  let y := fun e : MeshCube₃ => meshRound N e.2.1
  let z := fun e : MeshCube₃ => meshRound N e.2.2.1
  let L := fun e : MeshCube₃ => e.2.2.2
  have hx : Measurable x := (meshRound_measurable _).comp (by fun_prop)
  have hy : Measurable y := (meshRound_measurable _).comp (by fun_prop)
  have hz : Measurable z := (meshRound_measurable _).comp (by fun_prop)
  have hL : Measurable L := by unfold L; fun_prop
  change Measurable (fun e => if z e < y e ∧ y e < x e then
    meshThirdDensity a b c (L e) (x e) (y e) (z e) else 0)
  apply Measurable.ite ((measurableSet_lt hz hy).inter (measurableSet_lt hy hx)) _ measurable_const
  unfold meshThirdDensity
  exact Measurable.ite ((layerRect_measurableSet hL hx hy hz measurable_const
    measurable_const measurable_const).compl)
    ((thirdLevelKernel_measurable hL (hx.add hy) hz).div (hx.mul hy)) measurable_const

theorem meshFourthSample_measurable (N : ℕ) (a b c : ℝ) :
    Measurable (meshFourthSample N a b c) := by
  let x := fun e : MeshCube₄ => meshRound N e.1
  let y := fun e : MeshCube₄ => meshRound N e.2.1
  let z := fun e : MeshCube₄ => meshRound N e.2.2.1
  let w := fun e : MeshCube₄ => meshRound N e.2.2.2.1
  let L := fun e : MeshCube₄ => e.2.2.2.2
  have hx : Measurable x := (meshRound_measurable _).comp (by fun_prop)
  have hy : Measurable y := (meshRound_measurable _).comp (by fun_prop)
  have hz : Measurable z := (meshRound_measurable _).comp (by fun_prop)
  have hw : Measurable w := (meshRound_measurable _).comp (by fun_prop)
  have hL : Measurable L := by unfold L; fun_prop
  have hs : Measurable (fun e => x e+y e+3*z e+5/(N:ℝ)) := by fun_prop
  change Measurable (fun e => if w e < z e ∧ z e < y e ∧ y e < x e then
    meshFourthDensity N a b c (L e) (x e) (y e) (z e) (w e) else 0)
  apply Measurable.ite ((measurableSet_lt hw hz).inter ((measurableSet_lt hz hy).inter
    (measurableSet_lt hy hx))) _ measurable_const
  unfold meshFourthDensity
  exact Measurable.ite ((measurableSet_le hs (rectThird_measurable hx hy hz measurable_const
    measurable_const measurable_const)).inter
    (((layerRect_measurableSet hL hx hy hz measurable_const measurable_const measurable_const).compl).inter
      (fourthTest_measurableSet hL hx hy hz hw measurable_const measurable_const measurable_const)))
    ((fourthLevelKernel_measurable hL ((hx.add hy).add hz) hw).div ((hx.mul hy).mul hz)) measurable_const

theorem meshFourth_guard_iff {N : ℕ} {a b c L x y z : ℝ}
    (hL : 4/7 < L) (hD : L ≤ 5/8) (hfail : ¬LayerRect L x y z a b c) :
    x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c ↔
      (x+y+3*z ≤ L ∧
        (x+y+3*z+5/(N:ℝ) ≤ 4/7 ∨ LayerRect (x+y+3*z+5/(N:ℝ)) x y z a b c)) := by
  let C := x+y+3*z+5/(N:ℝ)
  have hz : x+y+3*z ≤ C := le_add_of_nonneg_right (by positivity)
  have h₃ : rectThird x y z a b c < L :=
    lt_of_not_ge (fun h => hfail ((rectThird_level_iff hL hD).mp h))
  constructor
  · intro h
    refine ⟨hz.trans (h.trans h₃.le),?_⟩
    by_cases hc : C ≤ 4/7
    · exact Or.inl hc
    · exact Or.inr ((rectThird_level_iff (lt_of_not_ge hc) (h.trans (h₃.le.trans hD))).mp h)
  · rintro ⟨_,hc|hc⟩
    · exact hc.trans (rectThird_spec x y z a b c).1.1
    · have hh : C ≤ 5/8 := by
        by_contra hn
        exact hfail (hc.lower (L:=C) (hD.trans (lt_of_not_ge hn).le))
      by_cases hv : C ≤ 4/7
      · exact hv.trans (rectThird_spec x y z a b c).1.1
      · exact (rectThird_level_iff (lt_of_not_ge hv) hh).mpr hc

theorem meshThirdSample_mask (N : ℕ) (a b c : ℝ) (e : MeshCube₃) :
    meshThirdSample N a b c e =
    let r := roundCube₃ N e
    if thirdLive a b c r then
      marginalSlope ((r.2.2.2-(r.1+r.2.1))/r.2.2.1-1)/r.2.2.1^3/(r.1*r.2.1)
    else 0 := by
  let r := roundCube₃ N e
  let x := r.1
  let y := r.2.1
  let z := r.2.2.1
  let L := r.2.2.2
  change (if z < y ∧ y < x then meshThirdDensity a b c L x y z else 0) =
    (if thirdLive a b c r then marginalSlope ((L-(x+y))/z-1)/z^3/(x*y) else 0)
  have he : thirdLive a b c r ↔ z < y ∧ y < x ∧ x+y+3*z ≤ L ∧ ¬LayerRect L x y z a b c := Iff.rfl
  by_cases h : thirdLive a b c r
  · rcases he.mp h with ⟨hzy,hyx,hL,hfail⟩
    simp [meshThirdDensity,thirdLevelKernel,h,hzy,hyx,hL,hfail]
  · rw [ite_eq_right h]
    by_cases ho : z < y ∧ y < x
    · rw [ite_eq_left ho]
      by_cases hf : LayerRect L x y z a b c
      · simp [meshThirdDensity,hf]
      · have hn : ¬x+y+3*z ≤ L := fun ht => h (he.mpr ⟨ho.1,ho.2,ht,hf⟩)
        simp [meshThirdDensity,thirdLevelKernel,hf,hn]
    · rw [ite_eq_right ho]

theorem meshFourthSample_mask (N : ℕ) (a b c : ℝ) (e : MeshCube₄)
    (hL : 4/7 < e.2.2.2.2) (hD : e.2.2.2.2 ≤ 5/8) :
    meshFourthSample N a b c e =
    let r := roundCube₄ N e
    if fourthLive a b c r ∧ fourthSafe (5/((N:ℕ):ℝ)) a b c r then
      fourthLevelKernel (r.1+r.2.1+r.2.2.1) r.2.2.2.1 r.2.2.2.2/(r.1*r.2.1*r.2.2.1)
    else 0 := by
  let r := roundCube₄ N e
  let x := r.1
  let y := r.2.1
  let z := r.2.2.1
  let w := r.2.2.2.1
  let L := r.2.2.2.2
  change (if w < z ∧ z < y ∧ y < x then meshFourthDensity N a b c L x y z w else 0) =
    (if fourthLive a b c r ∧ fourthSafe (5/(N:ℝ)) a b c r then
      fourthLevelKernel (x+y+z) w L/(x*y*z) else 0)
  have hL' : 4/7 < L := hL
  have hD' : L ≤ 5/8 := hD
  have hiff :
      (w < z ∧ z < y ∧ y < x) ∧
        (x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c ∧
          ¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c) ↔
      fourthLive a b c r ∧ fourthSafe (5/(N:ℝ)) a b c r := by
    change _ ↔ (w < z ∧ z < y ∧ y < x ∧ x+y+3*z ≤ L ∧
      ¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c) ∧
      (x+y+3*z+5/(N:ℝ) ≤ 4/7 ∨ LayerRect (x+y+3*z+5/(N:ℝ)) x y z a b c)
    by_cases hf : LayerRect L x y z a b c
    · simp [hf]
    · rw [meshFourth_guard_iff (N:=N) hL' hD' hf]
      tauto
  unfold meshFourthDensity
  by_cases ho : w < z ∧ z < y ∧ y < x
  · by_cases hf : x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c ∧
        ¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c
    · rw [ite_eq_left ho,ite_eq_left hf,ite_eq_left (hiff.mp ⟨ho,hf⟩)]
    · have hn : ¬ (fourthLive a b c r ∧ fourthSafe (5/(N:ℝ)) a b c r) :=
        fun h => hf (hiff.mpr h).2
      rw [ite_eq_left ho,ite_eq_right hf,ite_eq_right hn]
  · have hn : ¬ (fourthLive a b c r ∧ fourthSafe (5/(N:ℝ)) a b c r) :=
      fun h => ho (hiff.mpr h).1
    rw [ite_eq_right ho,ite_eq_right hn]

end

end Tri.LayerPolicy

end PartSieveMeshSamples

section PartSieveMeshKernelLimit

open MeasureTheory Set Filter BuchstabSwitching
open scoped Topology Classical

namespace Tri.LayerPolicy

noncomputable section

def continuousThirdRaw (e : MeshCube₃) : ℝ :=
  marginalSlope ((e.2.2.2-(e.1+e.2.1))/e.2.2.1-1)/e.2.2.1^3/(e.1*e.2.1)

def continuousFourthRaw (e : MeshCube₄) : ℝ :=
  fourthLevelKernel (e.1+e.2.1+e.2.2.1) e.2.2.2.1 e.2.2.2.2/(e.1*e.2.1*e.2.2.1)

private theorem buchstabf_continuous_two : Continuous (buchstabf 2) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : 0 < s
  · exact (buchstabf_continuousOn 2).continuousAt (Ioi_mem_nhds hs)
  · have hlt : s < 2 := (le_of_not_gt hs).trans_lt (by norm_num)
    have he : buchstabf 2 =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact buchstabf_le_two 2 ht.le
    exact continuousAt_const.congr he.symm

theorem continuousThirdRaw_at {e : MeshCube₃}
    (hx : 0 < e.1) (hy : 0 < e.2.1) (hz : 0 < e.2.2.1)
    (hcut : e.1+e.2.1+3*e.2.2.1 ≤ e.2.2.2) :
    ContinuousAt continuousThirdRaw e := by
  let t : MeshCube₃ → ℝ := fun a => (a.2.2.2-(a.1+a.2.1))/a.2.2.1-1
  have hz' := hz.ne'
  have ht : ContinuousAt t e := by unfold t; fun_prop
  have ht' : 1 < t e := by
    have hh := (le_div_iff₀ hz).mpr (show 3*e.2.2.1 ≤ e.2.2.2-(e.1+e.2.1) by linarith)
    dsimp [t]
    linarith
  have h := ((marginalSlope_continuous).continuousAt (Ioi_mem_nhds ht')).comp ht
  change ContinuousAt (fun a => marginalSlope (t a)/a.2.2.1^3/(a.1*a.2.1)) e
  exact (h.div (by fun_prop) (pow_ne_zero _ hz.ne')).div
    (by fun_prop) (mul_ne_zero hx.ne' hy.ne')

set_option maxHeartbeats 1000000 in
theorem continuousFourthRaw_at {e : MeshCube₄}
    (hx : 0 < e.1) (hy : 0 < e.2.1) (hz : 0 < e.2.2.1) (hw : 0 < e.2.2.2.1)
    (hcut : e.1+e.2.1+3*e.2.2.1 ≤ e.2.2.2.2) (hwz : e.2.2.2.1 ≤ e.2.2.1) :
    ContinuousAt continuousFourthRaw e := by
  let t : MeshCube₄ → ℝ := fun a => (a.2.2.2.2-(a.1+a.2.1+a.2.2.1))/a.2.2.2.1-1
  have hw' := hw.ne'
  have ht : ContinuousAt t e := by unfold t; fun_prop
  have ht' : 0 < t e := by
    have hh := (le_div_iff₀ hw).mpr
      (show 2*e.2.2.2.1 ≤ e.2.2.2.2-(e.1+e.2.1+e.2.2.1) by linarith)
    dsimp [t]
    linarith
  have hF := ((buchstabF_continuousOn 2).continuousAt (Ioi_mem_nhds ht')).comp ht
  have ht₁ : ContinuousAt (fun a => t a-1) e := ht.sub continuousAt_const
  have hf : ContinuousAt (fun a => buchstabf 2 (t a-1)) e :=
    buchstabf_continuous_two.continuousAt.comp ht₁
  have hden : ContinuousAt (fun a : MeshCube₄ => t a*a.2.2.2.1^3) e :=
    ht.mul (by fun_prop)
  change ContinuousAt (fun a => (buchstabF 2 (t a)-buchstabf 2 (t a-1))/
    (t a*a.2.2.2.1^3)/(a.1*a.2.1*a.2.2.1)) e
  exact (((hF.sub hf).div hden (mul_ne_zero ht'.ne' (pow_ne_zero _ hw.ne'))).div
    (by fun_prop) (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hz.ne'))

theorem cube3_strictOrders_ae (cut : ℝ) :
    ∀ᵐ e ∂meshMeasure₃ cut, e.2.2.1 ≠ e.2.1 ∧ e.2.1 ≠ e.1 := by
  have hyz := (meshMeasure₃_ac cut).ae_le
    (affine_ne_zero_ae (μ:=volume) (cube3Z-cube3Y) ⟨(0,0,1,0),by change (1:ℝ)-0≠0; norm_num⟩)
  have hxy := (meshMeasure₃_ac cut).ae_le
    (affine_ne_zero_ae (μ:=volume) (cube3Y-cube3X) ⟨(0,1,0,0),by change (1:ℝ)-0≠0; norm_num⟩)
  filter_upwards [hyz,hxy] with e h₁ h₂
  exact ⟨sub_ne_zero.mp h₁,sub_ne_zero.mp h₂⟩

theorem cube4_strictOrders_ae (cut : ℝ) :
    ∀ᵐ e ∂meshMeasure₄ cut,
      e.2.2.2.1 ≠ e.2.2.1 ∧ e.2.2.1 ≠ e.2.1 ∧ e.2.1 ≠ e.1 := by
  have hwz := (meshMeasure₄_ac cut).ae_le
    (affine_ne_zero_ae (μ:=volume) (cube4W-cube4Z) ⟨(0,0,0,1,0),by change (1:ℝ)-0≠0; norm_num⟩)
  have hyz := (meshMeasure₄_ac cut).ae_le
    (affine_ne_zero_ae (μ:=volume) (cube4Z-cube4Y) ⟨(0,0,1,0,0),by change (1:ℝ)-0≠0; norm_num⟩)
  have hxy := (meshMeasure₄_ac cut).ae_le
    (affine_ne_zero_ae (μ:=volume) (cube4Y-cube4X) ⟨(0,1,0,0,0),by change (1:ℝ)-0≠0; norm_num⟩)
  filter_upwards [hwz,hyz,hxy] with e h₁ h₂ h₃
  exact ⟨sub_ne_zero.mp h₁,sub_ne_zero.mp h₂,sub_ne_zero.mp h₃⟩

theorem cube4_level_ae (cut : ℝ) :
    ∀ᵐ e ∂meshMeasure₄ cut, 4/7 < e.2.2.2.2 ∧ e.2.2.2.2 ≤ 5/8 := by
  have hn := (meshMeasure₄_ac cut).ae_le (affine_ne_zero_ae (μ:=volume)
    (cube4L-AffineMap.const ℝ MeshCube₄ (4/7))
    ⟨(0,0,0,0,0),by change (0:ℝ)-4/7≠0; norm_num⟩)
  filter_upwards [meshMeasure₄_ae cut,hn] with e he hne
  exact ⟨lt_of_le_of_ne he.2.2.2.2.1 (sub_ne_zero.mp hne).symm,he.2.2.2.2.2⟩

theorem meshThirdSample_pointwise {cut : ℝ} (hcut : 0 < cut) (a b c : ℝ) :
    ∀ᵐ e ∂meshMeasure₃ cut, Tendsto (fun n : ℕ => meshThirdSample (3000*n) a b c e) atTop
      (𝓝 (continuousThirdDensity a b c e.2.2.2 e.1 e.2.1 e.2.2.1)) := by
  filter_upwards [meshMeasure₃_ae cut,cube3_strictOrders_ae cut,roundCube₃_ae hcut.le,
    thirdLive_stable hcut.le a b c] with e he hne hlim hmask
  have hcont : continuousThirdDensity a b c e.2.2.2 e.1 e.2.1 e.2.2.1 =
      if thirdLive a b c e then continuousThirdRaw e else 0 := by
    have hzy : e.2.2.1 < e.2.1 ↔ e.2.2.1 ≤ e.2.1 :=
      lt_iff_le_and_ne.trans (by simp [hne.1])
    have hyx : e.2.1 < e.1 ↔ e.2.1 ≤ e.1 :=
      lt_iff_le_and_ne.trans (by simp [hne.2])
    have heq : thirdLive a b c e ↔ e.2.2.1 ≤ e.2.1 ∧ e.2.1 ≤ e.1 ∧
        (e.1+e.2.1+3*e.2.2.1 ≤ e.2.2.2) ∧ ¬LayerRect e.2.2.2 e.1 e.2.1 e.2.2.1 a b c := by
      simp only [thirdLive,hzy,hyx]
    by_cases h : thirdLive a b c e
    · obtain ⟨h1,h2,h3,h4⟩ := heq.mp h
      simp [continuousThirdDensity,thirdLevelKernel,continuousThirdRaw,h,h1,h2,h3,h4]
    · rw [ite_eq_right h]
      unfold continuousThirdDensity
      split_ifs with hh
      · by_cases h3 : e.1+e.2.1+3*e.2.2.1 ≤ e.2.2.2
        · exact False.elim (h (heq.mpr ⟨hh.1,hh.2.1,h3,hh.2.2⟩))
        · simp [thirdLevelKernel,h3]
      · rfl
  rw [hcont]
  by_cases hP : thirdLive a b c e
  · rw [ite_eq_left hP]
    have hD := continuousThirdRaw_at (hcut.trans_le he.1.1)
      (hcut.trans_le he.2.1.1) (hcut.trans_le he.2.2.1.1) hP.2.2.1
    apply (hD.tendsto.comp hlim).congr'
    filter_upwards [hmask] with n hn
    rw [meshThirdSample_mask]
    rw [ite_eq_left (hn.mpr hP)]
    rfl
  · rw [ite_eq_right hP]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [hmask] with n hn
    rw [meshThirdSample_mask]
    exact (ite_eq_right (fun hp => hP (hn.mp hp))).symm

theorem meshFourthSample_pointwise {cut : ℝ} (hcut : 0 < cut) (a b c : ℝ) :
    ∀ᵐ e ∂meshMeasure₄ cut, Tendsto (fun n : ℕ => meshFourthSample (3000*n) a b c e) atTop
      (𝓝 (continuousFourthDensity a b c e.2.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2.1)) := by
  filter_upwards [meshMeasure₄_ae cut,cube4_strictOrders_ae cut,cube4_level_ae cut,
    roundCube₄_ae hcut.le,fourthLive_stable hcut.le a b c] with e he hne hL hlim hmask
  have hcont : continuousFourthDensity a b c e.2.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2.1 =
      if fourthLive a b c e ∧ fourthSafe 0 a b c e then continuousFourthRaw e else 0 := by
    have hwz : e.2.2.2.1 < e.2.2.1 ↔ e.2.2.2.1 ≤ e.2.2.1 :=
      lt_iff_le_and_ne.trans (by simp [hne.1])
    have hzy : e.2.2.1 < e.2.1 ↔ e.2.2.1 ≤ e.2.1 :=
      lt_iff_le_and_ne.trans (by simp [hne.2.1])
    have hyx : e.2.1 < e.1 ↔ e.2.1 ≤ e.1 :=
      lt_iff_le_and_ne.trans (by simp [hne.2.2])
    unfold continuousFourthDensity fourthLive fourthSafe continuousFourthRaw
    simp only [add_zero,hwz,hzy,hyx]
    split_ifs <;> simp_all
  rw [hcont]
  by_cases hP : fourthLive a b c e ∧ fourthSafe 0 a b c e
  · rw [ite_eq_left hP]
    have hD := continuousFourthRaw_at (hcut.trans_le he.1.1)
      (hcut.trans_le he.2.1.1) (hcut.trans_le he.2.2.1.1) (hcut.trans_le he.2.2.2.1.1)
      hP.1.2.2.2.1 hP.1.1.le
    apply (hD.tendsto.comp hlim).congr'
    filter_upwards [hmask] with n hn
    rw [meshFourthSample_mask _ _ _ _ _ hL.1 hL.2]
    rw [ite_eq_left (hn.mpr hP)]
    rfl
  · rw [ite_eq_right hP]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [hmask] with n hn
    rw [meshFourthSample_mask _ _ _ _ _ hL.1 hL.2]
    exact (ite_eq_right (fun hp => hP (hn.mp hp))).symm

end

end Tri.LayerPolicy

end PartSieveMeshKernelLimit
