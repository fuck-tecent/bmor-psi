import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf042.CriticalValue

noncomputable section
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
namespace TF52
variable {N : ℕ} {p : ℝ} {t : ℕ → ℝ} {f : ℕ → Profile N} {g h : Profile N}

private theorem diagonal (hn : 1 ≤ N) (hp : 1 < p)
    (hf : ∀ i, Champion p (t i) (f i)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      (∀ i, (zeroParameters N p (2*p) (a i)).IsAdmissible) ∧
      (∀ i, nearTranslationIntegral (a i) (f i) < nearTranslationIntegral 0 (f i)+1) ∧
      (∀ i, criticalForm (f i) - 1/((i:ℝ)+1) <
        (pairEnergy (rieszKernel N (a i)) (f i) (f i)-1)/a i) := by
  have hint (i : ℕ) : ∃ a : ℝ, 0 < a ∧ a < 1/((i:ℝ)+1) ∧
      (zeroParameters N p (2*p) a).IsAdmissible ∧
      nearTranslationIntegral a (f i) < nearTranslationIntegral 0 (f i)+1 ∧
      criticalForm (f i) - 1/((i:ℝ)+1) <
        (pairEnergy (rieszKernel N a) (f i) (f i)-1)/a := by
    have he : 0 < 1/((i:ℝ)+1) := by positivity
    have hc : DensityClass N (2/p) (f i) :=
      ⟨(hf i).nn,(hf i).lm,(hf i).l2,(hf i).mass,(hf i).unit⟩
    have hnear := finite_near_tendsto hn (hf i).l2 (hf i).near
    have henergy := full_class_pairEnergy_first_order_tendsto hn hp hc (hf i).near
    have hw : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < alphaZeroWindow N p :=
      (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
    have hs : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1/((i:ℝ)+1) :=
      (gt_mem_nhds he).filter_mono nhdsWithin_le_nhds
    have hap : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
    obtain ⟨a,ha,hw',hs',hn',he'⟩ := (hap.and (hw.and (hs.and
      ((hnear.eventually_lt_const (lt_add_one _)).and
      (henergy.eventually_const_lt (sub_lt_self _ he)))))).exists
    exact ⟨a,ha,hs',zeroParameters_isAdmissible hn hp le_rfl ha hw'.le,hn',he'⟩
  choose a hpos hsmall hpar hn' he' using hint
  exact ⟨a,squeeze_zero (fun i => (hpos i).le) (fun i => (hsmall i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat,hpar,hn',he'⟩

private theorem nearBound (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (hf : ∀ i, Champion p (t i) (f i)) {v : ℝ}
    (hv : Tendsto (fun i=>criticalForm (f i)) atTop (𝓝 v)) :
    ∃ C : ℝ, ∀ᶠ i in atTop, nearTranslationIntegral 0 (f i) ≤ C := by
  have hn1 : 1 ≤ N := by omega
  have hs := sphereCoefficient_pos hn1
  refine ⟨(firstCoefficient N+tailBound N p 1/sphereCoefficient N-(v-1))*
    (2*sphereCoefficient N),?_⟩
  filter_upwards [hv.eventually_const_lt (sub_lt_self _ zero_lt_one)] with i hi
  have hfar := (le_abs_self _).trans (farBound_upper hn hp hu (hf i).lm (hf i).mass
    (alphaZeroWindow_pos hn1 hp).le)
  rw [criticalForm,(hf i).unit,mul_one] at hi
  apply (div_le_iff₀ (mul_pos two_pos hs)).mp
  linarith only [hi,div_le_div_of_nonneg_right hfar hs.le]


theorem extractCritical (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (hf : ∀ i, Champion p (t i) (f i)) {v : ℝ}
    (hv : Tendsto (fun i=>criticalForm (f i)) atTop (𝓝 v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Profile N, Partial p (f ∘ φ) g ∧ v ≤ criticalForm g := by
  have hn1 : 1 ≤ N := by omega
  have hc (i : ℕ) : DensityClass N (2/p) (f i) :=
    ⟨(hf i).nn,(hf i).lm,(hf i).l2,(hf i).mass,(hf i).unit⟩
  have hr (i : ℕ) := centered_to_radial hn1 (hf i).center (hf i).nn
  obtain ⟨a,ta,ha,hnear,he⟩ := diagonal hn1 hp hf
  obtain ⟨C,hc'⟩ := nearBound hn hp hu hf hv
  have hb : ∀ᶠ i in atTop, nearTranslationIntegral (a i) (f i) ≤ C+1 := by
    filter_upwards [hc'] with i hi
    exact (hnear i).le.trans (add_le_add_left hi _)
  obtain ⟨φ,g,hφ,hg⟩ := compact_extraction hn hp ta (fun i=>(ha i).alpha_pos)
    (fun i=>(ha i).alpha_lt_N) hc hr hb
  refine ⟨φ,hφ,g,hg,?_⟩
  by_contra! h
  obtain ⟨r,hrg,hrv⟩ := exists_between h
  have hl := (hv.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).comp hφ.tendsto_atTop
  rw [sub_zero] at hl
  have hu' := unit_class_first_order_eventual_upper (f:=f ∘ φ) hn1 hp (ta.comp hφ.tendsto_atTop)
    (fun i=>ha (φ i)) (fun i=>hc (φ i)) hg.l2 hg.unit hg.nn hg.near hg.sq
    (r-criticalForm g) (sub_pos.mpr hrg)
  obtain ⟨i,lo,hi⟩ := ((hl.eventually_const_lt hrv).and hu').exists
  simp only [Function.comp_apply] at lo hi
  linarith only [lo,hi,he (φ i)]

end TF52
