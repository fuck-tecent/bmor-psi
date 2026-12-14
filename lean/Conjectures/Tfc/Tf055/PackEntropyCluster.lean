import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf055.PackTwoSided
import Conjectures.Tfc.Tf055.PackEntropyChart
import Conjectures.Tfc.Tf051.Fourier

-- Conjectures.Tfc.Tf055.CompactDiag
section UnitConjecturesTfcTf055CompactDiag
-- Adapted from the diagonal extraction for TF052.

noncomputable section
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
namespace TF55
variable {N : ℕ} {p : ℝ} {t : ℝ} {f : ℕ → Profile N} {g h : Profile N}

private theorem diagonal (hn : 1 ≤ N) (hp : 1 < p)
    (hf : ∀ i, Champion p t (f i)) :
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
    (hf : ∀ i, Champion p t (f i)) {v : ℝ}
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


theorem extractFixedCritical (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (hf : ∀ i, Champion p t (f i)) {v : ℝ}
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

end TF55
end
end UnitConjecturesTfcTf055CompactDiag

-- Conjectures.Tfc.Tf055.Compact
section UnitConjecturesTfcTf055Compact
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f : ℕ → Profile N} {g : Profile N}

theorem compact (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : ∀ i, Champion p t (f i)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ u : Profile N, Champion p t u ∧
      Tendsto (fun i => massL2 (f (j i)-u)) atTop (𝓝 0) := by
  obtain ⟨L,_,φ,hφ,hL⟩ := isCompact_Icc.tendsto_subseq (x:=fun i => criticalForm (f i))
    (championBox hn hp hu ht hf)
  obtain ⟨ψ,hψ,u,hu',he⟩ := extractFixedCritical (f:=f ∘ φ) hn hp hu (fun i=>hf (φ i)) hL
  have hc := championPass hn hp hu ht (fun i=>hf (φ (ψ i))) hu' (hL.comp hψ.tendsto_atTop) he
  exact ⟨φ ∘ ψ,hφ.comp hψ,u,hc,hu'.sq⟩

end TF55
end UnitConjecturesTfcTf055Compact

-- Conjectures.Tfc.Tf055.Flat
section UnitConjecturesTfcTf055Flat
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f : ℕ → Profile N} {g : Profile N}

def Cluster (p t : ℝ) (u : Profile N) : Prop :=
    Champion p t u ∧ ∃ v : ℕ → Profile N, (∀ i, Champion p t (v i)) ∧
      (∀ i, ¬ v i =ᵐ[volume] u) ∧ Tendsto (fun i=>massL2 (v i-u)) atTop (𝓝 0)

-- A convergent sequence of cluster points still has a cluster point as its limit.
theorem clusterLimit (hf : ∀ i, Cluster p t (f i)) (hg : Champion p t g)
    (hl : Tendsto (fun i=>massL2 (f i-g)) atTop (𝓝 0)) : Cluster p t g := by
  refine ⟨hg,?_⟩
  by_cases h : ∃ i, f i =ᵐ[volume] g
  · obtain ⟨i,hi⟩ := h
    obtain ⟨v,hv,hd,ht⟩ := (hf i).2
    refine ⟨v,hv,fun j he=>hd j (he.trans hi.symm),ht.congr fun j=>?_⟩
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    simp only [Pi.sub_apply,hx]
  exact ⟨f,fun i=>(hf i).1,fun i hi=>h ⟨i,hi⟩,hl⟩

-- At fixed t, J is constant on the champions. Maximizing the critical form
-- there is equivalent to maximizing entropy.
theorem maxCluster (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    {u : Profile N} (hf : Cluster p t u) :
    ∃ f : Profile N, Cluster p t f ∧ ∀ g : Profile N, Cluster p t g → entropy g ≤ entropy f := by
  let S := {z : ℝ | ∃ w : Profile N, Cluster p t w ∧ criticalForm w = z}
  have hne : S.Nonempty := ⟨_,u,hf,rfl⟩
  have hb : BddAbove S := by
    refine ⟨firstCoefficient N + tailBound N p 1/sphereCoefficient N,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (championBox (f:=fun _=>w) hn hp hu ht (fun _=>hw.1) 0).2
  obtain ⟨a,_,hl,ha⟩ := exists_seq_tendsto_sSup hne hb
  choose v hv he using ha
  have hc (i) := (hv i).1
  have hv' : Tendsto (fun i=>criticalForm (v i)) atTop (𝓝 (sSup S)) :=
    hl.congr fun i=>(he i).symm
  obtain ⟨φ,hφ,w,hw,hw'⟩ := extractFixedCritical hn hp hu hc hv'
  have hc' := championPass hn hp hu ht (fun i=>hc (φ i)) hw (hv'.comp hφ.tendsto_atTop) hw'
  refine ⟨w,clusterLimit (f:=v ∘ φ) (fun i=>hv (φ i)) hc' hw.sq,?_⟩
  intro g hg
  have hbound := (le_csSup hb (show criticalForm g ∈ S from ⟨g,hg,rfl⟩)).trans hw'
  have hwin := hg.1.le hp hc'
  unfold J at hwin
  apply le_of_mul_le_mul_left _ ht
  linarith only [hbound,hwin]

theorem noFlat (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (step : ∀ f : Profile N, Cluster p t f → ∃ g : Profile N, Cluster p t g ∧ entropy f < entropy g)
    {f : Profile N} (hf : Cluster p t f) : False := by
  obtain ⟨w,hw,hmax⟩ := maxCluster hn hp hu ht hf
  obtain ⟨g,hg,he⟩ := step w hw
  exact he.not_ge (hmax g hg)
end TF55
end UnitConjecturesTfcTf055Flat

-- Conjectures.Tfc.Tf055.Branch
section UnitConjecturesTfcTf055Branch
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f g h R : Profile N}

def Branch (p t : ℝ) (f : Profile N) (F : ℝ → Profile N) : Prop :=
  F 0 =ᵐ[volume] f ∧ ∀ᶠ s in 𝓝 (0 : ℝ), Champion p t (F s) ∧
    entropy (F s) = entropy f + s ∧
    Tendsto (fun r => massL2 (F r - F s)) (𝓝 s) (𝓝 0)

theorem entropy_same (he : g =ᵐ[volume] f) : entropy g = entropy f := by
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem along_branch {F : ℝ → Profile N} (hb : Branch p t f F) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Champion p t (F s) ∧ entropy (F s) = entropy f + s ∧
      ∃ v : ℕ → Profile N, (∀ i, Champion p t (v i)) ∧
        (∀ i, ¬ v i =ᵐ[volume] F s) ∧ Tendsto (fun i=>massL2 (v i-F s)) atTop (𝓝 0) := by
  filter_upwards [hb.2,hb.2.eventually_nhds] with s hs hh
  refine ⟨hs.1,hs.2.1,?_⟩
  obtain ⟨u,_,hu,hlim⟩ := exists_seq_strictAnti_tendsto s
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hlim.eventually hh)
  refine ⟨fun i => F (u (i+j)),fun i => (hj (i+j) (Nat.le_add_left _ _)).1,
    fun i he => ?_,(hs.2.2.comp hlim).comp (tendsto_add_atTop_nat j)⟩
  have heq := entropy_same he
  change entropy (F (u (i+j))) = _ at heq
  rw [(hj (i+j) (Nat.le_add_left _ _)).2.1,hs.2.1] at heq
  exact (hu (i+j)).ne (add_left_cancel heq).symm

theorem branch_step {F : ℝ → Profile N} (hb : Branch p t f F) :
    ∃ g : Profile N, Cluster p t g ∧ entropy f < entropy g := by
  obtain ⟨s,⟨hs,he,hv⟩,hp⟩ := ((along_branch hb).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  exact ⟨F s,⟨hs,hv⟩,he ▸ lt_add_of_pos_right _ hp⟩

theorem isolated_no_cluster (ht : 0 < t) (hi : ChartUnique p t f)
    (hc : Cluster p t f) : False := by
  obtain ⟨e,d,he,hd,h⟩ := hi
  obtain ⟨hf,v,hv,hne,hl⟩ := hc
  obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds he)).exists
  exact hne i (h t ht (by simpa using hd) (v i) f (hv i) hf hi (by simpa [massL2] using he))

theorem from_cases55 (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (alt : ∀ g : Profile N, Champion p t g → ChartUnique p t g ∨ ∃ F, Branch p t g F)
    (hf : Champion p t f) : ChartUnique p t f := by
  have step (g : Profile N) (hg : Cluster p t g) :
      ∃ u : Profile N, Cluster p t u ∧ entropy g < entropy u := by
    rcases alt g hg.1 with hi|⟨F,hb⟩
    · exact (isolated_no_cluster ht hi hg).elim
    exact branch_step hb
  rcases alt f hf with hi|⟨F,hb⟩
  · exact hi
  obtain ⟨g,hg,_⟩ := branch_step hb
  exact (noFlat hn hp hu ht step hg).elim

end TF55
end
end UnitConjecturesTfcTf055Branch

-- Conjectures.Tfc.Tf055.Bridge
section UnitConjecturesTfcTf055Bridge
-- The forward Fourier conversion adapts Conjectures.Tfc.Tf051 (Goldbach Proofs).
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
noncomputable section
namespace TF55.FourierSide

def spectral {N : ℕ} (f : Profile N) :=
  Integrable (fun ξ => Real.log ‖ξ‖ * ‖Dot051Fourier.U N f ξ‖^2) volume

def Q {N : ℕ} (f : Profile N) :=
  ∫ ξ, -Real.log ‖ξ‖ * ‖Dot051Fourier.U N f ξ‖^2

def K {N : ℕ} (t : ℝ) (f : Profile N) := Q f - t*entropy f

def global {N : ℕ} (p t : ℝ) (f : Profile N) : Prop :=
  M (2/p) f ∧ centered f ∧ (spectral f ∧ Proper t f) ∧
    ∀ g : Profile N, M (2/p) g → spectral g ∧ Proper t g → K t g ≤ K t f

variable {N : ℕ} {p t : ℝ} {f : Profile N}

private theorem classOfM (h : M (2/p) f) (hp : 1 < p) : DensityClass N (2/p) f := by
  obtain ⟨hm,hn,ha,hb⟩ := h
  have hA : Integrable (fun x => |f x|^(2/p)) volume := by
    by_contra hnot
    rw [integral_undef hnot] at ha
    exact zero_ne_one ha
  have hB : Integrable (fun x => |f x|^2) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hb
    exact zero_ne_one hb
  have hq := div_pos two_pos (zero_lt_one.trans hp)
  refine ⟨hn,?_,?_,ha,hb⟩
  · apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hq.le,Real.norm_eq_abs] using hA
  · apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    simpa only [sq_abs] using hB

private theorem frozen (h : Champion p t f) (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    : global p t f ∧ K t f = J t f := by
  have hc : DensityClass N (2/p) f := ⟨h.nn,h.lm,h.l2,h.mass,h.unit⟩
  obtain ⟨h₁,h₂⟩ := Dot051Fourier.Fourier_bridge hN hp hp2 hc
  have he : K t f = J t f := by rw [K,Q,J,h₂ h.near]
  refine ⟨⟨⟨h.l2.aemeasurable,h.nn,h.mass,h.unit⟩,h.center,
    ⟨h₁.mp h.near,h.proper⟩,?_⟩,he⟩
  rintro g hg ⟨hs,hp'⟩
  have hcls := classOfM hg hp
  obtain ⟨h₃,h₄⟩ := Dot051Fourier.Fourier_bridge hN hp hp2 hcls
  have hb : Base p g := ⟨hcls.nonnegative,hcls.memLp_m,hcls.memLp_two,hcls.moment_two,h₃.mpr hs⟩
  have hw := h.win g (hb.raw hp) hp'
  rw [hb.objective_unit hcls.moment_m] at hw
  rw [he,K,Q,← h₄ hb.near]
  exact hw

-- An existing champion compares against every raw trial. A frozen maximizer
-- dominates this champion, so the same comparison holds for the maximizer.
theorem championOfGlobal (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (ht : 0 ≤ t)
    (h : global p t f) : Champion p t f := by
  obtain ⟨hm,hc,⟨hs,hpr⟩,hmax⟩ := h
  have hd := classOfM hm hp
  obtain ⟨heq,hform⟩ := Dot051Fourier.Fourier_bridge hN hp hp2 hd
  have hn := heq.mpr hs
  have hK : K t f = J t f := by rw [K,Q,J,hform hn]
  obtain ⟨u,hu⟩ := champion_exists hN hp hp2 ht
  obtain ⟨hgu,hKu⟩ := frozen hu hN hp hp2
  have hle := hmax u hgu.1 hgu.2.2.1
  rw [hK,hKu] at hle
  exact ⟨⟨hd.nonnegative,hd.memLp_m,hd.memLp_two,hd.moment_two,hn⟩,hd.moment_m,hpr,hc,
    fun v hv hv' => (hu.win v hv hv').trans hle⟩

end TF55.FourierSide

open Filter Topology
namespace TF55

def Isolation : Prop :=
  ∀ {N : ℕ} {p t₀ : ℝ} {f : Profile N}, 2 ≤ N → 1 < p → p < 2 → 0 < t₀ →
    Champion p t₀ f → ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ ∀ t : ℝ, 0 < t → |t-t₀|<d →
      ∀ g h : Profile N, Champion p t g → Champion p t h → massL2 (g-f) < e →
        massL2 (h-f) < e → g =ᵐ[volume] h

private theorem countChampions (his : Isolation)
    {N : ℕ} {p t : ℝ} (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) :
    ∃ (n : ℕ) (v : Fin n → Profile N), ∀ f, Champion p t f → ∃ i, f =ᵐ[volume] v i := by
  classical
  let S : Set (Lp ℝ 2 (volume : Measure (Space N))) :=
    {u | ∃ f : Profile N, Champion p t f ∧ f =ᵐ[volume] u}
  have hS : S.Finite := by
    by_contra h
    let e := Set.Infinite.natEmbedding S h
    choose f hf eq using fun i => (e i).property
    obtain ⟨j,hj,u,hU,hl⟩ := compact hn hp hu ht hf
    obtain ⟨b,d,hb,hd,hiso⟩ := his hn hp hu ht hU
    obtain ⟨i,hi⟩ := eventually_atTop.1 (hl.eventually_lt_const hb)
    have he := hiso t ht (by simpa using hd) _ _ (hf (j i)) (hf (j (i+1)))
      (hi i le_rfl) (hi (i+1) (by omega))
    have hh : e (j i) = e (j (i+1)) :=
      Subtype.ext (Lp.ext ((eq _).symm.trans (he.trans (eq _))))
    exact Nat.ne_of_lt (Nat.lt_succ_self i) (hj.injective (e.injective hh))
  let _ := hS.fintype
  let a := Fintype.equivFin S
  refine ⟨_,fun i => (a.symm i).val,?_⟩
  intro f hf
  let b : S := ⟨hf.l2.toLp f, f, hf, hf.l2.coeFn_toLp.symm⟩
  refine ⟨a b,?_⟩
  simp only [a.symm_apply_apply]
  exact hf.l2.coeFn_toLp.symm

private theorem massSmall {N : ℕ} {f : Profile N} {b e : ℝ} (hf : MemLp f 2 volume)
    (hb : 0 ≤ b) (hl : b + (eLpNorm f 2 volume).toReal < Real.sqrt e) :
    massL2 f < e := by
  have h : ‖hf.toLp f‖ < Real.sqrt e := by
    rw [Lp.norm_toLp]
    exact lt_of_le_of_lt (le_add_of_nonneg_left hb) hl
  have eq : massL2 f = ‖hf.toLp f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,sq_abs,sq]
  rw [eq]
  exact (Real.lt_sqrt (norm_nonneg _)).mp h

open FourierSide in
theorem bridge (isolate :
  ∀ {N : ℕ} {p t₀ : ℝ} {f : Profile N}, 2 ≤ N → 1 < p → p < 2 → 0 < t₀ →
    Champion p t₀ f → ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ ∀ t : ℝ, 0 < t → |t-t₀|<d →
      ∀ g h : Profile N, Champion p t g → Champion p t h → massL2 (g-f) < e →
        massL2 (h-f) < e → g =ᵐ[volume] h) :
    (by
    classical
    exact
    ∀ (N : ℕ) (m : ℝ), 2 ≤ N → 1 < m → m < 2 → let X := EuclideanSpace ℝ (Fin N);
    let M := fun (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      (∫ x : X, |f x|^m)=1 ∧ (∫ x : X, |f x|^2)=1;
    let U := fun (f : X → ℝ) (ξ : X) =>
      let g := fun x : X => ((f x : ℝ) : ℂ);
      if h : MeasureTheory.MemLp g 2 MeasureTheory.volume then
        ((2*Real.pi)^(-(N : ℝ)/2) : ℝ) •
          ((MeasureTheory.Lp.fourierTransformₗᵢ X ℂ (h.toLp g)) ((2*Real.pi)⁻¹ • ξ)) else 0;
    let proper := fun (t : ℝ) (f : X → ℝ) =>
      MeasureTheory.Integrable (fun ξ => Real.log ‖ξ‖ * ‖U f ξ‖^2) MeasureTheory.volume ∧
      (t≠0 → MeasureTheory.Integrable (fun x => (f x)^2*Real.log (f x)) MeasureTheory.volume);
    let K := fun (t : ℝ) (f : X → ℝ) => (∫ ξ : X, -Real.log ‖ξ‖ * ‖U f ξ‖^2)
      - t*(∫ x : X, (f x)^2*Real.log (f x));
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let global := fun (t : ℝ) (f : X → ℝ) => M f ∧ centered f ∧ proper t f ∧
      (∀ g, M g → proper t g → K t g ≤ K t f);
    let dist' := fun (f g : X → ℝ) => (MeasureTheory.eLpNorm (fun x => f x-g x) (ENNReal.ofReal m) MeasureTheory.volume).toReal +
      (MeasureTheory.eLpNorm (fun x => f x-g x) 2 MeasureTheory.volume).toReal;
    ∀ t₀ : ℝ, 0 < t₀ →
    (∃ (n : ℕ) (v : Fin n → X → ℝ), ∀ f, global t₀ f → ∃ i, f =ᵐ[MeasureTheory.volume] v i) ∧
    (∀ f, global t₀ f → ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ ∀ t : ℝ, 0 < t → |t-t₀| < d →
      ∀ g h, global t g → global t h → dist' g f < e → dist' h f < e → g =ᵐ[MeasureTheory.volume] h)) := by
  intro N m hn hm hm2
  let p := 2/m
  have hm0 := zero_lt_one.trans hm
  have hp : 1 < p := (lt_div_iff₀ hm0).mpr (by linarith)
  have hu : p < 2 := (div_lt_iff₀ hm0).mpr (by linarith)
  have hm' : 2/p = m := by unfold p; field_simp
  rw [← hm']
  intro X M U proper K centered global dist' t₀ ht
  constructor
  · obtain ⟨n,v,hv⟩ := countChampions isolate hn hp hu ht
    exact ⟨n,v,fun f hf => hv f (championOfGlobal hn hp hu ht.le hf)⟩
  intro f hf
  have hfc := championOfGlobal hn hp hu ht.le hf
  obtain ⟨e,d,he,hd,hu'⟩ := isolate hn hp hu ht hfc
  refine ⟨Real.sqrt e,d,Real.sqrt_pos.mpr he,hd,?_⟩
  intro t ht' hd' g h hg hh eg eh
  have hgc := championOfGlobal hn hp hu ht'.le hg
  have hhc := championOfGlobal hn hp hu ht'.le hh
  exact hu' t ht' hd' g h hgc hhc
    (massSmall (hgc.l2.sub hfc.l2) ENNReal.toReal_nonneg eg)
    (massSmall (hhc.l2.sub hfc.l2) ENNReal.toReal_nonneg eh)

end TF55
end
end UnitConjecturesTfcTf055Bridge

-- Conjectures.Tfc.Tf055.EntropyCluster
section UnitConjecturesTfcTf055EntropyCluster
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f : Profile N}

-- Approach a positive entropy increment from below. All terms then differ
-- from the limiting champion even when its entropy jumps upward.
theorem entropyCluster (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), ∃ g : Profile N, Champion p t g ∧ entropy g = entropy f + s) :
    ∃ g : Profile N, Cluster p t g ∧ entropy f < entropy g := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨s,_,hs,ts⟩ := exists_seq_strictMono_tendsto' hr
  have hex (i : ℕ) : ∃ g : Profile N, Champion p t g ∧ entropy g = entropy f + s i := by
    apply h
    rw [Real.dist_eq,sub_zero,abs_of_pos (hs i).1]
    exact (hs i).2
  choose v hv ee using hex
  have hlim : Tendsto (fun i=>criticalForm (v i)) atTop
      (𝓝 (J t (v 0)+t*(entropy f+r))) := by
    apply (((ts.const_add (entropy f)).const_mul t).const_add (J t (v 0))).congr
    intro i
    have eq := le_antisymm ((hv 0).le hp (hv i)) ((hv i).le hp (hv 0))
    rw [←eq,←ee i,J]
    ring
  obtain ⟨φ,hφ,w,hw,hl⟩ := extractFixedCritical hn hp hu hv hlim
  have hc := championPass hn hp hu ht (fun i=>hv (φ i)) hw (hlim.comp hφ.tendsto_atTop) hl
  have upper : entropy f+r ≤ entropy w := by
    have hwin := (hv 0).le hp hc
    unfold J at hwin hl
    apply le_of_mul_le_mul_left _ ht
    linarith only [hwin,hl]
  refine ⟨w,⟨hc,v ∘ φ,fun i=>hv (φ i),?_,hw.sq⟩,(lt_add_of_pos_right _ hr).trans_le upper⟩
  intro i hi
  have eq : entropy (v (φ i)) = entropy w := by
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    exact congrArg ent hx
  rw [ee] at eq
  exact ((add_lt_add_right (hs (φ i)).2 (entropy f)).trans_le upper).ne eq

end TF55
end UnitConjecturesTfcTf055EntropyCluster
