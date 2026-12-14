import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf051.Fourier

-- The forward Fourier conversion adapts Conjectures.Tfc.Tf051 (Goldbach Proofs).
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
noncomputable section
namespace TF52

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

theorem bridge (unique : ∀ (N : ℕ) (p : ℝ), 2 ≤ N → 1 < p → p < 2 →
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → t < b →
      ∀ f g : Profile N, Champion p t f → Champion p t g → g =ᵐ[volume] f) :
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
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → t < b → ∃ f, global t f ∧ (∀ g, global t g → g =ᵐ[MeasureTheory.volume] f)) := by
  intro N m hN hm hm2
  let p := 2/m
  have hm0 := zero_lt_one.trans hm
  have hp : 1 < p := (lt_div_iff₀ hm0).mpr (by linarith)
  have hp2 : p < 2 := (div_lt_iff₀ hm0).mpr (by linarith)
  have hm' : 2/p = m := by unfold p; field_simp
  obtain ⟨b,hb,hu⟩ := unique N p hN hp hp2
  refine ⟨b,hb,?_⟩
  intro t ht htb
  obtain ⟨f,hf⟩ := champion_exists hN hp hp2 ht
  rw [← hm']
  refine ⟨f,(frozen hf hN hp hp2).1,?_⟩
  intro g hg
  exact hu t ht htb f g hf (championOfGlobal hN hp hp2 ht hg)

end TF52
end
