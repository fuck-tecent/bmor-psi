import Conjectures.Tfc.Tf051.Fourier

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


def spectral {N : ℕ} (f : Profile N) :=
  Integrable (fun ξ => Real.log ‖ξ‖ * ‖Dot051Fourier.U N f ξ‖^2) volume

def Q {N : ℕ} (f : Profile N) :=
  ∫ ξ, -Real.log ‖ξ‖ * ‖Dot051Fourier.U N f ξ‖^2

def FourierProperty : Prop :=
  ∀ {N : ℕ} {p : ℝ}, 2 ≤ N → 1 < p → p < 2 → ∀ {f : Profile N},
    DensityClass N (2/p) f →
      (FiniteNearForm f ↔ spectral f) ∧ (FiniteNearForm f → criticalForm f = Q f)

def K {N : ℕ} (t : ℝ) (f : Profile N) := Q f - t*entropy f

def global {N : ℕ} (p t : ℝ) (f : Profile N) : Prop :=
  M (2/p) f ∧ centered f ∧ (spectral f ∧ Proper t f) ∧
    ∀ g : Profile N, M (2/p) g → spectral g ∧ Proper t g → K t g ≤ K t f

variable {N : ℕ} {p t : ℝ} {f : Profile N}

theorem M.class_of (h : M (2/p) f) (hp : 1 < p) : DensityClass N (2/p) f := by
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

theorem Champion.frozen (h : Champion p t f) (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hF : FourierProperty) : global p t f ∧ K t f = J t f := by
  have hc : DensityClass N (2/p) f := ⟨h.nn,h.lm,h.l2,h.mass,h.unit⟩
  obtain ⟨h₁,h₂⟩ := hF hN hp hp2 hc
  have he : K t f = J t f := by rw [K,J,h₂ h.near]
  refine ⟨⟨⟨h.l2.aemeasurable,h.nn,h.mass,h.unit⟩,h.center,
    ⟨h₁.mp h.near,h.proper⟩,?_⟩,he⟩
  rintro g hg ⟨hs,hp'⟩
  have hcls := hg.class_of hp
  obtain ⟨h₃,h₄⟩ := hF hN hp hp2 hcls
  have hb : Base p g := ⟨hcls.nonnegative,hcls.memLp_m,hcls.memLp_two,hcls.moment_two,h₃.mpr hs⟩
  have hw := h.win g (hb.raw hp) hp'
  rw [hb.objective_unit hcls.moment_m] at hw
  rw [he,K,← h₄ hb.near]
  exact hw

end Tf051Proof
end
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
open scoped ENNReal

theorem Conjectures.Tfc.Tf051 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    ∀ (N : ℕ) (p : ℝ), 2 ≤ N → 1 < p → p < 2 → let m := 2/p; let X := EuclideanSpace ℝ (Fin N);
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
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let sharp := fun (α n : ℝ) =>
      let c := Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2));
      let a := (n*(1+α/(N : ℝ))-2)/(n-m); let b := (2-m*(1+α/(N : ℝ)))/(n-m);
      sSup {r : ℝ | ∃ h : X → ℝ, (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ h x) ∧ MeasureTheory.MemLp h (ENNReal.ofReal m) MeasureTheory.volume ∧
        MeasureTheory.MemLp h (ENNReal.ofReal n) MeasureTheory.volume ∧ ¬(h =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧
        r=(∫ x : X, (∫ y : X, (if x=y then 0 else c*‖x-y‖^(α-(N : ℝ)))*h y)*h x) /
          ((∫ x : X, |h x|^m)^a*(∫ x : X, |h x|^n)^b)};
    ∀ t : ℝ, 0 ≤ t → (∃ f, global t f) ∧
    ∀ (α s : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X),
      tend α 0 → tend s t → let q := fun j => p*(2+α j*s j);
      (∀ j, 0 < α j ∧ α j < min (N : ℝ) ((N : ℝ)*(p-1)) ∧ 0 ≤ s j ∧
        target N (α j) p (q j) (u j) ∧ centered (fun x => u j (y j+x))) →
      let A := fun j => ∫ x : X, |u j x|^2;
      let B := fun j => ∫ x : X, |u j x|^(2*p);
      let c := fun j => (A j/B j)^(1/(2-m));
      let d := fun j => (1/((c j)^2*B j))^(1/(N : ℝ));
      let f := fun (j : ℕ) (x : X) => c j*|u j (y j+(d j)⁻¹ • x)|^p;
      (∀ j, 0 < A j ∧ 0 < B j ∧ M (f j)) ∧
      ∃ (sub : ℕ → ℕ) (g : X → ℝ), StrictMono sub ∧ global t g ∧
      strong m (fun j => f (sub j)) g ∧ strong 2 (fun j => f (sub j)) g ∧
      tend (fun j => Real.log (sharp (α j) (q j/p))/(α j)) (K t g)) := by
  have hF : FourierProperty := @Dot051Fourier.Fourier_bridge
  intro target N p hN hp hp2 m X M U proper K centered global tend strong sharp t ht
  constructor
  · obtain ⟨f,hf⟩ := champion_exists hN hp hp2 ht
    exact ⟨f,(hf.frozen hN hp hp2 hF).1⟩
  intro α s u y hα hs q hd A B c d f
  have z : Series p t α s u y := by
    refine ⟨hN,hp,hp2,hα,hs,?_⟩
    intro j
    obtain ⟨ha,ha',hs',hu,hc⟩ := hd j
    exact ⟨ha,ha',hs',hu,hc⟩
  obtain ⟨j,g,hj,hg,hm,h2,hv⟩ := z.converges ht
  obtain ⟨hg',he⟩ := hg.frozen hN hp hp2 hF
  refine ⟨fun n => (z.data n).frozen_normalization hN hp, j,g,hj,hg',hm,h2,?_⟩
  have hk : K t g = J t g := he
  have hq (n : ℕ) : q n / p = 2+α n*s n :=
    mul_div_cancel_left₀ _ (zero_lt_one.trans hp).ne'
  have hsh (n : ℕ) : sharp (α n) (q n/p) = score N p (α n) (s n) := by
    rw [hq]
    exact frozenSharp_eq N (2/p) (α n) (2+α n*s n)
  unfold tend
  rw [hk]
  apply hv.congr'
  filter_upwards with n
  rw [hsh]
  rfl
