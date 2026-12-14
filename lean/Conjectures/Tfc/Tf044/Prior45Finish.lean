import Conjectures.Tfc.Tf044.Prior041Midpoint
import Conjectures.Tfc.Tf044.Prior45Isolate
import Conjectures.Tfc.Tf044.Prior45Isolated
import Conjectures.Tfc.Tf044.Prior45MorseJoin
import Conjectures.Tfc.Tf044.Prior45LiftUnique

-- Adapted from Goldbach Proofs Tf045.Select (Apache-2.0).
section Prior45Select
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf44Prior041.Height041 Tf44Prior041.Selection033
open scoped ENNReal

/- Adapted from the proof of Conjectures.Tfc.Tf041 (Goldbach Proofs).
The whole-sequence argument needs uniqueness at only the specified exponent. -/
namespace TF45
theorem selection (hU : ∀ N : ℕ, 1 ≤ N → ∀ p : ℝ, 1 < p → p < 2 → UniqueAt N p) : (by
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
    ∀ N : ℕ, 1 ≤ N → let X := EuclideanSpace ℝ (Fin N);
    let σ := (N : ℝ)*(MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ ((N : ℝ)/2)+ψ 1)/2-Real.log 2;
    let M := fun (m : ℝ) (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      (∫ x : X, |f x|^m)=1 ∧ (∫ x : X, |f x|^2)=1;
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(N : ℝ))*(∫ x : X, |f (x-z)-f x|^2)) else 0;
    let J := fun (f : X → ℝ) => κ*(∫ x : X, |f x|^2) - (H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(N : ℝ))*(∫ x : X, f x*f (x-z)) else 0)/σ;
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let maxer := fun (m : ℝ) (f : X → ℝ) => M m f ∧ centered f ∧ H f ≠ ⊤ ∧
      (∀ g, M m g → H g ≠ ⊤ → J g ≤ J f);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let select := fun (m : ℝ) (f : X → ℝ) =>
      let p := 2/m;
      let bound := min (N : ℝ) ((N : ℝ)*(p-1));
      (∀ α : ℝ, 0 < α → α < bound → (∃ u, target N α p (2*p) u) ∧
        (∀ u, target N α p (2*p) u → ∃ z : X, centered (fun x => u (z+x)))) ∧
      ∀ (α : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X), tend α 0 →
      (∀ j, 0 < α j ∧ α j < bound ∧ target N (α j) p (2*p) (u j) ∧ centered (fun x => u j (y j+x))) →
      let A := fun j => ∫ x : X, |u j x|^2;
      let B := fun j => ∫ x : X, |u j x|^(2*p);
      let c := fun j => (A j / B j)^(1/(2-m));
      let d := fun j => (1/((c j)^2*B j))^(1/(N : ℝ));
      let ρ := fun (j : ℕ) (x : X) => c j*|u j (y j+(d j)⁻¹ • x)|^p;
      let w := fun (j : ℕ) (x : X) => (ρ j x)^(1/p);
      strong m ρ f ∧ strong 2 ρ f ∧ strong 2 w (fun x => |f x|^(1/p)) ∧ strong (2*p) w (fun x => |f x|^(1/p));
    let single := fun m => ∃ f, maxer m f ∧ (∀ g, maxer m g → g =ᵐ[MeasureTheory.volume] f) ∧ select m f;
    ∀ m : ℝ, 1 < m → m < 2 → single m) := by
  intro target N hN X σ ψ κ M H J centered maxer tend strong select single m hm hm₂
  have hm₀ := zero_lt_one.trans hm
  let p := 2/m
  have hp : 1 < p := (one_lt_div hm₀).mpr hm₂
  have hp₂ : p < 2 := (div_lt_iff₀ hm₀).mpr (by linarith)
  have heq : 2/p = m := by unfold p; field_simp
  have huniq : UniqueAt N p := hU N hN p hp hp₂
  obtain ⟨_,_,f,hr,hf,_⟩ := critical_supremum_finite_attained hN hp
  have hc := bounded_global hN hp hf hr
  refine ⟨f,?_,?_,?_⟩
  · rw [← heq]
    exact (maxer_iff hN hp κ).mpr ⟨hf,hc⟩
  · intro g hg
    rw [← heq] at hg
    obtain ⟨hgm,hgc⟩ := (maxer_iff (f := g) hN hp κ).mp hg
    exact huniq hgm hf hgc hc
  · rw [← heq]
    have hpp : 2/(2/p) = p := by rw [heq]
    unfold select
    rw [hpp]
    intro bound
    constructor
    · exact fun _ ha hb => every_alpha hN hp ha hb
    · intro α u y ha hd A B c d ρ w
      exact whole_at huniq hN hp hf hc (a := α) (v := u) (z := y) ha hd

end TF45
end Prior45Select

-- Adapted from Goldbach Proofs Tf045.Finish (Apache-2.0).
section Prior45Finish
namespace TF45
theorem finish (N : ℕ) (hn : 1 ≤ N) (p : ℝ) (hp : 1 < p) (hu : p < 2) :
    Tf44Prior041.Height041.UniqueAt N p := by
  have hp0 := zero_lt_one.trans hp
  have hm : 1 < 2/p := (one_lt_div hp0).mpr hu
  have hm' : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  intro f g
  exact liftUnique hn hp hu (fun hf cf => isolated hn hp hu (fun hf => anti hn hm hm' hf) hf cf)
    (localQUnique hn hp hu)
end TF45
end Prior45Finish
