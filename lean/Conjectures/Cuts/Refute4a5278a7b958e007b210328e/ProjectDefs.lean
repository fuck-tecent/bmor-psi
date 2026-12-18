import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Plan
open Filter MeasureTheory Set Real
noncomputable section
namespace Shift18
def coefficient (f : ℝ → ℝ) := ∫ t in seg, e (4*t)*(f t:ℂ)
def active (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (σ : ℝ) : ℂ → ℂ := actual G K c y σ
def model (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (σ : ℝ) : ℂ → ℂ :=
  cosPart (P G c y) (Real.log K-b y) σ
def alog (f : ℝ → ℂ → ℂ) (p : ℝ × ℂ) : ℝ := Real.log ‖f p.1 p.2‖
def proj (f : ℝ → ℂ → ℂ) (z : ℂ) := coefficient (fun σ => alog f (σ,z))
def law (L : ℝ) := (volume.restrict seg).prod (volume.restrict (D L))
def trCoeff (f : ℝ → ℂ → ℂ) (L : ℝ) (h : ℝ → ℝ) :=
  ∫ σ in seg, e (4*σ) * T L (h σ) (f σ)
end Shift18
