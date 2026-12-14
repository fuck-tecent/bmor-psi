import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Erdos.P708.Part035
import Conjectures.Erdos.P708.Part036

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- VActual.lean
section
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section
variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}
theorem LocalLogs.real (A : LocalLogs Real.log) : LogRules Real.log where
  pos := fun _ h ↦ Real.log_pos h
  mono := fun hx h ↦ Real.log_le_log hx h
  mul := fun hx hy ↦ Real.log_mul hx.ne' hy.ne'
  tangent := by
    intro x y hx hy
    rw [←Real.log_div hy.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hx)
  three := A.three
  root := fun N h ↦ ⟨Real.sqrt N,Real.sqrt_pos.mpr h,Real.mul_self_sqrt h.le⟩
theorem LocalLogs.real_marks (A : LocalLogs Real.log) : Marks Real.log :=
  A.marks A.real
end
end Erdos708.ProductClock.Recip
end

-- MomentEndpoint.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim Erdos708.Buchstab Erdos708.Elementary Erdos708.FC4388Draft Filter
open scoped Asymptotics
noncomputable section
structure NumericalInputs (κ : ℝ) (E K : ℕ → ℝ) : Prop where
  logs : Recip.LocalLogs Real.log
  euler : EulerValue κ
  normalize : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh
  counts : Counts Real.log E
  schedule : Schedule Real.log κ E K
namespace NumericalInputs
variable {κ : ℝ} {E K : ℕ → ℝ}
theorem sieve (H : NumericalInputs κ E K) : Double.Problem.RoughComparison := by
  obtain ⟨g,f,B⟩ := DelayBuild.exists_equations κ
  exact rough_from_schedule H.logs.real H.logs H.counts H.schedule
    (Equations.profiles B H.euler H.normalize) H.normalize
theorem signed (H : NumericalInputs κ E K) (A : Finset ℕ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) :
    ∃ B ⊆ Finset.Ico z (z+(W:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b :=
  Double.factorTwo_of_comparisons H.sieve Double.canonical_color_comparison A z W hA
theorem two_n (H : NumericalInputs κ E K) : ∀ n : ℕ, Erdos708.g n ≤ 2*n :=
  formalConjectures_two_n_of_sieve H.sieve
theorem main (H : NumericalInputs κ E K) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, (Erdos708.g n:ℝ) ≤ (2+ε)*n :=
  formalConjectures_main_of_sieve H.sieve
theorem minimum (H : NumericalInputs κ E K) : IsMinCoveringSize Erdos708.g :=
  g_isMinCoveringSize_of_sieve H.sieve
theorem parts_i (H : NumericalInputs κ E K) :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g →
    ∃ F : ℕ → ℝ, F =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ n, (g n : ℝ) ≤ (2 + F n) * n :=
  parts_i_of_sieve H.sieve
theorem parts_ii (H : NumericalInputs κ E K) :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g → ∀ n, g n ≤ 2*n :=
  parts_ii_of_sieve H.sieve
end NumericalInputs
end
end Erdos708.ProductClock.Moment
end

-- StampCompose.lean
section
namespace Erdos708.Stamps
open Erdos708.ProductClock Erdos708.ProductClock.Moment
open Erdos708.Slim Erdos708.Buchstab Erdos708.ElementaryRamp
open Erdos708.FloorKernels ArithmeticFunction
noncomputable section
theorem assembled {κ γ : ℝ} {R : ℕ → ℝ} {rs : List Mark} {t : State}
    (C : FloorCertificate Real.log γ) (D : RampData vonMangoldt κ γ R)
    (hk : 0 < κ) (hk' : Real.log κ = -γ) (hc : EulerValue κ)
    (hn : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) (hg : 57/100 ≤ γ ∧ γ ≤ 58/100)
    (H : run Stamps.initial rs = (t,true)) (ht : t.size = 22191) (hf : covers t limit = true) :
    NumericalInputs κ (Signed vonMangoldt γ) (trajectory vonMangoldt γ R) where
  logs := fun _ h h' ↦ actual_log_bounds h h'
  euler := hc
  normalize := hn
  counts := counts_of_trace C hg H ht hf
  schedule := actual_schedule C mangoldt_mass (by linarith only [hg.1]) hk hk' hc D
end
end Erdos708.Stamps
end
