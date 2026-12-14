import Conjectures.Tfc.Tf153.Tf022Part01Group3
import Mathlib
open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology
noncomputable section
namespace Gap153
abbrev X := Space 3
abbrev A : Parameters := ⟨3, 1, 3/2, 4⟩
theorem adm : A.IsAdmissible := by norm_num [Parameters.IsAdmissible, A]
def J : ℝ := 2 * Real.pi ^ 2
def C : ℝ := J ^ (-(1:ℝ)/3)
def B (u : Profile 3) : ℝ := localLq (9/4) u
def D (u : Profile 3) : ℝ := interaction A u
def rho (u : Profile 3) : Profile 3 := absPow (3/2) u
def nr (f : Profile 3) : ℝ := (∫ x, |f x|^((3:ℝ)/2))^((2:ℝ)/3)
def bubble (a : X) (b c : ℝ) : Profile 3 := fun x => c*(2*b/(b^2+‖x-a‖^2))^2
def W (x : X) : ℝ := (1 + ‖x‖^2/4)⁻¹
def Critical : Prop := ∃ (q : ℕ → ℝ) (u : ℕ → Profile 3),
  Tendsto q atTop (𝓝 6) ∧ (∀ n, 6 < q n) ∧
  (∀ n, IsGroundState ⟨3,1,4,q n⟩ (u n)) ∧
  Tendsto (fun n => energy ⟨3,1,4,q n⟩ (u n)) atTop (𝓝 (J/24))
def Model : Prop := (∀ x, W x = SmallSetInteraction.densityPotential 3 1 (fun y => (W y)^2) x) ∧
  Integrable (fun x => (W x)^3) volume ∧ (∫ x, (W x)^3) = J
def Sharp : Prop := ∀ u : Profile 3, AdmissibleFunction A u → J * (D u)^3 ≤ (B u)^4
def Strict : Prop := ∀ u : Profile 3, IsGroundState A u → (∀ᵐ x ∂volume, 0 < u x) → J * (D u)^3 < (B u)^4
def Center (u : Profile 3) : Prop := ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧
  (∀ᵐ x ∂volume, u x = f ‖x‖)
def Uniform : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ u : Profile 3, IsGroundState A u → Center u →
  D u ≤ (1-δ)*C*(nr (rho u))^2
def Result : Prop := ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ u : Profile 3, IsGroundState A u → Center u →
  D u ≤ (1-δ)*C*(nr (rho u))^2 ∧
  ∀ (a : X) (b c : ℝ), 0 < b → 0 < c → η*nr (rho u) ≤ nr (fun x => rho u x - bubble a b c x)
def ExistG : Prop := ∀ a : Parameters, a.IsAdmissible → ∃ u : Profile a.N, IsGroundState a u
end Gap153
