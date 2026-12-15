import Conjectures.Goldbach.PcSphericalMobiusParity.SphBound
import Conjectures.Goldbach.PcEvenCycleMatchingGap

open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

def cyc {r : ℕ} (L : Fin (2*r) → ℕ) := grid (fun i => range (L i))
def total {n : ℕ} (x : W n) := ∑ i, x i

def CycleGap (r : ℕ) (hr : 2 ≤ r) (q : ℝ) :=
  ∀ L : Fin (2*r) → ℕ, (∀ i, 2 ≤ L i) → (∀ i j, L i ≤ L j + 1) →
    ∀ f : W (2*r) → ℝ, (∀ z : ℕ, ∑ x ∈ (cyc L).filter (fun x => total x = z), f x = 0) →
      en (cyc L) (pr (cyc L) (first r) (pr (cyc L) (second r hr) f)) ≤ q * en (cyc L) f

theorem proj_eq {n r : ℕ} (U : Finset (W n)) (p : W n → Fin r → ℕ) (f : W n → ℝ) :
    pr U p f = proj U p f := by
  funext x
  simp only [pr,mean,fiber,proj,funext_iff]

theorem exists_gap (r : ℕ) (hr : 2 ≤ r) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ CycleGap r hr q := by
  obtain ⟨l,hl,h1,h⟩ := Conjectures.Goldbach.PcEvenCycleMatchingGap r hr
  refine ⟨l^2,by positivity,by nlinarith,?_⟩
  intro L hl he f hf
  rw [proj_eq,proj_eq]
  exact h L hl he f hf

end CheckDD
