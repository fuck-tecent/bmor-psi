import Conjectures.Tfc.Tf052.Prior45TransferForms
import Conjectures.Tfc.Tf052.Prior45TransferAlgebra
noncomputable section
namespace TF45
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a c : ℝ} {w : ℝ → ℝ} {f g : Profile N} {T : N11.Op N} {u x y:N11.H N}

theorem transferTest (hw : N11.Wt N a w) (ht : N11.Acts a w T)
    (hu : ∀ z:N11.H N, inner ℝ u z = ∫ s,f s*ρ w z s)
    (hx : ρ w x =ᵐ[volume] f) (hy : ρ w y =ᵐ[volume] g)
    (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rg : ∃ F:ℝ→ℝ,∀ᵐ s ∂volume,g s=F ‖s‖)
    (fg : (∫ s,f s*g s)=0)
    (test : ∀ b d:ℝ, let h := fun s=>b*f s+d*g s;
      c*(∫ s,h s^2/w ‖s‖) ≤ pairEnergy (rieszKernel N a) h h) :
    ∀ v:N11.H N, ∃ z:N11.H N,z≠0 ∧ inner ℝ v z=0 ∧ c*‖z‖^2 ≤ inner ℝ z (T z) := by
  obtain ⟨v,hv⟩ := normal hw hg rg
  have ux := normal_self hu hx nf
  have uy := (normal_eq hu hy).trans fg
  have vx : inner ℝ v x=0 := by
    rw [normal_eq hv hx]
    simpa only [mul_comm] using fg
  have vy := normal_self hv hy ng
  apply test_two x y
  intro b d hn
  refine ⟨test_ind ux uy vx vy b d hn,?_⟩
  have h : ρ w (b • x + d • y) =ᵐ[volume] fun s=>b*f s+d*g s := by
    filter_upwards [rho_lin w x y b d,hx,hy] with z hz ex ey
    rw [hz,ex,ey]
  obtain ⟨eq,ep⟩ := formPair hw ht (b • x+d • y) h
  rw [←eq,←ep]
  exact test b d
end TF45
