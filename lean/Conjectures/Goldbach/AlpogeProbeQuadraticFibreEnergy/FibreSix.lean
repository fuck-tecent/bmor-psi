import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Recip
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Scale
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Saving
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Sieve

/-!
## A sieve along each primitive direction
The parameter g runs up to N / u, where the larger of the two direction
coordinates is u. We use six of the eight available prime conditions.
-/
noncomputable section
namespace ProbeSieve
open Filter

theorem upper : Upper := upper_of recip saving scale

theorem width_bounds {N u v h : ℕ} (hb : ValidBase N u v h) :
    N ≤ Width N u ^ 2 ∧ Width N u ≤ N := by
  obtain ⟨hv,hu,hs,hh,hh'⟩ := hb
  have hp : 0 < u := by omega
  have he : N < Width N u * u := by
    unfold Width
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / u) u]
    have hl := Nat.mod_lt N hp
    have hr := Nat.mod_add_div N u
    omega
  have huw : u ≤ Width N u := by
    by_contra! hw
    have := Nat.mul_le_mul_right u hw.le
    nlinarith
  constructor
  · rw [sq]
    exact he.le.trans (Nat.mul_le_mul_left _ huw)
  · unfold Width
    have hN : 0 < N := by omega
    have h' := Nat.div_lt_self hN (show 1 < u by omega)
    omega

theorem ray_bound_of (six : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (six_valid : ∀ {N u v h : ℕ}, 10 ≤ N → ValidBase N u v h →
      ∃ D : ℕ, 0 < D ∧ D ≤ N^100 ∧ Valid (ps N D) (six N u v h) 6)
    (six_sift : ∀ {N u v h : ℕ}, ValidBase N u v h → ∀ D : ℕ,
      ((rays N u v h).card:ℝ) ≤ (sift (Width N u) (ps N D) (six N u v h)).card +
        12 * cut N) : RayBound := by
  have hu := upper
  unfold Upper at hu
  unfold RayBound
  filter_upwards [hu, eventually_ge_atTop 10] with N hN hn
  intro u v h hb
  have hw := width_bounds hb
  obtain ⟨D,hD,hD',hv⟩ := six_valid hn hb
  exact hN _ D 6 _ _ hw.1 hw.2 hD hD' (by decide) (by decide) hv (six_sift hb D)

end ProbeSieve
