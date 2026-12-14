import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomWindow
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomCentered
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomPrincipal

namespace OrdinaryPairInput
open Real Finset Filter

theorem principal (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Z H : ℝ, 0 < Z → |log (Z/X)| ≤ (log X) ^ (1/3 : ℝ) →
      100 ≤ H → log H ≤ (log X) ^ (1/1000 : ℝ) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ log H →
      let s : ℝ := center X t
      let f : ℕ → ℝ := F X t
      let a : ℕ → ℝ := fun n => if Nat.Coprime n q then f n - s else 0
      (∫ x in Z..2*Z, |∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊, a n|) ≤
        C * Z * H * (log H) ^ (-4/5 : ℝ) := by
  apply principal_aux t ht
  obtain ⟨K,hk,hp⟩ := uniform_mass t ht
  refine ⟨3*(11*K), by positivity, ?_⟩
  filter_upwards [hp, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 64)] with X h hx hl
  exact window_lift X t (11*K) hl hx (by positivity) (centered_est hx hl hk h)

end OrdinaryPairInput
