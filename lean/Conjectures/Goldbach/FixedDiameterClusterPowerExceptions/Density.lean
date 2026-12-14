import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Exceptional
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Scales

namespace FixedCluster
open Finset
open scoped Classical

theorem density_finish {K m U H X B : ℕ}
    (hK : 2 ≤ K) (hm : 2 ≤ m) (hU : U = (2*K).factorial) (hH : H = U*K)
    (hX : 1 ≤ X) (hHX : H ≤ X/100) (ht : 100 ≤ scale X)
    (hlog : 30*(H+1) ≤ lg X)
    (hcount : ∀ a ∈ Icc X (2*X), Even a → ∀ E : Finset ℕ, E.Nonempty →
      E ⊆ Icc X (2*X) → (scale X)^998 ≤ (E.card : ℝ) →
      (∀ N ∈ E, N % wh X = a % wh X) →
      ∀ b ∈ wheelShifts K (cut X) a,
        E.card * (starts X (wh X) b).card ≤
          (∑ N ∈ E, ((starts X (wh X) b).filter fun n => m ≤ (pairHits K U N n).card).card)
            * (lg X)^B) :
    let E₀ := (Icc X (2*X)).filter fun N => Even N ∧ ¬ good m H (B+2*K+1) X N
    E₀.card^1000 ≤ 1*X^(1000-1) := by
  classical
  intro E₀
  rw [Nat.one_mul,show (1000:ℕ)-1 = 999 by decide]
  apply le_of_not_gt
  intro hbad
  have hEV : ∀ N ∈ E₀, Even N := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨a,E,ha,hea,hE,hsub,hsize,hmod⟩ :=
    exceptional hEV (show 1 ≤ scale X by linarith) (scale_pow_full X)
      (wh_pos X) (wh_le_scale hX) hbad
  have hI : E ⊆ Icc X (2*X) := hsub.trans (filter_subset _ _)
  obtain ⟨N,hN,hg⟩ := finish hK hm hU hH hHX (cut_le_log hX) rfl
    (wh_linear hX ht) hE hI hea hlog
    (hcount a (mem_filter.mp ha).1 hea E hE hI hsize hmod)
  exact (mem_filter.mp (hsub hN)).2.2 hg

end FixedCluster
