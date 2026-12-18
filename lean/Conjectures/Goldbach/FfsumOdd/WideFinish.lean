import Conjectures.Goldbach.FfsumOdd.WideRow
import Conjectures.Goldbach.FfsumOdd.GlobalEstimate

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-! Enlarge the fixed scale before choosing the sieve depth. This
covers the whole intermediate band in characteristic at least five. -/

open Pick Filter Pattern.Degree.Assembly

theorem rows (hp : 5 ≤ 𝓹) : RowExtension := by
  intro A K ha
  let T := 100*𝓹*A
  have ht : 0 < T := by unfold T;positivity
  filter_upwards [row_uniform T (K+4) (K+4) ht,
    wide_uniform T (K+4) (K+4) ht hp] with Q hn hw
  filter_upwards [hn,hw] with n h₁ h₂ u v m e h g _
  rcases le_or_gt ((𝓹-1)*(v-u)+30*(𝓹*(n/T))) m with hr|hr
  · exact h₁ ⟨g.target,g.exterior,g.free,g.left,g.left',g.right,g.right',g.separated,hr⟩
  have hb : 100*(𝓹*(n/T)) ≤ n/A := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    refine le_trans ?_ (Nat.mul_div_le n T)
    unfold T
    exact le_of_eq (by ring)
  have hg := g.space
  intro F
  exact h₂ ⟨g.target,g.exterior,g.free,g.left,g.left',g.right,g.right',g.separated⟩
    (by omega) hr (F := F)

theorem complete : Witnesses := by
  rcases eq_or_ne 𝓹 3 with h|h
  · exact complete_three h
  obtain ⟨k,hk⟩ := char_odd
  have := char_ge
  exact complete_of_rows (rows (by omega))

end
end OddGoldbach.Critical.Wide
