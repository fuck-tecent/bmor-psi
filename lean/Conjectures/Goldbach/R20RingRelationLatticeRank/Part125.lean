import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part122
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part123
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part124

section
namespace PrimeRelations.SignedBridge.Shortcut

open MeasureTheory Real
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem witnessed_above_linnik (grh : DirichletLNonvanishingRightOfHalf) {p : ℕ}
    (hp : 18888854245460153466880 < p) (prime : p.Prime) : witnessed (support p) p := by
  have major := sine_major_lower_bound Conjectures.Goldbach.GmUnsmoothPsiAp grh hp prime
  have minor := sine_minor_integral grh hp
  have lower := (abs_le.mp ((Complex.abs_re_le_norm _).trans minor)).1
  have split := congrArg Complex.re (integral_add_compl (measurable_majorSet p)
    ((sineIntegrand_cont p).integrable_of_hasCompactSupport (μ:=AddCircle.haarAddCircle) (.of_compactSpace _)))
  rw [Complex.add_re] at split
  have count := sine_le_count (p:=p) (by omega)
  apply witness_of_signed_count (by omega)
  linarith only [major,lower,split,count,sq_nonneg (p:ℝ)]

theorem rank_from_finite (grh : DirichletLNonvanishingRightOfHalf)
    (finite : ∀ p : ℕ, 7 ≤ p → p ≤ 18888854245460153466880 → p.Prime → witnessed (support p) p) :
    ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  rw [global_rank_iff_witnesses]
  intro p seven prime
  by_cases h : p ≤ 18888854245460153466880
  · exact finite p seven h prime
  · exact witnessed_above_linnik grh (lt_of_not_ge h) prime

end PrimeRelations.SignedBridge.Shortcut
end
