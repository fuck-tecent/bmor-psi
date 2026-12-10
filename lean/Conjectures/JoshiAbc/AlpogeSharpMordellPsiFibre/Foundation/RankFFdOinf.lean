import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFOinf

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFdOinf at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

section FFdOinfSec

variable {k : Type} [Field k]

lemma piInf_irreducible : Irreducible (piInf : Oinf k) := by
  constructor
  · rw [Oinf_isUnit_iff]
    simp [piInf, RatFunc.intDegree_inv, RatFunc.intDegree_X]
  · intro a b hab
    have hab' : (a : RatFunc k) * (b : RatFunc k) = RatFunc.X⁻¹ := by
      have := congrArg (fun z : Oinf k => (z : RatFunc k)) hab; simpa [piInf] using this.symm
    have ha0 : (a : RatFunc k) ≠ 0 := by
      intro h; rw [h, zero_mul] at hab'; exact inv_ne_zero RatFunc.X_ne_zero hab'.symm
    have hb0 : (b : RatFunc k) ≠ 0 := by
      intro h; rw [h, mul_zero] at hab'; exact inv_ne_zero RatFunc.X_ne_zero hab'.symm
    have hd := RatFunc.intDegree_mul ha0 hb0
    rw [hab', RatFunc.intDegree_inv, RatFunc.intDegree_X] at hd
    have ha1 := ((mem_Oinf_iff_deg _).1 a.2).resolve_left ha0
    have hb1 := ((mem_Oinf_iff_deg _).1 b.2).resolve_left hb0
    by_cases h : (a : RatFunc k).intDegree = 0
    · left; exact Oinf_isUnit_iff.2 ⟨ha0, h⟩
    · right; exact Oinf_isUnit_iff.2 ⟨hb0, by omega⟩

theorem maxIdeal_Oinf : IsLocalRing.maximalIdeal (Oinf k) = Ideal.span {piInf} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp piInf_irreducible

end FFdOinfSec

section FFdOinfSec2

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

theorem oinf_frac (c : RatFunc k) (hc : c ∈ Oinf k) : ∃ P Q : k[X], Q.coeff 0 ≠ 0 ∧
    algebraMap (RatFunc k) K c * aeval (tt k K)⁻¹ Q = aeval (tt k K)⁻¹ P := by
  have ht0 : tt k K ≠ 0 := by
    intro h
    have : (RatFunc.X : RatFunc k) = 0 :=
      (algebraMap (RatFunc k) K).injective (h.trans (map_zero _).symm)
    exact RatFunc.X_ne_zero this
  let _ : Invertible (tt k K) := invertibleOfNonzero ht0
  set N := c.denom.natDegree
  have hnN : c.num.natDegree ≤ N := by
    rcases (mem_Oinf_iff_deg c).1 hc with h | h
    · simp [h]
    · unfold RatFunc.intDegree at h; omega
  have key : ∀ p : k[X], p.natDegree ≤ N →
      algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) p) =
        aeval (tt k K)⁻¹ (reflect N p) * tt k K ^ N := by
    intro p hp
    rw [algebraMap_poly_eq_aeval, aeval_def, aeval_def, ← invOf_eq_inv,
      eval₂_reflect_mul_pow _ _ _ _ hp]
  refine ⟨reflect N c.num, reflect N c.denom, ?_, ?_⟩
  · rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.2 (RatFunc.denom_ne_zero c)
  · have hA := key _ hnN
    have hB := key _ le_rfl
    have hd0 : algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) c.denom) ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap (RatFunc k) K).injective]
      exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c)
    have hc' : algebraMap (RatFunc k) K c * algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) c.denom) =
        algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) c.num) := by
      rw [← map_mul]
      congr 1
      have h := RatFunc.num_div_denom c
      rw [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c))] at h
      exact h.symm
    rw [hA, hB, ← mul_assoc] at hc'
    exact mul_right_cancel₀ (pow_ne_zero _ ht0) hc'

end FFdOinfSec2

end

end PsiFibrePluriRank
