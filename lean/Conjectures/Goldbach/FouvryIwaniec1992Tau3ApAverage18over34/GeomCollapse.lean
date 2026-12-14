import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomTriple
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomUnclip

/-! Summing the two integral translations before passing to bounded moduli. -/

noncomputable section
open MeasureTheory ComplexConjugate
open Finset hiding tsum_subtype
namespace Dwork.Tau.Mean.Geom

theorem triple_collapse {r : ℕ} {F : TripleIndex r → ℂ} (hs : Summable F)
    (S : Finset ℤ) (hS : ∀ c ∈ S, c ≠ 0 ∧ r.Coprime c.natAbs)
    (V : ℤ → ℕ → ℂ)
    (hvalue : ∀ c : CuspC r, ∀ d : ↥(units c.val.natAbs),
      HasSum (fun z : ℤ × ℤ => F ⟨c,d,z⟩) (V c.val d.val))
    (hout : ∀ c : CuspC r, c.val ∉ S → ∀ d ∈ units c.val.natAbs, V c.val d = 0) :
    (∑' t, F t) = ∑ c ∈ S, ∑ d ∈ units c.natAbs, V c d := by
  classical
  let W := fun c : ℤ => ∑ d ∈ units c.natAbs, V c d
  let R := {c : ℤ | c ≠ 0 ∧ r.Coprime c.natAbs}
  have h₁ : (∑' t, F t) = ∑' c : CuspC r, W c.val := by
    refine hs.tsum_sigma.trans ?_
    refine tsum_congr fun c => ?_
    refine (hs.sigma_factor c).tsum_prod.trans ?_
    refine Eq.trans ?_ (Finset.tsum_subtype (units c.val.natAbs) (V c.val))
    exact tsum_congr (fun d => (hvalue c d).tsum_eq)
  refine h₁.trans ((tsum_subtype R W).trans ?_)
  have hz (c : ℤ) (hc : c ∉ S) : R.indicator W c = 0 := by
    by_cases hm : c ∈ R
    · rw [Set.indicator_of_mem hm]
      exact Finset.sum_eq_zero (hout ⟨c, hm⟩ hc)
    · exact Set.indicator_of_notMem hm _
  exact (tsum_eq_sum hz).trans (Finset.sum_congr rfl fun c hc =>
    Set.indicator_of_mem (show c ∈ R from hS c hc) W)

theorem mixed_hasSum_rev {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (v : ℝ) (x x' : ℝ → ℝ → ℝ)
    (hx : Measurable (Function.uncurry x)) (hx' : Measurable (Function.uncurry x')) :
    HasSum (fun z : ℤ × ℤ => mixed β₁ β₂ (clip φ₁) (clip φ₂) v
      (fun u u' => x u u' - z.1) (fun u u' => x' u u' + z.2))
      (mixed β₁ β₂ φ₁ φ₂ v x x') :=
  (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr
    (mixed_hasSum hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂ v x x' hx hx')

end Dwork.Tau.Mean.Geom
