import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasResidue

/-! Intersection and congruence laws for individual residue classes. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


variable {T q n : ℕ} {f g : ℕ → ℝ}

theorem Single.mul (hf : Single T f) (hg : Single T g) :
    Single T (fun l => f l * g l) := by
  by_cases h : ∀ l, f l * g l = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨u,hu⟩ := h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hu
  rcases hf with hf|⟨v,hv,hd,z,hf⟩
  · exact False.elim (ha (hf u))
  rcases hg with hg|⟨w,hw,he,y,hg⟩
  · exact False.elim (hb (hg u))
  have hz : (u:ZMod v) = z := by
    by_contra hn
    exact ha (by rw [hf,ite_eq_right hn])
  have hy : (u:ZMod w) = y := by
    by_contra hn
    exact hb (by rw [hg,ite_eq_right hn])
  refine Or.inr ⟨v.lcm w,Nat.lcm_pos hv hw,Nat.lcm_dvd hd he,u,fun l => ?_⟩
  simp only [hf,hg,← hz,← hy,Int.cast_natCast,ZMod.natCast_eq_natCast_iff,
    ← Nat.modEq_and_modEq_iff_modEq_lcm]
  by_cases hv : l ≡ u [MOD v] <;> by_cases hw : l ≡ u [MOD w] <;> simp [hv,hw]

theorem Single.hits (a : ℤ) (hq : 0 < q) (hd : q ∣ T) (hn : n.Coprime q) :
    Single T (fun l => hit a q (l*n)) := by
  let : NeZero q := ⟨hq.ne'⟩
  let y : ZMod q := (a:ZMod q)*(n:ZMod q)⁻¹
  refine Or.inr ⟨q,hq,hd,y.val,fun l => ?_⟩
  simp only [hit,Mean.hit_residue a hn,Int.cast_natCast,ZMod.natCast_zmod_val,y]

theorem Single.multiple (hq : 0 < q) (hd : q ∣ T) :
    Single T (fun l => if q ∣ l then 1 else 0) := by
  refine Or.inr ⟨q,hq,hd,0,fun l => ?_⟩
  simp only [Int.cast_zero,ZMod.natCast_eq_zero_iff]

end Bias

end TDAP.Complete
end
