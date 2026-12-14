import Conjectures.Goldbach.Anon12Factor.AfLower
import Conjectures.Goldbach.Anon12Factor.AfLarge

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

lemma afProportion {η b ε B L T S G : ℝ}
    (hm : η+(1+ε)*(afInt η b + ε)+10*ε < 1)
    (he : 0 < ε) (hb : 0 < B) (hl : 0 < L)
    (hs : S ≤ 2*B) (ht : (1-3*ε)*(B*L) ≤ T)
    (hu : T ≤ ε*(B*L) + (η+ε)*(B*L) +
      ((1+ε)*(afInt η b + ε)+ε)*(B*L) + G*(2*L)) :
    ε*S ≤ G := by
  have hi := mul_le_mul_of_nonneg_right hm.le (show 0 ≤ B*L by positivity)
  have hj := mul_le_mul_of_nonneg_left hs (show 0 ≤ ε*L by positivity)
  apply le_of_mul_le_mul_right _ hl
  linarith only [hi,hj,ht,hu]

set_option maxHeartbeats 600000 in
theorem afCombine (h : SsVolume) (hbv : SsBV) (a : ℕ) (ha : 0 < a)
    {c η b ε δ : ℝ} (hc : 0 < c) (hη : 0.1 ≤ η) (hηb : η < b)
    (hcb : c < b) (hb : b < 0.4) (he : 0 < ε) (he' : ε < 0.01)
    (hm : η+(1+ε)*(afInt η b + ε)+10*ε < 1)
    (hd : 0 < δ) (hd' : δ < 1/10) (hf : AfUpperBound a ε δ)
    (hh : ∀ᶠ X : ℕ in atTop, (∑ p ∈ afS X, afPow (p+a)) ≤ ε * (ssBase X * Real.log X))
    (hs : ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssPr ((X:ℝ)^η), Real.log q *
      (afFiber a (afS X) q).card) ≤ (η+ε)*(ssBase X*Real.log X)) :
    ∀ᶠ X : ℕ in atTop, ε * (afS X).card ≤ ((afS X).filter (afGood a c)).card := by
  let κ := min δ ε
  have hk : 0 < κ := lt_min hd he
  have hkd : κ ≤ δ := min_le_left _ _
  have hke : κ ≤ ε := min_le_right _ _
  filter_upwards [hh, hs, afLarge h ha hη hηb hb he hd hkd hf,
    afClean_size h hbv he he' hk (hkd.trans_lt hd'),ssBase_pos h,
    eventually_ge_atTop a,eventually_gt_atTop 1] with X hp hs' hl hsize hB haX hx
  have hL : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  refine afProportion hm he hB hL hsize.2
    (afLower (a:=a) hx he he' hke hB hsize.1) ?_
  exact (afUpper haX hx hc hcb hηb.le).trans
    (add_le_add (add_le_add (add_le_add hp hs') hl) le_rfl)

lemma afS_eq (X : ℕ) : afS X =
    (Icc 1 X).filter (fun p => p.Prime ∧ ∃ u v : ℕ, u.Prime ∧ p=u^2+v^2) := by
  ext p
  rw [afS_mem,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨h.2.1.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

end
end Conjectures.Goldbach.Anon12Factor_aux
