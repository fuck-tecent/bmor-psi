import Conjectures.Goldbach.Ogp12FactorWeighted.FwPGood

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

theorem good {s t r a : ℕ} [NeZero r] [NeZero t] {h : ℤ}
    {C P B : ℝ} (hb : CircleBound) (hc : 0 ≤ C) (hs : Spec C) (hP : 0 < P)
    (har : a.Coprime r) (has : a.Coprime s) (hat : a.Coprime t)
    (hhs : h.natAbs.Coprime s) (hht : h.natAbs.Coprime t)
    (hrs : r.Coprime s) (hrt : r.Coprime t) (hst : s.Coprime t)
    (hsf : Squarefree s) (hr : Rough P s)
    (x : Point) {I J : Finset Point} (hi : Grid I B (r*s*t)) (hj : Grid J B (r*s*t))
    (f g : Point → ℂ) (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) (hg : ∀ j ∈ J, ‖g j‖ ≤ 1) :
    ‖∑ i ∈ I, ∑ j ∈ J, M r a x (j-i) * D t a (atPt x h j) (j-i) *
        (f i * g j * D s a (atPt x h i) (j-i))‖ ≤
      2 * T r ^ 3 * T s ^ 3 * T t ^ 3 * B^4 * (C * P^(-(1:ℝ)/8)) / ((r:ℝ)*s*t) := by
  have hw := Per.mul hrt ((M_per r a).off x 0) ((D_per t a).rev x h)
  have h₁ := T_nonneg r
  have h₂ := T_nonneg t
  have hM : mass (r*t) (fun i j => off x 0 (M r a) i j * rev x h (D t a) i j) ≤
      2 * T r ^ 3 * T t ^ 3 * ((r*t:ℕ):ℝ)^3 := by
    apply (mass_mul hrt ((M_per r a).off x 0) ((D_per t a).rev x h)).trans
    refine (mul_le_mul (mass_fixed hb har x) ((mass_rev (D_per t a) x hht).trans (D_mass hb hat))
      (mass_nonneg _ _) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul]; ring
  rw [mul_right_comm r s t] at hi hj
  have he := iterate hb hc hs hP has hhs (Nat.coprime_mul_iff_left.mpr ⟨hrs,hst.symm⟩)
    hsf hr hw hM (by positivity) x hi hj f g hf hg
  simp only [off,rev,atPt,zero_smul,add_zero,Nat.cast_mul] at he
  refine he.trans_eq ?_
  ring

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
