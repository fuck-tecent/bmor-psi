import Conjectures.Goldbach.Ogp12FactorWeighted.FwPGrid

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma hit_cast {p : ℕ} {h : ℤ} (hh : h.natAbs.Coprime p)
    (a : ℕ) (x i j : Point) :
    D p a (atPt x h i) (j-i) =
      hit ((h:ZMod p)^2 * (a:ZMod p)) (red p (atPt x h i)) (red p (atPt x h j)) := by
  have he : red p (atPt x h j) - red p (atPt x h i) = (h:ZMod p) • red p (j-i) := by
    rw [red_pt,red_pt,red_sub,smul_sub,add_sub_add_left_eq_sub]
  rw [D, M, hit, he, N_smul, mul_left_comm (N (red p _)) ((h:ZMod p)^2)]
  simp only [((unit_cast hh).pow 2).mul_right_inj]

lemma prime_bound {q p a : ℕ} [NeZero q] [Fact p.Prime] {h : ℤ} {W : Kernel}
    {C P B R : ℝ} (hc : 0 ≤ C) (hs : Spec C) (hP : 0 < P) (hp : 2 < p) (hl : P ≤ (p:ℝ))
    (ha : a.Coprime p) (hh : h.natAbs.Coprime p) (hqp : q.Coprime p)
    (hw : Per q W) (hm : mass q W ≤ R * (q:ℝ)^3) (hR : 0 ≤ R)
    (x : Point) {I J : Finset Point} (hi : Grid I B (q*p)) (hj : Grid J B (q*p))
    (f g : Point → ℂ) (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) (hg : ∀ j ∈ J, ‖g j‖ ≤ 1) :
    ‖∑ i ∈ I, ∑ j ∈ J, W i j * (f i * g j * off x h (D p a) i j)‖ ≤
      R * B^4 * (C * P^(-(1:ℝ)/8)) / ((q:ℝ)*p) := by
  have hu : (h:ZMod p)^2 * (a:ZMod p) ≠ 0 := mul_ne_zero ((unit_cast hh).pow 2).ne_zero
    ((ZMod.isUnit_iff_coprime _ _).mpr ha).ne_zero
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine le_trans (norm_blocks hw I J _ (L := ((B / ((q*p:ℕ):ℝ))^2)^2 * (p:ℝ)^3 *
    (C * (p:ℝ)^(-(1:ℝ)/8))) ?_) ?_
  · intro u v
    simp only [off, hit_cast hh]
    exact lifted hc hs hp (sq_nonneg (B / ((q*p:ℕ):ℝ))) _ hu (I.filter (fun i => red q i = u)) (J.filter (fun j => red q j = v)) (fun i => red p (atPt x h i)) (fun j => red p (atPt x h j)) f g
      (fun i hu => hf i (mem_filter.mp hu).1) (fun j hv => hg j (mem_filter.mp hv).1)
      (hi.lift x hqp hh u) (hj.lift x hqp hh v)
  · have hr := Real.rpow_le_rpow_of_nonpos hP hl (by norm_num : -(1:ℝ)/8 ≤ 0)
    refine le_trans (mul_le_mul hm (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr hc) (by positivity)) (by positivity) (by positivity)) ?_
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
