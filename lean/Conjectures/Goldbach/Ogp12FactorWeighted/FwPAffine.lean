import Conjectures.Goldbach.Ogp12FactorWeighted.FwPMask

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

def atPt (x : Point) (h : ℤ) (u : Point) : Point := x + h • u

def off (x : Point) (h : ℤ) (W : Kernel) : Kernel := fun i j => W (atPt x h i) (j-i)
def rev (x : Point) (h : ℤ) (W : Kernel) : Kernel := fun i j => W (atPt x h j) (j-i)

lemma red_pt (q : ℕ) (x : Point) (h : ℤ) (i : Point) :
    red q (atPt x h i) = red q x + (h : ZMod q) • red q i := by
  rw [atPt,red_add,red_smul]

lemma unit_cast {q : ℕ} {h : ℤ} (hh : h.natAbs.Coprime q) : IsUnit (h : ZMod q) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hh
  rcases le_total 0 h with he|he
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg he] at hu
    exact hu
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos he, Int.cast_neg] at hu
    simpa using hu.neg

lemma smul_inj {q : ℕ} {h : ℤ} (hh : h.natAbs.Coprime q) {u v : V q}
    (hu : (h : ZMod q) • u = (h : ZMod q) • v) : u = v := by
  have hj := unit_cast hh
  ext
  · exact hj.mul_right_inj.mp (congrArg Prod.fst hu)
  · exact hj.mul_right_inj.mp (congrArg Prod.snd hu)

lemma pinj {q : ℕ} {h : ℤ} {x i j : Point} (hh : h.natAbs.Coprime q)
    (he : red q (atPt x h i) = red q (atPt x h j)) : red q i = red q j := by
  rw [red_pt,red_pt] at he
  exact smul_inj hh (add_left_cancel he)

lemma Per.off {q : ℕ} {W : Kernel} (hw : Per q W) (x : Point) (h : ℤ) :
    Per q (off x h W) := by
  intro i j i' j' hi hj
  exact hw (by rw [red_pt, red_pt, hi]) (by rw [red_sub, red_sub, hi, hj])

lemma Per.rev {q : ℕ} {W : Kernel} (hw : Per q W) (x : Point) (h : ℤ) :
    Per q (rev x h W) := by
  intro i j i' j' hi hj
  exact hw (by rw [red_pt, red_pt, hj]) (by rw [red_sub, red_sub, hi, hj])

lemma mass_push {q : ℕ} [NeZero q] {W : Kernel} (hw : Per q W)
    (U Vv : Point → Point → Point)
    (hinj : ∀ {i j i' j' : Point}, red q (U i j) = red q (U i' j') →
      red q (Vv i j) = red q (Vv i' j') → red q i = red q i' ∧ red q j = red q j') :
    mass q (fun i j => W (U i j) (Vv i j)) ≤ mass q W := by
  let f : V q × V q → V q × V q := fun t =>
    (red q (U (rep t.1) (rep t.2)), red q (Vv (rep t.1) (rep t.2)))
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    simpa only [red_rep, Prod.mk.injEq] using hinj h₁ h₂
  have hs := sum_le_map f hf (fun t => ‖W (rep t.1) (rep t.2)‖) (fun _ => norm_nonneg _)
  conv_lhs at hs => rw [Fintype.sum_prod_type]
  conv_rhs at hs => rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) hs
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact congrArg norm (hw (red_rep _).symm (red_rep _).symm)

lemma mass_off {q : ℕ} [NeZero q] {W : Kernel} (hw : Per q W)
    (x : Point) {h : ℤ} (hh : h.natAbs.Coprime q) :
    mass q (off x h W) ≤ mass q W := by
  refine mass_push hw (fun i _ => atPt x h i) (fun i j => j-i) ?_
  intro i j i' j' hu hv
  have hi := pinj hh hu
  rw [red_sub, red_sub,hi] at hv
  exact ⟨hi,sub_left_inj.mp hv⟩

lemma mass_rev {q : ℕ} [NeZero q] {W : Kernel} (hw : Per q W)
    (x : Point) {h : ℤ} (hh : h.natAbs.Coprime q) :
    mass q (rev x h W) ≤ mass q W := by
  refine mass_push hw (fun _ j => atPt x h j) (fun i j => j-i) ?_
  intro i j i' j' hu hv
  have hj := pinj hh hu
  rw [red_sub,red_sub,hj] at hv
  exact ⟨sub_right_inj.mp hv,hj⟩

lemma mass_fixed {q a : ℕ} [NeZero q] (hc : CircleBound) (ha : a.Coprime q) (x : Point) :
    mass q (off x 0 (M q a)) ≤ T q ^ 3 * (q:ℝ)^3 := by
  calc
    _ ≤ ∑ _ : V q, (T q ^ 3 * (q:ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      have hs := sum_le_map (fun j : V q => j-i) sub_left_injective
        (fun y => ‖M q a x (rep y)‖) (fun _ => norm_nonneg _)
      refine le_trans (le_of_eq ?_) (hs.trans (M_row hc ha x))
      refine sum_congr rfl fun j _ => ?_
      simp only [off,atPt,zero_smul,add_zero,M_norm,red_sub,red_rep]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, cardV, Nat.cast_pow]; ring

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
