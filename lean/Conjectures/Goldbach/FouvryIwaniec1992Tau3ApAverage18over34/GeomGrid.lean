import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomBump

/-!
Counting grid points in a translate of the short arc supporting the trapezoid.
The integer lift of a residue also works for the thin inverse-pair bound.
-/

noncomputable section
open Finset

namespace Dwork.Tau.Mean.Geom
namespace Trapezoid

variable {M : ℝ} {q : ℕ}

theorem card_interval {a b : ℝ} (h : a ≤ b) :
    ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b-a+1 := by
  rw [Int.card_Icc]
  by_cases hh : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hh]
    push_cast
    linarith [Int.floor_le b, Int.le_ceil a]
  · rw [Int.toNat_eq_zero.mpr (by omega), Nat.cast_zero]
    linarith

def rep (q : ℕ) (x : ℝ) (d : ℕ) : ℤ :=
  d - (q:ℤ) * round ((d:ℝ)/q + x)

theorem rep_cast (x : ℝ) (d : ℕ) : (rep q x d : ZMod q) = d := by
  unfold rep
  push_cast
  rw [ZMod.natCast_self, zero_mul, sub_zero]

theorem rep_bound (hM : 16 ≤ M) (hq : 0 < q) {x : ℝ} {d : ℕ}
    (hd : g M ((d:ℝ)/q + x) ≠ 0) :
    |(rep q x d:ℝ) + q*x| ≤ 5 * q / M := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have t := mul_le_mul_of_nonneg_right (g_support hM hd) hq'.le
  rw [← abs_of_pos hq' (a := (q:ℝ))] at t
  unfold rep
  push_cast
  convert t using 1
  · rw [← abs_mul]
    congr 1
    simp only [abs_of_pos hq']
    field_simp
    ring
  · rw [abs_of_pos hq',div_mul_eq_mul_div]

private theorem support_card (hM : 16 ≤ M) (hq : 0 < q) (x : ℝ) :
    (((range q).filter fun d : ℕ => g M ((d:ℝ)/q+x) ≠ 0).card : ℝ) ≤ 10 * q / M + 1 := by
  have hp : 0 < M := by linarith
  let R : ℝ := 5 * q / M
  have hr : 0 ≤ R := by unfold R; positivity
  let s := (range q).filter fun d : ℕ => g M ((d:ℝ)/q+x) ≠ 0
  have hinj : Set.InjOn (rep q x) ↑s := by
    intro i hi j hj hij
    have h := congrArg (fun t : ℤ => (t : ZMod q).val) hij
    change (rep q x i : ZMod q).val = (rep q x j : ZMod q).val at h
    rwa [rep_cast, rep_cast, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] at h
  have hsub : Set.MapsTo (rep q x) ↑s ↑(Icc ⌈-R-q*x⌉ ⌊R-q*x⌋) := by
    intro i hi
    have he : |(rep q x i:ℝ) + q*x| ≤ R := rep_bound hM hq (mem_filter.mp hi).2
    rw [abs_le] at he
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  refine (Nat.cast_le.mpr (card_le_card_of_injOn _ hsub hinj)).trans ?_
  refine (card_interval (show -R-q*x ≤ R-q*x by linarith)).trans_eq ?_
  unfold R
  ring

theorem f_by_g (hM : 16 ≤ M) (x : ℝ) : |f M x| ≤ g M x + 8 / M := by
  have hp : 0 < M := by linarith
  have hh := g_nonneg M x
  unfold g at *
  rw [abs_le]
  constructor <;> linarith [show 0 < 8 / M by positivity]

theorem sum_g_grid (hM : 16 ≤ M) (hq : 0 < q) (x : ℝ) :
    (∑ d ∈ range q, g M ((d:ℝ)/q + x)) ≤ 10 * q / M + 1 := by
  rw [← sum_filter_of_ne (p := fun d : ℕ => g M ((d:ℝ)/q+x) ≠ 0) (fun _ _ ht => ht)]
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => g_le_one M _)) ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact support_card hM hq x

theorem cast_abs (c : ℤ) : (c.natAbs:ℝ) = |(c:ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem sum_units [NeZero q] (F : ℕ → ℝ) :
    (∑ d ∈ units q, F d) = ∑ u : (ZMod q)ˣ, F (u : ZMod q).val := by
  symm
  refine sum_bij (fun u _ => (u : ZMod q).val) (fun u _ =>
    mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩)
      ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ he => Units.ext (ZMod.val_injective q he)
  · intro d hd
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    refine ⟨ZMod.unitOfCoprime d hc, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp hd)]

theorem inv_congr [NeZero q] (u : (ZMod q)ˣ) :
    ((u : ZMod q).val.gcdA q : ZMod q) = ↑(u⁻¹) := by
  let d := (u : ZMod q).val
  have ha : (d.gcd q : ZMod q) = (d : ZMod q) * (d.gcdA q : ZMod q) + q * (d.gcdB q : ZMod q) := by
    have h := congrArg (fun z : ℤ => (z : ZMod q)) (Nat.gcd_eq_gcd_ab d q)
    push_cast at h
    exact h
  rw [(ZMod.val_coe_unit_coprime u).gcd_eq_one, Nat.cast_one, ZMod.natCast_self,
    zero_mul, add_zero, ZMod.natCast_zmod_val] at ha
  exact u.isUnit.mul_left_cancel (ha.symm.trans (Units.mul_inv u).symm)

theorem f_congr [NeZero q] {z w : ℤ} (h : (z : ZMod q) = w) (M t : ℝ) :
    f M ((z:ℝ)/q+t) = f M ((w:ℝ)/q+t) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z w q).mp h
  have hk' : (w:ℝ) - z = q * (k:ℝ) := by exact_mod_cast hk
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have he : (w:ℝ)/q+t = (z:ℝ)/q+t + k • (1:ℝ) := by
    rw [zsmul_eq_mul, mul_one, show (w:ℝ) = z+q*(k:ℝ) by linarith]
    field_simp
    ring
  rw [he, (f_periodic M).zsmul k _]

theorem f_inv [NeZero q] (M t : ℝ) (u : (ZMod q)ˣ) :
    f M (((u : ZMod q).val.gcdA q : ℝ)/q + t) =
      f M ((((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ)/q + t) := by
  simpa only [Int.cast_natCast] using
    f_congr (q := q) (w := ((u⁻¹ : (ZMod q)ˣ) : ZMod q).val)
      (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact inv_congr u :
        ((u : ZMod q).val.gcdA q : ZMod q) = _) M t

end Trapezoid

open Trapezoid
variable {M : ℝ}

theorem sum_abs_grid (hM : 16 ≤ M) (c : ℕ) (x : ℝ) :
    (∑ d ∈ range c, |f M ((d:ℝ)/c + x)|) ≤ 50*(1+(c:ℝ)/M) := by
  have hp : 0 < M := by linarith
  rcases c.eq_zero_or_pos with rfl | hc
  · norm_num
  refine le_trans (sum_le_sum fun _ _ => f_by_g hM _) ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  refine le_trans (add_le_add_left (sum_g_grid hM hc x) _) ?_
  have h : 0 ≤ (c:ℝ) / M := by positivity
  field_simp
  linarith


namespace Trapezoid

theorem orient (M x : ℝ) (c : ℤ) :
    ∃ t : ℝ, ∀ y : ℝ, f M (y / c + x) = f M (y / c.natAbs + t) := by
  rcases le_total 0 (c : ℝ) with h | h
  · exact ⟨x, fun _ => by rw [cast_abs, abs_of_nonneg h]⟩
  refine ⟨-x, fun y => ?_⟩
  rw [cast_abs, abs_of_nonpos h, div_neg, ← neg_add, f_even]

theorem unit_grid (hM : 16 ≤ M) (q : ℕ) [NeZero q] (x : ℝ) :
    (∑ u : (ZMod q)ˣ, |f M (((u : ZMod q).val : ℝ)/q+x)|) ≤ 50*(1+(q:ℝ)/M) := by
  rw [← sum_units (q := q) (fun d : ℕ => |f M ((d:ℝ)/q+x)|)]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
    (sum_abs_grid hM _ _)

theorem f_absden (M y : ℝ) (c : ℤ) :
    f M (y/c) = f M (y/c.natAbs) := by
  rw [cast_abs]
  rcases le_total 0 (c:ℝ) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, div_neg, f_even]

theorem lam_units (M : ℝ) (c : ℤ) [NeZero c.natAbs] :
    lam M c = ∑ u : (ZMod c.natAbs)ˣ,
      f M (((u : ZMod c.natAbs).val : ℝ)/c.natAbs) *
      f M (((↑u⁻¹ : ZMod c.natAbs).val : ℝ)/c.natAbs) := by
  rw [lam, sum_units]
  refine sum_congr rfl fun u _ => ?_
  rw [f_absden M _ c, f_absden M _ c, neg_div, f_even]
  have e := f_inv M 0 u
  rw [add_zero, add_zero] at e
  rw [e]

end Trapezoid

theorem f_grid_neg (hM : 16 ≤ M) {c : ℤ} (hc : c ≠ 0) (x : ℝ) :
    (∑ d ∈ units c.natAbs, |f M (-(d:ℝ)/(c:ℝ) + x)|) ≤ 50*(1+|(c:ℝ)|/M) := by
  have : NeZero c.natAbs := ⟨(Int.natAbs_pos.mpr hc).ne'⟩
  obtain ⟨t,he⟩ := orient M x c
  rw [sum_units, ← cast_abs]
  simp_rw [he, neg_div, show ∀ z : ℝ, f M (-z+t) = f M (z + -t) by
    intro z; rw [← f_even M (-z+t), neg_add, neg_neg]]
  exact unit_grid hM _ _

theorem f_grid_inv (hM : 16 ≤ M) {c : ℤ} (hc : c ≠ 0) (x : ℝ) :
    (∑ d ∈ units c.natAbs, |f M ((d.gcdA c.natAbs:ℝ)/(c:ℝ) + x)|) ≤ 50*(1+|(c:ℝ)|/M) := by
  have : NeZero c.natAbs := ⟨(Int.natAbs_pos.mpr hc).ne'⟩
  obtain ⟨t,he⟩ := orient M x c
  rw [sum_units, ← cast_abs]
  simp_rw [he, f_inv]
  refine le_trans (le_of_eq ?_) (unit_grid hM c.natAbs t)
  exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)

end Dwork.Tau.Mean.Geom
