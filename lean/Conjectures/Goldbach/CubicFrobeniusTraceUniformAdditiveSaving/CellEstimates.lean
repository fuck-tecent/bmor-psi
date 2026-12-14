import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EisensteinRing
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.CubicCharacter
import Conjectures.Goldbach.TypeIiSpacingBound
import Conjectures.Goldbach.ReciprocalChordSum

/- EisIso.Cell -/
section

open HeathBrown2001 Finset

noncomputable section
namespace CubicTrace

def cubicCell (X : ℕ) (a : ℝ) (x y : ℤ) : ℂ :=
  let z : EisInt := ⟨x, y⟩
  if z.norm ≤ (X : ℤ) then
    z.chi3 * Complex.exp (((2 * Real.pi * a * (z.norm : ℝ) : ℝ) : ℂ) * Complex.I)
  else 0

def cubicDisk (M X : ℕ) (a : ℝ) : ℂ :=
  ∑ y ∈ Icc (-(2 * (M : ℤ) ^ 8)) (2 * (M : ℤ) ^ 8),
    ∑ x ∈ Icc (-(2 * (M : ℤ) ^ 8)) (2 * (M : ℤ) ^ 8), cubicCell X a x y

end CubicTrace
end

end

/- EisIso.Complete -/
section

open HeathBrown2001 Finset

noncomputable section
namespace CubicTrace
namespace Lattice

def phase (a : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)

def weight (a : ℝ) (z : EisInt) : ℂ := z.chi3 * phase a z.norm

lemma phase_norm (a : ℝ) (n : ℤ) : ‖phase a n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma weight_norm (a : ℝ) (z : EisInt) : ‖weight a z‖ ≤ 1 := by
  rw [weight, norm_mul, phase_norm, mul_one]
  rw [EisInt.chi3]
  split
  · exact norm_chi3Mod2_le _
  · rw [norm_zero]
    exact zero_le_one

lemma phase_congr {q : ℕ} (hq : 0 < q) (p : ℤ) {s t : ℤ}
    (h : s ≡ t [ZMOD (q : ℤ)]) :
    phase ((p : ℝ) / q) s = phase ((p : ℝ) / q) t := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have hs : s = t + q * k := by omega
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [hs, phase, phase, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨p * k, ?_⟩
  push_cast
  field_simp

lemma primary_mul_iff {u : EisInt} (hu : u.IsPrimary) (z : EisInt) :
    (u * z).IsPrimary ↔ z.IsPrimary := by
  have ha : u.a ≡ 1 [ZMOD 3] := hu.1
  have hb : u.b ≡ 0 [ZMOD 3] := hu.2
  have hx : (u * z).a ≡ z.a [ZMOD 3] := by
    simpa only [one_mul, zero_mul, sub_zero, EisInt.mul_a] using
      (ha.mul_right z.a).sub (hb.mul_right z.b)
  have hy : (u * z).b ≡ z.b [ZMOD 3] := by
    simpa only [one_mul, zero_mul, add_zero, sub_zero, EisInt.mul_b] using
      ((ha.mul_right z.b).add (hb.mul_right z.a)).sub (hb.mul_right z.b)
  rw [EisInt.IsPrimary, EisInt.IsPrimary, hx.eq, hy.eq]

lemma chi_mul_left {u : EisInt} (hu : u.IsPrimary) (z : EisInt) :
    (u * z).chi3 = u.chi3 * z.chi3 := by
  simp only [EisInt.chi3, primary_mul_iff hu, hu, ite_true]
  split
  · exact EisInt.chi3Mod2_mul _ _
  · exact (mul_zero _).symm

def residue (m : ℕ) (z : EisInt) : ZMod m × ZMod m := ((z.a : ZMod m), (z.b : ZMod m))

def lift {m : ℕ} (v : ZMod m × ZMod m) : EisInt := ⟨v.1.val, v.2.val⟩

lemma residue_lift {m : ℕ} [NeZero m] (v : ZMod m × ZMod m) :
    residue m (lift v) = v := by
  simp only [residue, lift, Int.cast_natCast, ZMod.natCast_zmod_val, Prod.mk.eta]

lemma residue_mul {m : ℕ} {z w : EisInt} (h : residue m z = residue m w) (u : EisInt) :
    residue m (u * z) = residue m (u * w) := by
  have ha : (z.a : ZMod m) = (w.a : ZMod m) := congrArg Prod.fst h
  have hb : (z.b : ZMod m) = (w.b : ZMod m) := congrArg Prod.snd h
  simp only [residue, EisInt.mul_a, EisInt.mul_b, Int.cast_add, Int.cast_sub,
    Int.cast_mul, ha, hb]

lemma residue_norm_one {m : ℕ} {u : EisInt} (hu : (m : ℤ) ∣ u.norm - 1) (z : EisInt) :
    residue m (u.conj * (u * z)) = residue m z := by
  have h : (u.norm : ZMod m) = 1 := by
    simpa only [Int.cast_one] using
      ((ZMod.intCast_eq_intCast_iff_dvd_sub (1 : ℤ) u.norm m).mpr hu).symm
  rw [← mul_assoc, mul_comm u.conj, EisInt.mul_conj, EisInt.intCast_eq]
  simp only [residue, EisInt.mul_a, EisInt.mul_b, Int.cast_mul, h,
    zero_mul, one_mul, add_zero, sub_zero]

def residuePerm {m : ℕ} [NeZero m] (u : EisInt) (hu : (m : ℤ) ∣ u.norm - 1) :
    (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun v := residue m (u * lift v)
  invFun v := residue m (u.conj * lift v)
  left_inv v := by
    dsimp only
    rw [residue_mul (residue_lift _) u.conj, residue_norm_one hu, residue_lift]
  right_inv v := by
    have hc : (m : ℤ) ∣ u.conj.norm - 1 := by rw [EisInt.norm_conj]; exact hu
    have hr := residue_norm_one hc (lift v)
    rw [EisInt.conj_conj, residue_lift] at hr
    dsimp only
    rw [residue_mul (residue_lift _) u]
    exact hr

lemma weight_congr {q : ℕ} (hq : 0 < q) (p : ℤ) {z w : EisInt}
    (h : residue (6 * q) z = residue (6 * q) w) :
    weight ((p : ℝ) / q) z = weight ((p : ℝ) / q) w := by
  have ha := (ZMod.intCast_eq_intCast_iff z.a w.a (6 * q)).mp (congrArg Prod.fst h)
  have hb := (ZMod.intCast_eq_intCast_iff z.b w.b (6 * q)).mp (congrArg Prod.snd h)
  have hd : (q : ℤ) ∣ ((6 * q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact dvd_mul_left _ _
  have hd2 : (2 : ℤ) ∣ ((6 * q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact dvd_mul_of_dvd_left (by decide) _
  have hd3 : (3 : ℤ) ∣ ((6 * q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact dvd_mul_of_dvd_left (by decide) _
  have hnorm : z.norm ≡ w.norm [ZMOD (q : ℤ)] :=
    (((ha.pow 2).sub (ha.mul hb)).add (hb.pow 2)).of_dvd hd
  have hp : z.IsPrimary ↔ w.IsPrimary := by
    rw [EisInt.IsPrimary, EisInt.IsPrimary, (ha.of_dvd hd3).eq, (hb.of_dvd hd3).eq]
  have hc := EisInt.chi3Mod2_eq_of_mod2 (x := z) (y := w)
    (ha.of_dvd hd2).eq (hb.of_dvd hd2).eq
  rw [weight, weight, phase_congr hq p hnorm, EisInt.chi3, EisInt.chi3, hc]
  simp only [hp]

lemma weight_mul {q : ℕ} (hq : 0 < q) (p : ℤ) {u : EisInt} (hu : u.IsPrimary)
    (hd : ((6 * q : ℕ) : ℤ) ∣ u.norm - 1) (z : EisInt) :
    weight ((p : ℝ) / q) (u * z) = u.chi3 * weight ((p : ℝ) / q) z := by
  have h : (1 : ℤ) ≡ u.norm [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr (dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hd)
  have hn : (u * z).norm ≡ z.norm [ZMOD (q : ℤ)] := by
    rw [EisInt.norm_mul]
    simpa only [one_mul] using h.symm.mul_right z.norm
  rw [weight, weight, chi_mul_left hu, phase_congr hq p hn, mul_assoc]

lemma complete_sum {q : ℕ} [NeZero (6 * q)] (hq : 0 < q) (p : ℤ) :
    ∑ v : ZMod (6 * q) × ZMod (6 * q), weight ((p : ℝ) / q) (lift v) = 0 := by
  obtain ⟨u, hu, hc, hd⟩ := exists_primary_norm_one q hq
  let F := fun v : ZMod (6 * q) × ZMod (6 * q) => weight ((p : ℝ) / q) (lift v)
  have hS : ∑ v, F v = EisInt.zeta3 * ∑ v, F v := by
    conv_lhs => rw [← (residuePerm u hd).sum_comp F]
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    change weight _ (lift (residue _ (u * lift v))) = _ * weight _ (lift v)
    rw [weight_congr hq p (residue_lift _), weight_mul hq p hu hd, hc]
  exact by_contra fun hn => EisInt.zeta3_ne_one (mul_right_cancel₀ hn (hS.symm.trans (one_mul _).symm))

lemma complete_translate {q : ℕ} [NeZero (6 * q)] (hq : 0 < q) (p x y : ℤ) :
    ∑ v : ZMod (6 * q) × ZMod (6 * q),
      weight ((p : ℝ) / q) ⟨x + (v.1.val : ℤ), y + (v.2.val : ℤ)⟩ = 0 := by
  let e := Equiv.addLeft (residue (6 * q) ⟨x, y⟩)
  rw [← complete_sum hq p]
  conv_rhs => rw [← Equiv.sum_comp e (fun v => weight ((p : ℝ) / q) (lift v))]
  refine sum_congr rfl (fun v _ => weight_congr hq p ?_)
  rw [residue_lift]
  change _ = residue (6 * q) ⟨x, y⟩ + v
  apply Prod.ext <;> simp only [residue, Int.cast_add, Int.cast_natCast,
    ZMod.natCast_zmod_val, Prod.fst_add, Prod.snd_add]

end Lattice
end CubicTrace
end

end

/- EisIso.Slice -/
section

open HeathBrown2001 Finset

namespace CubicTrace

theorem eis_slice (X : ℕ) (l u y : ℤ) :
    ∃ a b : ℤ, l ≤ a ∧ b ≤ u ∧ ∀ x : ℤ,
      (l ≤ x ∧ x ≤ u ∧ (⟨x, y⟩ : EisInt).norm ≤ (X : ℤ)) ↔ a ≤ x ∧ x ≤ b := by
  let S := (Icc l u).filter (fun x => (⟨x, y⟩ : EisInt).norm ≤ (X : ℤ))
  have mem (x : ℤ) :
      x ∈ S ↔ l ≤ x ∧ x ≤ u ∧ (⟨x, y⟩ : EisInt).norm ≤ (X : ℤ) := by
    simp only [S, mem_filter, mem_Icc, and_assoc]
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    obtain ⟨hal, _, ha⟩ := (mem a).mp (min'_mem S hS)
    obtain ⟨_, hbu, hb⟩ := (mem b).mp (max'_mem S hS)
    refine ⟨a, b, hal, hbu, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact ⟨min'_le S x ((mem x).mpr h), le_max' S x ((mem x).mpr h)⟩
    · obtain ⟨hax, hxb⟩ := h
      refine ⟨hal.trans hax, hxb.trans hbu, ?_⟩
      simp only [EisInt.norm] at ha hb ⊢
      by_cases hy : y ≤ x + b
      · have ht := mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hy)
        nlinarith only [hb, ht]
      · have ht := mul_nonneg (sub_nonneg.mpr hax) (show 0 ≤ y - (x + a) by omega)
        nlinarith only [ha, ht]
  · refine ⟨max l (u + 1), u, le_max_left _ _, le_rfl, fun x => ?_⟩
    rw [← mem]
    exact ⟨fun h => (hS ⟨x, h⟩).elim, fun h => by omega⟩

theorem eis_slice_sum (X : ℕ) (l u y : ℤ) :
    ∃ a b : ℤ, l ≤ a ∧ b ≤ u ∧ ∀ f : ℤ → ℂ,
      (∑ x ∈ Icc l u, if (⟨x,y⟩ : EisInt).norm ≤ (X : ℤ) then f x else 0)
        = ∑ x ∈ Icc a b, f x := by
  obtain ⟨a, b, ha, hb, he⟩ := eis_slice X l u y
  refine ⟨a, b, ha, hb, fun f => ?_⟩
  have set_eq : (Icc l u).filter (fun x => (⟨x, y⟩ : EisInt).norm ≤ (X : ℤ))
      = Icc a b := by
    ext x
    simp only [mem_filter, mem_Icc, and_assoc, he]
  rw [← set_eq, sum_filter]

end CubicTrace

end

/- EisIso.Variation -/
section

open HeathBrown2001 Finset

noncomputable section
namespace CubicTrace
namespace Lattice

def side (M : ℕ) := Icc (-(2 * (M : ℤ) ^ 8)) (2 * (M : ℤ) ^ 8)

def quad (x y : ℤ) := (⟨x, y⟩ : EisInt).norm

lemma quad_comm (x y : ℤ) : quad x y = quad y x := by
  simp only [quad, EisInt.norm]
  ring

lemma side_count {M : ℕ} (hM : 1 ≤ M) :
    ((side M).card : ℝ) ≤ 5 * (M : ℝ) ^ 8 := by
  have hm : 1 ≤ (M : ℤ) ^ 8 := one_le_pow₀ (by exact_mod_cast hM)
  have h : ((side M).card : ℤ) ≤ 5 * (M : ℤ) ^ 8 := by
    rw [side, Int.card_Icc]
    omega
  exact_mod_cast h

lemma phase_sub (β : ℝ) (s t : ℤ) :
    ‖phase β s - phase β t‖ ≤ 8 * |β| * |(s : ℝ) - t| := by
  let d := 2 * Real.pi * β * ((s : ℝ) - t)
  have he : phase β s = Complex.exp (Complex.I * (d : ℂ)) * phase β t := by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    unfold d
    push_cast
    ring
  rw [he, ← sub_one_mul, norm_mul, phase_norm, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs]
  unfold d
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _))
    (abs_nonneg _)

lemma quad_step {M : ℕ} (hM : 1 ≤ M) {x y : ℤ}
    (hx : x ∈ side M) (hy : y ∈ side M) :
    |(quad x y : ℝ) - quad (x+1) y| ≤ 7 * (M : ℝ) ^ 8 := by
  have hm : 1 ≤ (M : ℤ) ^ 8 := one_le_pow₀ (by exact_mod_cast hM)
  replace hx := mem_Icc.mp hx
  replace hy := mem_Icc.mp hy
  have hs : quad x y - quad (x+1) y = y - 2*x - 1 := by
    simp only [quad, EisInt.norm]
    ring
  have hi : |quad x y - quad (x+1) y| ≤ 7 * (M : ℤ) ^ 8 := by
    rw [hs, abs_le]
    constructor <;> omega
  exact_mod_cast hi

lemma phase_step {M : ℕ} (hM : 1 ≤ M) {x y : ℤ} (hx : x ∈ side M)
    (hy : y ∈ side M) (β : ℝ) :
    ‖phase β (quad x y) - phase β (quad (x + 1) y)‖ ≤
      56 * (M : ℝ) ^ 8 * |β| := by
  refine (phase_sub _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (quad_step hM hx hy) (by positivity : 0 ≤ 8 * |β|)).trans ?_
  exact le_of_eq (by ring)

lemma sum_shift_int (g : ℤ → ℂ) {l u : ℤ} (h : l ≤ u) :
    ∑ x ∈ Icc l u, (g (x + 1) - g x) = g (u + 1) - g l := by
  have his : (Icc l u).image (fun x => x + 1) = Icc (l+1) (u+1) := by
    ext x
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      omega
    · intro hx
      exact ⟨x-1, by omega, by omega⟩
  have hil : insert l (Icc (l+1) (u+1)) = Icc l (u+1) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  have hir : insert (u+1) (Icc l u) = Icc l (u+1) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  have he : g l + ∑ x ∈ Icc l u, g (x+1) = g (u+1) + ∑ x ∈ Icc l u, g x := by
    have hs : ∑ x ∈ Icc l u, g (x+1) = ∑ x ∈ Icc (l+1) (u+1), g x := by
      rw [← his, sum_image]
      intro i _ j _ hij
      exact add_right_cancel hij
    have hul : l ∉ Icc (l+1) (u+1) := by simp
    have hur : u+1 ∉ Icc l u := by simp
    rw [hs, ← sum_insert hul, ← sum_insert hur, hil, hir]
  rw [sum_sub_distrib]
  linear_combination he

lemma step_weighted_sum (f g : ℤ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ = 1)
    (l u : ℤ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ i ∈ Icc l u, ‖g i - g (i+1)‖ ≤ L) :
    ‖(∑ i ∈ Icc l u, f (i+1) * g i) - ∑ i ∈ Icc l u, f i * g i‖ ≤
      2 + ((Icc l u).card : ℝ) * L := by
  by_cases hlu : l ≤ u
  · have he : (∑ i ∈ Icc l u, f (i+1) * g i) - ∑ i ∈ Icc l u, f i * g i =
        (f (u+1) * g (u+1) - f l * g l) + ∑ i ∈ Icc l u, f (i+1) * (g i - g (i+1)) := by
      rw [← sum_shift_int (fun i => f i * g i) hlu, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    refine add_le_add ((norm_sub_le _ _).trans ?_) ?_
    · rw [norm_mul, norm_mul, hg, hg, mul_one, mul_one]
      linarith only [hf (u+1), hf l]
    · calc
        _ ≤ ∑ _i ∈ Icc l u, L := by
          refine norm_sum_le_of_le _ (fun i hi => ?_)
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (h i hi)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hlu), sum_empty, sum_empty, sub_zero, norm_zero]
    positivity

def row (M X : ℕ) (β : ℝ) (f : ℤ → ℂ) (y : ℤ) : ℂ :=
  ∑ x ∈ side M, if quad x y ≤ (X : ℤ) then f x * phase β (quad x y) else 0

lemma row_step {M : ℕ} (hM : 1 ≤ M) (X : ℕ) (β : ℝ)
    (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {y : ℤ} (hy : y ∈ side M) :
    ‖row M X β (fun x => f (x+1)) y - row M X β f y‖ ≤
      2 + 280 * (M : ℝ) ^ 16 * |β| := by
  obtain ⟨l, u, hl, hu, he⟩ := eis_slice_sum X (-(2 * (M : ℤ)^8)) (2 * (M : ℤ)^8) y
  have hsub : Icc l u ⊆ side M := Icc_subset_Icc hl hu
  have hc : ((Icc l u).card : ℝ) ≤ 5 * (M : ℝ) ^ 8 :=
    le_trans (Nat.cast_le.mpr (card_le_card hsub)) (side_count hM)
  change ‖(∑ x ∈ Icc _ _, if (⟨x, y⟩ : EisInt).norm ≤ (X : ℤ) then
       f (x+1) * phase β (quad x y) else 0) - (∑ x ∈ Icc _ _,
       if (⟨x, y⟩ : EisInt).norm ≤ (X : ℤ) then f x * phase β (quad x y) else 0)‖ ≤ _
  rw [he, he]
  refine (step_weighted_sum f (fun x => phase β (quad x y)) hf
    (fun _ => phase_norm _ _) l u (56 * (M : ℝ)^8 * |β|) (by positivity)
    (fun x hx => phase_step hM (hsub hx) hy β)).trans ?_
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
  exact le_of_eq (by ring)

def disk (M X : ℕ) (β : ℝ) (f : ℤ → ℤ → ℂ) : ℂ :=
  ∑ y ∈ side M, row M X β (fun x => f x y) y

def step (M : ℕ) (β : ℝ) : ℝ := 5 * (M : ℝ)^8 * (2 + 280 * (M : ℝ)^16 * |β|)

lemma disk_step_x {M : ℕ} (hM : 1 ≤ M) (X : ℕ) (β : ℝ)
    (f : ℤ → ℤ → ℂ) (hf : ∀ x y, ‖f x y‖ ≤ 1) :
    ‖disk M X β (fun x y => f (x+1) y) - disk M X β f‖ ≤ step M β := by
  unfold disk
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _y ∈ side M, (2 + 280 * (M : ℝ)^16 * |β|) :=
      norm_sum_le_of_le _ (fun y hy => row_step hM X β (fun x => f x y) (fun x => hf x y) hy)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, step]
      exact mul_le_mul_of_nonneg_right (side_count hM) (by positivity)

lemma disk_swap (M X : ℕ) (β : ℝ) (f : ℤ → ℤ → ℂ) :
    disk M X β f = disk M X β (fun x y => f y x) := by
  unfold disk row
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  rw [quad_comm x y]

lemma disk_step_y {M : ℕ} (hM : 1 ≤ M) (X : ℕ) (β : ℝ)
    (f : ℤ → ℤ → ℂ) (hf : ∀ x y, ‖f x y‖ ≤ 1) :
    ‖disk M X β (fun x y => f x (y+1)) - disk M X β f‖ ≤ step M β := by
  rw [disk_swap M X β (fun x y => f x (y+1)), disk_swap M X β f]
  exact disk_step_x hM X β (fun x y => f y x) (fun x y => hf y x)

end Lattice
end CubicTrace
end

end

/- EisIso.Major -/
section

open HeathBrown2001 Finset

noncomputable section
namespace CubicTrace
namespace Lattice

def shifted (M X : ℕ) (r β : ℝ) (s t : ℕ) : ℂ :=
  disk M X β (fun x y => weight r ⟨x + (s : ℤ), y + (t : ℤ)⟩)

lemma shifted_zero (M X : ℕ) (r a : ℝ) :
    shifted M X r (a-r) 0 0 = cubicDisk M X a := by
  unfold shifted disk row cubicDisk side
  refine sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => ?_))
  simp only [Nat.cast_zero, add_zero, cubicCell, quad]
  split
  · rw [weight, mul_assoc, phase, phase, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rfl

lemma shifted_mean_zero {q : ℕ} [NeZero (6 * q)] (hq : 0 < q)
    (M X : ℕ) (p : ℤ) (β : ℝ) :
    ∑ v : ZMod (6 * q) × ZMod (6 * q),
      shifted M X ((p : ℝ) / q) β v.1.val v.2.val = 0 := by
  unfold shifted disk row
  rw [sum_comm]
  refine sum_eq_zero (fun y _ => ?_)
  rw [sum_comm]
  refine sum_eq_zero (fun x _ => ?_)
  by_cases h : quad x y ≤ (X : ℤ)
  · simp only [h, ite_true]
    rw [← sum_mul, complete_translate hq p, zero_mul]
  · simp only [h, ite_false, sum_const_zero]

lemma shift_step_x {M : ℕ} (hM : 1 ≤ M) (X : ℕ) (r β : ℝ) (s t : ℕ) :
    ‖shifted M X r β (s+1) t - shifted M X r β s t‖ ≤ step M β := by
  have h := disk_step_x hM X β (fun x y => weight r ⟨x + (s : ℤ), y + (t : ℤ)⟩)
    (fun _ _ => weight_norm _ _)
  simpa only [shifted, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℤ) (s : ℤ)] using h

lemma shift_step_y {M : ℕ} (hM : 1 ≤ M) (X : ℕ) (r β : ℝ) (s t : ℕ) :
    ‖shifted M X r β s (t+1) - shifted M X r β s t‖ ≤ step M β := by
  have h := disk_step_y hM X β (fun x y => weight r ⟨x + (s : ℤ), y + (t : ℤ)⟩)
    (fun _ _ => weight_norm _ _)
  simpa only [shifted, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℤ) (t : ℤ)] using h

lemma step_chain (g : ℕ → ℂ) (A : ℝ) (hg : ∀ i, ‖g (i+1) - g i‖ ≤ A) (n : ℕ) :
    ‖g n - g 0‖ ≤ (n : ℝ) * A := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ ‖g (n+1) - g n‖ + ‖g n - g 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A + (n : ℝ) * A := add_le_add (hg n) ih
      _ = _ := by push_cast; ring

lemma shift_bound {M : ℕ} (hM : 1 ≤ M) (X : ℕ) (r β : ℝ) (s t : ℕ) :
    ‖shifted M X r β 0 0 - shifted M X r β s t‖ ≤
      ((s : ℝ) + t) * step M β := by
  rw [norm_sub_rev, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (shifted M X r β 0 t) _).trans
    (add_le_add (step_chain (fun i => shifted M X r β i t) _ (fun i => shift_step_x hM X r β i t) s)
      (step_chain (fun i => shifted M X r β 0 i) _ (fun i => shift_step_y hM X r β 0 i) t))

lemma bound_of_zero_mean {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → ℂ) (z : ℂ) (B : ℝ) (hz : ∑ i, f i = 0) (hf : ∀ i, ‖z - f i‖ ≤ B) :
    ‖z‖ ≤ B := by
  have he : ‖∑ i, (z - f i)‖ ≤ ∑ _i : ι, B :=
    norm_sum_le_of_le _ (fun i _ => hf i)
  rw [sum_sub_distrib, hz, sub_zero, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, norm_mul, Complex.norm_natCast, card_univ] at he
  exact le_of_mul_le_mul_left he (by exact_mod_cast Fintype.card_pos)

lemma shifted_small_bound {M q : ℕ} (hM : 1 ≤ M) (hq : 0 < q)
    (X : ℕ) (p : ℤ) (β : ℝ) :
    ‖shifted M X ((p : ℝ) / q) β 0 0‖ ≤ 12 * (q : ℝ) * step M β := by
  have : NeZero (6 * q) := ⟨by positivity⟩
  refine bound_of_zero_mean
    (fun v : ZMod (6 * q) × ZMod (6 * q) =>
      shifted M X ((p : ℝ) / q) β v.1.val v.2.val)
    _ _ (shifted_mean_zero hq M X p β) (fun v => ?_)
  refine (shift_bound hM X _ _ v.1.val v.2.val).trans ?_
  have hs : v.1.val + v.2.val ≤ 12 * q := by
    have h₁ := ZMod.val_lt v.1
    have h₂ := ZMod.val_lt v.2
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by unfold step; positivity)

lemma major_arithmetic {M q : ℕ} (hM : 1 ≤ M) (hq : 0 < q)
    (hsmall : q ≤ M ^ 4) {β : ℝ} (hβ : |β| ≤ 1 / ((q : ℝ) * (M : ℝ)^12)) :
    12 * (q : ℝ) * step M β ≤ 16920 * (M : ℝ)^15 := by
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have h₁ : (q : ℝ) ≤ (M : ℝ)^4 := by exact_mod_cast hsmall
  have h₂ := (le_div_iff₀ (by positivity : 0 < (q : ℝ) * (M : ℝ)^12)).mp hβ
  calc
    _ = 120 * (M : ℝ)^8 * q +
        16800 * (M : ℝ)^12 * (|β| * ((q : ℝ) * (M : ℝ)^12)) := by unfold step; ring
    _ ≤ 120 * (M : ℝ)^8 * (M : ℝ)^4 + 16800 * (M : ℝ)^12 * 1 := by
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = 16920 * (M : ℝ)^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM' (by decide)) (by norm_num)

theorem major_bound {M X q : ℕ} {p : ℤ} {a : ℝ}
    (hM : 1 ≤ M) (hq : 0 < q) (hsmall : q ≤ M ^ 4)
    (ha : |a - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * (M : ℝ)^12)) :
    ‖cubicDisk M X a‖ ≤ 16920 * (M : ℝ)^15 := by
  rw [← shifted_zero M X ((p : ℝ) / q)]
  exact (shifted_small_bound hM hq X p _).trans (major_arithmetic hM hq hsmall ha)

end Lattice
end CubicTrace
end

end

/- Weyl.Weyl -/
section

open Finset HeathBrown2001 Conjectures.Goldbach.TypeIiSpacingBound_aux
open scoped ComplexConjugate

noncomputable section
namespace CubicTrace
namespace WeylRow

def F (a : ℝ) (y x : ℤ) : ℂ :=
  let z : EisInt := ⟨x, y⟩
  z.chi3 * E (a * (z.norm : ℝ))

lemma chi_shift (x y : ℤ) :
    (⟨x+6, y⟩ : EisInt).chi3 = (⟨x, y⟩ : EisInt).chi3 := by
  have hp : (⟨x+6, y⟩ : EisInt).IsPrimary ↔ (⟨x, y⟩ : EisInt).IsPrimary := by
    simp only [EisInt.IsPrimary]
    omega
  rw [EisInt.chi3, EisInt.chi3, if_congr hp]
  · exact EisInt.chi3Mod2_eq_of_mod2 (by change (x+6) % 2 = x % 2; omega) rfl
  · rfl

lemma chi_bound (z : EisInt) : ‖z.chi3‖ ≤ 1 := by
  unfold EisInt.chi3
  split
  · unfold EisInt.chi3Mod2
    split <;> simp [norm_pow, EisInt.norm_zeta3]
  · simp

lemma F_bound (a : ℝ) (y x : ℤ) : ‖F a y x‖ ≤ 1 := by
  simp only [F, norm_mul, norm_E, mul_one]
  exact chi_bound _

lemma F_shift (a : ℝ) (y x : ℤ) :
    F a y (x + 6) = F a y x * E (a * (12 * x + 36 - 6 * y)) := by
  simp only [F, chi_shift, mul_assoc, ← E_add]
  congr 2
  simp only [EisInt.norm]
  push_cast
  ring

lemma pair_shift (a : ℝ) (y d x : ℤ) :
    F a y (x + 6 + d) * conj (F a y (x + 6)) =
      F a y (x + d) * conj (F a y x) * E (12 * d * a) := by
  rw [show x + 6 + d = x + d + 6 by omega, F_shift, F_shift, map_mul,
    mul_mul_mul_comm, ← E_sub_conj]
  congr 2
  push_cast
  ring

lemma range_bound (G : ℕ → ℂ) (hG : ∀ i, ‖G i‖ ≤ 1) (L : ℕ) :
    ‖∑ i ∈ range L, G i‖ ≤ (L : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ range L, (1 : ℝ) := norm_sum_le_of_le _ (fun i _ => hG i)
    _ = _ := by simp

lemma shift_bound (G : ℕ → ℂ) (t : ℝ) (hG : ∀ i, ‖G i‖ ≤ 1)
    (hshift : ∀ i, G (6 + i) = G i * E t) (L H : ℕ) (hL : L ≤ H) :
    ‖∑ i ∈ range L, G i‖ ≤ 6 * cap H t := by
  have hsmall := (range_bound G hG L).trans (Nat.cast_le.mpr hL)
  have hcap : ‖∑ i ∈ range L, G i‖ ≤ 6 * (H : ℝ) := by
    linarith only [hsmall, Nat.cast_nonneg (α := ℝ) H]
  unfold cap
  split
  · exact hcap
  rename_i ht
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6)]
  refine le_min hcap ?_
  have hne : 0 < ‖1 - E t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ht))
  have hgeom := sum_range_add G 6 L
  rw [Nat.add_comm, sum_range_add] at hgeom
  simp_rw [hshift, ← sum_mul] at hgeom
  have hprod : (∑ i ∈ range L, G i) * (1 - E t) =
      (∑ i ∈ range 6, G i) - (∑ i ∈ range 6, G (L + i)) := by
    linear_combination hgeom
  rw [← mul_div_assoc, le_div_iff₀ hne, ← norm_mul, hprod]
  have h := norm_sub_le (∑ i ∈ range 6, G i) (∑ i ∈ range 6, G (L + i))
  refine h.trans ?_
  have h₁ := range_bound G hG 6
  have h₂ := range_bound (fun i => G (L + i)) (fun i => hG (L + i)) 6
  norm_num at h₁ h₂
  exact (add_le_add h₁ h₂).trans (by norm_num)

lemma interval_bound (G : ℤ → ℂ) (t : ℝ) (hG : ∀ i, ‖G i‖ ≤ 1)
    (hshift : ∀ i, G (i + 6) = G i * E t) (l u : ℤ) (H : ℕ)
    (hL : u + 1 - l ≤ (H : ℤ)) :
    ‖∑ i ∈ Icc l u, G i‖ ≤ 6 * cap H t := by
  let L := (u + 1 - l).toNat
  have hi : (∑ i ∈ range L, G (l + (i : ℤ))) = ∑ i ∈ Icc l u, G i := by
    refine sum_bij (fun i _ => l + (i : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [mem_range, L] at hi
      rw [mem_Icc]
      omega
    · intro i hi j hj hij
      omega
    · intro i hi
      rw [mem_Icc] at hi
      exact ⟨(i - l).toNat, by rw [mem_range]; unfold L; omega, by omega⟩
  rw [← hi]
  apply shift_bound (fun i => G (l + (i : ℤ))) t (fun i => hG _) _ L H (by unfold L; omega)
  intro i
  rw [show l + ((6 + i : ℕ) : ℤ) = l + i + 6 by omega]
  exact hshift _

lemma differencing (f : ℤ → ℂ) (l u : ℤ) (H : ℕ) (hu : u - l ≤ (H : ℤ)) :
    (∑ x ∈ Icc l u, f x) * conj (∑ x ∈ Icc l u, f x) =
      ∑ d ∈ Icc (-(H : ℤ)) (H : ℤ),
        ∑ x ∈ Icc (max l (l - d)) (min u (u - d)), f (x+d) * conj (f x) := by
  rw [map_sum, sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product', sum_sigma' _ _ (fun d x => f (x+d) * conj (f x))]
  symm
  refine sum_bij (fun p _ => (p.2 + p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,x⟩ hp
    simp only [mem_sigma, mem_Icc, max_le_iff, le_min_iff] at hp
    simp only [mem_product, mem_Icc]
    omega
  · rintro ⟨d,x⟩ _ ⟨d',x'⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain rfl : x = x' := he.2
    obtain rfl : d = d' := by omega
    rfl
  · rintro ⟨x,y⟩ hp
    simp only [mem_product, mem_Icc] at hp
    refine ⟨⟨x-y,y⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, max_le_iff, le_min_iff]
      omega
    · simp

lemma norm_sq_le (a : ℝ) (y l u : ℤ) (H : ℕ) (hu : u + 1 - l ≤ (H : ℤ)) :
    ‖∑ x ∈ Icc l u, F a y x‖ ^ 2 ≤
      6 * ∑ d ∈ Icc (-(H : ℤ)) (H : ℤ), cap H (12 * d * a) := by
  have h := differencing (F a y) l u H (by omega)
  rw [show ‖∑ x ∈ Icc l u, F a y x‖ ^ 2 =
      ‖(∑ x ∈ Icc l u, F a y x) * conj (∑ x ∈ Icc l u, F a y x)‖ by
        rw [norm_mul, Complex.norm_conj, sq], h]
  rw [mul_sum]
  exact norm_sum_le_of_le _ (fun d _ =>
    interval_bound (fun x => F a y (x+d) * conj (F a y x)) (12 * d * a)
      (fun x => by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul_of_nonneg_right (F_bound _ _ _) (norm_nonneg _)).trans
          ((one_mul _).le.trans (F_bound _ _ _)))
      (pair_shift a y d) _ _ H (by omega))

lemma cap_neg (H : ℕ) (x : ℝ) : cap H (-x) = cap H x := by
  have he : E (-x) = conj (E x) := by
    rw [← zero_sub x, E_sub_conj, show E 0 = 1 by simp [E], one_mul]
  have he' : conj (E x) = 1 ↔ E x = 1 := by
    rw [← map_one (conj : ℂ →+* ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  unfold cap
  rw [he, if_congr he']
  · rfl
  · rw [show 1 - conj (E x) = conj (1 - E x) by simp, Complex.norm_conj]

lemma cap_block {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime p.natAbs q)
    {a : ℝ} (ha : |a - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2) (H : ℕ) (x : ℝ) :
    ∑ r ∈ range q, cap H (x + (r : ℝ) * a) ≤
      6 * ((H : ℝ) + (q : ℝ) * Real.log (2 * q)) := by
  by_cases hp : 0 ≤ p
  · have hp' : (p.natAbs : ℝ) = (p : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp]
    exact Conjectures.Goldbach.ReciprocalChordSum p.natAbs q a x H hq hc
      (Nat.cast_nonneg _) (by rw [hp']; exact ha)
  · have hp' : (p.natAbs : ℝ) = -(p : ℝ) := by
      rw [← Int.cast_natCast, show (p.natAbs : ℤ) = -p by omega, Int.cast_neg]
    have he : ∀ r : ℕ, cap H (x + (r : ℝ) * a) = cap H (-x + (r : ℝ) * -a) := by
      intro r
      rw [show -x + (r : ℝ) * -a = -(x + (r : ℝ) * a) by ring, cap_neg]
    simp_rw [he]
    exact Conjectures.Goldbach.ReciprocalChordSum p.natAbs q (-a) (-x) H hq hc
      (Nat.cast_nonneg _) (by rw [hp', neg_div, neg_sub_neg, abs_sub_comm]; exact ha)

lemma cap_many {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime p.natAbs q)
    {a : ℝ} (ha : |a - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2) (H : ℕ) (x : ℝ) (s : ℕ) :
    ∑ r ∈ range (s * q), cap H (x + (r : ℝ) * a) ≤
      (s : ℝ) * (6 * ((H : ℝ) + (q : ℝ) * Real.log (2 * q))) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
    refine add_le_add ih ?_
    refine le_trans ?_ (cap_block hq hc ha H (x + ((s*q : ℕ) : ℝ) * a))
    apply sum_le_sum
    intro r _
    rw [Nat.cast_add, add_mul, add_assoc]

lemma cap_padded (H : ℕ) (a : ℝ) :
    ∑ d ∈ Icc (-(H : ℤ)) (H : ℤ), cap H (12 * d * a) ≤
      ∑ j ∈ range (24*H+1), cap H (-(12 * (H : ℝ)) * a + (j : ℝ) * a) := by
  let f : ℤ → ℕ := fun d => (12 * (d + (H : ℤ))).toNat
  refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => cap_nonneg _ _)
  · intro d hd e he h
    simp only [SetLike.mem_coe, mem_Icc] at hd he
    unfold f at h
    omega
  · intro j hj
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hj
    rw [mem_Icc] at hd
    rw [mem_range]
    unfold f
    omega
  · intro d hd
    rw [mem_Icc] at hd
    have hh : (f d : ℝ) = 12 * ((d : ℝ) + (H : ℝ)) := by
      exact_mod_cast (show (f d : ℤ) = 12 * (d + (H : ℤ)) by unfold f; omega)
    rw [hh, show -(12 * (H : ℝ)) * a + 12 * ((d : ℝ) + H) * a = 12 * d * a by ring]

lemma cap_progression {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime p.natAbs q)
    {a : ℝ} (ha : |a - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2) (H : ℕ) :
    ∑ d ∈ Icc (-(H : ℤ)) (H : ℤ), cap H (12 * d * a) ≤
      (((24*H+1) / q + 1 : ℕ) : ℝ) * (6 * ((H : ℝ) + (q : ℝ) * Real.log (2 * q))) := by
  refine (cap_padded H a).trans (le_trans ?_
    (cap_many hq hc ha H (-(12 * (H : ℝ)) * a) ((24*H+1) / q + 1)))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => cap_nonneg _ _)
  rw [range_subset_range, Nat.mul_comm _ q]
  exact (Nat.lt_mul_div_succ _ hq).le

lemma log_est {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) (hug : q ≤ M^12) :
    Real.log (2 * (q : ℝ)) ≤ 14 * M := by
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (q : ℝ) ≤ (M : ℝ)^12 := by exact_mod_cast hug
  have h3 : (0 : ℝ) < M := by positivity
  calc
    _ ≤ Real.log (2 * (M : ℝ)^12) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = Real.log 2 + 12 * Real.log M := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    _ ≤ 14 * M := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.log_le_sub_one_of_pos h3, h1]

lemma block_sizes {M q : ℕ} (hM : 1 ≤ M) (hlo : M^4 ≤ q) (hhi : q ≤ M^12) :
    let H := 5 * M^8
    let r := (24*H+1) / q + 1
    r * H ≤ 610 * M^12 ∧ r * q ≤ 122 * M^12 := by
  intro H r
  have h4 : 1 ≤ M^4 := one_le_pow₀ hM
  have h8 : 1 ≤ M^8 := one_le_pow₀ hM
  have h48 : M^4 ≤ M^8 := Nat.pow_le_pow_right hM (by decide)
  have h812 : M^8 ≤ M^12 := Nat.pow_le_pow_right hM (by decide)
  have hD : (24*H+1) / q * q ≤ 24*H+1 := by
    rw [Nat.mul_comm _ q]
    exact Nat.mul_div_le _ _
  have hD' : (24*H+1) / q * M^4 ≤ 24*H+1 :=
    (Nat.mul_le_mul_left _ hlo).trans hD
  have hR : r * M^4 ≤ 122 * M^8 := by
    unfold r
    rw [Nat.add_mul, one_mul]
    unfold H at *
    omega
  constructor
  · calc
      _ = (r * M^4) * (5 * M^4) := by unfold H; ring
      _ ≤ (122 * M^8) * (5 * M^4) := Nat.mul_le_mul_right _ hR
      _ = _ := by ring
  · unfold r
    rw [Nat.add_mul, one_mul]
    unfold H at *
    omega

lemma numerical_bound {M q : ℕ} (hM : 1 ≤ M) (hlo : M^4 ≤ q) (hhi : q ≤ M^12) :
    let H := 5 * M^8
    let r := (24*H+1) / q + 1
    6 * ((r : ℝ) * (6 * ((H : ℝ) + (q : ℝ) * Real.log (2*q)))) ≤
      (300 * (M : ℝ)^7)^2 := by
  intro H r
  have hq : 1 ≤ q := (one_le_pow₀ hM).trans hlo
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hR := block_sizes hM hlo hhi
  have hRH : (r : ℝ) * H ≤ 610 * (M : ℝ) ^ 12 := by exact_mod_cast hR.1
  have hRq : (r : ℝ) * q ≤ 122 * (M : ℝ) ^ 12 := by exact_mod_cast hR.2
  have hlog := log_est hM hq hhi
  have h12 : (M : ℝ)^12 ≤ (M : ℝ)^14 := pow_le_pow_right₀ h1 (by decide)
  have h13 : (M : ℝ)^13 ≤ (M : ℝ)^14 := pow_le_pow_right₀ h1 (by decide)
  calc
    _ = 36 * ((r : ℝ) * H + (r : ℝ) * q * Real.log (2*q)) := by ring
    _ ≤ 36 * (610 * (M : ℝ)^12 + 122 * (M : ℝ)^12 * (14 * M)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add hRH (mul_le_mul_of_nonneg_left hlog (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right hRq (by positivity)))
    _ = 21960 * (M : ℝ)^12 + 61488 * (M : ℝ)^13 := by ring
    _ ≤ _ := by linarith only [h12, h13, show 0 ≤ (M : ℝ)^14 by positivity]

lemma inner_bound {M q : ℕ} {p : ℤ} {a : ℝ}
    (hM : 1 ≤ M) (hlo : M^4 ≤ q) (hhi : q ≤ M^12) (hc : p.natAbs.Coprime q)
    (ha : |a - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * (M : ℝ)^12))
    (y l u : ℤ) (hu : u + 1 - l ≤ 5 * (M : ℤ)^8) :
    ‖∑ x ∈ Icc l u, F a y x‖ ≤ 300 * (M : ℝ)^7 := by
  have hq : 1 ≤ q := (one_le_pow₀ hM).trans hlo
  have ha' : |a - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2 := by
    refine ha.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) (by positivity)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  have hi := norm_sq_le a y l u (5 * M^8) (by push_cast; exact hu)
  exact hi.trans ((mul_le_mul_of_nonneg_left (cap_progression hq hc ha' _) (by norm_num)).trans
    (numerical_bound hM hlo hhi))

end WeylRow

theorem weyl_row_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (M X q : ℕ) (p y : ℤ) (a : ℝ), 1 ≤ M → X ≤ M^16 →
      M^4 ≤ q → q ≤ M^12 → Nat.Coprime p.natAbs q →
      |a - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * (M : ℝ)^12) →
      ‖∑ x ∈ Icc (-(2*(M : ℤ)^8)) (2*(M : ℤ)^8), cubicCell X a x y‖ ≤ C * (M : ℝ)^7 := by
  refine ⟨300, by norm_num, ?_⟩
  intro M X q p y a hM _ hlow hhigh hc ha
  obtain ⟨l, u, hl, hu, he⟩ := eis_slice_sum X (-(2*(M : ℤ)^8)) (2*(M : ℤ)^8) y
  have hm : 1 ≤ (M : ℤ)^8 := one_le_pow₀ (by exact_mod_cast hM)
  have h := WeylRow.inner_bound hM hlow hhigh hc ha y l u (by omega)
  rw [← he] at h
  simpa only [cubicCell, WeylRow.F, E, mul_assoc] using h

end CubicTrace
end

end
