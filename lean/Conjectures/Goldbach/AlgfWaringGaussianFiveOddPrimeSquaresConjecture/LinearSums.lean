import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Prod
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Foundations

section

noncomputable section

namespace GaussianFive.Minor

open GaussianInt Finset

lemma lattice_min {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  have hn : 1 ≤ z.norm := Int.add_one_le_of_lt (GaussianInt.norm_pos.mpr hz)
  have hd : (1 : ℝ) ≤ z.norm := by exact_mod_cast hn
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq] at hd
  nlinarith [norm_nonneg (z : ℂ)]

lemma lattice_dvd {z d : GaussianInt} (hz : z ≠ 0) (hd : d ∣ z) :
    ‖(d : ℂ)‖ ≤ ‖(z : ℂ)‖ := by
  obtain ⟨w, rfl⟩ := hd
  rw [toComplex_mul, norm_mul]
  exact le_mul_of_one_le_right (by positivity) (lattice_min (mul_ne_zero_iff.mp hz).2)

lemma floor_cell {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| ≤ 1 := by
  have hx' := Nat.floor_le hx
  have hx'' := Nat.lt_floor_add_one x
  rw [h] at hx' hx''
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le hy, Nat.lt_floor_add_one y]

def cell (R W : ℝ) (z : ℂ) : ℕ × ℕ :=
  (⌊(z.re + R) * W⌋₊, ⌊(z.im + R) * W⌋₊)

def grid (R W : ℝ) : Finset (ℕ × ℕ) :=
  range (⌊2 * R * W⌋₊ + 1) ×ˢ range (⌊2 * R * W⌋₊ + 1)

lemma cell_mem {z : ℂ} {R W : ℝ} (hz : ‖z‖ ≤ R) (hW : 0 ≤ W) :
    cell R W z ∈ grid R W := by
  have hr := (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hz)
  have hi := (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hz)
  simp only [grid, cell, mem_product, mem_range, Nat.lt_succ_iff]
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hW),
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hW)⟩

lemma cell_coord {x y R W : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (hW : 0 ≤ W)
    (h : ⌊(x + R) * W⌋₊ = ⌊(y + R) * W⌋₊) : |x - y| * W ≤ 1 := by
  have hx' := (abs_le.mp hx).1
  have hy' := (abs_le.mp hy).1
  have hh := floor_cell (mul_nonneg (show 0 ≤ x + R by linarith) hW)
    (mul_nonneg (show 0 ≤ y + R by linarith) hW) h
  rwa [← sub_mul, add_sub_add_right_eq_sub, abs_mul, abs_of_nonneg hW] at hh

lemma cell_dist {z w : ℂ} {R W : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hW : 0 ≤ W) (h : cell R W z = cell R W w) : ‖z - w‖ * W ≤ 2 := by
  have hr := cell_coord ((Complex.abs_re_le_norm z).trans hz)
    ((Complex.abs_re_le_norm w).trans hw) hW (congrArg Prod.fst h)
  have hi := cell_coord ((Complex.abs_im_le_norm z).trans hz)
    ((Complex.abs_im_le_norm w).trans hw) hW (congrArg Prod.snd h)
  refine (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im (z - w)) hW).trans ?_
  rw [add_mul, Complex.sub_re, Complex.sub_im]
  linarith

lemma grid_card {R W : ℝ} (hR : 0 ≤ R) (hW : 0 ≤ W) :
    ((grid R W).card : ℝ) ≤ (1 + 2 * R * W) ^ 2 := by
  simp only [grid, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h := Nat.floor_le (show 0 ≤ 2 * R * W by positivity)
  rw [← sq]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

structure Approx (α : ℂ) (a q : GaussianInt) : Prop where
  ne : q ≠ 0
  cop : IsCoprime a q
  close : ‖α * (q : ℂ) - a‖ * ‖(q : ℂ)‖ ≤ 4

lemma Approx.sep {α : ℂ} {a q d b : GaussianInt} (h : Approx α a q)
    (hd : ‖(d : ℂ)‖ * (32 / ‖(q : ℂ)‖) ≤ 2)
    (hb : ‖α * d - (b : ℂ)‖ * (8 * ‖(q : ℂ)‖) ≤ 2) : d = 0 := by
  have hq : 0 < ‖(q : ℂ)‖ := by simpa using h.ne
  have hd' : 16 * ‖(d : ℂ)‖ ≤ ‖(q : ℂ)‖ := by
    rw [← mul_div_assoc, div_le_iff₀ hq] at hd
    linarith
  have had : ‖α * (q : ℂ) - a‖ * ‖(d : ℂ)‖ ≤ 1/4 := by
    have he := (mul_le_mul_of_nonneg_left hd' (norm_nonneg (α * (q : ℂ) - a))).trans h.close
    linarith
  have heq : a * d = q * b := by
    by_contra hh
    have hne := lattice_min (sub_ne_zero.mpr hh)
    rw [toComplex_sub, toComplex_mul, toComplex_mul,
      show (a : ℂ) * d - q * b =
        (α * d - (b : ℂ)) * q - (α * q - (a : ℂ)) * d by ring] at hne
    have ht := hne.trans (norm_sub_le _ _)
    rw [norm_mul, norm_mul] at ht
    linarith
  by_contra hn
  have hqd : q ∣ d := h.cop.symm.dvd_of_dvd_mul_left ⟨b, heq⟩
  linarith [lattice_dvd hn hqd]

def Hit (α : ℂ) (ε : ℝ) (r : GaussianInt) : Prop :=
  ∃ b : GaussianInt, ‖α * (r : ℂ) - b‖ ≤ ε

lemma pack {α : ℂ} {a q : GaussianInt} (h : Approx α a q)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (s : Finset GaussianInt)
    (hs : ∀ r ∈ s, ‖(r : ℂ)‖ ≤ R) (hh : ∀ r ∈ s, Hit α ε r) :
    (s.card : ℝ) ≤ ((1 + 64 * R / ‖(q : ℂ)‖) * (1 + 16 * ε * ‖(q : ℂ)‖)) ^ 2 := by
  classical
  unfold Hit at hh
  choose! b hb using hh
  let W := 32 / ‖(q : ℂ)‖
  let V := 8 * ‖(q : ℂ)‖
  have hw : 0 ≤ W := by unfold W; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  let f := fun r : GaussianInt => (cell R W r, cell ε V (α * r - (b r : ℂ)))
  have hc : s.card ≤ ((grid R W) ×ˢ (grid ε V)).card := by
    apply card_le_card_of_injOn f
    · intro r hr
      exact mem_product.mpr ⟨cell_mem (hs r hr) hw, cell_mem (hb r hr) hv⟩
    · intro r hr u hu he
      apply sub_eq_zero.mp
      refine h.sep (b := b r - b u) ?_ ?_
      · rw [toComplex_sub]
        exact cell_dist (hs r hr) (hs u hu) hw (congrArg Prod.fst he)
      · rw [toComplex_sub, toComplex_sub, mul_sub, sub_sub_sub_comm]
        exact cell_dist (hb r hr) (hb u hu) hv (congrArg Prod.snd he)
  have hc' : (s.card : ℝ) ≤ ↑((grid R W) ×ˢ (grid ε V)).card := by exact_mod_cast hc
  rw [card_product, Nat.cast_mul] at hc'
  refine hc'.trans ((mul_le_mul (grid_card hR hw) (grid_card hε hv)
    (by positivity) (by positivity)).trans ?_)
  unfold W V
  exact le_of_eq (by ring)

end GaussianFive.Minor

end
end

section

noncomputable section

namespace GaussianFive.Minor
open Finset GaussianInt

def axisI : GaussianInt := ⟨0, 1⟩

lemma axisI_val : (axisI : ℂ) = Complex.I := by simp [axisI, toComplex_def']

lemma exp_lower (x : ℝ) :
    4 * |x - ↑(round x)| ≤
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * x) - 1‖ := by
  let y := x - ↑(round x)
  have hy : |y| ≤ 1/2 := abs_sub_round x
  have hp := Real.pi_pos
  have ht : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left hy hp.le]
  have hu := Real.mul_abs_le_abs_sin ht
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hu
  have hz :
      2 * (Real.pi : ℂ) * Complex.I * x =
        Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) + ↑(round x) * (2 * Real.pi * Complex.I) := by
    unfold y
    push_cast
    ring
  rw [hz, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * y / 2 = Real.pi * y by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change 4 * |y| ≤ _
  linarith

lemma nonhit_step {ξ : ℂ} {ε : ℝ} (hh : ¬∃ b : GaussianInt, ‖ξ - b‖ ≤ ε) :
    ∃ d : GaussianInt, (d = 1 ∨ d = axisI) ∧ 2 * ε ≤ ‖phase ξ d - 1‖ := by
  let b : GaussianInt := ⟨round ξ.re, -(round (-ξ.im))⟩
  have hn : ε < ‖ξ - b‖ := lt_of_not_ge (fun h => hh ⟨b, h⟩)
  have hu := hn.trans_le (Complex.norm_le_abs_re_add_abs_im _)
  simp only [b, Complex.sub_re, Complex.sub_im, re_toComplex, im_toComplex, Int.cast_neg] at hu
  have hi : |ξ.im - -↑(round (-ξ.im))| = |-ξ.im - ↑(round (-ξ.im))| := by
    rw [← abs_neg (ξ.im - -↑(round (-ξ.im)))]
    congr 1
    ring
  rw [hi] at hu
  by_cases h : 2 * ε ≤ 4 * |ξ.re - ↑(round ξ.re)|
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [phase, toComplex_one, mul_one]
    exact h.trans (exp_lower _)
  · refine ⟨axisI, Or.inr rfl, ?_⟩
    rw [phase, axisI_val, Complex.mul_I_re]
    exact le_trans (by linarith : 2 * ε ≤ 4 * |-ξ.im - ↑(round (-ξ.im))|) (exp_lower _)

def edge (s : Finset GaussianInt) (d : GaussianInt) : Finset GaussianInt :=
  s.filter fun z => z + d ∉ s

def overlap (s : Finset GaussianInt) (h : GaussianInt) : Finset GaussianInt :=
  s.filter fun z => z + h ∈ s

lemma edge_card (s : Finset GaussianInt) (d : GaussianInt) :
    (edge s (-d)).card = (edge s d).card := by
  have ho : (overlap s d).card = (overlap s (-d)).card := by
    apply Finset.card_bij' (fun x _ => x + d) (fun y _ => y - d)
    · intro x hx
      simp only [overlap, mem_filter] at *
      simpa using And.intro hx.2 hx.1
    · intro y hy
      simp only [overlap, mem_filter] at *
      simpa [sub_eq_add_neg] using And.intro hy.2 hy.1
    · intro x _
      exact add_sub_cancel_right _ _
    · intro y _
      exact sub_add_cancel _ _
  have hc : ∀ t, (overlap s t).card + (edge s t).card = s.card :=
    fun t => card_filter_add_card_filter_not (fun z => z + t ∈ s)
  have hp := hc d
  have hm := hc (-d)
  omega

lemma overlap_sum (s : Finset GaussianInt) (d : GaussianInt) (f : GaussianInt → ℂ) :
    ∑ z ∈ overlap s d, f (z + d) = ∑ z ∈ overlap s (-d), f z := by
  apply Finset.sum_bij' (fun x _ => x + d) (fun y _ => y - d)
  · intro x hx
    simp only [overlap, mem_filter] at *
    simpa using And.intro hx.2 hx.1
  · intro y hy
    simp only [overlap, mem_filter] at *
    simpa [sub_eq_add_neg] using And.intro hy.2 hy.1
  · intro x _
    exact add_sub_cancel_right _ _
  · intro y _
    exact sub_add_cancel _ _
  · intro x _
    rfl

lemma abs_phase_sum (s : Finset GaussianInt) (f : GaussianInt → GaussianInt) (ξ : ℂ) :
    ‖∑ z ∈ s, phase ξ (f z)‖ ≤ (s.card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm, sum_const, nsmul_eq_mul, mul_one, le_refl]

lemma linear_edge (s : Finset GaussianInt) (ξ : ℂ) (d : GaussianInt) :
    ‖phase ξ d - 1‖ * ‖∑ z ∈ s, phase ξ z‖ ≤ 2 * (edge s d).card := by
  have hf : ∀ (t : GaussianInt) (f : GaussianInt → ℂ),
      ∑ z ∈ overlap s t, f z + ∑ z ∈ edge s t, f z = ∑ z ∈ s, f z :=
    fun t f => sum_filter_add_sum_filter_not _ (fun z => z + t ∈ s) f
  have he : (phase ξ d - 1) * ∑ z ∈ s, phase ξ z =
      (∑ z ∈ edge s d, phase ξ (z+d)) - ∑ z ∈ edge s (-d), phase ξ z := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    simp_rw [mul_comm (phase ξ d), ← phase_add]
    rw [← hf d (fun z => phase ξ (z + d)), ← hf (-d) (phase ξ),
      overlap_sum, add_sub_add_left_eq_sub]
  rw [← norm_mul, he]
  refine (norm_sub_le _ _).trans ?_
  have h1 := abs_phase_sum (edge s d) (fun z => z+d) ξ
  have h2 := abs_phase_sum (edge s (-d)) (fun z => z) ξ
  rw [edge_card] at h2
  rw [two_mul]
  exact add_le_add h1 h2

lemma linear_nonhit (s : Finset GaussianInt) {ξ : ℂ} {ε L : ℝ}
    (hε : 0 < ε) (hh : ¬∃ b : GaussianInt, ‖ξ - b‖ ≤ ε)
    (hb : ∀ d : GaussianInt, d = 1 ∨ d = axisI → ((edge s d).card : ℝ) ≤ L) :
    ‖∑ z ∈ s, phase ξ z‖ ≤ L / ε := by
  obtain ⟨d, hd, hm⟩ := nonhit_step hh
  have ht := (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (linear_edge s ξ d)
  rw [le_div_iff₀ hε]
  linarith [hb d hd]

end GaussianFive.Minor

end
end

section

noncomputable section

namespace GaussianFive.Minor
open Finset GaussianInt

abbrev LConvex (P : GaussianInt → Prop) : Prop :=
  ∀ ⦃u v z : GaussianInt⦄, P u → P v → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    (z : ℂ) = a * (u : ℂ) + b * (v : ℂ) → P z

lemma LConvex.and {P Q : GaussianInt → Prop} (h : LConvex P) (k : LConvex Q) :
    LConvex (fun z => P z ∧ Q z) := by
  intro u v z hu hv a b ha hb he hz
  exact ⟨h hu.1 hv.1 a b ha hb he hz, k hu.2 hv.2 a b ha hb he hz⟩

lemma LConvex.pre_mul {P : GaussianInt → Prop} (h : LConvex P) (m : GaussianInt) :
    LConvex (fun z => P (m * z)) := by
  intro u v z hu hv a b ha hb he hz
  refine h hu hv a b ha hb he ?_
  rw [toComplex_mul, toComplex_mul, toComplex_mul, hz]
  ring

lemma LConvex.pre_add {P : GaussianInt → Prop} (h : LConvex P) (d : GaussianInt) :
    LConvex (fun z => P (z + d)) := by
  intro u v z hu hv a b ha hb he hz
  refine h hu hv a b ha hb he ?_
  rw [toComplex_add, toComplex_add, toComplex_add, hz]
  have he' : (a : ℂ) + b = 1 := by exact_mod_cast he
  linear_combination -(d : ℂ) * he'

lemma LConvex.inter {s t : Finset GaussianInt}
    (h : LConvex (· ∈ s)) (k : LConvex (· ∈ t)) :
    LConvex (· ∈ s ∩ t) := by
  simp only [mem_inter]
  exact h.and k

lemma LConvex.filter {s : Finset GaussianInt} {P : GaussianInt → Prop} [DecidablePred P]
    (h : LConvex (· ∈ s)) (k : LConvex P) : LConvex (· ∈ s.filter P) := by
  simp only [mem_filter]
  exact h.and k

lemma LConvex.overlap {s : Finset GaussianInt} (h : LConvex (· ∈ s)) (d : GaussianInt) :
    LConvex (· ∈ overlap s d) := h.filter (h.pre_add d)

lemma lattice_bound_re {z : GaussianInt} {X : ℕ} :
    z.re.natAbs ≤ X ↔ |(z : ℂ).re| ≤ (X : ℝ) := by
  rw [← GaussianInt.intCast_re]
  exact_mod_cast (show |z.re| ≤ (X : ℤ) ↔ z.re.natAbs ≤ X by rw [abs_le]; omega).symm

lemma lattice_bound_im {z : GaussianInt} {X : ℕ} :
    z.im.natAbs ≤ X ↔ |(z : ℂ).im| ≤ (X : ℝ) := by
  rw [← GaussianInt.intCast_im]
  exact_mod_cast (show |z.im| ≤ (X : ℤ) ↔ z.im.natAbs ≤ X by rw [abs_le]; omega).symm

lemma box_real {z : GaussianInt} {X : ℕ} :
    z ∈ box X ↔ |(z : ℂ).re| ≤ X ∧ |(z : ℂ).im| ≤ X := by
  rw [mem_box, lattice_bound_re, lattice_bound_im]

lemma norm_box {z : GaussianInt} {X : ℕ} (hz : z ∈ box X) :
    ‖(z : ℂ)‖ ≤ 2 * (X : ℝ) := by
  obtain ⟨hr,hi⟩ := box_real.mp hz
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hr hi)

lemma norm_mem_box {z : GaussianInt} {X : ℕ} (hz : ‖(z : ℂ)‖ ≤ X) : z ∈ box X :=
  box_real.mpr ⟨(Complex.abs_re_le_norm _).trans hz, (Complex.abs_im_le_norm _).trans hz⟩

lemma box_sub {u v : GaussianInt} {X : ℕ} (hu : u ∈ box X) (hv : v ∈ box X) :
    u - v ∈ box (2 * X) := by
  rw [mem_box] at *
  change (u.re - v.re).natAbs ≤ 2 * X ∧ (u.im - v.im).natAbs ≤ 2 * X
  exact ⟨(Int.natAbs_sub_le _ _).trans (by omega), (Int.natAbs_sub_le _ _).trans (by omega)⟩

lemma abs_combo {x y X a b : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) : |a * x + b * y| ≤ X := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans (by rw [← add_mul, he, one_mul])

lemma convex_box (X : ℕ) : LConvex (· ∈ box X) := by
  intro u v z hu hv a b ha hb he hz
  rw [box_real] at hu hv ⊢
  simp only [hz, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨abs_combo hu.1 hv.1 ha hb he, abs_combo hu.2 hv.2 ha hb he⟩

lemma convex_ball (R : ℝ) : LConvex (fun z => ‖(z : ℂ)‖ ≤ R) := by
  intro u v z hu hv a b ha hb he hz
  rw [hz]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hv hb)).trans (by rw [← add_mul, he, one_mul])

lemma LConvex.step {s : Finset GaussianInt} (h : LConvex (· ∈ s))
    {u v d : GaussianInt} (hu : u ∈ s) (hv : v ∈ s) {t : ℝ} (ht : 1 ≤ t)
    (he : (v : ℂ) = (u : ℂ) + t * (d : ℂ)) : u + d ∈ s := by
  have hp : 0 < t := by linarith
  refine h hu hv (1 - t⁻¹) t⁻¹ (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht))
    (by positivity) (by ring) ?_
  rw [toComplex_add, he]
  have hne : (t : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp
  ring

lemma LConvex.row {s : Finset GaussianInt} (h : LConvex (· ∈ s))
    {u v : GaussianInt} (hu : u ∈ s) (hv : v ∈ s) (hi : u.im = v.im) (hr : u.re < v.re) :
    u + 1 ∈ s := by
  have ht : (1 : ℝ) ≤ ↑(v.re - u.re) := by exact_mod_cast (show 1 ≤ v.re - u.re by omega)
  apply h.step hu hv ht
  rw [toComplex_one, mul_one]
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, ← intCast_re, ← intCast_re, Int.cast_sub]
    ring
  · rw [Complex.add_im, Complex.ofReal_im, add_zero, ← intCast_im, ← intCast_im, hi]

lemma LConvex.col {s : Finset GaussianInt} (h : LConvex (· ∈ s))
    {u v : GaussianInt} (hu : u ∈ s) (hv : v ∈ s) (hr : u.re = v.re) (hi : u.im < v.im) :
    u + axisI ∈ s := by
  have ht : (1 : ℝ) ≤ ↑(v.im - u.im) := by exact_mod_cast (show 1 ≤ v.im - u.im by omega)
  apply h.step hu hv ht
  rw [axisI_val]
  apply Complex.ext
  · rw [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
      ← intCast_re, ← intCast_re, hr]
  · rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, ← intCast_im, ← intCast_im,
      Int.cast_sub]
    ring

lemma row_card (X : ℕ) : (Icc (-(X : ℤ)) (X : ℤ)).card = 2 * X + 1 := by
  rw [Int.card_Icc]
  omega

lemma card_box (X : ℕ) : (box X).card = (2 * X + 1) ^ 2 := by
  rw [box, card_map, card_product, row_card, sq]

lemma card_box_le {X : ℕ} (hX : 1 ≤ (X : ℝ)) : ((box X).card : ℝ) ≤ 9 * (X : ℝ)^2 := by
  rw [card_box]
  push_cast
  calc
    _ ≤ (3 * (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by ring

lemma edge_le {s : Finset GaussianInt} {X : ℕ} (h : LConvex (· ∈ s)) (hs : s ⊆ box X)
    (d : GaussianInt) (hd : d = 1 ∨ d = axisI) : (edge s d).card ≤ 2 * X + 1 := by
  rw [← row_card]
  rcases hd with rfl | rfl
  · apply card_le_card_of_injOn Zsqrtd.im
    · intro u hu
      have hi := (mem_box.mp (hs (mem_filter.mp hu).1)).2
      exact mem_Icc.mpr (by omega)
    · intro u hu v hv he
      obtain ⟨hu',hu''⟩ := mem_filter.mp hu
      obtain ⟨hv',hv''⟩ := mem_filter.mp hv
      apply Zsqrtd.ext _ he
      exact le_antisymm (le_of_not_gt (fun h' => hv'' (h.row hv' hu' he.symm h')))
        (le_of_not_gt (fun h' => hu'' (h.row hu' hv' he h')))
  · apply card_le_card_of_injOn Zsqrtd.re
    · intro u hu
      have hr := (mem_box.mp (hs (mem_filter.mp hu).1)).1
      exact mem_Icc.mpr (by omega)
    · intro u hu v hv he
      obtain ⟨hu',hu''⟩ := mem_filter.mp hu
      obtain ⟨hv',hv''⟩ := mem_filter.mp hv
      apply Zsqrtd.ext he
      exact le_antisymm (le_of_not_gt (fun h' => hv'' (h.col hv' hu' he.symm h')))
        (le_of_not_gt (fun h' => hu'' (h.col hu' hv' he h')))

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianInt
open scoped ComplexConjugate Classical

lemma phase_conj (α : ℂ) (x : GaussianInt) :
    conj (phase α x) = (phase α x)⁻¹ := by
  have h : phase α x * conj (phase α x) = 1 := by
    rw [Complex.mul_conj', phase_norm]
    norm_num
  exact (inv_eq_of_mul_eq_one_right h).symm

lemma phase_twist (α : ℂ) (m z : GaussianInt) :
    phase (α * m) z = phase α (m * z) := by
  rw [phase, phase, toComplex_mul, mul_assoc α]

lemma phase_diff (α : ℂ) (m h z : GaussianInt) :
    phase α (m * (z + h)^2) * conj (phase α (m * z^2)) =
      phase α (m * h^2) * phase (α * ((2 * m * h : GaussianInt) : ℂ)) z := by
  rw [phase_conj, ← div_eq_mul_inv, ← phase_sub, phase_twist, ← phase_add]
  congr 1
  ring

lemma sum_sq_diff {X : ℕ} {s : Finset GaussianInt} (hs : s ⊆ box X)
    (f : GaussianInt → ℂ) :
    ‖∑ z ∈ s, f z‖ ^ 2 ≤
      ∑ h ∈ box (2 * X), ‖∑ z ∈ overlap s h, f (z + h) * conj (f z)‖ := by
  let F := fun p : GaussianInt × GaussianInt => f p.1 * conj (f p.2)
  let D := fun p : GaussianInt × GaussianInt => p.1 - p.2
  have hD : ∀ p ∈ s ×ˢ s, D p ∈ box (2 * X) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact box_sub (hs hx) (hs hy)
  have hh : ∀ h : GaussianInt, ∑ p ∈ s ×ˢ s with D p = h, F p =
      ∑ z ∈ overlap s h, f (z + h) * conj (f z) := by
    intro h
    apply sum_bij' (fun p _ => p.2) (fun z _ => (z+h,z))
    · rintro ⟨x,y⟩ hxy
      simp only [mem_filter, mem_product, D] at hxy
      apply mem_filter.mpr
      exact ⟨hxy.1.2, by rw [← hxy.2, add_sub_cancel]; exact hxy.1.1⟩
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩, add_sub_cancel_left _ _⟩
    · rintro ⟨x,y⟩ hxy
      have hd : x-y=h := (mem_filter.mp hxy).2
      rw [← hd]
      simp
    · intro z _
      rfl
    · rintro ⟨x,y⟩ hxy
      have hd : x-y=h := (mem_filter.mp hxy).2
      simp [F, ← hd]
  have htot : (∑ z ∈ s, f z) * conj (∑ z ∈ s, f z) =
      ∑ h ∈ box (2*X), ∑ z ∈ overlap s h, f (z+h) * conj (f z) := by
    simp_rw [← hh]
    rw [sum_fiberwise_of_maps_to hD, sum_product, map_sum, sum_mul_sum]
  rw [sq]
  have hn := norm_sum_le (box (2 * X))
    (fun h => ∑ z ∈ overlap s h, f (z+h) * conj (f z))
  rw [← htot, norm_mul, Complex.norm_conj] at hn
  exact hn

lemma quadratic_diff {X : ℕ} {s : Finset GaussianInt} (hs : s ⊆ box X)
    (α : ℂ) (m : GaussianInt) :
    ‖∑ z ∈ s, phase α (m * z^2)‖ ^ 2 ≤
      ∑ h ∈ box (2*X), ‖∑ z ∈ overlap s h, phase (α * ((2*m*h : GaussianInt) : ℂ)) z‖ := by
  refine (sum_sq_diff hs (fun z => phase α (m * z^2))).trans ?_
  apply le_of_eq
  apply sum_congr rfl
  intro h _
  simp_rw [phase_diff, ← Finset.mul_sum]
  rw [norm_mul, phase_norm, one_mul]

def shortShifts (X : ℕ) (α : ℂ) (m : GaussianInt) (T : ℝ) : Finset GaussianInt :=
  (box (2 * X)).filter (fun h => Hit α (T / X) (2 * m * h))

lemma linear_box {X : ℕ} {s : Finset GaussianInt} (hX : 1 ≤ (X : ℝ))
    (hs : s ⊆ box X) (hcv : LConvex (· ∈ s)) {T : ℝ} (hT : 0 < T)
    {ξ : ℂ} (hh : ¬∃ b : GaussianInt, ‖ξ - b‖ ≤ T / X) :
    ‖∑ z ∈ s, phase ξ z‖ ≤ 3 * (X : ℝ)^2 / T := by
  have hx : 0 < (X : ℝ) := by linarith
  have he : ∀ d, d = 1 ∨ d = axisI → ((edge s d).card : ℝ) ≤ 3 * (X : ℝ) := by
    intro d hd
    have hu : ((edge s d).card : ℝ) ≤ 2 * (X : ℝ) + 1 := by exact_mod_cast edge_le hcv hs d hd
    linarith
  exact (linear_nonhit s (by positivity) hh he).trans (by
    rw [div_div_eq_mul_div]
    exact le_of_eq (by ring))

lemma weyl {X : ℕ} {s : Finset GaussianInt} (hX : 1 ≤ (X : ℝ))
    (hs : s ⊆ box X) (hcv : LConvex (· ∈ s))
    {T : ℝ} (hT : 0 < T) (α : ℂ) (m : GaussianInt) :
    ‖∑ z ∈ s, phase α (m * z^2)‖ ^ 2 ≤
      9 * (X : ℝ)^2 * (shortShifts X α m T).card + 108 * (X : ℝ)^4 / T := by
  let F := fun h => ‖∑ z ∈ overlap s h, phase (α * ((2*m*h : GaussianInt) : ℂ)) z‖
  let P := fun h => Hit α (T / X) (2*m*h)
  have ho : ∀ h, overlap s h ⊆ box X :=
    fun _ _ hz => hs (mem_filter.mp hz).1
  have hc : ((box (2*X)).card : ℝ) ≤ 36 * (X : ℝ)^2 := by
    have hu := card_box_le (X := 2 * X) (by push_cast; linarith)
    push_cast at hu
    linarith
  refine (quadratic_diff hs α m).trans ?_
  change (∑ h ∈ box (2 * X), F h) ≤ _
  rw [← sum_filter_add_sum_filter_not _ P]
  refine add_le_add ?_ ?_
  · have hu : ∀ h, F h ≤ 9 * (X : ℝ)^2 := by
      intro h
      exact (abs_phase_sum (overlap s h) (fun z => z) _).trans
        ((Nat.cast_le.mpr (card_le_card (ho h))).trans (card_box_le hX))
    have hd := sum_le_card_nsmul ((box (2*X)).filter P) F _ (fun h _ => hu h)
    rw [nsmul_eq_mul, mul_comm _ (9 * (X : ℝ)^2)] at hd
    exact hd
  · have hu : ∀ h ∈ (box (2*X)).filter (fun h => ¬P h), F h ≤ 3 * (X : ℝ)^2 / T := by
      intro h hh
      exact linear_box hX (ho h) (hcv.overlap h) hT (mem_filter.mp hh).2
    have hd := sum_le_card_nsmul _ F _ hu
    rw [nsmul_eq_mul] at hd
    refine hd.trans ((mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans hc) (by positivity)).trans ?_)
    exact le_of_eq (by ring)

end GaussianFive.Minor

end
end
