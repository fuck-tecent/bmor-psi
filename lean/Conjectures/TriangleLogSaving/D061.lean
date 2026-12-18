import Mathlib

namespace Diagonal061
open MeasureTheory
noncomputable section

def z (n : ℕ) := ArithmeticFunction.vonMangoldt n - 1

def S (n : ℕ) :=
  ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n - a), z a * z b

def grid (X : ℕ) := Finset.Icc 2 (2 * X + 4)

def cut (X : ℕ) (u : ℝ) :=
  ∑ a ∈ grid X, ∑ b ∈ grid X, if (a:ℝ) + (b:ℝ) ≤ u then z a * z b else 0

def cross (X : ℕ) (u v w : ℝ) :=
  ∑ a ∈ grid X, ∑ b ∈ grid X, if (a:ℝ) * Real.exp (-v) + (b:ℝ) * Real.exp (-w) ≤ u
    then z a * z b else 0

def ker (U v : ℝ) := U / (Real.pi * (1 + U ^ 2 * v ^ 2))

def smooth (X : ℕ) (u : ℝ) :=
  ∫ v in Set.Icc (-1 : ℝ) 1, ∫ w in Set.Icc (-1 : ℝ) 1,
    ker ((X:ℝ)^4) v * ker ((X:ℝ)^4) w * Real.exp (-(v+w)/2) * cross X u v w

end
end Diagonal061

namespace Diagonal061

open Finset

private theorem sum_abs_grid (X : ℕ) (hx : 3 ≤ X) {a : ℕ} :
    ∑ n ∈ Icc a (2 * X + 4), |z n| ≤ 40 * (X:ℝ) := by
  let m := 2 * X + 5
  have hm : (m:ℝ) ≤ 4 * (X:ℝ) := by
    unfold m
    push_cast
    have : (3:ℝ) ≤ X := by exact_mod_cast hx
    linarith
  calc
    _ ≤ ∑ n ∈ range m, |z n| := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [mem_range, m]
        have := (mem_Icc.mp hn).2
        omega
      · exact fun _ _ _ => abs_nonneg _
    _ ≤ ∑ n ∈ range m, (ArithmeticFunction.vonMangoldt n + (1:ℝ)) := by
      refine sum_le_sum fun n _ => ?_
      have hp := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      unfold z
      rw [abs_le]
      constructor <;> linarith
    _ ≤ (Real.log 4 + 4)*(m:ℝ) + (m:ℝ) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact add_le_add_left (Chebyshev.sum_range_vonMangoldt_le m) _
    _ ≤ 40 * (X:ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
      nlinarith [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) X]

theorem grid_mass (X : ℕ) (hx : 3 ≤ X) :
    (∑ a ∈ grid X, ∑ b ∈ grid X, |z a * z b|) ≤ 10000 * (X:ℝ)^2 := by
  simp_rw [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hm : (∑ n ∈ grid X, |z n|) ≤ 40 * (X:ℝ) := sum_abs_grid X hx
  have hs : 0 ≤ ∑ n ∈ grid X, |z n| := sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [pow_le_pow_left₀ hs hm 2, sq_nonneg (X:ℝ)]

private theorem square_sum (X : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (X:ℝ) (2*(X:ℝ))) :
    S ⌊u⌋₊ =
      ∑ a ∈ Icc 1 (2*X+4), ∑ b ∈ Icc 1 (2*X+4),
        if (a:ℝ)+(b:ℝ) ≤ u then z a*z b else 0 := by
  have hp := le_trans (Nat.cast_nonneg _) hu.1
  have hfl : ⌊u⌋₊ ≤ 2*X := by
    have h := (Nat.floor_le hp).trans hu.2
    exact_mod_cast h
  have hk : Icc 1 ⌊u⌋₊ ⊆ Icc 1 (2*X+4) := by
    intro a ha
    simp only [mem_Icc] at *
    omega
  have hi (a b : ℕ) : (a:ℝ)+(b:ℝ) ≤ u ↔ a+b ≤ ⌊u⌋₊ := by
    rw [Nat.le_floor_iff hp, Nat.cast_add]
  unfold S
  symm
  calc
    _ = ∑ a ∈ Icc 1 ⌊u⌋₊, ∑ b ∈ Icc 1 (2*X+4),
        if (a:ℝ)+(b:ℝ) ≤ u then z a*z b else 0 := by
      symm
      refine sum_subset hk ?_
      intro a ha hna
      apply sum_eq_zero
      intro b _
      have : ¬ (a:ℝ)+(b:ℝ) ≤ u := by
        rw [hi]
        simp only [mem_Icc] at ha hna
        omega
      simp [this]
    _ = _ := by
      refine sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext b
      rw [mem_filter, mem_Icc, mem_Icc, hi]
      have := (mem_Icc.mp ha).2
      omega

theorem edge (X : ℕ) (hx : 3 ≤ X) (u : ℝ) (hu : u ∈ Set.Icc (X:ℝ) (2*(X:ℝ))) :
    |S ⌊u⌋₊ - cut X u| ≤ 100 * (X:ℝ) := by
  let f (a b : ℕ) : ℝ := if (a:ℝ) + (b:ℝ) ≤ u then z a*z b else 0
  let W := Icc 1 (2*X+4)
  have hW : W = insert 1 (grid X) := by
    ext k
    simp only [W, grid, mem_insert, mem_Icc]
    omega
  have hg : 1 ∉ grid X := by simp [grid]
  have h1 : |z 1| = 1 := by simp [z]
  have hl : |∑ b ∈ W, f 1 b| ≤ 40*(X:ℝ) := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (sum_abs_grid X hx (a := 1)))
    apply sum_le_sum
    intro b _
    dsimp [f]
    split
    · simp [abs_mul, h1]
    · simp
  have hr : |∑ a ∈ grid X, f a 1| ≤ 40*(X:ℝ) := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (sum_abs_grid X hx (a := 2)))
    apply sum_le_sum
    intro b _
    dsimp [f]
    split
    · simp [abs_mul, h1]
    · simp
  have he : S ⌊u⌋₊ - cut X u = ∑ b ∈ W, f 1 b + ∑ a ∈ grid X, f a 1 := by
    rw [square_sum X u hu]
    change (∑ a ∈ W, ∑ b ∈ W, f a b) - (∑ a ∈ grid X, ∑ b ∈ grid X, f a b) = _
    rw [hW, sum_insert hg]
    simp_rw [sum_insert hg, sum_add_distrib]
    ring
  rw [he]
  exact le_trans (abs_add_le _ _) (by linarith [Nat.cast_nonneg (α:=ℝ) X])

end Diagonal061

namespace Diagonal061
open MeasureTheory

private theorem kernel_exact (U : ℝ) :
    (∫ t in Set.Icc (-1:ℝ) 1, ker U t) = (2 * Real.arctan U) / Real.pi := by
  have hf (t : ℝ) : ker U t = U * (1 + (U * t)^2)⁻¹ / Real.pi := by
    rw [ker, mul_pow]
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hf]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_left (f := fun y : ℝ => (1+y^2)⁻¹),
    integral_inv_one_add_sq, mul_one, mul_neg_one, Real.arctan_neg]
  ring

theorem kernel_mass {x : ℝ} (hx : 1 ≤ x) :
    let m := ∫ t in Set.Icc (-1:ℝ) 1, ker (x^4) t
    0 ≤ m ∧ m ≤ 1 ∧ 1 - m ≤ 2 / x^2 := by
  dsimp only
  rw [kernel_exact]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h4 : 0 < x^4 := by positivity
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr h4.le)) Real.pi_pos.le,
     (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two (x^4)]), ?_⟩
  have hle := Real.arctan_le_self (inv_pos.mpr h4).le
  rw [Real.arctan_inv_of_pos h4] at hle
  have hi : (x^4)⁻¹ ≤ (x^2)⁻¹ := by
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx (by decide : 2 ≤ 4))
  have hm := mul_le_mul_of_nonneg_right hpi (inv_pos.mpr (pow_pos hx0 2)).le
  have he : Real.pi - 2 * Real.arctan (x^4) ≤ 2 * (x^2)⁻¹ * Real.pi := by
    linarith
  rw [div_eq_mul_inv (2:ℝ), sub_le_iff_le_add', ← sub_le_iff_le_add,
    le_div_iff₀ Real.pi_pos]
  linarith

theorem kernel_moment {x : ℝ} (hx : 1 ≤ x) :
    (∫ t in Set.Icc (-1:ℝ) 1, ker (x^4) t * |t|) ≤ 3 / x^2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hc : Continuous (ker (x^4)) := by
    have hd : Continuous (fun t : ℝ => Real.pi * (1 + (x^4)^2*t^2)) :=
      continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
    have hn (t : ℝ) : Real.pi * (1 + (x^4)^2*t^2) ≠ 0 := by positivity
    exact (continuous_const (y := x^4)).div hd hn
  have hpt (t : ℝ) : (ker (x^4) t * |t|) * x^2 ≤ ker (x^4) t + 1 := by
    have h1 : |t| * x^2 ≤ 1 + t^2 * x^4 := by
      have hA := sq_nonneg (|t| * x^2 - 1)
      rw [sub_sq, mul_pow, sq_abs] at hA
      nlinarith only [hA, sq_nonneg (t * x^2)]
    have h2 : ker (x^4) t * (t^2 * x^4) ≤ 1 := by
      rw [ker, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith only [hpi, mul_le_mul_of_nonneg_right hpi (sq_nonneg (x^4 * t))]
    rw [mul_assoc]
    have hk : 0 ≤ ker (x^4) t := by unfold ker; positivity
    linarith only [h2, mul_le_mul_of_nonneg_left h1 hk]
  rw [le_div_iff₀ (by positivity : 0 < x^2), ← integral_mul_const]
  refine le_trans (setIntegral_mono_on
    (((hc.mul continuous_abs).mul continuous_const).integrableOn_Icc)
    ((hc.add continuous_const).integrableOn_Icc) measurableSet_Icc (fun t _ => hpt t)) ?_
  change (∫ t in Set.Icc (-1:ℝ) 1, ker (x^4) t + 1) ≤ 3
  rw [integral_add hc.integrableOn_Icc continuous_const.integrableOn_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1), smul_eq_mul]
  linarith [(kernel_mass hx).2.1]

end Diagonal061

namespace Diagonal061
open MeasureTheory
open Finset

private noncomputable def major (x d r c u : ℝ) : ℝ :=
  (Set.Icc (r-8*x*d) (r+8*x*d)).indicator (fun _ => |c|) u + |c| *d

private theorem major_integrable (x d r c : ℝ) :
    IntegrableOn (major x d r c) (Set.Icc x (2*x)) := by
  unfold major
  exact Integrable.add
    (Integrable.indicator (integrableOn_const (C := |c|) measure_Icc_lt_top.ne)
      (measurableSet_Icc (a := r-8*x*d) (b := r+8*x*d)))
    (integrableOn_const (C := |c| *d) measure_Icc_lt_top.ne)

private theorem major_bound (x d r c : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    (∫ u in Set.Icc x (2*x), major x d r c u) ≤ 17*x*d*|c| := by
  let W := Set.Icc (r-8*x*d) (r+8*x*d)
  have hi : Integrable (W.indicator (fun _ => |c|)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hc : IntegrableOn (fun _ : ℝ => |c| *d) (Set.Icc x (2*x)) :=
    integrableOn_const measure_Icc_lt_top.ne
  unfold major
  rw [integral_add hi.integrableOn hc]
  have hl : (∫ u in Set.Icc x (2*x), W.indicator (fun _ => |c|) u) ≤
       ∫ u, W.indicator (fun _ => |c|) u := by
    apply setIntegral_le_integral hi
    exact Filter.Eventually.of_forall fun u => Set.indicator_nonneg (fun _ _ => abs_nonneg c) u
  refine le_trans (add_le_add_left hl _) ?_
  have hh : r-8*x*d ≤ r+8*x*d := by nlinarith
  unfold W
  rw [integral_indicator measurableSet_Icc, setIntegral_const, setIntegral_const,
      Real.volume_real_Icc_of_le hh, Real.volume_real_Icc_of_le (by linarith : x ≤ 2*x),
      smul_eq_mul, smul_eq_mul]
  exact le_of_eq (by ring)

private theorem major_mono {x d r s e c u : ℝ} (hd : 0 ≤ d) (hs : |s-r| ≤ 8*x*d)
    (he : |e-1| ≤ d) :
    |(if r ≤ u then c else 0) - e * (if s ≤ u then c else 0)| ≤
      major x d r c u := by
  let W := Set.Icc (r-8*x*d) (r+8*x*d)
  have hn : 0 ≤ W.indicator (fun _ => |c|) u :=
    Set.indicator_nonneg (fun _ _ => abs_nonneg c) _
  have hp := mul_nonneg (abs_nonneg c) hd
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  have hsmall : |c-e*c| ≤ |c| *d := by
    rw [show c-e*c = c*(1-e) by ring, abs_mul, abs_sub_comm (1:ℝ)]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  change _ ≤ W.indicator (fun _ => |c|) u + |c| * d
  split_ifs with a b b
  · exact hsmall.trans (le_add_of_nonneg_left hn)
  · have hi : u ∈ W := ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_mem hi, mul_zero, sub_zero]
    exact le_add_of_nonneg_right hp
  · have hi : u ∈ W := ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_mem hi, show 0-e*c = -c + (c-e*c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add le_rfl hsmall
  · simpa only [mul_zero, sub_zero, abs_zero] using add_nonneg hn hp

theorem shift_integral (X : ℕ) (hx : 3 ≤ X)
    (hm : (∑ a ∈ grid X, ∑ b ∈ grid X, |z a * z b|) ≤ 10000 * (X:ℝ)^2)
    (v w : ℝ) (hv : v ∈ Set.Icc (-1:ℝ) 1) (hw : w ∈ Set.Icc (-1:ℝ) 1) :
    (∫ u in Set.Icc (X:ℝ) (2*(X:ℝ)),
      |cut X u - Real.exp (-(v+w)/2) * cross X u v w|) ≤
      1000000 * (X:ℝ)^3 * (|v| + |w|) := by
  let x := (X:ℝ)
  let d := |v| + |w|
  let e := Real.exp (-(v+w)/2)
  have hx3 : 3 ≤ x := by unfold x; exact_mod_cast hx
  have hx0 : 0 ≤ x := by linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have hav : |v| ≤ 1 := abs_le.mpr hv
  have haw : |w| ≤ 1 := abs_le.mpr hw
  have he : |e-1| ≤ d := by
    have hi : |-(v+w)/2| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_add_le v w]
    refine (Real.abs_exp_sub_one_le hi).trans ?_
    unfold d
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_add_le v w]
  have hterm (a : ℕ) (ha : a ∈ grid X) (s : ℝ) (hs : |s| ≤ 1) :
      |(a:ℝ)*Real.exp (-s)-a| ≤ 8*x*|s| := by
    have ha' := (mem_Icc.mp ha).2
    have ha4 : (a:ℝ) ≤ 4*x := by
      have hh : a ≤ 4*X := by omega
      unfold x
      exact_mod_cast hh
    have h := Real.abs_exp_sub_one_le (show |-s| ≤ 1 by rwa [abs_neg])
    rw [abs_neg] at h
    rw [show (a:ℝ)*Real.exp (-s)-a = a*(Real.exp (-s)-1) by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg a)]
    calc
      _ ≤ 4*x*(2*|s|) := by gcongr
      _ = _ := by ring
  let f := fun (a b : ℕ) => major x d ((a:ℝ)+b) (z a*z b)
  have hi (a b : ℕ) : IntegrableOn (f a b) (Set.Icc x (2*x)) := major_integrable ..
  have hi' (a : ℕ) : IntegrableOn (fun u => ∑ b ∈ grid X, f a b u) (Set.Icc x (2*x)) :=
    integrable_finsetSum _ fun b _ => hi a b
  have hp (u : ℝ) :
      |cut X u - e * cross X u v w| ≤ ∑ a ∈ grid X, ∑ b ∈ grid X, f a b u := by
    unfold cut cross
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun a ha => ?_)
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun b hb => ?_)
    apply major_mono hd _ he
    rw [show (a:ℝ) * Real.exp (-v) + (b:ℝ)*Real.exp (-w) - (a+b) =
      ((a:ℝ)*Real.exp (-v) - a) + ((b:ℝ)*Real.exp (-w) - b) by ring]
    refine le_trans (abs_add_le _ _) ?_
    unfold d
    rw [mul_add]
    exact add_le_add (hterm a ha v hav) (hterm b hb w haw)
  calc
    _ ≤ ∫ u in Set.Icc x (2*x), ∑ a ∈ grid X, ∑ b ∈ grid X, f a b u := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => abs_nonneg _)
        (integrable_finsetSum _ (fun a _ => hi' a)) (Filter.Eventually.of_forall hp)
    _ = ∑ a ∈ grid X, ∑ b ∈ grid X, ∫ u in Set.Icc x (2*x), f a b u := by
      rw [integral_finsetSum _ (fun a _ => hi' a)]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ (fun b _ => hi a b)]
    _ ≤ 17*x*d*(∑ a ∈ grid X, ∑ b ∈ grid X, |z a*z b|) := by
      simp_rw [Finset.mul_sum]
      exact sum_le_sum fun a _ => sum_le_sum fun b _ => major_bound x d _ _ hx0 hd
    _ ≤ 17*x*d*(10000*x^2) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      change _ ≤ 1000000*x^3*d
      nlinarith [show 0 ≤ x^3*d by positivity]

end Diagonal061

namespace Diagonal061
open MeasureTheory Filter Function
noncomputable section

abbrev band := Set.Icc (-1:ℝ) 1
abbrev ν : Measure ℝ := volume.restrict band
abbrev box := ν.prod ν
abbrev spanX (x : ℝ) := Set.Icc x (2*x)
abbrev μ (x : ℝ) : Measure ℝ := volume.restrict (spanX x)

def density (x : ℝ) (p : ℝ × ℝ) :=
  ker (x^4) p.1 * ker (x^4) p.2

def mass (x : ℝ) := ∫ t, ker (x^4) t ∂ν

def moment (x : ℝ) := ∫ t, ker (x^4) t * |t| ∂ν

def defect (X : ℕ) (u : ℝ) (p : ℝ × ℝ) :=
  density X p * (cut X u - Real.exp (-(p.1+p.2)/2) * cross X u p.1 p.2)

def loss (X : ℕ) (u : ℝ) := ∫ p, |defect X u p| ∂box

theorem box_ae : ∀ᵐ p ∂box, p.1 ∈ band ∧ p.2 ∈ band := by
  have h : ∀ᵐ v ∂ν, v ∈ band := ae_restrict_mem measurableSet_Icc
  exact (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae h)

theorem ker_cont (x : ℝ) : Continuous (ker (x^4)) := by
  change Continuous (fun v : ℝ => x^4 / (Real.pi * (1 + (x^4)^2 * v^2)))
  exact Continuous.div (f := fun _ => x^4) (g := fun v : ℝ => Real.pi * (1 + (x^4)^2 * v^2)) continuous_const (by fun_prop) (fun _ => by positivity)

theorem ker_nn (x v : ℝ) : 0 ≤ ker (x^4) v := by
  unfold ker
  positivity

theorem int_ker (x : ℝ) : Integrable (ker (x^4)) ν :=
  (ker_cont x).continuousOn.integrableOn_Icc

theorem int_moment (x : ℝ) : Integrable (fun t => ker (x^4) t * |t|) ν :=
  ((ker_cont x).mul continuous_id.abs).continuousOn.integrableOn_Icc

theorem density_nn (x : ℝ) (p : ℝ × ℝ) : 0 ≤ density x p :=
  mul_nonneg (ker_nn x _) (ker_nn x _)

theorem int_density (x : ℝ) : Integrable (density x) box :=
  (int_ker x).mul_prod (int_ker x)

theorem density_eq (x : ℝ) : (∫ p, density x p ∂box) = mass x ^ 2 := by
  rw [sq]
  exact integral_prod_mul (ker (x^4)) (ker (x^4))

theorem int_drift (x : ℝ) :
    Integrable (fun p => density x p * (|p.1| + |p.2|)) box ∧
    (∫ p, density x p * (|p.1| + |p.2|) ∂box) = 2 * moment x * mass x := by
  let g := fun t => ker (x^4) t * |t|
  let f := ker (x^4)
  have he : (fun p : ℝ × ℝ => density x p * (|p.1| + |p.2|)) =
      fun p => g p.1 * f p.2 + f p.1 * g p.2 := by
    ext p
    dsimp [g,f,density]
    ring
  rw [he]
  have hgf := (int_moment x).mul_prod (int_ker x)
  have hfg := (int_ker x).mul_prod (int_moment x)
  refine ⟨hgf.add hfg, ?_⟩
  rw [integral_add hgf hfg, integral_prod_mul g f, integral_prod_mul f g]
  change moment x * mass x + mass x * moment x = _
  ring

theorem grid_indicator_bound (X : ℕ) (hx : 3 ≤ X) (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    |∑ a ∈ grid X, ∑ b ∈ grid X, if P a b then z a * z b else 0| ≤ 10000 * (X:ℝ)^2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (grid_mass X hx))
  refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun b _ => ?_
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem cut_bound (X : ℕ) (hx : 3 ≤ X) (u : ℝ) : |cut X u| ≤ 10000 * (X:ℝ)^2 :=
  grid_indicator_bound X hx fun a b => (a:ℝ) + b ≤ u

theorem defect_bound (X : ℕ) (hx : 3 ≤ X) (u : ℝ) (p : ℝ × ℝ)
    (hp : p.1 ∈ band ∧ p.2 ∈ band) :
    |defect X u p| ≤ density X p * (40000 * (X:ℝ)^2) := by
  have hc : |cross X u p.1 p.2| ≤ 10000 * (X:ℝ)^2 :=
    grid_indicator_bound X hx fun a b => (a:ℝ)*Real.exp (-p.1)+(b:ℝ)*Real.exp (-p.2) ≤ u
  have he : Real.exp (-(p.1+p.2)/2) ≤ 3 := by
    have h := Real.exp_le_exp.mpr (show -(p.1+p.2)/2 ≤ 1 by linarith [hp.1.1,hp.2.1])
    linarith [Real.exp_one_lt_d9]
  rw [defect, abs_mul, abs_of_nonneg (density_nn _ _)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (density_nn _ _)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  linarith [mul_le_mul he hc (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3), cut_bound X hx u]

theorem measurable_defect (X : ℕ) : Measurable (uncurry (defect X)) := by
  have hd : Measurable (density (X:ℝ)) :=
    ((ker_cont _).measurable.comp measurable_fst).mul
      ((ker_cont _).measurable.comp measurable_snd)
  change Measurable (fun q : ℝ × ℝ × ℝ => density X q.2 *
    (cut X q.1 - Real.exp (-(q.2.1+q.2.2)/2) * cross X q.1 q.2.1 q.2.2))
  refine (hd.comp measurable_snd).mul (Measurable.sub ?_ (Measurable.mul (by fun_prop) ?_))
  · change Measurable (fun q : ℝ × ℝ × ℝ => cut X q.1)
    unfold cut
    refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => ?_
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const measurable_const
  · change Measurable (fun q : ℝ × ℝ × ℝ => cross X q.1 q.2.1 q.2.2)
    unfold cross
    refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => ?_
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_fst) measurable_const measurable_const

theorem int_defect (X : ℕ) (hx : 3 ≤ X) (u : ℝ) : Integrable (defect X u) box := by
  apply ((int_density X).mul_const (40000 * (X:ℝ)^2)).mono'
  · exact ((measurable_defect X).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [box_ae] with p hp
  simpa only [Real.norm_eq_abs] using defect_bound X hx u p hp

theorem int_all (X : ℕ) (hx : 3 ≤ X) :
    Integrable (uncurry (defect X)) ((μ X).prod box) := by
  apply (((int_density X).mul_const (40000 * (X:ℝ)^2)).comp_snd (μ X)).mono'
  · exact (measurable_defect X).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae box_ae] with p hp
  rw [Real.norm_eq_abs]
  exact defect_bound X hx p.1 p.2 hp

theorem defect_eq (X : ℕ) (hx : 3 ≤ X) (u : ℝ) :
    (∫ p, defect X u p ∂box) = mass X ^ 2 * cut X u - smooth X u := by
  let g := fun p : ℝ × ℝ => density X p * Real.exp (-(p.1+p.2)/2) * cross X u p.1 p.2
  have he : g = fun p => density X p * cut X u - defect X u p := by
    ext p
    dsimp [g,defect]
    ring
  have hg : Integrable g box := by
    rw [he]
    exact ((int_density X).mul_const _).sub (int_defect X hx u)
  have hs : smooth X u = ∫ p, g p ∂box := (integral_prod g hg).symm
  rw [hs, he, integral_sub ((int_density X).mul_const _) (int_defect X hx u),
    integral_mul_const, density_eq]
  ring

end
end Diagonal061

namespace Diagonal061
open MeasureTheory Function

theorem bound_mass {x : ℝ} (hx : 1 ≤ x) : mass x ^ 2 ≤ 1 ∧ 1 - mass x ^ 2 ≤ 4 / x^2 := by
  obtain ⟨(ha : 0 ≤ mass x), (hb : mass x ≤ 1), (hc : 1 - mass x ≤ 2 / x^2)⟩ := kernel_mass hx
  constructor
  · nlinarith
  rw [show (4:ℝ) / x^2 = 2 * (2 / x^2) by ring]
  nlinarith [sq_nonneg (1 - mass x)]

theorem cut_error (X : ℕ) (hx : 3 ≤ X) (u : ℝ) (hu : u ∈ spanX X) :
    |S ⌊u⌋₊ - mass X ^ 2 * cut X u| ≤ 40100 * (X:ℝ) := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have h2 : (0:ℝ) < X := by linarith
  obtain ⟨hm,he⟩ := bound_mass h1
  rw [show S ⌊u⌋₊ - mass X ^ 2 * cut X u = (S ⌊u⌋₊ - cut X u) +
      ((1 - mass X ^ 2) * cut X u) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hm)]
  have hm' := mul_le_mul he (cut_bound X hx u) (abs_nonneg _) (by positivity)
  rw [show 4 / (X:ℝ)^2 * (10000 * (X:ℝ)^2) = 40000 by field_simp; ring] at hm'
  linarith [edge X hx u hu]

theorem loss_max (X : ℕ) (hx : 3 ≤ X) (u : ℝ) : loss X u ≤ 40000 * (X:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  unfold loss
  have hi := (int_density X).mul_const (40000 * (X:ℝ)^2)
  refine (integral_mono_ae (int_defect X hx u).abs hi ?_).trans ?_
  · filter_upwards [box_ae] with p hp
    exact defect_bound X hx u p hp
  rw [integral_mul_const,density_eq]
  exact mul_le_of_le_one_left (by positivity) (bound_mass h1).1

theorem loss_bound (X : ℕ) (hx : 3 ≤ X) (u : ℝ) (hu : u ∈ spanX X) :
    (S ⌊u⌋₊ - smooth X u)^2 / u^3 ≤
      5000000000 / (X:ℝ) + (80000 / (X:ℝ)) * loss X u := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hp : (0:ℝ) < X := by linarith
  have ha := cut_error X hx u hu
  have hb : |mass X ^ 2 * cut X u - smooth X u| ≤ loss X u := by
    rw [← defect_eq X hx u]
    exact abs_integral_le_integral_abs
  have hn : 0 ≤ loss X u := (abs_nonneg _).trans hb
  have hd := loss_max X hx u
  have h : |S ⌊u⌋₊ - smooth X u| ≤ 40100 * (X:ℝ) + loss X u :=
    (abs_sub_le _ (mass X ^ 2 * cut X u) _).trans (add_le_add ha hb)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (X:ℝ)^3)
    (pow_le_pow_left₀ hp.le hu.1 3)).trans ?_
  field_simp
  nlinarith only [hs,sq_nonneg (40100*(X:ℝ)-loss X u),
    mul_le_mul_of_nonneg_right hd hn,sq_nonneg (X:ℝ)]

theorem int_loss (X : ℕ) (hx : 3 ≤ X) : Integrable (loss X) (μ X) :=
  (int_all X hx).abs.integral_prod_left

theorem loss_integral (X : ℕ) (hx : 3 ≤ X)
    (hstep : ∀ (v w : ℝ), v ∈ band → w ∈ band →
      (∫ u, |cut X u - Real.exp (-(v+w)/2) * cross X u v w| ∂μ X) ≤
        1000000 * (X:ℝ)^3 * (|v| + |w|)) :
    (∫ u, loss X u ∂μ X) ≤ 6000000 * (X:ℝ) := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hp : (0:ℝ) < X := by linarith
  have hi : Integrable (uncurry (fun u p => |defect X u p|)) ((μ X).prod box) :=
    (int_all X hx).abs
  unfold loss
  rw [integral_integral_swap hi]
  refine (integral_mono_ae hi.integral_prod_right
    ((int_drift X).1.const_mul (1000000 * (X:ℝ)^3)) ?_).trans ?_
  · filter_upwards [box_ae] with p hp'
    change (∫ u, |defect X u p| ∂μ X) ≤ _
    simp only [defect,abs_mul,abs_of_nonneg (density_nn X p)]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hstep p.1 p.2 hp'.1 hp'.2) (density_nn X p)).trans_eq (by ring)
  rw [integral_const_mul, (int_drift X).2]
  have hm : moment X ≤ 3 / (X:ℝ)^2 := kernel_moment h1
  have hm' : 0 ≤ moment X := integral_nonneg fun t => mul_nonneg (ker_nn _ _) (abs_nonneg _)
  have ha : mass X ≤ 1 := (kernel_mass h1).2.1
  calc
    _ ≤ 1000000 * (X:ℝ)^3 * (2 * (3 / (X:ℝ)^2) * 1) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (by positivity) ha).trans (mul_le_mul_of_nonneg_left hm (by norm_num) |>.trans_eq (by ring)))
        (by positivity)
    _ = _ := by field_simp; ring

end Diagonal061

namespace Diagonal061
open MeasureTheory Function

theorem integrated (X : ℕ) (hx : 3 ≤ X)
    (hstep : ∀ (v w : ℝ), v ∈ band → w ∈ band →
      (∫ u, |cut X u - Real.exp (-(v+w)/2) * cross X u v w| ∂μ X) ≤
        1000000 * (X:ℝ)^3 * (|v| + |w|)) :
    (∫ u, (S ⌊u⌋₊ - smooth X u)^2 / u^3 ∂μ X) ≤ 485000000000 := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hp : (0:ℝ) < X := by linarith
  have hc : Integrable (fun _ : ℝ => 5000000000 / (X:ℝ)) (μ X) := integrable_const _
  have hi := (int_loss X hx).const_mul (80000 / (X:ℝ))
  have hl : ∀ᵐ u ∂μ X, u ∈ spanX X := ae_restrict_mem measurableSet_Icc
  have hs : AEStronglyMeasurable (smooth X) (μ X) := by
    have hk : Measurable (cut X) := by
      unfold cut
      refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => ?_
      exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
    have he : smooth X = fun u => mass X ^ 2 * cut X u - ∫ p, defect X u p ∂box := by
      ext u
      rw [defect_eq X hx u]
      ring
    rw [he]
    exact (measurable_const.mul hk).aestronglyMeasurable.sub
      (int_all X hx).integral_prod_left.aestronglyMeasurable
  have ht : Measurable (fun u : ℝ => S ⌊u⌋₊) :=
    (measurable_of_countable S).comp measurable_id.nat_floor
  have hu : Integrable (fun u => (S ⌊u⌋₊ - smooth X u)^2 / u^3) (μ X) := by
    apply (hc.add hi).mono'
    · exact ((ht.aemeasurable.sub hs.aemeasurable).pow_const 2 |>.div (measurable_id.pow_const 3).aemeasurable).aestronglyMeasurable
    filter_upwards [hl] with u hu
    have hu0 : 0 < u := hp.trans_le hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact loss_bound X hx u hu
  refine (integral_mono_ae hu (hc.add hi) ?_).trans ?_
  · filter_upwards [hl] with u hu
    exact loss_bound X hx u hu
  simp only [Pi.add_apply]
  rw [integral_add hc hi,integral_const_mul]
  have hv : (∫ _u, 5000000000 / (X:ℝ) ∂μ X) = 5000000000 := by
    unfold μ spanX
    rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : (X:ℝ) ≤ 2 * X),smul_eq_mul]
    field_simp
    ring
  rw [hv]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (loss_integral X hx hstep)
    (by positivity : 0 ≤ 80000 / (X:ℝ))) _).trans_eq (by field_simp; ring)

end Diagonal061

theorem Conjectures.TriangleLogSaving.D061 : (∃ C : ℝ, 0 < C ∧
  ∀ (X : ℕ), 3 ≤ X →
    let U : ℝ := ((X : ℝ) ^ 4)
    let PU : ℝ → ℝ := fun v => U / (Real.pi * (1 + U ^ 2 * v ^ 2))
    let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
    let S : ℕ → ℝ := fun n =>
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n - a), z a * z b
    let SU : ℝ → ℝ := fun u =>
      ∫ v in Set.Icc (-1 : ℝ) 1,
        ∫ w in Set.Icc (-1 : ℝ) 1,
          PU v * PU w * Real.exp (-(v + w) / 2) *
            (∑ a ∈ Finset.Icc 2 (2 * X + 4),
              ∑ b ∈ Finset.Icc 2 (2 * X + 4),
                if (a : ℝ) * Real.exp (-v) + (b : ℝ) * Real.exp (-w) ≤ u
                then z a * z b else 0)
    (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), (S ⌊u⌋₊ - SU u) ^ 2 / (u ^ 3)) ≤ C) := by
  refine ⟨485000000000, by norm_num, ?_⟩
  intro X hx
  exact Diagonal061.integrated X hx
    (Diagonal061.shift_integral X hx (Diagonal061.grid_mass X hx))
