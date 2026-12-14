import Conjectures.Tfc.Remark11SphereTransport.Stereo
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped Pointwise BigOperators

noncomputable section

namespace TfcRemark11SphereAux

/-! ### Section 6: Rodrigues Polynomial, Gegenbauer ODE, Uniqueness, and l-Fold IBP -/

def fallingProd (c : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (c - (i : ℝ))

lemma fallingProd_zero (c : ℝ) : fallingProd c 0 = 1 := by
  simp [fallingProd]

lemma fallingProd_succ (c : ℝ) (j : ℕ) :
    fallingProd c (j + 1) = fallingProd c j * (c - (j : ℝ)) := by
  simp [fallingProd, Finset.prod_range_succ]

def rodriguesD (l : ℕ) (ν : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * fallingProd ((l : ℝ) + ν) j *
      fallingProd ((l : ℝ) + ν) (r - j) *
      (1 - t) ^ ((l : ℝ) + ν - (j : ℝ)) * (1 + t) ^ ((l : ℝ) + ν - ((r - j : ℕ) : ℝ))

lemma hasDerivAt_rodriguesD (l : ℕ) (ν : ℝ) (r : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (rodriguesD l ν r) (rodriguesD l ν (r + 1) t) t := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  let c : ℝ := (l : ℝ) + ν
  let T : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * fallingProd c k * fallingProd c (r + 1 - k) *
      (1 - t) ^ (c - (k : ℝ)) * (1 + t) ^ (c - ((r + 1 - k : ℕ) : ℝ))
  have hterm : ∀ j ∈ Finset.range (r + 1),
      HasDerivAt
        (fun s : ℝ =>
          (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * fallingProd c j * fallingProd c (r - j) *
            (1 - s) ^ (c - (j : ℝ)) * (1 + s) ^ (c - ((r - j : ℕ) : ℝ)))
        ((Nat.choose r j : ℝ) * T (j + 1) + (Nat.choose r j : ℝ) * T j) t := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hd1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (c - (j : ℝ)))
        ((c - (j : ℝ)) * (1 - t) ^ (c - (j : ℝ) - 1) * (-1)) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const (p := c - (j : ℝ)) (Or.inl h1.ne')).congr_deriv ?_
      dsimp only [Pi.sub_apply, id_eq]; ring
    have hd2 : HasDerivAt (fun s : ℝ => (1 + s) ^ (c - ((r - j : ℕ) : ℝ)))
        ((c - ((r - j : ℕ) : ℝ)) * (1 + t) ^ (c - ((r - j : ℕ) : ℝ) - 1) * 1) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).rpow_const (p := c - ((r - j : ℕ) : ℝ)) (Or.inl h2.ne')).congr_deriv ?_
      dsimp only [Pi.add_apply, id_eq]; ring
    have hmul := (hd1.mul hd2).const_mul ((-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * fallingProd c j * fallingProd c (r - j))
    have hfun : (fun s : ℝ =>
          (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * fallingProd c j * fallingProd c (r - j) *
            (1 - s) ^ (c - (j : ℝ)) * (1 + s) ^ (c - ((r - j : ℕ) : ℝ))) =
        fun s =>
          (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * fallingProd c j * fallingProd c (r - j) *
            ((1 - s) ^ (c - (j : ℝ)) * (1 + s) ^ (c - ((r - j : ℕ) : ℝ))) := by
      ext s; ring
    rw [hfun]
    refine hmul.congr_deriv ?_
    have he1 : c - (j : ℝ) - 1 = c - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have he2 : r + 1 - j = (r - j) + 1 := by omega
    have he3 : c - ((r - j : ℕ) : ℝ) - 1 = c - ((r + 1 - j : ℕ) : ℝ) := by rw [he2]; push_cast; ring
    have he4 : r + 1 - (j + 1) = r - j := by omega
    dsimp only [T]
    rw [he1, he3, he4, pow_succ, fallingProd_succ c j, he2, fallingProd_succ c (r - j)]
    ring
  have hsum := HasDerivAt.sum hterm
  have hsum' : HasDerivAt (rodriguesD l ν r)
      (∑ i ∈ Finset.range (r + 1), ((Nat.choose r i : ℝ) * T (i + 1) + (Nat.choose r i : ℝ) * T i)) t := by
    convert hsum using 1
    ext s
    simp [rodriguesD, c, Finset.sum_apply]
  refine hsum'.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have hA : ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * T (j + 1) =
      (∑ j ∈ Finset.range r, (Nat.choose r j : ℝ) * T (j + 1)) + T (r + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hB : ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * T j =
      T 0 + ∑ j ∈ Finset.range r, (Nat.choose r (j + 1) : ℝ) * T (j + 1) := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm]
  rw [hA, hB]
  have hcomb : (∑ j ∈ Finset.range r, (Nat.choose r j : ℝ) * T (j + 1)) +
      (∑ j ∈ Finset.range r, (Nat.choose r (j + 1) : ℝ) * T (j + 1)) =
      ∑ j ∈ Finset.range r, (Nat.choose (r + 1) (j + 1) : ℝ) * T (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← Nat.cast_add, Nat.choose_succ_succ]
  have hrhs : rodriguesD l ν (r + 1) t =
      T 0 + (∑ j ∈ Finset.range r, (Nat.choose (r + 1) (j + 1) : ℝ) * T (j + 1)) + T (r + 1) := by
    have hfull : rodriguesD l ν (r + 1) t = ∑ k ∈ Finset.range (r + 2), (Nat.choose (r + 1) k : ℝ) * T k := by
      dsimp only [rodriguesD, T, c]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfull, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right]
    simp only [Nat.cast_one, one_mul]
    ring
  rw [hrhs]
  linarith

lemma rodriguesD_ode_zero (l : ℕ) (ν : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - t ^ (2 : ℕ)) * rodriguesD l ν 1 t + 2 * ((l : ℝ) + ν) * t * rodriguesD l ν 0 t = 0 := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  let c : ℝ := (l : ℝ) + ν
  have hD0 : rodriguesD l ν 0 t = (1 - t) ^ c * (1 + t) ^ c := by
    simp [rodriguesD, fallingProd_zero, c]
  have hD1 : rodriguesD l ν 1 t =
      c * (1 - t) ^ c * (1 + t) ^ (c - 1) - c * (1 - t) ^ (c - 1) * (1 + t) ^ c := by
    simp only [rodriguesD, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, fallingProd_zero,
      fallingProd_succ, Nat.cast_zero, Nat.cast_one, sub_zero, pow_zero, pow_one, c]
    ring
  have hp1 : (1 - t) * (1 - t) ^ (c - 1) = (1 - t) ^ c := by
    conv_rhs => rw [show c = 1 + (c - 1) by ring, Real.rpow_add h1, Real.rpow_one]
  have hp2 : (1 + t) * (1 + t) ^ (c - 1) = (1 + t) ^ c := by
    conv_rhs => rw [show c = 1 + (c - 1) by ring, Real.rpow_add h2, Real.rpow_one]
  rw [hD0, hD1]
  have hfac : 1 - t ^ (2 : ℕ) = (1 - t) * (1 + t) := by ring
  rw [hfac]
  calc (1 - t) * (1 + t) * (c * (1 - t) ^ c * (1 + t) ^ (c - 1) - c * (1 - t) ^ (c - 1) * (1 + t) ^ c) +
        2 * c * t * ((1 - t) ^ c * (1 + t) ^ c)
      = c * (1 - t) * (1 - t) ^ c * ((1 + t) * (1 + t) ^ (c - 1)) -
        c * (1 + t) * ((1 - t) * (1 - t) ^ (c - 1)) * (1 + t) ^ c +
        2 * c * t * ((1 - t) ^ c * (1 + t) ^ c) := by ring
    _ = c * (1 - t) * (1 - t) ^ c * (1 + t) ^ c -
        c * (1 + t) * (1 - t) ^ c * (1 + t) ^ c +
        2 * c * t * ((1 - t) ^ c * (1 + t) ^ c) := by rw [hp1, hp2]
    _ = 0 := by ring

lemma rodriguesD_ode_succ (l : ℕ) (ν : ℝ) (k : ℕ) :
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - t ^ (2 : ℕ)) * rodriguesD l ν (k + 2) t +
        2 * ((l : ℝ) + ν - (k : ℝ) - 1) * t * rodriguesD l ν (k + 1) t +
        ((k : ℝ) + 1) * (2 * ((l : ℝ) + ν) - (k : ℝ)) * rodriguesD l ν k t = 0 := by
  let c : ℝ := (l : ℝ) + ν
  induction k with
  | zero =>
    intro t ht
    let F : ℝ → ℝ := fun s => (1 - s ^ (2 : ℕ)) * rodriguesD l ν 1 s + 2 * c * s * rodriguesD l ν 0 s
    have hF0 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, F s = 0 := fun s hs => rodriguesD_ode_zero l ν hs
    have hF_deriv0 : HasDerivAt F 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hF0 s hs
    have hd_poly : HasDerivAt (fun s : ℝ => 1 - s ^ (2 : ℕ)) (-2 * t) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      convert this using 1; ring
    have hd_lin : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * c)
    have hF_deriv : HasDerivAt F
        ((1 - t ^ (2 : ℕ)) * rodriguesD l ν 2 t + 2 * (c - 1) * t * rodriguesD l ν 1 t +
          2 * c * rodriguesD l ν 0 t) t := by
      have h := (hd_poly.mul (hasDerivAt_rodriguesD l ν 1 ht)).add
        (hd_lin.mul (hasDerivAt_rodriguesD l ν 0 ht))
      refine h.congr_deriv ?_; ring
    have heq := hF_deriv.unique hF_deriv0
    simpa [c] using heq
  | succ k ih =>
    intro t ht
    let F : ℝ → ℝ := fun s =>
      (1 - s ^ (2 : ℕ)) * rodriguesD l ν (k + 2) s +
        2 * (c - (k : ℝ) - 1) * s * rodriguesD l ν (k + 1) s +
        ((k : ℝ) + 1) * (2 * c - (k : ℝ)) * rodriguesD l ν k s
    have hF_deriv0 : HasDerivAt F 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ih s hs
    have hd_poly : HasDerivAt (fun s : ℝ => 1 - s ^ (2 : ℕ)) (-2 * t) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      convert this using 1; ring
    have hd_lin : HasDerivAt (fun s : ℝ => 2 * (c - (k : ℝ) - 1) * s) (2 * (c - (k : ℝ) - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (c - (k : ℝ) - 1))
    have hF_deriv : HasDerivAt F
        ((1 - t ^ (2 : ℕ)) * rodriguesD l ν (k + 3) t +
          2 * (c - ((k + 1 : ℕ) : ℝ) - 1) * t * rodriguesD l ν (k + 2) t +
          (((k + 1 : ℕ) : ℝ) + 1) * (2 * c - ((k + 1 : ℕ) : ℝ)) * rodriguesD l ν (k + 1) t) t := by
      have h := ((hd_poly.mul (hasDerivAt_rodriguesD l ν (k + 2) ht)).add
        (hd_lin.mul (hasDerivAt_rodriguesD l ν (k + 1) ht))).add
        ((hasDerivAt_rodriguesD l ν k ht).const_mul (((k : ℝ) + 1) * (2 * c - (k : ℝ))))
      refine h.congr_deriv ?_; push_cast; ring
    exact hF_deriv.unique hF_deriv0

def rodriguesPoly (l : ℕ) (ν : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (l + 1),
    Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose l j : ℝ) * fallingProd ((l : ℝ) + ν) j *
      fallingProd ((l : ℝ) + ν) (l - j)) *
      (1 - Polynomial.X) ^ (l - j) * (1 + Polynomial.X) ^ j

lemma rodriguesD_eq_weight_mul_poly (l : ℕ) (ν : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    rodriguesD l ν l t = (1 - t ^ (2 : ℕ)) ^ ν * (rodriguesPoly l ν).eval t := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  have hfac : (1 - t ^ (2 : ℕ)) ^ ν = (1 - t) ^ ν * (1 + t) ^ ν := by
    rw [show 1 - t ^ (2 : ℕ) = (1 - t) * (1 + t) by ring, Real.mul_rpow h1.le h2.le]
  have heval_sum : (rodriguesPoly l ν).eval t = ∑ j ∈ Finset.range (l + 1),
      (Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose l j : ℝ) * fallingProd ((l : ℝ) + ν) j *
        fallingProd ((l : ℝ) + ν) (l - j)) *
        (1 - Polynomial.X) ^ (l - j) * (1 + Polynomial.X) ^ j).eval t := by
    unfold rodriguesPoly
    exact map_sum (Polynomial.evalRingHom t) _ _
  rw [hfac, heval_sum, Finset.mul_sum]
  unfold rodriguesD
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  have hp1 : (1 - t) ^ ((l : ℝ) + ν - (j : ℝ)) = (1 - t) ^ ν * (1 - t) ^ (l - j) := by
    rw [← Real.rpow_natCast (1 - t) (l - j), ← Real.rpow_add h1, Nat.cast_sub hjl]
    congr 1; ring
  have hp2 : (1 + t) ^ ((l : ℝ) + ν - ((l - j : ℕ) : ℝ)) = (1 + t) ^ ν * (1 + t) ^ j := by
    rw [← Real.rpow_natCast (1 + t) j, ← Real.rpow_add h2, Nat.cast_sub hjl]
    congr 1; ring
  rw [hp1, hp2]
  ring

lemma rodriguesPoly_eval_one (l : ℕ) (ν : ℝ) :
    (rodriguesPoly l ν).eval 1 = (-2 : ℝ) ^ l * ∏ j ∈ Finset.range l, (ν + 1 + (j : ℝ)) := by
  have heval_sum : (rodriguesPoly l ν).eval 1 = ∑ j ∈ Finset.range (l + 1),
      (Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose l j : ℝ) * fallingProd ((l : ℝ) + ν) j *
        fallingProd ((l : ℝ) + ν) (l - j)) *
        (1 - Polynomial.X) ^ (l - j) * (1 + Polynomial.X) ^ j).eval 1 := by
    unfold rodriguesPoly
    exact map_sum (Polynomial.evalRingHom (1 : ℝ)) _ _
  rw [heval_sum, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range l,
      Polynomial.eval 1
        (Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose l j : ℝ) * fallingProd ((l : ℝ) + ν) j *
          fallingProd ((l : ℝ) + ν) (l - j)) *
          (1 - Polynomial.X) ^ (l - j) * (1 + Polynomial.X) ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : j < l := Finset.mem_range.mp hj
    have hpos : l - j ≠ 0 := by omega
    simp [zero_pow hpos]
  rw [hzero, zero_add]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Nat.choose_self, Nat.sub_self,
    fallingProd_zero, pow_zero, Nat.cast_one, mul_one, one_add_one_eq_two]
  have hprod : fallingProd ((l : ℝ) + ν) l = ∏ j ∈ Finset.range l, (ν + 1 + (j : ℝ)) := by
    unfold fallingProd
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjl : j < l := Finset.mem_range.mp hj
    have hsub : ((l - 1 - j : ℕ) : ℝ) = (l : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]; ring
  rw [hprod]
  have h2l : (-1 : ℝ) ^ l * (2 : ℝ) ^ l = (-2 : ℝ) ^ l := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ l * (∏ j ∈ Finset.range l, (ν + 1 + (j : ℝ))) * 2 ^ l
      = ((-1 : ℝ) ^ l * 2 ^ l) * ∏ j ∈ Finset.range l, (ν + 1 + (j : ℝ)) := by ring
    _ = (-2 : ℝ) ^ l * ∏ j ∈ Finset.range l, (ν + 1 + (j : ℝ)) := by rw [h2l]

lemma rodriguesPoly_gegenbauer_ode (N l : ℕ) :
    let ν : ℝ := (N : ℝ) / 2 - 1
    let G : Polynomial ℝ := rodriguesPoly l ν
    (1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative G) -
      Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative G +
      Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * G = 0 := by
  intro ν G
  let Q : Polynomial ℝ :=
    (1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative G) -
      Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative G +
      Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * G
  have hroot : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, Q.eval t = 0 := by
    intro t ht
    have h1t2 : 0 < 1 - t ^ (2 : ℕ) := by nlinarith [ht.1, ht.2]
    have hd_w : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (1 - u ^ (2 : ℕ)) ^ ν) (ν * (1 - s ^ (2 : ℕ)) ^ (ν - 1) * (-2 * s)) s := by
      intro s hs
      have hs0 : 0 < 1 - s ^ (2 : ℕ) := by nlinarith [hs.1, hs.2]
      have hpoly : HasDerivAt (fun u : ℝ => 1 - u ^ (2 : ℕ)) (-2 * s) s := by
        have := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
        convert this using 1; ring
      refine (hpoly.rpow_const (p := ν) (Or.inl hs0.ne')).congr_deriv ?_
      ring
    have hD1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        rodriguesD l ν (l + 1) s =
          (1 - s ^ (2 : ℕ)) ^ (ν - 1) *
            ((1 - s ^ (2 : ℕ)) * (Polynomial.derivative G).eval s - 2 * ν * s * G.eval s) := by
      intro s hs
      have hs0 : 0 < 1 - s ^ (2 : ℕ) := by nlinarith [hs.1, hs.2]
      have hd_eq : HasDerivAt (rodriguesD l ν l)
          ((ν * (1 - s ^ (2 : ℕ)) ^ (ν - 1) * (-2 * s)) * G.eval s +
            (1 - s ^ (2 : ℕ)) ^ ν * (Polynomial.derivative G).eval s) s := by
        have h := (hd_w s hs).mul (Polynomial.hasDerivAt G s)
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        exact rodriguesD_eq_weight_mul_poly l ν hu
      have heq := (hasDerivAt_rodriguesD l ν l hs).unique hd_eq
      have hp : (1 - s ^ (2 : ℕ)) ^ ν = (1 - s ^ (2 : ℕ)) ^ (ν - 1) * (1 - s ^ (2 : ℕ)) := by
        conv_lhs => rw [show ν = (ν - 1) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
      rw [heq, hp]; ring
    have hD2 : rodriguesD l ν (l + 2) t =
        (1 - t ^ (2 : ℕ)) ^ (ν - 2) *
          ((1 - t ^ (2 : ℕ)) ^ (2 : ℕ) * (Polynomial.derivative (Polynomial.derivative G)).eval t -
            4 * ν * t * (1 - t ^ (2 : ℕ)) * (Polynomial.derivative G).eval t +
            (4 * ν * (ν - 1) * t ^ (2 : ℕ) - 2 * ν * (1 - t ^ (2 : ℕ))) * G.eval t) := by
      let H : ℝ → ℝ := fun s => (1 - s ^ (2 : ℕ)) * (Polynomial.derivative G).eval s - 2 * ν * s * G.eval s
      have hd_w1 : HasDerivAt (fun u : ℝ => (1 - u ^ (2 : ℕ)) ^ (ν - 1))
          ((ν - 1) * (1 - t ^ (2 : ℕ)) ^ (ν - 2) * (-2 * t)) t := by
        have hpoly : HasDerivAt (fun u : ℝ => 1 - u ^ (2 : ℕ)) (-2 * t) t := by
          have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
          convert this using 1; ring
        refine (hpoly.rpow_const (p := ν - 1) (Or.inl h1t2.ne')).congr_deriv ?_
        rw [show ν - 1 - 1 = ν - 2 by ring]; ring
      have hd_H : HasDerivAt H
          ((-2 * t) * (Polynomial.derivative G).eval t +
            (1 - t ^ (2 : ℕ)) * (Polynomial.derivative (Polynomial.derivative G)).eval t -
            (2 * ν * G.eval t + 2 * ν * t * (Polynomial.derivative G).eval t)) t := by
        have hpoly : HasDerivAt (fun u : ℝ => 1 - u ^ (2 : ℕ)) (-2 * t) t := by
          have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
          convert this using 1; ring
        have hlin : HasDerivAt (fun u : ℝ => 2 * ν * u) (2 * ν) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * ν)
        exact (hpoly.mul (Polynomial.hasDerivAt (Polynomial.derivative G) t)).sub
          (hlin.mul (Polynomial.hasDerivAt G t))
      have hd_eq : HasDerivAt (rodriguesD l ν (l + 1))
          (((ν - 1) * (1 - t ^ (2 : ℕ)) ^ (ν - 2) * (-2 * t)) * H t +
            (1 - t ^ (2 : ℕ)) ^ (ν - 1) *
              ((-2 * t) * (Polynomial.derivative G).eval t +
                (1 - t ^ (2 : ℕ)) * (Polynomial.derivative (Polynomial.derivative G)).eval t -
                (2 * ν * G.eval t + 2 * ν * t * (Polynomial.derivative G).eval t))) t := by
        have h := hd_w1.mul hd_H
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
        exact hD1 u hu
      have heq := (hasDerivAt_rodriguesD l ν (l + 1) ht).unique hd_eq
      have hp : (1 - t ^ (2 : ℕ)) ^ (ν - 1) = (1 - t ^ (2 : ℕ)) ^ (ν - 2) * (1 - t ^ (2 : ℕ)) := by
        conv_lhs => rw [show ν - 1 = (ν - 2) + 1 by ring, Real.rpow_add h1t2, Real.rpow_one]
      rw [heq, hp]; dsimp only [H]; ring
    have hode := rodriguesD_ode_succ l ν l t ht
    rw [hD2, hD1 t ht, rodriguesD_eq_weight_mul_poly l ν ht] at hode
    have hp1 : (1 - t ^ (2 : ℕ)) * (1 - t ^ (2 : ℕ)) ^ (ν - 2) = (1 - t ^ (2 : ℕ)) ^ (ν - 1) := by
      conv_rhs => rw [show ν - 1 = 1 + (ν - 2) by ring, Real.rpow_add h1t2, Real.rpow_one]
    have hp2 : (1 - t ^ (2 : ℕ)) ^ ν = (1 - t ^ (2 : ℕ)) ^ (ν - 1) * (1 - t ^ (2 : ℕ)) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by ring, Real.rpow_add h1t2, Real.rpow_one]
    have hfac : (1 - t ^ (2 : ℕ)) ^ (ν - 1) * (1 - t ^ (2 : ℕ)) * Q.eval t = 0 := by
      have hQ : Q.eval t =
          (1 - t ^ (2 : ℕ)) * (Polynomial.derivative (Polynomial.derivative G)).eval t -
            (N : ℝ) * t * (Polynomial.derivative G).eval t +
            (l : ℝ) * ((l : ℝ) + (N : ℝ) - 1) * G.eval t := by
        simp [Q]
      rw [hQ]
      have hNν : (N : ℝ) = 2 * ν + 2 := by dsimp [ν]; ring
      rw [hNν]
      have hrew : (1 - t ^ (2 : ℕ)) * (1 - t ^ (2 : ℕ)) ^ (ν - 2) *
            ((1 - t ^ (2 : ℕ)) ^ (2 : ℕ) * (Polynomial.derivative (Polynomial.derivative G)).eval t -
              4 * ν * t * (1 - t ^ (2 : ℕ)) * (Polynomial.derivative G).eval t +
              (4 * ν * (ν - 1) * t ^ (2 : ℕ) - 2 * ν * (1 - t ^ (2 : ℕ))) * G.eval t) +
          2 * ((l : ℝ) + ν - (l : ℝ) - 1) * t *
            ((1 - t ^ (2 : ℕ)) ^ (ν - 1) *
              ((1 - t ^ (2 : ℕ)) * (Polynomial.derivative G).eval t - 2 * ν * t * G.eval t)) +
          ((l : ℝ) + 1) * (2 * ((l : ℝ) + ν) - (l : ℝ)) * ((1 - t ^ (2 : ℕ)) ^ ν * G.eval t) = 0 := by
        simpa [mul_assoc] using hode
      rw [hp1, hp2] at hrew
      linarith
    have hpos_fac : (1 - t ^ (2 : ℕ)) ^ (ν - 1) * (1 - t ^ (2 : ℕ)) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos h1t2 _).ne' h1t2.ne'
    exact (mul_eq_zero.mp hfac).resolve_left hpos_fac
  have hinf : {t : ℝ | Q.IsRoot t}.Infinite :=
    (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht => hroot t ht
  exact Polynomial.eq_zero_of_infinite_isRoot Q hinf

lemma gegenbauer_ode_unique {N l : ℕ} (hN : 0 < N) (Q : Polynomial ℝ)
    (hode : (1 - Polynomial.X ^ (2 : ℕ)) * Polynomial.derivative (Polynomial.derivative Q) -
      Polynomial.C (N : ℝ) * Polynomial.X * Polynomial.derivative Q +
      Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * Q = 0)
    (h1 : Q.eval 1 = 0) :
    Q = 0 := by
  let u : Polynomial ℝ := 1 - Polynomial.X
  let R : Polynomial ℝ := Q.comp u
  have hu_deriv : Polynomial.derivative u = -1 := by simp [u]
  have hR1 : Polynomial.derivative R = -(Polynomial.derivative Q).comp u := by
    dsimp only [R]
    rw [Polynomial.derivative_comp, hu_deriv]; ring
  have hR2 : Polynomial.derivative (Polynomial.derivative R) =
      (Polynomial.derivative (Polynomial.derivative Q)).comp u := by
    rw [hR1, map_neg, Polynomial.derivative_comp, hu_deriv]; ring
  have hR_ode :
      (Polynomial.C 2 * Polynomial.X - Polynomial.X ^ (2 : ℕ)) *
          Polynomial.derivative (Polynomial.derivative R) +
        Polynomial.C (N : ℝ) * (1 - Polynomial.X) * Polynomial.derivative R +
        Polynomial.C ((l : ℝ) * ((l : ℝ) + (N : ℝ) - 1)) * R = 0 := by
    have hc := congr_arg (fun P : Polynomial ℝ => P.comp u) hode
    simp only [Polynomial.zero_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.pow_comp] at hc
    have hcomp1 : 1 - u ^ (2 : ℕ) = Polynomial.C 2 * Polynomial.X - Polynomial.X ^ (2 : ℕ) := by
      dsimp only [u]; rw [map_ofNat Polynomial.C 2]; ring
    have hQ1 : (Polynomial.derivative Q).comp u = -Polynomial.derivative R := by rw [hR1]; ring
    rw [← hR2, hQ1, hcomp1] at hc
    simpa [R, u, sub_eq_add_neg, mul_neg, neg_mul] using hc
  have hR0 : R.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [R, u, Polynomial.eval_comp, h1]
  have hcoeff_zero : ∀ j : ℕ, R.coeff j = 0 := by
    intro j
    induction j with
    | zero => exact hR0
    | succ j ih =>
      have hc := congr_arg (fun P : Polynomial ℝ => P.coeff j) hR_ode
      simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hc
      have h1_c : (Polynomial.C 2 * Polynomial.X * Polynomial.derivative (Polynomial.derivative R)).coeff j =
          2 * (j : ℝ) * ((j : ℝ) + 1) * R.coeff (j + 1) := by
        rw [mul_assoc, Polynomial.coeff_C_mul]
        cases j with
        | zero => simp
        | succ m =>
          simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          push_cast; ring
      have h2_c : (Polynomial.X ^ (2 : ℕ) * Polynomial.derivative (Polynomial.derivative R)).coeff j =
          (j : ℝ) * ((j : ℝ) - 1) * R.coeff j := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hj2
        · have hj : j - 2 + 1 + 1 = j := by omega
          simp only [Polynomial.coeff_derivative, hj]
          have hsub : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by rw [Nat.cast_sub hj2]; norm_num
          rw [show j - 2 + 1 = j - 1 by omega, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, hsub]
          ring
        · have hjlt : j = 0 ∨ j = 1 := by omega
          rcases hjlt with rfl | rfl <;> simp
      have h3_c : (Polynomial.C (N : ℝ) * (1 - Polynomial.X) * Polynomial.derivative R).coeff j =
          (N : ℝ) * (((j : ℝ) + 1) * R.coeff (j + 1) - (j : ℝ) * R.coeff j) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub,
          Polynomial.coeff_derivative]
        cases j with
        | zero => simp
        | succ m =>
          simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          push_cast; ring
      have hrew : (Polynomial.C 2 * Polynomial.X - Polynomial.X ^ (2 : ℕ)) *
            Polynomial.derivative (Polynomial.derivative R) =
          Polynomial.C 2 * Polynomial.X * Polynomial.derivative (Polynomial.derivative R) -
            Polynomial.X ^ (2 : ℕ) * Polynomial.derivative (Polynomial.derivative R) := sub_mul _ _ _
      rw [hrew, Polynomial.coeff_sub, h1_c, h2_c, h3_c, ih] at hc
      have hden : ((j : ℝ) + 1) * (2 * (j : ℝ) + (N : ℝ)) ≠ 0 := by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        positivity
      have hprod0 : (((j : ℝ) + 1) * (2 * (j : ℝ) + (N : ℝ))) * R.coeff (j + 1) = 0 := by linarith
      exact (mul_eq_zero.mp hprod0).resolve_left hden
  have hR_eq0 : R = 0 := Polynomial.ext fun j => by rw [hcoeff_zero j, Polynomial.coeff_zero]
  have hinv : u.comp u = Polynomial.X := by dsimp only [u]; simp
  calc Q = Q.comp Polynomial.X := Polynomial.comp_X.symm
    _ = Q.comp (u.comp u) := by rw [hinv]
    _ = R.comp u := (Polynomial.comp_assoc Q u u).symm
    _ = 0 := by rw [hR_eq0, Polynomial.zero_comp]

lemma rodrigues_ibp {N : ℕ} {α : ℝ} (hN : 0 < N) (hα0 : 0 < α) (hαn : α < (N : ℝ)) (l : ℕ) :
    let m := (N : ℝ) - α
    let β := m / 2
    let ν := (N : ℝ) / 2 - 1
    let k : ℕ → ℝ := fun l => ∏ j ∈ Finset.range l, ((j : ℝ) + β) / ((j : ℝ) + (N : ℝ) - β)
    ∫ t in Set.Ioo (-1 : ℝ) 1,
        (1 - t) ^ (-β) * (1 - t ^ (2 : ℕ)) ^ ν * (rodriguesPoly l ν).eval t =
      (rodriguesPoly l ν).eval 1 * k l * betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2) := by
  intro m β ν k
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha_pos : 0 < (N : ℝ) / 2 - β := by dsimp [β, m]; linarith
  have hb_pos : 0 < (N : ℝ) / 2 := by positivity
  let J : ℕ → ℝ := fun r =>
    ∫ t in Set.Ioo (-1 : ℝ) 1, (1 - t) ^ (-β - (r : ℝ)) * rodriguesD l ν (l - r) t
  -- Step 1: One-step IBP: for r < l, J r = -((r : ℝ) + β) * J (r + 1)
  have hstep : ∀ r : ℕ, r < l → J r = -((r : ℝ) + β) * J (r + 1) := by
    intro r hrl
    let r' : ℕ := l - 1 - r
    have hr'_succ : r' + 1 = l - r := by omega
    have hr'_eq : l - (r + 1) = r' := by omega
    let F : ℝ → ℝ := fun t => (1 - t) ^ (-β - (r : ℝ)) * rodriguesD l ν r' t
    let F' : ℝ → ℝ := fun t =>
      ((r : ℝ) + β) * ((1 - t) ^ (-β - ((r + 1 : ℕ) : ℝ)) * rodriguesD l ν r' t) +
        (1 - t) ^ (-β - (r : ℝ)) * rodriguesD l ν (r' + 1) t
    have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (F' t) t := by
      intro t ht
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (-β - (r : ℝ)))
          ((-β - (r : ℝ)) * (1 - t) ^ (-β - (r : ℝ) - 1) * (-1)) t := by
        refine (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const (p := -β - (r : ℝ)) (Or.inl h1.ne')).congr_deriv ?_
        dsimp only [Pi.sub_apply, id_eq]; ring
      have hd2 : HasDerivAt (rodriguesD l ν r') (rodriguesD l ν (r' + 1) t) t :=
        hasDerivAt_rodriguesD l ν r' ht
      refine (hd1.mul hd2).congr_deriv ?_
      have he : -β - (r : ℝ) - 1 = -β - ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      dsimp only [F']; rw [he]; ring
    -- Integrability of each term of F'
    have hint_term : ∀ (s u : ℕ), s + u ≤ l →
        IntegrableOn (fun t : ℝ => (1 - t) ^ (-β - (s : ℝ)) * rodriguesD l ν u t)
          (Set.Ioo (-1 : ℝ) 1) volume := by
      intro s u hsu
      have hfun : Set.EqOn (fun t : ℝ => (1 - t) ^ (-β - (s : ℝ)) * rodriguesD l ν u t)
          (fun t => ∑ j ∈ Finset.range (u + 1),
            ((-1 : ℝ) ^ j * (Nat.choose u j : ℝ) * fallingProd ((l : ℝ) + ν) j *
              fallingProd ((l : ℝ) + ν) (u - j)) *
            ((1 - t) ^ (((l : ℝ) + ν - (j : ℝ) - β - (s : ℝ) + 1) - 1) *
              (1 + t) ^ (((l : ℝ) + ν - ((u - j : ℕ) : ℝ) + 1) - 1))) (Set.Ioo (-1 : ℝ) 1) := by
        intro t ht
        have h1 : 0 < 1 - t := by linarith [ht.2]
        dsimp only [rodriguesD]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hp : (1 - t) ^ (-β - (s : ℝ)) * (1 - t) ^ ((l : ℝ) + ν - (j : ℝ)) =
            (1 - t) ^ (((l : ℝ) + ν - (j : ℝ) - β - (s : ℝ) + 1) - 1) := by
          rw [← Real.rpow_add h1]; congr 1; ring
        have hp2 : (1 + t) ^ ((l : ℝ) + ν - ((u - j : ℕ) : ℝ)) =
            (1 + t) ^ (((l : ℝ) + ν - ((u - j : ℕ) : ℝ) + 1) - 1) := by
          congr 1; ring
        rw [hp2]
        calc (1 - t) ^ (-β - (s : ℝ)) *
              ((-1 : ℝ) ^ j * (Nat.choose u j : ℝ) * fallingProd ((l : ℝ) + ν) j *
                fallingProd ((l : ℝ) + ν) (u - j) *
                (1 - t) ^ ((l : ℝ) + ν - (j : ℝ)) *
                (1 + t) ^ (((l : ℝ) + ν - ((u - j : ℕ) : ℝ) + 1) - 1))
            = ((-1 : ℝ) ^ j * (Nat.choose u j : ℝ) * fallingProd ((l : ℝ) + ν) j *
                fallingProd ((l : ℝ) + ν) (u - j)) *
              (((1 - t) ^ (-β - (s : ℝ)) * (1 - t) ^ ((l : ℝ) + ν - (j : ℝ))) *
                (1 + t) ^ (((l : ℝ) + ν - ((u - j : ℕ) : ℝ) + 1) - 1)) := by ring
          _ = _ := by rw [hp]
      have hsum_int : ∀ {s' : Finset ℕ} {G : ℕ → ℝ → ℝ},
          (∀ j ∈ s', IntegrableOn (G j) (Set.Ioo (-1 : ℝ) 1) volume) →
          IntegrableOn (fun t => ∑ j ∈ s', G j t) (Set.Ioo (-1 : ℝ) 1) volume := by
        intro s' G hG
        induction s' using Finset.cons_induction with
        | empty => simpa using integrableOn_zero
        | cons a s' ha ih =>
          have h1 := hG a (Finset.mem_cons_self a s')
          have h2 := ih fun j hj => hG j (Finset.mem_cons_of_mem hj)
          have hfun' : (fun t => ∑ j ∈ Finset.cons a s' ha, G j t) = fun t => G a t + ∑ j ∈ s', G j t := by
            ext t; rw [Finset.sum_cons]
          rw [hfun']
          exact h1.add h2
      refine (hsum_int fun j hj => ?_).congr_fun hfun.symm measurableSet_Ioo
      have hju : j ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have ha' : 0 < (l : ℝ) + ν - (j : ℝ) - β - (s : ℝ) + 1 := by
        have hle : ((j + s : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show j + s ≤ l by omega)
        push_cast at hle
        dsimp only [ν]; linarith
      have hb' : 0 < (l : ℝ) + ν - ((u - j : ℕ) : ℝ) + 1 := by
        have hle : ((u - j : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show u - j ≤ l by omega)
        dsimp only [ν]; linarith
      exact (integrableOn_betaInt ha' hb').const_mul _
    have hint1 : IntegrableOn (fun t : ℝ => (1 - t) ^ (-β - ((r + 1 : ℕ) : ℝ)) * rodriguesD l ν r' t)
        (Set.Ioo (-1 : ℝ) 1) volume := hint_term (r + 1) r' (by omega)
    have hint2 : IntegrableOn (fun t : ℝ => (1 - t) ^ (-β - (r : ℝ)) * rodriguesD l ν (r' + 1) t)
        (Set.Ioo (-1 : ℝ) 1) volume := hint_term r (r' + 1) (by omega)
    have hintF' : IntervalIntegrable F' volume (-1 : ℝ) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact (hint1.const_mul ((r : ℝ) + β)).add hint2
    -- Boundary limits of F at -1⁺ and 1⁻ are both 0
    have hF_eq : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        F t = ∑ j ∈ Finset.range (r' + 1),
          ((-1 : ℝ) ^ j * (Nat.choose r' j : ℝ) * fallingProd ((l : ℝ) + ν) j *
            fallingProd ((l : ℝ) + ν) (r' - j)) *
          ((1 - t) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ)) *
            (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ))) := by
      intro t ht
      have h1 : 0 < 1 - t := by linarith [ht.2]
      dsimp only [F, rodriguesD]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp : (1 - t) ^ (-β - (r : ℝ)) * (1 - t) ^ ((l : ℝ) + ν - (j : ℝ)) =
          (1 - t) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ)) := by
        rw [← Real.rpow_add h1]; congr 1; ring
      calc (1 - t) ^ (-β - (r : ℝ)) *
            ((-1 : ℝ) ^ j * (Nat.choose r' j : ℝ) * fallingProd ((l : ℝ) + ν) j *
              fallingProd ((l : ℝ) + ν) (r' - j) *
              (1 - t) ^ ((l : ℝ) + ν - (j : ℝ)) *
              (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ)))
          = ((-1 : ℝ) ^ j * (Nat.choose r' j : ℝ) * fallingProd ((l : ℝ) + ν) j *
              fallingProd ((l : ℝ) + ν) (r' - j)) *
            (((1 - t) ^ (-β - (r : ℝ)) * (1 - t) ^ ((l : ℝ) + ν - (j : ℝ))) *
              (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hp]
    have ht_finset : ∀ {s : Finset ℕ} {F' : ℕ → ℝ → ℝ} {l' : Filter ℝ},
        (∀ j ∈ s, Filter.Tendsto (F' j) l' (nhds (0 : ℝ))) →
        Filter.Tendsto (fun t => ∑ j ∈ s, F' j t) l' (nhds (0 : ℝ)) := by
      intro s F' l' hF'
      induction s using Finset.cons_induction with
      | empty => simpa using tendsto_const_nhds
      | cons a s ha ih =>
        have h1 := hF' a (Finset.mem_cons_self a s)
        have h2 := ih fun j hj => hF' j (Finset.mem_cons_of_mem hj)
        have hfun' : (fun t => ∑ j ∈ Finset.cons a s ha, F' j t) = fun t => F' a t + ∑ j ∈ s, F' j t := by
          ext t; rw [Finset.sum_cons]
        rw [hfun']
        simpa using h1.add h2
    have ht_left : Filter.Tendsto F (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds 0) := by
      have hsum : Filter.Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (r' + 1),
            ((-1 : ℝ) ^ j * (Nat.choose r' j : ℝ) * fallingProd ((l : ℝ) + ν) j *
              fallingProd ((l : ℝ) + ν) (r' - j)) *
            ((1 - t) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ)) *
              (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ))))
          (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds 0) := by
        refine ht_finset fun j hj => ?_
        have hq : 0 < (l : ℝ) + ν - ((r' - j : ℕ) : ℝ) := by
          have hle : ((r' - j : ℕ) : ℝ) ≤ (l : ℝ) - 1 := by
            have : r' - j + 1 ≤ l := by omega
            have h1 : ((r' - j + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast this
            push_cast at h1; linarith
          dsimp only [ν]; linarith
        have h1 : Filter.Tendsto (fun t : ℝ => (1 - t) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ)))
            (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds ((2 : ℝ) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ)))) := by
          have hc : ContinuousAt (fun t : ℝ => (1 - t) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ))) (-1 : ℝ) :=
            (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num : (1 : ℝ) - (-1) ≠ 0))
          simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Filter.Tendsto (fun t : ℝ => (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ)))
            (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds 0) := by
          have hc : ContinuousAt (fun t : ℝ => (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ))) (-1 : ℝ) :=
            (continuousAt_const.add continuousAt_id).rpow_const (Or.inr hq.le)
          simpa [Real.zero_rpow hq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using (h1.mul h2).const_mul _
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with t ht
      exact (hF_eq t ht).symm
    have ht_right : Filter.Tendsto F (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds 0) := by
      have hsum : Filter.Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (r' + 1),
            ((-1 : ℝ) ^ j * (Nat.choose r' j : ℝ) * fallingProd ((l : ℝ) + ν) j *
              fallingProd ((l : ℝ) + ν) (r' - j)) *
            ((1 - t) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ)) *
              (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ))))
          (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds 0) := by
        refine ht_finset fun j hj => ?_
        have hjr' : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hp : 0 < (l : ℝ) + ν - (j : ℝ) - β - (r : ℝ) := by
          have hle : ((j + r + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show j + r + 1 ≤ l by omega)
          push_cast at hle
          dsimp only [ν]; linarith
        have h1 : Filter.Tendsto (fun t : ℝ => (1 - t) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ)))
            (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds 0) := by
          have hc : ContinuousAt (fun t : ℝ => (1 - t) ^ ((l : ℝ) + ν - (j : ℝ) - β - (r : ℝ))) (1 : ℝ) :=
            (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hp.le)
          simpa [Real.zero_rpow hp.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Filter.Tendsto (fun t : ℝ => (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ)))
            (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds ((2 : ℝ) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ)))) := by
          have hc : ContinuousAt (fun t : ℝ => (1 + t) ^ ((l : ℝ) + ν - ((r' - j : ℕ) : ℝ))) (1 : ℝ) :=
            (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num : (1 : ℝ) + 1 ≠ 0))
          simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using (h1.mul h2).const_mul _
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
      exact (hF_eq t ht).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
      hderiv hintF' ht_left ht_right
    rw [sub_self, intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hftc
    have hsplit : ∫ t in Set.Ioo (-1 : ℝ) 1, F' t = ((r : ℝ) + β) * J (r + 1) + J r := by
      dsimp only [F', J]
      rw [integral_add (hint1.const_mul _) hint2, integral_const_mul, hr'_succ, hr'_eq]
    linarith
  -- Step 2: Iterate hstep from 0 to l
  have hiter : ∀ s : ℕ, s ≤ l → J 0 = (-1 : ℝ) ^ s * (∏ j ∈ Finset.range s, ((j : ℝ) + β)) * J s := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      rw [ih (by omega), hstep s (by omega), Finset.prod_range_succ, pow_succ]
      ring
  have hJ0_Jl := hiter l le_rfl
  -- Step 3: Evaluate J 0 and J l
  have hJ0 : J 0 = ∫ t in Set.Ioo (-1 : ℝ) 1,
      (1 - t) ^ (-β) * (1 - t ^ (2 : ℕ)) ^ ν * (rodriguesPoly l ν).eval t := by
    dsimp only [J]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, rodriguesD_eq_weight_mul_poly l ν ht]
    ring
  have hJl : J l = betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2 + (l : ℝ)) := by
    dsimp only [J, betaInt]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have hD0 : rodriguesD l ν 0 t = (1 - t) ^ ((l : ℝ) + ν) * (1 + t) ^ ((l : ℝ) + ν) := by
      simp [rodriguesD, fallingProd_zero]
    rw [Nat.sub_self, hD0, ← mul_assoc, ← Real.rpow_add h1]
    dsimp only [ν]
    congr 2 <;> ring
  rw [← hJ0, hJ0_Jl, hJl, betaInt_add_nat_right ha_pos hb_pos l, rodriguesPoly_eval_one]
  have hν1 : ν + 1 = (N : ℝ) / 2 := by dsimp [ν]; ring
  have hprod_eq : (∏ j ∈ Finset.range l, ((j : ℝ) + β)) *
      (∏ j ∈ Finset.range l, ((N : ℝ) / 2 + (j : ℝ)) / (((N : ℝ) / 2 - β) + (N : ℝ) / 2 + (j : ℝ))) =
      (∏ j ∈ Finset.range l, (ν + 1 + (j : ℝ))) * k l := by
    dsimp only [k]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hν1]
    have hden : (N : ℝ) / 2 - β + (N : ℝ) / 2 + (j : ℝ) = (j : ℝ) + (N : ℝ) - β := by ring
    rw [hden]; ring
  have h2l : (-1 : ℝ) ^ l * (2 : ℝ) ^ l = (-2 : ℝ) ^ l := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ l * (∏ j ∈ Finset.range l, ((j : ℝ) + β)) *
        ((2 : ℝ) ^ l *
          (∏ j ∈ Finset.range l, ((N : ℝ) / 2 + (j : ℝ)) / (((N : ℝ) / 2 - β) + (N : ℝ) / 2 + (j : ℝ))) *
          betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2))
      = ((-1 : ℝ) ^ l * (2 : ℝ) ^ l) *
        ((∏ j ∈ Finset.range l, ((j : ℝ) + β)) *
          (∏ j ∈ Finset.range l, ((N : ℝ) / 2 + (j : ℝ)) / (((N : ℝ) / 2 - β) + (N : ℝ) / 2 + (j : ℝ)))) *
        betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2) := by ring
    _ = (-2 : ℝ) ^ l * ((∏ j ∈ Finset.range l, (ν + 1 + (j : ℝ))) * k l) *
        betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2) := by rw [h2l, hprod_eq]
    _ = (-2 : ℝ) ^ l * (∏ j ∈ Finset.range l, (ν + 1 + (j : ℝ))) * k l *
        betaInt ((N : ℝ) / 2 - β) ((N : ℝ) / 2) := by ring

end TfcRemark11SphereAux
end
