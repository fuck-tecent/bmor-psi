import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Finset
open scoped ComplexConjugate
noncomputable section
namespace GhSkew

def phase (z : ℝ) : ℂ := Complex.exp (Complex.I * z)

@[simp] lemma phase_norm (z : ℝ) : ‖phase z‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

def poly (y : ℝ) : ℂ :=
  1 + Complex.I * y - ((y^2/2 : ℝ) : ℂ) - Complex.I * ((y^3/6 : ℝ) : ℂ)

lemma remainder (z : ℂ) (hz : ‖Complex.exp z‖ ≤ 1) :
    ‖Complex.exp z - 1 - z‖ ≤ 3 * ‖z‖^2 := by
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (by nlinarith [sq_nonneg ‖z‖])
  have h₁ := norm_sub_le (Complex.exp z) 1
  rw [norm_one] at h₁
  exact (norm_sub_le _ _).trans (by nlinarith)

lemma taylor (y : ℝ) : ‖phase y - poly y‖ ≤ 5 * y^4 := by
  have he : |y| ^ 4 = y^4 := by rw [Even.pow_abs (by decide : Even 4)]
  by_cases h : |y| ≤ 1
  · have b := Complex.exp_bound (x := Complex.I * (y : ℂ)) (by simpa using h) (n := 4) (by decide)
    have e : (∑ m ∈ range 4, (Complex.I * (y : ℂ)) ^ m / (m.factorial : ℂ)) = poly y := by
      norm_num [sum_range_succ, Nat.factorial, poly, mul_pow, Complex.I_sq,
        show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul]]
      ring
    rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, he] at b
    norm_num [Nat.factorial] at b
    exact b.trans (by linarith [show 0 ≤ y^4 by positivity])
  have a : 1 ≤ |y| := le_of_not_ge h
  have b := pow_le_pow_right₀ a (show 1 ≤ (4:ℕ) by decide)
  have c := pow_le_pow_right₀ a (show 2 ≤ (4:ℕ) by decide)
  have d := pow_le_pow_right₀ a (show 3 ≤ (4:ℕ) by decide)
  unfold poly
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add le_rfl (norm_sub_le _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  refine (add_le_add le_rfl (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)).trans ?_
  simp only [phase_norm, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_pow, one_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<6)]
  rw [pow_one] at b
  linarith

def eGauss (v w : ℝ) : ℂ := Complex.exp (-(v:ℂ) - Complex.I * w)

@[simp] lemma norm_eGauss (v w : ℝ) : ‖eGauss v w‖ = Real.exp (-v) := by
  simp [eGauss, Complex.norm_exp]

lemma eGauss_add (v w x y : ℝ) :
    eGauss (v+x) (w+y) = eGauss v w * eGauss x y := by
  unfold eGauss
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma quad (v w f : ℝ) (hv : 0 ≤ v) (hf : 0 ≤ f)
    (h : ∀ r : ℝ, 2*r*w ≤ v*r^2 + f) : w^2 ≤ v*f := by
  by_cases z : v = 0
  · subst v
    by_cases a : w = 0
    · simp [a]
    have b := h ((f+1)/w)
    rw [mul_assoc, div_mul_cancel₀ _ a, zero_mul] at b
    linarith
  have b := h (w/v)
  field_simp at b
  nlinarith

structure Row (s : Finset ℕ) (p : ℕ → ℝ) : Prop where
  law : ∀ i, 0 ≤ p i ∧ (i ∉ s → p i = 0)
  mass : ∑ i ∈ s, p i = 1

variable (s : Finset ℕ) (p : ℕ → ℝ)

def mean := ∑ i ∈ s, p i * (i:ℝ)
def Y (t : ℝ) (i : ℕ) := t * ((i:ℝ) - mean s p)
def V (t : ℝ) := ∑ i ∈ s, p i * ((Y s p t i)^2/2)
def W (t : ℝ) := ∑ i ∈ s, p i * ((Y s p t i)^3/6)
def F (t : ℝ) := ∑ i ∈ s, p i * (Y s p t i)^4
def A := ∑ i ∈ s, p i * p (i+1)
def D (t : ℝ) := A s p * t^2/32
def phi (t : ℝ) := ∑ i ∈ s, (p i : ℂ) * phase (Y s p t i)

variable {s p} (h : Row s p) (t : ℝ)
include h

lemma vpos : 0 ≤ V s p t :=
  sum_nonneg fun i _ => mul_nonneg (h.law i).1 (by positivity)

lemma fpos : 0 ≤ F s p t :=
  sum_nonneg fun i _ => mul_nonneg (h.law i).1 (by positivity)

lemma vsq : (V s p t)^2 ≤ F s p t := by
  let v := V s p t
  have b : ∑ i ∈ s, p i * (2*v*((Y s p t i)^2/2)-v^2) ≤ F s p t := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.law i).1
    nlinarith [sq_nonneg (v - (Y s p t i)^2), show 0 ≤ (Y s p t i)^4 by positivity]
  simp only [mul_sub, mul_left_comm (p _) (2*v)] at b
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, h.mass] at b
  change 2*v*v - 1*v^2 ≤ _ at b
  change v^2 ≤ _
  linarith

lemma mixed (r : ℝ) : 2*r*W s p t ≤ V s p t * r^2 + F s p t := by
  unfold W V F
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, mul_assoc (p i), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.law i).1
  nlinarith [sq_nonneg (r*Y s p t i - (Y s p t i)^2),
    sq_nonneg (r*Y s p t i), show 0 ≤ (Y s p t i)^4 by positivity]

lemma center : (∑ i ∈ s, p i * Y s p t i) = 0 := by
  simp only [Y, mul_left_comm (p _) t, ← mul_sum, mul_sub, sum_sub_distrib,
    ← sum_mul, h.mass, one_mul, mean, sub_self]

lemma localTaylor :
    ‖phi s p t - (1 - (V s p t : ℂ) - Complex.I * W s p t)‖ ≤ 5 * F s p t := by
  have e : (∑ i ∈ s, (p i : ℂ)*poly (Y s p t i)) =
      1 - (V s p t : ℂ) - Complex.I * W s p t := by
    have b := congrArg Complex.ofReal (center h t)
    have a := congrArg Complex.ofReal h.mass
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one] at a b
    simp only [poly, mul_sub, mul_add, mul_one, mul_left_comm (p _ : ℂ) Complex.I,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, a, b, mul_zero, add_zero, V, W,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← e, phi, ← sum_sub_distrib, F, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.law i).1,
    mul_left_comm (5:ℝ)]
  exact mul_le_mul_of_nonneg_left (taylor _) (h.law i).1

lemma phi_one : ‖phi s p t‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, phase_norm, mul_one,
    abs_of_nonneg (h.law _).1] using (show (∑ i ∈ s, |p i|) ≤ 1 by
      simpa only [abs_of_nonneg (h.law _).1] using h.mass.le)

lemma localError : ‖phi s p t - eGauss (V s p t) (W s p t)‖ ≤ 12 * F s p t := by
  let v := V s p t
  let w := W s p t
  let f := F s p t
  have hv : 0 ≤ v := vpos h t
  have hf : 0 ≤ f := fpos h t
  have hvf : v^2 ≤ f := vsq h t
  have hw : w^2 ≤ v*f := quad v w f hv hf (mixed h t)
  have he : ‖eGauss v w‖ ≤ 1 := by rw [norm_eGauss, Real.exp_le_one_iff]; linarith
  by_cases b : v ≤ 1
  · have hwf : w^2 ≤ f := hw.trans (mul_le_of_le_one_left hf b)
    have hn : ‖-(v:ℂ) - Complex.I * w‖ ^ 2 = v^2 + w^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have r := remainder (-(v:ℂ) - Complex.I * w) he
    rw [hn, show ∀ z : ℂ, z - 1 - (-(v:ℂ) - Complex.I * w) =
        z - (1 - (v:ℂ) - Complex.I * w) by intro; ring] at r
    change ‖phi s p t - eGauss v w‖ ≤ 12*f
    refine (norm_sub_le_norm_sub_add_norm_sub _ (1 - (v:ℂ) - Complex.I * w) _).trans ?_
    rw [norm_sub_rev _ (eGauss v w)]
    exact (add_le_add (localTaylor h t) r).trans (by change 5*f + 3*(v^2+w^2) ≤ _; linarith)
  exact (norm_sub_le _ _).trans ((add_le_add (phi_one h t) he).trans (by change 1+1 ≤ 12*f; nlinarith))

end GhSkew
end

noncomputable section
namespace GhSkew

variable {s : Finset ℕ} {p : ℕ → ℝ} (h : Row s p) (t : ℝ)
include h

lemma adjacent (g : ℕ → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j)
    (c : ℝ) (hc : ∀ i, c ≤ g i (i+1)) :
    A s p * c ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * g i j := by
  rw [A, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hpos : ∀ j ∈ s, 0 ≤ p i * p j * g i j := fun j _ =>
    mul_nonneg (mul_nonneg (h.law i).1 (h.law j).1) (hg i j)
  by_cases b : i+1 ∈ s
  · exact (mul_le_mul_of_nonneg_left (hc i)
      (mul_nonneg (h.law i).1 (h.law _).1)).trans (single_le_sum hpos b)
  rw [(h.law _).2 b, mul_zero, zero_mul]
  exact sum_nonneg hpos

lemma ale : A s p ≤ 1 := by
  have a := adjacent h (fun _ _ => 1) (by intros; norm_num) 1 (fun _ => le_rfl)
  simpa only [mul_one, ← mul_sum, h.mass] using a

lemma dsmall (ht : |t| ≤ Real.pi) : D s p t ≤ 1 := by
  have b := mul_le_mul_of_nonneg_right (ale h) (sq_nonneg t)
  have e := abs_le.mp (ht.trans Real.pi_lt_four.le)
  unfold D
  nlinarith [e.1, e.2]

lemma dv : 2 * D s p t ≤ V s p t := by
  let y := Y s p t
  have e (i : ℕ) : y (i+1) = y i + t := by unfold y Y; push_cast; ring
  have a := adjacent h (fun i j => 2*(y i)^2 + 2*(y j)^2) (by intros; positivity)
    (t^2) (fun i => by rw [e]; nlinarith [sq_nonneg (2*y i+t)])
  have u : (∑ i ∈ s, ∑ j ∈ s, p i*p j*(2*(y i)^2+2*(y j)^2)) = 8*V s p t := by
    have e' (i j : ℕ) : p i*p j*(2*(y i)^2+2*(y j)^2) =
        4 * (p i * ((y i)^2/2)) * p j + p i * (4 * (p j * ((y j)^2/2))) := by ring
    simp only [e', sum_add_distrib, ← mul_sum, h.mass, mul_one, ← sum_mul, one_mul]
    change 4 * V s p t + 4 * V s p t = _
    ring
  rw [u] at a
  unfold D
  linarith [vpos h t]

omit h in
lemma realPair (r q x y : ℝ) :
    ((r:ℂ)*phase x * conj ((q:ℂ)*phase y)).re = r*q*Real.cos (x-y) := by
  have e : (r:ℂ)*phase x * conj ((q:ℂ)*phase y) = ((r*q:ℝ):ℂ)*phase (x-y) := by
    simp only [phase, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_sub]
    rw [show Complex.I*((x:ℂ)-y) = Complex.I*x + -Complex.I*y by ring, Complex.exp_add]
    ring
  rw [e, phase, Complex.mul_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  simp

lemma norm_loss :
    1 - ‖phi s p t‖^2 =
      ∑ i ∈ s, ∑ j ∈ s, p i*p j*(1-Real.cos (Y s p t i - Y s p t j)) := by
  have e : ‖phi s p t‖^2 =
      ∑ i ∈ s, ∑ j ∈ s, p i*p j*Real.cos (Y s p t i - Y s p t j) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, phi, map_sum, sum_mul_sum]
    simp only [Complex.re_sum, realPair]
  rw [e]
  simp only [mul_sub, mul_one, sum_sub_distrib, ← mul_sum, h.mass]

lemma damp (ht : |t| ≤ Real.pi) : ‖phi s p t‖ ≤ Real.exp (-D s p t) := by
  have a : t^2/16 ≤ 1-Real.cos t := by
    have b : (1:ℝ)/16 ≤ 2/Real.pi^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, Real.pi_lt_four]
    linarith [mul_le_mul_of_nonneg_right b (sq_nonneg t), Real.cos_le_one_sub_mul_cos_sq ht]
  have r := adjacent h (fun i j => 1-Real.cos (Y s p t i - Y s p t j))
    (fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)) (t^2/16) (fun i => by
      rw [show Y s p t i - Y s p t (i+1) = -t by unfold Y; push_cast; ring, Real.cos_neg]
      exact a)
  rw [← norm_loss h t] at r
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold D
  nlinarith [sq_nonneg (‖phi s p t‖ - 1)]

end GhSkew
end

noncomputable section
namespace GhSkew
variable (J : Finset ℕ) (S : ℕ → Finset ℕ) (p : ℕ → ℕ → ℝ)

def Laws := ∀ j ∈ J, Row (S j) (p j)
def totalV (t : ℝ) := ∑ j ∈ J, V (S j) (p j) t
def totalW (t : ℝ) := ∑ j ∈ J, W (S j) (p j) t
def totalF (t : ℝ) := ∑ j ∈ J, F (S j) (p j) t
def totalD (t : ℝ) := ∑ j ∈ J, D (S j) (p j) t
def prodPhi (t : ℝ) := ∏ j ∈ J, phi (S j) (p j) t
def approxGauss (v w : ℝ) : ℂ :=
  Complex.exp (-(v:ℂ)) * (1 - Complex.I * w)

lemma skewError (v w f d : ℝ) (_hv : 0 ≤ v) (hf : 0 ≤ f) (hd : 2*d ≤ v)
    (hw : w^2 ≤ v*f) :
    ‖eGauss v w - approxGauss v w‖ ≤ 6 * f * Real.exp (-d) := by
  have e : eGauss v w - approxGauss v w =
      Complex.exp (-(v:ℂ)) * (Complex.exp (-(Complex.I * (w:ℂ))) - 1 - -(Complex.I * w)) := by
    rw [eGauss, sub_eq_add_neg (-(v:ℂ)), Complex.exp_add, approxGauss]
    ring
  have r := remainder (-(Complex.I * (w:ℂ))) (by simp [Complex.norm_exp])
  rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at r
  rw [e, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have b : v ≤ 2 * Real.exp (v-d) := by linarith [Real.add_one_le_exp (v-d)]
  calc
    _ ≤ Real.exp (-v) * (3 * (2 * Real.exp (v-d) * f)) :=
      mul_le_mul_of_nonneg_left (r.trans (by gcongr; exact hw.trans (by gcongr))) (by positivity)
    _ = 6 * f * (Real.exp (-v) * Real.exp (v-d)) := by ring
    _ = _ := by rw [← Real.exp_add, show -v+(v-d) = -d by ring]

lemma tailApprox (v w f d : ℝ) (hv : 0 ≤ v) (hf : 0 ≤ f) (hd : 2*d ≤ v)
    (hw : w^2 ≤ v*f) :
    ‖approxGauss v w‖ ≤ (1+6*f) * Real.exp (-d) := by
  have a : Real.exp (-v) ≤ Real.exp (-d) := Real.exp_le_exp.mpr (by linarith)
  have b := skewError v w f d hv hf hd hw
  rw [norm_sub_rev] at b
  rw [add_mul, one_mul, add_comm]
  exact (norm_le_norm_sub_add _ (eGauss v w)).trans (add_le_add b (by simpa using a))

lemma mulStep (x y z q : ℂ) (f g d e : ℝ) (hf : 0 ≤ f) (_hg : 0 ≤ g) (hd : d ≤ 1)
    (hx : ‖x‖ ≤ Real.exp (-d)) (hq : ‖q‖ ≤ Real.exp (-e))
    (ha : ‖x-y‖ ≤ 12*f) (hb : ‖z-q‖ ≤ 12*Real.exp 1*g*Real.exp (-e)) :
    ‖x*z-y*q‖ ≤ 12*Real.exp 1*(f+g)*Real.exp (-(d+e)) := by
  rw [show x*z-y*q = (x-y)*q + x*(z-q) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul ha hq (norm_nonneg _) (by positivity))
    (mul_le_mul hx hb (norm_nonneg _) (by positivity))).trans ?_
  have a : 1 ≤ Real.exp 1 * Real.exp (-d) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith
  rw [neg_add, Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ 12*f*Real.exp (-e) by positivity)]

variable {J S p} (h : Laws J S p) (t : ℝ)
include h

lemma totalBounds :
    0 ≤ totalV J S p t ∧ 0 ≤ totalF J S p t ∧
    2 * totalD J S p t ≤ totalV J S p t ∧
    totalW J S p t ^ 2 ≤ totalV J S p t * totalF J S p t := by
  have hv : 0 ≤ totalV J S p t := sum_nonneg fun j hj => vpos (h j hj) t
  have hf : 0 ≤ totalF J S p t := sum_nonneg fun j hj => fpos (h j hj) t
  refine ⟨hv, hf, ?_, quad _ _ _ hv hf ?_⟩
  · rw [totalD, mul_sum]
    exact sum_le_sum fun j hj => dv (h j hj) t
  intro r
  rw [totalW, totalV, totalF, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun j hj => mixed (h j hj) t r

lemma prodEstimate (ht : |t| ≤ Real.pi) :
    ‖prodPhi J S p t - eGauss (totalV J S p t) (totalW J S p t)‖ ≤
      12*Real.exp 1*totalF J S p t*Real.exp (-(totalD J S p t)) := by
  induction J using Finset.induction_on with
  | empty => simp [prodPhi, totalV, totalW, totalF, totalD, eGauss]
  | @insert a s ha ih =>
    have hs : Laws s S p := fun j hj => h j (mem_insert_of_mem hj)
    have hr := h a (mem_insert_self _ _)
    obtain ⟨hv,hf,hd,_⟩ := totalBounds hs t
    simp only [prodPhi, totalV, totalW, totalF, totalD, prod_insert ha, sum_insert ha, eGauss_add]
    refine mulStep _ _ _ _ _ _ _ _ (fpos hr t) hf (dsmall hr t ht)
      (damp hr t ht) ?_ (localError hr t) (ih hs)
    rw [norm_eGauss, Real.exp_le_exp]
    change -totalV s S p t ≤ -totalD s S p t
    linarith

lemma prodError (ht : |t| ≤ Real.pi) :
    ‖prodPhi J S p t - approxGauss (totalV J S p t) (totalW J S p t)‖ ≤
      (12*Real.exp 1+6)*totalF J S p t*Real.exp (-(totalD J S p t)) := by
  obtain ⟨hv,hf,hd,hw⟩ := totalBounds h t
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (prodEstimate h t ht) (skewError _ _ _ _ hv hf hd hw)).trans ?_)
  exact le_of_eq (by ring)

end GhSkew
end

noncomputable section
namespace GhSkew

def band (n : ℕ) : Finset ℤ := (range n).image fun j : ℕ => (j:ℤ) - ↑(n/2)
def freq (n : ℕ) (k : ℤ) : ℝ := 2*Real.pi*(k:ℝ)/n

lemma inBand {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : k ∈ band n) :
    |freq n k| ≤ Real.pi := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  rw [mem_range] at hj
  have a : -(n:ℤ) ≤ 2*((j:ℤ) - ↑(n/2)) := by omega
  have b : 2*((j:ℤ) - ↑(n/2)) ≤ (n:ℤ) := by omega
  have c : -(n:ℝ) ≤ 2*(((j:ℤ) - ↑(n/2):ℤ):ℝ) := by exact_mod_cast a
  have d : 2*(((j:ℤ) - ↑(n/2):ℤ):ℝ) ≤ (n:ℝ) := by exact_mod_cast b
  have np : (0:ℝ) < n := by positivity
  rw [freq, abs_le, le_div_iff₀ np, div_le_iff₀ np]
  constructor
  · linarith [mul_le_mul_of_nonneg_left c Real.pi_pos.le]
  · linarith [mul_le_mul_of_nonneg_left d Real.pi_pos.le]

lemma outBand {n : ℕ} {k : ℤ} (hk : k ∉ band n) : (n:ℝ)^2 ≤ 4*(k:ℝ)^2 := by
  have a : (n:ℤ) ≤ 2*k ∨ (n:ℤ) ≤ -(2*k) := by
    by_contra! h
    apply hk
    exact mem_image.mpr ⟨(k+↑(n/2)).toNat, mem_range.mpr (by omega), by omega⟩
  have b : (n:ℝ) ≤ 2*(k:ℝ) ∨ (n:ℝ) ≤ -(2*(k:ℝ)) := by exact_mod_cast a
  rcases b with b | b <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma phase_period (j : ℤ) : phase ((j:ℝ)*(2*Real.pi)) = 1 := by
  unfold phase
  push_cast
  rw [show Complex.I * ((j:ℂ)*(2*Real.pi)) = (j:ℂ)*(2*Real.pi*Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I j

lemma phase_pow (x : ℝ) (n : ℕ) : phase x ^ n = phase (n*x) := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma geomPhase {n x : ℕ} (hx : x < n) (h0 : x ≠ 0) :
    (∑ j ∈ range n, phase (-(2*Real.pi*x/n)) ^ j) = 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a : phase (-(2*Real.pi*x/n)) ≠ 1 := by
    intro he
    obtain ⟨r,hr⟩ := Complex.exp_eq_one_iff.mp he
    have hi := congrArg Complex.im hr
    simp [Complex.mul_im] at hi
    have e : -(x:ℝ)/n = (r:ℝ) := by
      apply mul_right_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity)
      convert hi using 1; ring
    have u : (-1:ℝ) < (r:ℝ) := by
      rw [← e, lt_div_iff₀ hp]
      linarith [show (x:ℝ) < n by exact_mod_cast hx]
    have v : (r:ℝ) < 0 := by
      rw [← e, div_lt_iff₀ hp]
      linarith [show (0:ℝ) < x by positivity]
    have u' : (-1:ℤ) < r := by exact_mod_cast u
    have v' : r < 0 := by exact_mod_cast v
    omega
  rw [geom_sum_eq a, phase_pow, show (n:ℝ) * -(2*Real.pi*x/n) =
    ((-(x:ℤ):ℤ):ℝ)*(2*Real.pi) by push_cast; field_simp,
    phase_period, sub_self, zero_div]

lemma initial {n x : ℕ} (hx : x < n) :
    (∑ k ∈ band n, phase (freq n k * (0 - (x:ℝ)))) =
      (n:ℂ) * ((if x=0 then 1 else 0 : ℝ):ℂ) := by
  rw [band, sum_image (by intro a _ b _ he; simpa using he)]
  by_cases h0 : x = 0
  · simp [h0, phase]
  have e (j : ℕ) :
      phase (freq n ((j:ℤ)-↑(n/2)) * (0-(x:ℝ))) =
        phase (freq n (-(↑(n/2):ℤ)) * (0-(x:ℝ))) * phase (-(2*Real.pi*x/n)) ^ j := by
    rw [phase_pow, ← phase_add]
    unfold freq
    push_cast
    congr 1
    ring
  simp only [e, ← mul_sum, geomPhase hx h0, ite_eq_right h0, Complex.ofReal_zero, mul_zero]

lemma phase_shift {n : ℕ} (hn : 0 < n) (k : ℤ) (x i : ℕ) (a : ℝ) :
    phase (freq n k * (a - ((↑((x+n-i % n) % n)):ℝ))) =
      phase (freq n k * (a - x + i)) := by
  let b := x+n-i % n
  let q : ℤ := ↑(b/n) - ↑(i/n) - (1:ℤ)
  have hb : (↑(b % n):ℝ) + (n:ℝ)*↑(b/n) = (b:ℝ) := by exact_mod_cast Nat.mod_add_div b n
  have hi : (↑(i % n):ℝ) + (n:ℝ)*↑(i/n) = (i:ℝ) := by exact_mod_cast Nat.mod_add_div i n
  have e : (b:ℝ) = x+(n:ℝ)-↑(i % n) := by
    rw [show b = x+n-i % n from rfl, Nat.cast_sub (by have := Nat.mod_lt i hn; omega), Nat.cast_add]
  have eq : a - (↑(b % n):ℝ) = a - x + i + (n:ℝ)*q := by
    unfold q
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith
  change phase (freq n k * (a-(↑(b % n):ℝ))) = _
  rw [eq, mul_add, phase_add, show freq n k * ((n:ℝ)*q) = (↑(k*q):ℝ)*(2*Real.pi) by
    unfold freq; push_cast; field_simp, phase_period, mul_one]

variable (J : Finset ℕ) (S : ℕ → Finset ℕ) (p : ℕ → ℕ → ℝ)

def avg := ∑ j ∈ J, mean (S j) (p j)
def actual (x : ℕ) (t : ℝ) := phase (t*(avg J S p - x)) * prodPhi J S p t
def profile (x : ℕ) (t : ℝ) :=
  phase (t*(avg J S p - x)) * approxGauss (totalV J S p t) (totalW J S p t)

lemma actualStep {n : ℕ} (hn : 0 < n) (m x : ℕ) (k : ℤ) :
    actual (range (m+1)) S p x (freq n k) =
      ∑ i ∈ S m, (p m i:ℂ)*actual (range m) S p ((x+n-i % n) % n) (freq n k) := by
  unfold actual avg prodPhi
  rw [sum_range_succ, prod_range_succ, phi, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [phase_shift hn k x i]
  let a := ∑ j ∈ range m, mean (S j) (p j)
  have e : phase (freq n k * (a + mean (S m) (p m) - ↑x)) * phase (Y (S m) (p m) (freq n k) i) =
      phase (freq n k * (a - ↑x + ↑i)) := by
    rw [← phase_add, Y]
    congr 1
    ring
  unfold a at e
  rw [← e]
  ring

lemma inversion {n m : ℕ} (hn : 0 < n) (u : ℕ → ℕ → ℝ)
    (hu : ∀ x < n, u 0 x = if x=0 then 1 else 0)
    (hs : ∀ j ∈ range m, ∀ x < n, u (j+1) x =
      ∑ i ∈ S j, p j i*u j ((x+n-i % n) % n)) :
    ∀ x < n, (n:ℂ) * u m x = ∑ k ∈ band n, actual (range m) S p x (freq n k) := by
  induction m with
  | zero =>
    intro x hx
    rw [hu x hx]
    simpa only [actual, avg, prodPhi, range_zero, sum_empty, prod_empty, mul_one] using
      (initial hx).symm
  | succ m ih =>
    intro x hx
    have h0 := ih (fun j hj => hs j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj))))
    rw [hs m (mem_range.mpr (Nat.lt_succ_self _)) x hx, Complex.ofReal_sum, mul_sum]
    simp only [actualStep S p hn]
    rw [sum_comm (s := band n)]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, mul_left_comm, h0 _ (Nat.mod_lt _ hn), mul_sum]

end GhSkew
end

noncomputable section
namespace GhSkew
variable (J : Finset ℕ) (S : ℕ → Finset ℕ) (p : ℕ → ℕ → ℝ)

def moment (r : ℕ) := ∑ j ∈ J, ∑ i ∈ S j, p j i * ((i:ℝ)-mean (S j) (p j))^r

lemma v_eq (t : ℝ) : totalV J S p t = moment J S p 2 * t^2 / 2 := by
  simp only [totalV, V, moment, sum_mul, div_eq_mul_inv]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  unfold Y
  ring

lemma w_eq (t : ℝ) : totalW J S p t = moment J S p 3 * t^3 / 6 := by
  simp only [totalW, W, moment, sum_mul, div_eq_mul_inv]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  unfold Y
  ring

lemma f_eq (t : ℝ) : totalF J S p t = moment J S p 4 * t^4 := by
  simp only [totalF, F, moment, sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  unfold Y
  ring

def rate (δ : ℝ) := δ*(2*Real.pi)^2/32
def budget (B : ℝ) := B*(2*Real.pi)^4
def coeff := 12*Real.exp 1 + 6
def envelope (δ B : ℝ) (k : ℤ) :=
  (4*(k:ℝ)^2 + coeff*budget B*(k:ℝ)^4) * Real.exp (-rate δ * (k:ℝ)^2)

variable {J S p} {n : ℕ} {δ B : ℝ}

lemma dscale (hn : 0 < n) (k : ℤ)
    (ha : δ*(n:ℝ)^2 ≤ ∑ j ∈ J, A (S j) (p j)) :
    rate δ * (k:ℝ)^2 ≤ totalD J S p (freq n k) := by
  unfold totalD D
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) (by norm_num))
  unfold rate freq
  exact le_of_eq (by field_simp)

lemma fscale (hn : 0 < n) (k : ℤ) (hb : moment J S p 4 ≤ B*(n:ℝ)^2) :
    (n:ℝ)^2 * totalF J S p (freq n k) ≤ budget B * (k:ℝ)^4 := by
  rw [f_eq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ freq n k ^ 4 by positivity)) (sq_nonneg _)).trans ?_
  unfold budget freq
  exact le_of_eq (by field_simp)

lemma summableGauss (r : ℕ) (hr : Even r) (c : ℝ) (hc : 0 < c) :
    Summable fun k : ℤ => (k:ℝ)^r * Real.exp (-c * (k:ℝ)^2) := by
  have h : Summable fun m : ℕ => (m:ℝ)^r * Real.exp (-c * (m:ℝ)^2) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
      (Real.summable_pow_mul_exp_neg_nat_mul r hc)
    intro i
    have a : (i:ℝ) ≤ (i:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) i
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left a (by linarith))) (by positivity)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_natCast, Int.cast_neg, hr.neg_pow, neg_sq] using h

lemma envSummable (δ B : ℝ) (hδ : 0 < δ) : Summable (envelope δ B) := by
  have hc : 0 < rate δ := by unfold rate; positivity
  have a := (summableGauss 2 (by decide) _ hc).mul_left 4
  have b := (summableGauss 4 (by decide) _ hc).mul_left (coeff*budget B)
  unfold envelope
  simp only [add_mul, mul_assoc] at b ⊢
  exact a.add b

def finiteWave (J : Finset ℕ) (S : ℕ → Finset ℕ) (p : ℕ → ℕ → ℝ) (n x : ℕ) (k : ℤ) :=
  if k ∈ band n then actual J S p x (freq n k) else 0

lemma modeBound (hn : 0 < n) (h : Laws J S p) (x : ℕ) (k : ℤ)
    (ha : δ*(n:ℝ)^2 ≤ ∑ j ∈ J, A (S j) (p j))
    (hb : moment J S p 4 ≤ B*(n:ℝ)^2) :
    (n:ℝ)^2 * ‖finiteWave J S p n x k - profile J S p x (freq n k)‖ ≤ envelope δ B k := by
  let t := freq n k
  let f := totalF J S p t
  let d := totalD J S p t
  obtain ⟨hv,hf,hd,hw⟩ := totalBounds h t
  have he : Real.exp (-d) ≤ Real.exp (-rate δ * (k:ℝ)^2) := by
    rw [Real.exp_le_exp, neg_mul]
    exact neg_le_neg (dscale hn k ha)
  have hc : 6 ≤ coeff := by unfold coeff; linarith [Real.exp_pos 1]
  have hc' : 0 ≤ coeff := by linarith
  have hff : coeff * ((n:ℝ)^2*f) ≤ coeff * (budget B * (k:ℝ)^4) :=
    mul_le_mul_of_nonneg_left (fscale hn k hb) hc'
  have b : (n:ℝ)^2 * ‖finiteWave J S p n x k - profile J S p x t‖ ≤
      (4*(k:ℝ)^2 + coeff*budget B*(k:ℝ)^4) * Real.exp (-d) := by
    by_cases hk : k ∈ band n
    · rw [finiteWave, ite_eq_left hk, profile, actual]
      change (n:ℝ)^2 * ‖phase (t * (avg J S p - x)) * prodPhi J S p t -
        phase (t * (avg J S p - x)) * _‖ ≤ _
      rw [← mul_sub, norm_mul, phase_norm, one_mul]
      refine (mul_le_mul_of_nonneg_left (prodError h t (inBand hn hk)) (sq_nonneg _)).trans ?_
      change (n:ℝ)^2 * (coeff*f*Real.exp (-d)) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hff, sq_nonneg (k:ℝ)]) (by positivity)
    rw [finiteWave, ite_eq_right hk, zero_sub, norm_neg, profile, norm_mul, phase_norm, one_mul]
    refine (mul_le_mul_of_nonneg_left (tailApprox _ _ _ _ hv hf hd hw) (sq_nonneg _)).trans ?_
    change (n:ℝ)^2 * ((1+6*f)*Real.exp (-d)) ≤ _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h6 := mul_le_mul_of_nonneg_right hc (show 0 ≤ (n:ℝ)^2*f from mul_nonneg (sq_nonneg _) hf)
    linarith only [h6, hff, outBand hk]
  refine b.trans (mul_le_mul_of_nonneg_left he ?_)
  rw [mul_assoc coeff]
  exact add_nonneg (by positivity) ((mul_nonneg hc' (mul_nonneg (sq_nonneg _) hf)).trans hff)

end GhSkew
end

noncomputable section
namespace GhSkew

lemma transfer {f g : ℤ → ℂ} {b : ℤ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Summable f) (hb : Summable b) (h : ∀ k, c * ‖f k - g k‖ ≤ b k) :
    Summable g ∧ c * ‖(∑' k, f k) - ∑' k, g k‖ ≤ ∑' k, b k := by
  have hd : Summable (fun k => ‖f k - g k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hb.mul_left c⁻¹)
    intro k
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact h k
  have hg : Summable g := by simpa only [sub_sub_cancel] using hf.sub hd.of_norm
  refine ⟨hg, ?_⟩
  rw [← hf.tsum_sub hg]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hd) hc.le).trans ?_
  rw [← hd.tsum_mul_left]
  exact (hd.mul_left c).tsum_le_tsum h hb

lemma profile_eq (J : Finset ℕ) (S : ℕ → Finset ℕ) (p : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) :
    profile J S p x t =
      Complex.exp (Complex.I*((t*(avg J S p-(x:ℝ)):ℝ):ℂ) -
        ((moment J S p 2*t^2/2:ℝ):ℂ)) *
        (1-Complex.I*((moment J S p 3*t^3/6:ℝ):ℂ)) := by
  rw [profile, approxGauss, phase, v_eq, w_eq, ← mul_assoc, ← Complex.exp_add, sub_eq_add_neg]
  ring_nf

end GhSkew
end

open GhSkew


theorem Conjectures.Goldbach.Gh003CyclicSkewProfile : (by
  classical
  exact
    ∀ δ B : ℝ, 0 < δ → 0 < B →
      ∃ C : ℝ, 0 < C ∧
        ∀ n m : ℕ, 2 ≤ n →
        ∀ S : ℕ → Finset ℕ, ∀ p : ℕ → ℕ → ℝ,
        let J := Finset.range m
        (∀ j ∈ J, (∀ i, 0 ≤ p j i ∧ (i ∉ S j → p j i = 0)) ∧
          (∑ i ∈ S j, p j i) = 1) →
        let μ := fun j => ∑ i ∈ S j, p j i*(i:ℝ)
        let a := ∑ j ∈ J, μ j
        let M := fun r : ℕ => ∑ j ∈ J, ∑ i ∈ S j, p j i*((i:ℝ)-μ j)^r
        δ*(n:ℝ)^2 ≤ (∑ j ∈ J, ∑ i ∈ S j, p j i*p j (i+1)) →
        M 4 ≤ B*(n:ℝ)^2 →
        ∀ u : ℕ → ℕ → ℝ,
        (∀ x < n, u 0 x = if x=0 then 1 else 0) →
        (∀ j ∈ J, ∀ x < n, u (j+1) x =
          ∑ i ∈ S j, p j i*u j ((x+n-i % n) % n)) →
        ∀ x < n,
        let t := fun k : ℤ => 2*Real.pi*(k:ℝ)/n
        let L := fun k : ℤ =>
          Complex.exp (Complex.I*((t k*(a-(x:ℝ)):ℝ):ℂ) -
            ((M 2*(t k)^2/2:ℝ):ℂ)) *
            (1-Complex.I*((M 3*(t k)^3/6:ℝ):ℂ))
        Summable L ∧
          (n:ℝ)^2 * ‖((n:ℂ)*(u m x:ℂ)) - ∑' k : ℤ, L k‖ ≤ C) := by
  intro δ B hδ hB
  let b := envelope δ B
  refine ⟨|∑' k, b k| + 1, by positivity, ?_⟩
  intro n m hn S p J hrows μ a M ha hb u hu hs x hx t L
  have hn' : 0 < n := by omega
  have h : Laws J S p := fun j hj => ⟨(hrows j hj).1, (hrows j hj).2⟩
  let f := finiteWave J S p n x
  have hzero (k : ℤ) (hk : k ∉ band n) : f k = 0 := by simp [f, finiteWave, hk]
  have hf : Summable f := summable_of_ne_finset_zero hzero
  have hsum : (∑' k, f k) = (n:ℂ) * u m x := by
    rw [tsum_eq_sum hzero, inversion S p hn' u hu hs x hx]
    exact sum_congr rfl fun k hk => by simp [f, finiteWave, hk, J]
  have heq (k : ℤ) : L k = profile J S p x (freq n k) := (profile_eq J S p x (freq n k)).symm
  have he (k : ℤ) : (n:ℝ)^2 * ‖f k - L k‖ ≤ b k := by
    rw [heq k]
    exact modeBound hn' h x k ha hb
  obtain ⟨hL,herr⟩ := transfer (by positivity) hf (envSummable δ B hδ) he
  rw [hsum] at herr
  exact ⟨hL, herr.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩
