import Mathlib

section
/-! Common statements for the fixed-base primitive root bound. -/
noncomputable section
namespace HBFixed

open NumberField Filter
open scoped Classical

/-- A single denominator for the trace-dual of the full ring of integers. -/
def Clears (K : Type) [Field K] [NumberField K] (D : ℕ) : Prop :=
  ∀ i, IsIntegral ℤ ((D : K) * (integralBasis K).traceDual i)

/-- The exceptions at the missing prime factor q, in the top part of the range. -/
def bad (X q : ℕ) (η : ℝ) : Finset ℕ :=
  (Finset.Icc 3 X).filter fun p =>
    Nat.Prime p ∧ (X : ℝ) ^ (1-η) ≤ p ∧ q * orderOf (2 : ZMod p) ∣ p-1

/-- The single uniform estimate needed to replace the rank-three exception. -/
def BadBound : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/1000 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, Nat.Prime q → 2 < q →
      ((bad X q η).card : ℝ) ≤
        C * ((X : ℝ) ^ (1+η) / (q:ℝ)^2 +
             (X : ℝ) ^ (1/2+4*η) * Real.log (q:ℝ))

/-- Logarithmic upper bound in a fixed compact disc to the right of one half. -/
def CompactGrowth : Prop :=
  ∀ (B R : ℝ), 1 < B → 0 < R → R < B - 1/2 →
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] (D : ℕ),
      2 ≤ D → Clears K D → ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (∀ s : ℂ, 1 < s.re → g s = (s-1) * dedekindZeta K s) →
      ∀ s ∈ Metric.closedBall (B:ℂ) R,
        ‖g s‖ ≤ Real.exp (C * (Module.finrank ℚ K : ℝ) * Real.log (D:ℝ))

end HBFixed
end
end

section
namespace HBFixed
noncomputable section

def center (η : ℝ) : ℝ := (1 + η) / η
def scale (η : ℝ) : ℝ := center η * (1 - η)
def radius (η : ℝ) : ℝ := center η - 1/2 - 2*η

def primeTerm (η : ℝ) (m p : ℕ) : ℝ :=
  Real.log p * (p : ℝ)^(-center η) * (scale η * Real.log p)^m / (m.factorial : ℝ)

/-- The single coefficient bound, before the optimal choice of index. -/
def CoeffBound : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/1000 → ∃ C : ℝ, 0 < C ∧
    ∀ X q : ℕ, Nat.Prime q → 2 < q → ∀ m : ℕ,
      (∑ p ∈ bad X q η, (q:ℝ) * primeTerm η m p) ≤
        C * ((q:ℝ) * Real.log (q:ℝ) * (scale η / radius η)^m + 1/(q:ℝ))

end
end HBFixed
end

section
noncomputable section
namespace HBFixed

def shift (η : ℝ) (z : ℂ) : ℂ := (center η : ℂ) - (scale η : ℂ) * z

def tcoeff (m : ℕ) (f : ℂ → ℂ) : ℝ :=
  (iteratedDeriv m f 0).re / (m.factorial:ℝ)

def localEuler (x : ℝ) (s : ℂ) : ℂ :=
  (Real.log x : ℂ) * Complex.exp (-s * Real.log x) /
    (1 - Complex.exp (-s * Real.log x))

def atom (η : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  tcoeff m (fun z => localEuler x (shift η z))

def cover (η x : ℝ) : ℝ := 2 * Real.log x * x^(-(1+η))

def regDer (g : ℂ → ℂ) (s : ℂ) : ℂ := -(deriv g s / g s)

def total (η : ℝ) (m : ℕ) (g : ℂ → ℂ) : ℝ :=
  tcoeff m (fun z => regDer g (shift η z) + 1 / (shift η z - 1))

def singleBound (η : ℝ) (m : ℕ) (g : ℂ → ℂ) : ℝ :=
  tcoeff m (fun z => regDer g (shift η z))

def IsReg (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop :=
  Differentiable ℂ g ∧
  (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
  (∀ s : ℂ, 1/2 < s.re → g s ≠ 0)

end HBFixed
end
end

section
namespace HBFixed

theorem shift_one (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + η ≤ (shift η z).re := by
  have hc : 0 < center η := by unfold center; positivity
  have hu : 0 < scale η := mul_pos hc (by linarith)
  have he : center η - scale η = 1 + η := by
    unfold scale center
    field_simp
    ring
  simp only [shift, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [← he]
  exact sub_le_sub_left (mul_le_of_le_one_right hu.le
    ((Complex.re_le_norm _).trans hz)) _

end HBFixed
end

section
namespace HBFixed
open scoped Classical

noncomputable def loss (X : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 3 X).filter fun p =>
    (p:ℝ) < (X:ℝ) ^ (1 - δ/16) ∨
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ (X:ℝ) ^ (1/4+δ) ≤ q ∧
      (q:ℝ) ≤ (X:ℝ) ^ (1/2-δ) ∧ p ∈ bad X q (δ/16)

end HBFixed
end

section
namespace HBFixed

open Filter Metric

/-- Repeated locally uniform convergence of derivatives allows us to keep
positive local terms when estimating a single Taylor coefficient. -/
theorem tcoeff_hasSum {ι : Type} {f : ι → ℂ → ℂ} {F : ℂ → ℂ} {b : ι → ℝ}
    (m : ℕ) (hb : Summable b)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (hle : ∀ i, ∀ z ∈ ball (0:ℂ) 1, ‖f i z‖ ≤ b i)
    (hs : ∀ z ∈ ball (0:ℂ) 1, HasSum (fun i => f i z) (F z)) :
    HasSum (fun i => tcoeff m (f i)) (tcoeff m F) := by
  have hd (n : ℕ) (i : ι) :
      DifferentiableOn ℂ (iteratedDeriv n (f i)) (ball 0 1) := by
    induction n with
    | zero => simpa using hf i
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball
  have hc (n : ℕ) :
      TendstoLocallyUniformlyOn
        (fun s : Finset ι => fun z => ∑ i ∈ s, iteratedDeriv n (f i) z)
        (iteratedDeriv n F) atTop (ball 0 1) := by
    induction n with
    | zero =>
      simp only [iteratedDeriv_zero]
      apply (tendstoUniformlyOn_tsum hb hle).tendstoLocallyUniformlyOn.congr_right
      exact fun z hz => (hs z hz).tsum_eq
    | succ n ih =>
      rw [iteratedDeriv_succ]
      refine (ih.deriv (Eventually.of_forall fun s =>
        DifferentiableOn.fun_sum fun i _ => hd n i) isOpen_ball).congr ?_
      intro s z hz
      simp only [Function.comp_apply, iteratedDeriv_succ]
      exact deriv_fun_sum fun i _ =>
        (hd n i).differentiableAt (isOpen_ball.mem_nhds hz)
  have H : HasSum (fun i => iteratedDeriv m (f i) 0) (iteratedDeriv m F 0) :=
    (hc m).tendsto_at (mem_ball_self zero_lt_one)
  exact (Complex.hasSum_re H).div_const _

end HBFixed
end

section
noncomputable section
namespace HBFixed

/-- The term of the local Euler expansion indexed by the power j + 1. -/
private def atomPiece (η x : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  (Real.log x : ℂ) * Complex.exp (-shift η z * Real.log x) ^ (j+1)

private theorem atom_exp_coeff (A B : ℝ) (m : ℕ) :
    tcoeff m (fun z => (A : ℂ) * Complex.exp ((B : ℂ) * z)) =
      A * B^m / (m.factorial : ℝ) := by
  rw [tcoeff, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  simp only [mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem atomPiece_coeff (η x : ℝ) (j m : ℕ) :
    tcoeff m (atomPiece η x j) =
      Real.log x * Real.exp (-center η * (((j:ℝ)+1) * Real.log x)) *
        (scale η * (((j:ℝ)+1) * Real.log x))^m / (m.factorial : ℝ) := by
  rw [← atom_exp_coeff]
  congr 1
  funext z
  unfold atomPiece shift
  rw [← Complex.exp_nat_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc (Real.log x : ℂ) (Complex.exp _) _, ← Complex.exp_add]
  congr 2
  ring

private theorem atomPiece_coeff_nonneg (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000)
    (m : ℕ) (x : ℝ) (hx : 2 ≤ x) (j : ℕ) : 0 ≤ tcoeff m (atomPiece η x j) := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : 0 < center η := by unfold center; positivity
  have hu : 0 < scale η := mul_pos hc (by linarith)
  rw [atomPiece_coeff]
  positivity

/-- A geometric series of ratio 1/x bounds the terms throughout the unit disc. -/
private theorem atomPiece_expansion (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000)
    (m : ℕ) (x : ℝ) (hx : 2 ≤ x) :
    HasSum (fun j : ℕ => tcoeff m (atomPiece η x j)) (atom η m x) := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  let r := Real.exp (-Real.log x)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlog)
  have hnorm : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖Complex.exp (-shift η z * Real.log x)‖ ≤ r := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hs : 1 ≤ (shift η z).re := by linarith [shift_one η hη ht hz'.le]
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hs hlog.le]
  have hb : Summable (fun j : ℕ => Real.log x * r * r^j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  refine tcoeff_hasSum (f := atomPiece η x) (F := fun z => localEuler x (shift η z))
    m hb ?_ ?_ ?_
  · intro j
    unfold atomPiece shift
    fun_prop
  · intro j z hz
    rw [atomPiece, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog,
      norm_pow, mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) _) hlog.le
  · intro z hz
    have h := (hasSum_geometric_of_norm_lt_one ((hnorm z hz).trans_lt hr)).mul_left
      ((Real.log x : ℂ) * Complex.exp (-shift η z * Real.log x))
    simpa only [atomPiece, localEuler, div_eq_mul_inv, pow_succ', mul_assoc] using h

private theorem atomPiece_first_le (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000)
    (m : ℕ) (x : ℝ) (hx : 2 ≤ x) :
    tcoeff m (atomPiece η x 0) ≤ atom η m x :=
  le_hasSum (atomPiece_expansion η hη ht m x hx) 0
    (fun j _ => atomPiece_coeff_nonneg η hη ht m x hx j)

/-- The first prime power alone gives the required lower bound. -/
theorem atom_ge (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000) (m : ℕ)
    (p : ℕ) (hp : 2 ≤ p) : primeTerm η m p ≤ atom η m (p:ℝ) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  refine le_trans (le_of_eq ?_) (atomPiece_first_le η hη ht m p hp')
  rw [atomPiece_coeff, primeTerm, Real.rpow_def_of_pos (by linarith : (0:ℝ) < p),
    mul_comm (Real.log p) (-center η)]
  simp

theorem atom_nonneg (η : ℝ) (hη : 0 < η) (ht : η ≤ 1/1000) (m : ℕ)
    (x : ℝ) (hx : 2 ≤ x) : 0 ≤ atom η m x :=
  (atomPiece_coeff_nonneg η hη ht m x hx 0).trans (atomPiece_first_le η hη ht m x hx)

end HBFixed
end
end

section
/-! A uniform bound for the contribution of the progression 1 mod q. -/

namespace HBFixed

noncomputable section

/-- Absorb the logarithm into half the excess exponent. The remaining
power is summable in the progression index, uniformly after scaling by q. -/
private theorem cover_progression_term {η x q k : ℝ} (hη : 0 < η)
    (hq : 1 ≤ q) (hk : 0 < k) (hx : q * k ≤ x) :
    cover η x ≤ (4 / η * k ^ (-(1+η/2))) / q := by
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hx' : 0 < x := (mul_pos hq' hk).trans_le hx
  have hlog := Real.log_le_rpow_div hx'.le (half_pos hη)
  have hpow := Real.rpow_le_rpow_of_exponent_le hq
    (show -(1+η/2) ≤ (-1:ℝ) by linarith)
  rw [Real.rpow_neg_one] at hpow
  calc
    cover η x ≤ 2 * (x ^ (η/2) / (η/2)) * x ^ (-(1+η)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ = 4 / η * x ^ (-(1+η/2)) := by
      rw [show -(1+η/2) = η/2 + -(1+η) by ring, Real.rpow_add hx']
      ring
    _ ≤ 4 / η * (q * k) ^ (-(1+η/2)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (mul_pos hq' hk) hx (by linarith)) (by positivity)
    _ = 4 / η * (q ^ (-(1+η/2)) * k ^ (-(1+η/2))) := by
      rw [Real.mul_rpow hq'.le hk.le]
    _ ≤ 4 / η * (q⁻¹ * k ^ (-(1+η/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = _ := by ring

/-- Summing over any finite set of primes in the progression costs O(1/q).
Replacing primes by all positive progression indices only enlarges the sum. -/
theorem progression_cover (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 < q → ∀ P : Finset Nat.Primes,
      (∑ p ∈ P, if q ∣ p.val - 1 then cover η (p.val : ℝ) else 0) ≤ C / (q:ℝ) := by
  let w : ℕ → ℝ := fun k => 4 / η * (k : ℝ) ^ (-(1+η/2))
  have hw : ∀ k, 0 ≤ w k := fun k => by unfold w; positivity
  have hs : Summable w :=
    (Real.summable_nat_rpow.mpr (show -(1+η/2) < (-1:ℝ) by linarith)).mul_left (4 / η)
  refine ⟨1 + ∑' k, w k, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hw), ?_⟩
  intro q hq P
  let S := P.filter (fun p => q ∣ p.val - 1)
  let k := fun p : Nat.Primes => (p.val - 1) / q
  have heq (p : Nat.Primes) (hp : p ∈ S) : q * k p + 1 = p.val := by
    have hd : q ∣ p.val - 1 := (Finset.mem_filter.mp hp).2
    rw [show q * k p = p.val - 1 from Nat.mul_div_cancel' hd]
    exact Nat.sub_add_cancel p.prop.one_lt.le
  have hinj : Set.InjOn k S := by
    intro p hp l hl h
    apply Subtype.ext
    rw [← heq p hp, ← heq l hl, h]
  rw [← Finset.sum_filter]
  calc
    ∑ p ∈ S, cover η (p.val : ℝ) ≤ ∑ p ∈ S, w (k p) / (q : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h := heq p hp
      have hk : 0 < k p := by
        by_contra! hzero
        rw [Nat.eq_zero_of_le_zero hzero, mul_zero, zero_add] at h
        exact p.prop.one_lt.ne h
      exact cover_progression_term hη
        (by exact_mod_cast (show 1 ≤ q by omega)) (by exact_mod_cast hk)
        (by exact_mod_cast (show q * k p ≤ p.val by omega))
    _ = (∑ j ∈ S.image k, w j) / (q : ℝ) := by
      rw [Finset.sum_image hinj, Finset.sum_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (hs.sum_le_tsum _ (fun j _ => hw j)).trans (le_add_of_nonneg_left zero_le_one)

end

end HBFixed
end

section
namespace HBFixed
open Filter

namespace TaylorStep

/-- The first value of the decreasing Stirling sequence gives a uniform upper bound. -/
private theorem factorial_bound {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) * Real.exp m ≤ Real.exp 1 * (m : ℝ) * (m : ℝ)^m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  have h : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    cases m with
    | zero => omega
    | succ n => exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  have hs : Real.sqrt (2 * m : ℝ) ≤ Real.sqrt 2 * (m : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨hmp.le, by nlinarith⟩) (Real.sqrt_nonneg _)
  have he : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  calc
    _ ≤ (Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * m : ℝ) *
          ((m : ℝ) / Real.exp 1)^m)) * Real.exp m :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ ≤ (Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * (m : ℝ) *
          ((m : ℝ) / Real.exp 1)^m)) * Real.exp m := by gcongr
    _ = _ := by rw [he, div_pow]; field_simp

/-- A single term of the exponential series near its peak has the required size. -/
private theorem peak_term {y : ℝ} (hy : 1 ≤ y) {m : ℕ} (hm : m = ⌊y⌋₊) :
    Real.exp y * (m.factorial : ℝ) ≤ Real.exp 2 * (m : ℝ) * y^m := by
  have hm₁ : 1 ≤ m := by rw [hm]; exact Nat.le_floor (by simpa using hy)
  have hm₂ : (m : ℝ) ≤ y := by rw [hm]; exact Nat.floor_le (by linarith)
  have hm₃ : y < (m : ℝ)+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  calc
    _ ≤ Real.exp ((m : ℝ)+1) * (m.factorial : ℝ) := by gcongr
    _ = Real.exp 1 * ((m.factorial : ℝ) * Real.exp m) := by
      rw [Real.exp_add]
      ring
    _ ≤ Real.exp 1 * (Real.exp 1 * (m : ℝ) * (m : ℝ)^m) :=
      mul_le_mul_of_nonneg_left (factorial_bound hm₁) (Real.exp_pos _).le
    _ = Real.exp 2 * (m : ℝ) * (m : ℝ)^m := by
      rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

/-- On the upper tail the exponential decay compensates for the polynomial factor. -/
private theorem tail_compare {t v u B : ℝ} {m : ℕ}
    (ht : 0 < t) (htv : t ≤ v) (hu : 0 < u) (hm : (m : ℝ) ≤ B*t) :
    Real.exp (-B*v) * (u*v)^m ≤ Real.exp (-B*t) * (u*t)^m := by
  let z := (v-t)/t
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr htv) ht.le
  have hzt : z*t = v-t := div_mul_cancel₀ _ ht.ne'
  have hv : u*v ≤ Real.exp z * (u*t) := by
    have hv' : v ≤ Real.exp z * t := by
      linarith only [hzt, mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) ht.le]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv' hu.le
  have he : -B*v + (m : ℝ)*z ≤ -B*t := by
    linarith only [mul_le_mul_of_nonneg_right hm hz, congrArg (B * ·) hzt]
  have hvp : 0 < v := lt_of_lt_of_le ht htv
  calc
    _ ≤ Real.exp (-B*v) * (Real.exp z * (u*t))^m := by gcongr
    _ = Real.exp (-B*v + (m : ℝ)*z) * (u*t)^m := by
      rw [mul_pow, Real.exp_add, Real.exp_nat_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)

private theorem scale_eq {η : ℝ} (hη : 0 < η) :
    scale η = center η - (1+η) := by
  rw [scale, mul_sub, mul_one]
  congr 1
  exact div_mul_cancel₀ _ hη.ne'

private theorem prime_lower {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/1000)
    {X p m : ℕ} (hX : 1 < (X : ℝ)) (hp : 1 < (p : ℝ))
    (hlo : (X : ℝ)^(1-η) ≤ p) (hhi : p ≤ X)
    (hy : 1 ≤ scale η * Real.log X) (hm : m = ⌊scale η * Real.log X⌋₊) :
    (X : ℝ)^(-(1+η)) ≤ Real.exp 2 * center η * primeTerm η m p := by
  have hB : 0 < center η := by unfold center; positivity
  have hu : 0 < scale η := mul_pos hB (by linarith)
  have hX' : 0 < (X : ℝ) := by linarith
  have hp' : 0 < (p : ℝ) := by linarith
  have hlog : (1-η) * Real.log X ≤ Real.log p := by
    rw [← Real.log_rpow hX']
    exact Real.log_le_log (by positivity) hlo
  have hm' : (m : ℝ) ≤ center η * Real.log p := by
    calc
      _ ≤ scale η * Real.log X := by rw [hm]; exact Nat.floor_le (by linarith)
      _ = center η * ((1-η) * Real.log X) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hB.le
  have htail := tail_compare (Real.log_pos hp)
    (Real.log_le_log hp' (show (p : ℝ) ≤ X by exact_mod_cast hhi)) hu hm'
  have pow_eq : (X : ℝ)^(-(1+η)) =
      Real.exp (-center η * Real.log X) * Real.exp (scale η * Real.log X) := by
    rw [Real.rpow_def_of_pos hX', ← Real.exp_add, scale_eq hη]
    congr 1
    ring
  have hfact : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [primeTerm, ← mul_div_assoc, le_div_iff₀ hfact, pow_eq, mul_assoc]
  calc
    _ ≤ Real.exp (-center η * Real.log X) *
        (Real.exp 2 * (m : ℝ) * (scale η * Real.log X)^m) :=
      mul_le_mul_of_nonneg_left (peak_term hy hm) (Real.exp_pos _).le
    _ = Real.exp 2 * (m : ℝ) * (Real.exp (-center η * Real.log X) *
        (scale η * Real.log X)^m) := by ring
    _ ≤ Real.exp 2 * (center η * Real.log p) * (Real.exp (-center η * Real.log p) *
        (scale η * Real.log p)^m) := by
      have hlogX := Real.log_pos hX
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le) htail
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.rpow_def_of_pos hp', mul_comm (Real.log p) (-center η)]
      ring

/-- The ratio of the evaluation scale to the Cauchy radius saves a power of X. -/
private theorem ratio_data {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/1000) :
    0 < scale η ∧ 0 < scale η / radius η ∧ scale η / radius η ≤ 1 ∧
      scale η * Real.log (scale η / radius η) ≤ -(1/2)+3*η := by
  have hB : 0 < center η := by unfold center; positivity
  have hu : 0 < scale η := mul_pos hB (by linarith)
  have hd : radius η = scale η + (1/2-η) := by rw [radius, scale_eq hη]; ring
  have hR : 0 < radius η := by linarith
  have hr := div_pos hu hR
  have he : scale η * η = 1-η^2 := by
    rw [scale_eq hη, sub_mul, show center η * η = 1+η from div_mul_cancel₀ _ hη.ne']
    ring
  refine ⟨hu, hr, (div_le_one hR).mpr (by linarith), ?_⟩
  calc
    _ ≤ scale η * (scale η / radius η - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hu.le
    _ = scale η * (scale η - radius η) / radius η := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ hR, hd]
      nlinarith

private theorem power_decay {η X : ℝ} {m : ℕ}
    (hη : 0 < η) (hη' : η ≤ 1/1000) (hX : 1 < X)
    (hm : m = ⌊scale η * Real.log X⌋₊) :
    X^(1+η) * (scale η / radius η)^m ≤
      (scale η / radius η)⁻¹ * X^(1/2+4*η) := by
  obtain ⟨_, hr, hr', hd⟩ := ratio_data hη hη'
  have hp : 0 < X := by linarith
  have hm' : scale η * Real.log X ≤ ((m+1 : ℕ) : ℝ) := by
    rw [hm, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have he : ((m+1 : ℕ) : ℝ) * Real.log (scale η / radius η) ≤
      Real.log X * (-(1/2)+3*η) := by
    refine (mul_le_mul_of_nonpos_right hm' (Real.log_nonpos hr.le hr')).trans ?_
    rw [mul_comm (scale η), mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (Real.log_pos hX).le
  have hpow : (scale η / radius η)^(m+1) ≤ X^(-(1/2)+3*η) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hp, mul_comm]
    exact Real.exp_le_exp.mpr he
  apply le_of_mul_le_mul_left _ hr
  calc
    _ = X^(1+η) * (scale η / radius η)^(m+1) := by rw [pow_succ]; ring
    _ ≤ X^(1+η) * X^(-(1/2)+3*η) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hp, mul_inv_cancel_left₀ hr.ne']
      congr 1
      ring

private theorem normalize_count {n q c C x z L r t : ℝ}
    (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hx : 0 < x) (hL : 0 ≤ L)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : x*t ≤ r⁻¹*z)
    (hn : n * (q*x⁻¹) ≤ c * (C * (q*L*t+1/q))) :
    n ≤ c * C * r⁻¹ * (x/q^2 + z*L) := by
  have h₁ : n ≤ c * C * (x/q^2 + x*t*L) := by
    apply le_of_mul_le_mul_right _ (show 0 < q*x⁻¹ by positivity)
    exact hn.trans_eq (by field_simp; ring)
  have h₂ : x/q^2 ≤ r⁻¹ * (x/q^2) :=
    le_mul_of_one_le_left (by positivity) ((one_le_inv₀ hr).mpr hr')
  calc
    _ ≤ _ := h₁
    _ ≤ c * C * (r⁻¹ * (x/q^2) + r⁻¹*z*L) :=
      mul_le_mul_of_nonneg_left (add_le_add h₂ (mul_le_mul_of_nonneg_right ht hL))
        (by positivity)
    _ = _ := by ring

end TaylorStep

open TaylorStep in
/-- Convert the uniform coefficient estimate into a count of bad primes. -/
theorem bad_bound (h : CoeffBound) : BadBound := by
  intro η hη hη'
  obtain ⟨C, hC, hcoeff⟩ := h η hη hη'
  obtain ⟨hu, hr, hr', _⟩ := ratio_data hη hη'
  have hB : 0 < center η := by unfold center; positivity
  have hc : 0 < Real.exp 2 * center η := by positivity
  refine ⟨Real.exp 2 * center η * C * (scale η / radius η)⁻¹, by positivity, ?_⟩
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlim.eventually_ge_atTop (1/scale η)]
    with X hX hx q hq hq'
  have hX' : 1 < (X : ℝ) := by exact_mod_cast hX
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hy : 1 ≤ scale η * Real.log X :=
    ((div_le_iff₀ hu).mp hx).trans_eq (mul_comm _ _)
  let m := ⌊scale η * Real.log X⌋₊
  have heach (p : ℕ) (hp : p ∈ bad X q η) :
      (q : ℝ) * (X : ℝ)^(-(1+η)) ≤
        Real.exp 2 * center η * ((q : ℝ) * primeTerm η m p) := by
    obtain ⟨hmem, hprime, hlo, _⟩ := Finset.mem_filter.mp hp
    have hpp : 1 < (p : ℝ) := by exact_mod_cast hprime.one_lt
    rw [mul_left_comm (Real.exp 2 * center η)]
    exact mul_le_mul_of_nonneg_left
      (prime_lower hη hη' hX' hpp hlo (Finset.mem_Icc.mp hmem).2 hy rfl) hqp.le
  have hsum := Finset.sum_le_sum heach
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Real.rpow_neg (Nat.cast_nonneg X)]
    at hsum
  exact normalize_count hqp hc hC (by positivity) (Real.log_natCast_nonneg _) hr hr'
    (power_decay (m := m) hη hη' hX' rfl)
    (hsum.trans (mul_le_mul_of_nonneg_left (hcoeff X q hq hq' m) hc.le))

end HBFixed
end

section
namespace HBFixed
open Filter Finset

namespace LossStep

/-- Count the initial segment directly and take a union over the possible missing factors. -/
private theorem cover {X : ℕ} {δ U : ℝ} (hU : 0 ≤ U)
    (hbad : ∀ q : ℕ, q.Prime → 2 < q → (X : ℝ)^(1/4+δ) ≤ q →
      (q : ℝ) ≤ (X : ℝ)^(1/2-δ) → ((bad X q (δ/16)).card : ℝ) ≤ U) :
    ((loss X δ).card : ℝ) ≤ (X : ℝ)^(1-δ/16) + (X : ℝ)^(1/2-δ) * U := by
  classical
  let S := Ioc 0 ⌊(X : ℝ)^(1-δ/16)⌋₊
  let I := Ioc 0 ⌊(X : ℝ)^(1/2-δ)⌋₊
  let Q := I.filter fun q : ℕ => q.Prime ∧ 2 < q ∧ (X : ℝ)^(1/4+δ) ≤ q
  let A := fun q => bad X q (δ/16)
  have hsub : loss X δ ⊆ S ∪ Q.biUnion A := by
    intro p hp
    obtain ⟨hp, h | ⟨q,hq,hq',hl,hu,hmem⟩⟩ := mem_filter.mp hp
    · have hp' := (mem_Icc.mp hp).1
      exact mem_union.mpr (Or.inl (mem_Ioc.mpr ⟨by omega, Nat.le_floor h.le⟩))
    · have hi : q ∈ I := mem_Ioc.mpr ⟨hq.pos, Nat.le_floor hu⟩
      have hQ : q ∈ Q := mem_filter.mpr ⟨hi,hq,hq',hl⟩
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨q,hQ,hmem⟩))
  have hS : (S.card : ℝ) ≤ (X : ℝ)^(1-δ/16) := by
    simpa [S] using Nat.floor_le (by positivity : 0 ≤ (X : ℝ)^(1-δ/16))
  have hfloor := Nat.floor_le (by positivity : 0 ≤ (X : ℝ)^(1/2-δ))
  have hI : (I.card : ℝ) ≤ (X : ℝ)^(1/2-δ) := by simpa [I] using hfloor
  have hQ : (Q.card : ℝ) ≤ (X : ℝ)^(1/2-δ) :=
    (Nat.cast_le.mpr (card_le_card (show Q ⊆ I from filter_subset _ _))).trans hI
  have hA (q : ℕ) (h : q ∈ Q) : ((A q).card : ℝ) ≤ U := by
    obtain ⟨hi,hq,hq',hl⟩ := mem_filter.mp h
    exact hbad q hq hq' hl ((Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans hfloor)
  have hsum : ((Q.biUnion A).card : ℝ) ≤ (X : ℝ)^(1/2-δ) * U := by
    calc
      _ ≤ ∑ q ∈ Q, ((A q).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _q ∈ Q, U := sum_le_sum hA
      _ = (Q.card : ℝ) * U := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ hU
  refine le_trans ?_ (add_le_add hS hsum)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

/-- The lower endpoint of the q-window already saves a square root in the first term. -/
private theorem one_factor {x q δ : ℝ} (hδ : 0 < δ) (hx : 1 < x) (hlog : 1 ≤ Real.log x)
    (hl : x^(1/4+δ) ≤ q) (hu : q ≤ x^(1/2-δ)) :
    x^(1+δ/16) / q^2 + x^(1/2+4*(δ/16)) * Real.log q ≤
      2 * x^(1/2+4*(δ/16)) * Real.log x := by
  have hx' := zero_lt_one.trans hx
  have hq := lt_of_lt_of_le (Real.rpow_pos_of_pos hx' _) hl
  have hqx : q ≤ x := hu.trans
    ((Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 1/2-δ ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hp : x^(1+δ/16) / q^2 ≤ x^(1/2+4*(δ/16)) := by
    rw [div_le_iff₀ (by positivity : 0 < q^2)]
    calc
      _ ≤ x^(1/2+4*(δ/16)) * (x^(1/4+δ))^2 := by
        rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_add hx']
        apply Real.rpow_le_rpow_of_exponent_le hx.le
        norm_num
        linarith
      _ ≤ _ := by gcongr
  have h₁ := hp.trans (le_mul_of_one_le_right (by positivity) hlog)
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_log hq hqx)
    (by positivity : 0 ≤ x^(1/2+4*(δ/16)))
  linarith only [h₁,h₂]

private theorem absorb {x C δ : ℝ} (hδ : 0 < δ) (hx : 1 < x) (hlog : 1 ≤ Real.log x)
    (hC : 0 < C) :
    x^(1-δ/16) + x^(1/2-δ) * (C * (2 * x^(1/2+4*(δ/16)) * Real.log x)) ≤
      (1+2*C) * x^(1-δ/16) * Real.log x := by
  have hx' := zero_lt_one.trans hx
  have hlog' := zero_lt_one.trans_le hlog
  have hg : x^(1/2-δ) * x^(1/2+4*(δ/16)) ≤ x^(1-δ/16) := by
    rw [← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  calc
    _ = x^(1-δ/16) + 2*C*Real.log x * (x^(1/2-δ) * x^(1/2+4*(δ/16))) := by ring
    _ ≤ x^(1-δ/16)*Real.log x + 2*C*Real.log x * x^(1-δ/16) := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) hlog)
        (mul_le_mul_of_nonneg_left hg (by positivity))
    _ = _ := by ring

end LossStep

open LossStep in
/-- The discarded candidates occupy an arbitrarily small fraction of the sieve scale. -/
theorem loss_bound (h : BadBound) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/10000)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop, ((loss X δ).card : ℝ) ≤
      ε * ((X : ℝ) / (Real.log (X : ℝ))^2) := by
  have hη : 0 < δ/16 := by positivity
  obtain ⟨C,hC,hbad⟩ := h (δ/16) hη (by linarith)
  have hlim := ((isLittleO_log_rpow_rpow_atTop 3 hη).const_mul_left (1+2*C)).bound he
  filter_upwards [hbad, tendsto_natCast_atTop_atTop.eventually hlim,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop 1] with X hb hl hlog hX
  change 1 ≤ Real.log X at hlog
  have hlog' := zero_lt_one.trans_le hlog
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  have hx' := zero_lt_one.trans hx
  have hcover : ((loss X δ).card : ℝ) ≤ (X : ℝ)^(1-δ/16) +
      (X : ℝ)^(1/2-δ) * (C * (2 * (X : ℝ)^(1/2+4*(δ/16)) * Real.log X)) := by
    refine LossStep.cover (by positivity) fun q hq hq' hlo hhi => ?_
    exact (hb q hq hq').trans
      (mul_le_mul_of_nonneg_left (one_factor hδ hx hlog hlo hhi) hC.le)
  have hsmall : (1+2*C) * (Real.log X)^3 ≤ ε * (X : ℝ)^(δ/16) := by
    change ‖(1+2*C) * Real.log X ^ (3 : ℝ)‖ ≤ ε * ‖(X : ℝ)^(δ/16)‖ at hl
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at hl
  refine (hcover.trans (absorb hδ hx hlog hC)).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hlog')]
  calc
    _ = (1+2*C) * (Real.log X)^3 * (X : ℝ)^(1-δ/16) := by ring
    _ ≤ ε * (X : ℝ)^(δ/16) * (X : ℝ)^(1-δ/16) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx', add_sub_cancel, Real.rpow_one]

end HBFixed
end
