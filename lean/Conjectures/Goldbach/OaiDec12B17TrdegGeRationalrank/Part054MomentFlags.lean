import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part104TateJet
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix.Normed
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part037FlagOperators

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma reverseMulInv1754 {G : Type*} [Group G] (a b : G) : (a*b)⁻¹=b⁻¹*a⁻¹ := mul_inv_rev a b

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.BinomialMoments
section

/-!
# Binomial transforms of polylogarithmic moments

Extract homogeneous coefficients of each sheet residue. A binomial transform
re-centers the moment sequence under a shift for each letter.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open MvPolynomial Matrix

variable {A B : Type*} [CommRing A]

section binomialShift

def binomialShift (x : A) : (ℕ → A) →ₗ[A] (ℕ → A) where
  toFun f n := ∑ k ∈ Finset.range (n+1), n.choose k * x^(n-k) * f k
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp [Finset.mul_sum, mul_left_comm c]

variable (x y : A) (f : ℕ → A) (n : ℕ)

lemma binomialShift_apply :
    binomialShift x f n = ∑ k ∈ Finset.range (n+1), n.choose k * x^(n-k) * f k := rfl

lemma map_binomialShift [CommRing B] {F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F) :
    φ (binomialShift x f n) = binomialShift (φ x) (φ ∘ f) n := by
  simp [binomialShift_apply]

lemma binomialShift_apply_of_lt {m} (h : n < m) :
    binomialShift x f n = ∑ k ∈ Finset.range m, n.choose k * x^(n-k) * f k := by
  refine Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt hk]; simp

@[simp] lemma binomialShift_apply_zero : binomialShift x f 0 = f 0 := by simp [binomialShift_apply]

private lemma binomialShift_fin (m) :
    binomialShift x f ∘ (Fin.val : Fin m → ℕ) = (translateMat m m x)ᵀ *ᵥ (f ∘ Fin.val) := by
  funext i
  rw [Function.comp_apply, binomialShift_apply_of_lt _ _ _ i.isLt, ← Fin.sum_univ_eq_sum_range]
  simp [mulVec, dotProduct, translateMat_apply]

@[simp] lemma binomialShift_zero : binomialShift 0 f = f := by
  funext n
  simpa using congrFun (binomialShift_fin 0 f (n+1)) (Fin.last n)

lemma binomialShift_binomialShift : binomialShift x (binomialShift y f) = binomialShift (x+y) f := by
  funext n
  have : binomialShift x (binomialShift y f) ∘ (Fin.val : Fin (n+1) → ℕ) =
      binomialShift (x+y) f ∘ Fin.val := by
    rw [binomialShift_fin, binomialShift_fin, binomialShift_fin, mulVec_mulVec, ← transpose_mul,
      translateMat_mul le_rfl, add_comm y]
  exact congrFun this (Fin.last n)

lemma binomialShift_pow : binomialShift x (fun k => y^k) n = (x+y)^n := by
  rw [binomialShift_apply, add_comm x, add_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring

end binomialShift

lemma translate_dot_X {Q : Type*} (v : Q → A) (a : Q →₀ ℕ) :
    translate v (dot a X) = C (dot a v) + dot a X := by
  simp [dot_sum_support, mul_add, Finset.sum_add_distrib]

namespace Shape

variable (s : Shape) (c : s.Code) (a : s.Q →₀ ℕ)

/-- Homogeneous for `k`, i.e., degree below level by exactly `k+1`. -/
def PureGap (k : ℕ) (h : s.Lifts A) : Prop :=
  ∀ o i, ∀ m ∈ (h o i).support, m.degree + (k+1) = s.level i

section

variable {s} {k : ℕ} {h : s.Lifts A}

lemma PureGap.low (hh : s.PureGap k h) : s.Low h := by
  intro o i
  rw [← Nat.le_sub_one_iff_lt (s.level_pos i), totalDegree_le_iff]
  intro m hm
  have := hh o i m hm
  omega

lemma PureGap.gap (hh : s.PureGap k h) {i j} (hij : s.cross h i j ≠ 0) :
    s.grade (.inl i) = s.grade (.inr j) + (k+1) := by
  rw [cross_apply, ← mem_support_iff] at hij
  obtain ⟨j',m,hm,he⟩ := s.spoke_degree hij
  have hi := s.grade_add_idx (.inl i)
  have hj := s.grade_add_idx (.inr j)
  rw [idx_inl] at hi
  rw [idx_inr] at hj
  have := hh _ _ _ hm
  omega

lemma PureGap.smul (hh : s.PureGap k h) (x : A) : s.PureGap k (x • h) :=
  fun o i m hm => hh o i m (support_smul (a := x) hm)

end

/-- Homogeneous coefficient (of `(-b)^k` in `res`). -/
def residueCoefficient (k : ℕ) : s.Lifts A :=
  fun o i => ((↑((c o i).coeff a) : A) * (s.level i - 1).choose k) •
    dot a X ^ (s.level i - 1 - k)

lemma pureGap_residueCoefficient (k) : s.PureGap k (s.residueCoefficient (A := A) c a k) := by
  intro o i m hm
  unfold residueCoefficient at hm
  by_cases hk : s.level i - 1 < k
  · simp [Nat.choose_eq_zero_of_lt hk] at hm
  have := degree_dot_pow (support_smul hm)
  have := s.level_pos i
  omega

lemma low_residueCoefficient (k) : s.Low (s.residueCoefficient (A := A) c a k) :=
  (s.pureGap_residueCoefficient c a k).low

def momentLift : (ℕ → A) →ₗ[A] s.Lifts A where
  toFun f := ∑ k ∈ Finset.range s.R, f k • s.residueCoefficient c a k
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' x _ := by simp [Finset.smul_sum, mul_smul]

variable (f : ℕ → A)

lemma momentLift_sum :
    s.momentLift c a f = ∑ k ∈ Finset.range s.R, f k • s.residueCoefficient c a k := rfl

lemma low_momentLift : s.Low (s.momentLift c a f) :=
  Low.sum fun k _ => (s.low_residueCoefficient c a k).smul _

lemma momentLift_apply (o i) :
    s.momentLift c a f o i =
      C (↑((c o i).coeff a) : A) * binomialShift (dot a X) (C ∘ f) (s.level i - 1) := by
  have h : s.level i - 1 < s.R := by
    have := s.level_le i; have := s.level_pos i; omega
  rw [momentLift_sum, binomialShift_apply_of_lt _ _ _ h, Finset.mul_sum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [residueCoefficient, smul_eq_C_mul]
  ring

lemma shift_momentLift (v : s.Q → A) :
    s.shift v (s.momentLift c a f) = s.momentLift c a (binomialShift (dot a v) f) := by
  funext o i
  rw [shift_apply, momentLift_apply, map_mul, translate_C, map_binomialShift, translate_dot_X,
    show translate v ∘ (C ∘ f) = C ∘ f by ext; simp]
  rw [momentLift_apply, show C ∘ binomialShift (dot a v) f =
      binomialShift (C (dot a v)) (C (σ := s.Q) ∘ f) from funext fun _ => map_binomialShift ..,
    binomialShift_binomialShift, add_comm (dot _ _)]

lemma res_momentLift (b : A) :
    s.res c a b = s.momentLift c a (fun k => (-b)^k) := by
  funext o i
  rw [res, momentLift_apply, show C ∘ (fun k : ℕ => (-b)^k) = fun k =>
    (-C (σ := s.Q) b)^k by ext; simp, binomialShift_pow, sub_eq_add_neg]

lemma res_sum (b : A) :
    s.res c a b = ∑ k ∈ Finset.range s.R, (-b)^k • s.residueCoefficient c a k := by
  rw [res_momentLift, momentLift_sum]

lemma low_res (b : A) : s.Low (s.res c a b) := by
  rw [res_momentLift]; exact s.low_momentLift _ _ _

lemma shift_res (v : s.Q → A) (b : A) :
    s.shift v (s.res c a b) = s.res c a (b - dot a v) := by
  rw [res_momentLift, shift_momentLift, res_momentLift]
  congr 1; funext k
  rw [binomialShift_pow, neg_sub, sub_eq_add_neg]

lemma pureGap_res_zero : s.PureGap 0 (s.res c a (0 : A)) := by
  have he : s.res c a (0 : A) = s.residueCoefficient c a 0 := by
    funext o i
    simp [res, residueCoefficient, smul_eq_C_mul]
  rw [he]
  exact s.pureGap_residueCoefficient _ _ _

end Shape

section centered

/-- Moment sequence at the center, order k+1 at index k. -/
def centeredMoment (w : ℂ) (k : ℕ) : ℂ :=
  k.factorial * (li (k+1) (spin w) / (tatePeriod) ^ (k+1))

/-- Uncentered moments in the standard branch. -/
def uncenteredMoment (w : ℂ) := binomialShift (-w) (centeredMoment w)

lemma factor_centeredMoment {r j} (hj : j < r) (w : ℂ) :
    factor r j (spin w) = (r-1).choose (r-1-j) * centeredMoment w (r-1-j) := by
  rw [factor, centeredMoment, show r-1-j+1 = r-j by omega,
      Nat.choose_symm (Nat.le_sub_one_of_lt hj)]
  have h : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [div_eq_iff h, ← Nat.choose_mul_factorial_mul_factorial (Nat.le_sub_one_of_lt hj)]
  simp only [Nat.cast_mul]; ring

lemma binomialShift_centeredMoment {Q : Type*} {r : ℕ} (hr : 0 < r) (x : MvPolynomial Q ℂ) (w : ℂ) :
    binomialShift x (C ∘ centeredMoment w) (r - 1) =
      ∑ j ∈ Finset.range r, C (factor r j (spin w)) * x ^ j := by
  rw [binomialShift_apply, Nat.sub_add_cancel hr, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [show r-1-(r-1-j) = j by omega, Function.comp_apply, factor_centeredMoment hj,
    map_mul, map_natCast]
  ring

end centered

namespace Shape

variable (s : Shape) (c : s.Code)

def mix : ((s.Q →₀ ℕ) → ℕ → A) →ₗ[A] s.Lifts A where
  toFun f := ∑ a ∈ s.support c, s.momentLift c a (f a)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma mix_sum (f) :
    s.mix (A := A) c f = ∑ a ∈ s.support c, s.momentLift c a (f a) := rfl

lemma low_mix (f) : s.Low (s.mix (A := A) c f) :=
  Low.sum fun _ _ => s.low_momentLift _ _ _

lemma shift_mix (v : s.Q → A) (f) :
    s.shift v (s.mix c f) = s.mix c (fun a => binomialShift (dot a v) (f a)) := by
  simp only [mix_sum, map_sum, shift_momentLift]

lemma lifts_mix (ℓ) :
    s.lifts c ℓ = s.mix c (fun a => centeredMoment (dot a ℓ)) := by
  funext o i
  rw [lifts, lift, qLift_support _ (s.support_subset ..),
    mix_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← spin_dot, momentLift_apply, binomialShift_centeredMoment (s.level_pos i)]

lemma lifts_uncentered (ℓ) :
    s.shift (-ℓ) (s.lifts c ℓ) = s.mix c (fun a => uncenteredMoment (dot a ℓ)) := by
  rw [lifts_mix, shift_mix]
  simp [uncenteredMoment, dot_sum]

lemma flag_uncentered (ℓ) :
    s.flag c ℓ = s.shear (-(s.mix c (fun a => uncenteredMoment (dot a ℓ)))) * s.trans ℓ := by
  rw [flag, (s.low_lifts c ℓ).model_eq, lifts_uncentered]

end Shape

section scale

open PolyAction

lemma monoEval_smul {Q : Type*} (m : Q →₀ ℕ) (χ : A) (v : Q → A) :
    monoEval m (χ • v) = χ ^ m.degree * monoEval m v :=
  evalVec_smul χ v ⟨m,le_rfl⟩

lemma center_smul {Q : Type*} [Fintype Q] [DecidableEq Q] (d) (χ : A) (v : Q → A)
    (i j) :
    center d (χ • v) i j =
      χ ^ (j.val.degree - i.val.degree) * center d v i j := by
  by_cases h : i.val ≤ j.val
  · have he : (j.val-i.val).degree = j.val.degree - i.val.degree := by
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
      rw [map_add] at this; omega
    rw [center_apply, ← smul_neg, monoEval_smul, he, mul_left_comm, center_apply]
  · rw [center_zero_of_not_le _ h, center_zero_of_not_le _ h, mul_zero]

namespace Shape

variable (s : Shape) (χ : A)

lemma grade_sub (i j) : s.grade i - s.grade j = s.idx j - s.idx i := by
  have := s.grade_add_idx i; have := s.grade_add_idx j; omega

lemma outMat_smul (v) (i j) :
    s.outMat (χ • v) i j = χ ^ (s.grade (.inl i) - s.grade (.inl j)) * s.outMat v i j := by
  simp [grade_sub, outMat_apply, center_smul, mul_ite]

lemma inMat_smul (v : s.Q → A) (i j) :
    s.inMat (χ • v) i j = χ ^ (s.grade (.inr i) - s.grade (.inr j)) * s.inMat v i j := by
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j <;> simp [inMat, h]
  · simp [inMat]
  · simp [inMat]
  · simp [inMat, grade_sub, show (χ • v) ∘ s.sel = χ • (v ∘ s.sel) from rfl,
      center_smul, Nat.add_sub_add_left]

lemma transMat_smul (v : s.Q → A) (i j) :
    s.transMat (χ • v) i j = χ ^ (s.grade i - s.grade j) * s.transMat v i j := by
  cases i <;> cases j <;> simp [transMat, outMat_smul, inMat_smul]

lemma scaleMat_mul_transMat (v : s.Q → A) :
    s.scaleMat χ * s.transMat v = s.transMat (χ • v) * s.scaleMat χ := by
  ext i j
  rw [scaleMat, diagonal_mul, mul_diagonal, transMat_smul,
    mul_comm _ (χ ^ s.grade j), ← mul_assoc, ← pow_add]
  by_cases he : s.transMat v i j = 0
  · simp [he]
  have h : s.grade j ≤ s.grade i := by
    by_cases hij : i = j
    · exact hij ▸ le_rfl
    exact (s.transMat_raises v hij he).le
  rw [Nat.add_sub_cancel' h]

lemma scale_mul_trans (χ : Aˣ) (v : s.Q → A) :
    s.scale χ * s.trans v = s.trans ((χ : A) • v) * s.scale χ :=
  Units.ext (s.scaleMat_mul_transMat (χ : A) v)

def Scales (h k : s.Lifts A) : Prop :=
  ∀ i j, χ ^ s.grade (.inl i) * s.cross h i j =
    s.cross k i j * χ ^ s.grade (.inr j)

variable {s χ} {h k : s.Lifts A}

lemma Scales.shear {χ : Aˣ} (hh : s.Scales (χ : A) h k) :
    s.scale χ * s.shear h = s.shear k * s.scale χ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_scale, scaleMat, val_shear, val_shear]
  ext i j
  rw [diagonal_mul, mul_diagonal]
  rcases i with i | i <;> rcases j with j | j
  · by_cases he : i = j <;> simp [shearMat, he]
  · exact hh _ _
  · simp [shearMat]
  · by_cases he : i = j <;> simp [shearMat, he]

lemma Scales.sum {ι : Type*} {t : Finset ι} {f g : ι → s.Lifts A}
    (hf : ∀ i ∈ t, s.Scales χ (f i) (g i)) :
    s.Scales χ (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  intro i j
  simp only [map_sum, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => hf a ha i j

lemma Scales.smul (hh : s.Scales χ h k) (x : A) :
    s.Scales χ (x • h) (x • k) := by
  intro i j
  simp [mul_left_comm _ x, hh i j, mul_assoc]

variable (χ)

lemma PureGap.scales {n : ℕ} (hh : s.PureGap n h) :
    s.Scales χ h (χ^(n+1) • h) := by
  intro i j
  rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : s.cross h i j = 0
  · simp [hij]
  rw [hh.gap hij, pow_add, mul_assoc, mul_comm]

variable (s)

lemma scales_momentLift (c : s.Code) (a) (f) :
    s.Scales χ (s.momentLift c a f) (s.momentLift c a (fun k => f k * χ^(k+1))) := by
  rw [momentLift_sum, momentLift_sum]
  refine Scales.sum fun k _ => ?_
  rw [mul_smul]
  exact ((s.pureGap_residueCoefficient c a k).scales χ).smul _

lemma scales_res (c : s.Code) (a b) :
    s.Scales χ (s.res c a b) (χ • s.res c a (χ*b)) := by
  rw [res_momentLift, res_momentLift, ← map_smul]
  have he : χ • (fun k : ℕ => (-(χ*b))^k) = fun k => (-b)^k * χ^(k+1) := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, ← mul_neg, mul_pow, pow_succ]
    ring
  rw [he]
  exact s.scales_momentLift χ c a _

end Shape

end scale

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Monodromy
section

/-!
# Return groups and changes of marking

A change of marking intertwines the finite-register corrections by permuting
the sheets and rescaling windings. The return group is normalized and only
finitely many moments are needed, with a bound uniform in the register size.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Matrix

variable (s : Shape) {A B : Type*} [CommRing A] [CommRing B]
variable (c : s.Code) (i : s.Q)

section generators

variable (a : s.Q →₀ ℕ) (b : A)

@[simp] lemma residue_zero : s.residue c a b 0 = 1 := by simp [residue]

lemma residue_add (e f) :
    s.residue c a b (e+f) = s.residue c a b e * s.residue c a b f := by
  unfold residue; rw [add_smul, shear_add]

lemma residue_neg (e) : s.residue c a b (-e) = (s.residue c a b e)⁻¹ := by
  unfold residue; rw [neg_smul, shear_neg]

lemma trans_mul_residue (v) (e) :
    s.trans v * s.residue c a b e = s.residue c a (b + dot a v) e * s.trans v := by
  unfold residue
  rw [((s.low_res c a b).smul e).trans_mul_shear, map_smul, shift_res]
  simp [dot_sum]

lemma scale_mul_residue (χ : Aˣ) (e) :
    s.scale χ * s.residue c a b e =
      s.residue c a ((χ:A)*b) ((χ:A)*e) * s.scale χ := by
  rw [residue, residue, ((s.scales_res (χ : A) c a b).smul e).shear,
    mul_comm _ e, mul_smul]

end generators

section twist

variable (χ ψ : Aˣ) (v w : s.Q → A)

lemma trans_commute : Commute (s.trans v) (s.trans w) := by
  show s.trans v * s.trans w = _
  rw [← trans_add, ← trans_add, add_comm]

lemma twist_mul_trans :
    s.twist χ v * s.trans w =
      s.trans ((↑χ⁻¹ : A) • w) * s.twist χ v := by
  rw [twist, mul_assoc, (s.trans_commute _ _).eq,
    ← mul_assoc, scale_mul_trans, mul_assoc]

lemma trans_mul_scale :
    s.trans v * s.scale χ = s.scale χ * s.trans ((↑χ⁻¹ : A) • v) := by
  rw [scale_mul_trans, smul_smul, Units.mul_inv, one_smul]

@[simp] lemma twist_one : s.twist 1 v = s.trans v := by simp [twist]

@[simp] lemma twist_zero : s.twist χ 0 = s.scale χ⁻¹ := by simp [twist]

/-- Successive marking changes, first ψ,w then χ,v.
Total shift in old units = w + ψv. -/
lemma twist_mul_twist :
    s.twist χ v * s.twist ψ w = s.twist (ψ * χ) (w + (ψ : A) • v) := by
  rw [twist, twist, twist, mul_assoc, ← mul_assoc (s.trans _), trans_mul_scale, inv_inv,
    mul_assoc, ← mul_assoc, ← scale_mul, ← trans_add, reverseMulInv1754, add_comm]

lemma inv_twist :
    (s.twist χ v)⁻¹ = s.twist χ⁻¹ (-((↑χ⁻¹ : A) • v)) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [twist_mul_twist, inv_mul_cancel, neg_add_cancel, twist_one, trans_zero]

/-- Relabel sheets, forward direction: from new to old labeling. -/
def relabel : Equiv.Perm (s.Sheet c i A) where
  toFun p := (p.1, (χ : A) * p.2 - dot p.1 v)
  invFun p := (p.1, (↑χ⁻¹ : A) * (p.2 + dot p.1 v))
  left_inv _ := by simp
  right_inv _ := by simp

lemma relabel_apply (p) :
    s.relabel c i χ v p = (p.1, (χ : A) * p.2 - dot p.1 v) := rfl

lemma relabel_symm_apply (p) :
    (s.relabel c i χ v).symm p = (p.1, (↑χ⁻¹ : A) * (p.2 + dot p.1 v)) := rfl

lemma relabel_relabel (p) :
    s.relabel c i ψ w (s.relabel c i χ v p) =
      s.relabel c i (ψ * χ) (w + (ψ : A) • v) p := by
  simp [relabel_apply, dot_add, dot_smul]
  ring

lemma relabel_one_zero (p : s.Sheet c i A) : s.relabel c i 1 0 p = p := by
  simp [relabel_apply]

lemma relabel_symm :
    (s.relabel c i χ v).symm = s.relabel c i χ⁻¹ (-((↑χ⁻¹ : A) • v)) := by
  refine Equiv.ext fun p => ?_
  apply (s.relabel c i χ v).injective
  simp [relabel_relabel, smul_smul, relabel_one_zero]

end twist

section finite

variable [Fintype A] (χ : Aˣ) (v : s.Q → A)
variable (δ : s.Sheet c i A → A)

lemma low_headwind : s.Low (s.headwind c i δ) :=
  Low.sum fun p _ => (s.low_res c p.1 p.2).smul _

lemma G_single [DecidableEq A] (p) (e : A) :
    s.G c i (Pi.single p e) = s.residue c p.1 p.2 e := by
  simp [G, headwind, Pi.single_apply, ite_smul, residue]

lemma twist_mul_G :
    s.twist χ v * s.G c i δ =
      s.G c i ((↑χ⁻¹ : A) • (δ ∘ s.relabel c i χ v)) * s.twist χ v := by
  rw [twist, G, G, mul_assoc, (s.low_headwind c i δ).trans_mul_shear, ← mul_assoc, ← mul_assoc]
  congr 1
  apply Scales.shear
  rw [headwind, map_sum, headwind]
  conv_rhs => rw [← Equiv.sum_comp (s.relabel c i χ v).symm]
  refine Scales.sum fun p _ => ?_
  rw [map_smul, shift_res, show dot (p.1 : s.Q →₀ ℕ) (-v) = -dot p.1 v by simp [dot_sum],
    sub_neg_eq_add, Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply,
    relabel_symm_apply, smul_eq_mul, mul_comm _ (δ p), mul_smul]
  exact (s.scales_res _ _ _ _).smul _

lemma trans_mul_G :
    s.trans v * s.G c i δ = s.G c i (δ ∘ s.relabel c i 1 v) * s.trans v := by
  simpa using s.twist_mul_G c i 1 v δ

lemma scale_mul_G :
    s.scale χ * s.G c i δ =
      s.G c i ((χ : A) • (δ ∘ s.relabel c i χ⁻¹ 0)) * s.scale χ := by
  simpa using s.twist_mul_G c i χ⁻¹ 0 δ

lemma G_eq_one_of_moments
    (h : ∀ a k, k < s.R → ∑ b, δ (a,b) * b^k = 0) :
    s.G c i δ = 1 := by
  suffices he : s.headwind c i δ = 0 by rw [G, he, shear_zero]
  rw [headwind, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [res_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have he : ∑ b, δ (a,b) * (-b)^k = 0 := by
    calc
      _ = (∑ b, δ (a,b) * b^k) * (-1)^k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, ← mul_pow, mul_neg_one]
      _ = 0 := by rw [h _ _ (Finset.mem_range.mp hk), zero_mul]
  rw [← Finset.sum_smul, he, zero_smul]

lemma G_eq_of_moments (δ' : s.Sheet c i A → A)
    (h : ∀ a k, k < s.R → ∑ b, δ (a,b) * b^k = ∑ b, δ' (a,b) * b^k) :
    s.G c i δ = s.G c i δ' := by
  rw [← mul_inv_eq_one, ← G_neg, ← G_add]
  apply G_eq_one_of_moments
  intro a k hk
  simp [add_mul, Finset.sum_add_distrib, h a k hk]

lemma residue_mem_returns (a : s.active c i) (b e : A) :
    s.residue c a b e ∈ s.returns c i A := by
  classical
  rw [← s.G_single c i (a,b) e]
  exact s.G_mem_returns c i _

end finite

section group

variable [Fintype A]

lemma mem_returns {g : GL s.Wire A} :
    g ∈ s.returns c i A ↔ ∃ d δ, g = s.G c i δ * s.trans (Pi.single i d) := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨d,rfl⟩|⟨δ,rfl⟩
      · exact ⟨d,0,by simp⟩
      · exact ⟨0,δ,by simp⟩
    | one => exact ⟨0,0,by simp⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨d,δ,rfl⟩ := ih₁
      obtain ⟨d',δ',rfl⟩ := ih₂
      rw [mul_assoc, ← mul_assoc (s.trans _), trans_mul_G, mul_assoc _ (s.trans _),
        ← trans_add, ← Pi.single_add, ← mul_assoc, ← G_add]
      exact ⟨_,_,rfl⟩
    | inv _ _ ih =>
      obtain ⟨d,δ,rfl⟩ := ih
      rw [reverseMulInv1754, ← trans_neg, ← G_neg, trans_mul_G, ← Pi.single_neg]
      exact ⟨_,_,rfl⟩
  · rintro ⟨d,δ,rfl⟩
    exact (s.returns c i A).mul_mem (s.G_mem_returns c i _) (s.trans_mem_returns c i _)

lemma twist_conj_mem_returns (χ : Aˣ) (v) {g} (hg : g ∈ s.returns c i A) :
    s.twist χ v * g * (s.twist χ v)⁻¹ ∈ s.returns c i A := by
  rw [mem_returns] at hg ⊢
  obtain ⟨d,δ,rfl⟩ := hg
  rw [← mul_assoc (s.twist _ _), twist_mul_G, mul_assoc _ (s.twist _ _),
    twist_mul_trans, ← mul_assoc _ (s.trans _) (s.twist _ _), mul_inv_cancel_right,
    ← Pi.single_smul]
  exact ⟨_,_,rfl⟩

lemma twist_mem_normalizer (χ : Aˣ) (v) :
    s.twist χ v ∈ Subgroup.normalizer (s.returns c i A) := by
  refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨s.twist_conj_mem_returns c i χ v, fun h => ?_⟩
  have : (s.twist χ v)⁻¹ * (s.twist χ v * g * (s.twist χ v)⁻¹) * ((s.twist χ v)⁻¹)⁻¹
      ∈ s.returns c i A := by
    rw [inv_twist] at h ⊢
    exact s.twist_conj_mem_returns c i _ _ h
  simpa [mul_assoc] using this

lemma trans_mem_normalizer (v : s.Q → A) :
    s.trans v ∈ Subgroup.normalizer (s.returns c i A) := by
  simpa using s.twist_mem_normalizer c i 1 v

lemma scale_mem_normalizer (χ : Aˣ) :
    s.scale χ ∈ Subgroup.normalizer (s.returns c i A) := by
  simpa using s.twist_mem_normalizer c i χ⁻¹ 0

lemma G_eq_one_of_empty (he : s.active c i = ∅) (δ : s.Sheet c i A → A) :
    s.G c i δ = 1 := by
  have hz : δ = 0 := by
    funext p
    exact ((Finset.Nonempty.ne_empty ⟨_,p.1.prop⟩) he).elim
  rw [hz, G_zero]

@[simp] lemma G_code_zero (δ : s.Sheet 0 i A → A) : s.G 0 i δ = 1 :=
  s.G_eq_one_of_empty 0 i (s.active_zero i) _

lemma mem_returns_zero {g : GL s.Wire A} :
    g ∈ s.returns 0 i A ↔ ∃ d, g = s.trans (Pi.single i d) := by
  simp [mem_returns]

lemma G_mem_of_residue {K : Subgroup (GL s.Wire A)}
    (h : ∀ a ∈ s.active c i, ∀ b e, s.residue c a b e ∈ K) (δ) :
    s.G c i δ ∈ K := by
  exact Finset.sum_induction _ (fun x => s.shear x ∈ K)
    (fun x y hx hy => by rw [shear_add]; exact K.mul_mem hx hy)
    (by rw [shear_zero]; exact K.one_mem)
    (fun p _ => h p.1 p.1.prop p.2 (δ p))

lemma returns_le_of_residue {K : Subgroup (GL s.Wire A)}
    (ht : ∀ d, s.trans (Pi.single i d) ∈ K)
    (hr : ∀ a ∈ s.active c i, ∀ b e, s.residue c a b e ∈ K) : s.returns c i A ≤ K :=
  s.returns_le c i ht (s.G_mem_of_residue c i hr)

lemma map_mem_returns [Fintype B] (φ : A →+* B) {g} (hg : g ∈ s.returns c i A) :
    GeneralLinearGroup.map φ g ∈ s.returns c i B := by
  suffices s.returns c i A ≤ (s.returns c i B).comap (GeneralLinearGroup.map φ) from this hg
  apply returns_le_of_residue
  · intro d
    rw [Subgroup.mem_comap, map_trans,
      show φ ∘ Pi.single i d = Pi.single i (φ d) by
        funext j; simp [Pi.single_apply, apply_ite φ]]
    exact s.trans_mem_returns c i _
  · intro a ha b e
    rw [Subgroup.mem_comap, map_residue]
    exact s.residue_mem_returns c i ⟨a,ha⟩ _ _

end group

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds
section

/-!
# Norm bounds for graded flag matrices

Estimate translation blocks by their grade gap. Estimate the cross blocks
using coefficientwise norms of the supplied polynomial lifts.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Matrix MvPolynomial Metric

open scoped Matrix.Norms.Operator

variable (s : Shape)

lemma analyticAt_transMat (x : s.Q → ℂ) :
    AnalyticAt ℂ s.transMat x := by
  refine Matrix.analyticAt_op_iff.mpr fun i j => ?_
  let p := s.transMat (X : _ → MvPolynomial s.Q ℂ) i j
  have eq (z : s.Q → ℂ) : eval z p = s.transMat z i j := by
    simpa [Function.comp_def, p] using congrArg (fun M => M i j) (s.map_transMat (eval z) X)
  simp_rw [← eq]
  exact AnalyticOnNhd.eval_mvPolynomial p x (Set.mem_univ _)

lemma grade_bound_transMat :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {H : ℝ}, 0 < H → ∀ {x : s.Q → ℂ}, ‖x‖ ≤ H →
      ∀ i j, ‖s.transMat x i j‖ ≤ K * H ^ (s.grade i - s.grade j) := by
  have hc : Continuous (s.transMat (A := ℂ)) :=
    continuous_iff_continuousAt.mpr fun x => (s.analyticAt_transMat x).continuousAt
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : s.Q → ℂ) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨K, (norm_nonneg _).trans (hK 0 (by simp)), ?_⟩
  intro H hH x hx i j
  let z := (H : ℂ)⁻¹ • x
  have hz : ‖z‖ ≤ 1 := by simpa [z, norm_smul, abs_of_pos hH, inv_mul_le_iff₀ hH]
  have e : (H : ℂ) • z = x := smul_inv_smul₀ (by exact_mod_cast hH.ne') x
  rw [← e, transMat_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hH.le,
    mul_comm K]
  gcongr
  exact ((s.transMat z).entry_le_opNorm i j).trans (hK z (by simpa))

private lemma absorb (K : ℝ) : ∃ C : ℕ, ∀ H : ℝ, 2 ≤ H → K ≤ H ^ C := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt K (show (1:ℝ) < 2 by norm_num)
  exact ⟨C, fun H hH => hC.le.trans (pow_le_pow_left₀ (by norm_num) hH _)⟩

lemma bound_transMat :
    ∃ C : ℕ, ∀ H : ℝ, 2 ≤ H → ∀ {x : s.Q → ℂ}, ‖x‖ ≤ H →
      ‖s.transMat x‖ ≤ H ^ C := by
  obtain ⟨K,hK,Hb⟩ := s.grade_bound_transMat
  obtain ⟨C,hC⟩ := absorb (Fintype.card s.Wire * K)
  refine ⟨C+s.R, ?_⟩
  intro H hH x hx
  have h1 : 1 ≤ H := by linarith
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC H hH) (by positivity))
  rw [mul_assoc]
  apply opNorm_le_card (by positivity)
  intro i j
  refine (Hb (by positivity) hx i j).trans ?_
  gcongr
  exact (Nat.sub_le ..).trans (s.grade_le _)

section
variable {A : Type*} [CommRing A]

/-- The cross-block map as endomorphism. -/
def crossMatrix : s.Lifts A →ₗ[A] Matrix s.Wire s.Wire A where
  toFun h := fromBlocks 0 (s.cross h) 0 0
  map_add' h k := by ext i j; cases i <;> cases j <;> simp
  map_smul' a h := by ext i j; cases i <;> cases j <;> simp

lemma shearMat_eq (h : s.Lifts A) : s.shearMat h = 1 + s.crossMatrix h := by
  ext i j
  cases i <;> cases j <;> simp [shearMat, crossMatrix, Matrix.one_apply]

lemma crossMatrix_mul_crossMatrix (h k : s.Lifts A) : s.crossMatrix h * s.crossMatrix k = 0 := by
  simp [crossMatrix, fromBlocks_multiply]

end

lemma bound_cross :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ}, 0 ≤ δ → ∀ {h : s.Lifts ℂ},
      (∀ o i m, ‖(h o i).coeff m‖ ≤ δ) →
      ∀ i j, ‖s.cross h i j‖ ≤ K * δ := by
  let q (j b : s.Pin) : ℝ := j.val.choose b.val
  have hq j b : 0 ≤ q j b := Nat.cast_nonneg _
  have hsum j : 0 ≤ ∑ b, q j b := Finset.sum_nonneg fun _ _ => hq ..
  let K := max 1 (∑ j, ∑ b, q j b)
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨K, zero_le_one.trans hK, ?_⟩
  intro δ hδ h hh i j
  rw [cross_apply]
  rcases j with j | j
  · exact (hh ..).trans (le_mul_of_one_le_left hδ hK)
  · have hK' : (∑ b, q j b) ≤ K :=
      (Finset.single_le_sum (fun j _ => hsum j) (Finset.mem_univ j)).trans (le_max_right ..)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK' hδ)
    rw [spoke_inr, polyOp_apply]
    let f (b : s.Pin) := h i.1 (.inr b) * rename s.sel (hasse b.val (monomial j.val 1))
    change ‖(MvPolynomial.lcoeff ℂ i.2.val) (∑ b, f b)‖ ≤ _
    rw [map_sum, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro b _
    change ‖AddMonoidAlgebra.coeff (f b) i.2.val‖ ≤ _
    dsimp only [f]
    rw [hasse_monomial, rename_monomial, coeff_mul_monomial']
    split
    · rw [norm_mul, mul_comm]
      gcongr
      · simp [q]
      · exact hh ..
    · rw [norm_zero]
      exact mul_nonneg (hq ..) hδ

lemma bound_crossMatrix :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ}, 0 ≤ δ → ∀ {h : s.Lifts ℂ},
      (∀ o i m, ‖(h o i).coeff m‖ ≤ δ) →
      ‖s.crossMatrix h‖ ≤ K * δ := by
  obtain ⟨K,hK,h⟩ := s.bound_cross
  refine ⟨Fintype.card s.Wire * K, by positivity, ?_⟩
  intro δ hδ f hf
  rw [mul_assoc]
  apply opNorm_le_card (by positivity)
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact show ‖(0:ℂ)‖ ≤ _ by rw [norm_zero]; positivity
  · exact h hδ hf i j
  · exact show ‖(0:ℂ)‖ ≤ _ by rw [norm_zero]; positivity
  · exact show ‖(0:ℂ)‖ ≤ _ by rw [norm_zero]; positivity

lemma lip_model :
    ∃ C : ℕ, ∀ H : ℝ, 2 ≤ H → ∀ {δ : ℝ}, 0 ≤ δ →
      ∀ {x : s.Q → ℂ}, ‖x‖ ≤ H →
      ∀ {h k : s.Lifts ℂ}, (∀ o i m, dist ((h o i).coeff m) ((k o i).coeff m) ≤ δ) →
      ∀ i j, dist ((s.model x h).val i j) ((s.model x k).val i j) ≤ H ^ C * δ := by
  obtain ⟨K,hK,hf⟩ := s.bound_crossMatrix
  obtain ⟨D,hD⟩ := absorb K
  obtain ⟨E,hE⟩ := s.bound_transMat
  refine ⟨E+D, ?_⟩
  intro H hH δ hδ x hx h k hhk i j
  rw [dist_eq_norm, ← Matrix.sub_apply]
  refine (entry_le_opNorm ..).trans ?_
  rw [model, model, Units.val_mul, Units.val_mul, ← mul_sub, val_trans,
    val_shear, val_shear, shearMat_eq, shearMat_eq, add_sub_add_left_eq_sub,
    ← map_sub, neg_sub_neg, pow_add, mul_assoc]
  refine (norm_mul_le ..).trans ?_
  have hp : 0 ≤ H := by linarith
  apply mul_le_mul (hE H hH hx) _ (norm_nonneg _) (by positivity)
  refine le_trans (hf hδ ?_) (mul_le_mul_of_nonneg_right (hD H hH) hδ)
  intro o i m
  simpa only [Pi.sub_apply, coeff_sub, ← dist_eq_norm_sub, dist_comm] using hhk o i m

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {Q A : Type*} [SeminormedCommRing A]

lemma norm_dot_le (a : Q →₀ ℕ) {x : Q → A} {B : ℝ} (h : ∀ i, ‖x i‖ ≤ B) :
    ‖dot a x‖ ≤ a.degree * B := by
  rw [dot_sum_support, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i _
  rw [← nsmul_eq_mul]
  exact (norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _))

lemma degree_le_card_mul [Fintype Q] {a : Q →₀ ℕ} {J : ℝ} (h : ∀ i, (a i : ℝ) ≤ J) :
    (a.degree : ℝ) ≤ Fintype.card Q * J := by
  have e : a.degree = ∑ i, a i := Finsupp.sum_fintype a (fun _ n => n) (by simp)
  rw [e, Nat.cast_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.MomentFlags
section

/-!
# Flag matrices from moment sequences

Uncentered moments determine a flag matrix for both the standard branches and
the continued branches. When the logarithms vary holomorphically in one
parameter, the logarithmic derivative advances one grade.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Matrix

open scoped Matrix.Norms.Operator

variable (s : Shape)

abbrev MomentSequence := (s.Q →₀ ℕ) → ℕ → ℂ

variable (c : s.Code)

/-- Uncentered model at any supplied moments. -/
def flagOfMoments (x : s.Q → ℂ) (f : s.MomentSequence) : GL s.Wire ℂ :=
  s.shear (-(s.mix c f)) * s.trans x

def standardMoments (x : s.Q → ℂ) : s.MomentSequence :=
  fun a => uncenteredMoment (dot a x)

lemma flag_flagOfMoments (x) : s.flag c x = s.flagOfMoments c x (s.standardMoments x) :=
  s.flag_uncentered c x

lemma inv_flagOfMoments (x f) :
    (s.flagOfMoments c x f)⁻¹ = s.model (-x) (-(s.mix c f)) := by
  rw [flagOfMoments, reverseMulInv1754, model, trans_neg, shear_neg, inv_inv, neg_neg]

lemma flagOfMoments_model (x f) :
    s.flagOfMoments c x f = s.model x (s.shift x (s.mix c f)) := by
  rw [((s.low_mix c f).shift x).model_eq, ← shift_add, neg_add_cancel, shift_zero, flagOfMoments]

lemma mix_congr {f g : s.MomentSequence}
    (h : ∀ a ∈ s.support c, ∀ k < s.R, f a k = g a k) :
    s.mix c f = s.mix c g := by
  simp only [mix_sum, momentLift_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun k hk => ?_
  rw [h a ha k (Finset.mem_range.mp hk)]

lemma flagOfMoments_congr {f g : s.MomentSequence} {x}
    (h : ∀ a ∈ s.support c, ∀ k < s.R, f a k = g a k) :
    s.flagOfMoments c x f = s.flagOfMoments c x g := by
  rw [flagOfMoments, mix_congr _ _ h, flagOfMoments]

lemma flagOfMoments_change (x₀ f₀ x f) :
    (s.flagOfMoments c x₀ f₀)⁻¹ * s.flagOfMoments c x f =
      s.shear (s.shift x₀ (s.mix c f₀ - s.mix c f)) * s.trans (x-x₀) := by
  rw [inv_flagOfMoments, model, neg_neg, flagOfMoments, mul_assoc, ← mul_assoc (s.shear _), ← shear_add,
    ← sub_eq_add_neg, ← mul_assoc,
    ((s.low_mix c f₀).sub (s.low_mix c f)).trans_mul_shear,
    neg_neg, mul_assoc, ← trans_add, ← sub_eq_neg_add]

lemma flagOfMoments_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E → s.Q → ℂ} {f : E → s.MomentSequence} {t : E}
    (hx : AnalyticAt ℂ x t)
    (hf : ∀ a ∈ s.support c, ∀ k < s.R, AnalyticAt ℂ (fun t => f t a k) t) :
    AnalyticAt ℂ (fun t => (s.flagOfMoments c (x t) (f t)).val) t := by
  simp only [flagOfMoments, Units.val_mul, val_shear, val_trans, shearMat_eq]
  refine AnalyticAt.fun_mul (analyticAt_const.fun_add ?_) ((s.analyticAt_transMat _).comp hx)
  simp only [map_neg, mix_sum, momentLift_sum, map_sum, map_smul]
  exact (Finset.analyticAt_fun_sum _ fun a ha =>
    Finset.analyticAt_fun_sum _ fun k hk =>
      (hf a ha k (Finset.mem_range.mp hk)).fun_smul analyticAt_const).neg

def Steps (A : Matrix s.Wire s.Wire ℂ) : Prop :=
  ShiftHomog (fun i => (s.grade i : ℤ)) (fun i => (s.grade i : ℤ)) 1 A

private lemma steps_trans (v : s.Q → ℂ) :
    s.Steps (fderiv ℂ s.transMat 0 v) := by
  intro i j hij
  dsimp only at hij
  have hgap : s.grade i - s.grade j ≠ 1 := by omega
  have hl : HasDerivAt (fun t : ℂ => s.transMat (t • v)) (fderiv ℂ s.transMat 0 v) 0 := by
    have h : HasDerivAt (fun t : ℂ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
    exact (s.analyticAt_transMat 0).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h
      (zero_smul ..).symm
  have hn : HasDerivAt (fun t : ℂ => s.transMat (t • v) i j)
      ((fderiv ℂ s.transMat 0 v) i j) 0 :=
    (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hl
  simp only [transMat_smul] at hn
  have he := hn.unique ((hasDerivAt_pow (s.grade i - s.grade j) (0:ℂ)).mul_const _)
  rw [he]
  generalize s.grade i - s.grade j = k at hgap ⊢
  rcases k with _|_|k
  · simp
  · contradiction
  · simp

private lemma steps_res_zero (a) :
    s.Steps (s.crossMatrix (s.res c a 0)) := by
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · dsimp only at hij
    change s.cross (s.res c a 0) i j = 0
    by_contra h
    have := (s.pureGap_res_zero c a).gap h
    omega
  · rfl
  · rfl

/-- Moment velocity pattern. -/
def drift (x : s.Q → ℂ) (d : (s.Q →₀ ℕ) → ℂ) : s.MomentSequence :=
  fun a k => d a * (-dot a x)^k

lemma mix_drift (x d) :
    s.mix c (s.drift x d) = ∑ a ∈ s.support c, d a • s.res c a (dot a x) := by
  simp only [mix_sum, res_momentLift, ← map_smul]
  rfl

private lemma steps_drift (x d) :
    s.Steps (s.crossMatrix (s.shift x (s.mix c (s.drift x d)))) := by
  simp only [mix_drift, map_sum, map_smul, shift_res, sub_self]
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a _ => ShiftHomog.smul (s.steps_res_zero c a) (d a) hij

private lemma derive_crossMatrix (y : s.Q → ℂ) {f : ℂ → s.MomentSequence} {f' : s.MomentSequence} {z : ℂ}
    (hf : ∀ a ∈ s.support c, ∀ k < s.R, HasDerivAt (fun t => f t a k) (f' a k) z) :
    HasDerivAt (fun t => s.crossMatrix (s.shift y (s.mix c (f t))))
      (s.crossMatrix (s.shift y (s.mix c f'))) z := by
  simp only [mix_sum, momentLift_sum, map_sum, map_smul]
  exact HasDerivAt.fun_sum (fun a ha => HasDerivAt.fun_sum (fun k hk =>
    (hf a ha k (Finset.mem_range.mp hk)).smul_const _))

lemma derive_flagOfMoments_change {x : ℂ → s.Q → ℂ} {f : ℂ → s.MomentSequence} {x' f' z}
    (hx : HasDerivAt x x' z)
    (hf : ∀ a ∈ s.support c, ∀ k < s.R, HasDerivAt (fun t => f t a k) (f' a k) z) :
    HasDerivAt
      (fun t => ((s.flagOfMoments c (x z) (f z))⁻¹ * s.flagOfMoments c (x t) (f t)).val)
      (fderiv ℂ s.transMat 0 x' - s.crossMatrix (s.shift (x z) (s.mix c f'))) z := by
  simp only [flagOfMoments_change, Units.val_mul, val_shear, val_trans, shearMat_eq, map_sub]
  let K (t) := s.crossMatrix (s.shift (x z) (s.mix c (f t)))
  have h₁ := ((s.derive_crossMatrix c (x z) hf).const_sub (K z)).const_add 1
  have h₂ : HasDerivAt (fun t => s.transMat (x t - x z)) (fderiv ℂ s.transMat 0 x') z :=
    (s.analyticAt_transMat 0).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z
      (hx.sub_const (x z)) (sub_self _).symm
  rw [sub_eq_neg_add (fderiv ℂ _ _ _)]
  simpa only [K, sub_self, transMat_zero, mul_one, add_zero, one_mul] using! h₁.fun_mul h₂

lemma steps_flagOfMoments {x : ℂ → s.Q → ℂ} {f : ℂ → s.MomentSequence} {x' z}
    (hx : HasDerivAt x x' z) (d : (s.Q →₀ ℕ) → ℂ)
    (hf : ∀ a ∈ s.support c, ∀ k < s.R,
      HasDerivAt (fun t => f t a k) (d a * (-dot a (x z))^k) z) :
    s.Steps ((s.flagOfMoments c (x z) (f z)).val⁻¹ *
      deriv (fun t => (s.flagOfMoments c (x t) (f t)).val) z) := by
  have h := (s.derive_flagOfMoments_change c hx (f' := s.drift (x z) d) hf).const_mul
    (s.flagOfMoments c (x z) (f z)).val
  simp only [← Units.val_mul, mul_inv_cancel_left] at h
  erw [h.deriv, ← GeneralLinearGroup.coe_inv, ← mul_assoc, Units.inv_mul, one_mul]
  exact ShiftHomog.sub (s.steps_trans _) (s.steps_drift ..)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

end
end
