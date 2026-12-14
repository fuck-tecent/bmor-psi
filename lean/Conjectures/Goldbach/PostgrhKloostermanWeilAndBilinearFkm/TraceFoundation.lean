import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.NAry

section

open Finset

namespace KloostermanWindow

variable {q : ℕ} [NeZero q] [Fact q.Prime]

noncomputable def kernel (s t : ZMod q) : ℂ :=
  ∑ y ∈ univ.filter (fun y : ZMod q => y ≠ 0), ZMod.stdAddChar (s*y+t*y⁻¹)

theorem kernel_swap (s t : ZMod q) : kernel s t = kernel t s := by
  classical
  simp only [kernel, sum_filter]
  apply Fintype.sum_equiv (Equiv.inv (ZMod q))
  intro y
  simp [add_comm]

theorem kernel_scale (s t c : ZMod q) (hc : c ≠ 0) :
    kernel (s*c) t = kernel s (t*c) := by
  classical
  simp only [kernel, sum_filter]
  apply Fintype.sum_equiv (Equiv.mulLeft₀ c hc)
  intro y
  change (if y ≠ 0 then _ else 0) = if c*y ≠ 0 then _ else 0
  by_cases hy : y = 0
  · simp [hy]
  · rw [ite_eq_left hy, ite_eq_left (mul_ne_zero hc hy)]
    congr 1
    change (s*c)*y+t*y⁻¹ = s*(c*y)+(t*c)*(c*y)⁻¹
    field_simp

theorem kernel_nonzero_zero (s : ZMod q) (hs : s ≠ 0) : kernel s 0 = -1 := by
  classical
  have hsum : (∑ x : ZMod q, ZMod.stdAddChar (s*x)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hs)
  have h := Finset.sum_erase_add (s := (univ : Finset (ZMod q)))
      (fun x => ZMod.stdAddChar (s*x)) (mem_univ (0 : ZMod q))
  have he : univ.filter (fun y : ZMod q => y ≠ 0) = univ.erase 0 := by
    ext y
    simp
  rw [hsum] at h
  simp only [mul_zero, AddChar.map_zero_eq_one] at h
  simpa only [kernel, he, zero_mul, add_zero] using (eq_neg_of_add_eq_zero_left h)

theorem kernel_zero_zero : kernel (0 : ZMod q) 0 = (q : ℂ) - 1 := by
  classical
  have he : univ.filter (fun y : ZMod q => y ≠ 0) = univ.erase 0 := by ext y; simp
  have h := Finset.sum_erase_add (s := (univ : Finset (ZMod q)))
      (fun _ => (1 : ℂ)) (mem_univ (0 : ZMod q))
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
  simp only [kernel, he, zero_mul, add_zero, AddChar.map_zero_eq_one, sum_const,
    nsmul_eq_mul, mul_one]
  linear_combination h

theorem kernel_product (s t : ZMod q) :
    kernel (s*t) 1 = kernel s t - if s = 0 ∧ t = 0 then (q : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst t
    rw [mul_zero, kernel_swap 0 1, kernel_nonzero_zero 1 one_ne_zero]
    by_cases hs : s = 0
    · subst s
      rw [kernel_zero_zero]
      simp
    · simp [kernel_nonzero_zero s hs, hs]
  · rw [kernel_scale s 1 t ht]
    simp [ht]

theorem bilinear_correction (a : ZMod q) (ha : a ≠ 0) (A B : ZMod q → ℂ) :
    (∑ s : ZMod q, ∑ t : ZMod q, A s * B t * kernel (a*s*t) 1) =
      (∑ s : ZMod q, ∑ t : ZMod q, A s * B t * kernel (a*s) t) -
        (q : ℂ) * (A 0 * B 0) := by
  classical
  simp_rw [kernel_product, mul_sub, sum_sub_distrib]
  congr 1
  simp only [mul_eq_zero, ha, false_or, mul_ite, mul_zero]
  have h (s : ZMod q) :
      (∑ t : ZMod q, if s = 0 ∧ t = 0 then A s * B t * (q : ℂ) else 0) =
      if s = 0 then A 0 * B 0 * (q : ℂ) else 0 := by
    by_cases hs : s = 0 <;> simp [hs]
  simp_rw [h]
  simp [mul_comm]

end KloostermanWindow

end

section

open Finset
open scoped ComplexConjugate

namespace KloostermanMoment

variable {q : ℕ} [NeZero q] [Fact q.Prime]

def nz (q : ℕ) [NeZero q] : Finset (ZMod q) := univ.filter (· ≠ 0)

theorem char_star (t : ZMod q) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change conj (ZMod.toCircle t : ℂ) = (ZMod.toCircle (-t) : ℂ)
  rw [(ZMod.toCircle (N := q)).map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem complete_char (a : ZMod q) :
    (∑ r : ZMod q, ZMod.stdAddChar (a*r)) = if a = 0 then (q:ℂ) else 0 := by
  simpa only [mul_comm a, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar q)

theorem nz_char (b : ZMod q) :
    (∑ s ∈ nz q, ZMod.stdAddChar (b*s)) = (if b = 0 then (q:ℂ) else 0) - 1 := by
  have he : nz q = univ.erase 0 := by ext x; simp [nz]
  rw [he, ← complete_char]
  have h := sum_erase_add (s := (univ : Finset (ZMod q))) (fun x => ZMod.stdAddChar (b*x))
    (mem_univ (0 : ZMod q))
  simpa only [mul_zero, AddChar.map_zero_eq_one] using (eq_sub_of_add_eq h)

theorem two_scalar_sum (a b c : ZMod q) :
    (∑ s ∈ nz q, ∑ r : ZMod q, ZMod.stdAddChar (s*r*a+s*b+c)) =
      if a = 0 then (q:ℂ) * ((if b = 0 then (q:ℂ) else 0) - 1) *
        ZMod.stdAddChar c else 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    simp only [mul_zero, zero_add, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      ite_true, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
    have h : (∑ s ∈ nz q, ZMod.stdAddChar (s*b)) = (if b = 0 then (q:ℂ) else 0) - 1 := by
      simpa only [mul_comm b] using nz_char b
    rw [h]
    ring
  · rw [ite_eq_right ha]
    refine sum_eq_zero fun s hs => ?_
    have hsa : s*a ≠ 0 := mul_ne_zero (mem_filter.mp hs).2 ha
    have hterm (r : ZMod q) : ZMod.stdAddChar (s*r*a+s*b+c) =
        ZMod.stdAddChar ((s*a)*r) * ZMod.stdAddChar (s*b+c) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hterm]
    rw [← sum_mul, complete_char, ite_eq_right hsa, zero_mul]

noncomputable def linearTrace {X : Type*} [Fintype X] (A B C : X → ZMod q)
    (r s : ZMod q) : ℂ :=
  ∑ x : X, ZMod.stdAddChar (s*r*A x+s*B x+C x)

theorem one_ratio_moment {X : Type*} [Fintype X] (A B C : X → ZMod q) (d : ZMod q) :
    (∑ s ∈ nz q, ∑ r : ZMod q, linearTrace A B C r s * star (linearTrace A B C r (s*d))) =
      ∑ p : X × X, if A p.1 = d*A p.2 then
        (q:ℂ) * ((if B p.1 = d*B p.2 then (q:ℂ) else 0) - 1) *
          ZMod.stdAddChar (C p.1-C p.2) else 0 := by
  classical
  let F := fun (p : X × X) (s r : ZMod q) =>
    ZMod.stdAddChar (s*r*(A p.1-d*A p.2)+s*(B p.1-d*B p.2)+(C p.1-C p.2))
  have hex (s r : ZMod q) :
      linearTrace A B C r s * star (linearTrace A B C r (s*d)) = ∑ p : X × X, F p s r := by
    rw [Fintype.sum_prod_type]
    unfold linearTrace
    rw [star_sum, sum_mul]
    simp only [mul_sum, char_star]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_add_eq_mul]
    dsimp only [F]
    congr 1
    ring
  simp_rw [hex]
  calc
    _ = ∑ s ∈ nz q, ∑ p : X × X, ∑ r : ZMod q, F p s r :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ p : X × X, ∑ s ∈ nz q, ∑ r : ZMod q, F p s r := sum_comm
    _ = _ := by
      refine sum_congr rfl fun p _ => ?_
      simpa only [F, sub_eq_zero] using
        two_scalar_sum (A p.1-d*A p.2) (B p.1-d*B p.2) (C p.1-C p.2)

end KloostermanMoment

end

section

open Finset

namespace KloostermanMoment

/-- Inversion in SL₂ sends 0 and infinity to each other. -/
def projectiveReciprocal {F : Type*} [Field F] [DecidableEq F] : Equiv.Perm (Option F) :=
  let f : Option F → Option F
    | none => some 0
    | some x => if x=0 then none else some (-x⁻¹)
  have hinv : Function.Involutive f := by
    intro z
    cases z with
    | none => simp [f]
    | some x =>
      by_cases hx : x=0
      · simp [f,hx]
      · simp [f,hx]
  ⟨f,f,hinv,hinv⟩

def frequencyShift {F : Type*} [AddGroup F] (u : F) : Equiv.Perm (Option F) :=
  (Equiv.addRight u).optionCongr

variable {p : ℕ} [NeZero p] [Fact p.Prime]

noncomputable def finiteFrequency (m : ZMod p) : Option (ZMod p) → ℂ
  | none => 0
  | some x => ZMod.stdAddChar (-(m*x))

noncomputable def projectiveCoefficient (m n : ZMod p) (g : Equiv.Perm (Option (ZMod p))) : ℂ :=
  ∑ z : Option (ZMod p), star (finiteFrequency m z) * finiteFrequency n (g.symm z)

theorem finiteFrequency_orthogonal (m n : ZMod p) :
    (∑ z : Option (ZMod p), star (finiteFrequency m z) * finiteFrequency n z) =
      if m=n then (p:ℂ) else 0 := by
  have point (x : ZMod p) : star (finiteFrequency m (some x)) * finiteFrequency n (some x) =
      ZMod.stdAddChar ((m-n)*x) := by
    rw [finiteFrequency,finiteFrequency,char_star,← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [Fintype.sum_option]
  simp only [finiteFrequency,star_zero,zero_mul,zero_add] at point ⊢
  simp_rw [point]
  by_cases he : m=n
  · simp [he,ZMod.card]
  · rw [ite_eq_right he]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr he))

theorem finiteFrequency_sum_zero (m : ZMod p) (hm : m≠0) :
    (∑ z : Option (ZMod p), finiteFrequency m z) = 0 := by
  rw [Fintype.sum_option]
  simp only [finiteFrequency,zero_add,← neg_mul]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (neg_ne_zero.mpr hm))

theorem finiteFrequency_shift (m u : ZMod p) (z : Option (ZMod p)) :
    finiteFrequency m (frequencyShift u z) = ZMod.stdAddChar (-(m*u))*finiteFrequency m z := by
  cases z with
  | none => simp [finiteFrequency,frequencyShift]
  | some x =>
    change ZMod.stdAddChar (-(m*(x+u))) = _ * ZMod.stdAddChar (-(m*x))
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring

theorem projectiveCoefficient_reciprocal (m n : ZMod p) :
    projectiveCoefficient m n projectiveReciprocal = KloostermanWindow.kernel m n := by
  rw [projectiveCoefficient,Fintype.sum_option,KloostermanWindow.kernel,Finset.sum_filter]
  have base : star (finiteFrequency m none) * finiteFrequency n
      (projectiveReciprocal.symm none) = 0 := by simp [finiteFrequency]
  rw [base,zero_add]
  refine sum_congr rfl fun x _ => ?_
  have hxval : projectiveReciprocal.symm (some x) =
      (if x=0 then none else some (-x⁻¹)) := rfl
  rw [hxval]
  by_cases hx : x=0
  · simp [hx,finiteFrequency]
  · simp only [ite_eq_right hx,ite_eq_left hx,finiteFrequency,char_star,neg_neg,mul_neg,
      ← AddChar.map_add_eq_mul]

/-- Translation averaging on either side multiplies the actual Kloosterman coefficient
by its two Fourier factors. -/
theorem projectiveCoefficient_translates (m n u v : ZMod p) (g : Equiv.Perm (Option (ZMod p))) :
    projectiveCoefficient m n (frequencyShift u * g * frequencyShift v) =
      ZMod.stdAddChar (m*u+n*v) * projectiveCoefficient m n g := by
  let U := frequencyShift u
  let V := frequencyShift v
  have hinv (x : Option (ZMod p)) : V.symm x = frequencyShift (-v) x := by
    cases x with
    | none => rfl
    | some x =>
      apply V.injective
      rw [V.apply_symm_apply]
      change some x = some ((x + -v) + v)
      simp
  calc
    _ = ∑ z : Option (ZMod p), star (finiteFrequency m (U z)) *
          finiteFrequency n (V.symm (g.symm z)) := by
      unfold projectiveCoefficient
      symm
      refine Fintype.sum_equiv U _ _ fun z => ?_
      change _ = star (finiteFrequency m (U z)) *
        finiteFrequency n (V.symm (g.symm (U.symm (U z))))
      rw [U.symm_apply_apply]
    _ = _ := by
      rw [projectiveCoefficient,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [hinv,show U z=frequencyShift u z from rfl, finiteFrequency_shift,finiteFrequency_shift,
        star_mul',char_star,neg_neg,AddChar.map_add_eq_mul]
      simp only [mul_neg,neg_neg]
      ring

end KloostermanMoment

end

section

open Finset Matrix

namespace KloostermanMoment

variable {p : ℕ} [NeZero p] [Fact p.Prime]

noncomputable def fourierPacket (I : Finset (ZMod p)) (v : ZMod p → ℂ)
    (z : Option (ZMod p)) : ℂ := ∑ m ∈ I, v m * finiteFrequency m z

theorem fourierPacket_zero_mean (I : Finset (ZMod p)) (v : ZMod p → ℂ) (hI : 0∉I) :
    ∑ z : Option (ZMod p), fourierPacket I v z = 0 := by
  unfold fourierPacket
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  rw [←mul_sum,finiteFrequency_sum_zero m (by rintro rfl; exact hI hm),mul_zero]

theorem fourierPacket_pair (I J : Finset (ZMod p)) (v w : ZMod p → ℂ)
    (g : Equiv.Perm (Option (ZMod p))) :
    (∑ z : Option (ZMod p), star (fourierPacket I v z) * fourierPacket J w (g.symm z)) =
      ∑ m ∈ I, ∑ n ∈ J, (star (v m)*w n)*projectiveCoefficient m n g := by
  have expd (z : Option (ZMod p)) :
      star (fourierPacket I v z) * fourierPacket J w (g.symm z) =
      ∑ m ∈ I, ∑ n ∈ J, (star (v m)*w n)*
        (star (finiteFrequency m z)*finiteFrequency n (g.symm z)) := by
    simp only [fourierPacket,star_sum,star_mul',sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  simp_rw [expd]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun n _ => (mul_sum _ _ _).symm

theorem fourierPacket_sq_norm (I : Finset (ZMod p)) (v : ZMod p → ℂ) :
    (∑ z : Option (ZMod p), ‖fourierPacket I v z‖ ^ 2) = (p:ℝ)* ∑ m ∈ I, ‖v m‖^2 := by
  let P := fourierPacket I v
  have hsquare (z : ℂ) : star z*z = (‖z‖^2:ℝ) := by
    rw [mul_comm,Complex.ofReal_pow]
    exact Complex.mul_conj' z
  have h := fourierPacket_pair I I v v (1 : Equiv.Perm (Option (ZMod p)))
  have orth (m n : ZMod p) : projectiveCoefficient m n 1 = if m=n then (p:ℂ) else 0 :=
    finiteFrequency_orthogonal m n
  have diag (m : ZMod p) (hm : m∈I) :
      (∑ n ∈ I, (star (v m)*v n)*(if m=n then (p:ℂ) else 0)) =
        (p:ℂ)*(‖v m‖^2:ℝ) := by
    simp only [mul_ite,mul_zero,sum_ite_eq,ite_eq_left hm,hsquare]
    ring
  simp_rw [orth] at h
  rw [sum_congr rfl diag,←mul_sum] at h
  apply Complex.ofReal_injective
  push_cast
  calc
    (∑ z : Option (ZMod p), (‖P z‖:ℂ)^2) =
        ∑ z : Option (ZMod p), star (P z)*P z := by
      apply sum_congr rfl
      intro z _
      simpa only [Complex.ofReal_pow] using (hsquare (P z)).symm
    _ = _ := by
      have hi (z : Option (ZMod p)) : (1 : Equiv.Perm (Option (ZMod p))).symm z = z := rfl
      simpa only [P,hi,Complex.ofReal_pow] using h

theorem projectiveCoefficient_sum_translates {ι κ : Type*}
    (U : Finset ι) (V : Finset κ) (u : ι → ZMod p) (v : κ → ZMod p) (m n : ZMod p) :
    (∑ i ∈ U, ∑ j ∈ V, projectiveCoefficient m n
      (frequencyShift (u i) * projectiveReciprocal * frequencyShift (v j))) =
      ((∑ i ∈ U, ZMod.stdAddChar (m*u i))*(∑ j ∈ V, ZMod.stdAddChar (n*v j))) *
        KloostermanWindow.kernel m n := by
  simp_rw [projectiveCoefficient_translates,projectiveCoefficient_reciprocal,AddChar.map_add_eq_mul]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul]

end KloostermanMoment

end

section

open scoped Matrix

namespace KloostermanMoment

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The permutation matrix acts on column vectors by pullback along the inverse. -/
def permMatrix (g : Equiv.Perm Ω) : Matrix Ω Ω ℂ :=
  Matrix.permMatrixHom (R := ℂ) g

theorem permMatrix_apply (g : Equiv.Perm Ω) (i j : Ω) :
    permMatrix g i j = if g j = i then 1 else 0 := by
  simp only [permMatrix, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some]
  change (if g.symm i = j then 1 else 0) = _
  exact if_congr (g.symm_apply_eq.trans eq_comm) rfl rfl

theorem permMatrix_mul (g h : Equiv.Perm Ω) :
    permMatrix g * permMatrix h = permMatrix (g * h) :=
  ((Matrix.permMatrixHom (R := ℂ)).map_mul g h).symm

@[simp] theorem permMatrix_conjTranspose (g : Equiv.Perm Ω) :
    (permMatrix g)ᴴ = permMatrix g⁻¹ := by
  simp [permMatrix, Matrix.permMatrixHom_apply]

theorem permMatrix_trace (g : Equiv.Perm Ω) :
    Matrix.trace (permMatrix g) =
      (((Finset.univ.filter fun x => g x = x).card : ℕ) : ℂ) := by
  simp [Matrix.trace, Matrix.diag, permMatrix_apply]

/-- The orthogonal projector onto the constant functions. -/
noncomputable def permAverage : Matrix Ω Ω ℂ :=
  fun _ _ => (Fintype.card Ω : ℂ)⁻¹

noncomputable def centeredPerm (g : Equiv.Perm Ω) : Matrix Ω Ω ℂ :=
  permMatrix g - permAverage

@[simp] theorem permMatrix_mul_permAverage (g : Equiv.Perm Ω) :
    permMatrix g * (permAverage : Matrix Ω Ω ℂ) = permAverage := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix_apply, permAverage, ite_mul, one_mul, zero_mul]
  simp [← g.eq_symm_apply]

@[simp] theorem permAverage_mul_permMatrix (g : Equiv.Perm Ω) :
    (permAverage : Matrix Ω Ω ℂ) * permMatrix g = permAverage := by
  ext i j
  simp [Matrix.mul_apply, permMatrix_apply, permAverage, mul_ite]

omit [DecidableEq Ω] in
@[simp] theorem permAverage_conjTranspose :
    (permAverage : Matrix Ω Ω ℂ)ᴴ = permAverage := by
  ext i j
  simp [permAverage, Matrix.conjTranspose_apply]

variable [Nonempty Ω]

omit [DecidableEq Ω] in
@[simp] theorem permAverage_mul_self :
    (permAverage : Matrix Ω Ω ℂ) * permAverage = permAverage := by
  have hc : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [Matrix.mul_apply, permAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

omit [DecidableEq Ω] in
@[simp] theorem permAverage_trace :
    Matrix.trace (permAverage : Matrix Ω Ω ℂ) = 1 := by
  have hc : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Matrix.trace, Matrix.diag, permAverage, nsmul_eq_mul, hc]

@[simp] theorem centeredPerm_mul (g h : Equiv.Perm Ω) :
    centeredPerm g * centeredPerm h = centeredPerm (g * h) := by
  simp [centeredPerm, sub_mul, mul_sub, permMatrix_mul]

omit [Nonempty Ω] in
@[simp] theorem centeredPerm_conjTranspose (g : Equiv.Perm Ω) :
    (centeredPerm g)ᴴ = centeredPerm g⁻¹ := by
  simp [centeredPerm]

theorem centeredPerm_trace (g : Equiv.Perm Ω) :
    Matrix.trace (centeredPerm g) =
      (((Finset.univ.filter fun x => g x = x).card : ℕ) : ℂ) - 1 := by
  rw [centeredPerm, Matrix.trace_sub, permAverage_trace, permMatrix_trace]

omit [Nonempty Ω] in
noncomputable def weightedCenteredPerm {ι : Type*} (I : Finset ι)
    (g : ι → Equiv.Perm Ω) (σ : ι → ℝ) : Matrix Ω Ω ℂ :=
  ∑ i ∈ I, (σ i : ℂ) • centeredPerm (g i)

omit [DecidableEq Ω] [Nonempty Ω] in
private theorem four_matrix_sums {ι : Type*} (I : Finset ι)
    (P Q R S : ι → Matrix Ω Ω ℂ) :
    (∑ i ∈ I, P i) * (∑ j ∈ I, Q j) * (∑ k ∈ I, R k) * (∑ l ∈ I, S l) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, P i * Q j * R k * S l := by
  simp only [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum I Q (P i), Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum I R (P i * Q j), Matrix.sum_mul]
  simp only [Matrix.mul_sum]

theorem trace_weightedCenteredPerm_fourth {ι : Type*} (I : Finset ι)
    (g : ι → Equiv.Perm Ω) (σ : ι → ℝ) :
    let A := weightedCenteredPerm I g σ
    Matrix.trace ((A * Aᴴ) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
        ((σ i : ℂ) * σ j * σ k * σ l) *
        ((((Finset.univ.filter fun x => (g i * (g j)⁻¹ * g k * (g l)⁻¹) x = x).card :
          ℕ) : ℂ) - 1) := by
  dsimp only [weightedCenteredPerm]
  simp only [pow_two, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal,
    centeredPerm_conjTranspose, ← mul_assoc]
  rw [four_matrix_sums]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, centeredPerm_mul,
    Matrix.trace_sum, Matrix.trace_smul, centeredPerm_trace, smul_eq_mul,
    mul_comm, mul_left_comm, mul_assoc]

private theorem norm_sum_mul_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  calc
    _ ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => a i * b i)) 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)

omit [Nonempty Ω] in
/-- The fourth moment bound for one pair of complex vectors, with squared Euclidean norms
written as sums. -/
theorem matrix_pair_fourth_le_trace (A : Matrix Ω Ω ℂ) (v w : Ω → ℂ) :
    ‖star v ⬝ᵥ (A *ᵥ w)‖ ^ 4 ≤
      (∑ i, ‖v i‖ ^ 2) ^ 2 * (∑ i, ‖w i‖ ^ 2) ^ 2 *
        (Matrix.trace ((A * Aᴴ) ^ 2)).re := by
  let z := star v ᵥ* A
  let G := A * Aᴴ
  have hz : ((∑ j, ‖z j‖ ^ 2 : ℝ) : ℂ) = z ⬝ᵥ star z := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' (z j)).symm
  have henergy : z ⬝ᵥ star z = ∑ p : Ω × Ω, (star (v p.1) * v p.2) * G p.1 p.2 := by
    dsimp only [z]
    rw [Matrix.star_vecMul, star_star, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.mul_sum, Pi.star_apply]
    change ∑ i, ∑ j, star (v i) * (G i j * v j) = _
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hv :
      (∑ p : Ω × Ω, ‖star (v p.1) * v p.2‖ ^ 2) = (∑ i, ‖v i‖ ^ 2) ^ 2 := by
    simp only [← Finset.univ_product_univ, Finset.sum_product, norm_mul, norm_star, mul_pow]
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hgram : (∑ j, ‖z j‖ ^ 2) ^ 2 ≤
      (∑ i, ‖v i‖ ^ 2) ^ 2 * ∑ p : Ω × Ω, ‖G p.1 p.2‖ ^ 2 := by
    have hn : 0 ≤ ∑ j, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm : ‖z ⬝ᵥ star z‖ = ∑ j, ‖z j‖ ^ 2 := by
      rw [← hz, Complex.norm_real, Real.norm_of_nonneg hn]
    rw [← hnorm, henergy, ← hv]
    exact norm_sum_mul_sq_le (fun p : Ω × Ω => star (v p.1) * v p.2)
      (fun p => G p.1 p.2)
  have htrace : (Matrix.trace (G ^ 2)).re = ∑ p : Ω × Ω, ‖G p.1 p.2‖ ^ 2 := by
    have hG : Gᴴ = G := by simp [G, Matrix.conjTranspose_mul]
    calc
      (Matrix.trace (G ^ 2)).re = (Matrix.trace (G * Gᴴ)).re := by rw [pow_two, hG]
      _ = _ := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum, ← Finset.univ_product_univ, Finset.sum_product, Complex.star_def,
          Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hpair : ‖star v ⬝ᵥ (A *ᵥ w)‖ ^ 2 ≤ (∑ j, ‖z j‖ ^ 2) * ∑ j, ‖w j‖ ^ 2 := by
    rw [Matrix.dotProduct_mulVec]
    exact norm_sum_mul_sq_le z w
  calc
    _ = (‖star v ⬝ᵥ (A *ᵥ w)‖ ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ ((∑ j, ‖z j‖ ^ 2) * ∑ j, ‖w j‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hpair 2
    _ ≤ ((∑ i, ‖v i‖ ^ 2) ^ 2 * ∑ p : Ω × Ω, ‖G p.1 p.2‖ ^ 2) *
          (∑ j, ‖w j‖ ^ 2) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hgram (sq_nonneg _)
    _ = _ := by rw [← htrace]; ac_rfl

end KloostermanMoment

end

section

open Finset Matrix
open scoped Matrix

namespace KloostermanMoment

variable {p : ℕ} [NeZero p] [Fact p.Prime]

def smoothingPerm (z : ZMod p × ZMod p) : Equiv.Perm (Option (ZMod p)) :=
  frequencyShift z.1 * projectiveReciprocal * frequencyShift z.2

noncomputable def smoothingMatrix (U V : Finset (ZMod p)) : Matrix (Option (ZMod p)) (Option (ZMod p)) ℂ :=
  weightedCenteredPerm (U ×ˢ V) smoothingPerm (fun _ => 1)

noncomputable def windowProfile (U : Finset (ZMod p)) (m : ZMod p) : ℂ :=
  ∑ u ∈ U, ZMod.stdAddChar (m*u)

theorem centeredPerm_mulVec_of_zero_mean {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (g : Equiv.Perm Ω) (w : Ω → ℂ) (hw : ∑ i, w i=0) (z : Ω) :
    (centeredPerm g *ᵥ w) z = w (g.symm z) := by
  unfold centeredPerm
  rw [Matrix.sub_mulVec]
  have hav : (permAverage *ᵥ w) z = 0 := by
    change (∑ j : Ω, (Fintype.card Ω:ℂ)⁻¹ * w j) = 0
    rw [← mul_sum,hw,mul_zero]
  simp only [Pi.sub_apply,hav,sub_zero]
  change (∑ j : Ω, permMatrix g z j * w j) = _
  simp only [permMatrix_apply,← g.eq_symm_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true]

theorem smoothed_fourier_pair (I J U V : Finset (ZMod p)) (b c : ZMod p → ℂ) (hJ : 0∉J) :
    star (fourierPacket I b) ⬝ᵥ (smoothingMatrix U V *ᵥ fourierPacket J c) =
      ∑ m ∈ I, ∑ n ∈ J, (star (b m)*c n)*
        (windowProfile U m*windowProfile V n)*KloostermanWindow.kernel m n := by
  let f := fourierPacket I b
  let w := fourierPacket J c
  have hw := fourierPacket_zero_mean J c hJ
  have pair (z : ZMod p × ZMod p) :
      (star f ⬝ᵥ (centeredPerm (smoothingPerm z) *ᵥ w)) =
      ∑ m ∈ I, ∑ n ∈ J, (star (b m)*c n)*projectiveCoefficient m n (smoothingPerm z) := by
    simp only [dotProduct,Pi.star_apply,centeredPerm_mulVec_of_zero_mean _ w hw]
    exact fourierPacket_pair I J b c (smoothingPerm z)
  have smat : smoothingMatrix U V = ∑ z ∈ U×ˢV, centeredPerm (smoothingPerm z) := by
    simp [smoothingMatrix,weightedCenteredPerm]
  change (star f ⬝ᵥ (smoothingMatrix U V *ᵥ w)) = _
  rw [smat,Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [pair]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [←mul_sum,sum_product]
  have hco := projectiveCoefficient_sum_translates U V id id m n
  change _ = (star (b m)*c n)*(windowProfile U m*windowProfile V n)*_
  rw [show (∑ x ∈ U, ∑ y ∈ V, projectiveCoefficient m n (smoothingPerm (x,y))) =
      (windowProfile U m*windowProfile V n)*KloostermanWindow.kernel m n from hco]
  ring

/-- A deterministic four-step spectral bound for arbitrary primal complex weights. -/
theorem smoothing_packet_bound (I J U V : Finset (ZMod p)) (b c : ZMod p → ℂ)
    (hJ : 0∉J) :
    ‖∑ m ∈ I, ∑ n ∈ J, (star (b m)*c n)*(windowProfile U m*windowProfile V n)*
       KloostermanWindow.kernel m n‖^4 ≤
      ((p:ℝ)* ∑ m ∈ I, ‖b m‖^2)^2 * ((p:ℝ)* ∑ n ∈ J, ‖c n‖^2)^2 *
      (Matrix.trace ((smoothingMatrix U V * (smoothingMatrix U V)ᴴ)^2)).re := by
  rw [←smoothed_fourier_pair I J U V b c hJ,←fourierPacket_sq_norm I b,←fourierPacket_sq_norm J c]
  exact matrix_pair_fourth_le_trace _ _ _

end KloostermanMoment

end

section

namespace KloostermanProof

open Finset Matrix

variable {F : Type*} [Field F]

/-- The stationary coordinates of the tuple `(a,b,c,d)`. -/
def traceProjectionCoords (A : F × F × F × F) : F × F :=
  (A.2.2.2, A.2.1 - A.2.2.1)

variable [Fintype F] [DecidableEq F]

def traceProjectionDetOne (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Finset (F × F × F × F) :=
  univ.filter fun A => A.1 * A.2.2.2 - A.2.1 * A.2.2.1 = 1

def traceProjectionFiber (x y : F) : Finset (F × F × F × F) :=
  (traceProjectionDetOne F).filter fun A => traceProjectionCoords A = (x, y)

def traceQuadraticFiber (y : F) : Finset F :=
  univ.filter fun c => c ^ 2 + y * c + 1 = 0

theorem mem_traceProjectionFiber_iff (A : F × F × F × F) (x y : F) :
    A ∈ traceProjectionFiber x y ↔
      A.1 * A.2.2.2 - A.2.1 * A.2.2.1 = 1 ∧ A.2.2.2 = x ∧ A.2.1 - A.2.2.1 = y := by
  simp [traceProjectionFiber, traceProjectionDetOne, traceProjectionCoords]

/-- For nonzero bottom-right entry, the lower-left entry alone parametrizes the fiber. -/
def traceProjectionFiberEquivNonzero (x y : F) (hx : x ≠ 0) : ↥(traceProjectionFiber x y) ≃ F where
  toFun A := A.1.2.2.1
  invFun c := ⟨((1 + (y + c) * c) / x, y + c, c, x), by
    refine (mem_traceProjectionFiber_iff _ _ _).mpr ⟨?_, rfl, ?_⟩
    · change ((1 + (y + c) * c) / x) * x - (y + c) * c = 1
      rw [div_mul_cancel₀ _ hx]
      ring
    · change y + c - c = y
      ring⟩
  left_inv A := by
    obtain ⟨⟨a,b,c,d⟩, hA⟩ := A
    obtain ⟨hd, hdx, hbc⟩ := (mem_traceProjectionFiber_iff _ _ _).mp hA
    change a * d - b * c = 1 at hd
    change d = x at hdx
    change b - c = y at hbc
    have hb : y + c = b := by linear_combination -hbc
    have ha : (1 + (y + c) * c) / x = a := by
      apply (div_eq_iff hx).mpr
      rw [hb, ← hdx]
      linear_combination -hd
    exact Subtype.ext (Prod.ext ha (Prod.ext hb (Prod.ext rfl hdx.symm)))
  right_inv _ := rfl

/-- When the bottom-right entry is zero, the upper-left entry is free and the quadratic controls
the lower-left entry. -/
def traceProjectionFiberEquivZero (y : F) :
    ↥(traceProjectionFiber (0 : F) y) ≃ F × ↥(traceQuadraticFiber y) where
  toFun A := (A.1.1, ⟨A.1.2.2.1, by
    obtain ⟨hd, hx, hy⟩ := (mem_traceProjectionFiber_iff _ _ _).mp A.2
    have hb : A.1.2.1 = y + A.1.2.2.1 := by linear_combination hy
    rw [hx, hb] at hd
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    linear_combination -hd⟩)
  invFun B := ⟨(B.1, y + B.2.1, B.2.1, 0), by
    refine (mem_traceProjectionFiber_iff _ _ _).mpr ⟨?_, rfl, ?_⟩
    · change B.1 * 0 - (y + B.2.1) * B.2.1 = 1
      linear_combination -(mem_filter.mp B.2.2).2
    · change y + B.2.1 - B.2.1 = y
      ring⟩
  left_inv A := by
    obtain ⟨⟨a,b,c,d⟩, hA⟩ := A
    obtain ⟨_, hd, hbc⟩ := (mem_traceProjectionFiber_iff _ _ _).mp hA
    change b - c = y at hbc
    have hb : y + c = b := by linear_combination -hbc
    exact Subtype.ext (Prod.ext rfl (Prod.ext hb (Prod.ext rfl hd.symm)))
  right_inv _ := rfl

theorem traceQuadraticFiber_card (hF : ringChar F ≠ 2) (y : F) :
    ((traceQuadraticFiber y).card : ℤ) = 1 + quadraticChar F (y ^ 2 - 4) := by
  have htwo := Ring.two_ne_zero hF
  have hfour : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero htwo htwo
  let T := ({z : F | z ^ 2 = y ^ 2 - 4}).toFinset
  let e : F ≃ F := (Equiv.mulLeft₀ 2 htwo).trans (Equiv.addRight y)
  have ee : ↥(traceQuadraticFiber y) ≃ ↥T := by
    refine e.subtypeEquiv (fun c => ?_)
    simp only [traceQuadraticFiber, T, mem_filter, mem_univ, true_and, Set.mem_toFinset,
      Set.mem_ofPred_eq]
    change c ^ 2 + y * c + 1 = 0 ↔ (2 * c + y) ^ 2 = y ^ 2 - 4
    constructor
    · intro h
      linear_combination 4 * h
    · intro h
      apply mul_left_cancel₀ hfour
      linear_combination h
  have hc : (traceQuadraticFiber y).card = T.card := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr ee)
  rw [hc]
  simpa only [T, add_comm] using quadraticChar_card_sqrts hF (y ^ 2 - 4)

theorem traceProjectionFiber_card_of_ne_zero (x y : F) (hx : x ≠ 0) :
    (traceProjectionFiber x y).card = Fintype.card F := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (traceProjectionFiberEquivNonzero x y hx)

theorem traceProjectionFiber_card_zero (y : F) :
    (traceProjectionFiber (0 : F) y).card = Fintype.card F * (traceQuadraticFiber y).card := by
  simpa only [Fintype.card_prod, Fintype.card_coe] using
    Fintype.card_congr (traceProjectionFiberEquivZero y)

theorem traceProjectionFiber_card (hF : ringChar F ≠ 2) (x y : F) :
    ((traceProjectionFiber x y).card : ℤ) =
      (Fintype.card F : ℤ) * (1 + if x = 0 then quadraticChar F (y ^ 2 - 4) else 0) := by
  by_cases hx : x = 0
  · subst x
    rw [ite_eq_left rfl, traceProjectionFiber_card_zero, Nat.cast_mul, traceQuadraticFiber_card hF]
  · rw [ite_eq_right hx, add_zero, mul_one, traceProjectionFiber_card_of_ne_zero x y hx]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem traceProjectionFiber_card_zmod {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (x y : ZMod p) :
    ((traceProjectionFiber x y).card : ℤ) =
      (p : ℤ) * (1 + if x = 0 then quadraticChar (ZMod p) (y ^ 2 - 4) else 0) := by
  have hp' : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simpa only [ZMod.card] using traceProjectionFiber_card hp' x y

omit [Field F] [Fintype F] [DecidableEq F] in
def traceProjectionEntries (A : Matrix (Fin 2) (Fin 2) F) : F × F × F × F :=
  (A 0 0, A 0 1, A 1 0, A 1 1)

theorem traceProjection_mem_detOne_matrix (A : Matrix (Fin 2) (Fin 2) F) :
    traceProjectionEntries A ∈ traceProjectionDetOne F ↔ Matrix.det A = 1 := by
  simp [traceProjectionEntries, traceProjectionDetOne, Matrix.det_fin_two]

omit [Fintype F] [DecidableEq F] in
theorem traceProjection_mul_continuant (A : Matrix (Fin 2) (Fin 2) F) (h : F) :
    Matrix.trace (A * !![0, -1; 1, h]) =
      (traceProjectionCoords (traceProjectionEntries A)).2 +
        h * (traceProjectionCoords (traceProjectionEntries A)).1 := by
  rw [Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, traceProjectionCoords, traceProjectionEntries]
  ring

/-- Sum over determinant-one tuples by the stationary coordinates. -/
theorem traceProjectionDetOne_sum_fibers {R : Type*} [AddCommMonoid R] (f : F × F → R) :
    (∑ A ∈ traceProjectionDetOne F, f (traceProjectionCoords A)) =
      ∑ xy : F × F, (traceProjectionFiber xy.1 xy.2).card • f xy := by
  calc
    _ = ∑ xy : F × F,
        ∑ _A ∈ (traceProjectionDetOne F).filter (fun A => traceProjectionCoords A = xy), f xy :=
      (sum_fiberwise_of_maps_to' (g := traceProjectionCoords) (fun _ _ => mem_univ _) f).symm
    _ = _ := by
      refine sum_congr rfl (fun xy _ => ?_)
      rw [sum_const]
      rfl

end KloostermanProof

end

section

namespace KloostermanProof

open Finset

variable {F : Type*} [Field F]

/-- The right-associated triple is the outer, middle, and outer step. -/
def threeStepCoords (w : F × F × F) : F × F :=
  (w.1 * w.2.1 * w.2.2 - w.1 - w.2.2, 2 - w.2.1 * (w.1 + w.2.2))

theorem threeStepCoords_eq_matrix (a b c : F) :
    traceProjectionCoords (traceProjectionEntries
      (!![0, -1; 1, a] * !![0, -1; 1, b] * !![0, -1; 1, c])) =
      threeStepCoords (a, b, c) := by
  apply Prod.ext <;>
    simp [traceProjectionCoords, traceProjectionEntries, threeStepCoords, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- The words use the window `X` at each outer step and `Y` at the middle step. -/
def threeStepWords (X Y : Finset F) : Finset (F × F × F) :=
  X ×ˢ (Y ×ˢ X)

omit [Field F] in
theorem threeStepWords_card (X Y : Finset F) :
    (threeStepWords X Y).card = X.card ^ 2 * Y.card := by
  simp only [threeStepWords, card_product]
  ring

variable [DecidableEq F]

def threeStepFiber (X Y : Finset F) (xy : F × F) : Finset (F × F × F) :=
  (threeStepWords X Y).filter (fun w => threeStepCoords w = xy)

/-- The intermediate product is the middle step times the sum of the outer steps. -/
def threeStepProductFiber (X Y : Finset F) (s : F) : Finset (F × F) :=
  (Y ×ˢ Finset.image₂ (· + ·) X X).filter (fun bt => bt.1 * bt.2 = s)

private def threeStepMiddleSum (w : F × F × F) : F × F :=
  (w.2.1, w.1 + w.2.2)

private theorem threeStepMiddleSum_mem (X Y : Finset F) (x y : F) (w : F × F × F)
    (hw : w ∈ threeStepFiber X Y (x, y)) :
    threeStepMiddleSum w ∈ threeStepProductFiber X Y (2 - y) := by
  obtain ⟨hwindow, hcoords⟩ := mem_filter.mp hw
  obtain ⟨ha, hb, hc⟩ := by simpa only [threeStepWords, mem_product] using hwindow
  have hy : 2 - w.2.1 * (w.1 + w.2.2) = y := congrArg Prod.snd hcoords
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, mem_image₂.mpr ⟨_, ha, _, hc, rfl⟩⟩,
    by dsimp [threeStepMiddleSum]; linear_combination -hy⟩

omit [DecidableEq F] in
private theorem threeStep_eq_or_swap {a b c a' b' c' : F}
    (hb : b ≠ 0) (hbt : threeStepMiddleSum (a, b, c) = threeStepMiddleSum (a', b', c'))
    (hxy : threeStepCoords (a, b, c) = threeStepCoords (a', b', c')) :
    (a, b, c) = (a', b', c') ∨ (a, b, c) = (c', b', a') := by
  have hb' : b = b' := congrArg Prod.fst hbt
  subst b'
  have hsum : a + c = a' + c' := congrArg Prod.snd hbt
  have hx : a * b * c - a - c = a' * b * c' - a' - c' := congrArg Prod.fst hxy
  have hprod : a * c = a' * c' := by
    apply mul_left_cancel₀ hb
    linear_combination hx + hsum
  have hzero : (a - a') * (a - c') = 0 := by
    linear_combination a * hsum - hprod
  rcases mul_eq_zero.mp hzero with ha | ha
  · have h : a = a' := sub_eq_zero.mp ha
    subst a'
    have hc : c = c' := add_left_cancel hsum
    subst c'
    exact Or.inl rfl
  · have h : a = c' := sub_eq_zero.mp ha
    subst c'
    have hc : c = a' := by linear_combination hsum
    subst a'
    exact Or.inr rfl

theorem threeStepFiber_card_le_two_mul (X Y : Finset F) (x y : F) (hy : y ≠ 2) :
    (threeStepFiber X Y (x, y)).card ≤ 2 * (threeStepProductFiber X Y (2 - y)).card := by
  let W := threeStepFiber X Y (x, y)
  let P := threeStepProductFiber X Y (2 - y)
  have hpart (bt : F × F) (hbt : bt ∈ P) :
      (W.filter (fun w => threeStepMiddleSum w = bt)).card ≤ 2 := by
    let T := W.filter (fun w => threeStepMiddleSum w = bt)
    have hb : bt.1 ≠ 0 := by
      have hs : bt.1 * bt.2 = 2 - y := (mem_filter.mp hbt).2
      intro hz
      rw [hz, zero_mul, eq_comm, sub_eq_zero] at hs
      exact hy hs.symm
    by_cases ht : T.Nonempty
    · obtain ⟨w₀, hw₀⟩ := ht
      have hsub : T ⊆ {w₀, (w₀.2.2, w₀.2.1, w₀.1)} := by
        rintro ⟨a, b, c⟩ hw
        obtain ⟨hw, hpair⟩ := mem_filter.mp hw
        obtain ⟨hw₀, hpair₀⟩ := mem_filter.mp hw₀
        have hb' : b ≠ 0 := by
          have he : b = bt.1 := congrArg Prod.fst hpair
          rwa [he]
        obtain ⟨a', b', c'⟩ := w₀
        have hab := threeStep_eq_or_swap hb' (hpair.trans hpair₀.symm)
          ((mem_filter.mp hw).2.trans (mem_filter.mp hw₀).2.symm)
        simpa only [mem_insert, mem_singleton] using hab
      exact (card_le_card hsub).trans card_le_two
    · change T.card ≤ 2
      simp [not_nonempty_iff_eq_empty.mp ht]
  calc
    W.card = ∑ bt ∈ P, (W.filter (fun w => threeStepMiddleSum w = bt)).card := by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using
        (sum_fiberwise_of_maps_to' (g := threeStepMiddleSum)
          (threeStepMiddleSum_mem X Y x y) (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _bt ∈ P, 2 := sum_le_sum hpart
    _ = 2 * P.card := by simp [mul_comm]

theorem threeStepFiber_card_le (X Y : Finset F) (K : ℕ)
    (hK : ∀ s ≠ 0, (threeStepProductFiber X Y s).card ≤ K)
    (x y : F) (hy : y ≠ 2) :
    (threeStepFiber X Y (x, y)).card ≤ 2 * K :=
  (threeStepFiber_card_le_two_mul X Y x y hy).trans
    (Nat.mul_le_mul_left 2 (hK _ (sub_ne_zero.mpr (Ne.symm hy))))

/-- The exceptional layer is covered by words with zero middle step or opposite outer steps. -/
theorem threeStepExceptional_card_le (X Y : Finset F) :
    ((threeStepWords X Y).filter (fun w => (threeStepCoords w).2 = 2)).card ≤
      X.card ^ 2 + X.card * Y.card := by
  let E₀ := (X ×ˢ X).image (fun ac : F × F => (ac.1, (0 : F), ac.2))
  let E₁ := (X ×ˢ Y).image (fun ab : F × F => (ab.1, ab.2, -ab.1))
  have hsub : (threeStepWords X Y).filter (fun w => (threeStepCoords w).2 = 2) ⊆ E₀ ∪ E₁ := by
    rintro ⟨a, b, c⟩ hw
    obtain ⟨hwindow, hcoords⟩ := mem_filter.mp hw
    obtain ⟨ha, hb, hc⟩ := by simpa only [threeStepWords, mem_product] using hwindow
    have hm : b * (a + c) = 0 := by
      change 2 - b * (a + c) = 2 at hcoords
      linear_combination -hcoords
    rcases mul_eq_zero.mp hm with h | h
    · subst b
      exact mem_union_left _ (mem_image.mpr ⟨(a, c), mem_product.mpr ⟨ha, hc⟩, rfl⟩)
    · have hc' : c = -a := by linear_combination h
      subst c
      exact mem_union_right _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  calc
    _ ≤ (E₀ ∪ E₁).card := card_le_card hsub
    _ ≤ E₀.card + E₁.card := card_union_le E₀ E₁
    _ ≤ X.card ^ 2 + X.card * Y.card := by
      simpa only [E₀, E₁, pow_two, ← card_product] using
        (add_le_add (card_image_le (s := X ×ˢ X)) (card_image_le (s := X ×ˢ Y)))

theorem threeStepFiber_sum_card (X Y : Finset F) [Fintype F] :
    (∑ xy : F × F, (threeStepFiber X Y xy).card) = X.card ^ 2 * Y.card := by
  rw [← threeStepWords_card X Y]
  simpa only [threeStepFiber, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using
    (sum_fiberwise_of_maps_to' (g := threeStepCoords)
      (fun _ (_ : _ ∈ threeStepWords X Y) => mem_univ _) (fun _ => (1 : ℕ)))

/-- The exceptional projected mass is the number of words in the exceptional layer. -/
theorem threeStepFiber_exceptional_sum_card_le (X Y : Finset F) [Fintype F] :
    (∑ x : F, (threeStepFiber X Y (x, 2)).card) ≤ X.card ^ 2 + X.card * Y.card := by
  let E := (threeStepWords X Y).filter (fun w => (threeStepCoords w).2 = 2)
  have hf (x : F) :
      E.filter (fun w => (threeStepCoords w).1 = x) = threeStepFiber X Y (x, 2) := by
    ext w
    simp only [E, threeStepFiber, mem_filter, Prod.ext_iff]
    exact ⟨fun ⟨⟨hw, hy⟩, hx⟩ => ⟨hw, hx, hy⟩, fun ⟨hw, hx, hy⟩ => ⟨⟨hw, hy⟩, hx⟩⟩
  have hcount : (∑ x : F, (E.filter (fun w => (threeStepCoords w).1 = x)).card) = E.card := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using
      (sum_fiberwise_of_maps_to' (g := fun w => (threeStepCoords w).1)
        (fun _ (_ : _ ∈ E) => mem_univ _) (fun _ => (1 : ℕ)))
  simpa only [hf] using hcount.le.trans (threeStepExceptional_card_le X Y)

/-- Each ordinary fiber contributes at most its cardinality times the uniform ordinary bound. -/
theorem threeStepFiber_regular_sum_sq_le (X Y : Finset F) [Fintype F] (K : ℕ)
    (hK : ∀ s ≠ 0, (threeStepProductFiber X Y s).card ≤ K) :
    (∑ xy ∈ Finset.univ.filter (fun xy : F × F => xy.2 ≠ 2), (threeStepFiber X Y xy).card ^ 2)
      ≤ 2 * K * (X.card ^ 2 * Y.card) := by
  let U := Finset.univ.filter (fun xy : F × F => xy.2 ≠ 2)
  calc
    _ ≤ ∑ xy ∈ U, (2 * K) * (threeStepFiber X Y xy).card := by
      refine sum_le_sum (fun xy hxy => ?_)
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (threeStepFiber_card_le X Y K hK xy.1 xy.2
        (mem_filter.mp hxy).2)
    _ = 2 * K * ∑ xy ∈ U, (threeStepFiber X Y xy).card := by rw [mul_sum]
    _ ≤ 2 * K * ∑ xy : F × F, (threeStepFiber X Y xy).card :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    _ = _ := by rw [threeStepFiber_sum_card]

end KloostermanProof

end

section

namespace KloostermanProof

open Finset

variable {F : Type*} [Field F]

/-- Four continuant steps. The right-associated tuple is ordered as `a,b,c,d`. -/
def fourStepMatrix (w : F × F × F × F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -1; 1, w.1] * !![0, -1; 1, w.2.1] * !![0, -1; 1, w.2.2.1] *
    !![0, -1; 1, w.2.2.2]

theorem fourStepMatrix_eq_entries (a b c d : F) :
    fourStepMatrix (a, b, c, d) =
      !![1 - b * c, b + d * (1 - b * c);
        a * b * c - a - c, 1 - a * b + d * (a * b * c - a - c)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourStepMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem fourStepMatrix_det (w : F × F × F × F) : (fourStepMatrix w).det = 1 := by
  simp only [fourStepMatrix, Matrix.det_mul]
  simp [Matrix.det_fin_two]

/-- For either scalar center, its middle pair determines both outer steps. -/
theorem fourStepMatrix_scalar_iff (a b c d e : F) :
    fourStepMatrix (a, b, c, d) = e • (1 : Matrix (Fin 2) (Fin 2) F) ↔
      e ^ 2 = 1 ∧ b * c = 1 - e ∧ a = -e * c ∧ d = -e * b := by
  constructor
  · intro he
    have hdet := fourStepMatrix_det (a, b, c, d)
    rw [he] at hdet
    have he2 : e ^ 2 = 1 := by simpa [Matrix.det_fin_two, pow_two] using hdet
    have htl : 1 - b * c = e := by
      simpa [fourStepMatrix_eq_entries] using congrArg (fun M => M 0 0) he
    have htr : b + d * e = 0 := by
      simpa [fourStepMatrix_eq_entries, htl] using congrArg (fun M => M 0 1) he
    have hbl : a * b * c - a - c = 0 := by
      simpa [fourStepMatrix_eq_entries] using congrArg (fun M => M 1 0) he
    have hc : c = -e * a := by linear_combination -hbl - a * htl
    exact ⟨he2, by linear_combination -htl, by linear_combination e * hc - a * he2,
      by linear_combination e * htr - d * he2⟩
  · rintro ⟨he2, hbc, ha, hd⟩
    have htl : 1 - b * c = e := by linear_combination -hbc
    have htr : b + d * e = 0 := by
      rw [hd]
      linear_combination -b * he2
    have hbl : a * b * c - a - c = 0 := by
      calc
        _ = a * (b * c) - a - c := by ring
        _ = 0 := by
          rw [hbc, ha]
          linear_combination c * he2
    have hbr : 1 - a * b = e := by
      rw [ha]
      calc
        _ = 1 + e * (b * c) := by ring
        _ = e := by
          rw [hbc]
          linear_combination -he2
    rw [fourStepMatrix_eq_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [htl, htr, hbl, hbr]

omit [Field F] in
def fourStepWords (X Y : Finset F) : Finset (F × F × F × F) :=
  X ×ˢ (Y ×ˢ (X ×ˢ Y))

variable [DecidableEq F]

def fourStepCenterFiber (X Y : Finset F) (e : F) : Finset (F × F × F × F) :=
  (fourStepWords X Y).filter (fun w => fourStepMatrix w = e • (1 : Matrix (Fin 2) (Fin 2) F))

def fourStepMiddleProductFiber (X Y : Finset F) (s : F) : Finset (F × F) :=
  (Y ×ˢ X).filter (fun bc => bc.1 * bc.2 = s)

/-- Each scalar matrix is tested against the scalar given by its top-left entry. -/
def fourStepScalarWords (X Y : Finset F) : Finset (F × F × F × F) :=
  (fourStepWords X Y).filter
    (fun w => fourStepMatrix w = fourStepMatrix w 0 0 • (1 : Matrix (Fin 2) (Fin 2) F))

theorem fourStepScalarWords_eq_union (X Y : Finset F) :
    fourStepScalarWords X Y = fourStepCenterFiber X Y 1 ∪ fourStepCenterFiber X Y (-1) := by
  ext w
  obtain ⟨a, b, c, d⟩ := w
  simp only [fourStepScalarWords, fourStepCenterFiber, mem_union, mem_filter]
  constructor
  · rintro ⟨hw, hm⟩
    have hsq := ((fourStepMatrix_scalar_iff a b c d _).mp hm).1
    have he := sq_eq_one_iff.mp hsq
    rcases he with h | h
    · rw [h] at hm
      exact Or.inl ⟨hw, hm⟩
    · rw [h] at hm
      exact Or.inr ⟨hw, hm⟩
  · intro hmem
    have h (e : F) (hw : (a, b, c, d) ∈ fourStepWords X Y)
        (hm : fourStepMatrix (a, b, c, d) = e • (1 : Matrix (Fin 2) (Fin 2) F)) :
        (a, b, c, d) ∈ fourStepWords X Y ∧
          fourStepMatrix (a, b, c, d) = fourStepMatrix (a, b, c, d) 0 0 •
            (1 : Matrix (Fin 2) (Fin 2) F) := by
      have htl : fourStepMatrix (a, b, c, d) 0 0 = e := by
        simpa using congrArg (fun M => M 0 0) hm
      exact ⟨hw, htl.symm ▸ hm⟩
    exact hmem.elim (fun he => h 1 he.1 he.2) (fun he => h (-1) he.1 he.2)

theorem fourStepCenterFiber_card_le_product (X Y : Finset F) (e : F) :
    (fourStepCenterFiber X Y e).card ≤ (fourStepMiddleProductFiber X Y (1 - e)).card := by
  refine card_le_card_of_injOn (fun w : F × F × F × F => (w.2.1, w.2.2.1)) ?_ ?_
  · rintro ⟨a, b, c, d⟩ hw
    obtain ⟨hw, hm⟩ := mem_filter.mp hw
    have hbc := ((fourStepMatrix_scalar_iff a b c d e).mp hm).2.1
    obtain ⟨_, hb, hc, _⟩ := by simpa only [fourStepWords, mem_product] using hw
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, hc⟩, hbc⟩
  · rintro ⟨a, b, c, d⟩ hw ⟨a', b', c', d'⟩ hw' hmiddle
    change (b, c) = (b', c') at hmiddle
    obtain ⟨hb, hc⟩ := Prod.mk.inj hmiddle
    subst b'
    subst c'
    obtain ⟨_, _, ha, hd⟩ := (fourStepMatrix_scalar_iff a b c d e).mp (mem_filter.mp hw).2
    obtain ⟨_, _, ha', hd'⟩ := (fourStepMatrix_scalar_iff a' b c d' e).mp (mem_filter.mp hw').2
    rw [ha, hd, ha', hd']

theorem fourStepCenterFiber_one_card_le (X Y : Finset F) :
    (fourStepCenterFiber X Y 1).card ≤ X.card + Y.card := by
  apply (fourStepCenterFiber_card_le_product X Y 1).trans
  rw [sub_self]
  let S₀ := ({0} : Finset F) ×ˢ X
  let S₁ := Y ×ˢ ({0} : Finset F)
  have hsub : fourStepMiddleProductFiber X Y 0 ⊆ S₀ ∪ S₁ := by
    rintro ⟨b, c⟩ h
    obtain ⟨h, hp⟩ := mem_filter.mp h
    obtain ⟨hb, hc⟩ := mem_product.mp h
    rcases mul_eq_zero.mp hp with hz | hz
    · change b = 0 at hz
      subst b
      exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, hc⟩)
    · change c = 0 at hz
      subst c
      exact mem_union_right _ (mem_product.mpr ⟨hb, mem_singleton_self _⟩)
  exact (card_le_card hsub).trans ((card_union_le S₀ S₁).trans (by simp [S₀, S₁]))

theorem fourStepCenterFiber_neg_one_card_le (X Y : Finset F) :
    (fourStepCenterFiber X Y (-1)).card ≤ (fourStepMiddleProductFiber X Y 2).card := by
  have htwo : (1 : F) - (-1) = 2 := by ring
  simpa only [htwo] using fourStepCenterFiber_card_le_product X Y (-1)

theorem fourStepScalarWords_card_le (X Y : Finset F) :
    (fourStepScalarWords X Y).card ≤ X.card + Y.card + (fourStepMiddleProductFiber X Y 2).card := by
  rw [fourStepScalarWords_eq_union]
  exact (card_union_le _ _).trans
    (add_le_add (fourStepCenterFiber_one_card_le X Y) (fourStepCenterFiber_neg_one_card_le X Y))

/-- A scalar contribution of weight `p` per word, using a bound for nonzero middle products. -/
theorem fourStepScalarWords_weighted_card_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (X Y : Finset (ZMod p)) (K : ℕ)
    (hK : ∀ s ≠ 0, (fourStepMiddleProductFiber X Y s).card ≤ K) :
    p * (fourStepScalarWords X Y).card ≤ p * (X.card + Y.card + K) := by
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero
    (by simpa only [ZMod.ringChar_zmod_n] using hp)
  exact Nat.mul_le_mul_left p ((fourStepScalarWords_card_le X Y).trans
    (Nat.add_le_add_left (hK 2 htwo) _))

end KloostermanProof

end

section

open Finset

namespace KloostermanMoment

variable {F : Type*} [Field F] [DecidableEq F]

/-- The action of a determinant-one matrix in the affine chart of the projective line.
`none` denotes the point at infinity, and `some x` denotes the line through `(x,1)`. -/
def projectiveMobius (a b c d : F) : Option F → Option F
  | none => if c = 0 then none else some (a / c)
  | some x => if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))

theorem projectiveMobius_none_fixed_iff (a b c d : F) :
    projectiveMobius a b c d none = none ↔ c = 0 := by
  by_cases hc : c = 0 <;> simp [projectiveMobius, hc]

theorem projectiveMobius_some_fixed_iff (a b c d x : F) (hdet : a * d - b * c = 1) :
    projectiveMobius a b c d (some x) = some x ↔ c * x ^ 2 + (d - a) * x - b = 0 := by
  rw [show c * x ^ 2 + (d - a) * x - b = x * (c * x + d) - (a * x + b) by ring, sub_eq_zero]
  by_cases hz : c * x + d = 0
  · have hnum : a * x + b ≠ 0 := by
      intro h
      have hcross : a * (c * x + d) - c * (a * x + b) = 1 := by linear_combination hdet
      simp [hz, h] at hcross
    simp [projectiveMobius, hz, Ne.symm hnum]
  · simp only [projectiveMobius, ite_eq_right hz, Option.some.injEq, div_eq_iff hz]
    exact eq_comm

variable [Fintype F]

/-- The set of fixed points of the projective action. -/
def projectiveFixedPoints (a b c d : F) : Finset (Option F) :=
  univ.filter fun u => projectiveMobius a b c d u = u

theorem projectiveFixedPoints_card (a b c d : F) (hdet : a * d - b * c = 1) :
    ((projectiveFixedPoints a b c d).card : ℤ) = (if c = 0 then 1 else 0) +
      ((univ.filter (fun x : F => c * x ^ 2 + (d - a) * x - b = 0)).card : ℤ) := by
  unfold projectiveFixedPoints
  rw [← Finset.sum_boole, Fintype.sum_option]
  simp_rw [projectiveMobius_none_fixed_iff, projectiveMobius_some_fixed_iff a b c d _ hdet]
  rw [Finset.sum_boole]

/-- The nondegenerate quadratic in the affine chart has the usual discriminant count. -/
private theorem projectiveQuadratic_card (hchar : ringChar F ≠ 2) (a b c d : F) (hc : c ≠ 0) :
    ((univ.filter (fun x : F => c * x ^ 2 + (d - a) * x - b = 0)).card : ℤ) =
      quadraticChar F ((d - a) ^ 2 + 4 * c * b) + 1 := by
  let D := (d - a) ^ 2 + 4 * c * b
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hmul : (2 : F) * c ≠ 0 := mul_ne_zero htwo hc
  have hfour : (4 : F) * c ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero htwo htwo) hc
  let e : Equiv.Perm F := (Equiv.mulLeft₀ (2 * c) hmul).trans (Equiv.addRight (d - a))
  have he (x : F) : e x = (2 * c) * x + (d - a) := rfl
  have hs (x : F) : e x ^ 2 = D ↔ c * x ^ 2 + (d - a) * x - b = 0 := by
    rw [he, ← sub_eq_zero (a := ((2 * c) * x + (d - a)) ^ 2)]
    rw [show ((2 * c) * x + (d - a)) ^ 2 - D =
        (4 * c) * (c * x ^ 2 + (d - a) * x - b) by dsimp [D]; ring]
    simp only [mul_eq_zero, hfour, false_or]
  have hcard : (univ.filter (fun x : F => c * x ^ 2 + (d - a) * x - b = 0)).card =
      (univ.filter (fun y : F => y ^ 2 = D)).card := by
    refine Finset.card_nbij e ?_ e.injective.injOn ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (hs x).mpr (mem_filter.mp hx).2⟩
    · intro y hy
      refine ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, (hs (e.symm y)).mp ?_⟩,
        e.apply_symm_apply y⟩
      simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hy).2
  rw [hcard]
  simpa only [Set.toFinset_ofPred, D] using quadraticChar_card_sqrts hchar D

/-- Fixed-point count minus one for the projective action of a determinant-one matrix. -/
theorem projective_fixed_trace (hchar : ringChar F ≠ 2) (a b c d : F)
    (hdet : a * d - b * c = 1) :
    ((projectiveFixedPoints a b c d).card : ℤ) - 1 =
      quadraticChar F ((a + d) ^ 2 - 4) +
        if b = 0 ∧ c = 0 ∧ a = d then (Fintype.card F : ℤ) else 0 := by
  have hdisc : (a + d) ^ 2 - 4 = (d - a) ^ 2 + 4 * c * b := by
    linear_combination (4 : F) * hdet
  rw [projectiveFixedPoints_card a b c d hdet, hdisc]
  by_cases hc : c = 0
  · subst c
    by_cases had : a = d
    · subst d
      by_cases hb : b = 0
      · subst b
        simp
      · simp [hb]
    · have hda : d - a ≠ 0 := sub_ne_zero.mpr (Ne.symm had)
      have hroot : (univ.filter (fun x : F => 0 * x ^ 2 + (d - a) * x - b = 0)) =
          {b / (d - a)} := by
        ext x
        simp only [zero_mul, zero_add, mem_filter, mem_univ, true_and, sub_eq_zero, mem_singleton]
        rw [eq_div_iff hda, mul_comm x]
      rw [hroot]
      simp [had, quadraticChar_sq_one' hda]
  · rw [projectiveQuadratic_card hchar a b c d hc]
    simp [hc]

/-- Steinberg's projective fixed-point trace formula over the prime field. -/
theorem projective_fixed_trace_zmod {p : ℕ} [NeZero p] [Fact (Nat.Prime p)] (hp : p ≠ 2)
    (a b c d : ZMod p) (hdet : a * d - b * c = 1) :
    ((projectiveFixedPoints a b c d).card : ℤ) - 1 =
      quadraticChar (ZMod p) ((a + d) ^ 2 - 4) +
        if b = 0 ∧ c = 0 ∧ a = d then (p : ℤ) else 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simpa only [ZMod.card] using projective_fixed_trace hchar a b c d hdet

end KloostermanMoment

end

section

open Finset

namespace KloostermanMoment

variable {q : ℕ} [NeZero q] [Fact q.Prime]

/-- The two split linear factors have an exact, rather than estimated, correlation. -/
theorem split_quadratic_sum (hq : q ≠ 2) (a b : ZMod q) :
    (∑ r : ZMod q, quadraticChar (ZMod q) ((r-a)*(r-b))) =
      (if a = b then (q : ℤ) else 0) - 1 := by
  classical
  let χ := quadraticChar (ZMod q)
  have hshift :
      (∑ r : ZMod q, χ ((r-a)*(r-b))) = ∑ x : ZMod q, χ (x*(x+(b-a))) := by
    refine Fintype.sum_equiv (Equiv.subRight b) _ _ ?_
    intro r
    change χ ((r-a)*(r-b)) = χ ((r-b)*((r-b)+(b-a)))
    congr 1
    ring
  change (∑ r : ZMod q, χ ((r-a)*(r-b))) = _
  rw [hshift]
  by_cases h : a = b
  · subst b
    have he (x : ZMod q) : χ (x*(x+(a-a))) = (1 : ℤ) - if x=0 then 1 else 0 := by
      by_cases hx : x=0
      · simp [χ,hx]
      · simp [χ,hx,← pow_two,quadraticChar_sq_one' hx]
    simp_rw [he]
    simp [sum_sub_distrib, ZMod.card]
  · let c := b-a
    have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have he (x : ZMod q) : χ (x*(x+c)) =
        χ (1+c*x⁻¹) - (if x=0 then 1 else 0 : ℤ) := by
      by_cases hx : x=0
      · simp [χ,hx]
      · have hx' : x*(x+c) = x^2*(1+c*x⁻¹) := by field_simp
        rw [hx', map_mul,quadraticChar_sq_one' hx]
        simp [hx]
    have hsum : (∑ x : ZMod q, χ (1+c*x⁻¹)) = 0 := by
      calc
        _ = ∑ y : ZMod q, χ y := by
          apply Fintype.sum_equiv (((Equiv.inv (ZMod q)).trans (Equiv.mulLeft₀ c hc)).trans
            (Equiv.addLeft 1))
          intro x
          rfl
        _ = 0 := quadraticChar_sum_zero (by simpa only [ZMod.ringChar_zmod_n] using hq)
    change (∑ x : ZMod q, χ (x*(x+c))) = _
    simp_rw [he]
    simp [h, sum_sub_distrib, hsum]

def rowDisc (t s u : ZMod q) : ZMod q := (t-s-u)^2-4*s*u

def rowIntercept (t b c : ZMod q) : ZMod q := t^2-2*(b+c)*t+(b-c)^2

omit [NeZero q] in
theorem rowDisc_shift (t r b c : ZMod q) :
    rowDisc t (r+b) (r+c) = rowIntercept t b c - 4*t*r := by
  unfold rowDisc rowIntercept
  ring

theorem parallel_quadratic_sum (hq : q ≠ 2) (t A B : ZMod q) (ht : t ≠ 0) :
    (∑ r : ZMod q, quadraticChar (ZMod q) ((A-4*t*r)*(B-4*t*r))) =
    (if A=B then (q:ℤ) else 0)-1 := by
  have htwo : (2:ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr (by
    intro h
    exact hq (le_antisymm (Nat.le_of_dvd (by decide) h) (Fact.out : q.Prime).two_le))
  have hfour : (4:ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2*2 by ring]
    exact mul_ne_zero htwo htwo
  calc
    _ = ∑ x : ZMod q, quadraticChar (ZMod q) ((x-A)*(x-B)) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (4*t) (mul_ne_zero hfour ht)) _ _ ?_
      intro r
      change quadraticChar (ZMod q) _ = quadraticChar (ZMod q) ((4*t*r-A)*(4*t*r-B))
      congr 1
      ring
    _ = _ := split_quadratic_sum hq A B

open scoped Classical in
def coincidentFibers (b c d e : ZMod q) : Finset (ZMod q) :=
  (univ.erase 0).filter fun t => rowIntercept t b c = rowIntercept t d e

/-- Both variables range over the whole field. Each nonzero fiber is a correlation of
two parallel linear polynomials; its exceptional set has an explicit equation. -/
theorem shifted_discriminant_sum (hq : q ≠ 2) (b c d e : ZMod q) (hbc : b ≠ c) (hde : d ≠ e) :
    (∑ r : ZMod q, ∑ t : ZMod q, quadraticChar (ZMod q)
      (rowDisc t (r+b) (r+c) * rowDisc t (r+d) (r+e))) =
    1 + (q:ℤ) * (coincidentFibers b c d e).card := by
  classical
  let χ := quadraticChar (ZMod q)
  let f (t : ZMod q) := ∑ r : ZMod q, χ
    (rowDisc t (r+b) (r+c) * rowDisc t (r+d) (r+e))
  have h0 : f 0 = (q:ℤ) := by
    simp only [f,rowDisc_shift,rowIntercept,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
      sub_zero,zero_add,zero_mul,map_mul,χ,quadraticChar_sq_one' (sub_ne_zero.mpr hbc),
      quadraticChar_sq_one' (sub_ne_zero.mpr hde), mul_one,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul]
  let V := (univ : Finset (ZMod q)).erase 0
  have hf (t : ZMod q) (ht : t ∈ V) :
      f t = (if rowIntercept t b c = rowIntercept t d e then (q:ℤ) else 0) - 1 := by
    simp only [f,χ,rowDisc_shift]
    exact parallel_quadratic_sum hq t _ _ (mem_erase.mp ht).1
  have hsum : (∑ t ∈ V, if rowIntercept t b c = rowIntercept t d e then (q:ℤ) else 0) =
      (q:ℤ) * (coincidentFibers b c d e).card := by
    rw [← Finset.sum_filter]
    simp [V,coincidentFibers,mul_comm]
  have hc : (V.card : ℤ) = (q:ℤ)-1 := by
    have hp : 0 < q := (Fact.out : q.Prime).pos
    simp [V,card_erase_of_mem,ZMod.card,Nat.cast_sub hp]
  rw [sum_comm]
  change (∑ t : ZMod q, f t) = _
  rw [← sum_erase_add _ _ (mem_univ (0:ZMod q)),h0]
  change (∑ t ∈ V, f t)+(q:ℤ) = _
  rw [sum_congr rfl hf,sum_sub_distrib,hsum,sum_const,nsmul_eq_mul,mul_one,hc]
  ring

theorem coincidentFibers_card_le_one (hq : q ≠ 2) (b c d e : ZMod q)
    (hbd : b ≠ d) (hbe : b ≠ e) : (coincidentFibers b c d e).card ≤ 1 := by
  classical
  let V := coincidentFibers b c d e
  have htwo : (2:ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr (by
    intro h
    exact hq (le_antisymm (Nat.le_of_dvd (by decide) h) (Fact.out : q.Prime).two_le))
  have hroot (x : ZMod q) (hx : x ∈ V) :
      2*((b+c)-(d+e))*x = (b-c)^2-(d-e)^2 := by
    have h := (mem_filter.mp hx).2
    change rowIntercept x b c = rowIntercept x d e at h
    unfold rowIntercept at h
    linear_combination -h
  refine card_le_one.mpr fun x hx y hy => ?_
  have hxs := hroot x hx
  have hys := hroot y hy
  by_cases hs : b+c=d+e
  · rw [hs,sub_self,mul_zero,zero_mul] at hxs
    have hd := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hxs.symm)
    exfalso
    rcases hd with hp | hp
    · have h : (2:ZMod q)*(b-d)=0 := by linear_combination hs+hp
      exact hbd (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left htwo))
    · have h : (2:ZMod q)*(b-e)=0 := by linear_combination hs+hp
      exact hbe (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left htwo))
  · exact mul_left_cancel₀ (mul_ne_zero htwo (sub_ne_zero.mpr hs)) (hxs.trans hys.symm)

end KloostermanMoment

end
