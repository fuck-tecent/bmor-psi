import Mathlib
-- Portions adapted from the Left to Solve proof by @harvitronix, revision bae1992357332e9d0a67ea089a110732d6fdc330.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
-- Ported to version 4.36.0. The repository LICENSE provides the full license.

-- Adapted from the Formal Conjectures statement of Green problem 65.
-- Copyright 2026 The Formal Conjectures Authors. SPDX-License-Identifier: Apache-2.0
namespace Green65
open Filter
open scoped Pointwise
def IsPrimeMinusOne (d : ℤ) : Prop := ∃ p : ℕ, p.Prime ∧ d = (p : ℤ) - 1
def LargeDifferencePattern (P : ℤ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℤ,
    A ⊆ Finset.Icc 1 (N : ℤ) → (N : ℝ) ^ (1-c) ≤ (A.card : ℝ) → ∃ d ∈ A-A, P d
end Green65

open DirichletCharacter Filter Finset MeasureTheory Metric Topology

-- Credit: @harvitronix
-- SPDX-License-Identifier: Apache-2.0
/-
Formalization of the shifted-prime difference theorem of Ben Green,
On Sárközy’s theorem for shifted primes, arXiv:2206.08001.
The finite Fourier reduction follows the registry reduction by @MathNoobie.

The Vaughan estimate adapts GoldbachLean, copyright 2026 Steve Hubbard
(sthubbar/goldbach-lean, 05fe86a4649a4bb2728244a8805ec6bbc822d250).
The disk factorization, rational derivatives and bounded Mellin integral adapt
TauCeti, copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
(TauCetiProject/TauCeti, 2a9233e5be32675476ae438bef6f6dd4ba93eb64).
Character conjugation and trigonometric estimates adapt OpenAI Mathematics
(openai/math, 3344da59991ed94f9ba711217b29c1d760badfa6).
Earlier right-half-plane estimates were based on the Legendre formalization,
copyright (c) 2026 The Legendre formalization contributors.
The original adaptations target version 4.33.1 and are released under Apache 2.0.
-/

noncomputable section

namespace GreenRamp
open Complex
def step (T : ℝ) := (max 2 (Real.sqrt T))⁻¹
def zeroMultiplier (T : ℝ) (z : ℂ) :=
  (∫ x : ℝ in 1-step T..1, (x:ℂ)^z)/(step T:ℝ)
theorem step_bounds (T : ℝ) : 0<step T ∧ step T≤1/2 := by
  have h := le_max_left (2:ℝ) (Real.sqrt T)
  exact ⟨inv_pos.mpr (by linarith),by simpa [step,one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) h⟩
theorem zeroMultiplier_norm {T : ℝ} {z : ℂ} (hz : 0≤z.re) :
    ‖zeroMultiplier T z‖ ≤ 1 := by
  obtain ⟨ha,hb⟩ := step_bounds T
  rw [zeroMultiplier,norm_div,norm_real,Real.norm_of_nonneg ha.le,div_le_one ha]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=1-step T) (b:=1) (C:=1)
    (f:=fun x : ℝ => (x:ℂ)^z) (fun x hx => ?_)
  · simpa [abs_of_pos ha] using h
  · rw [Set.uIoc_of_le (by linarith)] at hx
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])]
    exact Real.rpow_le_one (by linarith [hx.1]) hx.2 hz
theorem back_secant {u T : ℝ} (hu : 0<u) {z : ℂ} (hz : 0<z.re) :
    ((u:ℂ)^(z+1)/(z*(z+1))-((u-u*step T:ℝ):ℂ)^(z+1)/(z*(z+1)))/(u*step T:ℝ) =
      zeroMultiplier T z*((u:ℂ)^z/z) := by
  obtain ⟨ha,hb⟩ := step_bounds T
  rw [zeroMultiplier,integral_cpow (.inl (by linarith : -1<z.re)),
    show u-u*step T=u*(1-step T) by ring,ofReal_mul,mul_cpow_ofReal_nonneg hu.le (by linarith),
    cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  push_cast
  simp only [cpow_one,one_cpow]
  have z0 : z≠0 := by rintro rfl; simp at hz
  have z1 : z+1≠0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  field_simp [z0,z1,Complex.ofReal_ne_zero.mpr hu.ne',Complex.ofReal_ne_zero.mpr ha.ne'] <;> ring
end GreenRamp

namespace GreenProjectedInverse

variable {A : Type*}
abbrev Series (A : Type*) := List (ℂ × A)
def mass (u : Series A) : ℝ := (u.map fun a => ‖a.1‖).sum
def eval (f : A → ℂ) (u : Series A) : ℂ := (u.map fun a => a.1*f a.2).sum
def scale (c : ℂ) (u : Series A) : Series A := u.map fun (d,x) => (c*d,x)
def row (op : A → A → A) (x : ℂ × A) (v : Series A) : Series A :=
  v.map fun (d,y) => (x.1*d,op x.2 y)
def mul (op : A → A → A) (u v : Series A) : Series A := v.flatMap fun y => row (fun y x => op x y) y u
@[simp] theorem mass_nil : mass ([] : Series A) = 0 := rfl
@[simp] theorem eval_nil (f : A → ℂ) : eval f [] = 0 := rfl
@[simp] theorem mass_cons (x : ℂ × A) (u : Series A) : mass (x::u) = ‖x.1‖+mass u := rfl
@[simp] theorem eval_cons (f : A → ℂ) (x : ℂ × A) (u : Series A) :
    eval f (x::u) = x.1*f x.2+eval f u := rfl
@[simp] theorem mass_append (u v : Series A) : mass (u++v) = mass u+mass v := by
  simp [mass]
@[simp] theorem eval_append (f : A → ℂ) (u v : Series A) :
    eval f (u++v) = eval f u+eval f v := by simp [eval]
theorem mass_nonneg (u : Series A) : 0 ≤ mass u := by
  induction u with
  | nil => simp
  | cons x u ih => simp only [mass_cons]; positivity
@[simp] theorem eval_scale (f : A → ℂ) (c : ℂ) (u : Series A) :
    eval f (scale c u) = c*eval f u := by
  induction u with
  | nil => simp [scale]
  | cons x u ih => rcases x with ⟨d,x⟩; simp [scale] at ih ⊢; rw [ih]; ring
@[simp] theorem mass_scale (c : ℂ) (u : Series A) : mass (scale c u) = ‖c‖*mass u := by
  induction u with
  | nil => simp [scale]
  | cons x u ih => rcases x with ⟨d,x⟩; simp [scale] at ih ⊢; rw [ih]; ring
@[simp] theorem mass_row (op : A → A → A) (x : ℂ × A) (v : Series A) :
    mass (row op x v) = ‖x.1‖*mass v := by
  induction v with
  | nil => simp [row]
  | cons y v ih => rcases y with ⟨d,y⟩; simp [row] at ih ⊢; rw [ih]; ring
@[simp] theorem mass_mul (op : A → A → A) (u v : Series A) :
    mass (mul op u v) = mass u*mass v := by
  induction v with
  | nil => simp [mul]
  | cons x v ih => simp [mul] at ih ⊢; rw [ih]; ring
variable (op : A → A → A) (keep : A → Bool)
section
variable (f : A → ℂ)
section
variable (hf : ∀ x y, f (op x y) = f x*f y)
include hf
theorem eval_row
    (x : ℂ × A) (v : Series A) : eval f (row op x v) = x.1*f x.2*eval f v := by
  induction v with
  | nil => simp [row]
  | cons y v ih => rcases y with ⟨d,y⟩; simp [row] at ih ⊢; rw [ih,hf]; ring
theorem eval_mul
    (u v : Series A) : eval f (mul op u v) = eval f u*eval f v := by
  have hflip (y x : A) : f (op x y)=f y*f x := (hf x y).trans (mul_comm _ _)
  induction v with
  | nil => simp [mul]
  | cons x v ih => simp [mul] at ih ⊢; rw [ih,eval_row _ f hflip]; ring
end
def low (u : Series A) : Series A := u.filter fun x => keep x.2
def high (u : Series A) : Series A := u.filter fun x => !(keep x.2)
theorem split_eval (u : Series A) :
    eval f (low keep u)+eval f (high keep u) = eval f u := by
  induction u with
  | nil => simp [low,high]
  | cons x u ih =>
    cases h : keep x.2 <;> simp [low,high,h] at ih ⊢ <;> linear_combination ih
end
theorem split_mass (u : Series A) : mass (low keep u)+mass (high keep u) = mass u := by
  induction u with
  | nil => simp [low,high]
  | cons x u ih =>
    cases h : keep x.2 <;> simp [low,high,h] at ih ⊢ <;> linear_combination ih
variable (e : A) (bias : Series A)
/-- Successive projected powers of the bias. -/
def power : ℕ → Series A
  | 0 => [(1,e)]
  | j+1 => low keep (mul op bias (power j))
def approx : ℕ → Series A
  | 0 => [(1,e)]
  | j+1 => approx j ++ scale ((-1:ℂ)^(j+1)) (power op keep e bias (j+1))
section
variable {r : ℝ} (hr : 0 ≤ r) (hb : mass bias ≤ r) (K : ℕ)
include r hr hb K
theorem mass_power :
    mass (power op keep e bias K) ≤ r^K := by
  induction K with
  | zero => simp [power]
  | succ K ih =>
    have h := split_mass keep (mul op bias (power op keep e bias K))
    rw [mass_mul] at h
    change mass (low _ _) ≤ _
    exact (le_of_le_of_eq (le_add_of_nonneg_right (mass_nonneg _)) h).trans
      (by rw [pow_succ']; exact mul_le_mul hb ih (mass_nonneg _) hr)
theorem mass_approx :
    mass (approx op keep e bias K) ≤ ∑ i ∈ range (K+1), r^i := by
  induction K with
  | zero => simp [approx]
  | succ K ih =>
    rw [approx,mass_append,mass_scale,norm_pow,norm_neg,norm_one,one_pow,one_mul,sum_range_succ]
    exact add_le_add ih (mass_power op keep e bias hr hb (K+1))
end
theorem scale_support (P : A → Prop) (c : ℂ) (u : Series A) (h : ∀ a ∈ u, P a.2) :
    ∀ a ∈ scale c u, P a.2 := by
  rintro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb
theorem low_support (u : Series A) : ∀ a ∈ low keep u, keep a.2 = true :=
  fun _ h => (List.mem_filter.mp h).2
theorem high_support (u : Series A) : ∀ a ∈ high keep u, keep a.2 = false := by
  intro a ha
  simpa using (List.mem_filter.mp ha).2
theorem approx_support (he : keep e = true) (K : ℕ) :
    ∀ a ∈ approx op keep e bias K, keep a.2 = true := by
  induction K with
  | zero => simpa [approx] using he
  | succ K ih =>
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ih _ ha
    · exact scale_support (fun a => keep a = true) _ _ (low_support keep _) _ ha
end GreenProjectedInverse

namespace GreenProjectedInverse

variable {A : Type*}
theorem norm_eval (f : A → ℂ) (u : Series A) {b : ℝ} (hb : ∀ a ∈ u, ‖f a.2‖ ≤ b) :
    ‖eval f u‖ ≤ mass u*b := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [eval_cons,mass_cons,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb a (by simp)) (norm_nonneg _))
      (ih (fun x hx => hb x (by simp [hx]))))
variable (op : A → A → A) (keep : A → Bool) (e : A) (bias : Series A)
section
variable (f : A → ℂ)
private theorem eval_row_any (a : ℂ × A) (v : Series A) :
    eval f (row op a v) = a.1*eval (fun y => f (op a.2 y)) v := by
  induction v with
  | nil => simp [row]
  | cons x v ih => rcases x with ⟨c,x⟩; simp [row] at ih ⊢; rw [ih]; ring
theorem adjoint (u v : Series A) :
    eval f (mul op u v) = eval (fun y => eval (fun x => f (op x y)) u) v := by
  induction v with
  | nil => simp [mul]
  | cons y v ih => simp [mul,eval_row_any] at ih ⊢; rw [ih]
private theorem eval_low (v : Series A) :
    eval f (low keep v)=eval (fun x => if keep x then f x else 0) v := by
  induction v with
  | nil => rfl
  | cons x v ih => cases h : keep x.2 <;> simp [low,h] at ih ⊢ <;> exact ih
private theorem projected_adjoint (u v : Series A) :
    eval f (low keep (mul op u v)) =
      eval (fun y => eval (fun x => if keep (op x y) then f (op x y) else 0) u) v := by
  rw [eval_low,adjoint]
theorem tested_identity (K : ℕ) :
    eval f (approx op keep e bias K) +
      eval f (low keep (mul op bias (approx op keep e bias K))) =
      f e + (-1:ℂ)^K*eval f (power op keep e bias (K+1)) := by
  rw [projected_adjoint]
  induction K with
  | zero => simp [approx,power,projected_adjoint]
  | succ K ih =>
    rw [approx,eval_append,eval_scale,eval_append,eval_scale]
    change _ = f e+_*eval f (low keep (mul op bias (power op keep e bias (K+1))))
    rw [projected_adjoint,pow_succ (-1:ℂ) K]
    linear_combination ih
theorem geometric_bound {r : ℝ} (hr : 0 ≤ r) (h : r < 1) (K : ℕ) :
    (∑ i ∈ range (K+1), r^i) ≤ 1/(1-r) := by
  have h' := geom_sum_mul r (K+1)
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith [pow_nonneg hr (K+1)]
theorem tested_bound (K : ℕ) {r d : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hb : mass bias ≤ r) (hd : 0 ≤ d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hh : ∀ a, keep a = false → ‖f a‖ ≤ d) :
    ‖eval f (approx op keep e bias K) + eval f (mul op bias (approx op keep e bias K)) - f e‖ ≤
      r^(K+1) + r/(1-r)*d := by
  let W := approx op keep e bias K
  let V := mul op bias W
  have h := tested_identity op keep e bias f K
  have hs := split_eval keep f V
  change eval f W+eval f (low keep V) = _ at h
  change ‖eval f W+eval f V-f e‖ ≤ _
  rw [show eval f W+eval f V-f e = (-1:ℂ)^K*eval f (power op keep e bias (K+1))+
      eval f (high keep V) by linear_combination h - hs]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply add_le_add
  · simpa using (norm_eval f _ (fun a _ => hf a.2)).trans
      (mul_le_mul_of_nonneg_right (mass_power op keep e bias hr hb (K+1)) zero_le_one)
  · apply (norm_eval f _ (fun a ha => hh _ (high_support keep V a ha))).trans
    apply mul_le_mul_of_nonneg_right _ hd
    calc mass (high keep V) ≤ mass V := (le_add_of_nonneg_left (mass_nonneg _)).trans_eq (split_mass keep V)
         _ = mass bias*mass W := mass_mul ..
         _ ≤ r*(1/(1-r)) := mul_le_mul hb
           ((mass_approx op keep e bias hr hb K).trans (geometric_bound hr hr1 K)) (mass_nonneg _) hr
         _ = _ := by ring
end
end GreenProjectedInverse

namespace GreenWeakSieve
open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
section
variable (F : Matrix ι ν ℂ)
theorem norm_sq_of_gram_rows {W : ℝ} (hW : 0 ≤ W)
    (rows : ∀ i, ∑ j, ‖(F*Fᴴ) i j‖ ≤ W) : ‖F‖^2 ≤ W := by
  cases isEmpty_or_nonempty ι with
  | inl => simpa [Subsingleton.elim F 0] using hW
  | inr =>
    let P := F*Fᴴ
    have hP := F.isHermitian_mul_conjTranspose_self.isSelfAdjoint
    obtain ⟨z,hz,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius P
    rw [hP.spectralRadius_eq_nnnorm,ENNReal.coe_inj] at he
    have hnz : ‖z‖ = ‖P‖ := congrArg NNReal.toReal he
    have hz' : Module.End.HasEigenvalue P.toLin' z :=
      Module.End.HasEigenvalue.of_mem_spectrum (by simpa using hz)
    obtain ⟨i,hi⟩ := eigenvalue_mem_ball hz'
    rw [mem_closedBall_iff_norm] at hi
    have h := Fᴴ.l2_opNorm_conjTranspose_mul_self
    rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at h
    have heq : ‖P‖ = ‖F‖^2 := by simpa [sq] using h
    rw [←heq,←hnz]
    have ht := norm_add_le (z-P i i) (P i i)
    rw [sub_add_cancel] at ht
    have hs := sum_erase_add univ (fun j => ‖P i j‖) (mem_univ i)
    linarith [rows i]
theorem gram_bound (a : ν → ℂ) {B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (diag : ∀ i, ‖(F*Fᴴ) i i‖≤B) (off : ∀ i j, i≠j → ‖(F*Fᴴ) i j‖≤C) :
    (∑ i, ‖∑ n, F i n * a n‖^2) ≤ (B+Fintype.card ι*C)*(∑ n, ‖a n‖^2) := by
  have rows (i : ι) : ∑ j, ‖(F*Fᴴ) i j‖ ≤ B+Fintype.card ι*C := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hc : (∑ j ∈ univ.erase i, ‖(F*Fᴴ) i j‖) ≤ Fintype.card ι*C := by
      apply (sum_le_sum (g:=fun _ => C) (fun j hj => off _ _ (ne_of_mem_erase hj).symm)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (univ.erase i).card_le_univ) hC
    linarith [diag i]
  let v := (EuclideanSpace.equiv ν ℂ).symm a
  have h := pow_le_pow_left₀ (norm_nonneg _) (F.l2_opNorm_mulVec v) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_sq_of_gram_rows F (by positivity) rows)
    (sum_nonneg fun _ _ => sq_nonneg _))
end
end GreenWeakSieve

namespace GreenProjectedInverse
open Matrix
theorem gauss_norm_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (e : AddChar (ZMod q) ℂ) (he : e.IsPrimitive) : ‖gaussSum χ e‖^2 ≤ (q:ℝ) := by
  classical
  let F : Matrix (ZMod q)ˣ (ZMod q) ℂ := of fun u n => e (n*u)
  have gram (u v : (ZMod q)ˣ) : (F*Fᴴ) u v = if u=v then (q:ℂ) else 0 := by
    change (∑ n : ZMod q, e (n*(u:ZMod q))*star (e (n*(v:ZMod q)))) = _
    simp only [Complex.star_def,←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,
      ←sub_eq_add_neg,←mul_sub,AddChar.sum_mulShift _ he]
    simp [sub_eq_zero,Units.val_inj]
  have mass : (∑ n : ZMod q, ‖χ n‖^2) = (Fintype.card (ZMod q)ˣ:ℝ) := by
    rw [←MulChar.sum_one_eq_card_units (R:=ZMod q) (R':=ℝ)]
    apply sum_congr rfl
    intro x _
    by_cases hx : IsUnit x
    · obtain ⟨u,rfl⟩ := hx; simp
    · simp [MulChar.map_nonunit _ hx]
  have shift (u : (ZMod q)ˣ) : ‖∑ n, F u n * χ n‖ = ‖gaussSum χ e‖ := by
    have h := gaussSum_mulShift_eq χ e u
    simpa [gaussSum,F,AddChar.mulShift_apply,mul_comm,norm_mul] using congrArg norm h
  have h := GreenWeakSieve.gram_bound F χ (Nat.cast_nonneg q) (le_refl (0:ℝ))
    (fun u => by simp [gram]) (fun u v huv => by simp [gram,huv])
  simp only [shift,mass,mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul] at h
  rw [mul_comm (q:ℝ)] at h
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<Fintype.card (ZMod q)ˣ)).mp h
def pullAdd {q M : ℕ} (h : q ∣ M) (e : AddChar (ZMod q) ℂ) : AddChar (ZMod M) ℂ :=
  e.compAddMonoidHom (ZMod.castHom h (ZMod q)).toAddMonoidHom
end GreenProjectedInverse

namespace GreenUnitAverage

theorem sum_units_ring {m : ℕ} [NeZero m] (F : ZMod m → ℂ) :
    ∑ z : (ZMod m)ˣ, F z = ∑ x : ZMod m, if IsUnit x then F x else 0 := by
  classical
  let U := (univ : Finset (ZMod m)).filter IsUnit
  let e : (ZMod m)ˣ ≃ {x : ZMod m // IsUnit x} :=
    ⟨fun u => ⟨_,u.isUnit⟩,fun x => x.2.unit,fun u => Units.ext (by simp),fun x => Subtype.ext x.2.unit_spec⟩
  calc _ = ∑ x : {x : ZMod m // IsUnit x}, F x.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
       _ = ∑ x ∈ U, F x := (sum_subtype _ (fun x => by simp [U]) _).symm
       _ = _ := sum_filter _ _
end GreenUnitAverage

namespace GreenProjectedInverse
private theorem gt3 {p : ℕ} (hp : 4 ≤ p) : p^3 ≤ (p-1)^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 4+k-1=3+k by omega]
  ring_nf
  omega
private theorem totient_with_gcd (n : ℕ) :
    n^3 ≤ (Nat.gcd 6 n)^3 * n.totient^4 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p n hp hn =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let g := Nat.gcd 6 (p^(k+1))
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
    have hp1 : 1 ≤ p-1 := by have := hp.two_le; omega
    have step : p^3 ≤ g^3*(p-1)^4 := by
      by_cases hh : 4 ≤ p
      · exact (gt3 hh).trans (Nat.le_mul_of_pos_left _ (pow_pos hg0 _))
      · have h6 : p ∣ 6 := by
          have := hp.two_le
          rcases (show p=2 ∨ p=3 by omega) with rfl|rfl <;> decide
        have hg : p ≤ g := Nat.le_of_dvd hg0 (Nat.dvd_gcd h6 (dvd_pow_self _ (by omega)))
        exact (Nat.pow_le_pow_left hg _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hk : (p^k)^3 ≤ (p^k)^4 := Nat.pow_le_pow_right (pow_pos hp.pos k) (by decide)
    rw [Nat.totient_prime_pow_succ hp]
    calc (p^(k+1))^3 = (p^k)^3*p^3 := by ring
         _ ≤ (p^k)^4 * (g^3*(p-1)^4) := Nat.mul_le_mul hk step
         _ = _ := by dsimp [g]; ring
  | coprime a b ha hb hc h₁ h₂ =>
    have hg : Nat.gcd 6 a * Nat.gcd 6 b ∣ Nat.gcd 6 (a*b) := Nat.dvd_gcd
      ((hc.gcd_both 6 6).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left 6 a) (Nat.gcd_dvd_left 6 b))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right 6 a) (Nat.gcd_dvd_right 6 b))
    have hh := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (a*b) (by decide : 0 < 6)) hg
    rw [Nat.totient_mul hc,mul_pow]
    calc _ ≤ ((Nat.gcd 6 a)^3 * a.totient^4)*((Nat.gcd 6 b)^3*b.totient^4) := Nat.mul_le_mul h₁ h₂
         _ = (Nat.gcd 6 a * Nat.gcd 6 b)^3 * (a.totient*b.totient)^4 := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
theorem totient_quarter (n : ℕ) : n^3 ≤ 216*n.totient^4 := by
  apply (totient_with_gcd n).trans
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_left (Nat.gcd_le_left n (by decide : 0 < 6)) 3
end GreenProjectedInverse

namespace GreenProjectedInverse

theorem push_average {G H : Type*} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (f : H → ℂ) :
    (∑ x : G, f (π x))/(Fintype.card G : ℂ) = (∑ y : H, f y)/(Fintype.card H : ℂ) := by
  classical
  have ha (y : H) : ∑ x : G, f (π x * y) = ∑ x : G, f (π x) := by
    obtain ⟨z,rfl⟩ := hπ y
    apply Fintype.sum_equiv (Equiv.mulRight z)
    intro x; simp
  have hb (x : G) : ∑ y : H, f (π x * y) = ∑ y : H, f y  := by
    exact Fintype.sum_equiv (Equiv.mulLeft (π x)) _ _ (fun _ => rfl)
  apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)).mpr
  calc _ = ∑ y : H, ∑ x : G, f (π x * y) := by simp only [ha,sum_const,card_univ,nsmul_eq_mul]; ring
       _ = ∑ x : G, ∑ y : H, f (π x * y) := sum_comm
       _ = _ := by simp only [hb,sum_const,card_univ,nsmul_eq_mul]; ring
theorem gauss_units {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (e : AddChar (ZMod n) ℂ) :
    gaussSum χ e = ∑ u : (ZMod n)ˣ, χ u * e u := by
  classical
  rw [gaussSum,GreenUnitAverage.sum_units_ring (fun x : ZMod n => χ x * e x)]
  apply sum_congr rfl
  intro x _
  by_cases h : IsUnit x
  · simp [h]
  · simp [h,MulChar.map_nonunit _ h]
section
variable {q M : ℕ} [NeZero q] [NeZero M]
theorem normalized_gauss_lift (h : q∣M)
    (χ : DirichletCharacter ℂ q) (e : AddChar (ZMod q) ℂ) :
    gaussSum (changeLevel h χ) (pullAdd h e)/(M.totient:ℂ) =
      gaussSum χ e/(q.totient:ℂ) := by
  rw [gauss_units,gauss_units,← ZMod.card_units_eq_totient,← ZMod.card_units_eq_totient]
  convert push_average (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) (fun u => χ u * e u) using 2
  apply sum_congr rfl; intro u _
  rw [changeLevel_eq_cast_of_dvd,ZMod.unitsMap_val]
  rfl
theorem large_conductor_bound (h : q∣M)
    (χ : DirichletCharacter ℂ M) (e : AddChar (ZMod q) ℂ) (he : e.IsPrimitive) :
    (χ.conductor:ℝ) * ‖gaussSum χ (pullAdd h e)/(M.totient:ℂ)‖^4 ≤ 216 := by
  by_cases hz : gaussSum χ (pullAdd h e) = 0
  · simp [hz]
  have hzero : (pullAdd h e).mulShift (q : ZMod M) = 1 := by
    ext x
    change e (ZMod.castHom h (ZMod q) ((q:ZMod M)*x)) = 1
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  have hfac := factorsThrough_of_gaussSum_ne_zero _ h hzero hz
  have hcond : (χ.conductor:ℝ) ≤ q := by exact_mod_cast Nat.sInf_le hfac
  let ψ := hfac.χ₀
  have hχ : χ = changeLevel h ψ := hfac.eq_changeLevel
  rw [hχ,normalized_gauss_lift,← hχ]
  have hn := gauss_norm_sq_le ψ e he
  have hq : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have ht : (q:ℝ)^3 ≤ 216*(q.totient:ℝ)^4 := by exact_mod_cast totient_quarter q
  rw [norm_div,Complex.norm_natCast,div_pow,mul_div_assoc',div_le_iff₀ (pow_pos hq 4)]
  calc _ ≤ (q:ℝ) * ((q:ℝ)^2) := by
             gcongr
             calc ‖gaussSum ψ e‖^4 = (‖gaussSum ψ e‖^2)^2 := by ring
                  _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hn 2
       _ = (q:ℝ)^3 := by ring
       _ ≤ _ := ht
end
end GreenProjectedInverse

namespace GreenMellin
open Set intervalIntegral Complex
def oscillation (t b x : ℝ) := Complex.exp ((t*Real.log x + b*x : ℝ)*I)
private theorem oscillation_deriv (t b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (oscillation t b) (oscillation t b x*((t/x+b:ℝ)*I)) x := by
  have h : HasDerivAt (fun y => t*Real.log y+b*y) (t/x+b) x := by
    convert ((Real.hasDerivAt_log hx.ne').const_mul t).add ((hasDerivAt_id x).const_mul b) using 1 <;> first | rfl | simp [div_eq_mul_inv]
  unfold oscillation
  simpa only [ofReal_add,ofReal_mul] using ((h.ofReal_comp.mul_const I).cexp)
section
variable (y : ℝ)
private def damp := y/(1+y^2)
private def slope := (1-y^2)/(1+y^2)^2
private theorem damp_deriv : HasDerivAt damp (slope y) y := by
  apply ((hasDerivAt_id y).div (((hasDerivAt_id y).pow 2).const_add 1) (by change 1+y^2≠0; positivity)).congr_deriv
  dsimp [slope]; ring
private theorem damp_bound : |damp y| ≤ 1 := by
  rw [damp,abs_div,abs_of_pos (by positivity : 0<1+y^2),div_le_one (by positivity),abs_le]
  constructor <;> nlinarith [sq_nonneg (y+1/2),sq_nonneg (y-1/2)]
private theorem slope_bound : |slope y| ≤ 1/(1+y^2) := by
  have hp : 0<1+y^2 := by positivity
  rw [slope,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  have he : |1-y^2|≤1+y^2 := abs_le.mpr ⟨by linarith,by linarith [sq_nonneg y]⟩
  nlinarith only [mul_le_mul_of_nonneg_right he hp.le]
end
def amplitude (p X x : ℝ) := Real.exp (p*(Real.log X-Real.log x))
theorem amp_deriv (p X : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (amplitude p X) (-(p/x*amplitude p X x)) x := by
  apply ((((Real.hasDerivAt_log hx.ne').const_sub _).const_mul p).exp).congr_deriv
  dsimp [amplitude]; ring
theorem amp_bounds {p X x : ℝ} (hp : 0≤p) (hX : 0<X) (hx : X≤x) :
    amplitude p X x ∈ Set.Icc 0 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr (Real.log_le_log hX hx)))⟩
section
variable {X a b t p : ℝ} (u : ℝ) (hp : 0≤p) (hX : 0<X) (ha : X≤a) (hab : a≤b)
include X a b t p u hp hX ha hab
theorem dyadic_positive
    (ht : 1≤t) :
    ‖∫ x in a..b, (amplitude p X x:ℂ)*oscillation t u x‖ ≤ 24*b/Real.sqrt t := by
  have hb := hX.trans_le (ha.trans hab)
  let l := Real.sqrt t/b
  have hl : 0<l := div_pos (Real.sqrt_pos.mpr (by linarith)) hb
  have hl2 : l^2*b^2=t := by dsimp [l]; rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne'),Real.sq_sqrt (by linarith)]
  let y (x : ℝ) := (t/x+u)/l
  let r (x : ℝ) := (t/x^2)/l
  let f := oscillation t u
  let A := amplitude p X
  let m (x : ℝ) := p/x*A x
  let g (x : ℝ) := (A x:ℂ)*f x
  let c (x : ℝ) := f x*(damp (y x)/l:ℝ)*I
  let P (x : ℝ) := (∫ z in a..x,g z)+(A x:ℂ)*c x
  let B (x : ℝ) := (1+A a-A x + 5*(Real.arctan (y a)-Real.arctan (y x)))/l
  let G (x : ℝ) := f x*((1/(1+(y x)^2):ℝ) - ((slope (y x)*r x/l:ℝ):ℂ)*I)
  let D (x : ℝ) := (5/l) * (r x/(1+(y x)^2))
  have hy (x : ℝ) (hx : 0<x) : HasDerivAt y (-r x) x := by
    apply (((hasDerivAt_const x t).div (hasDerivAt_id x) hx.ne').add_const u |>.div_const l).congr_deriv
    dsimp [r]; ring
  have hf (x : ℝ) (hx : 0<x) := oscillation_deriv t u hx
  have fn (x : ℝ) : ‖f x‖=1 := by simp [f,oscillation,norm_exp]
  have amp {x : ℝ} (hx : X≤x) : A x ∈ Set.Icc 0 1 :=
    amp_bounds hp hX hx
  have dC (x : ℝ) (hx0 : 0<x) : HasDerivAt c (G x-f x) x := by
    apply (((hf x hx0).mul (((damp_deriv (y x)).comp x (hy x hx0)).div_const l).ofReal_comp).mul_const I).congr_deriv
    have hyid : t/x+u=l*y x := by dsimp [y]; field_simp
    change (f x*((t/x+u:ℝ)*I)*((damp (y x)/l:ℝ):ℂ)+f x*((slope (y x)* -r x/l:ℝ):ℂ))*I = _
    rw [hyid]; dsimp only [G,damp]; push_cast
    have hI := I_mul_I
    field_simp [show (l:ℂ)≠0 by exact_mod_cast hl.ne', show (1+((y x:ℝ):ℂ)^2)≠0 by exact_mod_cast (by positivity : (1+(y x)^2:ℝ)≠0)]
    linear_combination (norm := ring_nf) f x*(y x:ℂ)^2*l*hI
  let V (x : ℝ) := (A x:ℂ)*G x-(m x:ℂ)*c x
  let W (x : ℝ) := D x+m x/l
  have dP (x : ℝ) (hx : x∈Icc a b) : HasDerivAt P (V x) x := by
    have hgf {z : ℝ} (hz : 0<z) : ContinuousAt g z :=
      (amp_deriv p X hz).ofReal_comp.continuousAt.mul (hf z hz).continuousAt
    have hx0 := hX.trans_le (ha.trans hx.1)
    have ci : IntervalIntegrable g volume a x := (show ContinuousOn g (Icc a x) from
      fun z hz ↦ (hgf (hX.trans_le (ha.trans hz.1))).continuousWithinAt).intervalIntegrable_of_Icc hx.1
    have hF := integral_hasDerivAt_right ci (show Measurable g by unfold g A amplitude f oscillation; fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter (hgf hx0)
    apply (hF.add ((amp_deriv p X hx0).ofReal_comp.mul (dC x hx0))).congr_deriv
    change (A x:ℂ)*f x + (((-m x:ℝ):ℂ)*c x+(A x:ℂ)*(G x-f x)) = _ 
    dsimp only [V]; push_cast; ring
  have dB (x : ℝ) (hx : 0<x) : HasDerivAt B (W x) x := by
    apply (((((amp_deriv p X hx).const_sub (1+A a)).add (((hy x hx).arctan.const_sub _).const_mul _))).div_const l).congr_deriv
    dsimp [W,D,m,A]; ring
  have bd (x : ℝ) (hx : x∈Icc a b) : ‖G x‖ ≤ D x := by
    have hx0 := hX.trans_le (ha.trans hx.1)
    have hx2 := pow_le_pow_left₀ hx0.le hx.2 2
    have hr : 0<r x := by dsimp [r]; positivity
    have hh : l ≤ 4*r x := by
      change l ≤ 4*(t/x^2/l)
      rw [show 4*(t/x^2/l)=(4*t)/(x^2*l) by ring,le_div_iff₀ (mul_pos (sq_pos_of_pos hx0) hl)]
      nlinarith only [mul_le_mul_of_nonneg_left hx2 (sq_nonneg l),hl2]
    dsimp only [G]
    rw [norm_mul,fn,one_mul]
    apply (norm_sub_le ..).trans
    simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg (by positivity : 0≤1/(1+(y x)^2)),
      Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hr,abs_of_pos hl]
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp (slope_bound (y x))) hr.le
    dsimp only [D]
    field_simp [hl.ne',show (1+(y x)^2:ℝ)≠0 by positivity]
    nlinarith only [h,hh]
  have cor (x : ℝ) : ‖c x‖≤1/l := by
    simp only [c,norm_mul,norm_I,mul_one,fn,one_mul,norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right (damp_bound _) hl.le
  have weighted (x : ℝ) (hx : x∈Icc a b) : ‖V x‖≤W x := by
    have aa := amp (ha.trans hx.1)
    have hm : 0 ≤ m x := mul_nonneg (div_nonneg hp (hX.trans_le (ha.trans hx.1)).le) aa.1
    apply (norm_sub_le ..).trans
    simp only [norm_mul,norm_real,Real.norm_of_nonneg aa.1,Real.norm_of_nonneg hm]
    simpa only [mul_one_div] using add_le_add ((mul_le_of_le_one_left (norm_nonneg _) aa.2).trans (bd x hx))
      (mul_le_mul_of_nonneg_left (cor x) hm)
  have acor (x : ℝ) (hx : X≤x) : ‖(A x:ℂ)*c x‖≤1/l := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg (amp hx).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (amp hx).2).trans (cor _)
  have initial : ‖P a‖≤B a := by simpa [P,B] using acor a ha
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun x hx ↦ (dP x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (dP x (Ico_subset_Icc_self hx)).hasDerivWithinAt) initial
    (fun x hx ↦ (dB x (hX.trans_le (ha.trans hx.1))).continuousAt.continuousWithinAt)
    (fun x hx ↦ (dB x (hX.trans_le (ha.trans hx.1))).hasDerivWithinAt)
    (fun x hx ↦ weighted x (Ico_subset_Icc_self hx)) (right_mem_Icc.mpr hab)
  have HB : B b ≤ (2+5*Real.pi)/l := by
    apply div_le_div_of_nonneg_right _ hl.le
    linarith [(amp ha).2,(amp (ha.trans hab)).1,Real.arctan_lt_pi_div_two (y a),Real.neg_pi_div_two_lt_arctan (y b)]
  have tri := norm_sub_le (P b) ((A b:ℂ)*c b)
  simp only [P,add_sub_cancel_right] at tri
  apply tri.trans ((add_le_add (hh.trans HB) (acor b (ha.trans hab))).trans _)
  have he : 24*b/Real.sqrt t=24/l := by dsimp only [l]; rw [div_div_eq_mul_div]
  rw [he,←add_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hl.le
theorem dyadic_envelope
    (ht : 1≤|t|) :
    ‖∫ x in a..b, (amplitude p X x:ℂ)*oscillation t u x‖ ≤ 24*b/Real.sqrt |t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht ⊢
    exact dyadic_positive _ hp hX ha hab ht
  rw [abs_of_nonpos h] at ht ⊢
  have H := dyadic_positive (-u) hp hX ha hab ht
  have he (x : ℝ) : oscillation (-t) (-u) x = (starRingEnd ℂ) (oscillation t u x) := by
    unfold oscillation
    rw [← exp_conj, map_mul, conj_I, conj_ofReal]
    congr 1
    push_cast
    ring
  rw [intervalIntegral.integral_of_le hab] at H ⊢
  have he' (x : ℝ) : (amplitude p X x:ℂ)*oscillation (-t) (-u) x =
      (starRingEnd ℂ) ((amplitude p X x:ℂ)*oscillation t u x) := by rw [he,map_mul,conj_ofReal]
  simp_rw [he'] at H
  rw [integral_conj,norm_conj] at H
  exact H
end
theorem oscillation_hasDerivAt (t u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (oscillation t u) (oscillation t u x*((t/x+u:ℝ)*I)) x := oscillation_deriv t u hx
end GreenMellin

namespace GreenProjectedInverse
open Set
structure Envelope (X : ℝ) where
  rate : NNReal
def Envelope.val {X : ℝ} (a : Envelope X) (x : ℝ) : ℝ :=
  Real.exp ((a.rate:ℝ)*(Real.log X - Real.log x))
def Envelope.unit (X : ℝ) : Envelope X := ⟨0⟩
def Envelope.mul {X : ℝ} (a b : Envelope X) : Envelope X := ⟨a.rate+b.rate⟩
structure Atom (M : ℕ) (X : ℝ) where
  character : DirichletCharacter ℂ M
  height : ℝ
  envelope : Envelope X
namespace Atom
variable {M : ℕ} {X : ℝ}
def unit (M : ℕ) (X : ℝ) : Atom M X := ⟨1,0,Envelope.unit X⟩
def product (a b : Atom M X) : Atom M X :=
  ⟨a.character*b.character,a.height+b.height,a.envelope.mul b.envelope⟩
section
variable (x : ℝ) (u : (ZMod M)ˣ)
include x u
def value (a : Atom M X) : ℂ :=
  (a.envelope.val x : ℂ)*GreenMellin.oscillation a.height 0 x*a.character u
theorem value_unit : value x u (unit M X) = 1 := by
  simp [value,unit,Envelope.unit,Envelope.val,GreenMellin.oscillation,MulChar.one_apply u.isUnit]
theorem value_product (a b : Atom M X) :
    value x u (product a b) = value x u a * value x u b := by
  have h : GreenMellin.oscillation (a.height+b.height) 0 x =
      GreenMellin.oscillation a.height 0 x * GreenMellin.oscillation b.height 0 x := by
    unfold GreenMellin.oscillation
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  simp [value,product,Envelope.mul,Envelope.val,add_mul,Real.exp_add,h,MulChar.mul_apply]; ring
end
def keep (Q : ℕ) (H : ℝ) (a : Atom M X) : Bool := decide (a.character.conductor ≤ Q ∧ |a.height| ≤ H)
def arch (l u β : ℝ) (a : Atom M X) : ℂ :=
  ∫ x in l..u, (a.envelope.val x:ℂ)*GreenMellin.oscillation a.height β x
section
variable {q : ℕ} [NeZero M]
section
variable (h : q∣M) (e : AddChar (ZMod q) ℂ)
include h e
def haar (a : Atom M X) : ℂ :=
  gaussSum a.character (pullAdd h e)/(M.totient:ℂ)
def kernel (l u β : ℝ) (a : Atom M X) :=
  haar h e a * (arch l u β a / (u:ℂ))
theorem haar_norm_le_one (a : Atom M X) :
    ‖haar h e a‖ ≤ 1 := by
  have hpos : (0:ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  rw [haar,norm_div,Complex.norm_natCast,div_le_one hpos,gauss_units]
  apply (norm_sum_le _ _).trans
  simp [norm_mul,unit_norm_eq_one,AddChar.norm_apply,ZMod.card_units_eq_totient]
end
theorem arch_norm_le {l u : ℝ} (β : ℝ) (a : Atom M X) (hX : 0<X) (hl : X ≤ l) (hlu : l ≤ u) :
    ‖arch l u β a‖ ≤ u := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := u) (C := 1)
    (f := fun x => (a.envelope.val x : ℂ)*GreenMellin.oscillation a.height β x) (fun x hx => by
      rw [uIoc_of_le hlu] at hx
      have hb : a.envelope.val x ∈ Set.Icc 0 1 := GreenMellin.amp_bounds a.envelope.rate.2 hX (hl.trans hx.1.le)
      simp [norm_mul,GreenMellin.oscillation,Complex.norm_exp,Real.norm_of_nonneg hb.1,hb.2])
  rw [abs_of_nonneg (sub_nonneg.mpr hlu)] at h
  exact h.trans (by linarith)
theorem kernel_trivial (h : q∣M) (e : AddChar (ZMod q) ℂ) {l u : ℝ}
    (β : ℝ) (a : Atom M X) (hX : 0 < X) (hl : X ≤ l) (hlu : l ≤ u) :
    ‖kernel h e l u β a‖ ≤ 1 := by
  have hu0 := hX.trans_le (hl.trans hlu)
  rw [kernel,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg ((hX.trans_le (hl.trans hlu)).le)]
  exact mul_le_one₀ (haar_norm_le_one h e a) (by positivity) ((div_le_one (hX.trans_le (hl.trans hlu))).mpr (arch_norm_le β a hX hl hlu))
end
theorem high_character {q : ℕ} [NeZero q] [NeZero M] (h : q∣M) (e : AddChar (ZMod q) ℂ)
    (he : e.IsPrimitive) (a : Atom M X) {Q : ℕ} {d : ℝ} (hQ : 0 < Q) (hd : 0 ≤ d)
    (hbudget : 216 ≤ (Q:ℝ)*d^4) (hc : Q < a.character.conductor) : ‖haar h e a‖ ≤ d := by
  have h₁ := large_conductor_bound h a.character e he
  have h₂ : (Q:ℝ)*‖haar h e a‖^4 ≤ 216 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc.le) (pow_nonneg (norm_nonneg _) 4)).trans h₁
  have hh := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hQ : (0:ℝ)<Q)).mp (h₂.trans hbudget)
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hd hh
end Atom
end GreenProjectedInverse

namespace GreenProjectedInverse.Atom
open Set
variable {M q : ℕ} [NeZero M] [NeZero q] {X : ℝ}
theorem high_height (β : ℝ) (a : Atom M X) {l u H d : ℝ}
    (hX : 1 < X) (hl : X ≤ l) (hlu : l ≤ u)
    (hH : 1 ≤ H) (hd : 0 ≤ d) (hb : 24 ≤ d*Real.sqrt H) (ht : H < |a.height|) :
    ‖arch l u β a/(u:ℂ)‖ ≤ d := by
  have hX0 := zero_lt_one.trans hX
  have hu0 := hX0.trans_le (hl.trans hlu)
  have h := GreenMellin.dyadic_envelope β a.envelope.rate.2 hX0 hl hlu (hH.trans ht.le)
  change ‖arch l u β a‖ ≤ _ at h
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hu0.le,div_le_iff₀ hu0]
  apply h.trans
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
  have h₁ := hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.le) hd)
  calc 24*u ≤ (d*Real.sqrt |a.height|)*u := mul_le_mul_of_nonneg_right h₁ hu0.le
       _ = _ := by ring
section
variable (h : q∣M) (e : AddChar (ZMod q) ℂ) (he : e.IsPrimitive)
include h e he
theorem discarded_atom
    {l u H d : ℝ} (β : ℝ) {Q : ℕ} (hX : 1 < X) (hl : X ≤ l) (hlu : l ≤ u)
    (hQ : 0 < Q) (hH : 1 ≤ H) (hd : 0 ≤ d)
    (hc : 216 ≤ (Q:ℝ)*d^4) (ht : 24 ≤ d*Real.sqrt H)
    (a : Atom M X) (ha : keep Q H a = false) :
    ‖kernel h e l u β a‖ ≤ d := by
  have hX0 := zero_lt_one.trans hX
  have hu0 := hX0.trans_le (hl.trans hlu)
  rw [kernel,norm_mul]
  by_cases high : Q < a.character.conductor
  · apply (mul_le_mul (high_character h e he a hQ hd hc high) _ (norm_nonneg _) hd).trans_eq (mul_one _)
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hu0.le,div_le_one hu0]
    exact arch_norm_le β a hX0 hl hlu
  · have htime : H < |a.height| := by
      by_contra! hn
      simp [keep,le_of_not_gt high,hn] at ha
    exact (mul_le_mul (haar_norm_le_one h e a) (high_height β a hX hl hlu hH hd ht htime)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem model_approximation
    {l u H d r : ℝ} (β : ℝ) {Q : ℕ} (hX : 1 < X) (hl : X ≤ l) (hlu : l ≤ u)
    (hQ : 0 < Q) (hH : 1 ≤ H) (hd : 0 ≤ d)
    (hc : 216 ≤ (Q:ℝ)*d^4) (ht : 24 ≤ d*Real.sqrt H)
    (R : Series (Atom M X)) (hr : 0 ≤ r) (hr1 : r < 1) (hR : mass R ≤ r) (K : ℕ) :
    let S := approx product (keep Q H) (unit M X) R K
    let F := kernel h e l u β
    ‖eval F S+eval F (mul product R S)-F (unit M X)‖ ≤ r^(K+1)+r/(1-r)*d :=
  tested_bound product (keep Q H) (unit M X) R _ K hr hr1 hR hd
    (fun a => kernel_trivial h e β a (zero_lt_one.trans hX) hl hlu)
    (discarded_atom h e he β hX hl hlu hQ hH hd hc ht)
end
end GreenProjectedInverse.Atom

namespace GreenProjectedInverse
def decay (σ x : ℝ) : ℝ := x^(-σ)
def zeroEnvelope {X σ : ℝ} (_ : 1<X) (hσ : 0≤σ) : Envelope X := ⟨⟨σ,hσ⟩⟩
theorem zeroEnvelope_val {X x σ : ℝ} (hX : 1<X) (hσ : 0≤σ) (hx : 0<x) :
    (zeroEnvelope hX hσ).val x = decay σ x / decay σ X := by
  rw [decay,decay,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos (zero_lt_one.trans hX),← Real.exp_sub]
  change Real.exp (σ*(Real.log X-Real.log x)) = _
  congr 1; ring
end GreenProjectedInverse

namespace GreenProjectedInverse.Atom
open Set GreenMellin
variable {M q : ℕ} [NeZero M] {X : ℝ}
theorem phase_product (t β x : ℝ) : GreenMellin.oscillation t 0 x * GreenMellin.oscillation 0 β x =
    oscillation t β x := by
  unfold GreenMellin.oscillation
  rw [← Complex.exp_add]
  congr 1; push_cast; ring
theorem phase_continuous {l u : ℝ} (t β : ℝ) (hl : 0 < l) :
    ContinuousOn (oscillation t β) (Icc l u) := by
  exact fun x hx => (oscillation_hasDerivAt t β (hl.trans_le hx.1)).continuousAt.continuousWithinAt
section
variable {M : ℕ} {X a b : ℝ}
theorem value_cont (ha : 1<a) (v : Atom M X) (u : (ZMod M)ˣ) :
    ContinuousOn (fun x => Atom.value x u v) (Icc a b) := by
  intro x hx
  have hp := zero_lt_one.trans_le (ha.le.trans hx.1)
  exact (((amp_deriv v.envelope.rate X hp).ofReal_comp.mul
    (oscillation_hasDerivAt v.height 0 hp)).mul_const _).continuousAt.continuousWithinAt
theorem eval_cont (ha : 1<a) (Z : Series (Atom M X)) (u : (ZMod M)ˣ) :
    ContinuousOn (fun x => eval (Atom.value x u) Z) (Set.Icc a b) := by
  induction Z with
  | nil => exact continuousOn_const
  | cons w Z ih => exact (continuousOn_const.mul (value_cont ha w.2 u)).add ih
end
theorem integral_rows {l u : ℝ} (ha : 1<l) (hlu : l≤u) (s : Series (Atom M X))
    (H : (ZMod M)ˣ→ℂ) (G : (ZMod M)ˣ→ℝ→ℂ) (hG : ∀ z, ContinuousOn (G z) (Icc l u)) (c : ℂ) :
    (∑ z : (ZMod M)ˣ, H z*∫ x in l..u, G z x*eval (value x z) s)/c =
      eval (fun v => (∑ z : (ZMod M)ˣ, H z*∫ x in l..u, G z x*value x z v)/c) s := by
  induction s with
  | nil => simp
  | cons w s ih =>
    have pt (z : (ZMod M)ˣ) : (∫ x in l..u,G z x*eval (value x z) (w::s)) =
        w.1*(∫ x in l..u,G z x*value x z w.2)+(∫ x in l..u,G z x*eval (value x z) s) := by
      have A : IntervalIntegrable (fun x => w.1*(G z x*value x z w.2)) volume l u :=
        (continuousOn_const.mul ((hG z).mul (value_cont ha w.2 z))).intervalIntegrable_of_Icc hlu
      have B := ((hG z).mul (eval_cont ha s z)).intervalIntegrable_of_Icc (μ:=volume) hlu
      change IntervalIntegrable (fun x => G z x*eval (value x z) s) volume l u at B
      rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add A B]
      apply intervalIntegral.integral_congr; intro x _; dsimp only; rw [eval_cons]; ring
    rw [eval_cons,←ih]
    simp_rw [pt,mul_add]
    rw [sum_add_distrib,add_div]
    congr 1; rw [←mul_div_assoc,mul_sum]
    congr 1; apply sum_congr rfl; intros; ring
theorem tested_integral (s : Series (Atom M X)) (h : q∣M) (e : AddChar (ZMod q) ℂ)
    {l u : ℝ} (β : ℝ) (hX : 1 < X) (hl : X ≤ l) (hlu : l ≤ u) :
    eval (kernel h e l u β) s =
    (∑ z : (ZMod M)ˣ, pullAdd h e z * ∫ x in l..u,
      eval (value x z) s * oscillation 0 β x)/((M.totient:ℂ)*(u:ℂ)) := by
  let G := oscillation 0 β
  have ex := integral_rows (X:=X) (hX.trans_le hl) hlu s (fun z => pullAdd h e z) (fun _ => G)
    (fun _ => phase_continuous _ _ (by linarith)) ((M.totient:ℂ)*u)
  simp_rw [mul_comm (G _)] at ex
  rw [ex]
  congr 1; funext v
  have hi (z : (ZMod M)ˣ) : (∫ x in l..u,value x z v*G x) = v.character z*arch l u β v := by
    rw [arch,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _; dsimp only [value,G]; rw [←phase_product v.height β x]; ring
  simp_rw [hi]
  simp only [kernel,haar,gauss_units,div_eq_mul_inv,mul_inv_rev,sum_mul]
  apply sum_congr rfl; intro z _; ring
end GreenProjectedInverse.Atom

section
namespace LeanLab.PNTPort.LargeSieve
open Complex Real
/-- `e x = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (I * ((2 * π * x : ℝ) : ℂ))
/-- Distance from `x` to the nearest integer. -/
noncomputable def dist0 (x : ℝ) : ℝ := |x - round x|
lemma dist0_nonneg (x : ℝ) : 0 ≤ dist0 x := abs_nonneg _
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← exp_conj, map_mul, conj_I, conj_ofReal]
  congr 1
  push_cast
  ring
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [mul_comm]
  exact norm_exp_ofReal_mul_I _
lemma e_int (z : ℤ) : e z = 1 := by
  unfold e
  rw [show I * ((2 * π * (z : ℝ) : ℝ) : ℂ) = (z : ℂ) * (2 * π * I) by push_cast; ring]
  exact exp_int_mul_two_pi_mul_I z
lemma e_sub_round (x : ℝ) : e (x - round x) = e x := by
  rw [sub_eq_add_neg, e_add, show (-(round x : ℝ)) = ((-round x : ℤ) : ℝ) by push_cast; ring,
    e_int, mul_one]
lemma e_nat_mul (k : ℕ) (x : ℝ) : e (k * x) = e x ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
/-- `|sin(πt)| ≥ 2|t|` for `|t| ≤ 1/2`. -/
lemma two_abs_le_abs_sin {t : ℝ} (ht : |t| ≤ 1 / 2) : 2 * |t| ≤ |Real.sin (π * t)| := by
  have h := mul_le_sin (x:=π*|t|) (by positivity) (by nlinarith [pi_pos])
  rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ pi_ne_zero] at h
  rcases le_or_gt 0 t with ht'|ht' <;> simp_all [abs_of_nonneg,abs_of_neg,mul_neg,Real.sin_neg] <;> grind [le_abs_self,neg_le_abs]
lemma four_dist0_le (θ : ℝ) : 4 * dist0 θ ≤ ‖e θ - 1‖ := by
  rw [← e_sub_round]
  set t := θ - round θ with ht
  have hb : |t| ≤ 1 / 2 := abs_sub_round θ
  unfold e
  rw [norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have := two_abs_le_abs_sin hb
  rw [show 2 * π * t / 2 = π * t by ring]
  unfold dist0
  rw [← ht]
  linarith
end LeanLab.PNTPort.LargeSieve
namespace LeanLab.PNTPort.BV
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
/-- Λ cut to `n ≤ u`. -/
noncomputable def vF (u : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ u then Λ n else 0, by simp⟩
/-- Λ cut to `u < n`. -/
noncomputable def vF' (u : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if u < n then Λ n else 0, by simp⟩
/-- μ cut to `n ≤ v`. -/
noncomputable def vG (v : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ v then (μ n : ℝ) else 0, by simp⟩
@[simp] lemma vF_apply (u n : ℕ) : vF u n = if n ≤ u then Λ n else 0 := rfl
@[simp] lemma vF'_apply (u n : ℕ) : vF' u n = if u < n then Λ n else 0 := rfl
@[simp] lemma vG_apply (v n : ℕ) : vG v n = if n ≤ v then (μ n : ℝ) else 0 := rfl
lemma af_sub_apply (f g : ArithmeticFunction ℝ) (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, sub_eq_add_neg]
lemma vF_add_vF' (u : ℕ) : vF u + vF' u = Λ := by
  ext n
  simp only [ArithmeticFunction.add_apply, vF_apply, vF'_apply]
  by_cases h : n ≤ u
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]
/-- The ring identity behind Vaughan's identity. -/
lemma vaughan_ring (u v : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      vF u - vF u * vG v * (ζ : ArithmeticFunction ℝ) + vG v * log
        + (vF' u - vF' u * ((ζ : ArithmeticFunction ℝ) * vG v)) := by
  rw [← vonMangoldt_mul_zeta, ← vF_add_vF' u]
  ring
section
variable (v k : ℕ)
/-- `(ζ * G)(k)` as a sum over divisors. -/
lemma zeta_mul_vG_apply :
    ((ζ : ArithmeticFunction ℝ) * vG v) k =
      ∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0) := by
  rw [coe_zeta_mul_apply]
  rfl
/-- For `1 ≤ k ≤ v`, the truncated Möbius sum equals `[k = 1]`. -/
lemma trunc_moebius_sum_of_le (hk : k ≤ v) :
    ∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0) = if k = 1 then 1 else 0 := by
  have h : ∀ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0) = (μ : ArithmeticFunction ℝ) d := by
    intro d hd
    have hdk : d ≤ k := Nat.divisor_le hd
    simp only [hdk.trans hk, ite_true, intCoe_apply]
  rw [Finset.sum_congr rfl h, ← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
/-- The easy bound on the truncated Möbius sum. -/
theorem abs_trunc_moebius_sum_le :
    |∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0)| ≤ k.divisors.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum (g:=fun _ ↦ (1:ℝ)) (fun d _ ↦ ?_)) (by simp))
  split_ifs
  · exact_mod_cast abs_moebius_le_one (n:=d)
  · simp
end
end LeanLab.PNTPort.BV
namespace LeanLab.PNTPort.BV
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable def gV (v k : ℕ) : ℝ := ∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0)
section
variable {M : Type*} [AddCommMonoid M]
lemma sum_Icc_divisorsAntidiagonal (f : ℕ × ℕ → M) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, f p =
      ∑ t ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / t), f (t, r) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2.1,x.2.2⟩) (fun y _ => ⟨y.1*y.2,(y.1,y.2)⟩) ?_ ?_ ?_ (by rintro ⟨_,_⟩ _; rfl) (by intro _ _; rfl)
  · rintro ⟨n,a,b⟩ h
    simp only [mem_sigma, mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨_,hle⟩,rfl,hne⟩ := h
    have ha : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
    have hb : 0<b := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
    rw [Nat.le_div_iff_mul_le ha]; exact ⟨⟨ha,by nlinarith⟩,hb,by simpa [mul_comm] using hle⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    rw [Nat.le_div_iff_mul_le h.1.1,mul_comm b a] at h
    exact ⟨⟨Nat.mul_pos h.1.1 h.2.1,h.2.2⟩,trivial,(Nat.mul_pos h.1.1 h.2.1).ne'⟩
  · rintro ⟨n,a,b⟩ h
    obtain ⟨⟨_,_⟩,rfl,_⟩ := (show _ ∧ a*b=n ∧ n≠0 from by simpa [mem_sigma,mem_Icc] using h)
    rfl
lemma log_nat_mono (h : ℕ) : Real.log (h : ℝ) ≤ Real.log ((h + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · exact Real.log_le_log (by exact_mod_cast hh) (by push_cast; linarith)
lemma sum_Ioc_dyadic (f : ℕ → M) (u J : ℕ) :
    ∑ t ∈ Ioc u (u * 2 ^ J), f t = ∑ j ∈ range J, ∑ t ∈ Ioc (u * 2 ^ j) (u * 2 ^ j + u * 2 ^ j), f t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, show u * 2 ^ (J + 1) = u * 2 ^ J + u * 2 ^ J by ring]
    rw [sum_Ioc_consecutive _ (by nlinarith [Nat.one_le_two_pow (n := J)]) (by omega)]
end
lemma abs_gV_le (v r : ℕ) : |gV v r| ≤ (r.divisors.card : ℝ) := by
  unfold gV; exact abs_trunc_moebius_sum_le v r
end LeanLab.PNTPort.BV
namespace LeanLab.HeathBrown1985
open Real
open scoped Classical
theorem sum_inv_Icc_le_log (n : ℕ) : ∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  simpa [harmonic_eq_sum_Icc] using this
end LeanLab.HeathBrown1985
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
open LeanLab.PNTPort.LargeSieve
/-- `G Y θ = min (Y, 1/(2‖θ‖))`, and `Y` when `θ` is an integer. -/
noncomputable def G (Y θ : ℝ) : ℝ := if dist0 θ = 0 then Y else min Y (1 / (2 * dist0 θ))
lemma G_le (Y θ : ℝ) : G Y θ ≤ Y := by
  unfold G; split_ifs
  · exact le_rfl
  · exact min_le_left _ _
lemma G_le_inv {Y θ : ℝ} (h : 0 < dist0 θ) : G Y θ ≤ 1 / (2 * dist0 θ) := by
  unfold G; rw [if_neg h.ne']; exact min_le_right _ _
lemma G_nonneg {Y : ℝ} (hY : 0 ≤ Y) (θ : ℝ) : 0 ≤ G Y θ := by
  unfold G; split_ifs with h
  · exact hY
  · have : 0 < dist0 θ := lt_of_le_of_ne (dist0_nonneg θ) (Ne.symm h)
    exact le_min hY (by positivity)
lemma G_mono {Y Y' : ℝ} (h : Y ≤ Y') (θ : ℝ) : G Y θ ≤ G Y' θ := by
  unfold G; split_ifs
  · exact h
  · exact min_le_min_right _ h
/-- `‖∑_{M < n ≤ M + K} e(nθ)‖ ≤ G K θ`. -/
theorem norm_sum_Ioc_e_le (M K : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ioc M (M + K), e (n * θ)‖ ≤ G K θ := by
  have hK : ‖∑ n ∈ Ioc M (M+K), e (n*θ)‖ ≤ K := (norm_sum_le ..).trans (by simp [norm_e])
  unfold G; split_ifs with h
  · exact hK
  refine le_min hK ?_
  have hd := four_dist0_le θ
  have hp := lt_of_le_of_ne (dist0_nonneg θ) (Ne.symm h)
  have hne : e θ≠1 := by intro H; simp [H] at hd; linarith
  rw [show Ioc M (M+K)=Ico (M+1) (M+K+1) by ext n; simp]
  simp_rw [e_nat_mul]
  rw [geom_sum_Ico hne (by omega),norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by positivity)]
  have hnum := norm_sub_le (e θ^(M+K+1)) (e θ^(M+1))
  simp only [norm_pow,norm_e,one_pow] at hnum
  nlinarith only [mul_le_mul_of_nonneg_right hnum (mul_nonneg (by norm_num : 0≤(2:ℝ)) hp.le),hd]
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
open LeanLab.PNTPort.LargeSieve
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
open LeanLab.PNTPort.LargeSieve
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open LeanLab.PNTPort.LargeSieve
open LeanLab.PNTPort.BV (gV sum_Icc_divisorsAntidiagonal
  log_nat_mono)
/-- The exponential sum `S(α) = ∑_{n ≤ N} Λ(n) e(αn)`. -/
noncomputable def S (N : ℕ) (α : ℝ) : ℂ := ∑ n ∈ Icc 1 N, (Λ n : ℂ) * e (n * α)
noncomputable def cT2 (u v t : ℕ) : ℝ :=
  ∑ y ∈ t.divisorsAntidiagonal, (if y.1 ≤ u ∧ y.2 ≤ v then Λ y.1 * (μ y.2 : ℝ) else 0)
noncomputable def T1 (N u : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, ((if n ≤ u then Λ n else 0 : ℝ) : ℂ) * e (n * α)
noncomputable def T2 (N u v : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / t), (cT2 u v t : ℂ) * e ((t * r : ℕ) * α)
noncomputable def T3 (N v : ℕ) (α : ℝ) : ℂ :=
  ∑ d ∈ Icc 1 N, ∑ h ∈ Icc 1 (N / d),
    ((if d ≤ v then (μ d : ℝ) * Real.log h else 0 : ℝ) : ℂ) * e ((d * h : ℕ) * α)
noncomputable def T4 (N u v : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / m),
    ((if u < m ∧ v < k then Λ m * gV v k else 0 : ℝ) : ℂ) * e ((m * k : ℕ) * α)
lemma conv_e {F : ℕ × ℕ → ℝ} (N : ℕ) (α : ℝ) :
    ∑ n ∈ Icc 1 N, ((∑ p ∈ n.divisorsAntidiagonal, F p : ℝ) : ℂ) * e (n * α) =
      ∑ t ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / t), (F (t, r) : ℂ) * e ((t * r : ℕ) * α) := by
  rw [← sum_Icc_divisorsAntidiagonal (fun p => (F p : ℂ) * e ((p.1 * p.2 : ℕ) * α))]
  refine sum_congr rfl fun n _ => ?_
  rw [ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(Nat.mem_divisorsAntidiagonal.1 hp).1]
open scoped ArithmeticFunction.zeta
open LeanLab.PNTPort.BV
theorem S_decomp (N u v : ℕ) (hv : 1 ≤ v) (α : ℝ) :
    S N α = T1 N u α - T2 N u v α + T3 N v α - T4 N u v α := by
  let F (g : ArithmeticFunction ℝ) : ℂ := ∑ n ∈ Icc 1 N, (g n:ℂ)*e (n*α)
  have cv (g h : ArithmeticFunction ℝ) : F (g*h) =
      ∑ t∈Icc 1 N, ∑ r∈Icc 1 (N/t), (g t*h r:ℝ)*e ((t*r:ℕ)*α) :=
    conv_e (F:=fun p ↦ g p.1*h p.2) N α
  let z := (ζ : ArithmeticFunction ℝ)
  have ringId : (Λ : ArithmeticFunction ℝ)=vF u - vF u*vG v*z + vG v*ArithmeticFunction.log - vF' u*(z*vG v-1) := by
    rw [vaughan_ring u v]; dsimp only [z]; ring
  have heads (t : ℕ) : (vF u*vG v) t=cT2 u v t := by
    rw [ArithmeticFunction.mul_apply,cT2]
    exact sum_congr rfl fun p _ ↦ by by_cases h : p.1≤u <;> simp [h,mul_ite]
  have tail (r : ℕ) : (z*vG v-1) r=if v<r then gV v r else 0 := by
    rw [af_sub_apply,zeta_mul_vG_apply,ArithmeticFunction.one_apply]
    by_cases h : r≤v
    · simp [trunc_moebius_sum_of_le _ _ h,not_lt.mpr h]
    · simp [not_le.mp h,show r≠1 by omega,gV]
  change F Λ=_
  rw [ringId,show F (vF u - vF u*vG v*z + vG v*ArithmeticFunction.log - vF' u*(z*vG v-1)) =
    F (vF u)-F (vF u*vG v*z)+F (vG v*ArithmeticFunction.log)-F (vF' u*(z*vG v-1)) by
    simp only [F,af_sub_apply,ArithmeticFunction.add_apply,Complex.ofReal_sub,Complex.ofReal_add,
      sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]]
  rw [cv,cv,cv]
  congr 1
  · congr 1
    · congr 1
      unfold T2
      refine sum_congr rfl fun t _ ↦ sum_congr rfl fun r hr ↦ ?_
      have hr0 := Nat.ne_of_gt (mem_Icc.mp hr).1
      simp [z,heads,zeta_apply_ne hr0]
    · unfold T3
      refine sum_congr rfl fun t _ ↦ sum_congr rfl fun r _ ↦ ?_
      simp [ite_mul]
  · unfold T4
    refine sum_congr rfl fun t _ ↦ sum_congr rfl fun r _ ↦ ?_
    by_cases h : u<t <;> simp [tail,h,mul_ite]
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open LeanLab.PNTPort.LargeSieve
open LeanLab.PNTPort.BV (gV log_nat_mono)
lemma norm_sum_e_Icc_le (K t : ℕ) (α : ℝ) :
    ‖∑ r ∈ Icc 1 K, e ((t * r : ℕ) * α)‖ ≤ G K (α * t) := by
  convert norm_sum_Ioc_e_le 0 K (α*t) using 2
  simp only [zero_add]
  congr 1
  funext r
  congr 1; push_cast; ring
/-- Abel summation with initial sums bounded up to `Y`. -/
lemma norm_sum_log_le' (c : ℕ → ℂ) (B : ℝ) (Y : ℕ)
    (hB : ∀ k ≤ Y, ‖∑ h ∈ Icc 1 k, c h‖ ≤ B) :
    ‖∑ h ∈ Icc 1 Y, (Real.log h : ℂ)*c h‖ ≤ 2*Real.log Y*B := by
  let P (k:ℕ) := ∑ h∈Icc 1 k,c h
  let L (k:ℕ) := Real.log k
  let R (k:ℕ) := (L k:ℂ)*P k-∑ h∈Icc 1 k,(L h:ℂ)*c h
  have H (k) (h : k≤Y) : ‖R k‖≤L k*B := by
    induction k with
    | zero => simp [R,P,L]
    | succ n ih =>
      have he : R (n+1)=R n+((L (n+1)-L n:ℝ):ℂ)*P n := by
        simp only [R,P,sum_Icc_succ_top (by omega : 1≤n+1),ofReal_sub]; ring
      have hm := sub_nonneg.mpr (log_nat_mono n)
      rw [he]
      apply (norm_add_le ..).trans
      rw [norm_mul,norm_real,norm_of_nonneg hm]
      linarith only [ih (by omega),mul_le_mul_of_nonneg_left (hB n (by omega)) hm]
  have ht := norm_sub_le ((L Y:ℂ)*P Y) (R Y)
  simp only [R,sub_sub_cancel] at ht
  rw [norm_mul,norm_real,norm_of_nonneg (log_natCast_nonneg Y)] at ht
  linarith only [ht,H Y le_rfl,mul_le_mul_of_nonneg_left (hB Y le_rfl) (log_natCast_nonneg Y)]
lemma G_floor_le (N t : ℕ) (θ : ℝ) : G ((N / t : ℕ) : ℝ) θ ≤ G ((N : ℝ) / t) θ :=
  G_mono Nat.cast_div_le θ
lemma log_le_of_le {a N : ℕ} (h : a ≤ N) : Real.log a ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · rw [h0]; simpa using log_natCast_nonneg N
  · exact log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
theorem norm_T1_le (N u : ℕ) (α : ℝ) : ‖T1 N u α‖ ≤ (Real.log 4 + 4) * u := by
  unfold T1
  refine (norm_sum_le _ _).trans ?_
  have hψ := Chebyshev.psi_le_const_mul_self (x := (u : ℝ)) (by positivity)
  rw [Chebyshev.psi, Nat.floor_natCast] at hψ
  simp only [norm_mul,norm_e,mul_one,norm_real]
  have nn (n : ℕ) : 0 ≤ (if n≤u then Λ n else 0) := by split_ifs <;> positivity
  simp_rw [norm_of_nonneg (nn _)]
  rw [←sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg (t:=Ioc 0 u) (fun n hn => by
    simp only [mem_filter,mem_Icc,mem_Ioc] at hn ⊢; omega) (fun _ _ _ => vonMangoldt_nonneg)).trans
  linarith
lemma abs_cT2_le (u v t : ℕ) : |cT2 u v t| ≤ Real.log t := by
  unfold cT2
  rw [←vonMangoldt_sum, ←Nat.sum_divisorsAntidiagonal (fun a _ ↦ Λ a)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
  split_ifs
  · rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (by exact_mod_cast abs_moebius_le_one (n:=y.2))
  · simp [vonMangoldt_nonneg]
lemma cT2_eq_zero {u v t : ℕ} (ht : u * v < t) : cT2 u v t = 0 := by
  refine sum_eq_zero fun y hy ↦ if_neg ?_
  rintro ⟨hu,hv⟩
  exact ht.not_ge ((Nat.mem_divisorsAntidiagonal.1 hy).1 ▸ Nat.mul_le_mul hu hv)
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
open LeanLab.PNTPort.LargeSieve
/-- The `m`-set where both `m k₁ ≤ N` and `m k₂ ≤ N`, inside `(M, 2M]`, is an interval. -/
lemma filter_Ioc_eq (M N k₁ k₂ : ℕ) (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    (Ioc M (M + M)).filter (fun m => m * k₁ ≤ N ∧ m * k₂ ≤ N) =
      Ioc M (M + min M (min (N / k₁) (N / k₂) - M)) := by
  ext m
  simp only [mem_filter, mem_Ioc]
  rw [← Nat.le_div_iff_mul_le (by omega), ← Nat.le_div_iff_mul_le (by omega)]
  omega
lemma e_mul_conj (x y : ℝ) : e x * (starRingEnd ℂ) (e y) = e (x - y) := by
  rw [← e_neg, ← e_add]; ring_nf
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real ArithmeticFunction
open LeanLab.PNTPort.LargeSieve
open LeanLab.PNTPort.BV (gV abs_gV_le sum_Ioc_dyadic)
/-- The Type II coefficient `b_k = g_v(k)` for `k > v`, else `0`. -/
noncomputable def bII (v k : ℕ) : ℝ := if v < k then gV v k else 0
/-- The dyadic block of `T₄`. -/
noncomputable def blockII (N v M : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Ioc M (M + M), ∑ k ∈ Icc 1 (N / m), ((Λ m * bII v k : ℝ) : ℂ) * e ((m * k : ℕ) * α)
lemma sum_bII_sq_eq_zero {v K : ℕ} (h : K ≤ v) : ∑ k ∈ Icc 1 K, bII v k ^ 2 = 0 := by
  refine sum_eq_zero fun k hk => ?_
  have := (mem_Icc.1 hk).2
  unfold bII; rw [if_neg (by omega)]; simp
/-- `T₄` as a sum of dyadic blocks. -/
lemma T4_eq_blocks (N u v : ℕ) (α : ℝ) {J : ℕ} (hJ : N ≤ u * 2 ^ J) :
    T4 N u v α = ∑ j ∈ range J, blockII N v (u * 2 ^ j) α := by
  set f : ℕ → ℂ := fun m => ∑ k ∈ Icc 1 (N / m),
    ((Λ m * bII v k : ℝ) : ℂ) * e ((m * k : ℕ) * α) with hf
  have h1 : T4 N u v α = ∑ m ∈ Icc 1 N, if u < m then f m else 0 := by
    unfold T4
    refine sum_congr rfl fun m _ => ?_
    by_cases h : u < m
    · simp [f,bII,h,mul_ite]
    · simp [h]
  have h2 : (∑ m ∈ Icc 1 N, if u < m then f m else 0) = ∑ m ∈ Ioc u (u * 2 ^ J), f m := by
    rw [← sum_filter]
    apply sum_subset
    · intro m hm; simp only [mem_filter, mem_Icc, mem_Ioc] at hm ⊢; omega
    · intro m hm hm'
      simp only [mem_filter, mem_Icc, mem_Ioc] at hm hm'
      have hNm : N < m := by omega
      rw [hf]; simp only
      rw [Nat.div_eq_of_lt hNm]; simp
  rw [h1, h2, sum_Ioc_dyadic]
  rfl
lemma natLog_le (N : ℕ) : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have hp := Nat.pow_log_le_self 2 h.ne'
    have hpr : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast hp
    have := log_le_log (by positivity) hpr
    rw [log_pow] at this
    have h2 := log_two_gt_d9
    have hl0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real
lemma floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.2 hx
  rcases le_or_gt 2 x with h | h
  · linarith
  · linarith
lemma log4_bounds : 0 ≤ Real.log 4 ∧ Real.log 4 < 2 := by
  refine ⟨log_nonneg (by norm_num), ?_⟩
  have := log_two_lt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
end LeanLab.PNTPort.Vinogradov
namespace LeanLab.PNTPort.Vinogradov
open Complex Real ZMod
open LeanLab.PNTPort.LargeSieve
/-- Dirichlet's theorem in reduced form. -/
lemma dirichlet_reduced (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ IsCoprime a (q : ℤ) ∧
      |α - a / q| ≤ 1 / ((q : ℝ) * (Q + 1)) := by
  obtain ⟨r,hr,hq⟩ := exists_rat_abs_sub_le_and_den_le α hQ
  refine ⟨r.num,r.den,r.pos,hq,?_,?_⟩
  · simpa [Int.isCoprime_iff_gcd_eq_one,Int.gcd] using r.reduced
  · simpa [Rat.cast_def,mul_comm] using hr
end LeanLab.PNTPort.Vinogradov
end

namespace GreenPower

theorem scale_window {n m : ℕ} (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ (u : Fin (n+1) → ℂ) (a : Fin (n+1)), u a = 1 → (∀ l, ‖u l‖ ≤ 1) →
      ∃ j ≤ n, c ≤ ‖∑ l, u l^(m+j)‖)
    (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    ∃ j ≤ n, c * ‖z i‖^(m+j) ≤ ‖∑ l, z l^(m+j)‖ := by
  classical
  obtain ⟨a,_,hmax⟩ := univ.exists_max_image (fun l => ‖z l‖) ⟨i,mem_univ i⟩
  by_cases h : z a = 0
  · have hi : z i = 0 := norm_le_zero_iff.mp (by simpa [h] using hmax i (mem_univ i))
    exact ⟨0,Nat.zero_le _,by simp [hi,hm.ne']⟩
  let u (l) := z l / z a
  have hza := norm_pos_iff.mpr h
  have hu (l) : ‖u l‖ ≤ 1 := by simpa [u,norm_div,div_le_one hza] using hmax l (mem_univ l)
  obtain ⟨j,hj,hj'⟩ := bound u a (div_self h) hu
  have he : ∑ l, u l^(m+j) = (∑ l, z l^(m+j)) / z a^(m+j) := by simp [u,div_pow,sum_div]
  rw [he,norm_div,norm_pow,le_div_iff₀ (pow_pos hza _)] at hj'
  refine ⟨j,hj,le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax i (mem_univ i)) _) hc) hj'⟩
end GreenPower

namespace GreenRecurrence

private theorem resolvent_on {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (w : ℂ)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1)
    (hdw : ∀ i, d i ≤ ‖w-z i‖) (hwz : ∀ i, w ≠ z i) (hz : ∀ i, ‖z i‖ ≤ 1)
    (T : Finset ι) (b : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ j < T.card, ‖∑ i ∈ T, b i * z i ^ j‖ ≤ B) :
    (∏ i ∈ T, d i) * ‖∑ i ∈ T, b i / (w-z i)‖ ≤ (2^T.card-1)*B := by
  induction T using Finset.induction_on generalizing b B with
  | empty => simp
  | @insert t T ht ih =>
    let c (i : ι) := (z i-z t)*b i
    let S (j : ℕ) := ∑ i ∈ insert t T, b i * z i ^ j
    have hs (j) (hj : j ≤ T.card) : ‖S j‖ ≤ B :=
      hS j (by simp [ht]; omega)
    have hc (j) : ∑ i ∈ T, c i*z i^j = S (j+1)-z t*S j := by
      dsimp [S,c]
      simp only [sum_insert ht, pow_succ, mul_add, mul_sum]
      rw [add_sub_add_comm, ← sum_sub_distrib]
      have hzero : b t * (z t ^ j * z t) - z t * (b t * z t ^ j) = 0 := by ring
      rw [hzero, zero_add]
      apply sum_congr rfl
      intro i _
      ring
    have hSc (j) (hj : j < T.card) : ‖∑ i ∈ T, c i*z i^j‖ ≤ 2*B := by
      rw [hc]
      calc
        _ ≤ ‖S (j+1)‖ + ‖z t * S j‖ := norm_sub_le _ _
        _ ≤ B + 1 * B := by
          rw [norm_mul]
          exact add_le_add (hs _ hj) (mul_le_mul (hz t) (hs _ hj.le) (norm_nonneg _) (by norm_num))
        _ = _ := by ring
    have H := ih c (by positivity : 0 ≤ 2*B) hSc
    have he : (w-z t)*(∑ i ∈ insert t T, b i / (w-z i)) =
        S 0 + ∑ i ∈ T, c i / (w-z i) := by
      simp only [S, pow_zero, mul_one, sum_insert ht, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
      have hw : w-z t ≠ 0 := sub_ne_zero.mpr (hwz t)
      rw [mul_div_cancel₀ _ hw]
      congr 1
      apply sum_congr rfl
      intro i _
      dsimp [c]
      field_simp [sub_ne_zero.mpr (hwz i)]
      ring
    have hp : 0 ≤ ∏ i ∈ T, d i := prod_nonneg (fun i _ => hd i)
    have hp1 : ∏ i ∈ T, d i ≤ 1 := prod_le_one₀ (fun i _ => hd i) (fun i _ => hd1 i)
    rw [prod_insert ht, card_insert_of_notMem ht, pow_succ]
    calc
      _ ≤ (∏ i ∈ T, d i) * ‖(w-z t)*(∑ i ∈ insert t T, b i/(w-z i))‖ := by
        rw [norm_mul, mul_comm (d t), mul_assoc]
        gcongr
        exact hdw t
      _ ≤ (∏ i ∈ T, d i) * (‖S 0‖ + ‖∑ i ∈ T, c i / (w-z i)‖) := by
        rw [he]; gcongr; exact norm_add_le _ _
      _ ≤ _ := by
        rw [mul_add]
        have h0 := mul_le_mul hp1 (hs 0 (Nat.zero_le _)) (norm_nonneg _) zero_le_one
        linarith
/-- Clearing the poles of the shifted moment generating function only uses its first N
moments. The estimate holds with multiplicities. -/
theorem resolvent_bound {N M : ℕ} (z : Fin N → ℂ) (w : ℂ) {r B : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hw : ‖w‖ = r) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hsep : ∀ i, r ≠ ‖z i‖) (hB : 0 ≤ B)
    (hS : ∀ j < N, ‖∑ i, z i ^ (M+1+j)‖ ≤ B) :
    (∏ i, |r - ‖z i‖|) * ‖∑ i, z i ^ (M+1) / (w-z i)‖ ≤ (2^N-1)*B := by
  simpa using resolvent_on z w (fun i => |r - ‖z i‖|) (fun _ => abs_nonneg _)
    (fun i => abs_le.mpr ⟨by linarith [hz i], by linarith [norm_nonneg (z i)]⟩)
    (fun i => by simpa [hw] using abs_norm_sub_norm_le w (z i))
    (fun i h => hsep i (hw.symm.trans (congrArg norm h))) hz univ (fun i => z i^(M+1)) hB
    (by simpa only [card_univ, Fintype.card_fin, ← pow_add] using hS)
end GreenRecurrence

namespace GreenCircle
open Complex Real
private theorem reciprocal_integral (a : ℂ) {r : ℝ} (hr : 0<r) (hs : r≠‖a‖) (M : ℕ) :
    (∮ t in C(0,r⁻¹), a^(M+1)*t^M/(1-t*a)) =
      if r<‖a‖ then -(2*π*I) else 0 := by
  by_cases ha : a=0
  · simp [ha,not_lt.mpr hr.le,circleIntegral]
  let F (t : ℂ) := -(a*t)^M
  have eqn (t : ℂ) : a^(M+1)*t^M/(1-t*a)= F t/(t-a⁻¹) := by
    rw [show 1-t*a= -(t-a⁻¹)*a by field_simp; ring]
    dsimp [F]; rw [pow_succ,mul_pow,show a^M*a*t^M=a^M*t^M*a by ring,mul_div_mul_right _ _ ha,div_neg,neg_div]
  simp_rw [eqn]
  have poly : Differentiable ℂ F := by unfold F; fun_prop
  split_ifs with h
  · have hin : a⁻¹∈ball (0:ℂ) r⁻¹ := by
      simpa [mem_ball,norm_inv] using (inv_lt_inv₀ (hr.trans h) hr).mpr h
    have H := poly.differentiableOn.circleIntegral_sub_inv_smul hin
    simpa [div_eq_inv_mul,smul_eq_mul,F,ha] using H
  · have hl : ‖a‖<r := lt_of_le_of_ne (le_of_not_gt h) hs.symm
    have hd (z : ℂ) (hz : z∈closedBall 0 r⁻¹) : z-a⁻¹≠0 := by
      rintro he
      have hz' : ‖a‖⁻¹ ≤ r⁻¹ := by simpa [sub_eq_zero.mp he] using hz
      exact (not_le_of_gt ((inv_lt_inv₀ hr (norm_pos_iff.mpr ha)).mpr hl)) hz'
    exact ((poly.differentiableOn.div (differentiable_id.sub_const _).differentiableOn hd).mono
      closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero (inv_pos.mpr hr).le
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem exterior_bound {N M : ℕ} (z : Fin N → ℂ) {r C : ℝ} (hr : 0<r)
    (hsep : ∀ i,r≠‖z i‖) (ha : ∃ i,r<‖z i‖)
    (hb : ∀ t : ℂ, ‖t‖=r → ‖∑ i,z i^(M+1)/(t-z i)‖≤C) : r^M≤C := by
  classical
  let R := r⁻¹
  let K (i : Fin N) (t : ℂ) := z i^(M+1)*t^M/(1-t*z i)
  let E := univ.filter (fun i => r<‖z i‖)
  have hr' : 0<R := inv_pos.mpr hr
  have ht {t : ℂ} (h : t∈sphere 0 R) : ‖t‖=R := by simpa using h
  have nz {t : ℂ} (h : t∈sphere 0 R) : t≠0 := norm_pos_iff.mp (hr'.trans_eq (ht h).symm)
  have hti {t : ℂ} (h : t∈sphere 0 R) : ‖t⁻¹‖=r := by rw [norm_inv,ht h,show R=r⁻¹ by rfl,inv_inv]
  have hd (i) {t : ℂ} (h : t∈sphere 0 R) : 1-t*z i≠0 := by
    intro e
    apply hsep i
    rw [←hti h]
    congr 1
    exact inv_eq_of_mul_eq_one_right (sub_eq_zero.mp e).symm
  have H : (∮ t in C(0,R),∑ i,K i t) = (E.card:ℂ)* -(2*π*I) := by
    have hnum (i : Fin N) : Continuous (fun t : ℂ => z i^(M+1)*t^M) := by fun_prop
    have hden (i : Fin N) : Continuous (fun t : ℂ => 1-t*z i) := by fun_prop
    have hK (i : Fin N) : ContinuousOn (K i) (sphere 0 R) :=
      (hnum i).continuousOn.div (hden i).continuousOn (fun _ h => hd i h)
    rw [circleIntegral.integral_fun_sum (f:=K) (fun i _ => (hK i).circleIntegrable hr'.le)]
    simp only [K,R,reciprocal_integral _ hr (hsep _) M,←sum_filter,sum_const,nsmul_eq_mul,E]
  have U := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c:=0) (f:=fun t => ∑ i,K i t) (C:=R^M/R*C) hr'.le (fun t h => by
      have eqn : ∑ i,K i t = t^M/t*(∑ i,z i^(M+1)/(t⁻¹-z i)) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _
        dsimp only [K]; field_simp [nz h,hd i h,sub_ne_zero.mpr (fun e => hsep i ((hti h).symm.trans (congrArg norm e)))]
      rw [eqn,norm_mul,norm_div,norm_pow,ht h]
      gcongr; exact hb _ (hti h))
  simp [H,smul_eq_mul,field] at U
  obtain ⟨i,hi⟩ := ha
  have hcard : (1:ℝ)≤E.card := by exact_mod_cast card_pos.mpr (show E.Nonempty from ⟨i,by simp [E,hi]⟩)
  have h1 := hcard.trans U
  dsimp [R] at h1
  rwa [inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos hr _),one_mul] at h1
end GreenCircle

namespace GreenPower
open Polynomial
theorem half_radius {N : ℕ} (hN : 0<N) (z : Fin N → ℂ) (i : Fin N) (hi : z i=1) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ (∀ j, r≠‖z j‖) ∧
      (1/144:ℝ)^N*((2:ℝ)^N-1) ≤ r^N*∏ j, |r-‖z j‖| := by
  let p : ℝ[X] := ∏ j, (X - C (4*‖z j‖-3))
  have hm : p.Monic := monic_prod_X_sub_C _ _
  have hd : p.degree ≤ N := by
    rw [degree_eq_natDegree hm.ne_zero]
    simp only [p,natDegree_finsetProd_X_sub_C_eq_card,card_univ,Fintype.card_fin,le_refl]
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ Set.Icc (-1:ℝ) 1, 1 < |(C ((4:ℝ)^N)*p).eval x| := by
    by_contra! H
    have hb := Chebyshev.leadingCoeff_le_of_forall_abs_le_one (n:=N)
      (P:=C ((4:ℝ)^N)*p) (by rwa [degree_C_mul (by positivity)]) H
    rw [leadingCoeff_mul,leadingCoeff_C,hm.leadingCoeff,mul_one] at hb
    exact (not_lt_of_ge hb) ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le N 1)).trans_lt
      (pow_lt_pow_left₀ (by norm_num : (2:ℝ)<4) (by norm_num) hN.ne'))
  let r := (x+3)/4
  have hl : 1/2≤r := by dsimp [r]; linarith [hx.1]
  have hr : r≤1 := by dsimp [r]; linarith [hx.2]
  let D := ∏ j, |r-‖z j‖|
  have H : 1 < (16:ℝ)^N*D := by
    have he (j) : x-(4*‖z j‖-3) = 4*(r-‖z j‖) := by dsimp [r]; ring
    simpa [p,D,eval_prod,abs_mul,abs_prod,he,prod_mul_distrib,←mul_assoc,←mul_pow,show (4:ℝ)*4=16 by norm_num] using hx'
  have hd' : (1/16:ℝ)^N ≤ D := by
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
    simpa [mul_comm] using H.le
  have pos : 0<D := (by positivity : (0:ℝ)<(1/16:ℝ)^N).trans_le hd'
  have sep (j) : r≠‖z j‖ := fun e => pos.ne' (prod_eq_zero (mem_univ j) (by simp [e]))
  refine ⟨r,by linarith,lt_of_le_of_ne hr (by simpa [hi] using sep i),sep,?_⟩
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num : (0:ℝ)≤1)) (by positivity : (0:ℝ)≤(1/144:ℝ)^N)).trans
  calc _ = ((1/144:ℝ)*2)^N := (mul_pow ..).symm
       _ ≤ ((1/2:ℝ)*(1/16))^N := pow_le_pow_left₀ (by norm_num) (by norm_num) _
       _ ≤ _ := by rw [mul_pow]; gcongr
end GreenPower

namespace GreenPower

/-- A power sum in the doubled window from the Chebyshev extremal bound. -/
theorem double_power_sum (n : ℕ) (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    ∃ k ∈ Icc ((n+1)+1) ((n+1)+(n+1)),
      (1/144:ℝ)^(n+1) * ‖z i‖^k ≤ ‖∑ l, z l^k‖ := by
  classical
  let M := n+1
  let c := (1/144:ℝ)^(n+1)
  have hnonneg : 0 ≤ c := by dsimp [c]; positivity
  suffices ∃ j ≤ n, c * ‖z i‖^(M+1+j) ≤ ‖∑ l, z l^(M+1+j)‖ by
    obtain ⟨j,hj,h⟩ := this
    exact ⟨M+1+j, mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
  apply scale_window (by omega) c hnonneg _ z i
  intro u a ha hu
  let N := n+1
  obtain ⟨r,hr,hr1,hsep,hrad⟩ := half_radius (N := N)
    (by dsimp [N]; omega) u a ha
  let S (j : Fin N) := ‖∑ i, u i^(M+1+j.val)‖
  obtain ⟨j,_,hj⟩ := univ.exists_max_image S ⟨a, mem_univ _⟩
  have hD : 0 < ∏ l, |r-‖u l‖| := prod_pos (fun l _ => abs_pos.mpr (sub_ne_zero.mpr (hsep l)))
  let C := ((2:ℝ)^N-1)*S j / ∏ l, |r-‖u l‖|
  have hcont : r^M ≤ C := by
    apply GreenCircle.exterior_bound u hr hsep ⟨a,by simpa [ha] using hr1⟩
    intro w hw
    apply (le_div_iff₀ hD).mpr
    rw [mul_comm]
    apply GreenRecurrence.resolvent_bound u w hr.le hr1.le hw hu hsep (norm_nonneg _)
    intro k hk
    exact hj ⟨k,hk⟩ (mem_univ _)
  have h : c*((2:ℝ)^N-1) ≤ S j*((2:ℝ)^N-1) := by
    rw [mul_comm (S j)]
    simpa only [N,c,Nat.cast_add,Nat.cast_one] using hrad.trans ((le_div_iff₀ hD).mp hcont)
  have hpos : 0 < (2:ℝ)^N-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by dsimp [N]; omega))
  exact ⟨j.val,by have := j.isLt; dsimp [N] at this; omega,le_of_mul_le_mul_right h hpos⟩
end GreenPower

namespace GreenDensity
open Set
theorem layer {ι : Type*} (S : Finset ι) (w v : ι → ℝ) {a : ℝ} (f g : ℝ → ℝ)
    (hv : ∀ i∈S,a≤v i) (hf : IntegrableOn f (Set.Ioi a)) (hg : IntegrableOn g (Set.Ioi a))
    (hb : ∀ x>a, (∑ i∈S with v i<x,w i)*f x ≤ g x) :
    ∑ i∈S, w i*(∫ x in Set.Ioi (v i),f x) ≤ ∫ x in Set.Ioi a,g x := by
  classical
  let h (i : ι) := (Set.Ioi (v i)).indicator f
  have I (i : ι) : IntegrableOn (fun x ↦ w i*h i x) (Set.Ioi a) :=
    (hf.indicator measurableSet_Ioi).const_mul _
  have eq (i : ι) (hi : i∈S) : w i*(∫ x in Set.Ioi (v i),f x) = ∫ x in Set.Ioi a,w i*h i x := by
    simp only [h, integral_const_mul,setIntegral_indicator measurableSet_Ioi,Set.Ioi_inter_Ioi,sup_eq_right.mpr (hv i hi)]
  rw [sum_congr rfl eq,←integral_finsetSum _ fun i _ ↦ I i]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ ↦ I i) hg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa only [h,indicator_apply,Set.mem_Ioi,sum_filter,sum_mul,mul_ite,ite_mul,zero_mul,mul_zero] using hb x hx
end GreenDensity

section
namespace GreenMean
open ArithmeticFunction
def primeWindow (a b : ℝ) : Finset ℕ := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
def logDerivativeSeries (c : ℕ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (Λ n:ℂ) * c n * ((Real.log n:ℂ)^k / (k.factorial:ℂ)) * (n:ℂ)^(-s)
end GreenMean
namespace GreenMean
open Asymptotics Real ArithmeticFunction Chebyshev
theorem mass_bound {f : ℕ → ℝ} (f0 : f 0=0) (hf : ∀ n,0≤f n) {D d s : ℝ}
    (hd : 0≤d) (hs : d<s)
    (hp : ∀ x : ℝ, 1≤x → ∑ k∈Icc 1 ⌊x⌋₊, f k ≤ D*x^d) :
    Summable (fun n : ℕ => f n*(n:ℝ)^(-s)) ∧ (∑' n : ℕ,f n*(n:ℝ)^(-s)) ≤ s*D/(s-d) := by
  classical
  have hs0 := hd.trans_lt hs
  have H (S : Finset ℕ) : ∑ n∈S, f n*(n:ℝ)^(-s) ≤ s*D/(s-d) := by
    have h := GreenDensity.layer (S.erase 0) f (fun n : ℕ ↦ (n:ℝ)) (a:=1)
      (fun x ↦ x^(-s-1)) (fun x ↦ D*x^(d-s-1))
      (fun n hn ↦ by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ne_of_mem_erase hn))
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul D) (by
        intro x hx
        have xp := zero_lt_one.trans hx
        have incl : (S.erase 0).filter (fun n : ℕ ↦ (n:ℝ)<x) ⊆ Icc 1 ⌊x⌋₊ :=
          fun n hn ↦ mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (ne_of_mem_erase (mem_filter.mp hn).1),Nat.le_floor (mem_filter.mp hn).2.le⟩
        apply (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg incl (fun n _ _ ↦ hf n)).trans (hp x hx.le)) (by positivity)).trans_eq
        rw [mul_assoc,←rpow_add xp]; ring_nf)
    have E (n : ℕ) (hn : n∈S.erase 0) :
        f n*(∫ x in Set.Ioi (n:ℝ),x^(-s-1))= f n*(n:ℝ)^(-s)/s := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (ne_of_mem_erase hn))),
        show -s-1+1= -s by ring]; ring
    rw [sum_congr rfl E,←sum_div,sum_erase _ (by simp [f0]),integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,one_rpow,show d-s-1+1= -(s-d) by ring] at h
    apply ((div_le_iff₀ hs0).mp h).trans_eq; field_simp
  have nn : 0≤fun n : ℕ ↦ f n*(n:ℝ)^(-s) := fun n ↦ mul_nonneg (hf n) (by positivity)
  exact ⟨summable_of_sum_le nn H,tsum_le_of_sum_le nn H⟩
end GreenMean
namespace GreenMean
open Chebyshev ArithmeticFunction Real
theorem mangoldt_mass {c : ℝ} (hc : 1<c) :
    Summable (fun n : ℕ ↦ Λ n*(n:ℝ)^(-c)) ∧ (∑' n : ℕ, Λ n*(n:ℝ)^(-c)) ≤ c*6/(c-1) := by
  apply GreenMean.mass_bound (f:=vonMangoldt) (by simp) (fun _ ↦ vonMangoldt_nonneg) zero_le_one hc
  intro x hx
  rw [show Icc 1 ⌊x⌋₊=Ioc 0 ⌊x⌋₊ by ext k; simp; omega,←psi,rpow_one]
  apply (psi_le_const_mul_self (zero_le_one.trans hx)).trans
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hx)
  have hfour : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  linarith [log_two_lt_d9]
def pp (n : ℕ) : ℝ := if n.Prime then 0 else Λ n
theorem masses : ∃ D : ℝ, 1≤D ∧ ∀ r : ℝ, 0<r → r≤1 →
    let f := fun n : ℕ => Λ n*(n:ℝ)^(-(1+r/4))
    let g := fun n : ℕ => pp n*(n:ℝ)^(-(3/4:ℝ))
    Summable f ∧ Summable g ∧ (∑' n,f n)+(∑' n,g n) ≤ D/r := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  let B := |C|+10+Real.log 4
  have hlog := log_nonneg (by norm_num : (1:ℝ)≤4)
  have hB : 0≤B := by dsimp [B]; positivity
  have hs (n : ℕ) : Icc 1 n=Ioc 0 n := by ext k; simp; omega
  have p₂ (x : ℝ) (hx : 1≤x) : ∑ k∈Icc 1 ⌊x⌋₊, pp k ≤ B*x^(1/2:ℝ) := by
    have he : (∑ k∈Icc 1 ⌊x⌋₊,pp k)=ψ x-θ x := by
      rw [hs,psi_sub_theta_eq_sum_not_prime,sum_filter]; apply sum_congr rfl; intro k _; by_cases h : k.Prime <;> simp [pp,h]
    rw [he,←sqrt_eq_rpow]
    exact (hC x).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [le_abs_self C]) (sqrt_nonneg _))
  have non (n : ℕ) : 0≤pp n := by unfold pp; split <;> simp
  have h₂ := mass_bound (f:=pp) (by simp [pp]) non (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<3/4) p₂
  refine ⟨8*B,by dsimp [B]; linarith [abs_nonneg C],?_⟩
  intro r hr hr1
  dsimp only
  have h₁ := GreenMean.mangoldt_mass (by linarith : 1<1+r/4)
  refine ⟨h₁.1,h₂.1,(add_le_add h₁.2 h₂.2).trans ?_⟩
  rw [show 1+r/4-1=r/4 by ring]
  norm_num
  field_simp
  dsimp [B] at *
  nlinarith [mul_le_mul_of_nonneg_right hr1 hB,abs_nonneg C]
end GreenMean
namespace GreenMean
open Real
section
variable (k : ℕ)
def w (x : ℝ) := x^k/(k.factorial:ℝ)*Real.exp (-x)
theorem w_nonneg {x : ℝ} (hx : 0≤x) : 0≤w k x := by unfold w; positivity
theorem tilt {t x : ℝ} (ht : 0<t) (hx : 0≤x) :
    w k x ≤ (1/t)^k*Real.exp ((t-1)*x) := by
  have h := pow_div_factorial_le_exp _ (mul_nonneg ht.le hx) k
  rw [mul_pow] at h
  have e : t^k*(x^k/(k.factorial:ℝ)) ≤ Real.exp (t*x) := by simpa only [mul_div_assoc] using h
  have h' := mul_le_mul_of_nonneg_right ((le_div_iff₀' (pow_pos ht k)).mpr e) (exp_nonneg (-x))
  dsimp [w]
  rw [show (t-1)*x=t*x+-x by ring,Real.exp_add,div_pow,one_pow]; exact h'.trans_eq (by ring)
theorem kernel_le_one {x : ℝ} (hx : 0≤x) : w k x ≤ 1 := by simpa using tilt k (t:=1) (by norm_num) hx
end
theorem kernel_small {H x : ℝ} {K k : ℕ} (hH : 1≤H) (hx : 0≤x) (hK : K≤k)
    (h : x≤K/(4*H)) : w k x ≤ (1/H)^k*Real.exp (-x/4) := by
  have hH0 : 0<H := by linarith
  have hk : (4*H-1)*x ≤ (k:ℝ)+(-x/4) := by
    rw [le_div_iff₀ (by positivity)] at h
    have hk' : (K:ℝ)≤k := by exact_mod_cast hK
    linarith
  apply (tilt k (show 0<4*H by positivity) hx).trans
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) (by positivity)).trans
  rw [Real.exp_add,←exp_one_rpow,rpow_natCast,←mul_assoc,←mul_pow]
  gcongr
  rw [one_div_mul_eq_div,div_le_div_iff₀ (by positivity) hH0]
  nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hH0.le]
theorem kernel_large {H x : ℝ} {K k : ℕ} (hH : 1≤H) (hk : k≤2*K)
    (h : 16*H*K≤x) : w k x ≤ (1/H)^k*Real.exp (-x/4) := by
  have hH0 : 0<H := by linarith
  have hx : 0≤x := le_trans (by positivity) h
  have e : (2*H)^k ≤ Real.exp (x/4) := by
    calc _ ≤ (Real.exp (2*H))^k := by gcongr; linarith [add_one_le_exp (2*H)]
         _ = Real.exp ((k:ℝ)*(2*H)) := (Real.exp_nat_mul _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by
           have he : (k:ℝ)≤2*K := by exact_mod_cast hk
           nlinarith [mul_le_mul_of_nonneg_right he hH0.le])
  have h1 := tilt k (t:=1/2) (by norm_num) hx
  norm_num at h1
  apply h1.trans
  have ee : Real.exp (-x/4)/Real.exp (-(1/2*x))=Real.exp (x/4) := by rw [←exp_sub]; congr 1; ring
  rw [←ee,mul_pow,le_div_iff₀ (exp_pos _)] at e
  rw [div_pow,one_pow,show 1/H^k*Real.exp (-x/4)=Real.exp (-x/4)/H^k by ring,le_div_iff₀ (pow_pos hH0 k)]
  convert e using 1; ring
end GreenMean
namespace GreenMean
open Real Complex
end GreenMean
namespace GreenMean
open ArithmeticFunction Real Complex
def span (H : ℝ) (K : ℕ) (r : ℝ) := primeWindow (Real.exp ((K:ℝ)/(4*H)/r)) (Real.exp (16*H*K/r))
def raw (c : ℕ→ℂ) (k : ℕ) (r : ℝ) (n : ℕ) : ℂ :=
   ((Λ n:ℝ):ℂ)*c n/n*(w k (r*Real.log n):ℝ)
end GreenMean
namespace GreenMean
open ArithmeticFunction Real Complex
theorem raw_series (c : ℕ→ℂ) (k : ℕ) (r : ℝ) :
    (∑' n, raw c k r n) = (r:ℂ)^k * logDerivativeSeries c k (1+(r:ℂ)) := by
  unfold logDerivativeSeries; rw [←tsum_mul_left]
  apply tsum_congr; intro n
  by_cases hn : n=0
  · simp [hn,raw]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (n:ℂ)^(-(1+(r:ℂ))) = ((n:ℂ)⁻¹) * (Real.exp (-(r*Real.log n)):ℝ) := by
    rw [show -(1+(r:ℂ))= (-1)+(-r) by ring,cpow_add _ _ (by exact_mod_cast hn),cpow_neg_one]
    congr 1
    have hh : (n:ℂ)^(-(r:ℂ))=((n:ℝ)^(-r):ℝ) := by simp [ofReal_cpow hn0.le]
    rw [hh,rpow_def_of_pos hn0]; congr 2; ring
  simp only [raw,w,e,ofReal_mul,ofReal_div,ofReal_pow,mul_pow]
  push_cast; ring
end GreenMean
namespace GreenMean
open Complex Real
end GreenMean
namespace GreenMean
open Real Complex ArithmeticFunction
end GreenMean
namespace GreenMean
open Real Complex
theorem lower_clip {A D H r : ℝ} (hA : 1≤A) (hD : 1≤D) (hr : 0<r) (hH : H=2*A^2*D)
    {k K : ℕ} (hk : 0<k) (hk' : k≤2*K) {U V : ℂ}
    (hU : 1/(A*r)^(k+1)≤‖U‖) (hV : ‖(r:ℂ)^k*U-V‖≤(1/H)^k*(D/r)) :
    (1/A)^(2*K)/(2*A*r) ≤ ‖V‖ := by
  have hA0 : 0<A := by linarith
  have hD0 : 0<D := by linarith
  have h1 : 1≤2*A*D := by nlinarith [mul_le_mul hA hD (by norm_num : (0:ℝ)≤1) hA0.le]
  have pow1 : (2*A*D) ≤ (2*A*D)^k := by simpa using pow_le_pow_right₀ h1 (show 1≤k by omega)
  have cp : (1/H)^k*(D/r) ≤ (1/A)^k/(2*A*r) := by
    rw [hH,show 2*A^2*D=A*(2*A*D) by ring,div_pow,one_pow,mul_pow,div_pow,one_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right pow1 (show 0≤A^k by positivity)]
  have n1 := mul_le_mul_of_nonneg_left hU (pow_nonneg hr.le k)
  have e : r^k*(1/(A*r)^(k+1))=(1/A)^k/(A*r) := by rw [pow_succ,mul_pow,div_pow,one_pow]; field_simp
  rw [e] at n1
  have normT := norm_sub_le_norm_sub_add_norm_sub ((r:ℂ)^k*U) V 0
  rw [sub_zero,sub_zero,norm_mul,norm_pow,norm_real,norm_of_nonneg hr.le] at normT
  have f : (1/A)^k/(A*r)=2*((1/A)^k/(2*A*r)) := by ring
  have pow2 : (1/A)^(2*K) ≤ (1/A)^k := pow_le_pow_of_le_one (by positivity) ((div_le_one hA0).mpr hA) hk'
  apply (div_le_div_of_nonneg_right pow2 (by positivity)).trans
  rw [f] at n1; linarith [hV.trans cp]
end GreenMean
open Real Complex
namespace GreenMean
end GreenMean
end

