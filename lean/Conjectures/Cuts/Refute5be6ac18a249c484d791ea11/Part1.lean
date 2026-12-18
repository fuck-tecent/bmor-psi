import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the 'License');
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an 'AS IS' BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/



/-!
# Rado's boundedness conjecture fails in 32 variables

`Green21.unbounded_32` proves that for every natural number r some list of
32 integer coefficients fails Rado's condition and has `minColours` greater
than r. Applying this with r = B 32 gives `Green21.not_green_21`.

Choose algebraically independent α, β in (1,2). For each positive integer H set

    c = (H^H)!,    a = (1, c H, c ⌊α H⌋, c ⌊β H⌋).

The equation has four copies of each of the four pairs (aⱼ, c − aⱼ).

    ∑ⱼ ∑ᵢ (aⱼ xⱼᵢ + (c − aⱼ) yⱼᵢ) = 0.

For each fixed positive r, all sufficiently large H give both a row with
no nonempty vanishing subsum and a monochromatic solution in positive
integers for every r-colouring. See `GreenNeg.force_family` for the order
of quantifiers and `GreenNeg.Algebra.Row` for the coefficients.

The statement and definitions come from Formal Conjectures, revision
9c07ad104a66d835e6318480010d5c17f940adec (Mathlib v4.33.1).
This copy uses Mathlib directly and repeats the two definitions below.
-/

namespace Green21

def RadoCondition {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0

noncomputable def minColours {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0}

end Green21


/- ## 1. The 32 coefficients and the arithmetic statement

We index variables by `(Fin 4 × Fin 4) × Bool`. The first coordinate chooses a
pair, the second chooses one of its four copies, and the bit chooses a side.
The first observation `a 0 = 1` and the other three observations `a j = c Hⱼ`
will play different roles in the proof of `Compression` in section 7.
-/

namespace GreenNeg.Algebra

open Filter

/-- Algebraic independence expressed as independence of all finite rectangles of monomials. -/
def GoodPair (α β : ℝ) : Prop :=
  1 < α ∧ α < 2 ∧ 1 < β ∧ β < 2 ∧
  ∀ m n : ℕ, LinearIndependent ℚ
    (fun p : Fin (m+1) × Fin (n+1) ↦ α^p.1.val * β^p.2.val)

def c (H : ℕ) : ℕ := (H^H).factorial
def N (H : ℕ) : ℕ := (c H)^3
noncomputable def a (α β : ℝ) (H : ℕ) (j : Fin 4) : ℕ :=
  ![1, c H*H, c H*⌊α*H⌋₊, c H*⌊β*H⌋₊] j

/-- The number of generators and the height exponent depend only on the number b
of auxiliary frequencies. The threshold for H may depend on all the fixed data. -/
def Compression (α β : ℝ) : Prop :=
  ∀ b : ℕ, ∃ K : ℕ, 1 ≤ K ∧
    ∀ (D n : ℕ) (M : Fin 4 → Fin n → Fin n → ℤ) (R : Fin 4 → Fin n → Fin b → ℤ),
    (∀ j i, ∑ k, (M j i k).natAbs ≤ D) →
    (∀ j i, ∑ k, (R j i k).natAbs ≤ D) →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in atTop, ∀ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
    (∀ i, c H • t i = s i) →
    (∀ j i, ‖a α β H j • t i -
        ((∑ k, M j i k • s k) + (∑ k, R j i k • l k))‖ ≤ (D : ℝ) / N H) →
    ∃ θ : Fin K → UnitAddCircle, ∀ i, ∃ w : Fin K → ℤ,
        (∀ j, (w j).natAbs ≤ (D+1)^K) ∧
        ‖s i - ∑ j, w j • θ j‖ ≤ ε / N H

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Polynomial Set

private lemma avoid_powers {ι : Type} [Countable ι] (n : ι → ℕ) (a : ∀ i, Fin (n i) → ℝ) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ ∀ i, ∑ j, a i j * x^j.val = 0 → ∀ j, a i j = 0 := by
  let p (i : ι) : ℝ[X] := ∑ j, C (a i j) * X^j.val
  let U (i : ι) := {x : ℝ | p i ≠ 0 ∧ (p i).IsRoot x}
  have hu : (⋃ i, U i).Countable := by
    apply Set.countable_iUnion
    intro i
    by_cases hi : p i = 0
    · simp [U,hi]
    exact (Polynomial.finite_setOfPred_isRoot hi).countable.mono fun _ hx ↦ hx.2
  obtain ⟨x,hx,hx1,hx2⟩ := (hu.dense_compl ℝ).exists_between (show (1:ℝ)<2 by norm_num)
  refine ⟨x,hx1,hx2,fun i h j ↦ ?_⟩
  have hp : p i = 0 := by
    by_contra hi
    apply hx
    refine Set.mem_iUnion_of_mem i ⟨hi, ?_⟩
    simp only [Polynomial.IsRoot,p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact h
  have he := congrArg (fun q : ℝ[X] ↦ q.coeff j.val) hp
  simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Polynomial.coeff_zero] using he

/-- First avoid the roots of rational polynomials in α. With α fixed, avoid the
roots of polynomials in β whose coefficients are rational polynomials in α. -/
theorem exists_goodPair : ∃ α β : ℝ, GoodPair α β := by
  let I := Σ m : ℕ, Fin (m+1) → ℚ
  obtain ⟨α,hα,hα',hA⟩ := avoid_powers (ι := I) (fun i ↦ i.1+1) (fun i j ↦ i.2 j)
  let J := Σ m : ℕ, Σ n : ℕ, Fin (m+1) × Fin (n+1) → ℚ
  obtain ⟨β,hβ,hβ',hB⟩ := avoid_powers (ι := J) (fun i ↦ i.2.1+1)
    (fun i k ↦ ∑ j : Fin (i.1+1), (i.2.2 (j,k) : ℝ) * α^j.val)
  refine ⟨α, β, hα, hα', hβ, hβ', fun m n ↦ Fintype.linearIndependent_iff.mpr ?_⟩
  rintro f hf ⟨j,k⟩
  have hb : ∑ y, (∑ x : Fin (m+1), (f (x,y) : ℝ) * α^x.val) * β^y.val = 0 := by
    rw [Fintype.sum_prod_type_right] at hf
    simpa only [Finset.sum_mul, mul_assoc, Rat.smul_def] using hf
  have ha : ∑ x : Fin (m+1), (f (x,k) : ℝ) * α^x.val = 0 := hB ⟨m,n,f⟩ hb k
  have hzero : (f (j,k) : ℝ) = 0 := hA ⟨m,fun x ↦ f (x,k)⟩ ha j
  exact_mod_cast hzero

theorem GoodPair.lin {α β : ℝ} (hp : GoodPair α β) (x y z : ℤ)
    (heq : (x:ℝ)+y*α+z*β=0) : x=0 ∧ y=0 ∧ z=0 := by
  let f : Fin 2 × Fin 2 → ℚ := fun p ↦
    if p.1 = 0 then (if p.2 = 0 then x else z) else (if p.2 = 0 then y else 0)
  have hsum : ∑ p : Fin 2 × Fin 2, f p • (α^p.1.val * β^p.2.val) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, f, Rat.smul_def]
    linarith
  have h := Fintype.linearIndependent_iff.mp (hp.2.2.2.2 1 1) f hsum
  exact ⟨by simpa [f] using h (0,0), by simpa [f] using h (1,0),
    by simpa [f] using h (0,1)⟩

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Filter Topology

/-- Real sequences in the integer parameter H. -/
abbrev Streams := ℕ → ℝ

noncomputable def cSeq : Streams := fun H ↦ c H
noncomputable def nSeq : Streams := fun H ↦ N H
noncomputable def hSeq : Streams := fun H ↦ H
noncomputable def hMul (α : ℝ) : Streams := fun H ↦ ⌊α*H⌋₊

lemma cSeq_one (H : ℕ) : 1 ≤ cSeq H := by
  change (1:ℝ) ≤ (c H : ℝ)
  exact_mod_cast Nat.factorial_pos (H^H)

lemma cSeq_pos (H : ℕ) : 0 < cSeq H := zero_lt_one.trans_le (cSeq_one H)

lemma nSeq_cube : nSeq = cSeq^3 := by
  funext H
  simp [N, nSeq, cSeq]

lemma nSeq_pos (H : ℕ) : 0 < nSeq H := by
  rw [nSeq_cube, Pi.pow_apply]
  exact pow_pos (cSeq_pos H) _

/-- We work on an arbitrary filter of natural numbers tending to infinity. -/
structure Axis where
  l : Filter ℕ
  large : l ≤ atTop

namespace Axis

variable {P : Axis} {u v : Streams}

lemma ge (P : Axis) (k : ℕ) : ∀ᶠ H : ℕ in P.l, k ≤ H :=
  (eventually_ge_atTop k).filter_mono P.large

lemma ge_real (P : Axis) (x : ℝ) : ∀ᶠ H : ℕ in P.l, x ≤ (H:ℝ) := by
  filter_upwards [P.ge ⌈x⌉₊] with H h
  exact (Nat.le_ceil x).trans (Nat.cast_le.mpr h)

lemma c_large (P : Axis) (k : ℕ) : ∀ᶠ H : ℕ in P.l, (H:ℝ)^k < cSeq H := by
  filter_upwards [P.ge (k+1), P.ge 2] with H h hk
  have hl := (Nat.pow_lt_pow_right (a := H) (by omega) (show k < H by omega)).trans_le
    (Nat.self_le_factorial _)
  change (H:ℝ)^k < (c H : ℝ)
  exact_mod_cast hl

def Grows (P : Axis) (u : Streams) : Prop := ∃ k : ℕ, ∀ᶠ H : ℕ in P.l, |u H| ≤ (H:ℝ)^k
def Den (P : Axis) (u : Streams) : Prop :=
  ∃ k : ℕ, ∀ᶠ H : ℕ in P.l, ∃ d m : ℤ, d ≠ 0 ∧ |(d:ℝ)| ≤ (H:ℝ)^k ∧ (d:ℝ) * u H = m
/-- Eventually zero modulo one. The integer may depend on H. -/
def ConstMod (P : Axis) (u : Streams) : Prop :=
  ∀ᶠ H : ℕ in P.l, ∃ m : ℤ, u H = m

lemma Grows.of_const_bound {r : ℝ} (h : ∀ᶠ H : ℕ in P.l, |u H| ≤ r) : P.Grows u := by
  refine ⟨1, ?_⟩
  filter_upwards [h, P.ge_real r] with H hv ht
  rw [pow_one]
  exact hv.trans ht

lemma Grows.const (P : Axis) (r : ℝ) : P.Grows (fun _ ↦ r) :=
  Grows.of_const_bound (r := |r|) (Eventually.of_forall fun _ ↦ le_rfl)

lemma Grows.mono (hv : P.Grows v) (huv : ∀ᶠ H : ℕ in P.l, |u H| ≤ |v H|) :
    P.Grows u := by
  obtain ⟨k,hk⟩ := hv
  exact ⟨k, (huv.and hk).mono fun _ h ↦ h.1.trans h.2⟩

lemma Grows.congr (hu : P.Grows u) (h : u =ᶠ[P.l] v) : P.Grows v :=
  hu.mono (h.mono fun _ he ↦ le_of_eq (congrArg abs he.symm))

lemma Grows.add (hu : P.Grows u) (hv : P.Grows v) : P.Grows (u + v) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hv
  refine ⟨max k d+1, ?_⟩
  filter_upwards [hk,hd,P.ge_real 2] with H hk' hd' hH
  have h1 : (1:ℝ) ≤ H := by linarith
  calc |(u + v) H|
    _ ≤ |u H| + |v H| := abs_add_le _ _
    _ ≤ (H:ℝ)^max k d + (H:ℝ)^max k d := add_le_add
      (hk'.trans (pow_le_pow_right₀ h1 (le_max_left _ _)))
      (hd'.trans (pow_le_pow_right₀ h1 (le_max_right _ _)))
    _ ≤ _ := by
      rw [pow_succ, ← mul_two]
      exact mul_le_mul_of_nonneg_left hH (by positivity)

lemma Grows.mul (hu : P.Grows u) (hv : P.Grows v) : P.Grows (u * v) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hv
  refine ⟨k+d, ?_⟩
  filter_upwards [hk,hd] with H hk' hd'
  rw [Pi.mul_apply, abs_mul, pow_add]
  exact mul_le_mul hk' hd' (abs_nonneg _) (by positivity)

lemma Grows.smul (hu : P.Grows u) (r : ℚ) : P.Grows (r • u) := by
  apply ((Grows.const P (r:ℝ)).mul hu).congr
  exact Eventually.of_forall fun H ↦ by simp [Rat.smul_def]

lemma Den.of_constMod (hu : P.ConstMod u) : P.Den u := by
  refine ⟨0, ?_⟩
  filter_upwards [hu] with H hh
  obtain ⟨m,hm⟩ := hh
  exact ⟨1,m,one_ne_zero,by simp,by simpa using hm⟩

lemma Den.rat (P : Axis) (r : ℚ) : P.Den (fun _ ↦ (r:ℝ)) := by
  refine ⟨1, ?_⟩
  filter_upwards [P.ge r.den] with H h
  refine ⟨r.den,r.num,by exact_mod_cast r.den_ne_zero,?_,?_⟩
  · simpa using (Nat.cast_le.mpr h : (r.den : ℝ) ≤ H)
  · have hn : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ hn]

lemma Den.add (hu : P.Den u) (hv : P.Den v) : P.Den (u+v) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hv
  refine ⟨k+d, ?_⟩
  filter_upwards [hk,hd] with H hk' hd'
  obtain ⟨x,m,hx,hx',hm⟩ := hk'
  obtain ⟨y,n,hy,hy',hn⟩ := hd'
  refine ⟨x*y, y*m+x*n, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [Int.cast_mul, abs_mul, pow_add]
    exact mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
  · rw [Pi.add_apply, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, ← hm, ← hn]
    ring

lemma Den.mul (hu : P.Den u) (hv : P.Den v) : P.Den (u*v) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hv
  refine ⟨k+d, ?_⟩
  filter_upwards [hk,hd] with H hk' hd'
  obtain ⟨x,m,hx,hx',hm⟩ := hk'
  obtain ⟨y,n,hy,hy',hn⟩ := hd'
  refine ⟨x*y, m*n, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [Int.cast_mul, abs_mul, pow_add]
    exact mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
  · rw [Pi.mul_apply, Int.cast_mul, Int.cast_mul, ← hm, ← hn]
    ring

lemma Den.smul (hu : P.Den u) (r : ℚ) : P.Den (r • u) := by
  have he : r • u = (fun _ ↦ (r:ℝ)) * u := funext fun H ↦ by simp [Rat.smul_def]
  rw [he]
  exact (Den.rat P r).mul hu

/-- The factorial c eventually clears every polynomially bounded denominator. -/
lemma Den.c_mul (hu : P.Den u) : P.ConstMod (cSeq * u) := by
  obtain ⟨k,hk⟩ := hu
  filter_upwards [hk,P.ge k,P.ge 1] with H hx hH h1
  obtain ⟨x,m,hx,hx',hm⟩ := hx
  have hle : x.natAbs ≤ H^k := by
    have hl : (x.natAbs : ℝ) ≤ (H:ℝ)^k := by rw [Nat.cast_natAbs,Int.cast_abs]; exact hx'
    exact_mod_cast hl
  have hd : x ∣ (c H : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hx) (hle.trans (Nat.pow_le_pow_right h1 hH))
  obtain ⟨e,he⟩ := hd
  refine ⟨e*m,?_⟩
  have hc : cSeq H = (x : ℝ) * e := by
    change (c H : ℝ) = _
    exact_mod_cast he
  rw [Pi.mul_apply, hc, Int.cast_mul, ← hm]
  ring

lemma Den.abs_lower {x : ℝ} {d m : ℤ}
    (hd : (d:ℝ) * x = m) (hd' : d ≠ 0) (hx : x ≠ 0) :
    1 ≤ |(d:ℝ)| * |x| := by
  rw [← abs_mul,hd]
  have hm : m ≠ 0 := by
    exact Int.cast_ne_zero.mp (hd ▸ mul_ne_zero (Int.cast_ne_zero.mpr hd') hx : (m:ℝ) ≠ 0)
  exact_mod_cast Int.one_le_abs hm

lemma Den.inv_grows (hu : P.Den u) : P.Grows u⁻¹ := by
  obtain ⟨k,hk⟩ := hu
  refine ⟨k, ?_⟩
  filter_upwards [hk] with H hh
  obtain ⟨x,m,hx,hx',hm⟩ := hh
  by_cases he : u H = 0
  · rw [Pi.inv_apply, he, inv_zero, abs_zero]
    positivity
  rw [Pi.inv_apply, abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.mpr he)]
  exact (Den.abs_lower hm hx he).trans (mul_le_mul_of_nonneg_right hx' (abs_nonneg _))

lemma Den.inv (hu : P.Den u) (hg : P.Grows u) : P.Den u⁻¹ := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hg
  refine ⟨k+d, ?_⟩
  filter_upwards [hk,hd,P.ge_real 1] with H hk' hd' hH
  obtain ⟨x,m,hx,hx',hm⟩ := hk'
  by_cases he : u H = 0
  · exact ⟨1,0,one_ne_zero,by simpa using one_le_pow₀ hH (n := k+d),by simp [he]⟩
  have hm' : (m:ℝ) ≠ 0 := hm ▸ mul_ne_zero (Int.cast_ne_zero.mpr hx) he
  refine ⟨m,x,Int.cast_ne_zero.mp hm', ?_, ?_⟩
  · rw [← hm, abs_mul,pow_add]
    exact mul_le_mul hx' hd' (abs_nonneg _) (by positivity)
  · rw [Pi.inv_apply, ← hm, mul_inv_cancel_right₀ he]

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Filter Topology

lemma ratio_lim {α : ℝ} (hα : 1 < α) :
    Tendsto (hMul α / hSeq) atTop (𝓝 α) := by
  have hl : Tendsto (fun n : ℕ ↦ α - 1/(n:ℝ)) atTop (𝓝 α) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := α)).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hn : (0:ℝ)<H := by exact_mod_cast hH
    change α - 1/(H:ℝ) ≤ (⌊α*H⌋₊:ℝ) / H
    rw [le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith [Nat.lt_floor_add_one (α*H)]
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hn : (0:ℝ)<H := by exact_mod_cast hH
    have hα' : 0 < α := by linarith
    exact (div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg hα'.le hn.le))

lemma pow_lim {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    {i j k : ℕ} (h : i+j ≤ k) :
    Tendsto (fun H : ℕ ↦ (hMul α H)^i * (hMul β H)^j / (H:ℝ)^k) atTop
      (𝓝 (if i+j = k then α^i * β^j else 0)) := by
  have h1 := ((ratio_lim hα).pow i).mul ((ratio_lim hβ).pow j)
  have h2 : Tendsto (fun H : ℕ ↦ (1/(H:ℝ))^(k-(i+j))) atTop
      (𝓝 ((0:ℝ)^(k-(i+j)))) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow _
  have hf := h1.mul h2
  have hv : α^i*β^j*(0:ℝ)^(k-(i+j)) = (if i+j = k then α^i*β^j else 0) := by
    split
    · rename_i he
      simp [he]
    · rename_i he
      rw [zero_pow (by omega : k - (i+j) ≠ 0), mul_zero]
  rw [hv] at hf
  apply hf.congr'
  refine Eventually.of_forall fun H ↦ ?_
  simp only [Pi.div_apply,hSeq,div_pow,one_pow]
  rw [div_mul_div_comm, div_mul_div_comm,mul_one]
  rw [← pow_add, ← pow_add, Nat.add_sub_of_le h]

abbrev Rect (m n : ℕ) := Fin (m+1) × Fin (n+1)
noncomputable def bivar {m n : ℕ} (q : Rect m n → ℚ) (u v : Streams) : Streams :=
  ∑ p, q p • (u^p.1.val * v^p.2.val)

lemma bivar_apply {m n : ℕ} (q : Rect m n → ℚ) (u v : Streams) (H : ℕ) :
    bivar q u v H = ∑ p, (q p : ℝ) * (u H ^ p.1.val * v H ^ p.2.val) := by
  simp only [bivar, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, Rat.smul_def]

variable {α β : ℝ} {m n : ℕ}

lemma GoodPair.arch_ne (hp : GoodPair α β) (q : Rect m n → ℚ)
    (hq : ∃ p, q p ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ Tendsto (bivar q (hMul α / hSeq) (hMul β / hSeq)) atTop (𝓝 t) := by
  refine ⟨∑ p, (q p : ℝ)*(α^p.1.val * β^p.2.val), ?_, ?_⟩
  · intro he
    obtain ⟨p,hp'⟩ := hq
    apply hp'
    exact Fintype.linearIndependent_iff.mp (hp.2.2.2.2 m n) q
      (by simpa only [Rat.smul_def] using he) p
  · rw [show bivar q (hMul α / hSeq) (hMul β / hSeq) =
      fun H ↦ ∑ p, (q p : ℝ)*((hMul α/hSeq) H ^ p.1.val * (hMul β/hSeq) H ^ p.2.val)
      from funext (bivar_apply _ _ _)]
    apply tendsto_finsetSum
    intro p _
    exact tendsto_const_nhds.mul (((ratio_lim hp.1).pow _).mul ((ratio_lim hp.2.2.1).pow _))

/-- Dividing by H to the total degree leaves the leading homogeneous part
evaluated at (α, β) in the limit. Algebraic independence makes it nonzero. -/
lemma GoodPair.far_ne (hp : GoodPair α β) (q : Rect m n → ℚ)
    (hq : ∃ p, q p ≠ 0) :
    ∀ᶠ H : ℕ in atTop, bivar q (hMul α) (hMul β) H ≠ 0 := by
  let S := Finset.univ.filter fun p ↦ q p ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨p,hp'⟩ := hq
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩⟩
  let deg (p : Rect m n) := p.1.val+p.2.val
  obtain ⟨p,hp',hdeg⟩ := S.exists_max_image deg hs
  let k := deg p
  let g (r : Rect m n) := (q r : ℝ) *
    (if deg r = k then α^r.1.val * β^r.2.val else 0)
  have hg : (∑ r, g r) ≠ 0 := by
    intro he
    let v : Rect m n → ℚ := fun r ↦ if deg r = k then q r else 0
    have hv : ∑ r, v r • (α^r.1.val*β^r.2.val) = 0 := by
      have hv' : ∀ r, v r • (α^r.1.val*β^r.2.val) = g r := by
        intro r
        by_cases hx : deg r = k <;> simp [v,hx,Rat.smul_def,g]
      simpa only [hv'] using he
    have hz := Fintype.linearIndependent_iff.mp (hp.2.2.2.2 m n) v hv p
    exact (Finset.mem_filter.mp hp').2 (by simpa [v,k] using hz)
  have hlim : Tendsto (fun H : ℕ ↦ bivar q (hMul α) (hMul β) H / (H:ℝ)^k)
      atTop (𝓝 (∑ r, g r)) := by
    simp only [bivar_apply, Finset.sum_div]
    apply tendsto_finsetSum
    intro r _
    by_cases hz : q r = 0
    · simp [hz,g]
    have hl : r.1.val+r.2.val ≤ k := hdeg r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
    simp only [mul_div_assoc (q r : ℝ)]
    exact tendsto_const_nhds.mul (pow_lim hp.1 hp.2.2.1 hl)
  filter_upwards [hlim.eventually_ne hg] with H hH
  intro he
  exact hH (by rw [he, zero_div])

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Filter Topology

noncomputable def Row (α β : ℝ) (H : ℕ) (v : (Fin 4 × Fin 4) × Bool) : ℤ :=
  if v.2 then (a α β H v.1.1 : ℤ) else (c H : ℤ) - ↑(a α β H v.1.1)

private def weight (j : Fin 4) (v : (Fin 4 × Fin 4) × Bool) : ℤ :=
  if v.1.1 = j then (if v.2 then 1 else -1) else 0

private def second (v : (Fin 4 × Fin 4) × Bool) : ℤ := if v.2 then 0 else 1

private lemma count_entry (v : (Fin 4 × Fin 4) × Bool) :
    weight 0 v + weight 1 v + weight 2 v + weight 3 v + 2 * second v = 1 := by
  rcases v with ⟨⟨j,k⟩,t⟩
  fin_cases j <;> cases t <;> norm_num [weight, second, Fin.ext_iff]

private lemma expand_entry (α β : ℝ) (H : ℕ) (v : (Fin 4 × Fin 4) × Bool) :
    Row α β H v = weight 0 v + c H * (weight 1 v * H + weight 2 v * ⌊α*H⌋₊
      + weight 3 v * ⌊β*H⌋₊ + second v) := by
  rcases v with ⟨⟨j,k⟩,t⟩
  fin_cases j <;> cases t <;> norm_num [Row, a, weight, second, Fin.ext_iff] <;> ring

private lemma linear_eventually {α β : ℝ} (hp : GoodPair α β) (x y z u : ℤ) :
    ∀ᶠ H : ℕ in atTop, x * (H:ℤ) + y * ⌊α*H⌋₊ + z * ⌊β*H⌋₊ + u = 0 →
      x=0 ∧ y=0 ∧ z=0 ∧ u=0 := by
  by_cases he : (x:ℝ)+y*α+z*β=0
  · obtain ⟨rfl,rfl,rfl⟩ := hp.lin x y z he
    simp
  have hl : Tendsto (fun H : ℕ ↦
      (x:ℝ)+ y*((hMul α / hSeq) H) + z*((hMul β / hSeq) H) + u/(H:ℝ))
      atTop (𝓝 ((x:ℝ)+y*α+z*β)) := by
    simpa only [add_zero] using
      ((((tendsto_const_nhds (x := (x:ℝ))).add
      (tendsto_const_nhds.mul (ratio_lim hp.1))).add
      (tendsto_const_nhds.mul (ratio_lim hp.2.2.1))).add
      ((tendsto_const_nhds (x := (u:ℝ))).div_atTop tendsto_natCast_atTop_atTop) :
        Tendsto (fun H : ℕ ↦
          (x:ℝ)+ y*((hMul α / hSeq) H) + z*((hMul β / hSeq) H) + u/(H:ℝ))
          atTop (𝓝 ((x:ℝ)+y*α+z*β+0)))
  filter_upwards [hl.eventually_ne he, eventually_ge_atTop 1] with H h hH
  intro h0
  have hH' : (H:ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have hr : (x:ℝ) * H + y*⌊α*H⌋₊ + z*⌊β*H⌋₊ + u = 0 := by exact_mod_cast h0
  apply (h _).elim
  simp only [Pi.div_apply,hMul,hSeq,← mul_div_assoc]
  calc
    _ = ((x:ℝ) * H + y*⌊α*H⌋₊ + z*⌊β*H⌋₊ + u)/H := by
      rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ hH']
    _ = 0 := by rw [hr,zero_div]

private lemma clean_counts {α β : ℝ} (hp : GoodPair α β) (w x y z u : ℤ)
    (hne : w+x+y+z+2*u ≠ 0) :
    ∀ᶠ H : ℕ in atTop, w + (c H:ℤ) *
      (x * (H:ℤ) + y * ⌊α*H⌋₊ + z * ⌊β*H⌋₊ + u) ≠ 0 := by
  filter_upwards [linear_eventually hp x y z u, eventually_gt_atTop w.natAbs] with H h hH
  have hc : |w| < (c H:ℤ) := by
    have hc' := Nat.self_le_factorial (H^H)
    have hpw : H ≤ H^H := by
      simpa using (Nat.pow_le_pow_right (n := H) (show 0 < H by omega) (show 1 ≤ H by omega))
    have ht : w.natAbs < c H := (hH.trans_le hpw).trans_le hc'
    simpa [Int.natCast_natAbs] using (Int.ofNat_lt.mpr ht)
  intro hzero
  let k := x * (H:ℤ) + y * ⌊α*H⌋₊ + z * ⌊β*H⌋₊ + u
  change w + (c H:ℤ) * k = 0 at hzero
  have hk : k = 0 := by
    by_contra hk
    have hw : |w| = (c H:ℤ) * |k| := by
      have he : w = -(c H:ℤ) * k := by linarith
      rw [he, abs_mul,abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    nlinarith [Int.one_le_abs hk, Int.natCast_nonneg (c H)]
  obtain ⟨hx,hy,hz,hu⟩ := h hk
  exact hne (by rw [hk,mul_zero] at hzero; omega)

/-- For a fixed subset the sum is w + c(xH + y⌊αH⌋ + z⌊βH⌋ + u).
A zero sum eventually forces all five counts to vanish, though their
combination w+x+y+z+2u equals the subset size. -/
theorem GoodPair.clean {α β : ℝ} (hp : GoodPair α β) :
    ∀ᶠ H : ℕ in atTop, ∀ I : Finset ((Fin 4 × Fin 4) × Bool), I.Nonempty →
      ∑ v ∈ I, Row α β H v ≠ 0 := by
  rw [Filter.eventually_all]
  intro I
  have hcount : (∑ v ∈ I, weight 0 v) + (∑ v ∈ I, weight 1 v) + (∑ v ∈ I, weight 2 v)
      + (∑ v ∈ I, weight 3 v) + 2 * (∑ v ∈ I, second v) = (I.card:ℤ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, count_entry, Finset.sum_const,
      nsmul_eq_mul,mul_one]
  by_cases hI : I.Nonempty
  · have hn : (I.card:ℤ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hI).ne'
    have hn' := hcount.trans_ne hn
    filter_upwards [clean_counts hp _ _ _ _ _ hn'] with H he
    intro _
    simp only [expand_entry, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    exact he
  · exact Eventually.of_forall fun _ h ↦ (hI h).elim

end GreenNeg.Algebra

/- ## 2. Finite Fourier analysis and the passage to a cyclic group

Write `m = q N`. Frequencies in an interval of length q differ by at most 1/N
after division by m. We colour representatives in [−N,N] by sign and absolute
value, omitting zero. The choice q = 128 c H makes the modular equation lift
to an integer equation and gives the counting bound `GridOK`.
-/

noncomputable section
open Finset Filter
open scoped BigOperators ComplexConjugate
namespace GreenNeg

variable {m : ℕ} [NeZero m]

def FT (f : ZMod m → ℂ) (s : ZMod m) : ℂ :=
  (∑ x : ZMod m, ZMod.stdAddChar (s * x) * f x) / (m : ℂ)

def Near (B : ℕ) (x : ZMod m) : Prop :=
  ∃ z : ℤ, z.natAbs ≤ B ∧ x = (z : ZMod m)

def Short {n : ℕ} (q R : ℕ) (u : Fin n → ZMod m) (t : ZMod m) : Prop :=
  ∃ k : Fin n → ℤ, (∀ i, (k i).natAbs ≤ R) ∧
    ∃ z : ℤ, z.natAbs ≤ q * R ∧ t = (∑ i, (k i) • u i) + (z : ZMod m)

def Heavy (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s : ZMod m) : Prop :=
  η < ∑ t : ZMod m, if t.val / q = s.val / q then p t else 0

def Wave (p : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  ∑ s : ZMod m, p s * (ZMod.stdAddChar (s * x)).re

def Weight (L : ℕ) (ψ p : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  ψ x * (1 - (1 - Wave p x) / ((L : ℝ)^2 + 1))^(L^3)

def SqTotal (w : ZMod m → ℝ) : ℝ := ∑ x, (w x)^2

def Energy (w : ZMod m → ℝ) (s : ZMod m) : ℝ :=
  (∑ x : ZMod m, (w x)^2 * ‖1 - ZMod.stdAddChar (s*x)‖^2) / SqTotal w

def Normal (w : ZMod m → ℝ) (E : ZMod m → Prop) (x : ZMod m) : ℂ := by
  classical
  exact if E x then (↑(w x) : ℂ) / ↑(Real.sqrt (SqTotal w / (m:ℝ))) else 0

def Piece (F : ZMod m → ℂ) (P : ZMod m → Prop) : ℝ := by
  classical
  exact ∑ v : ZMod m, if P v then ‖F v‖^2 else 0

def GridOK (q L : ℕ) (a : ZMod m) : Prop := by
  classical
  exact ∀ R : ℕ, R ≤ L^40 → ∀ z z' : ZMod m,
    (Finset.univ.filter (fun t : ZMod m => Near (q*R) (t-z) ∧
      Near (q*R) (a*t-z'))).card ≤ 1024*(R+1)

def Avoid (a : Fin 4 → ZMod m) (c : ZMod m) (E : ZMod m → Prop) : Prop :=
  ∀ x y : Fin 4 → Fin 4 → ZMod m, (∀ j i, E (x j i)) → (∀ j i, E (y j i)) →
    ∑ j : Fin 4, ∑ i : Fin 4, (a j * x j i + (c - a j)* y j i) ≠ 0

end GreenNeg
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg

variable {m : ℕ} [NeZero m]

lemma orthog (x : ZMod m) :
    (∑ s : ZMod m, ZMod.stdAddChar (s*x)) = if x=0 then (m:ℂ) else 0 := by
  simp only [mul_comm _ x]
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

lemma char_norm (x : ZMod m) : ‖ZMod.stdAddChar x‖ = 1 := by
  exact Circle.norm_coe _

lemma char_conj (x : ZMod m) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma FT_inv (f : ZMod m → ℂ) (x : ZMod m) :
    (∑ s : ZMod m, ZMod.stdAddChar (-(s*x)) * FT f s) = f x := by
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp only [FT, ← mul_div_assoc, ← sum_div, mul_sum, ← mul_assoc,
    ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  rw [sum_comm]
  simp only [← sum_mul, orthog]
  have iffzero (y : ZMod m) : -x + y = 0 ↔ y = x := by rw [neg_add_eq_zero, eq_comm]
  simp [iffzero, ite_mul, hm]

lemma FT_inner (f g : ZMod m → ℂ) :
    (∑ s, FT f s * conj (FT g s)) = (∑ x, f x * conj (g x)) / (m:ℂ) := by
  trans ∑ s, (∑ x, (ZMod.stdAddChar (-(s*x)) * FT f s) * conj (g x)) / (m:ℂ)
  · refine sum_congr rfl fun s _ => ?_
    unfold FT
    rw [map_div₀, map_natCast, map_sum, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, char_conj]
    ring
  · rw [← sum_div, sum_comm]
    simp_rw [← sum_mul, FT_inv]

lemma FT_sq (f : ZMod m → ℂ) :
    (∑ s, ‖FT f s‖^2) = (∑ x, ‖f x‖^2) / (m:ℝ) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.mul_conj, Complex.sq_norm] using FT_inner f f

lemma FT_diff_shift (f : ZMod m → ℂ) (a b : ZMod m) :
    (∑ s, ‖FT f (a+s) - FT f (b+s)‖^2) =
      (∑ x, ‖1 - ZMod.stdAddChar ((a-b)*x)‖^2 * ‖f x‖^2) / (m:ℝ) := by
  let g := fun x => (ZMod.stdAddChar (a*x) - ZMod.stdAddChar (b*x)) * f x
  have he (s : ZMod m) : FT f (a+s) - FT f (b+s) = FT g s := by
    simp only [FT, ← sub_div, ← sum_sub_distrib, add_mul, AddChar.map_add_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [g]
    ring
  have hgn (x : ZMod m) : ‖g x‖ = ‖1 - ZMod.stdAddChar ((a-b)*x)‖ * ‖f x‖ := by
    dsimp [g]
    rw [norm_mul, norm_sub_rev (ZMod.stdAddChar (a*x))]
    congr 1
    have eq : ZMod.stdAddChar (b*x) - ZMod.stdAddChar (a*x) =
        ZMod.stdAddChar (b*x) * (1 - ZMod.stdAddChar ((a-b)*x)) := by
      rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, ← add_mul, add_sub_cancel]
    rw [eq, norm_mul, char_norm, one_mul]
  simp_rw [he]
  rw [FT_sq]
  simp_rw [hgn, mul_pow]

lemma normal_sq (w : ZMod m → ℝ) (E : ZMod m → Prop)
    (hw : 0 < SqTotal w) (x : ZMod m) :
    ‖Normal w E x‖^2 = (if E x then (w x)^2 else 0) / (SqTotal w / (m:ℝ)) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  by_cases h : E x
  · simp only [Normal, h, ite_true, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow,
      sq_abs, Real.sq_sqrt (div_pos hw hm).le]
  · simp [Normal, h]

lemma FT_sq_normal (w : ZMod m → ℝ) (E : ZMod m → Prop) (hw : 0 < SqTotal w) :
    (∑ s, ‖FT (Normal w E) s‖^2) = (∑ x, if E x then (w x)^2 else 0) / SqTotal w := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [FT_sq]
  simp_rw [normal_sq w E hw]
  rw [← sum_div, div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ hm.ne']

lemma FT_sq_normal_le (w : ZMod m → ℝ) (E : ZMod m → Prop) (hw : 0 < SqTotal w) :
    (∑ s, ‖FT (Normal w E) s‖^2) ≤ 1 := by
  rw [FT_sq_normal w E hw, div_le_iff₀ hw, one_mul]
  exact Finset.sum_le_sum fun x _ => by split <;> first | exact le_rfl | positivity

lemma FT_diff_normal_le (w : ZMod m → ℝ) (E : ZMod m → Prop) (hw : 0 < SqTotal w)
    (a b:ZMod m) :
    (∑ s, ‖FT (Normal w E) (a+s) - FT (Normal w E) (b+s)‖^2) ≤ Energy w (a-b) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [FT_diff_shift, Energy]
  simp_rw [normal_sq w E hw, ← mul_div_assoc]
  rw [← sum_div, div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ hm.ne']
  apply div_le_div_of_nonneg_right _ hw.le
  exact Finset.sum_le_sum fun x _ => by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    split <;> first | exact le_rfl | positivity

end GreenNeg
end

/- ### Counting nearby frequencies and lifting colours to the cyclic group

Two frequencies satisfying the grid conditions differ by a small integer.
Their multiples by A also have small difference, and the modulus is large
enough to compare the two differences in ℤ. This bounds the number of choices.
For colours, use separate copies for positive and negative representatives.
The bound on the entire row sum turns a congruence into an integer equality.
-/

noncomputable section
open Finset
open scoped Classical

namespace GreenNeg

namespace Grid

lemma near_diff {m B : ℕ} {x y z : ZMod m}
    (hx : Near B (x - z)) (hy : Near B (y - z)) :
    Near (2*B) (x - y) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  refine ⟨a - b, (Int.natAbs_sub_le _ _).trans (by omega), ?_⟩
  rw [Int.cast_sub, ← ha', ← hb']
  abel

lemma short_diff {m N A q L R : ℕ} (hA : 0 < A) (hq : q = 128*A)
    (hm : m = q*N) (hN : 4*(A+1)*L^40 < N) (hR : R ≤ L^40)
    {x : ZMod m} (hu : Near (2*(q*R)) x) (hv : Near (2*(q*R)) ((A : ZMod m)*x)) :
    Near (256*R) x := by
  obtain ⟨u, hu, hxu⟩ := hu
  obtain ⟨v, hv, hxv⟩ := hv
  have hmod : (((A : ℤ)*u - v : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hxu, ← hxv, sub_self]
  have hsmall : ((A : ℤ)*u - v).natAbs < (m : ℤ).natAbs := by
    rw [Int.natAbs_natCast, hm]
    calc
      _ ≤ ((A : ℤ)*u).natAbs + v.natAbs := Int.natAbs_sub_le _ _
      _ = A*u.natAbs + v.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ A*(2*(q*R)) + 2*(q*R) := Nat.add_le_add (Nat.mul_le_mul_left A hu) hv
      _ = q*(2*(A+1)*R) := by ring
      _ ≤ q*(4*(A+1)*L^40) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) hR)
      _ < q*N := Nat.mul_lt_mul_of_pos_left hN (by omega)
  have huv := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod) hsmall)
  refine ⟨u, Nat.le_of_mul_le_mul_left ?_ hA, hxu⟩
  calc
    A*u.natAbs = v.natAbs := by rw [← huv, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ 2*(q*R) := hv
    _ = A*(256*R) := by rw [hq]; ring

end Grid

/-- Bound the cardinality of an intersection of two modular intervals. -/
theorem grid_lemma {m N A q L : ℕ} [NeZero m] (hA : 0 < A) (hq : q = 128*A)
    (hm : m = q*N) (hN : 4*(A+1)*L^40 < N) :
    GridOK q L (A : ZMod m) := by
  intro R hR z z'
  let T := univ.filter (fun t : ZMod m =>
    Near (q*R) (t-z) ∧ Near (q*R) ((A : ZMod m)*t-z'))
  change T.card ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hT
    obtain ⟨hu₀, hv₀⟩ := (mem_filter.mp ht₀).2
    let S := Icc (-(256*(R : ℤ))) (256*(R : ℤ))
    have hsub : T ⊆ S.image (fun u : ℤ => (u : ZMod m) + t₀) := by
      intro t ht
      obtain ⟨hu, hv⟩ := (mem_filter.mp ht).2
      have hdiff := Grid.near_diff hv hv₀
      rw [← mul_sub] at hdiff
      obtain ⟨u, hub, hue⟩ := Grid.short_diff hA hq hm hN hR
        (Grid.near_diff hu hu₀) hdiff
      exact mem_image.mpr ⟨u, mem_Icc.mpr (by omega), by rw [← hue, sub_add_cancel]⟩
    calc
      _ ≤ (S.image (fun u : ℤ => (u : ZMod m) + t₀)).card := card_le_card hsub
      _ ≤ S.card := card_image_le
      _ ≤ 1024*(R+1) := by rw [Int.card_Icc]; omega
  · simp [not_nonempty_iff_eq_empty.mp hT]

namespace Grid

open GreenNeg.Algebra

lemma a_le {H : ℕ} {α β : ℝ} (hp : GoodPair α β) (hH : 2 ≤ H) (j : Fin 4) :
    a α β H j ≤ 2*c H*H := by
  have hc : 0 < c H := Nat.factorial_pos _
  have ha : ∀ x : ℝ, x < 2 → c H*⌊x*H⌋₊ ≤ 2*c H*H := by
    intro x hx
    have h : ⌊x*H⌋₊ ≤ 2*H := Nat.floor_le_of_le (by
      push_cast
      exact mul_le_mul_of_nonneg_right hx.le (by positivity))
    exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)
  fin_cases j
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact ha α hp.2.1
  · exact ha β hp.2.2.2.1

lemma small_row {m H : ℕ} {α β : ℝ} (hp : GoodPair α β) (hH : 2 ≤ H)
    (hm : m = (128*c H*H)*N H)
    {U : (Fin 4 × Fin 4) × Bool → ℕ} (hU : ∀ i, U i ≤ N H) :
    (∑ i, Row α β H i * (U i : ℤ)).natAbs < (m : ℤ).natAbs := by
  have hc : 0 < c H := Nat.factorial_pos _
  have hN : 0 < N H := pow_pos hc _
  have hc' : c H ≤ 2*c H*H :=
    (Nat.le_mul_of_pos_right _ (show 0 < H by omega)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hrow (i : (Fin 4 × Fin 4) × Bool) :
      (Row α β H i).natAbs ≤ 2*c H*H := by
    have hi := a_le hp hH i.1.1
    unfold Row
    split <;> omega
  rw [Int.natAbs_natCast, hm]
  calc
    _ ≤ ∑ i, (Row α β H i * (U i : ℤ)).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i : (Fin 4 × Fin 4) × Bool, 2*c H*H*N H := by
      apply sum_le_sum
      intro i _
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (hrow i) (hU i)
    _ = 32*(2*c H*H*N H) := by simp [Fintype.card_prod]
    _ < 128*c H*H*N H := by
      rw [show 32*(2*c H*H*N H) = 64*c H*H*N H by ring]
      gcongr
      omega

def block {m r : ℕ} (B : ℕ) (col : ℕ → Fin r) (σ : ZMod m)
    (j : Fin r) (x : ZMod m) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ B ∧ col n = j ∧ x = σ*(n : ZMod m)

lemma avoid_block {m H r : ℕ} {α β : ℝ} (hp : GoodPair α β) (hH : 2 ≤ H)
    (hm : m = (128*c H*H)*N H) (col : ℕ → Fin r)
    (hcol : ¬ ∃ x : ((Fin 4 × Fin 4) × Bool) → ℕ,
      (∀ i, 0 < x i) ∧ (∀ i j, col (x i) = col (x j)) ∧
      ∑ i, Row α β H i * (x i : ℤ) = 0)
    {σ : ZMod m} (hσ : σ = 1 ∨ σ = -1) (k : Fin r) :
    Avoid (fun j => (a α β H j : ZMod m)) (c H : ZMod m) (block (N H) col σ k) := by
  intro x y hx hy hz
  unfold block at hx hy
  choose X hX hX' hXc hx using hx
  choose Y hY hY' hYc hy using hy
  let U : (Fin 4 × Fin 4) × Bool → ℕ := fun i =>
    if i.2 then X i.1.1 i.1.2 else Y i.1.1 i.1.2
  have hpos (i) : 0 < U i := by
    dsimp [U]
    split
    · exact hX _ _
    · exact hY _ _
  have hle (i) : U i ≤ N H := by
    dsimp [U]
    split
    · exact hX' _ _
    · exact hY' _ _
  have hcu (i) : col (U i) = k := by
    dsimp [U]
    split
    · exact hXc _ _
    · exact hYc _ _
  have hmod : σ * ((∑ i, Row α β H i * (U i : ℤ) : ℤ) : ZMod m) = 0 := by
    rw [← hz]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Row, U, ite_true, ite_false,
      Bool.false_eq_true, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, mul_sum]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
    rw [hx j i, hy j i]
    ring
  have hcast : ((∑ i, Row α β H i * (U i : ℤ) : ℤ) : ZMod m) = 0 := by
    rcases hσ with rfl | rfl <;> simpa using hmod
  apply hcol
  refine ⟨U, hpos, fun i j => (hcu i).trans (hcu j).symm, ?_⟩
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast) (small_row hp hH hm hle)

end Grid

/-- A solution-free colouring yields two solution-free classes per colour. -/
theorem sign_lift {m H r : ℕ} [NeZero m] {α β : ℝ}
    (hp : Algebra.GoodPair α β) (hH : 2 ≤ H)
    (hm : m = (128*Algebra.c H*H)*Algebra.N H) (col : ℕ → Fin r)
    (hcol : ¬ ∃ x : ((Fin 4 × Fin 4) × Bool) → ℕ,
      (∀ i, 0 < x i) ∧ (∀ i j, col (x i) = col (x j)) ∧
      ∑ i, Algebra.Row α β H i * (x i : ℤ) = 0) :
    ∃ E : Fin (r+r) → ZMod m → Prop,
      (∀ x, Near (Algebra.N H) x → x ≠ 0 → ∃ i, E i x) ∧
      (∀ i, Avoid (fun j => (Algebra.a α β H j : ZMod m)) (Algebra.c H : ZMod m) (E i)) := by
  refine ⟨Fin.append (Grid.block (Algebra.N H) col 1)
    (Grid.block (Algebra.N H) col (-1)), ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩ hx
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr (by
      intro hz'
      exact hx (by rw [hz', Int.cast_zero]))
    rcases Int.natAbs_eq z with he | he
    · refine ⟨Fin.castAdd r (col z.natAbs), ?_⟩
      rw [Fin.append_left]
      refine ⟨z.natAbs, hpos, hz, rfl, ?_⟩
      rw [one_mul, ← Int.cast_natCast, ← he]
    · refine ⟨Fin.natAdd r (col z.natAbs), ?_⟩
      rw [Fin.append_right]
      refine ⟨z.natAbs, hpos, hz, rfl, ?_⟩
      rw [neg_one_mul, ← Int.cast_natCast, ← Int.cast_neg, ← he]
  · intro i
    induction i using Fin.addCases with
    | left k =>
      rw [Fin.append_left]
      exact Grid.avoid_block hp hH hm col hcol (Or.inl rfl) k
    | right k =>
      rw [Fin.append_right]
      exact Grid.avoid_block hp hH hm col hcol (Or.inr rfl) k

end GreenNeg
end

/- ## 3. A weighted colour class has Fourier mass on short sums

For a probability vector p on the frequencies, form a weight by multiplying
a cutoff by a high power of an affine function of the cosine average `Wave p`.
The proof of `massSpec` approximates this power in mean square by a product.
This leaves only short sums of frequencies from intervals with substantial
p-mass, up to a controlled Fourier tail.
-/

noncomputable section
open Finset Filter
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg

def MassSpec : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ γ' : ℝ, 0 < γ' ∧
  ∀ᶠ L : ℕ in atTop, ∃ η : ℝ, 0 < η ∧
  ∀ᶠ N : ℕ in atTop, ∀ (m q : ℕ) [NeZero m], m = q*N → 16 ≤ q →
    ∃ ψ : ZMod m → ℝ,
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ x, Near (N/4) x → ψ x = 1) ∧ (∀ x, ¬ Near N x → ψ x = 0) ∧
      ∀ (p : ZMod m → ℝ), (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
      ∀ (E : ZMod m → Prop), let w := Weight L ψ p
      0 < SqTotal w →
      γ * SqTotal w ≤ (∑ x, if E x then (w x)^2 else 0) →
        ∃ n : ℕ, n ≤ L^4 ∧ ∃ u : Fin n → ZMod m,
          (∀ i, u i = 0 ∨ Heavy q η p (u i)) ∧
          γ' ≤ Piece (FT (Normal w E)) (Short q (L^4) u)

end GreenNeg
end

/- ### Approximating a power by a product of independent factors

Each affine factor lies in [1/2,1] and has relative variance at most
4/(L²+1)². For a product of L³ independent factors, the relative variance
is at most 8/L. Averaging the squared error first over the samples and then
over the spatial variable gives one sample with small total squared error.
-/

noncomputable section
open Finset
namespace GreenNeg.Mass

/-- The linear factors used in the random product. -/
def factor (L : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) / ((L : ℝ)^2+1)

lemma factor_bounds {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : |x| ≤ 1) :
    1 / 2 ≤ factor L x ∧ factor L x ≤ 1 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < (L:ℝ)^2+1 := by positivity
  obtain ⟨hx, hx'⟩ := abs_le.mp hx
  unfold factor
  constructor
  · rw [le_sub_comm, div_le_iff₀ hd]
    nlinarith
  · exact sub_le_self _ (div_nonneg (by linarith) hd.le)

lemma weighted_abs {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) (ha : ∀ i, |a i| ≤ 1) :
    |∑ i, p i * a i| ≤ 1 := by
  calc
    _ ≤ ∑ i, |p i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_of_le_one_right (hp i) (ha i)
    _ = 1 := hP

lemma factor_mean {ι : Type*} [Fintype ι] (L : ℕ) (p a : ι → ℝ)
    (hP : ∑ i, p i = 1) :
    ∑ i, p i * factor L (a i) = factor L (∑ i, p i * a i) := by
  simp only [factor, mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib,
    ← sum_div, hP]

lemma factor_variance {ι : Type*} [Fintype ι] {L : ℕ} (hL : 2 ≤ L)
    (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (ha : ∀ i, |a i| ≤ 1) :
    ∑ i, p i * factor L (a i)^2 ≤
      (factor L (∑ i, p i * a i))^2 * (1 + 4 / ((L:ℝ)^2 + 1)^2) := by
  let d := (L:ℝ)^2 + 1
  have hd : 0 < d := by unfold d; positivity
  let b := 1 - 1 / d
  let μ := factor L (∑ i, p i * a i)
  have hμ : 1 / 2 ≤ μ := (factor_bounds hL (weighted_abs _ _ hp hP ha)).1
  have hvar : ∑ i, p i * (factor L (a i) - b)^2 ≤ 1 / d^2 := by
    calc
      _ ≤ ∑ i, p i * (1 / d^2) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        rw [show factor L (a i) - b = a i / d by unfold factor b d; ring,
            div_pow]
        have hsq : (a i)^2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (ha i)
        exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by rw [← sum_mul, hP, one_mul]
  have hmean : ∑ i, p i * factor L (a i) = μ := factor_mean _ _ _ hP
  simp_rw [sub_sq, mul_add, mul_sub, show ∀ i,
      p i * (2 * factor L (a i) * b) = p i * factor L (a i) * (2*b) by
      intro i; ring] at hvar
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hmean,
      ← sum_mul, hP] at hvar
  change _ ≤ μ^2 * (1 + 4 / d^2)
  have hscale : 1 / d^2 ≤ μ^2 * (4 / d^2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith [sq_nonneg (μ-b)]

lemma pow_close {n : ℕ} {a ε : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hsmall : n * a ≤ 1/2) (hε : 2*n*a ≤ ε) :
    (1 + a)^n ≤ 1 + ε := by
  have hbase : (1 + a)^n * (1 - n*a) ≤ 1 := by
    calc
      _ ≤ (1 + a)^n * (1 + -a)^n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [mul_neg, sub_eq_add_neg] using
          one_add_mul_le_pow (show -(2:ℝ) ≤ -a by linarith) n
      _ = ((1 + a) * (1 + -a))^n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1 - n*a by linarith)
  calc
    _ ≤ 1 := hbase
    _ ≤ (1 + 2*n*a)*(1 - n*a) := by
      have hb : (0:ℝ) ≤ n * a := by positivity
      linarith [mul_nonneg hb (show (0:ℝ) ≤ 1 - 2*(n*a) by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

lemma factor_pow_variance {ι : Type*} [Fintype ι] {L : ℕ} (hL : 8 ≤ L)
    {ε : ℝ} (he : 8 ≤ ε * L) (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hP : ∑ i, p i = 1) (ha : ∀ i, |a i| ≤ 1) :
    (∑ i, p i * factor L (a i)^2)^(L^3) ≤
      (factor L (∑ i, p i * a i)^(L^3))^2 * (1 + ε) := by
  let d := 4 / ((L:ℝ)^2 + 1)^2
  have hl : (8:ℝ) ≤ L := by exact_mod_cast hL
  have lp : 0 < (L:ℝ) := by linarith
  have hde : ((L^3:ℕ):ℝ)*d ≤ 4 / L := by
    unfold d
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) lp).mpr
    nlinarith [sq_nonneg (L:ℝ)]
  have hpow : (1+d)^(L^3) ≤ 1+ε := by
    refine pow_close (by unfold d; positivity) ?_ ?_ ?_
    · unfold d
      rw [div_le_one (by positivity)]
      have : 4 ≤ (L:ℝ)^2 := by nlinarith
      nlinarith
    · exact hde.trans ((div_le_iff₀ lp).mpr (by linarith))
    · have h : 8 / (L:ℝ) ≤ ε := (div_le_iff₀ lp).mpr he
      rw [show (8:ℝ) / L = 2*(4/L) by ring] at h
      linarith
  refine (pow_le_pow_left₀
     (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))
     (factor_variance (by omega : 2 ≤ L) p a hp hP ha) (L^3)).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm 2 (L^3), pow_mul]
  exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

/-- Weighted pigeonhole principle for a probability vector. -/
lemma weighted_choice {ι : Type*} [Fintype ι] (w f : ι → ℝ) {b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hf : ∑ i, w i * f i ≤ b) :
    ∃ i, f i ≤ b := by
  have hwpos : 0 < ∑ i, w i := hw' ▸ zero_lt_one
  obtain ⟨i, hi, hwi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hw j)).mp hwpos
  by_contra! he
  have hlt : ∑ i, w i * b < ∑ i, w i * f i :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (he j).le (hw j))
      ⟨i, hi, mul_lt_mul_of_pos_left (he _) hwi⟩
  rw [← sum_mul, hw', one_mul] at hlt
  exact hlt.not_ge hf

def sampleWeight {ι : Type*} {n : ℕ} (p : ι → ℝ) (σ : Fin n → ι) : ℝ :=
  ∏ i, p (σ i)

lemma sampleWeight_total {ι : Type*} [Fintype ι] (p : ι → ℝ) (hP : ∑ i, p i = 1)
    (n : ℕ) : (∑ σ : Fin n → ι, sampleWeight p σ) = 1 := by
  classical
  simpa [sampleWeight, hP] using (Fintype.sum_pow p n).symm

lemma sampleWeight_eval {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (n : ℕ) :
    (∑ σ : Fin n → ι, sampleWeight p σ * ∏ i, a (σ i)) = (∑ j, p j * a j)^n := by
  classical
  simpa [sampleWeight, Finset.prod_mul_distrib] using
    (Fintype.sum_pow (fun j => p j * a j) n).symm

lemma sample_mse {ι : Type*} [Fintype ι] (p a : ι → ℝ) (hP : ∑ i, p i = 1)
    (n : ℕ) (ε : ℝ) (H : (∑ j, p j * a j ^ 2)^n ≤ ((∑ j, p j * a j)^n)^2 * (1+ε)) :
    (∑ σ : Fin n → ι, sampleWeight p σ *
      ((∑ j, p j * a j)^n - ∏ i, a (σ i))^2) ≤ ε * ((∑ j, p j * a j)^n)^2 := by
  classical
  let b := (∑ j, p j * a j)^n
  have hs := sampleWeight_eval p (fun j => a j ^ 2) n
  simp_rw [Finset.prod_pow] at hs
  change (∑ σ : Fin n → ι, sampleWeight p σ * (b - ∏ i, a (σ i))^2) ≤ ε * b^2
  simp_rw [sub_sq, mul_add, mul_sub,
    show ∀ σ : Fin n → ι, sampleWeight p σ *
      (2 * b * ∏ i, a (σ i)) = (sampleWeight p σ * ∏ i, a (σ i)) * (2*b)
      by intro σ; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sampleWeight_total p hP,
      ← sum_mul, sampleWeight_eval, hs]
  unfold b
  linarith

/-- Simultaneous approximation in a weighted quadratic norm. -/
lemma sample_factor {ι κ : Type*} [Fintype ι] [Fintype κ] {L : ℕ} (hL : 8 ≤ L)
    {ε : ℝ} (he : 8 ≤ ε * L) (p : ι → ℝ) (a : ι → κ → ℝ) (ψ : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) (ha : ∀ i x, |a i x| ≤ 1) :
    ∃ σ : Fin (L^3) → ι,
      ∑ x, (ψ x * factor L (∑ i, p i * a i x)^(L^3) -
        ψ x * ∏ i, factor L (a (σ i) x))^2 ≤
      ε * ∑ x, (ψ x * factor L (∑ i, p i * a i x)^(L^3))^2 := by
  classical
  let n := L^3
  let b (x : κ) := factor L (∑ i, p i * a i x)^n
  let Y (σ : Fin n → ι) (x : κ) := ∏ i, factor L (a (σ i) x)
  have H (x : κ) :
      ∑ σ : Fin n → ι, sampleWeight p σ * (b x - Y σ x)^2 ≤ ε * (b x)^2 := by
    have h := factor_pow_variance hL he p (fun i => a i x) hp hP (fun i => ha i x)
    unfold b Y
    rw [← factor_mean _ p (fun i => a i x) hP]
    apply sample_mse p (fun i => factor L (a i x)) hP n ε
    rw [factor_mean _ p (fun i => a i x) hP]
    exact h
  refine weighted_choice (sampleWeight p) _
    (fun σ => prod_nonneg fun i _ => hp (σ i)) (sampleWeight_total p hP n) ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  change ∑ σ : Fin n → ι, sampleWeight p σ * (ψ x * b x - ψ x * Y σ x)^2 ≤
    ε * (ψ x * b x)^2
  simp_rw [← mul_sub, mul_pow, mul_left_comm (sampleWeight p _) ((ψ x)^2),
     ← mul_sum]
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (H x) (sq_nonneg _)

end GreenNeg.Mass
end

/- ### A lower bound on the squared norm of the weight

On the central interval the cutoff is one. Each of the L³ factors is
at least 1/2, giving a lower bound uniform in the probability vector.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

lemma wave_abs (p : ZMod m → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (x : ZMod m) : |Wave p x| ≤ 1 :=
  weighted_abs p (fun s => (ZMod.stdAddChar (s*x)).re) hp hP
    fun _ => (Complex.abs_re_le_norm _).trans (char_norm _).le

lemma plateau_total {N : ℕ} (hNm : N ≤ m)
    (ψ : ZMod m → ℝ) (he : ∀ x, Near (N/4) x → ψ x = 1) :
    (N:ℝ)/4 ≤ SqTotal ψ := by
  let I := range (N/4+1)
  have hm := NeZero.pos m
  have hval (j : ℕ) (hj : j ∈ I) : (j:ZMod m).val = j := by
    unfold I at hj
    rw [mem_range] at hj
    exact ZMod.val_natCast_of_lt (by omega)
  have hinj : Set.InjOn (fun j : ℕ => (j:ZMod m)) I := by
    intro j hj k hk heq
    exact (hval j hj).symm.trans ((congrArg ZMod.val heq).trans (hval k hk))
  calc
    _ ≤ (↑(N/4+1:ℕ):ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show N ≤ (N/4+1) * 4 by omega)
    _ = ∑ j ∈ I, ψ (j:ZMod m)^2 := by
      have ht (j : ℕ) (hj : j ∈ I) : ψ (j:ZMod m)^2 = 1 := by
        rw [he _ ⟨j, by rw [Int.natAbs_natCast]; exact Nat.le_of_lt_succ (mem_range.mp hj),
                    Int.cast_natCast _ |>.symm⟩]
        simp
      rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, mul_one]
      simp [I]
    _ = ∑ x ∈ I.image (fun j : ℕ => (j:ZMod m)), ψ x^2 := (sum_image (f:=fun x => ψ x^2) hinj).symm
    _ ≤ SqTotal ψ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _

lemma weight_dom {L : ℕ} (hL : 2 ≤ L) (ψ p : ZMod m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) :
    (1/4:ℝ)^(L^3) * SqTotal ψ ≤ SqTotal (Weight L ψ p) := by
  rw [SqTotal, mul_sum, SqTotal]
  apply sum_le_sum
  intro x _
  change (1/4:ℝ)^(L^3) * ψ x^2 ≤ (ψ x * factor L (Wave p x)^(L^3))^2
  rw [mul_pow, mul_comm, ← pow_mul, mul_comm (L^3) 2, pow_mul]
  refine mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) ?_ _) (sq_nonneg _)
  nlinarith [(factor_bounds hL (wave_abs p hp hP x)).1]

lemma weight_lower {N L : ℕ} (hL : 2 ≤ L) (hNm : N ≤ m)
    (ψ p : ZMod m → ℝ) (he : ∀ x, Near (N/4) x → ψ x = 1)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) :
    (1/4:ℝ)^(L^3) * ((N:ℝ)/4) ≤ SqTotal (Weight L ψ p) :=
  (mul_le_mul_of_nonneg_left (plateau_total hNm ψ he) (by positivity)).trans
    (weight_dom hL ψ p hp hP)

lemma weight_bounds {L : ℕ} (hL : 2 ≤ L) (ψ p : ZMod m → ℝ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) (x : ZMod m) :
    0 ≤ Weight L ψ p x ∧ Weight L ψ p x ≤ 1 := by
  change 0 ≤ ψ x * factor L (Wave p x)^(L^3) ∧
    ψ x * factor L (Wave p x)^(L^3) ≤ 1
  obtain ⟨ha,hb⟩ := factor_bounds hL (wave_abs p hp hP x)
  have h0 : 0 ≤ factor L (Wave p x) := by linarith
  exact ⟨mul_nonneg (hψ0 x) (pow_nonneg h0 _),
    (mul_le_of_le_one_right (hψ0 x) (pow_le_one₀ h0 hb)).trans (hψ1 x)⟩

end GreenNeg.Mass
end

/- ### Character sums and the partition of frequencies into intervals of length q

For m = qN, frequencies at distance greater than qB from zero give character
sums of norm at most N/B. A ball of radius qB meets at most 2B+1 bins,
so the probability from bins of mass at most η in that ball is at most (2B+1)η.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma not_near_neg {B : ℕ} {s : ZMod m} (h : ¬Near B s) : ¬Near B (-s) := by
  rintro ⟨z, hz, he⟩
  apply h
  exact ⟨-z, by simpa using hz, by rw [Int.cast_neg, ← he, neg_neg]⟩

lemma stdAddChar_lower {s : ZMod m} (hs : 2*s.val ≤ m) :
    4 * (s.val : ℝ) / m ≤ ‖ZMod.stdAddChar s - 1‖ := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let x := Real.pi * (s.val : ℝ) / m
  have hx : x ≤ Real.pi / 2 := by
    unfold x
    rw [div_le_div_iff₀ hm (by norm_num), mul_assoc, mul_comm (s.val:ℝ)]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact_mod_cast hs
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hcos : (ZMod.stdAddChar s).re = Real.cos (2*x) := by
    have hcoe : ((s.val:ℤ) : ZMod m) = s := by simp
    rw [← hcoe, ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
    unfold x
    push_cast
    ring_nf
  have hsin := Real.mul_le_sin hx0 hx
  have hsx : 4 * (s.val : ℝ) / m ≤ 2 * Real.sin x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsin (by norm_num : (0:ℝ) ≤ 2))
    unfold x
    have hp := Real.pi_pos
    field_simp
    nlinarith
  refine hsx.trans ?_
  refine (sq_le_sq₀ (by linarith [show 0 ≤ 4 * (s.val:ℝ) / m by positivity])
      (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
      map_one, mul_one, Complex.normSq_eq_norm_sq, char_norm, hcos]
  linarith [Real.sin_sq_eq_half_sub x]

lemma char_far {N q B : ℕ} (hm : m = q*N)
    {s : ZMod m} (hs : ¬Near (q*B) s) :
    2 * (B:ℝ) / N ≤ ‖ZMod.stdAddChar s - 1‖ := by
  have hn : 0 < N := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  have aux (t : ZMod m) (ht : ¬Near (q*B) t) (hle : 2*t.val ≤ m) :
      2 * (B:ℝ) / N ≤ ‖ZMod.stdAddChar t - 1‖ := by
    have hfar : q*B ≤ t.val := le_of_not_gt fun h =>
      ht ⟨(t.val:ℤ), by rw [Int.natAbs_natCast]; exact h.le, by simp⟩
    refine le_trans ?_ (stdAddChar_lower hle)
    rw [show (m:ℝ) = q*(N:ℝ) by exact_mod_cast hm]
    have hfar' : (q:ℝ)*B ≤ t.val := by exact_mod_cast hfar
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : 2 * ((q:ℝ)*B) ≤ 4 * (t.val:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) t.val]
    convert mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) N) using 1
    ring
  by_cases h : 2*s.val ≤ m
  · exact aux _ hs h
  · have hn' : 2*(-s).val ≤ m := by rw [ZMod.neg_val]; split <;> omega
    have hh := aux _ (not_near_neg hs) hn'
    rwa [← char_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj] at hh

def charSum (D : ℕ) (s : ZMod m) : ℂ :=
  ∑ j ∈ range D, ZMod.stdAddChar (s*(j:ZMod m))

lemma charSum_bound (D : ℕ) (s : ZMod m) :
    ‖charSum D s‖ ≤ (D:ℝ) := by
  unfold charSum
  refine (norm_sum_le _ _).trans ?_
  simp

lemma charSum_far {N q B : ℕ} (hm : m = q*N) (hB : 0 < B) (D : ℕ)
    {s : ZMod m} (hs : ¬Near (q*B) s) :
    ‖charSum D s‖ ≤ (N:ℝ) / B := by
  have hn : 0 < N := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  have h := char_far hm hs
  have hh : charSum D s * (ZMod.stdAddChar s - 1) = ZMod.stdAddChar s ^ D - 1 := by
    unfold charSum
    simp_rw [mul_comm s, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    exact geom_sum_mul _ _
  have hmul : ‖charSum D s‖ * (2 * (B:ℝ) / N) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg (charSum D s))).trans ?_
    rw [← norm_mul, hh]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, char_norm, one_pow]
    norm_num
  rw [le_div_iff₀ (by positivity)]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hmul
  linarith

/-- Only this many bins can meet a short interval, including across the seam. -/
lemma bins_near {N q B : ℕ} (hm : m = q*N) (s : ZMod m) :
    ∃ I : Finset ℕ, I.card ≤ 2*B+1 ∧
      ∀ t : ZMod m, Near (q*B) (s-t) → t.val/q ∈ I := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq
  let U := Finset.Icc (-(B:ℤ)) B
  let f : ℤ → ℕ := fun d => (((s.val:ℤ) / q + d) % N).toNat
  refine ⟨U.image f, card_image_le.trans ?_, ?_⟩
  · unfold U
    rw [Int.card_Icc]
    omega
  intro t ht
  obtain ⟨z, hz, he⟩ := ht
  have hz' : -(q:ℤ) * B ≤ z ∧ z ≤ (q:ℤ) * B := by
    rw [neg_mul, ← Nat.cast_mul]
    omega
  have hcast : (((s.val:ℤ) - z : ℤ) : ZMod m) = ((t.val:ℤ) : ZMod m) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ← he, sub_sub_cancel]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp hcast
  let d : ℤ := ((s.val:ℤ)-z) / q - (s.val:ℤ) / q
  refine mem_image.mpr ⟨d, mem_Icc.mpr ⟨?_,?_⟩, ?_⟩
  · have h := Int.ediv_le_ediv hq'
      (sub_le_sub_left hz'.2 (s.val:ℤ))
    rw [Int.sub_mul_ediv_left _ _ hq'.ne'] at h
    dsimp [d]
    omega
  · have hs : (s.val:ℤ)-z ≤ (s.val:ℤ) + (q:ℤ)*B := by linarith [hz'.1]
    have h := Int.ediv_le_ediv hq' hs
    rw [Int.add_mul_ediv_left _ _ hq'.ne'] at h
    dsimp [d]
    omega
  · have hlt : t.val/q < N := (Nat.div_lt_iff_lt_mul hq).mpr (by
      rw [mul_comm, ← hm]; exact t.val_lt)
    have ht' : (t.val:ℤ) = ((s.val:ℤ)-z) + (q:ℤ)*(N*k) := by
      rw [show (m:ℤ) = (q:ℤ)*N by exact_mod_cast hm] at hk
      linarith
    have hbin : ((t.val/q:ℕ):ℤ) = (s.val:ℤ)/q + d + (N:ℤ)*k := by
      rw [Int.natCast_ediv, ht', Int.add_mul_ediv_left _ _ hq'.ne']
      unfold d
      omega
    have hmod := congrArg (fun x : ℤ => x % N) hbin
    change ((t.val/q:ℕ):ℤ) % (N:ℤ) = ((s.val:ℤ)/q + d + N*k) % N at hmod
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt
        (show (0:ℤ) ≤ ((t.val/q:ℕ):ℤ) by positivity) (by exact_mod_cast hlt)] at hmod
    dsimp [f]
    rw [← hmod, Int.toNat_natCast]

def light (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s : ZMod m) : ℝ :=
   if Heavy q η p s then 0 else p s

lemma near_mass {N q B : ℕ} (hm : m = q*N) {η : ℝ} (he : 0 ≤ η)
    (p : ZMod m → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ZMod m) :
    (∑ t : ZMod m, if Near (q*B) (s-t) then light q η p t else 0)
        ≤ (2*(B:ℝ)+1)*η := by
  obtain ⟨I, hi, hcov⟩ := bins_near (B:=B) hm s
  have hn (t) : 0 ≤ light q η p t := by unfold light; split <;> simp [hp]
  calc
    _ ≤ ∑ t : ZMod m, ∑ j ∈ I, if t.val/q=j then light q η p t else 0 := by
      refine sum_le_sum fun t _ => ?_
      by_cases ht : Near (q*B) (s-t)
      · simp [ht, hcov t ht]
      · rw [ite_eq_right ht]
        exact sum_nonneg fun j _ => by split <;> simp [hn]
    _ = ∑ j ∈ I, ∑ t : ZMod m, if t.val/q=j then light q η p t else 0 := sum_comm
    _ ≤ ∑ j ∈ I, η := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : η < ∑ t : ZMod m, if t.val/q=j then p t else 0
      · have ht (t : ZMod m) (h : t.val/q=j) : Heavy q η p t := by
          unfold Heavy; rwa [h]
        have hz (t : ZMod m) : (if t.val/q=j then light q η p t else 0) = 0 := by
          split
          · rename_i h
            simp [light, ht t h]
          · rfl
        simpa only [hz, sum_const_zero] using he
      · refine le_trans ?_ (le_of_not_gt hj)
        refine sum_le_sum fun t _ => ?_
        unfold light
        split_ifs <;> first | exact le_rfl | exact hp _
    _ ≤ (2*(B:ℝ)+1)*η := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ he
      exact_mod_cast hi

end GreenNeg.Mass
end

/- ### Discarding frequencies in bins of small mass

Expanding the squared norm of the character sum on the spatial interval
gives a double sum over frequencies. Nearby pairs are controlled by the
bin masses, and distant pairs by cancellation in the character sum.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

/-- The integer interval [-N,N] covers Near N, whether or not it wraps. -/
lemma interval_cover (N : ℕ) (g : ZMod m → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x : ZMod m, (if Near N x then g x else 0) ≤
      ∑ j ∈ range (2*N+1), g ((j:ZMod m) + -(N:ZMod m)) := by
  let v := fun j : ℕ => (j:ZMod m) + -(N:ZMod m)
  trans ∑ x : ZMod m, ∑ j ∈ range (2*N+1), if x = v j then g x else 0
  · refine sum_le_sum fun x _ => ?_
    have hnn (j : ℕ) (_ : j ∈ range (2*N+1)) :
        0 ≤ if x = v j then g x else 0 := by split <;> simp [hg]
    split
    · rename_i hx
      obtain ⟨z,hz,hx⟩ := hx
      let j := (z+(N:ℤ)).toNat
      have hj : j ∈ range (2*N+1) := mem_range.mpr (by dsimp [j]; omega)
      have hcast : ((j:ℤ) : ZMod m) = (z:ZMod m) + (N:ZMod m) := by
        unfold j
        rw [Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast]
      rw [Int.cast_natCast] at hcast
      have hxe : x = v j := by dsimp [v]; rw [hcast, add_neg_cancel_right, hx]
      have hs := single_le_sum hnn hj
      rwa [ite_eq_left hxe] at hs
    · exact sum_nonneg hnn
  · rw [sum_comm]
    simp [v]

def cWave (p : ZMod m → ℝ) (x : ZMod m) : ℂ :=
  ∑ s : ZMod m, (p s:ℂ) * ZMod.stdAddChar (s*x)

lemma wave_sq_bound (p : ZMod m → ℝ) (x : ZMod m) :
    Wave p x ^ 2 ≤ ‖cWave p x‖^2 := by
  have he : Wave p x = (cWave p x).re := by simp [Wave, cWave]
  rw [he, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

lemma cWave_sq (p : ZMod m → ℝ) (x : ZMod m) :
    (↑(‖cWave p x‖^2):ℂ) = ∑ s, ∑ t, (p s:ℂ)*(p t:ℂ)*ZMod.stdAddChar ((s-t)*x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  unfold cWave
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [map_mul (starRingEnd ℂ), char_conj, Complex.conj_ofReal, sub_mul, sub_eq_add_neg,
      AddChar.map_add_eq_mul]
  ring

lemma cWave_interval (p : ZMod m → ℝ) (D : ℕ) (y : ZMod m) :
    (↑(∑ j ∈ range D, ‖cWave p ((j:ZMod m) + y)‖^2):ℂ) =
       ∑ s, ∑ t, (p s:ℂ)*(p t:ℂ)*ZMod.stdAddChar ((s-t)*y) * charSum D (s-t) := by
  rw [Complex.ofReal_sum]
  simp_rw [cWave_sq]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold charSum
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add, AddChar.map_add_eq_mul]
  ring

lemma wave_interval (p : ZMod m → ℝ) (hp : ∀ i, 0 ≤ p i) (N : ℕ) :
    ∑ x : ZMod m, (if Near N x then Wave p x ^ 2 else 0) ≤
       ∑ s, p s * ∑ t, p t * ‖charSum (2*N+1) (s-t)‖ := by
  let D := 2*N+1
  let y : ZMod m := -(N:ZMod m)
  refine (interval_cover N _ (fun x => sq_nonneg _)).trans ?_
  calc
    _ ≤ ∑ j ∈ range D, ‖cWave p ((j:ZMod m) + y)‖^2 :=
      sum_le_sum fun j _ => wave_sq_bound p _
    _ = ‖(↑(∑ j ∈ range D, ‖cWave p ((j:ZMod m) + y)‖^2):ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ _ := by
      rw [cWave_interval]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, char_norm, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hp _), abs_of_nonneg (hp _), mul_assoc]

lemma light_nonneg {q : ℕ} {η : ℝ} {p : ZMod m → ℝ} (hp : ∀ i, 0 ≤ p i) (s) :
    0 ≤ light q η p s := by unfold light; split <;> simp [hp]

lemma light_sum_le {q : ℕ} {η : ℝ} {p : ZMod m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hP : ∑ i, p i = 1) : ∑ s, light q η p s ≤ 1 := by
  refine le_trans ?_ hP.le
  apply sum_le_sum
  intro i _
  unfold light
  split <;> simp [hp]

lemma light_char_bound {N q B : ℕ} (hm : m=q*N) (hB : 0 < B) {η : ℝ} (he : 0 ≤ η)
    (p : ZMod m → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (s : ZMod m) :
    ∑ t, light q η p t * ‖charSum (2*N+1) (s-t)‖ ≤
      (N:ℝ) * (3 * ((2*(B:ℝ)+1)*η) + 1 / B) := by
  have hn : 1 ≤ N := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  calc
    _ ≤ ∑ t : ZMod m,
        (3*(N:ℝ) * (if Near (q*B) (s-t) then light q η p t else 0)
        + ((N:ℝ)/B) * light q η p t) := by
      refine sum_le_sum fun t _ => ?_
      have hlt := light_nonneg (q:=q) (η:=η) hp t
      rw [mul_comm]
      split
      · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ hlt) (by positivity)
        refine (charSum_bound _ _).trans ?_
        have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
        push_cast
        linarith
      · rename_i ht
        rw [mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (charSum_far hm hB _ ht) hlt
    _ ≤ 3 * (N:ℝ) * ((2*(B:ℝ)+1)*η) + ((N:ℝ)/B)*1 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (near_mass hm he p hp s) (by positivity))
        (mul_le_mul_of_nonneg_left (light_sum_le hp hP) (by positivity))
    _ = _ := by ring

/-- We may discard bins of sufficiently small probability. The width threshold
    and mass threshold depend only on the requested error. -/
lemma light_small {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m N q : ℕ) [NeZero m], m = q*N →
      ∀ p : ZMod m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∑ x : ZMod m, (if Near N x then Wave (light q η p) x ^ 2 else 0) ≤
          (N:ℝ) * ξ := by
  obtain ⟨B,hB⟩ := exists_nat_gt (2/ξ)
  have bp : 0 < (B:ℝ) := lt_trans (by positivity) hB
  have hb : 0 < B := by exact_mod_cast bp
  let η := ξ / (6*(2*(B:ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro m N q inst hm p hp hP
  have hsmall : 3 * ((2*(B:ℝ)+1)*η) + 1 / B ≤ ξ := by
    have hh : 3 * ((2*(B:ℝ)+1)*η) = ξ/2 := by unfold η; field_simp; norm_num
    have hhh : 1 / (B:ℝ) ≤ ξ / 2 := by
      rw [div_le_div_iff₀ bp (by norm_num)]
      linarith [(div_lt_iff₀ hξ).mp hB]
    linarith
  refine (wave_interval _ (light_nonneg hp) N).trans ?_
  have hp' : (∑ s, light q η p s) ≤ 1 := light_sum_le hp hP
  calc
    _ ≤ ∑ s, light q η p s * ((N:ℝ)*ξ) := by
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (light_nonneg hp _)
      exact (light_char_bound hm hb hη.le p hp hP s).trans
        (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) hp'

end GreenNeg.Mass
end

/- ### An interval cutoff with a small Fourier tail

Start with the indicator of the interval of radius N/2 and average it
over a short interval L³ times. The total shift is at most N/4. Outside
the frequency interval of radius qL⁴, each averaging step multiplies the
Fourier coefficients by a number of norm at most 1/4.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

def av {m : ℕ} (D : ℕ) (f : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  (∑ j ∈ range D, f (x + (j:ZMod m))) / D

def smooth {m : ℕ} (N D : ℕ) : ℕ → ZMod m → ℝ
  | 0 => fun x => if Near (N/2) x then 1 else 0
  | k+1 => av D (smooth N D k)

omit [NeZero m] in
lemma smooth_bounds {D : ℕ} (hD : 0 < D) (N k : ℕ) (x : ZMod m) :
    0 ≤ smooth N D k x ∧ smooth N D k x ≤ 1 := by
  induction k generalizing x with
  | zero => simp only [smooth]; split <;> simp
  | succ k ih =>
    rw [smooth, av]
    constructor
    · exact div_nonneg (sum_nonneg fun j _ => (ih _).1) (Nat.cast_nonneg _)
    · rw [div_le_one (by positivity)]
      refine (sum_le_sum fun j _ => (ih _).2).trans ?_
      simp

omit [NeZero m] in
lemma smooth_in {D : ℕ} (hD : 0 < D) (N k : ℕ) (x : ZMod m)
    (h : ∃ z : ℤ, z.natAbs + k*D ≤ N/2 ∧ x = z) :
    smooth N D k x = 1 := by
  induction k generalizing x with
  | zero =>
    simp only [smooth, ite_eq_left_iff]
    have hx : Near (N/2) x := by
      simpa only [Near, zero_mul, add_zero] using h
    simp [hx]
  | succ k ih =>
    obtain ⟨z,hz,rfl⟩ := h
    rw [smooth, av]
    have hh (j : ℕ) (hj : j ∈ range D) :
        smooth N D k ((z:ZMod m) + (j:ZMod m)) = 1 := by
      apply ih
      refine ⟨z+j, ?_, by simp⟩
      rw [Nat.succ_mul] at hz
      rw [mem_range] at hj
      omega
    rw [sum_congr rfl hh, sum_const, card_range, nsmul_eq_mul, mul_one,
        div_self (by positivity)]

omit [NeZero m] in
lemma smooth_out (N D k : ℕ) (x : ZMod m)
    (h : ¬ Near (N/2+k*D) x) :
    smooth N D k x = 0 := by
  induction k generalizing x with
  | zero => simpa [smooth] using (show ¬ Near (N/2) x by simpa using h)
  | succ k ih =>
    rw [smooth, av]
    suffices (∑ j ∈ range D, smooth N D k (x+(j:ZMod m))) = 0 by
      rw [this, zero_div]
    refine sum_eq_zero fun j hj => ih _ ?_
    rintro ⟨z,hz,hx⟩
    apply h
    refine ⟨z-j, ?_, ?_⟩
    · rw [Nat.succ_mul]
      rw [mem_range] at hj
      omega
    · rw [Int.cast_sub, Int.cast_natCast, ← hx, add_sub_cancel_right]

lemma ft_translate (f : ZMod m → ℝ) (s y : ZMod m) :
    (∑ x : ZMod m, ZMod.stdAddChar (s*x)*(f (x+y):ℂ)) =
    ZMod.stdAddChar (-(s*y)) * ∑ x : ZMod m, ZMod.stdAddChar (s*x)*(f x:ℂ) := by
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => ?_
  change _ = ZMod.stdAddChar (-(s*y)) *
      (ZMod.stdAddChar (s*(x+y)) * (f (x+y):ℂ))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, mul_add, add_comm (s*x), neg_add_cancel_left]

lemma ft_av (D : ℕ) (f : ZMod m → ℝ) (s : ZMod m) :
    FT (fun x => (av D f x:ℂ)) s =
      (charSum D (-s) / (D:ℂ)) * FT (fun x => (f x:ℂ)) s := by
  unfold FT av
  conv_lhs =>
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum,
      ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  simp_rw [ft_translate, ← sum_mul]
  unfold charSum
  simp_rw [neg_mul]
  ring

lemma ft_smooth (N D k : ℕ) (s : ZMod m) :
    FT (fun x => (smooth N D k x:ℂ)) s =
      (charSum D (-s) / (D:ℂ))^k * FT (fun x => (smooth N D 0 x:ℂ)) s := by
  induction k with
  | zero => simp
  | succ k ih =>
    change FT (fun x => (av D (smooth N D k) x:ℂ)) s = _
    rw [ft_av, ih, pow_succ', mul_assoc]

def rawFT (f : ZMod m → ℝ) : ZMod m → ℂ :=
  FT (fun x => (f x:ℂ))

lemma rawFT_sq (f : ZMod m → ℝ) :
    ∑ v, ‖rawFT f v‖^2 = SqTotal f / (m:ℝ) := by
  unfold rawFT
  rw [FT_sq]
  simp [Complex.norm_real, SqTotal]

def tail (f : ZMod m → ℝ) (C : ZMod m → Prop) : ℝ :=
  ∑ v, if C v then 0 else ‖rawFT f v‖^2

lemma smooth_step {q N L D : ℕ} (hm : m=q*N) (hL : 32 ≤ L) (hN : N ≤ 8*L^3*D)
    (hD : 0 < D) (s : ZMod m) (hs : ¬Near (q*L^4) s) :
    ‖charSum D (-s) / (D:ℂ)‖ ≤ 1/4 := by
  have hl : 0 < L := by omega
  have hb := charSum_far hm (B:=L^4) (by positivity) D (not_near_neg hs)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine hb.trans ?_
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ (by norm_num), one_mul]
  have hnat : N * 4 ≤ D * L^4 := by
    calc
      _ ≤ 8*L^3*D*4 := Nat.mul_le_mul_right _ hN
      _ = D*L^3*32 := by ring
      _ ≤ D*L^3*L := Nat.mul_le_mul_left _ hL
      _ = D*L^4 := by ring
  exact_mod_cast hnat

lemma smooth_base_total {N : ℕ} (hN : 1 ≤ N) (D : ℕ) :
    SqTotal (smooth (m:=m) N D 0) ≤ 3*(N:ℝ) := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  calc
    _ ≤ ∑ x : ZMod m, if Near N x then (1:ℝ) else 0 := by
      refine sum_le_sum fun x _ => ?_
      rw [smooth]
      by_cases hx : Near (N/2) x
      · have hxx : Near N x := by
          obtain ⟨z,hz,he⟩ := hx
          exact ⟨z, by omega, he⟩
        simp [hx, hxx]
      · simp [hx]; split <;> simp
    _ ≤ ∑ _j ∈ range (2*N+1), (1:ℝ) :=
      interval_cover (m:=m) N (fun _ => (1:ℝ)) (by simp)
    _ ≤ 3*(N:ℝ) := by simp; linarith

lemma smooth_tail {q N L D : ℕ} (hm : m=q*N) (hL : 32 ≤ L) (hN : N ≤ 8*L^3*D)
    (hD : 0 < D) :
    tail (smooth (m:=m) N D (L^3)) (Near (q*L^4)) ≤
      (1/16:ℝ)^(L^3) * (3*(N:ℝ) / (m:ℝ)) := by
  have hn : 1 ≤ N := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm,h])
  have h0 : (0:ℝ) ≤ (1/16:ℝ)^(L^3) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
     (div_le_div_of_nonneg_right (smooth_base_total (m:=m) hn D) (Nat.cast_nonneg _)) h0)
  rw [← rawFT_sq, mul_sum]
  unfold tail
  apply sum_le_sum
  intro s _
  split
  · exact mul_nonneg h0 (sq_nonneg _)
  · rename_i hs
    unfold rawFT
    rw [ft_smooth, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (L^3) 2, pow_mul]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ _) (sq_nonneg _)
    have hle := smooth_step hm hL hN hD s hs
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by norm_num)

lemma smooth_saving {L : ℕ} (hL : 32 ≤ L) {ε : ℝ} (he : 0 < ε)
    (heL : 8 ≤ ε * L) :
    (1/16:ℝ)^(L^3) * 3 ≤ ε * ((1/4:ℝ)^(L^3) / 4) := by
  have hl : (32:ℝ) ≤ L := by exact_mod_cast hL
  have hpower : 12 * (1/4:ℝ)^(L^3) ≤ ε := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hb := one_add_mul_sub_le_pow (show -(1:ℝ) ≤ 4 by norm_num) (L^3)
    push_cast at hb
    have hh : 2 * (L:ℝ) ≤ 4^(L^3) := by
      have ha : (L:ℝ) ≤ (L:ℝ)^3 := by
        nlinarith [mul_nonneg (show 0 ≤ (L:ℝ) by positivity)
          (show 0 ≤ (L:ℝ)^2 - 1 by nlinarith)]
      linarith
    linarith [mul_le_mul_of_nonneg_left hh he.le]
  calc
    _ = (12*(1/4:ℝ)^(L^3))*((1/4:ℝ)^(L^3)/4) := by
      rw [show (1/16:ℝ) = 1/4 * (1/4) by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)

lemma smooth_scale {N L : ℕ} (hL : 32 ≤ L) (hN : 8*L^3 ≤ N) :
    ∃ D : ℕ, 0 < D ∧ N ≤ 8*L^3*D ∧ 4*L^3*D ≤ N := by
  have hl : 0 < L := by omega
  have hn : 0 < 4*L^3 := by positivity
  let D := N / (4*L^3)
  have hd : 0 < D := Nat.div_pos (by linarith) hn
  have hlt : N < 4*L^3*(D+1) := Nat.lt_mul_div_succ N hn
  refine ⟨D,hd,?_,Nat.mul_div_le _ _⟩
  exact le_trans hlt.le ((Nat.mul_le_mul_left _ (show D+1 ≤ D*2 by omega)).trans
    (by ring_nf; exact le_rfl))

lemma smooth_exists {L : ℕ} (hL : 32 ≤ L) {ε : ℝ} (he : 0 < ε)
    (heL : 8 ≤ ε * L) {q N : ℕ} (hm : m=q*N) (hN : 8*L^3 ≤ N) :
    ∃ ψ : ZMod m → ℝ,
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ x, Near (N/4) x → ψ x = 1) ∧ (∀ x, ¬ Near N x → ψ x = 0) ∧
      ∀ p : ZMod m → ℝ, (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
        tail ψ (Near (q*L^4)) ≤ ε * (SqTotal (Weight L ψ p) / (m:ℝ)) := by
  obtain ⟨D,hD,h1,h2⟩ := smooth_scale hL hN
  let ψ := smooth (m:=m) N D (L^3)
  have hinner : ∀ x, Near (N/4) x → ψ x = 1 := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := hx
    refine smooth_in hD N _ _ ⟨z, ?_, hx⟩
    rw [mul_assoc] at h2
    omega
  have houter : ∀ x, ¬ Near N x → ψ x = 0 := by
    intro x hx
    apply smooth_out
    rintro ⟨z,hz,he'⟩
    rw [mul_assoc] at h2
    exact hx ⟨z, by omega, he'⟩
  refine ⟨ψ, fun x => (smooth_bounds hD N _ x).1, fun x => (smooth_bounds hD N _ x).2,
    hinner, houter, ?_⟩
  intro p hp hP
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm,h])
  have hNm : N ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left _ hq
  have hlow := weight_lower (by omega : 2 ≤ L) hNm ψ p hinner hp hP
  refine (smooth_tail hm hL h1 hD).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlow (Nat.cast_nonneg m)) he.le)
  have hh := mul_le_mul_of_nonneg_right (smooth_saving hL he heL)
    (show 0 ≤ (N:ℝ)/m by positivity)
  convert hh using 1 <;> ring

end GreenNeg.Mass
end
