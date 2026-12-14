import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part086FormalHeight
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Branches
section

/-!
# Tame radicals and cyclic binomial products

We choose the root of 1 + z in a given local branch and relate roots in
power series rings to rational binomial series. The product over a cyclic
orbit is multiplicative in its exponent vector.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

/-! ## Branch convention -/

/-- `N`th roots of `1+z`, `|z|<1`, live in ℂ for all absolute values.
The branch convention only concerns these tame places. -/
def Tame (N : ℕ) (v : AbsoluteValue ℂ ℝ) : Prop :=
  (∀ z, v z = ‖z‖) ∨ (IsNonarchimedean v ∧ v N = 1)

/-- Principal branch over the disk based at one. -/
structure Branch (N : ℕ) (v : AbsoluteValue ℂ ℝ) (z r : ℂ) : Prop where
  tame : Tame N v
  small : v z < 1
  pow : r ^ N = 1 + z
  arch : (∀ y, v y = ‖y‖) → r = Complex.exp (Complex.log (1+z) / N)
  finite : IsNonarchimedean v → v (r - 1) < 1

def branchRoot (N : ℕ) (v : AbsoluteValue ℂ ℝ) (z : ℂ) : ℂ :=
  Classical.epsilon (Branch N v z)

section

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

lemma near_value (hv : IsNonarchimedean v) {x : K}
    (hx : v (x - 1) < 1) : v x = 1 := by
  have h : v (x - 1) < v 1 := by rwa [map_one]
  rw [← sub_add_cancel x 1, hv.add_eq_max_of_ne v.map_neg h.ne, max_eq_right h.le, map_one]

lemma near_mul (hv : IsNonarchimedean v) {x y : K}
    (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) : v (x * y - 1) < 1 := by
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  refine (hv _ _).trans_lt (max_lt ?_ hx)
  rwa [map_mul, near_value hv hx, one_mul]

lemma near_pow (hv : IsNonarchimedean v) {x : K}
    (hx : v (x - 1) < 1) (i : ℕ) : v (x ^ i - 1) < 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; exact near_mul hv ih hx

lemma near_pow_sub (hv : IsNonarchimedean v) {N : ℕ}
    (hN : v N = 1) {x y : K} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) :
    v (x ^ N - y ^ N) = v (x - y) := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  rw [← geom_sum₂_mul, map_mul]
  let S := ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)
  have h : v (S - N) < v N := by
    rw [hN]
    have E : S - N = ∑ i ∈ Finset.range N, (x ^ i * y ^ (N - 1 - i) - 1) := by
      simp [S, Finset.sum_sub_distrib]
    rw [E]
    obtain ⟨i, _, hi⟩ := hv.finset_image_add_of_nonempty
      (fun i => x ^ i * y ^ (N - 1 - i) - 1)
      ⟨0, Finset.mem_range.mpr hpos⟩
    exact hi.trans_lt (near_mul hv (near_pow hv hx _) (near_pow hv hy _))
  have E : v S = 1 := by
    rw [← sub_add_cancel S N, hv.add_eq_max_of_ne v.map_neg h.ne, max_eq_right h.le, hN]
  rw [E, one_mul]

lemma near_pow_inj (hv : IsNonarchimedean v) {N : ℕ}
    (hN : v N = 1) {x y : K} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1)
    (h : x ^ N = y ^ N) : x = y := by
  have := (near_pow_sub hv hN hx hy).symm
  rwa [h, sub_self, map_zero, map_eq_zero, sub_eq_zero] at this

lemma near_pow_eq_one (hv : IsNonarchimedean v) {N : ℕ}
    (hN : v N = 1) {x : K} (hx : v (x - 1) < 1) (h : x ^ N = 1) : x = 1 :=
  near_pow_inj hv hN hx (by simp) (by simpa using h)

end

section

variable {N : ℕ} {v : AbsoluteValue ℂ ℝ} {z r s : ℂ}

lemma not_arch (hv : IsNonarchimedean v) : ¬ (∀ y, v y = ‖y‖) := by
  intro h
  have cyclicRadicalProduct := hv 1 1
  rw [h, h] at cyclicRadicalProduct
  norm_num at cyclicRadicalProduct

lemma plus_ne (hz : v z < 1) : 1 + z ≠ 0 := by
  intro h
  rw [show z = -1 by linear_combination h, v.map_neg, map_one] at hz
  exact lt_irrefl _ hz

lemma Branch.unique (hr : Branch N v z r) (hs : Branch N v z s) : r = s := by
  rcases hr.tame with h|⟨h, hN⟩
  · rw [hr.arch h, hs.arch h]
  · exact near_pow_inj h hN (hr.finite h) (hs.finite h) (hr.pow.trans hs.pow.symm)

lemma Branch.of_finite (hv : IsNonarchimedean v) (hN : v N = 1)
    (hz : v z < 1) (hr : r ^ N = 1 + z) (hr' : v (r - 1) < 1) :
    Branch N v z r :=
  ⟨Or.inr ⟨hv,hN⟩, hz, hr, fun h => (not_arch hv h).elim, fun _ => hr'⟩

variable [NeZero N]

lemma Branch.ne (hr : Branch N v z r) : r ≠ 0 := by
  intro e
  exact plus_ne hr.small (by rw [← hr.pow, e, zero_pow (NeZero.ne N)])

lemma Branch.of_arch (hv : ∀ y, v y = ‖y‖) (hz : v z < 1) :
    Branch N v z (Complex.exp (Complex.log (1+z) / N)) :=
  ⟨Or.inl hv, hz, by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne N),
        Complex.exp_log (plus_ne hz)],
   fun _ => rfl, fun h => (not_arch h hv).elim⟩

open Polynomial in
lemma exists_near (hz : v z < 1) :
    ∃ r : ℂ, r ^ N = 1 + z ∧ v (r - 1) < 1 := by
  let P := X ^ N - C (1 + z)
  have hm : P.Monic := monic_X_pow_sub_C _ (NeZero.ne N)
  by_contra! h
  apply hz.not_ge
  rw [← v.map_neg, show -z = P.eval 1 by simp [P],
      (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hm]
  have aux (s : Multiset ℂ) (hs : ∀ x ∈ s, 1 ≤ v x) : 1 ≤ v s.prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      rw [Multiset.prod_cons, map_mul]
      simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
      exact one_le_mul_of_one_le_of_one_le hs.1 (ih hs.2)
  apply aux
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  rw [← v.map_neg, neg_sub]
  exact h r (by simpa [IsRoot, P, sub_eq_zero] using (mem_roots hm.ne_zero).mp hr)

lemma Branch.exists_unique (hv : Tame N v) (hz : v z < 1) :
    ∃! r, Branch N v z r := by
  have Ex : ∃ r, Branch N v z r := by
    rcases hv with h|⟨h,hN⟩
    · exact ⟨_, Branch.of_arch h hz⟩
    · obtain ⟨r, hr, hr'⟩ := exists_near (N := N) hz
      exact ⟨r, Branch.of_finite h hN hz hr hr'⟩
  obtain ⟨r, hr⟩ := Ex
  exact ⟨r, hr, fun _ hs => hr.unique hs |>.symm⟩

lemma branchRoot_spec (hv : Tame N v) (hz : v z < 1) :
    Branch N v z (branchRoot N v z) :=
  Classical.epsilon_spec (Branch.exists_unique hv hz).exists

end

/-! ## Formal radicals -/

variable {N : ℕ}

open PowerSeries

lemma eq_of_pow {F : Type*} [Field F] [CharZero F]
    {x y : F⟦X⟧} [NeZero N]
    (hc : constantCoeff x = constantCoeff y)
    (hne : constantCoeff x ≠ 0)
    (h : x ^ N = y ^ N) : x = y := by
  rw [← sub_eq_zero, ← geom_sum₂_mul, mul_eq_zero] at h
  apply sub_eq_zero.mp
  refine h.resolve_left fun h0 => ?_
  have hh := congrArg constantCoeff h0
  simp only [map_sum, map_mul, map_pow, ← hc, geom_sum₂_self, map_zero] at hh
  exact (mul_ne_zero (by exact_mod_cast NeZero.ne N) (pow_ne_zero _ hne)) hh

lemma binomialSeries_pow (q : ℚ) (n : ℕ) :
    PowerSeries.binomialSeries ℂ q ^ n =
      PowerSeries.binomialSeries ℂ (q * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, binomialSeries_add]

lemma coeff_pow_root [NeZero N] {t : ℂ⟦X⟧} {ℓ : ℕ} {a : ℂ}
    (hc : constantCoeff t = 1)
    (h : t ^ N = (1 + C a * X) ^ ℓ)
    (i k : ℕ) :
    coeff i (t ^ k) = a ^ i * (Ring.choose ((ℓ:ℚ)*k/N) i : ℚ) := by
  have E : t = rescale a (PowerSeries.binomialSeries ℂ ((ℓ:ℚ)/N)) := by
    apply eq_of_pow (N := N)
    · rw [hc, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
          coeff_zero_eq_constantCoeff_apply]; simp
    · simp [hc]
    · rw [h, ← map_pow, binomialSeries_pow,
          div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N), binomialSeries_nat]
      simp
  rw [E, ← map_pow, binomialSeries_pow, div_mul_eq_mul_div,
      coeff_rescale, binomialSeries_coeff, Rat.smul_def, mul_one]

/-- Forward difference. -/
def cyclicDifference {A : Type*} [Sub A] (j : ZMod N → A) (b : ZMod N) : A :=
  j (b+1) - j b

variable [NeZero N]

/-- Product of formal radicals indexed by one orbit of sheets. The bet is
there's strong arithmetic savings in the product vs individual factors.
-/
def cyclicRadicalProduct (ζ : ℂ) (j : ZMod N → ℤ) : ℂ⟦X⟧ :=
  ∏ b, rescale (-(ζ ^ (-b).val)) (PowerSeries.binomialSeries ℂ ((j b:ℚ)/N))

lemma map_cyclicRadicalProduct (σ : ℂ →+* ℂ) (ζ : ℂ) (j : ZMod N → ℤ) :
    map σ (cyclicRadicalProduct ζ j) = cyclicRadicalProduct (σ ζ) j := by
  rw [cyclicRadicalProduct,cyclicRadicalProduct,map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  ext i
  simp only [coeff_map, coeff_rescale, binomialSeries_coeff, Rat.smul_def,
    map_mul, map_neg, map_pow, mul_one, map_ratCast]

lemma map_coeff_cyclicRadicalProduct {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ]
    (σ : F) (ζ : ℂ) (j : ZMod N → ℤ) (i : ℕ) :
    σ (coeff i (cyclicRadicalProduct ζ j)) = coeff i (cyclicRadicalProduct (σ ζ) j) :=
  (coeff_map (σ : ℂ →+* ℂ) i _).symm.trans (by rw [map_cyclicRadicalProduct]; rfl)

@[simp] lemma constantCoeff_cyclicRadicalProduct (ζ : ℂ) (j : ZMod N → ℤ) :
    constantCoeff (cyclicRadicalProduct ζ j) = 1 := by
  rw [cyclicRadicalProduct, map_prod]
  refine Finset.prod_eq_one fun b _ => ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      coeff_zero_eq_constantCoeff_apply]; simp

lemma cyclicRadicalProduct_add (ζ : ℂ) (j k : ZMod N → ℤ) :
    cyclicRadicalProduct ζ (j+k) = cyclicRadicalProduct ζ j * cyclicRadicalProduct ζ k := by
  simp only [cyclicRadicalProduct, Pi.add_apply, Int.cast_add, add_div, binomialSeries_add,
    map_mul, Finset.prod_mul_distrib]

@[simp] lemma cyclicRadicalProduct_zero (ζ : ℂ) : cyclicRadicalProduct ζ (0 : ZMod N → ℤ) = 1 := by
  simp [cyclicRadicalProduct]

lemma cyclicRadicalProduct_nsmul (ζ : ℂ) (j : ZMod N → ℤ) (n : ℕ) :
    cyclicRadicalProduct ζ (n • j) = cyclicRadicalProduct ζ j ^ n := by
  induction n with
  | zero => rw [zero_smul, cyclicRadicalProduct_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, cyclicRadicalProduct_add, ih, pow_succ]

end OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.SmallDivisors
section

/-!
# Small-divisor estimates for cyclic radical products

For nonarchimedean absolute values we control the coefficients of the cyclic
binomial product. A vanishing higher forward difference of the exponents
modulo the orbit length bounds the small-divisor loss.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

open PowerSeries
open Real (exp log)
open OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

variable {N : ℕ} [NeZero N] {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)

omit [NeZero N] in
lemma norm_choose (j : ℤ) (h : ℕ) :
    ‖((Ring.choose ((j:ℚ)/N) h : ℚ) : ℂ)‖ ≤ exp (|(j:ℝ)|/N + h) := by
  change ‖Rat.castHom ℂ (Ring.choose _ _)‖ ≤ _
  rw [Ring.map_choose, map_div₀, map_intCast, map_natCast]
  simpa using OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.norm_choose ((j:ℂ)/N) h

include hv

lemma finite_choose (j : ℤ) (h : ℕ) :
    v ((Ring.choose ((j:ℚ)/N) h : ℚ) : ℂ) ≤ exp (-2 * h * log (v N)) := by
  have hc : Cleared ⊥ N ((j:ℚ)/N) := by
    unfold Cleared
    rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne N)]
    exact intCast_mem _ _
  obtain ⟨a,ha⟩ := (choose_cleared ⊥ hc h).mem_bot
  have he := congrArg (Rat.castHom ℂ) ha
  rw [map_mul, map_natCast, map_intCast, Rat.coe_castHom, Nat.cast_pow] at he
  rw [show -2 * (h:ℝ) * log (v N) = -((↑(2*h:ℕ):ℝ) * log (v N)) by push_cast; ring,
      Real.exp_neg, ← one_div, le_div_iff₀' (by positivity)]
  rw [Real.exp_nat_mul, Real.exp_log (v.pos (by exact_mod_cast NeZero.ne N)),
      ← map_pow, ← map_mul, he]
  exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) v.map_neg

/-! ## Completing a trunk -/

private def Slope (v : AbsoluteValue ℂ ℝ) (s : ℝ) (f : ℂ⟦X⟧) : Prop :=
  ∀ h : ℕ, v (coeff h f) ≤ exp (h * s)

variable {s : ℝ} {f g : ℂ⟦X⟧}

omit hv in
private lemma slope_one : Slope v s 1 := by
  intro h
  rw [coeff_one]
  split
  · subst h; simp
  · rw [map_zero]; positivity

omit hv in
private lemma Slope.mono (hf : Slope v s f) {s' : ℝ} (h : s ≤ s') : Slope v s' f :=
  fun n => (hf n).trans (by gcongr)

private lemma Slope.sub (hf : Slope v s f) (hg : Slope v s g) : Slope v s (f-g) := by
  intro h
  rw [map_sub, sub_eq_add_neg]
  exact (hv _ _).trans (max_le (hf h) (by rw [v.map_neg]; exact hg h))

private lemma sum_le {ι : Type} {S : Finset ι} {F : ι → ℂ} {a : ℝ}
    (h : ∀ i ∈ S, v (F i) ≤ exp a) : v (∑ i ∈ S, F i) ≤ exp a := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.sum_empty, map_zero]; positivity
  obtain ⟨i,hi,h'⟩ := hv.finset_image_add_of_nonempty F hS
  exact h'.trans (h i hi)

private lemma Slope.mul (hf : Slope v s f) (hg : Slope v s g) : Slope v s (f*g) := by
  intro h
  rw [coeff_mul]
  apply sum_le hv
  intro ij hij
  rw [map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, Nat.cast_add, add_mul, Real.exp_add]
  exact mul_le_mul (hf _) (hg _) (v.nonneg _) (by positivity)

private lemma Slope.pow (hf : Slope v s f) (k : ℕ) : Slope v s (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact slope_one
  | succ k ih => rw [pow_succ]; exact ih.mul hv hf

omit [NeZero N] in
private lemma rebate : 0 ≤ -log (v N) :=
  neg_nonneg.mpr (Real.log_nonpos (v.nonneg _)
    (hv.apply_natCast_le_one (map_zero_le v 1) (map_one v)))

private lemma binom_step (hf : Slope v s f) (Xf : X ^ N ∣ f) :
    ∃ g : ℂ⟦X⟧, Slope v (s + 2 * (-log (v N)) / N) g ∧
      constantCoeff g = 1 ∧ g ^ N * (1 + f) = 1 := by
  have cf : constantCoeff f = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using X_pow_dvd_iff.mp Xf 0 (NeZero.pos _)
  let B := PowerSeries.binomialSeries ℂ ((↑(-1:ℤ):ℚ)/N)
  have hsub : HasSubst f := HasSubst.of_constantCoeff_zero cf
  let k := PowerSeries.substAlgHom (R := ℂ) hsub
  refine ⟨k B, ?_, ?_, ?_⟩
  · intro h
    rw [show k B = subst f B by rw [← coe_substAlgHom hsub],
        coeff_subst' hsub, finsum_eq_sum _ (coeff_subst_finite' hsub _ _)]
    apply sum_le hv
    intro i _
    by_cases hhi : h < N * i
    · have Xfi : X ^ (N*i) ∣ f ^ i := by rw [pow_mul]; exact pow_dvd_pow_of_dvd Xf _
      rw [X_pow_dvd_iff.mp Xfi _ hhi, smul_zero, map_zero]; positivity
    have npos : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    simp only [B, binomialSeries_coeff, Rat.smul_def, mul_one, smul_eq_mul, map_mul]
    apply (mul_le_mul (finite_choose hv _ _) (hf.pow hv i h)
      (v.nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp, mul_add, add_comm _ ((h:ℝ)*s), add_le_add_iff_left,
        ← mul_div_assoc]
    apply (le_div_iff₀ npos).mpr
    have : (N:ℝ) * i ≤ h := by exact_mod_cast le_of_not_gt hhi
    nlinarith [mul_le_mul_of_nonneg_right this (rebate (N := N) hv)]
  · rw [show k B = subst f B by rw [← coe_substAlgHom hsub],
        ← coeff_zero_eq_constantCoeff_apply, coeff_subst' hsub, finsum_eq_single _ 0]
    · simp [B]
    intro i hi
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow, cf, zero_pow hi, smul_zero]
  · have E : B ^ N * (1 + X) = 1 := by
      unfold B
      rw [binomialSeries_pow, div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N)]
      have E : PowerSeries.binomialSeries ℂ (1:ℚ) = 1 + X := by
        simpa using (binomialSeries_nat (R := ℚ) (A := ℂ) 1)
      rw [← E, ← binomialSeries_add]
      simp
    have E' := congrArg k E
    rwa [map_mul, map_pow, map_add, map_one, show k X = f from substAlgHom_X hsub] at E'

private lemma complete
    (cf : constantCoeff f = 1)
    (hf : ∀ h < N, v (coeff h f) ≤ exp (h*s))
    (hg : Slope v s g) (hfg : f ^ N * g = 1) :
    Slope v (s + 2 * (-log (v N)) / N) f := by
  let t : ℂ⟦X⟧ := trunc N f
  have ct (i : ℕ) : coeff i t = if i < N then coeff i f else 0 := by
    simp [t, coeff_trunc]
  have ct0 : constantCoeff t = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ct, ite_eq_left (NeZero.pos N),
      coeff_zero_eq_constantCoeff_apply, cf]
  have ht : Slope v s t := by
    intro h
    rw [ct]
    split
    · exact hf _ ‹_›
    · rw [map_zero]; positivity
  let u := t ^ N * g - 1
  have hu : Slope v s u := ((ht.pow hv N).mul hv hg).sub hv slope_one
  have Xu : X ^ N ∣ u := by
    unfold u
    rw [← hfg, ← sub_mul]
    apply dvd_mul_of_dvd_left
    apply dvd_trans _ (sub_dvd_pow_sub_pow t f N)
    exact X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, ct, ite_eq_left hi, sub_self]
  obtain ⟨b,hb,cb,hbu⟩ := binom_step hv hu Xu
  have eq : b * t = f := by
    have ec : constantCoeff (b*t) = 1 := by rw [map_mul, cb, ct0, one_mul]
    apply eq_of_pow (N := N) (ec.trans cf.symm) (by rw [ec]; exact one_ne_zero)
    calc
      (b * t)^N = (b ^ N * t ^ N) * (f ^ N * g) := by rw [mul_pow, hfg, mul_one]
      _ = f ^ N * (b ^ N * (1 + u)) := by unfold u; ring
      _ = f ^ N := by rw [hbu, mul_one]
  rw [← eq]
  apply hb.mul hv (ht.mono ?_)
  have := rebate (N := N) hv
  exact le_add_of_nonneg_right (by positivity)

/-! ## Prefix costs of small divisors -/

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)

include hζ

omit hv in
lemma abs_primitive (v : AbsoluteValue ℂ ℝ) : v ζ = 1 := by
  apply pow_left_strictMonoOn₀ (NeZero.ne N) |>.injOn (v.nonneg _) zero_le_one
  dsimp only
  rw [← map_pow, hζ.pow_eq_one, map_one, one_pow]

private noncomputable def cost (v : AbsoluteValue ℂ ℝ) (ζ : ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, -log (v (1 - ζ ^ (i+1)))

private lemma cost_mono : Monotone (cost v ζ) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold cost
  rw [Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  apply neg_nonneg.mpr
  apply Real.log_nonpos (v.nonneg _)
  rw [sub_eq_add_neg]
  exact (hv _ _).trans (by rw [map_one, v.map_neg, map_pow,
    abs_primitive hζ, one_pow, max_self])

omit hv [NeZero N] in
private lemma charge_pos {i : ℕ} (h : i + 1 < N) : 0 < v (1 - ζ ^ (i+1)) :=
  v.pos (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) h).symm)

private lemma cost_add (m n : ℕ) (h : m + n < N) :
    cost v ζ m + cost v ζ n ≤ cost v ζ (m+n) := by
  have e (a : ℕ) : cost v ζ (a+1) = cost v ζ a + -log (v (1 - ζ ^ (a+1))) :=
    Finset.sum_range_succ _ _
  induction m generalizing n with
  | zero => simp [cost]
  | succ m im =>
    induction n with
    | zero => simp [cost]
    | succ n ih =>
      have t : v (1 - ζ ^ ((m+1)+(n+1))) ≤
          max (v (1 - ζ ^ (m+1))) (v (1 - ζ ^ (n+1))) := by
        rw [pow_add, show 1 - ζ ^ (m+1)*ζ ^ (n+1) =
          (1 - ζ ^ (m+1)) + ζ ^ (m+1) * (1 - ζ ^ (n+1)) by ring]
        exact (hv _ _).trans (by rw [map_mul, map_pow, abs_primitive hζ, one_pow, one_mul])
      rcases le_max_iff.mp t with l|l
      · have hh : m+1+(n+1) = m+(n+1)+1 := by omega
        rw [hh] at l h ⊢
        rw [e m, e (m + (n+1)), add_right_comm]
        exact add_le_add (im (n+1) (by omega))
          (neg_le_neg (Real.log_le_log (charge_pos hζ h) l))
      · have hh : m+1+(n+1) = m+1+n+1 := by omega
        rw [hh] at l h ⊢
        rw [e n, e (m+1+n), ← add_assoc]
        exact add_le_add (ih (by omega))
          (neg_le_neg (Real.log_le_log (charge_pos hζ h) l))

omit hv in
private lemma cost_full : cost v ζ (N-1) = -log (v N) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  unfold cost
  rw [Nat.succ_sub_one, Finset.sum_neg_distrib, ← Real.log_prod, ← map_prod,
      hζ.prod_one_sub_pow_eq_order, Nat.cast_succ]
  intro i hi
  exact (charge_pos hζ (by rw [Finset.mem_range] at hi; omega)).ne'

private lemma cost_le (m : ℕ) (h : m < N) :
    cost v ζ m ≤ m * (2 * (-log (v N)) / N) := by
  have aux (i : ℕ) (hi : i * m < N) :
      i * cost v ζ m ≤ cost v ζ (i * m) := by
    induction i with
    | zero => simp [cost]
    | succ i ih =>
      rw [Nat.succ_mul] at hi ⊢
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left (ih (by omega)) _).trans (cost_add hv hζ _ _ hi)
  obtain rfl|hm := m.eq_zero_or_pos
  · simp [cost]
  let i := (N-1)/m
  have hi : i * m ≤ N-1 := Nat.div_mul_le_self ..
  have ipos : 0 < i := Nat.div_pos (by omega) hm
  have hb : i * cost v ζ m ≤ -log (v N) := by
    rw [← cost_full hζ]
    exact (aux i (by omega)).trans (cost_mono hv hζ hi)
  apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ) by positivity)
  apply hb.trans
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (le_div_iff₀ (by exact_mod_cast NeZero.pos N)).mpr
  calc
    _ ≤ (-log (v N)) * (m * (2 * i)) := by
      apply mul_le_mul_of_nonneg_left _ (rebate hv)
      have : N ≤ m * (i+1) := by
        have : N-1 < m * (i+1) := Nat.lt_mul_div_succ _ hm
        omega
      exact_mod_cast this.trans (Nat.mul_le_mul_left _ (by omega : i+1 ≤ 2*i))
    _ = _ := by ring

/-! ## Rotation control -/

private lemma rotation (cf : constantCoeff f = 1)
    (cg : constantCoeff g = 1) (E : rescale ζ f = g*f)
    (hg : Slope v s g) (h : ℕ) (hh : h < N) :
    v (coeff h f) ≤ exp (h * (s + 2 * (-log (v N)) / N)) := by
  suffices v (coeff h f) ≤ exp (h * s + cost v ζ h) by
    rw [mul_add]
    exact this.trans (Real.exp_le_exp.mpr (by gcongr; exact cost_le hv hζ h hh))
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, cf, cost]
    | succ h =>
      apply le_of_mul_le_mul_left _ (charge_pos (v := v) hζ hh)
      have e : (1 - ζ ^ (h+1)) * coeff (h+1) f = coeff (h+1) ((1-g)*f) := by
        rw [sub_mul 1 g, one_mul, map_sub, ← E, coeff_rescale]; ring
      have c : cost v ζ (h+1) = cost v ζ h + -log (v (1 - ζ ^ (h+1))) :=
        Finset.sum_range_succ _ _
      rw [← map_mul, e, c, ← add_assoc, Real.exp_add (_ + _),
          Real.exp_neg, Real.exp_log (charge_pos hζ hh),
          mul_left_comm, mul_inv_cancel₀ (charge_pos hζ hh).ne', mul_one, coeff_mul]
      apply sum_le hv
      rintro ⟨i,j⟩ hij
      change v (coeff i (1-g) * coeff j f) ≤ _
      have ij : i+j = h+1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      obtain rfl|hi := i.eq_zero_or_pos
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, cg, sub_self, zero_mul, map_zero]
        positivity
      rw [map_mul]
      apply (mul_le_mul ((slope_one.sub hv hg) i) (ih j (by omega) (by omega))
        (v.nonneg _) (Real.exp_pos _).le).trans
      rw [← Real.exp_add, ← add_assoc, ← add_mul, ← Nat.cast_add, ij, Real.exp_le_exp]
      exact add_le_add le_rfl (cost_mono hv hζ (by omega))

omit hv in
private lemma rescale_cyclicRadicalProduct (j : ZMod N → ℤ) :
    rescale ζ (cyclicRadicalProduct ζ j) = cyclicRadicalProduct ζ (cyclicDifference j) * cyclicRadicalProduct ζ j := by
  rw [← cyclicRadicalProduct_add, cyclicRadicalProduct,cyclicRadicalProduct, map_prod, ← Equiv.prod_comp (Equiv.addRight (1 : ZMod N))]
  refine Finset.prod_congr rfl fun b _ => ?_
  have modpow (k : ℕ) : ζ ^ (k % N) = ζ ^ k := by
    rw [hζ.eq_orderOf, pow_mod_orderOf]
  have e : ζ ^ (-b).val = ζ ^ (-(b+1)).val * ζ := by
    conv => lhs; rw [show -b = -(b+1)+1 by abel]
    rw [ZMod.val_add, modpow, pow_add, ZMod.val_one_eq_one_mod, modpow, pow_one]
  rw [rescale_rescale, neg_mul, e, Pi.add_apply, cyclicDifference, sub_add_cancel]
  rfl

private lemma coeff_cyclicRadicalProduct_integral {j : ZMod N → ℤ}
    (hj : ∀ b, (j b : ZMod N) = 0) :
    Slope v 0 (cyclicRadicalProduct ζ j) := by
  rw [cyclicRadicalProduct]
  apply Finset.prod_induction _ _ (fun _ _ => Slope.mul hv) slope_one
  intro b _
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hj b)
  intro i
  rw [coeff_rescale, binomialSeries_coeff, Rat.smul_def, mul_one,
      mul_zero, Real.exp_zero,
      map_mul, map_pow, v.map_neg, map_pow, abs_primitive hζ, one_pow, one_pow, one_mul]
  have e : (j b:ℚ)/N = (a:ℚ)/↑(1:ℕ) := by
    rw [ha, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N)]; simp
  rw [e]
  simpa using finite_choose (N := 1) hv a i

private lemma coeff_cyclicRadicalProduct_growth (j : ZMod N → ℤ) (d : ℕ)
    (hj : cyclicDifference^[d] (fun b => (j b : ZMod N)) = 0) :
    Slope v (4 * d * (-log (v N)) / N) (cyclicRadicalProduct ζ j) := by
  induction d generalizing j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
    exact coeff_cyclicRadicalProduct_integral hv hζ (fun b => congrFun hj b)
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hj
    have step := ih (cyclicDifference j) (by
      rw [show (fun b => ((cyclicDifference j b : ℤ) : ZMod N)) =
          cyclicDifference (fun b => (j b : ZMod N)) from funext fun _ => Int.cast_sub ..]
      exact hj)
    rw [Nat.cast_succ, show 4 * ((d:ℝ)+1) * (-log (v N)) / N =
      (4*d*(-log (v N))/N + 2*(-log (v N))/N) + 2*(-log (v N))/N by ring]
    apply complete hv (g := cyclicRadicalProduct ζ (N • -j)) (constantCoeff_cyclicRadicalProduct ζ j)
    · exact rotation hv hζ (constantCoeff_cyclicRadicalProduct ..) (constantCoeff_cyclicRadicalProduct ..) (rescale_cyclicRadicalProduct hζ j) step
    · have hb := rebate (N := N) hv
      apply (coeff_cyclicRadicalProduct_integral hv hζ ?_).mono (by positivity)
      intro b
      simp
    · rw [← cyclicRadicalProduct_nsmul, ← cyclicRadicalProduct_add, ← smul_add, add_neg_cancel, smul_zero, cyclicRadicalProduct_zero]

/-- Finite-place cost of the product radical. Use `d` = degree bound plus one. -/
lemma valuation_coeff_cyclicRadicalProduct_le (j : ZMod N → ℤ) (d : ℕ)
    (hj : cyclicDifference^[d] (fun b => (j b : ZMod N)) = 0) (h : ℕ) :
    v (coeff h (cyclicRadicalProduct ζ j)) ≤ exp (4 * d * h / N * (-log (v N))) := by
  convert coeff_cyclicRadicalProduct_growth hv hζ j d hj h using 2
  ring

end OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

end
