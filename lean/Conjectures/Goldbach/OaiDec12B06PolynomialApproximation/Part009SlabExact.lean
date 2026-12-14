import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Pi.Interval
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.Rify
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Jets.SlabPeak
section

/-! # An integer-valued peak polynomial

Ingredient in multivariate slab interpolation for P6. We construct a low-degree
integer-valued polynomial on the interval `[-D,D]` which
* kills `0 < |z| ≤ cD`, and
* is exponentially small for `|z| ≥ αD`,
with controlled size everywhere.

Degree is used only for vanishing high-order finite differences, so we work
directly with functions and bound their degrees in that sense.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Slab

open Real (exp)
open fwdDiff

section degree

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

def Degree (f : G → ℤ) (h : G) (d : ℝ) : Prop :=
  ∀ n : ℕ, d < n → Δ_[h]^[n] f = 0

namespace Degree

variable {f g : G → ℤ} {h : G} {d e : ℝ}

lemma mono (hf : Degree f h d) (hle : d ≤ e) : Degree f h e :=
  fun n hn => hf n (hle.trans_lt hn)

lemma comp (hf : Degree f h d) (p : H → G) (k : H) (hk : ∀ x, p (x+k) = p x + h) :
    Degree (fun x => f (p x)) k d := by
  have t : Function.Semiconj (fun m : G → ℤ => fun x => m (p x)) Δ_[h] Δ_[k] := by
    intro m
    ext x
    simp [fwdDiff, hk]
  intro n hn
  rw [← t.iterate_right, hf n hn]
  rfl

lemma shift (hf : Degree f h d) (z : G) :
    Degree (fun x => f (x + z)) h d :=
  hf.comp _ _ fun _ => add_right_comm ..

lemma diff (hf : Degree f h d) : Degree (Δ_[h] f) h (d-1) := by
  intro n hn
  rw [← Function.iterate_succ_apply]
  apply hf
  push_cast
  linarith

lemma zero (h : G) (d : ℝ) : Degree (0 : G → ℤ) h d := by
  intro n _
  rw [← fwdDiff_aux.coe_fwdDiffₗ_pow, map_zero]

lemma invariant (f : G → ℤ) (h : G) (hf : ∀ x, f (x+h) = f x) : Degree f h 0 := by
  have e : Δ_[h] f = 0 := by ext; simp [fwdDiff, hf]
  rintro (_|n) hn
  · simp at hn
  · rw [Function.iterate_succ_apply, e]
    exact zero h (-1) n (by linarith)

lemma smul (hf : Degree f h d) (a : ℤ) : Degree (a • f) h d := by
  intro n hn
  rw [fwdDiff_iter_const_smul, hf n hn, smul_zero]

lemma sum {ι : Type*} (s : Finset ι) (a : ι → G → ℤ)
    (ha : ∀ i ∈ s, Degree (a i) h d) : Degree (∑ i ∈ s, a i) h d := by
  intro n hn
  rw [fwdDiff_iter_finsetSum]
  exact Finset.sum_eq_zero fun i hi => ha i hi n hn

lemma mul (hf : Degree f h d) (hg : Degree g h e) : Degree (f * g) h (d+e) := by
  intro n
  induction n generalizing d e f g with
  | zero =>
    intro hn
    push_cast at hn
    have : d < 0 ∨ e < 0 := by contrapose! hn; linarith
    rw [Function.iterate_zero_apply]
    rcases this with hd|he
    · rw [show f = 0 from hf 0 (by simpa), zero_mul]
    · rw [show g = 0 from hg 0 (by simpa), mul_zero]
  | succ n ih =>
    intro hn
    have : Δ_[h] (f * g) = (fun x => f (x+h)) * Δ_[h] g + Δ_[h] f * g := by
      ext
      simp only [fwdDiff, Pi.add_apply, Pi.mul_apply]
      ring
    push_cast at hn
    rw [Function.iterate_succ_apply, this, fwdDiff_iter_add,
      ih (hf.shift h) hg.diff (by linarith), ih hf.diff hg (by linarith), add_zero]

end Degree

end degree

private def bump (a : ℤ) (k : ℕ) (z : ℤ) : ℤ :=
  Ring.choose (z+a) k * Ring.choose (-(z + -a)) k

private lemma degree_bump (a : ℤ) (k : ℕ) : Degree (bump a k) 1 (2*k) := by
  have h (k : ℕ) : Degree (fun z : ℤ => Ring.choose z k) 1 k := by
    induction k with
    | zero =>
      simp only [Ring.choose_zero_right, Nat.cast_zero]
      exact Degree.invariant _ _ fun _ => rfl
    | succ k ih =>
      rintro (_|n) hn
      · simp at hn; linarith
      · have e : Δ_[1] (fun z : ℤ => Ring.choose z (k+1)) =
            fun z => Ring.choose z k := by
          ext z
          simp [fwdDiff, Ring.choose_succ_succ]
        rw [Function.iterate_succ_apply, e]
        exact ih n (by simpa using hn)
  rw [two_mul]
  refine ((h k).shift a).mul ?_
  simp_rw [Ring.choose_neg, sub_eq_add_neg, add_assoc]
  exact ((h k).shift _).smul _

private lemma nat_choose_bound (n k : ℕ) {t : ℝ} (ht : 0 < t) :
    (n.choose k : ℝ) ≤ exp (t * n + (1/t) * k) := by
  by_cases h : n < k
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
    positivity
  have b : t ^ k * (n.choose k : ℝ) ≤ (t+1)^n := by
    rw [add_pow]
    simpa using Finset.single_le_sum (f := fun i => t ^ i * 1^(n-i) * (n.choose i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (show k < n+1 by omega))
  calc
    _ = (t ^ k * (n.choose k : ℝ)) * (1/t)^k := by rw [div_pow, one_pow]; field_simp
    _ ≤ (exp t)^n * (exp (1/t))^k := by
      gcongr
      · exact b.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
      · linarith [Real.add_one_le_exp (1/t)]
    _ = _ := by rw [Real.exp_add, mul_comm t, mul_comm (1/t), Real.exp_nat_mul, Real.exp_nat_mul]

private lemma choose_norm_of_nonneg (z : ℤ) (k : ℕ) (hz : 0 ≤ z) :
    ‖Ring.choose z k‖ = z.toNat.choose k := by
  nth_rw 1 [← Int.toNat_of_nonneg hz]
  rw [Ring.choose_natCast]
  simp

private lemma choose_bound (z : ℤ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖Ring.choose z k‖ ≤ exp (t * (‖z‖+k) + (1/t) * k) := by
  by_cases hz : 0 ≤ z
  · rw [choose_norm_of_nonneg z k hz]
    refine (nat_choose_bound _ _ ht).trans ?_
    gcongr
    have e := Int.toNat_of_nonneg hz
    rify at e
    rw [e, Int.norm_eq_abs]
    exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  · have hu (u : ℤˣ) (x : ℤ) : ‖u • x‖ = ‖x‖ := by
      rcases Int.units_eq_one_or u with rfl|rfl <;> simp
    nth_rw 1 [← neg_neg z]
    have hz' : 0 ≤ -z + k - 1 := by omega
    rw [Ring.choose_neg, hu, choose_norm_of_nonneg _ _ hz']
    refine (nat_choose_bound _ _ ht).trans ?_
    gcongr
    have e := Int.toNat_of_nonneg hz'
    rify at e
    rw [e, Int.norm_eq_abs]
    linarith [neg_le_abs (z : ℝ)]

private lemma bump_bound (a : ℤ) (k : ℕ) (z : ℤ) {D t : ℝ} (ht : 0 < t)
    (ha : ‖a‖ ≤ 4*D) (hk : (k : ℝ) ≤ D) (hz : ‖z‖ ≤ D) :
    ‖bump a k z‖ ≤ exp (12*t*D + 2*(1/t)*k) := by
  unfold bump
  rw [norm_mul]
  refine (mul_le_mul (choose_bound _ _ ht) (choose_bound _ _ ht)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, norm_neg]
  have hc : (‖z+a‖+k) + (‖z + -a‖+k) ≤ 12*D := by
    linarith [norm_add_le z a, norm_add_le z (-a), norm_neg a]
  linarith only [mul_le_mul_of_nonneg_left hc ht.le]

private lemma desc_prod (z : ℤ) (k : ℕ) (hz : (k : ℤ) ≤ z) :
    (k.factorial : ℝ) * ‖Ring.choose z k‖ =
      ∏ i ∈ Finset.range k, ((z : ℝ) - i) := by
  rw [choose_norm_of_nonneg z k (by omega), ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (by omega)]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by omega)

private lemma bump_decay {a z : ℤ} {k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hle : ‖z‖ + k ≤ (a : ℝ)) (hz : s*a ≤ ‖z‖) :
    ‖bump a k z‖ ≤ ‖bump a k 0‖ * exp (k * (-(s^2))) := by
  rw [Int.norm_eq_abs] at hle hz
  have ha : (k : ℤ) ≤ a := by rify; linarith [abs_nonneg (z : ℝ)]
  have hp : (k : ℤ) ≤ z+a := by rify; linarith [neg_le_abs (z : ℝ)]
  have hm : (k : ℤ) ≤ -(z + -a) := by rify; linarith [le_abs_self (z : ℝ)]
  have hf : (0 : ℝ) < k.factorial := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hf hf)
  simp only [bump, norm_mul, zero_add, neg_neg]
  rw [← mul_assoc _ _ (exp _)]
  rw [mul_mul_mul_comm (k.factorial : ℝ), desc_prod _ k hp, desc_prod _ k hm]
  rw [mul_mul_mul_comm (k.factorial : ℝ), desc_prod _ k ha]
  rw [Real.exp_nat_mul, show exp (-(s^2)) ^ k =
    ∏ _i ∈ Finset.range k, exp (-(s^2)) by simp]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show (i : ℤ) ≤ z+a by omega)))
      (sub_nonneg.mpr (by exact_mod_cast (show (i : ℤ) ≤ -(z + -a) by omega)))
  · intro i hi
    rw [Finset.mem_range] at hi
    have ia : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (i : ℤ) ≤ a by omega)
    have le : (s*(a-i))^2 ≤ |(z : ℝ)|^2 := by
      apply pow_le_pow_left₀ (mul_nonneg hs (sub_nonneg.mpr ia))
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hs).trans hz
    rw [sq_abs] at le
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (mul_self_nonneg _))
    linarith only [le]

private lemma bump_kill (k : ℕ) (z : ℤ) (hz : ‖z‖ ≤ k) (hne : z ≠ 0) :
    bump k k z = 0 := by
  have hz' : -(k : ℤ) ≤ z ∧ z ≤ k := by
    rw [← abs_le]
    rw [Int.norm_eq_abs] at hz
    exact_mod_cast hz
  have zero (a : ℤ) (ha : 0 ≤ a) (hl : a < k) : Ring.choose a k = 0 := by
    rw [← Int.toNat_of_nonneg ha, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  unfold bump
  rcases lt_or_gt_of_ne hne with h|h
  · exact mul_eq_zero_of_left (zero _ (by omega) (by omega)) _
  · exact mul_eq_zero_of_right _ (zero _ (by omega) (by omega))

private lemma bump_at_zero (a k : ℕ) :
    bump a k 0 = (a.choose k : ℤ)^2 := by
  simp [bump, Ring.choose_natCast, sq]

theorem peak {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ e > (0 : ℝ), ∃ B : ℝ, ∀ D : ℝ, B ≤ D →
      ∃ f : ℤ → ℤ, f 0 ≠ 0 ∧ Degree f 1 (δ*D) ∧
        (∀ z, ‖z‖ ≤ D → ‖f z‖ ≤ exp (28*D)) ∧
        (∀ z, ‖z‖ ≤ c*D → z ≠ 0 → f z = 0) ∧
        (∀ z, ‖z‖ ≤ D → α*D ≤ ‖z‖ → ‖f z‖ ≤ ‖f 0‖ * exp (-e*D)) := by
  let s := α/4
  have hs : 0 < s := by positivity
  let e := s^2 * δ / 32
  have he : 0 < e := by positivity
  let t := e/24
  have ht : 0 < t := by positivity
  let c := min (δ/8) (e*t/4)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, e, he, max 1 (16/δ), ?_⟩
  intro D hD
  obtain ⟨hD1, hDδ⟩ := max_le_iff.mp hD
  have hD0 : 0 < D := by linarith only [hD1]
  rw [div_le_iff₀ hδ] at hDδ
  let a := ⌈2*D⌉₊
  have ha₁ : 2*D ≤ (a : ℝ) := Nat.le_ceil _
  have ha₂ : (a : ℝ) ≤ 4*D := by
    calc (a : ℝ) ≤ 2*D+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _ := by linarith only [hD1]
  let k := ⌈δ*D/16⌉₊
  have hk₁ : δ*D/16 ≤ (k : ℝ) := Nat.le_ceil _
  have hk₂ : (k : ℝ) ≤ δ/8*D := by
    calc (k : ℝ) ≤ δ*D/16+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _ := by linarith only [hDδ]
  let j := ⌊c*D⌋₊
  have hj₁ : (j : ℝ) ≤ c*D := Nat.floor_le (by positivity)
  have hj₂ : (j : ℝ) ≤ δ/8*D := hj₁.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)
  have hdD : δ/8*D ≤ D := mul_le_of_le_one_left hD0.le (by linarith only [hδ1])
  have hk := hk₂.trans hdD
  have hj := hj₂.trans hdD
  have ha' : ‖(a : ℤ)‖ ≤ 4*D := by simpa using ha₂
  have hj' : ‖(j : ℤ)‖ ≤ 4*D := by simp; linarith only [hj, hD0]
  have hj0 : bump j j 0 = 1 := by simp [bump_at_zero]
  refine ⟨bump a k * bump j j, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Pi.mul_apply, hj0, mul_one, bump_at_zero]
    exact pow_ne_zero _ (by exact_mod_cast (Nat.choose_pos (show k ≤ a by rify; linarith only [hk, ha₁, hD0])).ne')
  · exact ((degree_bump _ _).mul (degree_bump _ _)).mono (by linarith only [hk₂, hj₂, hDδ])
  · intro z hz
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_mul (bump_bound _ _ _ zero_lt_one ha' hk hz)
      (bump_bound _ _ _ zero_lt_one hj' hj hz) (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hk, hj]
  · intro z hz hne
    have hz' : ‖z‖ ≤ j := by
      have : z.natAbs ≤ j := Nat.le_floor (by simpa [Int.norm_eq_abs] using hz)
      simpa [Int.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr this
    rw [Pi.mul_apply, bump_kill j z hz' hne, mul_zero]
  · intro z hz hzα
    have hzs : s * ((a : ℤ) : ℝ) ≤ ‖z‖ := by
      push_cast
      calc
        _ ≤ s * (4*D) := by gcongr
        _ = α*D := by dsimp [s]; ring
        _ ≤ _ := hzα
    rw [Pi.mul_apply, Pi.mul_apply, hj0, mul_one, norm_mul]
    refine (mul_le_mul (bump_decay hs.le (by push_cast; linarith only [hz, hk, ha₁]) hzs)
      (bump_bound _ _ _ ht hj' hj hz) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have kj : (j : ℝ) ≤ e*t/4*D :=
      hj₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
    have jcost : 2*(1/t)*j ≤ e*D/2 := by
      rw [show 2*(1/t)*j = (2*j)/t by ring, div_le_iff₀ ht]
      linarith only [kj]
    dsimp [t,e] at jcost ⊢
    linarith only [jcost, mul_le_mul_of_nonneg_right hk₁ (sq_nonneg s)]

end OAI.NumberTheory.Transcendence.CurvePeriods.Slab

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Jets.SlabExact
section

/-! # Exactification on a slab

An approximate peak detector gives exact interpolation by diagonal dominance,
but we need an integer-valued exact detector of controlled size. Instead
of interpolating on the whole slab, use translates and Siegel's lemma to
annihilate a shell. At two lexicographic extremes in the core where the resulting
function doesn't vanish, multiply its translates to get the required detector.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Slab

open Real (exp)

variable {m : ℕ}

def level (D : Fin m → ℝ) (z : Fin m → ℤ) : ℝ :=
  ∑ i, (z i : ℝ) / D i

def InBox (D : Fin m → ℝ) (r : ℝ) (z : Fin m → ℤ) : Prop :=
  ∀ i, ‖z i‖ ≤ r * D i

def slab (D : Fin m → ℝ) (c r : ℝ) : Finset (Fin m → ℤ) :=
  let b : Fin m → ℤ := fun i => ⌊r * D i⌋
  (Finset.Icc (-b) b).filter (fun z => |level D z| ≤ r*c)

variable {D : Fin m → ℝ} {c r s : ℝ} {x y : Fin m → ℤ}

lemma mem_slab : x ∈ slab D c r ↔ InBox D r x ∧ |level D x| ≤ r*c := by
  unfold slab
  rw [Finset.mem_filter, Finset.mem_Icc]
  apply and_congr_left'
  rw [Pi.le_def, Pi.le_def, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [Pi.neg_apply, ← abs_le, Int.le_floor, Int.cast_abs, Int.norm_eq_abs]

lemma InBox.add (hx : InBox D r x) (hy : InBox D s y) :
    InBox D (r+s) (x+y) := by
  intro i
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx i) (hy i))

lemma add_slab (hx : x ∈ slab D c r) (hy : y ∈ slab D c s) :
    x + y ∈ slab D c (r+s) := by
  rw [mem_slab] at hx hy ⊢
  refine ⟨hx.1.add hy.1, ?_⟩
  have : level D (x+y) = level D x + level D y := by
    simp [level, add_div, Finset.sum_add_distrib]
  rw [this, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx.2 hy.2)

lemma neg_slab (hx : x ∈ slab D c r) : -x ∈ slab D c r := by
  simpa [mem_slab, InBox, level, neg_div] using hx

lemma zero_slab (hD : ∀ i, 0 < D i) (hc : 0 < c) (hr : 0 < r) :
    (0 : Fin m → ℤ) ∈ slab D c r := by
  rw [mem_slab]
  constructor
  · intro i; simpa using (mul_pos hr (hD i)).le
  · simpa [level] using (mul_pos hr hc).le

lemma slab_card_ratio (D : Fin m → ℝ) (c : ℝ) :
    (slab D c 2).card ≤ 4^m * (slab D c 1).card := by
  let f : (Fin m → ℤ) → Fin m → Fin 4 :=
    fun x i => ⟨(x i % 4).toNat, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _z : Fin m → Fin 4, (slab D c 1).card := ?_
    _ = _ := by simp
  refine Finset.sum_le_sum fun z _ => ?_
  let S := (slab D c 2).filter (fun x => f x = z)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hp | ⟨y, hy⟩
  · simp [hp]
  obtain ⟨hy', fy⟩ := Finset.mem_filter.mp hy
  let g (x : Fin m → ℤ) (i) := (x i - y i) / 4
  have eq (x) (hx : x ∈ S) (i) : (x + -y) i = 4 * g x i := by
    have := congrArg Fin.val (congrFun ((Finset.mem_filter.mp hx).2.trans fy.symm) i)
    simp only [f] at this
    simp only [Pi.add_apply, Pi.neg_apply, g]
    omega
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    have H := mem_slab.mp (add_slab (Finset.mem_filter.mp hx).1 (neg_slab hy'))
    apply mem_slab.mpr
    constructor
    · intro i
      have h := H.1 i
      rw [eq x hx, norm_mul] at h
      norm_num [Int.norm_eq_abs] at h ⊢
      linarith only [h]
    · have e : level D (x + -y) = 4 * level D (g x) := by
        unfold level
        simp_rw [eq x hx, Int.cast_mul, Int.cast_ofNat, mul_div_assoc, Finset.mul_sum]
      have h := H.2
      rw [e, abs_mul] at h
      norm_num at h
      linarith only [h]
  · intro x hx x' hx' he
    ext i
    have h := eq x hx i
    rw [he, ← eq x' hx'] at h
    exact add_right_cancel h

lemma slab_card_le (hD : ∀ i, 0 < D i) (c : ℝ)
    {T : ℝ} (hT : ∀ i, D i ≤ T) :
    ((slab D c 2).card : ℝ) ≤ (4*T+1)^m := by
  unfold slab
  refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans ?_
  rw [Pi.card_Icc, Nat.cast_prod]
  rw [show (4*T+1)^m = ∏ _i : Fin m, (4*T+1) by simp]
  apply Finset.prod_le_prod₀ (by intros; positivity)
  intro i _
  rw [Pi.neg_apply]
  let b := ⌊2 * D i⌋
  have h : 0 ≤ b := Int.floor_nonneg.mpr (mul_pos (by norm_num) (hD i)).le
  have e := Int.card_Icc_of_le (-b) b (by omega)
  rify at e
  change ((Finset.Icc (-b) b).card : ℝ) ≤ _
  have : (b : ℝ) ≤ 2 * D i := Int.floor_le _
  linarith [hT i]

section siegel

local instance fieldbpi119p0 : OAI.piProjectionType (@Matrix.seminormedAddCommGroup) := @Matrix.seminormedAddCommGroup

private lemma short_kernel {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℤ)
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hlt : Fintype.card I < Fintype.card J)
    (hratio : (Fintype.card I : ℝ) ≤ R * (Fintype.card J - Fintype.card I : ℝ))
    (hsize : (Fintype.card J : ℝ) ≤ exp H)
    (hA : ∀ i j, ‖A i j‖ ≤ exp H) :
    ∃ t : J → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧ ∀ j, ‖t j‖ ≤ exp (2*H*R) := by
  by_cases hI : 0 < Fintype.card I
  · obtain ⟨t, hne, ht, hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hI
    refine ⟨t, hne, ht, (pi_norm_le_iff_of_nonneg (by positivity)).mp (hb.trans ?_)⟩
    have ha : max 1 ‖A‖ ≤ exp H :=
      max_le (Real.one_le_exp hH) ((Matrix.norm_le_iff (by positivity)).mpr hA)
    have d : 0 < (Fintype.card J - Fintype.card I : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hlt)
    rw [Real.exp_mul, two_mul, Real.exp_add]
    refine (Real.rpow_le_rpow (by positivity) (mul_le_mul hsize ha
      (by positivity) (by positivity)) (div_nonneg (by positivity) d.le)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hH) (Real.one_le_exp hH)) ((div_le_iff₀ d).mpr hratio)
  · have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    exact ⟨1, one_ne_zero, Subsingleton.elim .., by simp [Real.one_le_exp_iff]; positivity⟩

end siegel

private lemma diagonal {I : Type} [Fintype I] {t : I → ℤ} (ht : t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hcard : (Fintype.card I : ℝ) * ε < 1)
    (a : I → I → ℤ) (ha : ∀ i, a i i ≠ 0)
    (hoff : ∀ i j, i ≠ j → ‖a i j‖ ≤ ε * ‖a i i‖) :
    ∃ i, ∑ j, a i j * t j ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.mp ht
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image Finset.univ (fun j => ‖t j‖)
    ⟨z, Finset.mem_univ _⟩
  have hj : 0 < ‖t i‖ := (norm_pos_iff.mpr hz).trans_le (hm z (Finset.mem_univ _))
  refine ⟨i, fun hh => ?_⟩
  rw [← Finset.sum_erase_add _ _ hi, add_eq_zero_iff_neg_eq] at hh
  have h := calc
    ‖a i i * t i‖ = ‖∑ j ∈ Finset.univ.erase i, a i j * t j‖ := by rw [← hh, norm_neg]
    _ ≤ ∑ _j ∈ Finset.univ.erase i, ε * ‖a i i‖ * ‖t i‖ := by
      apply norm_sum_le_of_le
      intro j hj'
      obtain ⟨hne, hj''⟩ := Finset.mem_erase.mp hj'
      rw [norm_mul]
      exact mul_le_mul (hoff i j hne.symm) (hm j hj'') (by positivity) (by positivity)
    _ ≤ ∑ _j : I, ε * ‖a i i‖ * ‖t i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
        (by intros; positivity)
    _ < ‖a i i * t i‖ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul,
        ← mul_assoc, ← mul_assoc, mul_assoc _ ‖a i i‖]
      exact mul_lt_of_lt_one_left (mul_pos (norm_pos_iff.mpr (ha i)) hj) hcard
  exact lt_irrefl _ h

def Detects (D : Fin m → ℝ) (c δ M : ℝ) (f : (Fin m → ℤ) → ℤ) : Prop :=
  f 0 ≠ 0 ∧
    (∀ i, Degree f (Pi.single i 1) (δ * D i)) ∧
    (∀ x, InBox D 1 x → ‖f x‖ ≤ exp M) ∧
    ∀ x ∈ slab D c 1, x ≠ 0 → f x = 0

private lemma finish {δ M : ℝ} {f : (Fin m → ℤ) → ℤ}
    (hne : ∃ x ∈ slab D c 2, f x ≠ 0)
    (hcore : ∀ x ∈ slab D c 2, f x ≠ 0 → x ∈ slab D c 1)
    (hdeg : ∀ i, Degree f (Pi.single i 1) (δ/2 * D i))
    (hb : ∀ x, InBox D 2 x → ‖f x‖ ≤ exp M) :
    ∃ g, Detects D c δ (M+M) g := by
  let support := (slab D c 2).filter (fun x => f x ≠ 0)
  have hs : support.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, Finset.mem_filter.mpr hx⟩
  obtain ⟨u, hu, hu'⟩ := Finset.exists_min_image support toLex hs
  obtain ⟨v, hv, hv'⟩ := Finset.exists_max_image support toLex hs
  obtain ⟨hu, hfu⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hfv⟩ := Finset.mem_filter.mp hv
  have hu1 := hcore u hu hfu
  have hv1 := hcore v hv hfv
  refine ⟨fun x => f (x+u) * f (x+v), ?_, ?_, ?_, ?_⟩
  · simpa using mul_ne_zero hfu hfv
  · intro i
    rw [show δ * D i = δ/2 * D i + δ/2 * D i by ring]
    exact ((hdeg i).shift u).mul ((hdeg i).shift v)
  · intro x hx
    rw [norm_mul, Real.exp_add]
    exact mul_le_mul (hb _ (by simpa only [one_add_one_eq_two] using hx.add (mem_slab.mp hu1).1))
      (hb _ (by simpa only [one_add_one_eq_two] using hx.add (mem_slab.mp hv1).1))
      (by positivity) (by positivity)
  · intro x hx hx0
    rw [mul_eq_zero]
    by_contra! h
    have h₁ := hu' (x+u) (Finset.mem_filter.mpr ⟨by simpa only [one_add_one_eq_two] using add_slab hx hu1, h.1⟩)
    have h₂ := hv' (x+v) (Finset.mem_filter.mpr ⟨by simpa only [one_add_one_eq_two] using add_slab hx hv1, h.2⟩)
    rw [toLex_add, le_add_iff_nonneg_left] at h₁
    rw [toLex_add, add_le_iff_nonpos_left] at h₂
    exact hx0 (toLex.injective (h₂.antisymm h₁))

theorem exactify {δ H ε : ℝ} {p : (Fin m → ℤ) → ℤ}
    (hD : ∀ i, 0 < D i) (hc : 0 < c) (hH : 0 ≤ H) (hε : 0 < ε)
    (hsize : ((slab D c 2).card : ℝ) ≤ exp H)
    (hsmall : ((slab D c 2).card : ℝ) * ε < 1)
    (hne : p 0 ≠ 0)
    (hdeg : ∀ i, Degree p (Pi.single i 1) (δ/2 * D i))
    (hb : ∀ x, InBox D 4 x → ‖p x‖ ≤ exp H)
    (hoff : ∀ x ∈ slab D c 4, x ≠ 0 → ‖p x‖ ≤ ε * ‖p 0‖) :
    ∃ f, Detects D c δ ((4+4*4^m)*H) f := by
  let S := slab D c 2
  let T := slab D c 1
  have ht0 : 0 ∈ T := zero_slab hD hc (by norm_num)
  have hst : T ⊆ S := by
    intro x hx
    simpa only [add_zero, one_add_one_eq_two] using add_slab hx ht0
  let U := S \ T
  have card : Fintype.card U + T.card = Fintype.card S := by
    simp only [U, Fintype.card_coe]
    rw [Finset.card_sdiff_of_subset hst, Nat.sub_add_cancel (Finset.card_le_card hst)]
  have lt : Fintype.card U < Fintype.card S := by
    have : 0 < T.card := Finset.card_pos.mpr ⟨_, ht0⟩
    omega
  have ratio : (Fintype.card U : ℝ) ≤ 4^m * (Fintype.card S - Fintype.card U : ℝ) := by
    have e : (Fintype.card S - Fintype.card U : ℝ) = T.card := by
      rify at card
      linarith only [card]
    rw [e]
    exact_mod_cast lt.le.trans (by rw [Fintype.card_coe]; exact slab_card_ratio D c)
  have size : (Fintype.card S : ℝ) ≤ exp H := by rwa [Fintype.card_coe]
  let shift (y : S) (x : Fin m → ℤ) := p (x + -y.val)
  have sub {x y} (hx : x ∈ S) (hy : y ∈ S) : x + -y ∈ slab D c 4 := by
    simpa only [show (2 : ℝ)+2=4 by norm_num] using add_slab hx (neg_slab hy)
  obtain ⟨t, ht, ht0', htb⟩ := short_kernel
    (Matrix.of fun x : U => fun y : S => shift y x.val)
    hH (by positivity) lt ratio size
    (fun x y => hb _ (mem_slab.mp (sub (Finset.mem_sdiff.mp x.property).1 y.property)).1)
  let f := ∑ y : S, t y • shift y
  have hf (x) : f x = ∑ y : S, shift y x * t y := by
    simp [f, mul_comm]
  rw [show (4+4*4^m)*H = (2*H+2*H*4^m) + (2*H+2*H*4^m) by ring]
  apply finish (f := f)
  · obtain ⟨i, hi⟩ := diagonal ht hε (by rwa [Fintype.card_coe]) (fun i j => shift j i.val)
      (by intro i; simpa [shift]) (by
        intro i j hij
        have ne : i.val + -j.val ≠ 0 := fun e =>
          hij (Subtype.ext (sub_eq_zero.mp e))
        simpa [shift] using hoff _ (sub i.property j.property) ne)
    exact ⟨i.val, i.property, by rwa [hf]⟩
  · intro x hx hn
    by_contra h
    rw [hf] at hn
    exact hn (congrFun ht0' ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩)
  · intro i
    exact Degree.sum _ _ fun y _ => ((hdeg i).shift _).smul _
  · intro x hx
    rw [hf]
    calc
      _ ≤ ∑ _y : S, exp H * exp (2*H*4^m) := by
        apply norm_sum_le_of_le
        intro y _
        have hy := (mem_slab.mp (neg_slab y.property)).1
        rw [norm_mul]
        exact mul_le_mul (hb _ (by
          simpa only [show (2 : ℝ)+2=4 by norm_num] using hx.add hy))
          (htb _) (by positivity) (by positivity)
      _ ≤ exp H * (exp H * exp (2*H*4^m)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## Induction on dimension -/

lemma Detects.mono {δ δ' M M' : ℝ} {f : (Fin m → ℤ) → ℤ}
    (hf : Detects D c δ M f) (hD : ∀ i, 0 < D i)
    (hδ : δ ≤ δ') (hM : M ≤ M') : Detects D c δ' M' f :=
  ⟨hf.1, fun i => (hf.2.1 i).mono (mul_le_mul_of_nonneg_right hδ (hD i).le),
    fun x hx => (hf.2.2.1 x hx).trans (Real.exp_le_exp.mpr hM), hf.2.2.2⟩

private lemma combine {δ e β γ : ℝ} (he : 0 < e)
    (hβ : 0 < β) (hγ : 0 < γ) (D : Fin (m+1) → ℝ)
    (hD : ∀ i, 0 < D i) (hmax : ∀ i, D i ≤ D 0)
    (hcard : (4*D 0+1)^(m+1) < exp (e * D 0))
    {q : (Fin m → ℤ) → ℤ}
    (hq : Detects (fun i => 4 * D i.succ) β (δ/8) (e * D 0) q)
    {p : ℤ → ℤ}
    (hp0 : p 0 ≠ 0) (hpdeg : Degree p 1 (δ/8 * (4*D 0)))
    (hpb : ∀ z, ‖z‖ ≤ 4*D 0 → ‖p z‖ ≤ exp (28*(4*D 0)))
    (hpkill : ∀ z, ‖z‖ ≤ γ*(4*D 0) → z ≠ 0 → p z = 0)
    (hpdecay : ∀ z, ‖z‖ ≤ 4*D 0 → β/2 * (4*D 0) ≤ ‖z‖ →
      ‖p z‖ ≤ ‖p 0‖ * exp (-e*(4*D 0))) :
    ∃ f, Detects D (min γ (β/2)) δ ((4+4*4^(m+1)) * ((112+e)*D 0)) f := by
  let tail (x : Fin (m+1) → ℤ) (i : Fin m) := x i.succ
  let c := min γ (β/2)
  have hc : 0 < c := by positivity
  have hD0 := hD 0
  have htb (x) (hx : InBox D 4 x) :
      InBox (fun i => 4 * D i.succ) 1 (tail x) := by
    intro i
    simpa using hx i.succ
  have hsmall := (slab_card_le hD c hmax).trans_lt hcard
  refine exactify (p := fun x => p (x 0) * q (tail x)) (ε := exp (-(e * D 0)))
    hD hc (by positivity) (by positivity)
    (hsmall.le.trans (Real.exp_le_exp.mpr (by linarith only [hD0])))
    ?_ (mul_ne_zero hp0 hq.1) ?_ ?_ ?_
  · rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (by positivity)]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show δ/2 * D 0 = δ/8 * (4 * D 0) + 0 by ring]
      refine (hpdeg.comp (fun x : Fin (m+1) → ℤ => x 0) (Pi.single 0 1) (by simp)).mul
        (Degree.invariant _ _ ?_)
      intro x
      congr 1
      ext i
      simp [tail]
    · rw [show δ/2 * D j.succ = 0 + δ/8 * (4 * D j.succ) by ring]
      refine (Degree.invariant _ _ ?_).mul ((hq.2.1 j).comp tail _ ?_)
      · intro x
        simp
      · intro x
        ext i
        simp [tail, Pi.single_apply]
  · intro x hx
    rw [norm_mul]
    refine (mul_le_mul (hpb _ (hx 0)) (hq.2.2.1 _ (htb x hx))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  · intro x hx hx0
    obtain ⟨hxbox, hxl⟩ := mem_slab.mp hx
    rw [norm_mul, Pi.zero_apply, show tail 0 = 0 from rfl, norm_mul]
    by_cases hfar : β/2 * (4*D 0) ≤ ‖x 0‖
    · refine (mul_le_mul (hpdecay _ (hxbox 0) hfar) (hq.2.2.1 _ (htb x hxbox))
        (by positivity) (by positivity)).trans ?_
      rw [mul_assoc, ← Real.exp_add, mul_comm ‖p 0‖]
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        linarith only [mul_pos he hD0]
      · apply le_mul_of_one_le_right (norm_nonneg _)
        rw [Int.norm_eq_abs]
        exact_mod_cast (show (1 : ℤ) ≤ |q 0| by have := abs_pos.mpr hq.1; omega)
      · positivity
      · positivity
    · have leq : level D x = (x 0 : ℝ) / D 0 +
          4 * level (fun i => 4 * D i.succ) (tail x) := by
        unfold level tail
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [leq] at hxl
      by_cases ht0 : tail x = 0
      · have hx00 : x 0 ≠ 0 := by
          intro he'
          apply hx0
          ext i
          exact Fin.cases he' (fun j => congrFun ht0 j) i
        have hz : ‖x 0‖ ≤ γ * (4*D 0) := by
          rw [ht0, show level _ 0 = 0 by simp [level], mul_zero, add_zero,
            abs_div, abs_of_pos hD0, div_le_iff₀ hD0] at hxl
          rw [Int.norm_eq_abs]
          exact hxl.trans (by
            rw [← mul_assoc γ, mul_comm γ]
            gcongr
            exact min_le_left ..)
        rw [hpkill _ hz hx00, norm_zero, zero_mul]
        positivity
      · have zle : |(x 0 : ℝ) / D 0| ≤ β/2*4 := by
          rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0, mul_assoc, ← Int.norm_eq_abs]
          exact (lt_of_not_ge hfar).le
        rw [abs_le] at zle hxl
        have hmem : tail x ∈ slab (fun i => 4 * D i.succ) β 1 := by
          refine mem_slab.mpr ⟨htb x hxbox, abs_le.mpr ?_⟩
          have : c ≤ β/2 := min_le_right _ _
          constructor <;> linarith only [this, hxl, zle]
        rw [hq.2.2.2 _ hmem ht0, norm_zero, mul_zero]
        positivity

open Filter in
lemma eventually_poly_lt_exp (m : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, (4*x+1)^m < exp (e*x) := by
  have t : Tendsto (fun x => (5*x)^m * exp (-(e*x))) atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop he)).const_mul ((5/e)^m)
    rw [mul_zero] at h
    refine h.congr (fun x => ?_)
    change (5/e)^m * ((e*x)^m * _) = _
    rw [← mul_assoc, ← mul_pow, ← mul_assoc (5/e), div_mul_cancel₀ _ he.ne']
    rfl
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with x hx hx1
  change (5*x)^m * _ < 1 at hx
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (by positivity)] at hx
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by linarith) (by linarith) _) hx

/-- Exact integer-valued peak on a thin slab, for widely separated lengths. -/
theorem detector (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ (D : Fin m → ℝ) (T : ℝ), 0 ≤ T → (∀ i, B ≤ D i) →
        (∀ i j, i < j → B * D j ≤ D i) → (∀ i, D i ≤ T) →
        ∃ f, Detects D c δ (C*T) f := by
  induction m generalizing δ with
  | zero =>
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, ?_⟩
    intro D T hT _ _ _
    exact ⟨fun _ => 1, one_ne_zero, fun i => Fin.elim0 i,
      fun _ _ => by simpa using Real.one_le_exp hT,
      fun x _ hx => (hx (Subsingleton.elim ..)).elim⟩
  | succ m ih =>
    have hδ' : 0 < δ/8 := by positivity
    have hδ1' : δ/8 ≤ 1 := by linarith
    obtain ⟨β, hβ, C, hC, B, hB, ih⟩ := ih hδ' hδ1'
    obtain ⟨γ, hγ, e, he, B₁, hpeak⟩ := peak (half_pos hβ) hδ' hδ1'
    obtain ⟨B₂, hcard⟩ := Filter.eventually_atTop.1 (eventually_poly_lt_exp (m+1) he)
    let L := max (max B B₁) (max B₂ (4*C/e))
    have hLB : B ≤ L := le_max_of_le_left (le_max_left ..)
    have hLB₁ : B₁ ≤ L := le_max_of_le_left (le_max_right ..)
    have hLB₂ : B₂ ≤ L := le_max_of_le_right (le_max_left ..)
    have hLC : 4*C/e ≤ L := le_max_of_le_right (le_max_right ..)
    have hL := hB.trans hLB
    refine ⟨min γ (β/2), by positivity,
      (4+4*4^(m+1))*(112+e), by positivity, L, hL, ?_⟩
    intro D T _ hD hr hDT
    have hp (i) : 0 < D i := zero_lt_one.trans_le (hL.trans (hD i))
    have hp₀ := hp 0
    have hmax (i) : D i ≤ D 0 := by
      rcases (Fin.zero_le i).eq_or_lt with h|h
      · rw [← h]
      · exact (le_mul_of_one_le_left (hp i).le hL).trans (hr _ _ h)
    let tailD (i : Fin m) := 4 * D i.succ
    have hqr (i j : Fin m) (h : i < j) : B * tailD j ≤ tailD i := by
      have r := (mul_le_mul_of_nonneg_right hLB (hp j.succ).le).trans
        (hr i.succ j.succ (by simpa))
      unfold tailD
      linarith only [r]
    have hqt (i : Fin m) : tailD i ≤ e * D 0 / C := by
      have r := (mul_le_mul_of_nonneg_right hLC (hp i.succ).le).trans
        (hr _ _ i.succ_pos)
      rw [div_mul_eq_mul_div, div_le_iff₀ he] at r
      unfold tailD
      rw [le_div_iff₀ hC]
      linarith only [r]
    obtain ⟨q, hq⟩ := ih tailD (e * D 0 / C) (by positivity)
      (fun i => by unfold tailD; linarith only [hLB, hD i.succ, hp i.succ]) hqr hqt
    rw [mul_div_cancel₀ _ hC.ne'] at hq
    obtain ⟨p, hp0, hpdeg, hpb, hpk, hpd⟩ :=
      hpeak (4*D 0) (by linarith only [hp₀, hD 0, hLB₁])
    obtain ⟨f, hf⟩ := combine he hβ hγ D hp hmax
      (hcard _ (hLB₂.trans (hD 0))) hq hp0 hpdeg hpb hpk hpd
    exact ⟨f, hf.mono hp le_rfl (by rw [← mul_assoc]; gcongr; exact hDT 0)⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Slab

end
end
end
