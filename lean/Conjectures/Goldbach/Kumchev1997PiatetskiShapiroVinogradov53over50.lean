import Mathlib
import Conjectures.Goldbach.MixedPiatetskiShapiroAsymptotic
import Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic

/-!
# Kumchev (1997): Piatetski-Shapiro-Vinogradov theorem for `1 < c < 53/50`

For `1 < c < 53/50`, let `g = 1 / c ∈ (50/53, 1) ⊂ [9/10, 1)`. We combine:
1. The uniform power-saving exponential sum bound for the compensated Piatetski-Shapiro
   weight `compensation g = w_g - primeWeight` on `[0, 1]` from
   `PSScratch.CompensatedPowerBound.compensated_power_bound_of_mangoldt`
   (transitively imported via `Conjectures.Goldbach.MixedPiatetskiShapiroAsymptotic`),
2. The Fejer integer majorant `MixedPSFejer.ps_integer_majorant` with Fourier decay `q^(4/5)`
   to obtain a third-moment restriction bound `∑_r ‖spec (trunc N (compensation g)) r‖^3 ≤ 2 q^(3-s)`
   on `ZMod (3 * N + 1)` (using `1 - g < 3/53 < 1/16`, so `4/5 + 2/16 = 37/40 < 1`),
3. Discrete Fourier inversion on `ZMod (3 * N + 1)` and `Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic`
   to show the weighted ternary Piatetski-Shapiro representation count is strictly positive for
   all sufficiently large odd `N`.
-/

namespace KumchevPSVinogradovAux

open Finset Filter MixedPS
open scoped BigOperators ComplexConjugate

noncomputable section

private theorem sum_representatives {A : Type*} [AddCommMonoid A] (q : ℕ) [NeZero q]
    (f : ZMod q → A) : (∑ x, f x) = ∑ n ∈ range q, f n := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    rw [← Fin.sum_univ_eq_sum_range]
    change (∑ z : Fin (q + 1), f z) = _
    refine sum_congr rfl fun z _ => congrArg f ?_
    exact (Fin.cast_val_eq_self z).symm

private theorem phase_at_fraction (q a n : ℕ) [NeZero q] :
    ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) = phase ((n : ℝ) * ((a : ℝ) / q)) := by
  have hc := ZMod.stdAddChar_coe (N := q) ((a * n : ℕ) : ℤ)
  push_cast at hc
  rw [hc]
  unfold phase
  push_cast
  congr 1
  ring

private theorem norm_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  have hx : x = ((x.val : ℕ) : ZMod q) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hc := ZMod.stdAddChar_coe (N := q) ((x.val : ℕ) : ℤ)
  rw [Int.cast_natCast] at hc
  rw [hc]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (((x.val : ℕ) : ℤ) : ℂ) / (q : ℂ) =
        (((2 * Real.pi * (x.val : ℝ) / (q : ℝ) : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem spec_sample {q : ℕ} [NeZero q] (w : ℕ → ℝ) (r : ZMod q) :
    spec (fun x : ZMod q => (w x.val : ℂ)) r =
      ∑ n ∈ range q, (w n : ℂ) * phase ((n : ℝ) * ((r.val : ℝ) / q)) := by
  rw [spec, sum_representatives]
  refine sum_congr rfl fun n hn => ?_
  rw [ZMod.val_natCast_of_lt (mem_range.mp hn), ← phase_at_fraction, ZMod.natCast_zmod_val]

private theorem spec_trunc_sample {q X : ℕ} [NeZero q] (hX : X < q) (w : ℕ → ℝ)
    (r : ZMod q) : spec (trunc X w) r =
      ∑ n ∈ range (X + 1), (w n : ℂ) * phase ((n : ℝ) * ((r.val : ℝ) / q)) := by
  unfold spec
  rw [sum_representatives]
  symm
  calc
    _ = ∑ n ∈ range (X + 1), trunc (q := q) X w n * ZMod.stdAddChar (r * (n : ZMod q)) := by
      apply sum_congr rfl
      intro n hn
      have hnX : n ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [trunc, ZMod.val_natCast_of_lt (hnX.trans_lt hX), if_pos hnX,
        ← phase_at_fraction, ZMod.natCast_zmod_val]
    _ = _ := by
      apply sum_subset (range_mono hX)
      intro n hn hnot
      have hlarge : ¬ n ≤ X := by simpa using hnot
      simp [trunc, ZMod.val_natCast_of_lt (mem_range.mp hn), hlarge]

private theorem spec_trunc_char {q X : ℕ} [NeZero q] (hX : X < q) (w : ℕ → ℝ)
    (r : ZMod q) : spec (trunc X w) r =
      ∑ n ∈ range (X + 1), (w n : ℂ) * ZMod.stdAddChar (r * (n : ZMod q)) := by
  rw [spec_trunc_sample hX]
  refine sum_congr rfl fun n _ => ?_
  rw [← phase_at_fraction, ZMod.natCast_zmod_val]

private theorem ps_ortho {q : ℕ} [NeZero q] (x : ZMod q) :
    ∑ r : ZMod q, ZMod.stdAddChar (r * x) = if x = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q)]
  simp only [ZMod.card]
  split_ifs <;> push_cast <;> ring

private theorem cast_sq_norm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.ofReal_pow]
  exact (RCLike.mul_conj z).symm

private theorem char_prod {q : ℕ} [NeZero q] (r s x : ZMod q) :
    ZMod.stdAddChar (x * r) * star (ZMod.stdAddChar (x * s)) =
      ZMod.stdAddChar ((r - s) * x) := by
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem weighted_expansion {q : ℕ} [NeZero q] (ν : ZMod q → ℝ)
    (a : ZMod q → ℂ) :
    ((∑ x, ν x * ‖spec a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ r, ∑ s, a r * star (a s) * spec (fun x => (ν x : ℂ)) (r - s) := by
  classical
  have hx (x : ZMod q) : (ν x : ℂ) * ((‖spec a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ r, ∑ s, a r * star (a s) * ((ν x : ℂ) * ZMod.stdAddChar ((r - s) * x)) := by
    rw [cast_sq_norm, spec, star_sum, sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    rw [star_mul]
    calc
      _ = (ν x : ℂ) * (a r * star (a s)) *
          (ZMod.stdAddChar (x * r) * star (ZMod.stdAddChar (x * s))) := by ring
      _ = _ := by rw [char_prod]; ring
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, hx]
  simp_rw [spec, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]

private theorem weighted_spec_sq {q : ℕ} [NeZero q]
    (ν : ZMod q → ℝ) (hν : ∀ x, 0 ≤ ν x) (a : ZMod q → ℂ)
    {M ρ : ℝ} (hM : ∑ x, ν x ≤ M) (hρ : 0 ≤ ρ)
    (hsmall : ∀ r ≠ 0, ‖spec (fun x => (ν x : ℂ)) r‖ ≤ ρ) :
    ∑ x, ν x * ‖spec a x‖ ^ 2 ≤
      M * (∑ r, ‖a r‖ ^ 2) + ρ * (∑ r, ‖a r‖) ^ 2 := by
  classical
  have hmass : 0 ≤ ∑ x, ν x := sum_nonneg fun x _ => hν x
  have hz : ‖spec (fun x => (ν x : ℂ)) 0‖ ≤ M := by
    simpa [spec, ← Complex.ofReal_sum, Real.norm_eq_abs, abs_of_nonneg hmass] using hM
  have hp (r s : ZMod q) :
      ‖a r * star (a s) * spec (fun x => (ν x : ℂ)) (r - s)‖ ≤
      (if r = s then M * ‖a r‖ ^ 2 else 0) + ρ * ‖a r‖ * ‖a s‖ := by
    simp only [norm_mul, norm_star]
    by_cases h : r = s
    · subst s
      rw [if_pos rfl, sub_self]
      calc
        _ ≤ ‖a r‖ * ‖a r‖ * M := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hρ (sq_nonneg ‖a r‖)]
    · rw [if_neg h, zero_add]
      calc
        _ ≤ ‖a r‖ * ‖a s‖ * ρ := by
          exact mul_le_mul_of_nonneg_left (hsmall _ (sub_ne_zero.mpr h)) (by positivity)
        _ = _ := by ring
  have hpos : 0 ≤ ∑ x, ν x * ‖spec a x‖ ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)
  calc
    _ = ‖((∑ x, ν x * ‖spec a x‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    _ = _ := congrArg norm (weighted_expansion ν a)
    _ ≤ ∑ r, ∑ s, ‖a r * star (a s) * spec (fun x => (ν x : ℂ)) (r - s)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _)
    _ ≤ _ := sum_le_sum fun r _ => sum_le_sum fun s _ => hp r s
    _ = _ := by
      simp_rw [sum_add_distrib]
      simp [← mul_sum, ← sum_mul, sq, mul_assoc]

private theorem spec_pairing {q : ℕ} [NeZero q] (f a : ZMod q → ℂ) :
    (∑ r, a r * spec f r) = ∑ x, f x * spec a x := by
  simp_rw [spec, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro r _
  rw [mul_comm r x]
  ring

private theorem third_moment_bound {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (ν : ZMod q → ℝ) {B M ρ U : ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hdom : ∀ x, ‖f x‖ ≤ B * ν x) (hM : ∑ x, ν x ≤ M)
    (hsmall : ∀ r ≠ 0, ‖spec (fun x => (ν x : ℂ)) r‖ ≤ ρ)
    (hU : ∀ r, ‖spec f r‖ ≤ U) :
    (∑ r, ‖spec f r‖ ^ 3) ^ 2 ≤
      B ^ 2 * M * (M * U * (∑ r, ‖spec f r‖ ^ 3) + ρ * (∑ r, ‖spec f r‖ ^ 2) ^ 2) := by
  classical
  let F := spec f
  let a : ZMod q → ℂ := fun r => ((‖F r‖ : ℝ) : ℂ) * star (F r)
  let T : ℝ := ∑ r, ‖F r‖ ^ 3
  have hT : 0 ≤ T := sum_nonneg fun r _ => by positivity
  have hM0 : 0 ≤ M := (sum_nonneg fun x _ => hν x).trans hM
  have ha (r : ZMod q) : ‖a r‖ = ‖F r‖ ^ 2 := by
    dsimp only [a]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      norm_star, sq]
  have hid : (T : ℂ) = ∑ x, f x * spec a x := by
    rw [← spec_pairing]
    dsimp only [T]
    push_cast
    refine sum_congr rfl fun r _ => ?_
    change (‖F r‖ : ℂ) ^ 3 = ((‖F r‖ : ℝ) : ℂ) * star (F r) * F r
    rw [mul_assoc, mul_comm (star (F r)) (F r), ← cast_sq_norm]
    push_cast
    ring
  have hpair : T ≤ B * (∑ x, ν x * ‖spec a x‖) := by
    calc T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
      _ ≤ ∑ x, ‖f x * spec a x‖ := by rw [hid]; exact norm_sum_le _ _
      _ ≤ B * (∑ x, ν x * ‖spec a x‖) := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hdom x) (norm_nonneg _)
  have hcs : (∑ x, ν x * ‖spec a x‖) ^ 2 ≤
      (∑ x, ν x) * (∑ x, ν x * ‖spec a x‖ ^ 2) := by
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (ν x))
      (fun x => Real.sqrt (ν x) * ‖spec a x‖)
    simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hν _)] using hc
  have h4 : (∑ r, ‖a r‖ ^ 2) ≤ U * T := by
    dsimp only [T]
    rw [mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [ha]
    calc (‖F r‖ ^ 2) ^ 2 = ‖F r‖ * ‖F r‖ ^ 3 := by ring
      _ ≤ U * ‖F r‖ ^ 3 := mul_le_mul_of_nonneg_right (hU r) (by positivity)
  have h2 : (∑ r, ‖a r‖) = ∑ r, ‖F r‖ ^ 2 := by
    simp only [ha]
  have henergy := weighted_spec_sq ν hν a hM hρ hsmall
  have hE0 : 0 ≤ ∑ x, ν x * ‖spec a x‖ ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)
  calc T ^ 2
      ≤ (B * ∑ x, ν x * ‖spec a x‖) ^ 2 := pow_le_pow_left₀ hT hpair 2
    _ ≤ B ^ 2 * (M * ∑ x, ν x * ‖spec a x‖ ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hM hE0)) (sq_nonneg _)
    _ ≤ B ^ 2 * (M * (M * (U * T) + ρ * (∑ r, ‖F r‖ ^ 2) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM0) (sq_nonneg _)
        rw [← h2]
        exact henergy.trans (by exact add_le_add (mul_le_mul_of_nonneg_left h4 hM0) le_rfl)
    _ = B ^ 2 * M * (M * U * T + ρ * (∑ r, ‖F r‖ ^ 2) ^ 2) := by ring

private theorem third_moment_powers {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (ν : ZMod q → ℝ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 1000)
    (hν : ∀ x, 0 ≤ ν x)
    (hf : ∀ x, ‖f x‖ ≤ (q : ℝ) ^ s * ν x)
    (hf' : ∀ x, ‖f x‖ ≤ (q : ℝ) ^ (1 / 16 + s))
    (hm : ∑ x, ν x ≤ (q : ℝ) ^ (1 + s))
    (hr : ∀ r ≠ 0, ‖spec (fun x => (ν x : ℂ)) r‖ ≤ (q : ℝ) ^ (4 / 5 + s))
    (hu : ∀ r, ‖spec f r‖ ≤ (q : ℝ) ^ (1 - 5 * s)) :
    (∑ r, ‖spec f r‖ ^ 3) ≤ 2 * (q : ℝ) ^ (3 - s) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs2 : (∑ r, ‖spec f r‖ ^ 2) ≤ (q : ℝ) ^ (2 + 1 / 16 + 3 * s) := calc
    _ = (q : ℝ) * ∑ x, ‖f x‖ ^ 2 := spec_parseval f
    _ ≤ (q : ℝ) * ∑ x, ((q : ℝ) ^ (1 / 16 + s) * (q : ℝ) ^ s) * ν x := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hq.le
      rw [sq, mul_assoc]
      exact mul_le_mul (hf' x) (hf x) (norm_nonneg _) (by positivity)
    _ ≤ (q : ℝ) * (((q : ℝ) ^ (1 / 16 + s) * (q : ℝ) ^ s) * (q : ℝ) ^ (1 + s)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (by positivity)) hq.le
    _ = (q : ℝ) ^ (2 + 1 / 16 + 3 * s) := by
      conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
      simp only [← Real.rpow_add hq]
      congr 1
      ring
  let T : ℝ := ∑ r, ‖spec f r‖ ^ 3
  have hT0 : 0 ≤ T := sum_nonneg fun r _ => by positivity
  let A : ℝ := (q : ℝ) ^ (3 - s)
  have hA0 : 0 ≤ A := Real.rpow_nonneg hq.le _
  have hb := third_moment_bound f ν hν (Real.rpow_nonneg hq.le s)
    (Real.rpow_nonneg hq.le _) hf hm hr hu
  have hTsq : T ^ 2 ≤ A * T + A ^ 2 := by
    have h1 :
        ((q : ℝ) ^ s) ^ 2 * (q : ℝ) ^ (1 + s) *
          ((q : ℝ) ^ (1 + s) * (q : ℝ) ^ (1 - 5 * s) * T +
            (q : ℝ) ^ (4 / 5 + s) * (∑ r, ‖spec f r‖ ^ 2) ^ 2) ≤
        ((q : ℝ) ^ s) ^ 2 * (q : ℝ) ^ (1 + s) *
          ((q : ℝ) ^ (1 + s) * (q : ℝ) ^ (1 - 5 * s) * T +
            (q : ℝ) ^ (4 / 5 + s) * ((q : ℝ) ^ (2 + 1 / 16 + 3 * s)) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun r _ => sq_nonneg _) hs2 2) (by positivity))
    have h2 :
        ((q : ℝ) ^ s) ^ 2 * (q : ℝ) ^ (1 + s) *
          ((q : ℝ) ^ (1 + s) * (q : ℝ) ^ (1 - 5 * s) * T +
            (q : ℝ) ^ (4 / 5 + s) * ((q : ℝ) ^ (2 + 1 / 16 + 3 * s)) ^ 2) =
          A * T + (q : ℝ) ^ (5 + 37 / 40 + 10 * s) := by
      rw [mul_add]
      have hterm1 :
          ((q : ℝ) ^ s) ^ 2 * (q : ℝ) ^ (1 + s) *
            ((q : ℝ) ^ (1 + s) * (q : ℝ) ^ (1 - 5 * s) * T) = A * T := by
        dsimp only [A]
        rw [sq]
        have heq :
            (q : ℝ) ^ s * (q : ℝ) ^ s * (q : ℝ) ^ (1 + s) *
              ((q : ℝ) ^ (1 + s) * (q : ℝ) ^ (1 - 5 * s) * T) =
              ((q : ℝ) ^ s * (q : ℝ) ^ s * (q : ℝ) ^ (1 + s) *
                (q : ℝ) ^ (1 + s) * (q : ℝ) ^ (1 - 5 * s)) * T := by ring
        rw [heq]
        congr 1
        simp only [← Real.rpow_add hq]
        congr 1
        ring
      have hterm2 :
          ((q : ℝ) ^ s) ^ 2 * (q : ℝ) ^ (1 + s) *
            ((q : ℝ) ^ (4 / 5 + s) * ((q : ℝ) ^ (2 + 1 / 16 + 3 * s)) ^ 2) =
            (q : ℝ) ^ (5 + 37 / 40 + 10 * s) := by
        rw [sq, sq]
        have heq :
            (q : ℝ) ^ s * (q : ℝ) ^ s * (q : ℝ) ^ (1 + s) *
              ((q : ℝ) ^ (4 / 5 + s) *
                ((q : ℝ) ^ (2 + 1 / 16 + 3 * s) * (q : ℝ) ^ (2 + 1 / 16 + 3 * s))) =
              (q : ℝ) ^ s * (q : ℝ) ^ s * (q : ℝ) ^ (1 + s) * (q : ℝ) ^ (4 / 5 + s) *
                (q : ℝ) ^ (2 + 1 / 16 + 3 * s) * (q : ℝ) ^ (2 + 1 / 16 + 3 * s) := by ring
        rw [heq]
        simp only [← Real.rpow_add hq]
        congr 1
        ring
      rw [hterm1, hterm2]
    have h3 : (q : ℝ) ^ (5 + 37 / 40 + 10 * s) ≤ A ^ 2 := by
      have hA2 : A ^ 2 = (q : ℝ) ^ (6 - 2 * s) := by
        dsimp only [A]
        rw [sq, ← Real.rpow_add hq]
        congr 1
        ring
      rw [hA2]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have h4 := hb.trans (h1.trans_eq h2)
    linarith
  nlinarith

private theorem absorb_log (K s : ℝ) (hK : 0 < K) (hs : 0 < s) :
    ∀ᶠ q : ℕ in atTop, K * (1 + Real.log q) ≤ (q : ℝ) ^ s := by
  have hlog := ((isLittleO_log_rpow_atTop hs).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (show 0 < 1 / (2 * K) by positivity)
  have hlarge := ((tendsto_rpow_atTop hs).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (2 * K))
  filter_upwards [hlog, hlarge] with q hq hq'
  change ‖Real.log (q : ℝ)‖ ≤ (1 / (2 * K)) * ‖(q : ℝ) ^ s‖ at hq
  change 2 * K ≤ (q : ℝ) ^ s at hq'
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hq
  have hm := mul_le_mul_of_nonneg_left hq hK.le
  have hcancel : K * (1 / (2 * K)) = 1 / 2 := by field_simp
  rw [← mul_assoc, hcancel] at hm
  linarith

private theorem compensation_abs_bound {g L : ℝ} {n q : ℕ} (hg : 0 < g) (hnq : n < q)
    (hL : 1 ≤ L)
    (hcap : n.Prime → (∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = n) → (n : ℝ) ^ (1 - g) ≤ L) :
    |PSScratch.ExceptionalCount.compensation g n| ≤ ((1 / g + 1) * (1 + Real.log q)) * L := by
  classical
  have hQ : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg _
  have hN : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg _
  have hs : (0 : ℝ) ≤ (n : ℝ) ^ (1 - g) * Real.log n / g := by positivity
  by_cases hp : n.Prime
  · have hlog : Real.log (n : ℝ) ≤ Real.log q :=
      Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnq.le)
    by_cases h : ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = n
    · have hm : n ∈ {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p} := ⟨hp, h⟩
      rw [PSScratch.ExceptionalCount.compensation, Set.indicator_of_mem hm,
        PSScratch.ExceptionalCount.primeWeight, if_pos hp]
      calc _ ≤ |(n : ℝ) ^ (1 - g) * Real.log n / g| + |Real.log (n : ℝ)| := abs_sub _ _
        _ ≤ L * (1 + Real.log q) / g + L * (1 + Real.log q) := by
          rw [abs_of_nonneg hs, abs_of_nonneg hN]
          exact add_le_add
            (div_le_div_of_nonneg_right
              (mul_le_mul (hcap hp h) (by linarith) hN (by linarith)) hg.le)
            ((show Real.log (n : ℝ) ≤ 1 + Real.log q by linarith).trans
              (le_mul_of_one_le_left (by linarith) hL))
        _ = _ := by ring
    · have hm : n ∉ {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p} :=
        fun hh => h hh.2
      rw [PSScratch.ExceptionalCount.compensation, Set.indicator_of_notMem hm,
        PSScratch.ExceptionalCount.primeWeight, if_pos hp, zero_sub, abs_neg, abs_of_nonneg hN]
      calc Real.log (n : ℝ) ≤ 1 + Real.log q := by linarith
        _ ≤ (1 / g + 1) * (1 + Real.log q) :=
          le_mul_of_one_le_left (by linarith) (by have := one_div_nonneg.mpr hg.le; linarith)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
  · have hm : n ∉ {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p} :=
      fun hh => hp hh.1
    rw [PSScratch.ExceptionalCount.compensation, Set.indicator_of_notMem hm,
      PSScratch.ExceptionalCount.primeWeight, if_neg hp, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (by linarith)

private theorem ps_sup_and_third_moment {g : ℝ} (hg : (50 / 53 : ℝ) < g) (hg1 : g < 1) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 1000 ∧ ∀ᶠ N : ℕ in atTop,
      let q := 3 * N + 1
      letI : NeZero q := ⟨by omega⟩
      (∀ r : ZMod q, ‖spec (trunc N (PSScratch.ExceptionalCount.compensation g)) r‖ ≤
        (q : ℝ) ^ (1 - 5 * s)) ∧
      (∑ r : ZMod q, ‖spec (trunc N (PSScratch.ExceptionalCount.compensation g)) r‖ ^ 3) ≤
        2 * (q : ℝ) ^ (3 - s) := by
  classical
  have hg910 : (9 / 10 : ℝ) ≤ g := by linarith
  have hsup : ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖PSScratch.ExceptionalCount.fourierSum X (PSScratch.ExceptionalCount.compensation g) t‖ ≤
          A * (X : ℝ) ^ (1 - d) := by
    refine PSScratch.CompensatedPowerBound.compensated_power_bound_of_mangoldt ?_ g hg910 hg1
    intro v hv hv1
    apply PSScratch.HeathBrownDyadic.mangoldt_oscillatory_bound_of_prop2_prop3 hv hv1
    · exact PSScratch.TypeIIProp2.bf_prop2 hv hv1
    · exact PSScratch.TypeIBeta.typeI_beta_bound_of_method2 hv hv1
        (PSScratch.TypeIMethod2.typeI_method2_inner (by linarith) hv1)
  obtain ⟨A, d, hA, hd, hpow⟩ := hsup
  obtain ⟨C, hC, hmaj⟩ := MixedPSFejer.ps_integer_majorant hg910 hg1
  let D := max 1 C
  let K := A + C + (1 / g + 1) * D + 1
  let s := min (min d 1) (1 / 100) / 10
  have hgpos : 0 < g := by linarith
  have hD : 1 ≤ D := le_max_left _ _
  have hDC : C ≤ D := le_max_right _ _
  have hfac : 0 < 1 / g + 1 := by positivity
  have hT : 0 < (1 / g + 1) * D := mul_pos hfac (by linarith)
  have hK : 0 < K := by dsimp only [K]; linarith
  have hKA : A ≤ K := by dsimp only [K]; linarith
  have hKC : C ≤ K := by dsimp only [K]; linarith
  have hKT : (1 / g + 1) * D ≤ K := by dsimp only [K]; linarith
  have hKF : 1 / g + 1 ≤ K := (le_mul_of_one_le_right hfac.le hD).trans hKT
  have hs : 0 < s := by dsimp only [s]; positivity
  have hs1000 : s ≤ 1 / 1000 := by
    have := min_le_right (min d 1) (1 / 100 : ℝ)
    dsimp only [s]
    linarith
  have hs6 : 6 * s ≤ min d 1 := by
    have h := min_le_left (min d 1) (1 / 100 : ℝ)
    dsimp only [s] at hs ⊢
    linarith
  have hperiod : Tendsto (fun N : ℕ => 3 * N + 1) atTop atTop :=
    tendsto_atTop.mpr fun a => (eventually_ge_atTop a).mono fun _ h => by omega
  refine ⟨s, hs, hs1000, ?_⟩
  filter_upwards [hpow, hperiod.eventually hmaj,
    hperiod.eventually (absorb_log K s hK hs), eventually_ge_atTop (1 : ℕ)]
    with N hU hV hlog hN
  let q := 3 * N + 1
  letI : NeZero q := ⟨by omega⟩
  have hNq : N < q := by dsimp only [q]; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNq' : (N : ℝ) ≤ q := by exact_mod_cast hNq.le
  have hL : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg _
  change K * (1 + Real.log q) ≤ (q : ℝ) ^ s at hlog
  have hKpow : K ≤ (q : ℝ) ^ s :=
    (le_mul_of_one_le_right hK.le (by linarith : 1 ≤ 1 + Real.log q)).trans hlog
  obtain ⟨ν, hν, hcap, hm, hr⟩ := hV
  let μ : ZMod q → ℝ := fun x => ν x.val
  let f : ZMod q → ℂ := trunc (q := q) N (PSScratch.ExceptionalCount.compensation g)
  have hμ (x : ZMod q) : 1 ≤ μ x := hν x.val x.val_lt
  have hμ0 (x : ZMod q) : 0 ≤ μ x := zero_le_one.trans (hμ x)
  have hw (x : ZMod q) : ‖f x‖ ≤ (q : ℝ) ^ s * μ x := by
    by_cases hx : x.val ≤ N
    · have hc := compensation_abs_bound hgpos x.val_lt
          (one_le_mul_of_one_le_of_one_le hD (hμ x)) (fun hp hh =>
            (hcap x.val hp.pos x.val_lt hh).trans
              (mul_le_mul_of_nonneg_right hDC (hμ0 x)))
      rw [show f x = (PSScratch.ExceptionalCount.compensation g x.val : ℂ) by
            simp [f, trunc, hx],
        Complex.norm_real, Real.norm_eq_abs]
      apply hc.trans
      calc _ = ((1 / g + 1) * D * (1 + Real.log q)) * μ x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hKT (by linarith)).trans hlog) (hμ0 x)
    · simp only [f, trunc, if_neg hx, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hq0.le _) (hμ0 x)
  have hpt (x : ZMod q) : ‖f x‖ ≤ (q : ℝ) ^ (1 / 16 + s) := by
    by_cases hx : x.val ≤ N
    · have h1g : 1 - g ≤ 1 / 16 := by linarith
      have hc := compensation_abs_bound (n := x.val) (q := q) hgpos x.val_lt
          (Real.one_le_rpow hq1 (by norm_num : (0 : ℝ) ≤ 1 / 16)) (fun _ _ => calc
            (x.val : ℝ) ^ (1 - g) ≤ (q : ℝ) ^ (1 - g) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast x.val_lt.le) (by linarith)
            _ ≤ (q : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 h1g)
      rw [show f x = (PSScratch.ExceptionalCount.compensation g x.val : ℂ) by
            simp [f, trunc, hx],
        Complex.norm_real, Real.norm_eq_abs]
      apply hc.trans
      rw [Real.rpow_add hq0, mul_comm ((q : ℝ) ^ (1 / 16 : ℝ))]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hKF (by linarith)).trans hlog) (by positivity)
    · simp only [f, trunc, if_neg hx, norm_zero]
      exact Real.rpow_nonneg hq0.le _
  have hmu_sum : ∑ x : ZMod q, μ x ≤ (q : ℝ) ^ (1 + s) := by
    have hm' : ∑ x : ZMod q, μ x = ∑ n ∈ range q, ν n := by
      rw [sum_representatives]
      exact sum_congr rfl fun n hn => congrArg ν (ZMod.val_natCast_of_lt (mem_range.mp hn))
    rw [hm', Real.rpow_add hq0, Real.rpow_one]
    calc ∑ n ∈ range q, ν n ≤ C * (q : ℝ) * (1 + Real.log q) := hm
      _ = (q : ℝ) * (C * (1 + Real.log q)) := by ring
      _ ≤ (q : ℝ) * (q : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hKC (by linarith)).trans hlog) hq0.le
  have hmu_spec : ∀ r : ZMod q, r ≠ 0 → ‖spec (fun x => (μ x : ℂ)) r‖ ≤ (q : ℝ) ^ (4 / 5 + s) := by
    intro r hne
    rw [show (fun x : ZMod q => (μ x : ℂ)) = fun x => (ν x.val : ℂ) from rfl, spec_sample]
    have hrpos : 0 < r.val := Nat.pos_of_ne_zero fun hz => hne (by
      rw [← ZMod.natCast_zmod_val r, hz, Nat.cast_zero])
    have hbd :
        ‖∑ n ∈ range q, (ν n : ℂ) * phase ((n : ℝ) * ((r.val : ℝ) / q))‖ ≤
          C * (q : ℝ) ^ (4 / 5 : ℝ) := hr r.val hrpos r.val_lt
    rw [Real.rpow_add hq0, mul_comm ((q : ℝ) ^ (4 / 5 : ℝ))]
    exact hbd.trans (mul_le_mul_of_nonneg_right (hKC.trans hKpow) (by positivity))
  have hspec_u : ∀ r : ZMod q, ‖spec f r‖ ≤ (q : ℝ) ^ (1 - 5 * s) := by
    intro r
    rw [spec_trunc_sample hNq]
    have hmem : ((r.val : ℝ) / q) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hq0).2 (by exact_mod_cast r.val_lt.le)⟩
    have hU' :
        ‖∑ n ∈ range (N + 1),
          (PSScratch.ExceptionalCount.compensation g n : ℂ) *
            phase ((n : ℝ) * ((r.val : ℝ) / q))‖ ≤ A * (N : ℝ) ^ (1 - d) :=
      hU ((r.val : ℝ) / q) hmem
    have hex : 0 ≤ 1 - min d 1 := by linarith [min_le_right d (1 : ℝ)]
    calc _ ≤ A * (N : ℝ) ^ (1 - d) := hU'
      _ ≤ (q : ℝ) ^ s * (q : ℝ) ^ (1 - min d 1) := by
        apply mul_le_mul (hKA.trans hKpow) _ (by positivity) (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le hN1
          (sub_le_sub_left (min_le_left d 1) 1)).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hNq' hex)
      _ = (q : ℝ) ^ (s + (1 - min d 1)) := (Real.rpow_add hq0 _ _).symm
      _ ≤ (q : ℝ) ^ (1 - 5 * s) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  exact ⟨hspec_u, third_moment_powers f μ hs hs1000 hμ0 hw hpt hmu_sum hmu_spec hspec_u⟩

private def rep3_wt (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ d ∈ range (N + 1),
    if a + b + d = N then w a * w b * w d else 0

private theorem cube_spec_inversion (N : ℕ) (w : ℕ → ℝ) :
    let q := 3 * N + 1
    letI : NeZero q := ⟨by omega⟩
    (q : ℂ) * (rep3_wt N w : ℂ) =
      ∑ r : ZMod q, (spec (trunc N w) r) ^ 3 * ZMod.stdAddChar (-(r * (N : ZMod q))) := by
  classical
  let q := 3 * N + 1
  letI : NeZero q := ⟨by omega⟩
  have hNq : N < q := by dsimp only [q]; omega
  have hterm (r : ZMod q) :
      (spec (trunc N w) r) ^ 3 * ZMod.stdAddChar (-(r * (N : ZMod q))) =
        ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ d ∈ range (N + 1),
          ((w a * w b * w d : ℝ) : ℂ) *
            ZMod.stdAddChar (r * ((a : ZMod q) + (b : ZMod q) + (d : ZMod q) - (N : ZMod q))) := by
    rw [spec_trunc_char hNq, pow_three, sum_mul, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    have hch :
        ZMod.stdAddChar (r * (a : ZMod q)) * ZMod.stdAddChar (r * (b : ZMod q)) *
            ZMod.stdAddChar (r * (d : ZMod q)) * ZMod.stdAddChar (-(r * (N : ZMod q))) =
          ZMod.stdAddChar (r * ((a : ZMod q) + (b : ZMod q) + (d : ZMod q) - (N : ZMod q))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [← hch]
    push_cast
    ring
  simp_rw [hterm]
  rw [sum_comm]
  have hswap :
      (∑ a ∈ range (N + 1), ∑ r : ZMod q, ∑ b ∈ range (N + 1), ∑ d ∈ range (N + 1),
        ((w a * w b * w d : ℝ) : ℂ) *
          ZMod.stdAddChar (r * ((a : ZMod q) + (b : ZMod q) + (d : ZMod q) - (N : ZMod q)))) =
      ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), ∑ d ∈ range (N + 1),
        ((w a * w b * w d : ℝ) : ℂ) *
          ∑ r : ZMod q,
            ZMod.stdAddChar (r * ((a : ZMod q) + (b : ZMod q) + (d : ZMod q) - (N : ZMod q))) := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum]
  rw [hswap]
  unfold rep3_wt
  simp only [Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun d hd => ?_
  rw [← mul_sum, ps_ortho]
  have haN : a ≤ N := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hb)
  have hdN : d ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hd)
  have hiff : ((a : ZMod q) + (b : ZMod q) + (d : ZMod q) - (N : ZMod q) = 0) ↔ a + b + d = N := by
    rw [sub_eq_zero, ← Nat.cast_add, ← Nat.cast_add]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : a + b + d < q),
        ZMod.val_natCast_of_lt hNq] at hv
      exact hv
    · intro h
      rw [h]
  by_cases hsum : a + b + d = N
  · rw [if_pos hsum, if_pos (hiff.mpr hsum)]
    ring
  · rw [if_neg hsum, if_neg (fun h => hsum (hiff.mp h)), Complex.ofReal_zero, mul_zero, mul_zero]

private theorem rep3_wt_primeWeight_eq (N : ℕ) :
    letI := Classical.propDecidable;
    rep3_wt N PSScratch.ExceptionalCount.primeWeight =
      ∑ p1 ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ p2 ∈ (Finset.Icc 2 N).filter Nat.Prime,
          if p1 + p2 + 2 ≤ N ∧ Nat.Prime (N - p1 - p2)
          then Real.log (p1 : ℝ) * Real.log (p2 : ℝ) * Real.log ((N - p1 - p2 : ℕ) : ℝ)
          else 0 := by
  classical
  let w₁ := PSScratch.ExceptionalCount.primeWeight
  have hinner (a b : ℕ) :
      (∑ d ∈ range (N + 1), if a + b + d = N then w₁ a * w₁ b * w₁ d else 0) =
        if a + b ≤ N then w₁ a * w₁ b * w₁ (N - a - b) else 0 := by
    by_cases hab : a + b ≤ N
    · rw [if_pos hab, Finset.sum_eq_single (N - a - b)]
      · rw [if_pos (by omega)]
      · intro d _ hne
        rw [if_neg (by omega)]
      · intro hnot
        exact absurd (mem_range.mpr (by omega)) hnot
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg (by omega)]
  unfold rep3_wt
  change (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
      ∑ d ∈ range (N + 1), if a + b + d = N then w₁ a * w₁ b * w₁ d else 0) = _
  simp_rw [hinner]
  have hsub : (Finset.Icc 2 N).filter Nat.Prime ⊆ range (N + 1) := by
    intro p hp
    have := (mem_Icc.mp (mem_filter.mp hp).1).2
    exact mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine sum_congr (by ext x; simp only [mem_filter]) fun p1 hp1 => ?_
    have hp1' : p1.Prime := by
      simp only [Finset.mem_filter] at hp1
      exact hp1.2
    rw [← Finset.sum_subset hsub]
    · refine sum_congr (by ext x; simp only [mem_filter]) fun p2 hp2 => ?_
      have hp2' : p2.Prime := by
        simp only [Finset.mem_filter] at hp2
        exact hp2.2
      have hw1 : w₁ p1 = Real.log (p1 : ℝ) := by
        dsimp only [w₁, PSScratch.ExceptionalCount.primeWeight]
        rw [if_pos hp1']
      have hw2 : w₁ p2 = Real.log (p2 : ℝ) := by
        dsimp only [w₁, PSScratch.ExceptionalCount.primeWeight]
        rw [if_pos hp2']
      by_cases hcond : p1 + p2 + 2 ≤ N ∧ Nat.Prime (N - p1 - p2)
      · rw [if_pos (by omega : p1 + p2 ≤ N), if_pos hcond, hw1, hw2]
        dsimp only [w₁, PSScratch.ExceptionalCount.primeWeight]
        rw [if_pos hcond.2]
      · rw [if_neg hcond]
        by_cases hle : p1 + p2 ≤ N
        · rw [if_pos hle]
          have hnp : ¬ Nat.Prime (N - p1 - p2) := by
            intro hp3
            have h2 := hp3.two_le
            exact hcond ⟨by omega, hp3⟩
          dsimp only [w₁, PSScratch.ExceptionalCount.primeWeight]
          rw [if_neg hnp, mul_zero]
        · rw [if_neg hle]
    · intro p2 hp2 hnot
      have hnp2 : ¬ p2.Prime := by
        intro hpr
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, Nat.lt_succ_iff.mp (mem_range.mp hp2)⟩, hpr⟩)
      have hw0 : w₁ p2 = 0 := by
        dsimp only [w₁, PSScratch.ExceptionalCount.primeWeight]
        rw [if_neg hnp2]
      by_cases hle : p1 + p2 ≤ N
      · rw [if_pos hle, hw0, mul_zero, zero_mul]
      · rw [if_neg hle]
  · intro p1 hp1 hnot
    have hnp1 : ¬ p1.Prime := by
      intro hpr
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, Nat.lt_succ_iff.mp (mem_range.mp hp1)⟩, hpr⟩)
    have hw0 : w₁ p1 = 0 := by
      dsimp only [w₁, PSScratch.ExceptionalCount.primeWeight]
      rw [if_neg hnp1]
    refine Finset.sum_eq_zero fun p2 _ => ?_
    by_cases hle : p1 + p2 ≤ N
    · rw [if_pos hle, hw0, zero_mul, zero_mul]
    · rw [if_neg hle]

theorem kumchev_main (c : ℝ) (hc1 : 1 < c) (hc2 : c < (53 : ℝ) / 50) :
    ∃ N₀ : ℕ, 9 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Nat.mod N 2 = 1 →
        ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
          p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
          p₁ + p₂ + p₃ = N ∧
          (∃ n₁ ∈ Finset.Icc 2 N, ⌊(n₁ : ℝ) ^ c⌋₊ = p₁) ∧
          (∃ n₂ ∈ Finset.Icc 2 N, ⌊(n₂ : ℝ) ^ c⌋₊ = p₂) ∧
          (∃ n₃ ∈ Finset.Icc 2 N, ⌊(n₃ : ℝ) ^ c⌋₊ = p₃) := by
  classical
  let g : ℝ := 1 / c
  have hg_pos : 0 < g := by dsimp only [g]; positivity
  have hg_lo : (50 / 53 : ℝ) < g := by
    dsimp only [g]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 53) (by linarith)]
    linarith
  have hg_hi : g < 1 := by
    dsimp only [g]
    rw [div_lt_one (by linarith)]
    exact hc1
  have h1g_eq : 1 / g = c := one_div_one_div c
  obtain ⟨s, hs, hs1000, hmom⟩ := ps_sup_and_third_moment hg_lo hg_hi
  obtain ⟨C_v, hCv_pos, hvin⟩ :=
    Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic 1 one_pos
  have hperiod : Tendsto (fun N : ℕ => 3 * N + 1) atTop atTop :=
    tendsto_atTop.mpr fun a => (eventually_ge_atTop a).mono fun _ h => by omega
  have hlog_abs : ∀ᶠ N : ℕ in atTop,
      (1 + Real.log ((3 * N + 1 : ℕ) : ℝ)) ^ 2 ≤ ((3 * N + 1 : ℕ) : ℝ) ^ s := by
    filter_upwards [hperiod.eventually (absorb_log 1 (s / 2) one_pos (by positivity))] with N hN
    have h1 : 1 + Real.log ((3 * N + 1 : ℕ) : ℝ) ≤ ((3 * N + 1 : ℕ) : ℝ) ^ (s / 2) := by
      simpa only [one_mul] using hN
    have hq0 : (0 : ℝ) < ((3 * N + 1 : ℕ) : ℝ) := by positivity
    calc (1 + Real.log ((3 * N + 1 : ℕ) : ℝ)) ^ 2
        ≤ (((3 * N + 1 : ℕ) : ℝ) ^ (s / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (3 * N + 1)]) h1 2
      _ = ((3 * N + 1 : ℕ) : ℝ) ^ s := by
          rw [sq, ← Real.rpow_add hq0]
          congr 1
          ring
  have hlog_big : ∀ᶠ N : ℕ in atTop, 8 * C_v < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop (8 * C_v))
  have hpow_big : ∀ᶠ N : ℕ in atTop, (2000 : ℝ) < (N : ℝ) ^ s :=
    ((tendsto_rpow_atTop hs).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop (2000 : ℝ))
  have hall : ∀ᶠ N : ℕ in atTop,
      9 ≤ N ∧
      (let q := 3 * N + 1
       letI : NeZero q := ⟨by omega⟩
       (∀ r : ZMod q, ‖spec (trunc N (PSScratch.ExceptionalCount.compensation g)) r‖ ≤
         (q : ℝ) ^ (1 - 5 * s)) ∧
       (∑ r : ZMod q, ‖spec (trunc N (PSScratch.ExceptionalCount.compensation g)) r‖ ^ 3) ≤
         2 * (q : ℝ) ^ (3 - s)) ∧
      (1 + Real.log ((3 * N + 1 : ℕ) : ℝ)) ^ 2 ≤ ((3 * N + 1 : ℕ) : ℝ) ^ s ∧
      8 * C_v < Real.log (N : ℝ) ∧
      (2000 : ℝ) < (N : ℝ) ^ s := by
    filter_upwards [eventually_ge_atTop (9 : ℕ), hmom, hlog_abs, hlog_big, hpow_big]
      with N h9 hm hl hlb hpb
    exact ⟨h9, hm, hl, hlb, hpb⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hall
  refine ⟨max 9 N₁, le_max_left _ _, fun N hN hNodd => ?_⟩
  obtain ⟨hN9, hmom_N, hlog2, hlogC, hNs⟩ := hN₁ N ((le_max_right 9 N₁).trans hN)
  let q := 3 * N + 1
  letI : NeZero q := ⟨by omega⟩
  have hU : ∀ r : ZMod q,
      ‖spec (trunc (q := q) N (PSScratch.ExceptionalCount.compensation g)) r‖ ≤
        (q : ℝ) ^ (1 - 5 * s) := hmom_N.1
  have hT3 :
      (∑ r : ZMod q, ‖spec (trunc (q := q) N (PSScratch.ExceptionalCount.compensation g)) r‖ ^ 3) ≤
        2 * (q : ℝ) ^ (3 - s) := hmom_N.2
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let w₁ : ℕ → ℝ := PSScratch.ExceptionalCount.primeWeight
  let wΔ : ℕ → ℝ := PSScratch.ExceptionalCount.compensation g
  let wg : ℕ → ℝ := {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p}.indicator
    (fun p => (p : ℝ) ^ (1 - g) * Real.log (p : ℝ) / g)
  have hwg_eq (n : ℕ) : wg n = w₁ n + wΔ n := by
    dsimp only [wg, w₁, wΔ, PSScratch.ExceptionalCount.compensation]
    ring
  have htrunc_add : trunc (q := q) N wg = trunc (q := q) N w₁ + trunc (q := q) N wΔ := by
    funext x
    simp only [Pi.add_apply, trunc]
    by_cases hx : x.val ≤ N
    · rw [if_pos hx, if_pos hx, if_pos hx, hwg_eq, Complex.ofReal_add]
    · rw [if_neg hx, if_neg hx, if_neg hx, add_zero]
  have hspec_add (r : ZMod q) :
      spec (trunc (q := q) N wg) r = spec (trunc (q := q) N w₁) r + spec (trunc (q := q) N wΔ) r := by
    rw [htrunc_add]
    unfold spec
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hL2_w1 : (∑ r : ZMod q, ‖spec (trunc (q := q) N w₁) r‖ ^ 2) ≤ (q : ℝ) ^ (2 + s) := by
    rw [spec_parseval]
    have hsum_w1 : (∑ x : ZMod q, ‖trunc (q := q) N w₁ x‖ ^ 2) ≤ (q : ℝ) ^ (1 + s) := by
      have hterm (x : ZMod q) : ‖trunc (q := q) N w₁ x‖ ^ 2 ≤ (1 + Real.log (q : ℝ)) ^ 2 := by
        by_cases hx : x.val ≤ N
        · rw [trunc, if_pos hx, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |w₁ x.val| ≤ 1 + Real.log (q : ℝ) := by
            dsimp only [w₁, PSScratch.ExceptionalCount.primeWeight]
            by_cases hpr : x.val.Prime
            · rw [if_pos hpr, abs_of_nonneg (Real.log_natCast_nonneg _)]
              have hle : Real.log (x.val : ℝ) ≤ Real.log (q : ℝ) :=
                Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast x.val_lt.le)
              linarith
            · rw [if_neg hpr, abs_zero]
              linarith [Real.log_natCast_nonneg q]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        · rw [trunc, if_neg hx, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
          exact sq_nonneg _
      calc (∑ x : ZMod q, ‖trunc (q := q) N w₁ x‖ ^ 2)
          ≤ ∑ _x : ZMod q, (1 + Real.log (q : ℝ)) ^ 2 := sum_le_sum fun x _ => hterm x
        _ = (q : ℝ) * (1 + Real.log (q : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (q : ℝ) ^ s := mul_le_mul_of_nonneg_left hlog2 hq0.le
        _ = (q : ℝ) ^ (1 + s) := by rw [Real.rpow_add hq0, Real.rpow_one]
    calc (q : ℝ) * (∑ x : ZMod q, ‖trunc (q := q) N w₁ x‖ ^ 2)
        ≤ (q : ℝ) * (q : ℝ) ^ (1 + s) := mul_le_mul_of_nonneg_left hsum_w1 hq0.le
      _ = (q : ℝ) ^ (2 + s) := by
          conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
          rw [← Real.rpow_add hq0]
          congr 1
          ring
  have hdiff_q :
      (q : ℝ) * |rep3_wt N wg - rep3_wt N w₁| ≤ 14 * (q : ℝ) ^ (3 - s) := by
    have hinv_g :
        (q : ℂ) * (rep3_wt N wg : ℂ) =
          ∑ r : ZMod q, (spec (trunc (q := q) N wg) r) ^ 3 *
            ZMod.stdAddChar (-(r * (N : ZMod q))) :=
      cube_spec_inversion N wg
    have hinv_1 :
        (q : ℂ) * (rep3_wt N w₁ : ℂ) =
          ∑ r : ZMod q, (spec (trunc (q := q) N w₁) r) ^ 3 *
            ZMod.stdAddChar (-(r * (N : ZMod q))) :=
      cube_spec_inversion N w₁
    have hsub :
        (q : ℂ) * ((rep3_wt N wg - rep3_wt N w₁ : ℝ) : ℂ) =
          ∑ r : ZMod q,
            ((spec (trunc (q := q) N wg) r) ^ 3 - (spec (trunc (q := q) N w₁) r) ^ 3) *
              ZMod.stdAddChar (-(r * (N : ZMod q))) := by
      rw [Complex.ofReal_sub, mul_sub, hinv_g, hinv_1, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun r _ => ?_
      ring
    have hnorm_lhs :
        (q : ℝ) * |rep3_wt N wg - rep3_wt N w₁| =
          ‖(q : ℂ) * ((rep3_wt N wg - rep3_wt N w₁ : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_lhs, hsub]
    have hterm_le (r : ZMod q) :
        ‖((spec (trunc (q := q) N wg) r) ^ 3 - (spec (trunc (q := q) N w₁) r) ^ 3) *
            ZMod.stdAddChar (-(r * (N : ZMod q)))‖ ≤
          6 * (q : ℝ) ^ (1 - 5 * s) * ‖spec (trunc (q := q) N w₁) r‖ ^ 2 +
          4 * ‖spec (trunc (q := q) N wΔ) r‖ ^ 3 := by
      rw [norm_mul, norm_stdAddChar, mul_one, hspec_add r]
      set u := spec (trunc (q := q) N w₁) r
      set e := spec (trunc (q := q) N wΔ) r
      have hexp : (u + e) ^ 3 - u ^ 3 = 3 * e * u ^ 2 + 3 * e ^ 2 * u + e ^ 3 := by ring
      rw [hexp]
      have htri : ‖3 * e * u ^ 2 + 3 * e ^ 2 * u + e ^ 3‖ ≤
          3 * ‖e‖ * ‖u‖ ^ 2 + 3 * ‖e‖ ^ 2 * ‖u‖ + ‖e‖ ^ 3 := by
        have h1 := norm_add_le (3 * e * u ^ 2 + 3 * e ^ 2 * u) (e ^ 3)
        have h2 := norm_add_le (3 * e * u ^ 2) (3 * e ^ 2 * u)
        have h3 : ‖(3 : ℂ) * e * u ^ 2‖ = 3 * ‖e‖ * ‖u‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow]
          have : ‖(3 : ℂ)‖ = 3 := by
            rw [← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          rw [this]
        have h4 : ‖(3 : ℂ) * e ^ 2 * u‖ = 3 * ‖e‖ ^ 2 * ‖u‖ := by
          rw [norm_mul, norm_mul, norm_pow]
          have : ‖(3 : ℂ)‖ = 3 := by
            rw [← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          rw [this]
        have h5 : ‖e ^ 3‖ = ‖e‖ ^ 3 := norm_pow e 3
        linarith
      have hamgm : 3 * ‖e‖ ^ 2 * ‖u‖ ≤ 3 * ‖e‖ * ‖u‖ ^ 2 + 3 * ‖e‖ ^ 3 := by
        nlinarith [sq_nonneg (‖e‖ - ‖u‖), norm_nonneg e, norm_nonneg u]
      have heU : ‖e‖ ≤ (q : ℝ) ^ (1 - 5 * s) := hU r
      have h6 : 6 * ‖e‖ * ‖u‖ ^ 2 ≤ 6 * (q : ℝ) ^ (1 - 5 * s) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heU (by norm_num)) (sq_nonneg _)
      linarith
    calc ‖∑ r : ZMod q,
            ((spec (trunc (q := q) N wg) r) ^ 3 - (spec (trunc (q := q) N w₁) r) ^ 3) *
              ZMod.stdAddChar (-(r * (N : ZMod q)))‖
        ≤ ∑ r : ZMod q,
            ‖((spec (trunc (q := q) N wg) r) ^ 3 - (spec (trunc (q := q) N w₁) r) ^ 3) *
              ZMod.stdAddChar (-(r * (N : ZMod q)))‖ := norm_sum_le _ _
      _ ≤ ∑ r : ZMod q,
            (6 * (q : ℝ) ^ (1 - 5 * s) * ‖spec (trunc (q := q) N w₁) r‖ ^ 2 +
              4 * ‖spec (trunc (q := q) N wΔ) r‖ ^ 3) := sum_le_sum fun r _ => hterm_le r
      _ = 6 * (q : ℝ) ^ (1 - 5 * s) * (∑ r : ZMod q, ‖spec (trunc (q := q) N w₁) r‖ ^ 2) +
            4 * (∑ r : ZMod q, ‖spec (trunc (q := q) N wΔ) r‖ ^ 3) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 6 * (q : ℝ) ^ (1 - 5 * s) * (q : ℝ) ^ (2 + s) + 4 * (2 * (q : ℝ) ^ (3 - s)) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hL2_w1 (by positivity))
            (mul_le_mul_of_nonneg_left hT3 (by norm_num))
      _ = 6 * (q : ℝ) ^ (3 - 4 * s) + 8 * (q : ℝ) ^ (3 - s) := by
          have hpow1 : (q : ℝ) ^ (1 - 5 * s) * (q : ℝ) ^ (2 + s) = (q : ℝ) ^ (3 - 4 * s) := by
            rw [← Real.rpow_add hq0]
            congr 1
            ring
          rw [mul_assoc, hpow1]
          ring
      _ ≤ 6 * (q : ℝ) ^ (3 - s) + 8 * (q : ℝ) ^ (3 - s) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by norm_num))
            le_rfl
      _ = 14 * (q : ℝ) ^ (3 - s) := by ring
  have hdiff_le : |rep3_wt N wg - rep3_wt N w₁| ≤ 224 * (N : ℝ) ^ (2 - s) := by
    have h1 : |rep3_wt N wg - rep3_wt N w₁| ≤ 14 * (q : ℝ) ^ (2 - s) := by
      have hqpow : (q : ℝ) ^ (3 - s) = (q : ℝ) * (q : ℝ) ^ (2 - s) := by
        conv_rhs => lhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hq0]
        congr 1
        ring
      rw [hqpow] at hdiff_q
      have : (q : ℝ) * |rep3_wt N wg - rep3_wt N w₁| ≤ (q : ℝ) * (14 * (q : ℝ) ^ (2 - s)) := by
        linarith
      exact le_of_mul_le_mul_left this hq0
    have hq4N : (q : ℝ) ≤ 4 * (N : ℝ) := by
      have : q ≤ 4 * N := by dsimp only [q]; omega
      exact_mod_cast this
    have h4pow : (4 : ℝ) ^ (2 - s) ≤ 16 := by
      calc (4 : ℝ) ^ (2 - s) ≤ (4 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 16 := by rw [Real.rpow_ofNat]; norm_num
    calc |rep3_wt N wg - rep3_wt N w₁| ≤ 14 * (q : ℝ) ^ (2 - s) := h1
      _ ≤ 14 * (4 * (N : ℝ)) ^ (2 - s) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hq0.le hq4N (by linarith)) (by norm_num)
      _ = 14 * ((4 : ℝ) ^ (2 - s) * (N : ℝ) ^ (2 - s)) := by
          rw [Real.mul_rpow (by norm_num) hN0.le]
      _ ≤ 14 * (16 * (N : ℝ) ^ (2 - s)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg hN0.le _)) (by norm_num)
      _ = 224 * (N : ℝ) ^ (2 - s) := by ring
  obtain ⟨S3, hS3_lo, _, _, hvin_err⟩ := hvin N hN9 hNodd
  rw [← rep3_wt_primeWeight_eq N] at hvin_err
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hvin_small : C_v * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (1 : ℝ) < (1 / 8 : ℝ) * (N : ℝ) ^ 2 := by
    rw [Real.rpow_one, div_lt_iff₀ hlog_pos]
    nlinarith [sq_pos_of_pos hN0]
  have hrep1_lo : (1 / 8 : ℝ) * (N : ℝ) ^ 2 < rep3_wt N w₁ := by
    have hlo := (abs_le.mp hvin_err).1
    have hmain : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((1 : ℝ) / 2) * S3 * (N : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (N : ℝ)]
    linarith
  have hdiff_small : 224 * (N : ℝ) ^ (2 - s) < (1 / 8 : ℝ) * (N : ℝ) ^ 2 := by
    have hN2 : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 - s) * (N : ℝ) ^ s := by
      rw [← Real.rpow_add hN0]
      have : (2 - s) + s = (2 : ℝ) := by ring
      rw [this, Real.rpow_ofNat]
    rw [hN2]
    have hpos2s : 0 < (N : ℝ) ^ (2 - s) := Real.rpow_pos_of_pos hN0 _
    nlinarith
  have hrepg_pos : 0 < rep3_wt N wg := by
    have hlo := (abs_le.mp (hdiff_le.trans_lt hdiff_small).le).1
    linarith
  have hex_triple : ∃ a ∈ range (N + 1), ∃ b ∈ range (N + 1), ∃ d ∈ range (N + 1),
      0 < (if a + b + d = N then wg a * wg b * wg d else 0) := by
    by_contra hnone
    push_neg at hnone
    have hle0 : rep3_wt N wg ≤ 0 :=
      Finset.sum_nonpos fun a ha => Finset.sum_nonpos fun b hb =>
        Finset.sum_nonpos fun d hd => hnone a ha b hb d hd
    linarith
  obtain ⟨p₁, hp₁_r, p₂, hp₂_r, p₃, hp₃_r, hterm_pos⟩ := hex_triple
  have hsum_eq : p₁ + p₂ + p₃ = N := by
    by_contra hne
    rw [if_neg hne] at hterm_pos
    exact lt_irrefl 0 hterm_pos
  rw [if_pos hsum_eq] at hterm_pos
  have hwg_nn (p : ℕ) : 0 ≤ wg p := by
    dsimp only [wg]
    by_cases hmem : p ∈ {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p}
    · rw [Set.indicator_of_mem hmem]
      have := Real.log_natCast_nonneg p
      positivity
    · rw [Set.indicator_of_notMem hmem]
  have hwg_pos_of_mem : ∀ p : ℕ, p ≤ N → 0 < wg p →
      p ∈ Finset.Icc 2 N ∧ p.Prime ∧ ∃ n ∈ Finset.Icc 2 N, ⌊(n : ℝ) ^ c⌋₊ = p := by
    intro p hpN hppos
    have hmem : p ∈ {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p} := by
      by_contra hnot
      dsimp only [wg] at hppos
      rw [Set.indicator_of_notMem hnot] at hppos
      exact lt_irrefl 0 hppos
    obtain ⟨hpr, j, hj0, hjfl⟩ := hmem
    rw [h1g_eq] at hjfl
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      rw [hj1, Nat.cast_one, Real.one_rpow] at hjfl
      have : p = 1 := by simpa only [Nat.floor_one] using hjfl.symm
      rw [this] at hpr
      exact Nat.not_prime_one hpr
    have hjN : j ≤ N := by
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      have hpow : (j : ℝ) ≤ (j : ℝ) ^ c := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hjR hc1.le
      have hjle : j ≤ ⌊(j : ℝ) ^ c⌋₊ := Nat.le_floor hpow
      omega
    exact ⟨mem_Icc.mpr ⟨hpr.two_le, hpN⟩, hpr, j, mem_Icc.mpr ⟨hj2, hjN⟩, hjfl⟩
  have hp1_pos : 0 < wg p₁ := by
    by_contra hle
    have h0 : wg p₁ = 0 := le_antisymm (not_lt.mp hle) (hwg_nn p₁)
    rw [h0, zero_mul, zero_mul] at hterm_pos
    exact lt_irrefl 0 hterm_pos
  have hp2_pos : 0 < wg p₂ := by
    by_contra hle
    have h0 : wg p₂ = 0 := le_antisymm (not_lt.mp hle) (hwg_nn p₂)
    rw [h0, mul_zero, zero_mul] at hterm_pos
    exact lt_irrefl 0 hterm_pos
  have hp3_pos : 0 < wg p₃ := by
    by_contra hle
    have h0 : wg p₃ = 0 := le_antisymm (not_lt.mp hle) (hwg_nn p₃)
    rw [h0, mul_zero] at hterm_pos
    exact lt_irrefl 0 hterm_pos
  obtain ⟨hp1_icc, hp1_pr, hn1⟩ := hwg_pos_of_mem p₁ (Nat.lt_succ_iff.mp (mem_range.mp hp₁_r)) hp1_pos
  obtain ⟨hp2_icc, hp2_pr, hn2⟩ := hwg_pos_of_mem p₂ (Nat.lt_succ_iff.mp (mem_range.mp hp₂_r)) hp2_pos
  obtain ⟨hp3_icc, hp3_pr, hn3⟩ := hwg_pos_of_mem p₃ (Nat.lt_succ_iff.mp (mem_range.mp hp₃_r)) hp3_pos
  exact ⟨p₁, hp1_icc, p₂, hp2_icc, p₃, hp3_icc, hp1_pr, hp2_pr, hp3_pr, hsum_eq, hn1, hn2, hn3⟩

end

end KumchevPSVinogradovAux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.Kumchev1997PiatetskiShapiroVinogradov53over50 : (letI := Classical.propDecidable;
∀ c : ℝ, 1 < c → c < (53 : ℝ) / 50 →
  ∃ N₀ : ℕ, 9 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → N % 2 = 1 →
      ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
        p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ + p₂ + p₃ = N ∧
        (∃ n₁ ∈ Finset.Icc 2 N, ⌊(n₁ : ℝ) ^ c⌋₊ = p₁) ∧
        (∃ n₂ ∈ Finset.Icc 2 N, ⌊(n₂ : ℝ) ^ c⌋₊ = p₂) ∧
        (∃ n₃ ∈ Finset.Icc 2 N, ⌊(n₃ : ℝ) ^ c⌋₊ = p₃)) :=
  KumchevPSVinogradovAux.kumchev_main
