import Mathlib
import Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts.Core

namespace R06Correct

open Filter Ref06Proj

section

variable {ι J : Type*} [Fintype ι] [Fintype J]

theorem signing_transfer (ξ : ι → ℝ) (v : J → ι → ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) {B D U δ : ℝ}
    (hξ : ∀ i, |ξ i| = 1) (hB : 0 ≤ B) (hv : ∀ j i, |v j i| ≤ B)
    (hD : (∑ i, project E ξ i ^ 2) ≤ D)
    (hU : ∀ j, |∑ i, ξ i * (v j i - project E (v j) i)| ≤ U)
    (hd : 0 < δ) (hu : δ ≤ 1) :
    let k := δ * (Fintype.card ι : ℝ) + Real.sqrt (Fintype.card ι) * Real.sqrt D
    ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧ (∑ i, |σ i - ξ i| ≤ 2 * k) ∧
      ∀ j, |∑ i, σ i * v j i| ≤ U + B * D / δ +
        3 * B * Real.sqrt (k * Real.log (4 * (Fintype.card J : ℝ) + 4)) := by
  let c := correction δ ξ (project E ξ)
  have hs : ∀ i, |ξ i| ≤ 1 := fun i => (hξ i).le
  have hz (i : ι) : correction 1 ξ (project E ξ) i = 0 := by
    norm_num [correction, clamp]
  have hm : ∑ i, |c i - ξ i| ≤
      δ * (Fintype.card ι : ℝ) + Real.sqrt (Fintype.card ι) * Real.sqrt D := by
    rcases hu.eq_or_lt with he | ht
    · unfold c
      rw [he]
      simp only [hz, zero_sub, abs_neg, hξ, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · exact (correction_move hd ht hs (project E ξ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD)
          (Real.sqrt_nonneg _)))
  have hc (j : J) : |∑ i, c i * v j i| ≤ U + B * D / δ := by
    rcases hu.eq_or_lt with he | ht
    · have hD0 : 0 ≤ D := (Finset.sum_nonneg fun i _ => sq_nonneg (project E ξ i)).trans hD
      have hU0 := (abs_nonneg _).trans (hU j)
      unfold c
      rw [he]
      simp only [hz, zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
    · refine (correction_test hd ht hs (project E ξ) (v j) (hv j)).trans ?_
      rw [residual_identity]
      exact add_le_add (hU j) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD hB) hd.le)
  obtain ⟨σ, hσ, hmσ, htσ⟩ := Ref06Round.biased_rounding_strong c ξ v
    (correction_abs _ _ _) hξ hm hB hv
  refine ⟨σ, hσ, hmσ, fun j => ?_⟩
  have he : (∑ i, σ i * v j i) = (∑ i, c i * v j i) + ∑ i, (σ i - c i) * v j i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hc j) (htσ j))

theorem signing_transfer_nonempty [Nonempty ι] (ξ : ι → ℝ) (v : J → ι → ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) {B D U δ : ℝ}
    (hξ : ∀ i, |ξ i| = 1) (hv : ∀ j i, |v j i| ≤ B)
    (hD : (∑ i, project E ξ i ^ 2) ≤ D)
    (hU : ∀ j, |∑ i, ξ i * (v j i - project E (v j) i)| ≤ U)
    (hd : 0 < δ) (hu : δ ≤ 1) :
    let k := δ * (Fintype.card ι : ℝ) + Real.sqrt (Fintype.card ι) * Real.sqrt D
    ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧ (∑ i, |σ i - ξ i| ≤ 2 * k) ∧
      ∀ j, |∑ i, σ i * v j i| ≤ U + B * D / δ +
        3 * B * Real.sqrt (k * Real.log (4 * (Fintype.card J : ℝ) + 4)) := by
  by_cases hj : Nonempty J
  · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    obtain ⟨j⟩ := hj
    exact signing_transfer ξ v E hξ ((abs_nonneg _).trans (hv j i)) hv hD hU hd hu
  · have : IsEmpty J := not_nonempty_iff.mp hj
    refine ⟨ξ, hξ, ?_, fun j => isEmptyElim j⟩
    simp only [sub_self, abs_zero, Finset.sum_const_zero]
    positivity

end

private theorem movement {x m : ℝ} (hx1 : 1 ≤ x) (hbig : 8 ≤ x ^ (0.01 : ℝ))
    (hm : m ≤ x) :
    2 * (x ^ (-0.4 : ℝ) * m + Real.sqrt m * Real.sqrt (x ^ (0.08 : ℝ))) ≤
      x ^ (0.61 : ℝ) := by
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have ha : x ^ (-0.4 : ℝ) * m ≤ x ^ (0.6 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hx.le (-0.4))).trans_eq ?_
    rw [← Real.rpow_add_one hx.ne', show (-0.4 : ℝ) + 1 = 0.6 by norm_num]
  have hb : Real.sqrt m * Real.sqrt (x ^ (0.08 : ℝ)) ≤ x ^ (0.6 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm)
      (Real.sqrt_nonneg (x ^ (0.08 : ℝ)))).trans ?_
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  calc
    _ ≤ 2 * (x ^ (0.6 : ℝ) + x ^ (0.6 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num)
    _ = 4 * x ^ (0.6 : ℝ) := by ring
    _ ≤ x ^ (0.01 : ℝ) * x ^ (0.6 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hbig]) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, show (0.01 : ℝ) + 0.6 = 0.61 by norm_num]

private theorem log_bound {x n : ℝ} (hx8 : 8 ≤ x) (hbig : 8 ≤ x ^ (0.01 : ℝ))
    (hl : Real.log x ≤ x ^ (0.005 : ℝ)) (hn0 : 0 ≤ n) (hn : n ≤ x ^ 6) :
    Real.log (4 * n + 4) ≤ x ^ (0.015 : ℝ) := by
  have hx1 : 1 ≤ x := by linarith only [hx8]
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h6 : 1 ≤ x ^ 6 := one_le_pow₀ hx1
  have h7 : 4 * n + 4 ≤ x ^ 7 := by
    rw [show x ^ 7 = x * x ^ 6 by ring]
    linarith only [hn, h6, mul_le_mul_of_nonneg_right hx8 (zero_le_one.trans h6)]
  calc
    _ ≤ Real.log (x ^ 7) := Real.log_le_log (by positivity) h7
    _ = 7 * Real.log x := by rw [Real.log_pow]; norm_num
    _ ≤ x ^ (0.01 : ℝ) * x ^ (0.005 : ℝ) := mul_le_mul (by linarith only [hbig])
      hl (Real.log_nonneg hx1) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, show (0.01 : ℝ) + 0.005 = 0.015 by norm_num]

private theorem test_bound {x n k : ℝ} (hx8 : 8 ≤ x) (hbig : 8 ≤ x ^ (0.01 : ℝ))
    (hl : Real.log x ≤ x ^ (0.005 : ℝ)) (hn0 : 0 ≤ n) (hn : n ≤ x ^ 6)
    (hk : k ≤ x ^ (0.61 : ℝ)) :
    Real.sqrt x + (Real.log x) ^ 3 * x ^ (0.08 : ℝ) / x ^ (-0.4 : ℝ) +
      3 * (Real.log x) ^ 3 * Real.sqrt (k * Real.log (4 * n + 4)) ≤ 3 * Real.sqrt x := by
  have hx1 : 1 ≤ x := by linarith only [hx8]
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hB : (Real.log x) ^ 3 ≤ x ^ (0.015 : ℝ) := by
    refine (pow_le_pow_left₀ (Real.log_nonneg hx1) hl 3).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx.le, show (0.005 : ℝ) * (↑(3 : ℕ) : ℝ) = 0.015 by norm_num]
  have he : (Real.log x) ^ 3 * x ^ (0.08 : ℝ) / x ^ (-0.4 : ℝ) ≤ Real.sqrt x := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB
      (Real.rpow_nonneg hx.le (0.08 : ℝ))) (Real.rpow_nonneg hx.le (-0.4 : ℝ))).trans ?_
    rw [← Real.rpow_add hx, ← Real.rpow_sub hx, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h3 : 3 * (Real.log x) ^ 3 ≤ x ^ (0.025 : ℝ) := by
    refine (mul_le_mul (show 3 ≤ x ^ (0.01 : ℝ) by linarith only [hbig]) hB
      (pow_nonneg (Real.log_nonneg hx1) _) (Real.rpow_nonneg hx.le _)).trans_eq ?_
    rw [← Real.rpow_add hx, show (0.01 : ℝ) + 0.015 = 0.025 by norm_num]
  have hL0 : 0 ≤ Real.log (4 * n + 4) := Real.log_nonneg (by linarith only [hn0])
  have hL := log_bound hx8 hbig hl hn0 hn
  have hf : 3 * (Real.log x) ^ 3 * Real.sqrt (k * Real.log (4 * n + 4)) ≤ Real.sqrt x := by
    refine (mul_le_mul h3 (Real.sqrt_le_sqrt (mul_le_mul hk hL hL0
      (Real.rpow_nonneg hx.le _))) (Real.sqrt_nonneg _) (Real.rpow_nonneg hx.le _)).trans ?_
    rw [← Real.rpow_add hx, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le,
      ← Real.rpow_add hx, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  linarith only [he, hf]

theorem eventually_signing_transfer :
    ∀ᶠ N : ℕ in atTop, ∀ {ι J : Type*} [Fintype ι] [Fintype J],
      Fintype.card ι ≤ N → Fintype.card J ≤ N ^ 6 →
      ∀ (ξ : ι → ℝ) (v : J → ι → ℝ) (E : Submodule ℝ (EuclideanSpace ℝ ι)),
      (∀ i, |ξ i| = 1) → (∀ j i, |v j i| ≤ (Real.log N) ^ 3) →
      (∑ i, project E ξ i ^ 2) ≤ (N : ℝ) ^ (0.08 : ℝ) →
      (∀ j, |∑ i, ξ i * (v j i - project E (v j) i)| ≤ Real.sqrt N) →
      ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧ (∑ i, |σ i - ξ i| ≤ (N : ℝ) ^ (0.61 : ℝ)) ∧
        ∀ j, |∑ i, σ i * v j i| ≤ 3 * Real.sqrt N := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (eventually_ge_atTop (8 : ℝ)),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 0.01 by norm_num)).eventually
      (eventually_ge_atTop (8 : ℝ))),
    hcast.eventually ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.005 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num))] with N h8 hbig hl
  intro ι J _ _ hι hJ ξ v E hξ hv hD hU
  have h1 : 1 ≤ (N : ℝ) := by linarith only [h8]
  have hp : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one h1
  change ‖Real.log (N : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (0.005 : ℝ)‖ at hl
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hl
  have hd := Real.rpow_pos_of_pos hp (-0.4)
  have hu := Real.rpow_le_one_of_one_le_of_nonpos h1 (show (-0.4 : ℝ) ≤ 0 by norm_num)
  obtain ⟨σ, hσ, hm, ht⟩ := signing_transfer ξ v E hξ
    (pow_nonneg (Real.log_nonneg h1) 3) hv hD hU hd hu
  have hm' := movement h1 hbig (show (Fintype.card ι : ℝ) ≤ (N : ℝ) by exact_mod_cast hι)
  have hJ' : (Fintype.card J : ℝ) ≤ (N : ℝ) ^ 6 := by exact_mod_cast hJ
  refine ⟨σ, hσ, hm.trans hm', fun j => (ht j).trans ?_⟩
  refine test_bound h8 hbig hl (Nat.cast_nonneg _) hJ' ?_
  linarith only [hm', Real.rpow_nonneg hp.le (0.61 : ℝ)]

end R06Correct

namespace R06LinearTail

open Finset
open Ref06Proj (sign project residual_min residual_identity)
open scoped Classical

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_exp_sign (a : ι → ℝ) (t : ℝ) :
    (∑ ξ : ι → Bool, Real.exp (t * ∑ i, sign ξ i * a i)) =
      (Fintype.card (ι → Bool) : ℝ) * ∏ i, Real.cosh (t * a i) := by
  let f (i : ι) (b : Bool) := Real.exp (t * ((if b then 1 else -1 : ℝ) * a i))
  have hf (i : ι) : (∑ b, f i b) = 2 * Real.cosh (t * a i) := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp [f]
    ring
  calc
    _ = ∑ ξ : ι → Bool, ∏ i, f i (ξ i) := by
      refine sum_congr rfl fun ξ _ => ?_
      rw [mul_sum, Real.exp_sum]
      rfl
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum (κ := fun _ : ι => Bool) f).symm
    _ = _ := by
      simp only [hf, prod_mul_distrib, prod_const, card_univ]
      rw [Fintype.card_fun]
      simp

theorem sum_exp_sign_le (a : ι → ℝ) (t : ℝ) {D : ℝ} (ha : (∑ i, a i ^ 2) ≤ D) :
    (∑ ξ : ι → Bool, Real.exp (t * ∑ i, sign ξ i * a i)) ≤
      (Fintype.card (ι → Bool) : ℝ) * Real.exp (t ^ 2 * D / 2) := by
  have hprod (s : Finset ι) :
      (∏ i ∈ s, Real.cosh (t * a i)) ≤ Real.exp (∑ i ∈ s, (t * a i) ^ 2 / 2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left ih (Real.cosh_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le)
  rw [sum_exp_sign]
  refine mul_le_mul_of_nonneg_left ((hprod univ).trans (Real.exp_le_exp.mpr ?_)) (by positivity)
  simp only [mul_pow, ← sum_div, ← mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) (by norm_num)

theorem indicator_mul_exp_le (x U t : ℝ) (ht : 0 ≤ t) :
    (if U < |x| then (1 : ℝ) else 0) * Real.exp (t * U) ≤
      Real.exp (t * x) + Real.exp ((-t) * x) := by
  split
  next hx =>
    rw [one_mul]
    rcases lt_abs.mp hx with h | h
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [neg_mul, ← mul_neg]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  next => rw [zero_mul]; positivity

theorem linear_tail (a : ι → ℝ) {D U : ℝ} (ha : (∑ i, a i ^ 2) ≤ D)
    (hD : 0 < D) (hU : 0 < U) :
    (∑ ξ : ι → Bool, if U < |∑ i, sign ξ i * a i| then (1 : ℝ) else 0) ≤
      (Fintype.card (ι → Bool) : ℝ) * 2 * Real.exp (-(U ^ 2) / (2 * D)) := by
  let t := U / D
  let X (ξ : ι → Bool) := ∑ i, sign ξ i * a i
  have ht : 0 ≤ t := (div_pos hU hD).le
  have he : t ^ 2 * D / 2 = -(U ^ 2) / (2 * D) + t * U := by
    unfold t
    field_simp
    ring
  have hn := sum_exp_sign_le a (-t) ha
  rw [neg_sq] at hn
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (t * U))
  rw [sum_mul]
  calc
    _ ≤ ∑ ξ : ι → Bool, (Real.exp (t * X ξ) + Real.exp ((-t) * X ξ)) :=
      sum_le_sum fun ξ _ => indicator_mul_exp_le (X ξ) U t ht
    _ ≤ (Fintype.card (ι → Bool) : ℝ) * Real.exp (t ^ 2 * D / 2) +
        (Fintype.card (ι → Bool) : ℝ) * Real.exp (t ^ 2 * D / 2) := by
      rw [sum_add_distrib]
      exact add_le_add (sum_exp_sign_le a t ha) hn
    _ = _ := by rw [he, Real.exp_add]; ring

theorem tail_union_bound {Ω : Type*} [Fintype Ω] (T : Finset τ) (f : Ω → τ → ℝ)
    (U M : ℝ) (hf : ∀ j ∈ T, (∑ ξ, if U < |f ξ j| then (1 : ℝ) else 0) ≤ M) :
    (∑ ξ, if ∃ j ∈ T, U < |f ξ j| then (1 : ℝ) else 0) ≤ (T.card : ℝ) * M := by
  calc
    _ ≤ ∑ ξ, ∑ j ∈ T, if U < |f ξ j| then (1 : ℝ) else 0 := by
      refine sum_le_sum fun ξ _ => ?_
      have hp (j : τ) (_ : j ∈ T) : 0 ≤ (if U < |f ξ j| then (1 : ℝ) else 0) := by
        split <;> norm_num
      by_cases h : ∃ j ∈ T, U < |f ξ j|
      · rw [ite_eq_left h]
        obtain ⟨j, hj, hgt⟩ := h
        simpa only [ite_eq_left hgt] using single_le_sum hp hj
      · rw [ite_eq_right h]
        exact sum_nonneg hp
    _ ≤ ∑ _j ∈ T, M := by rw [sum_comm]; exact sum_le_sum hf
    _ = _ := by simp

theorem linear_tail_union (T : Finset τ) (a : τ → ι → ℝ) {D U : ℝ}
    (ha : ∀ j ∈ T, (∑ i, a j i ^ 2) ≤ D) (hD : 0 < D) (hU : 0 < U) :
    (∑ ξ : ι → Bool, if ∃ j ∈ T, U < |∑ i, sign ξ i * a j i| then (1 : ℝ) else 0) ≤
      (T.card : ℝ) * ((Fintype.card (ι → Bool) : ℝ) * 2 * Real.exp (-(U ^ 2) / (2 * D))) :=
  tail_union_bound T (fun (ξ : ι → Bool) j => ∑ i, sign ξ i * a j i) U _
    fun j hj => linear_tail (a j) (ha j hj) hD hU

variable (E : Submodule ℝ (EuclideanSpace ℝ ι))

theorem projected_tail (v : ι → ℝ) {D U : ℝ}
    (hv : ∃ e : ι → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ι) ∈ E ∧
      (∑ i, (v i - e i) ^ 2) ≤ D) (hD : 0 < D) (hU : 0 < U) :
    (∑ ξ : ι → Bool, if U < |∑ i, sign ξ i * (v i - project E v i)| then (1 : ℝ) else 0) ≤
      (Fintype.card (ι → Bool) : ℝ) * 2 * Real.exp (-(U ^ 2) / (2 * D)) := by
  obtain ⟨e, he, hsq⟩ := hv
  exact linear_tail (fun i => v i - project E v i) ((residual_min E v e he).trans hsq) hD hU

theorem projected_tail_union (T : Finset τ) (v : τ → ι → ℝ) {D U : ℝ}
    (hv : ∀ j ∈ T, ∃ e : ι → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ι) ∈ E ∧
      (∑ i, (v j i - e i) ^ 2) ≤ D) (hD : 0 < D) (hU : 0 < U) :
    (∑ ξ : ι → Bool, if ∃ j ∈ T, U < |∑ i, sign ξ i * (v j i - project E (v j) i)|
      then (1 : ℝ) else 0) ≤
      (T.card : ℝ) * ((Fintype.card (ι → Bool) : ℝ) * 2 * Real.exp (-(U ^ 2) / (2 * D))) :=
  tail_union_bound T (fun (ξ : ι → Bool) j => ∑ i, sign ξ i * (v j i - project E (v j) i)) U _
    fun j hj => projected_tail E (v j) (hv j hj) hD hU

theorem residual_tail (v : ι → ℝ) {D U : ℝ}
    (hv : ∃ e : ι → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ι) ∈ E ∧
      (∑ i, (v i - e i) ^ 2) ≤ D) (hD : 0 < D) (hU : 0 < U) :
    (∑ ξ : ι → Bool, if U < |∑ i, (sign ξ i - project E (sign ξ) i) * v i| then (1 : ℝ) else 0) ≤
      (Fintype.card (ι → Bool) : ℝ) * 2 * Real.exp (-(U ^ 2) / (2 * D)) := by
  simp_rw [residual_identity E]
  exact projected_tail E v hv hD hU

theorem residual_tail_union (T : Finset τ) (v : τ → ι → ℝ) {D U : ℝ}
    (hv : ∀ j ∈ T, ∃ e : ι → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ι) ∈ E ∧
      (∑ i, (v j i - e i) ^ 2) ≤ D) (hD : 0 < D) (hU : 0 < U) :
    (∑ ξ : ι → Bool, if ∃ j ∈ T, U < |∑ i, (sign ξ i - project E (sign ξ) i) * v j i|
      then (1 : ℝ) else 0) ≤
      (T.card : ℝ) * ((Fintype.card (ι → Bool) : ℝ) * 2 * Real.exp (-(U ^ 2) / (2 * D))) := by
  simp_rw [residual_identity E]
  exact projected_tail_union E T v hv hD hU

end R06LinearTail

namespace R06PairTail

open Finset Ref06Max
open scoped BigOperators

noncomputable section

theorem exp_pair_le (s x y C : ℝ) (hx : x ^ 2 ≤ C ^ 2) :
    Real.exp (s * (x + y)) + Real.exp (s * (-x + y)) ≤
      2 * Real.exp ((s * C) ^ 2 / 2) * Real.exp (s * y) := by
  rw [mul_add, mul_add, mul_neg, Real.exp_add, Real.exp_add, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h : Real.cosh (s * x) ≤ Real.exp ((s * C) ^ 2 / 2) := by
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_pow, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg s)) (by norm_num)
  rw [Real.cosh_eq] at h
  linarith only [h]

theorem pairs_mgf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι × ι → ℝ) (l : List (ι × ι)) (hl : l.Pairwise apart)
    (hd : ∀ p ∈ l, p.1 ≠ p.2) (C s : ℝ) (hc : ∀ p ∈ l, |c p| ≤ C) :
    (𝔼 w, Real.exp (s * (l.map (step c w)).sum)) ≤
      Real.exp ((l.length : ℝ) * ((s * C) ^ 2 / 2)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.forall_mem_cons] at hd hc
    let X := fun w => (l.map (step c w)).sum
    let P := fun i => i = p.1
    have hsym : (𝔼 w, Real.exp (s * (step c w p + X w))) =
        𝔼 w, Real.exp (s * (-step c w p + X w)) := by
      apply Fintype.expect_equiv (flipAt P)
      intro w
      have h₁ : X (flipAt P w) = X w := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro q hq
        simp [step, flipAt_apply, P, (hl.1 q hq).1.symm, (hl.1 q hq).2.1.symm]
      have h₂ : step c (flipAt P w) p = -step c w p := by
        simp [step, flipAt_apply, P, hd.1.symm, rad_not]
      rw [h₁, h₂, neg_neg]
    have hh : (𝔼 w, Real.exp (s * (step c w p + X w))) +
        (𝔼 w, Real.exp (s * (-step c w p + X w))) ≤
        2 * Real.exp ((s * C) ^ 2 / 2) * Real.exp ((l.length : ℝ) * ((s * C) ^ 2 / 2)) := by
      rw [← expect_add_distrib]
      calc
        _ ≤ 𝔼 w, 2 * Real.exp ((s * C) ^ 2 / 2) * Real.exp (s * X w) := by
          apply expect_le_expect
          intro w _
          apply exp_pair_le
          rw [step_sq]
          exact sq_le_sq.mpr (hc.1.trans (le_abs_self _))
        _ ≤ _ := by
          rw [← mul_expect]
          exact mul_le_mul_of_nonneg_left (ih hl.2 hd.2 hc.2) (by positivity)
    rw [← hsym] at hh
    dsimp only [X] at hh
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, Real.exp_add]
    linarith only [hh]

theorem tail_of_mgf {Ω : Type*} [Fintype Ω] (F X : Ω → ℝ) (B U V : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (habs : ∀ w, |F w| ≤ B + |X w|)
    (hm : ∀ s : ℝ, (𝔼 w, Real.exp (s * X w)) ≤ Real.exp (V * s ^ 2 / 2)) :
    (𝔼 w, if U + B ≤ |F w| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(U ^ 2) / (2 * V)) := by
  let s := U / V
  have hs : 0 ≤ s := div_nonneg hU hV
  have he : V * s ^ 2 / 2 - s * U = -(U ^ 2) / (2 * V) := by
    by_cases hz : V = 0
    · simp [s, hz]
    · unfold s
      field_simp
      <;> ring
  rw [← he, Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), expect_mul]
  calc
    _ ≤ 𝔼 w, (Real.exp (s * X w) + Real.exp (-s * X w)) := by
      apply expect_le_expect
      intro w _
      split
      · rename_i h
        rw [one_mul]
        have ht : U ≤ |X w| := by linarith only [h, habs w]
        rcases le_total 0 (X w) with hx | hx
        · rw [abs_of_nonneg hx] at ht
          exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hs)).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
        · rw [abs_of_nonpos hx] at ht
          rw [neg_mul, ← mul_neg]
          exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hs)).trans
            (le_add_of_nonneg_left (Real.exp_pos _).le)
      · rw [zero_mul]
        positivity
    _ ≤ _ := by
      rw [expect_add_distrib, two_mul]
      exact add_le_add (hm s) (by simpa only [neg_sq] using hm (-s))

def paired {ι : Type*} (c : ι × ι → ℝ) (p : ι × ι) : ℝ := c p + c p.swap

theorem fiber_split (W : Finset ℕ) (c : ↥W × ↥W → ℝ) (t : ℕ) (w : ↥W → Bool) :
    (∑ p ∈ fiber W t, step c w p) = (∑ p ∈ center W t, step c w p) +
      ∑ p ∈ outer W t, step (paired c) w p := by
  have he : (∑ p ∈ fiber W t, step c w p) = ∑ p ∈ fiber W t, step c w p.swap := by
    apply sum_equiv (Equiv.prodComm _ _)
    · intro p; simp [fiber, Nat.add_comm]
    · intro p _; rfl
  have hp : ∀ p, step (paired c) w p = step c w p + step c w p.swap := by
    intro p
    simp only [step, paired, Prod.fst_swap, Prod.snd_swap]
    ring
  have hs : ∀ p, step (paired c) w p = step (paired c) w p.swap := by
    intro p
    rw [hp, hp, Prod.swap_swap, add_comm]
  have hf : (∑ p ∈ fiber W t, step (paired c) w p) = 2 * ∑ p ∈ fiber W t, step c w p := by
    simp_rw [hp]
    rw [sum_add_distrib, ← he, two_mul]
  have hc : (∑ p ∈ center W t, step (paired c) w p) = 2 * ∑ p ∈ center W t, step c w p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p h
    have heq : p.1 = p.2 := Subtype.ext (mem_filter.mp h).2
    have hswap : p.swap = p := Prod.ext heq.symm heq
    rw [hp, hswap, two_mul]
  have h := split_fiber W t _ hs
  rw [hf, hc] at h
  linarith only [h]

theorem center_bound (W : Finset ℕ) (c : ↥W × ↥W → ℝ) (t : ℕ) (w : ↥W → Bool)
    (B : ℝ) (hB : 0 ≤ B) (hc : ∀ p ∈ fiber W t, |c p| ≤ B) :
    |∑ p ∈ center W t, step c w p| ≤ B := by
  have hn : ((center W t).card : ℝ) ^ 2 = ((center W t).card : ℝ) := by
    simpa using center_sq W t (fun _ => 1)
  have hle : ((center W t).card : ℝ) ≤ 1 := by
    nlinarith only [hn, sq_nonneg (((center W t).card : ℝ) - 1)]
  calc
    _ ≤ ∑ p ∈ center W t, |step c w p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ center W t, B := by
      apply sum_le_sum
      intro p hp
      exact (sq_le_sq.mp (step_sq c w p).le).trans (hc p (mem_filter.mp hp).1)
    _ = ((center W t).card : ℝ) * B := by simp
    _ ≤ B := mul_le_of_le_one_left hB hle

theorem outer_card (W : Finset ℕ) (t : ℕ) : (outer W t).card ≤ W.card := by
  apply card_le_card_of_injOn (fun p => p.1.val)
  · exact fun p _ => p.1.property
  · intro p hp q hq he
    have h₁ := (mem_filter.mp (mem_filter.mp hp).1).2
    have h₂ := (mem_filter.mp (mem_filter.mp hq).1).2
    change p.1.val = q.1.val at he
    exact Prod.ext (Subtype.ext he) (Subtype.ext (by omega))

theorem fiber_tail (W : Finset ℕ) (c : ↥W × ↥W → ℝ) (t : ℕ) (B U : ℝ)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hc : ∀ p ∈ fiber W t, |c p| ≤ B) :
    (𝔼 w, if U + B ≤ |∑ p ∈ fiber W t, step c w p| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(U ^ 2) / (8 * (W.card : ℝ) * B ^ 2)) := by
  obtain ⟨l, hl, hn, _⟩ := order_pairs (outer W t)
  have hd : ∀ p ∈ l, p.1 ≠ p.2 := fun p hp he =>
    (outer_mem hl hp).2.ne (congrArg Subtype.val he)
  have hb : ∀ p ∈ l, |paired c p| ≤ 2 * B := by
    intro p hp
    have h := (outer_mem hl hp).1
    have h₁ : p ∈ fiber W t := mem_filter.mpr ⟨mem_univ _, h⟩
    have h₂ : p.swap ∈ fiber W t := mem_filter.mpr ⟨mem_univ _, (Nat.add_comm _ _).trans h⟩
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hc p h₁) (hc _ h₂))
  have hcard : l.length ≤ W.card := by
    rw [← List.toFinset_card_of_nodup hn, hl]
    exact outer_card W t
  let X := fun w => (l.map (step (paired c) w)).sum
  let V := 4 * (W.card : ℝ) * B ^ 2
  have hV : 2 * V = 8 * (W.card : ℝ) * B ^ 2 := by unfold V; ring
  rw [← hV]
  refine tail_of_mgf _ X B U V hU (by unfold V; positivity) ?_ ?_
  · intro w
    dsimp only [X]
    rw [fiber_split, ← List.sum_toFinset _ hn, hl]
    exact (abs_add_le _ _).trans (add_le_add (center_bound W c t w B hB hc) le_rfl)
  · intro s
    refine (pairs_mgf (paired c) l (outer_apart hl hn) hd (2 * B) s hb).trans ?_
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (W.card : ℝ) * ((s * (2 * B)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by unfold V; ring

def reflection (W : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) (w : ↥W → Bool) : ℝ :=
  ∑ n ∈ W, if n ≤ t ∧ t - n ∈ W then
    a n * signed W (fun _ => 1) w n * signed W (fun _ => 1) w (t - n) else 0

theorem reflection_eq_fiber (W : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) (w : ↥W → Bool) :
    reflection W a t w = ∑ p ∈ fiber W t, step (fun p => a p.1.val) w p := by
  unfold reflection
  rw [← sum_filter]
  symm
  apply sum_bij (fun p _ => p.1.val)
  · intro p hp
    have ht := (mem_filter.mp hp).2
    have he : t - p.1.val = p.2.val := by omega
    exact mem_filter.mpr ⟨p.1.property, by omega, he.symm ▸ p.2.property⟩
  · intro p hp q hq he
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hq).2
    exact Prod.ext (Subtype.ext he) (Subtype.ext (by omega))
  · intro n hn
    obtain ⟨hnW, hnt, hmW⟩ := mem_filter.mp hn
    refine ⟨(⟨n, hnW⟩, ⟨t-n, hmW⟩), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, Nat.add_sub_of_le hnt⟩
  · intro p hp
    have ht := (mem_filter.mp hp).2
    rw [show t - p.1.val = p.2.val by omega]
    simp [step, signed, p.1.property, p.2.property]

theorem reflection_tail (W : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) (B U : ℝ)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (ha : ∀ n ∈ W, |a n| ≤ B) :
    (𝔼 w, if U + B ≤ |reflection W a t w| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(U ^ 2) / (8 * (W.card : ℝ) * B ^ 2)) := by
  simp_rw [reflection_eq_fiber]
  exact fiber_tail W (fun p => a p.1.val) t B U hB hU fun p _ => ha _ p.1.property

theorem corr_tail (W : Finset ℕ) (a : ℕ → ℝ) (I : Finset ℕ) (t : ℕ) (L U : ℝ)
    (hU : 0 ≤ U) (ha : ∀ n ∈ W, |a n| ≤ L) :
    (𝔼 w, if U + L ^ 2 ≤ |corr W a w I t| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(U ^ 2) / (8 * (W.card : ℝ) * L ^ 4)) := by
  let c := fun p : ↥W × ↥W => if p.1.val ∈ I ∧ p.2.val ∈ I then wt W a p else 0
  have he : ∀ w, corr W a w I t = ∑ p ∈ fiber W t, step c w p := by
    intro w
    apply sum_congr rfl
    intro p _
    simp only [step, c]
    split <;> simp
  simp_rw [he]
  rw [show L ^ 4 = (L ^ 2) ^ 2 by ring]
  refine fiber_tail W c t (L ^ 2) U (sq_nonneg _) hU ?_
  intro p _
  dsimp only [c]
  split
  · rw [wt, abs_mul, pow_two]
    exact mul_le_mul (ha _ p.1.property) (ha _ p.2.property) (abs_nonneg _)
      ((abs_nonneg _).trans (ha _ p.1.property))
  · rw [abs_zero]; exact sq_nonneg _

theorem reflection_union {ι : Type*} (W : Finset ℕ) (J : Finset ι)
    (a : ι → ℕ → ℝ) (t : ι → ℕ) (B U : ℝ) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (ha : ∀ j ∈ J, ∀ n ∈ W, |a j n| ≤ B) :
    (𝔼 w, if ∃ j ∈ J, U + B ≤ |reflection W (a j) (t j) w| then (1 : ℝ) else 0) ≤
      (J.card : ℝ) * (2 * Real.exp (-(U ^ 2) / (8 * (W.card : ℝ) * B ^ 2))) := by
  classical
  let f := fun (w : ↥W → Bool) j =>
    if U + B ≤ |reflection W (a j) (t j) w| then (1 : ℝ) else 0
  have hn : ∀ w j, 0 ≤ f w j := by intro w j; dsimp only [f]; split <;> norm_num
  calc
    _ ≤ 𝔼 w, ∑ j ∈ J, f w j := by
      apply expect_le_expect
      intro w _
      split
      · rename_i h
        obtain ⟨j, hj, hh⟩ := h
        calc
          (1 : ℝ) = ∑ k ∈ ({j} : Finset ι), f w k := by
            rw [sum_singleton]
            simp only [f, ite_eq_left hh]
          _ ≤ ∑ k ∈ J, f w k := sum_le_sum_of_subset_of_nonneg
            (singleton_subset_iff.mpr hj) fun k _ _ => hn w k
      · exact sum_nonneg fun j _ => hn w j
    _ = ∑ j ∈ J, 𝔼 w, f w j := expect_sum_comm _ _ _
    _ ≤ ∑ _j ∈ J, 2 * Real.exp (-(U ^ 2) / (8 * (W.card : ℝ) * B ^ 2)) :=
      sum_le_sum fun j hj => reflection_tail W (a j) (t j) B U hB hU (ha j hj)
    _ = _ := by simp

theorem exists_reflections {ι : Type*} (W : Finset ℕ) (J : Finset ι)
    (a : ι → ℕ → ℝ) (t : ι → ℕ) (B U : ℝ) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (ha : ∀ j ∈ J, ∀ n ∈ W, |a j n| ≤ B)
    (hsmall : (J.card : ℝ) * (2 * Real.exp (-(U ^ 2) / (8 * (W.card : ℝ) * B ^ 2))) < 1) :
    ∃ w : ↥W → Bool, ∀ j ∈ J, |reflection W (a j) (t j) w| < U + B := by
  by_contra! h
  have h₁ : (1 : ℝ) ≤
      𝔼 w, if ∃ j ∈ J, U + B ≤ |reflection W (a j) (t j) w| then (1 : ℝ) else 0 := by
    calc
      (1 : ℝ) = 𝔼 _w : ↥W → Bool, (1 : ℝ) := (Fintype.expect_const _).symm
      _ ≤ _ := expect_le_expect fun w _ => by rw [ite_eq_left (h w)]
  exact (not_lt_of_ge h₁) ((reflection_union W J a t B U hB hU ha).trans_lt hsmall)

end

end R06PairTail

namespace R06CRT

open Finset TwinR06Trunc
noncomputable section

theorem card_modEq_close (a b r : ℕ) {L : ℕ} (hL : 0 < L) :
    |(((Ioc a b).filter fun n => Nat.ModEq L n r).card : ℝ) - ((b - a : ℕ) : ℝ) / L| < 1 := by
  by_cases hab : a ≤ b
  · let u : ℚ := ((a : ℚ) - r) / L
    let v : ℚ := ((b : ℚ) - r) / L
    have huv : u ≤ v := div_le_div_of_nonneg_right
      (sub_le_sub (Nat.cast_le.mpr hab) le_rfl) (by positivity)
    have hc := Nat.Ioc_filter_modEq_card a b hL r
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono huv))] at hc
    have hc' : (((Ioc a b).filter fun n => Nat.ModEq L n r).card : ℚ) =
        (⌊v⌋ : ℚ) - (⌊u⌋ : ℚ) := by exact_mod_cast hc
    have hlen : ((b - a : ℕ) : ℚ) / L = v - u := by
      dsimp [u, v]
      rw [Nat.cast_sub hab, ← sub_div, sub_sub_sub_cancel_right]
    have hq : |(((Ioc a b).filter fun n => Nat.ModEq L n r).card : ℚ) -
        ((b - a : ℕ) : ℚ) / L| < 1 := by
      rw [hc', hlen, abs_lt]
      constructor <;> linarith only [Int.floor_le u, Int.floor_le v,
        Int.lt_floor_add_one u, Int.lt_floor_add_one v]
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div, Rat.cast_one]
      using (Rat.cast_lt (K := ℝ)).mpr hq
  · have hba := (not_le.mp hab).le
    simp [Ioc_eq_empty_of_le hba, Nat.sub_eq_zero_of_le hba]

theorem card_modEq_exact (M r : ℕ) {L : ℕ} (hL : 0 < L) (hLM : L ∣ M) :
    (((Icc 1 M).filter fun n => Nat.ModEq L n r).card : ℝ) = (M : ℝ) / L := by
  have hI : Icc 1 M = Ioc 0 M := by
    ext n
    rw [mem_Icc, mem_Ioc]
    omega
  obtain ⟨k, hk⟩ := hLM
  have hdiv : (M : ℝ) / L = k := by
    rw [hk, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  have h := card_modEq_close 0 M r hL
  rw [Nat.sub_zero, hdiv] at h
  rw [hI, hdiv]
  by_contra hne
  have hz : (((Ioc 0 M).filter fun n => Nat.ModEq L n r).card : ℤ) - (k : ℤ) ≠ 0 := by
    intro he
    exact hne (by exact_mod_cast sub_eq_zero.mp he)
  exact h.not_ge (by exact_mod_cast Int.one_le_abs hz)

theorem pair_count_close (a b r : ℕ) {d e M : ℕ} (hM : 0 < M) (hd : d ∣ M) (he : e ∣ M) :
    |(((Ioc a b).filter fun n => d ∣ n ∧ Nat.ModEq e n r).card : ℝ) - ((b - a : ℕ) : ℝ) *
      ((((Icc 1 M).filter fun n => d ∣ n ∧ Nat.ModEq e n r).card : ℝ) / M)| ≤ 1 := by
  by_cases hs : ∃ x : ℕ, d ∣ x ∧ Nat.ModEq e x r
  · obtain ⟨x, hx, hx'⟩ := hs
    have hx0 := Nat.modEq_zero_iff_dvd.mpr hx
    have hf (s : Finset ℕ) : (s.filter fun n => d ∣ n ∧ Nat.ModEq e n r) =
        (s.filter fun n => Nat.ModEq (d.lcm e) n x) := by
      refine filter_congr fun n _ => ?_
      rw [← Nat.modEq_and_modEq_iff_modEq_lcm, ← Nat.modEq_zero_iff_dvd]
      exact and_congr ⟨fun h => h.trans hx0.symm, fun h => h.trans hx0⟩
        ⟨fun h => h.trans hx'.symm, fun h => h.trans hx'⟩
    have hL := Nat.lcm_pos (Nat.pos_of_dvd_of_pos hd hM) (Nat.pos_of_dvd_of_pos he hM)
    rw [hf, hf, card_modEq_exact M x hL (Nat.lcm_dvd hd he), div_right_comm,
      div_self (by positivity : (M : ℝ) ≠ 0), ← mul_div_assoc, mul_one]
    exact (card_modEq_close a b x hL).le
  · have hf (s : Finset ℕ) : (s.filter fun n => d ∣ n ∧ Nat.ModEq e n r) = ∅ :=
      filter_eq_empty_iff.mpr fun n _ hn => hs ⟨n, hn⟩
    rw [hf, hf]
    simp

def smallDivs (P : ℕ) (D : ℝ) : Finset ℕ := P.divisors.filter fun d => (d : ℝ) ≤ D

def hits (s : Finset ℕ) (f : ℕ → ℕ) (d e : ℕ) : ℝ :=
  ((s.filter fun n => d ∣ n ∧ e ∣ f n).card : ℝ)

def coeff (d e : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)

theorem smallDivs_card_le (P : ℕ) {D : ℝ} (hD : 0 ≤ D) : ((smallDivs P D).card : ℝ) ≤ D := by
  have hs : smallDivs P D ⊆ Icc 1 ⌊D⌋₊ := by
    intro d hd
    obtain ⟨hd, hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor hle⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hD)

theorem abs_coeff_le (d e : ℕ) : |coeff d e| ≤ 1 := by
  have h (m : ℕ) : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
  rw [coeff, abs_mul]
  simpa only [one_mul] using mul_le_mul (h d) (h e) (abs_nonneg _) zero_le_one

theorem sum_expand (s : Finset ℕ) (f : ℕ → ℕ) (P Q : ℕ) (D E : ℝ) :
    (∑ n ∈ s, trunc P D n * trunc Q E (f n)) =
      ∑ d ∈ smallDivs P D, ∑ e ∈ smallDivs Q E, hits s f d e * coeff d e := by
  unfold trunc smallDivs
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [hits, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : d ∣ n <;> by_cases he : e ∣ f n <;> simp [hd, he, coeff]

def sameClass (a b M e : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∃ r : ℕ, (∀ n ∈ Ioc a b, e ∣ f n ↔ Nat.ModEq e n r) ∧
    (∀ n ∈ Icc 1 M, e ∣ g n ↔ Nat.ModEq e n r)

theorem term_bound {a b M d e : ℕ} {f g : ℕ → ℕ} (hM : 0 < M) (hd : d ∣ M) (he : e ∣ M)
    (hfg : sameClass a b M e f g) :
    |hits (Ioc a b) f d e * coeff d e - ((b - a : ℕ) : ℝ) *
      (hits (Icc 1 M) g d e * coeff d e / M)| ≤ 1 := by
  obtain ⟨r, hf, hg⟩ := hfg
  have hs (s : Finset ℕ) (k : ℕ → ℕ) (hk : ∀ n ∈ s, e ∣ k n ↔ Nat.ModEq e n r) :
      hits s k d e = ((s.filter fun n => d ∣ n ∧ Nat.ModEq e n r).card : ℝ) := by
    have heq : (s.filter fun n => d ∣ n ∧ e ∣ k n) =
        (s.filter fun n => d ∣ n ∧ Nat.ModEq e n r) :=
      filter_congr fun n hn => and_congr Iff.rfl (hk n hn)
    rw [hits, heq]
  have hh : |hits (Ioc a b) f d e - ((b - a : ℕ) : ℝ) * (hits (Icc 1 M) g d e / M)| ≤ 1 := by
    rw [hs _ _ hf, hs _ _ hg]
    exact pair_count_close a b r hM hd he
  rw [mul_div_right_comm, ← mul_assoc, ← sub_mul, abs_mul]
  simpa only [one_mul] using mul_le_mul hh (abs_coeff_le d e) (abs_nonneg _) zero_le_one

theorem sum_trunc_pair_approx {P Q M a b : ℕ} {D E : ℝ} {f g : ℕ → ℕ}
    (hM : 0 < M) (hP : P ∣ M) (hQ : Q ∣ M) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hfg : ∀ e : ℕ, e ∣ Q → sameClass a b M e f g) :
    |(∑ n ∈ Ioc a b, trunc P D n * trunc Q E (f n)) - ((b - a : ℕ) : ℝ) *
      ((∑ n ∈ Icc 1 M, trunc P D n * trunc Q E (g n)) / M)| ≤ D * E := by
  rw [sum_expand, sum_expand]
  simp_rw [sum_div, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ smallDivs P D, ∑ _e ∈ smallDivs Q E, (1 : ℝ) := by
      refine sum_le_sum fun d hd => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun e he => ?_
      have hdP := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have heQ := (Nat.mem_divisors.mp (mem_filter.mp he).1).1
      exact term_bound hM (hdP.trans hP) (heQ.trans hQ) (hfg e heQ)
    _ = ((smallDivs P D).card : ℝ) * ((smallDivs Q E).card : ℝ) := by simp
    _ ≤ D * E := mul_le_mul (smallDivs_card_le P hD) (smallDivs_card_le Q hE) (by positivity) hD

theorem sum_trunc_reflected_approx {P Q a b t : ℕ} {D : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hD : 1 ≤ D) (hb : b ≤ t) :
    |(∑ n ∈ Ioc a b, trunc P D n * trunc Q D (t - n)) - ((b - a : ℕ) : ℝ) *
      ((∑ n ∈ Icc 1 (P * Q), trunc P D n * trunc Q D (t + P * Q - n)) /
        ((P * Q : ℕ) : ℝ))| ≤ D ^ 2 := by
  rw [sq]
  have hD0 := zero_le_one.trans hD
  refine sum_trunc_pair_approx (f := fun n => t - n) (g := fun n => t + P * Q - n)
    (Nat.mul_pos hP hQ) (Nat.dvd_mul_right P Q) (Nat.dvd_mul_left Q P) hD0 hD0 ?_
  intro e he
  refine ⟨t, fun n hn => (Nat.modEq_iff_dvd' ((mem_Ioc.mp hn).2.trans hb)).symm, ?_⟩
  intro n hn
  have hnt : n ≤ t + P * Q := (mem_Icc.mp hn).2.trans (Nat.le_add_left _ _)
  have ht : Nat.ModEq e (t + P * Q) t := by
    simpa only [Nat.add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (he.trans (Nat.dvd_mul_left Q P))).add_left t
  exact (Nat.modEq_iff_dvd' hnt).symm.trans ⟨fun h => h.trans ht, fun h => h.trans ht.symm⟩

theorem sum_trunc_shift_approx (k : ℕ) {P Q a b : ℕ} {D : ℝ}
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hD : 1 ≤ D) :
    |(∑ n ∈ Ioc a b, trunc P D n * trunc Q D (n + k)) - ((b - a : ℕ) : ℝ) *
      ((∑ n ∈ Icc 1 (P * Q), trunc P D n * trunc Q D (n + k)) /
        ((P * Q : ℕ) : ℝ))| ≤ D ^ 2 := by
  rw [sq]
  have hD0 := zero_le_one.trans hD
  refine sum_trunc_pair_approx (f := fun n => n + k) (g := fun n => n + k)
    (Nat.mul_pos hP hQ) (Nat.dvd_mul_right P Q) (Nat.dvd_mul_left Q P) hD0 hD0 ?_
  intro e he
  have hr : Nat.ModEq e (k * Q - k + k) 0 := by
    rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hQ), Nat.modEq_zero_iff_dvd]
    exact he.trans (Nat.dvd_mul_left Q k)
  have h (n : ℕ) : e ∣ n + k ↔ Nat.ModEq e n (k * Q - k) := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hn => Nat.ModEq.add_right_cancel' k (hn.trans hr.symm),
      fun hn => (hn.add_right k).trans hr⟩
  exact ⟨k * Q - k, fun n _ => h n, fun n _ => h n⟩

end
end R06CRT

namespace R06Density

open Finset TwinR06Trunc
noncomputable section

theorem sum_range_cast {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    (∑ n ∈ range m, f n) = ∑ x : ZMod m, f x := by
  refine sum_bij' (fun n _ => (n : ZMod m)) (fun x _ => x.val)
    (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr (ZMod.val_lt x)) ?_
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  intro n hn
  exact (ZMod.val_natCast m n).trans (Nat.mod_eq_of_lt (mem_range.mp hn))

theorem sum_range_crt {a b : ℕ} [NeZero a] [NeZero b] (hc : a.Coprime b)
    (f : ZMod a → ℝ) (g : ZMod b → ℝ) :
    (∑ n ∈ range (a * b), f n * g n) =
      (∑ n ∈ range a, f n) * ∑ n ∈ range b, g n := by
  let e := ZMod.chineseRemainder hc
  let F := fun x : ZMod a × ZMod b => f x.1 * g x.2
  calc
    _ = ∑ n ∈ range (a * b), F (e n) := by
      simp only [F, map_natCast, Prod.fst_natCast, Prod.snd_natCast]
    _ = ∑ x : ZMod (a * b), F (e x) := sum_range_cast (fun x => F (e x))
    _ = ∑ x : ZMod a × ZMod b, F x := Equiv.sum_comp e.toEquiv F
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_range_cast f, sum_range_cast g, sum_mul]
      simp only [F, mul_sum]

theorem sum_range_prime_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (f : (p : ℕ) → ZMod p → ℝ) :
    (∑ n ∈ range (∏ p ∈ s, p), ∏ p ∈ s, f p n) =
      ∏ p ∈ s, ∑ n ∈ range p, f p n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have pp := hs p (mem_insert_self p s)
    have ps : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    let m := ∏ q ∈ s, q
    have hm : 0 < m := prod_pos fun q hq => (ps q hq).pos
    let _ : NeZero p := ⟨pp.ne_zero⟩
    let _ : NeZero m := ⟨hm.ne'⟩
    have hc : p.Coprime m := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes pp (ps q hq)).mpr (fun e => hp (e ▸ hq))
    let g := fun x : ZMod m => ∏ q ∈ s, f q x.val
    have hg (n : ℕ) : g n = ∏ q ∈ s, f q n := by
      refine prod_congr rfl fun q hq => congrArg (f q) ?_
      rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
      exact Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    simp only [prod_insert hp]
    rw [← ih ps]
    simpa only [hg] using sum_range_crt hc (f p) g

theorem mean_period {m N : ℕ} (hN : 0 < N) (hd : m ∣ N) (f : ℕ → ℝ)
    (hf : ∀ k n : ℕ, f (m * k + n) = f n) :
    (∑ n ∈ Icc 1 N, f n) / (N : ℝ) = (∑ n ∈ range m, f n) / (m : ℝ) := by
  obtain ⟨k, rfl⟩ := hd
  have hf0 : f (m * k) = f 0 := by simpa using hf k 0
  have hI : (∑ n ∈ Icc 1 (m * k), f n) = ∑ n ∈ range (m * k), f n := by
    have h := sum_range_succ' f (m * k)
    rw [sum_range_succ, hf0] at h
    rw [show Icc 1 (m * k) = Ico 1 (m * k + 1) by ext n; simp,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simpa only [add_comm 1] using (add_right_cancel h).symm
  have hr (l : ℕ) : (∑ n ∈ range (m * l), f n) = (l : ℝ) * ∑ n ∈ range m, f n := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [hf, Nat.cast_succ, add_mul, one_mul]
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; simp [h] at hN)
  rw [hI, hr, Nat.cast_mul, mul_comm (m : ℝ), mul_div_mul_left _ _ hk]

theorem mean_prime_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {N : ℕ} (hN : 0 < N) (hd : (∏ p ∈ s, p) ∣ N) (f : (p : ℕ) → ZMod p → ℝ) :
    (∑ n ∈ Icc 1 N, ∏ p ∈ s, f p n) / (N : ℝ) =
      ∏ p ∈ s, (∑ n ∈ range p, f p n) / (p : ℝ) := by
  have hf (k n : ℕ) : (∏ p ∈ s, f p ((∏ q ∈ s, q) * k + n : ℕ)) = ∏ p ∈ s, f p n := by
    refine prod_congr rfl fun p hp => congrArg (f p) ?_
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_prod_of_mem (fun q : ℕ => q) hp)
    rw [Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
  rw [mean_period hN hd (fun n => ∏ p ∈ s, f p n) hf, sum_range_prime_prod hs,
    Nat.cast_prod, prod_div_distrib]

def avoid {p : ℕ} (b : Finset (ZMod p)) (x : ZMod p) : ℝ := if x ∈ b then 0 else 1

theorem mean_avoid {p : ℕ} (hp : 0 < p) (b : Finset (ZMod p)) :
    (∑ n ∈ range p, avoid b n) / (p : ℝ) = 1 - (b.card : ℝ) / p := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have h : (∑ x : ZMod p, avoid b x) = (p : ℝ) - b.card := by
    apply eq_sub_iff_add_eq.mpr
    have hc : (b.card : ℝ) = ∑ x : ZMod p, if x ∈ b then (1 : ℝ) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp
    rw [hc, ← sum_add_distrib]
    calc
      _ = ∑ _x : ZMod p, (1 : ℝ) := by
        refine sum_congr rfl fun x _ => ?_
        unfold avoid
        split <;> simp
      _ = _ := by simp [ZMod.card]
  rw [sum_range_cast, h, sub_div, div_self (Nat.cast_ne_zero.mpr hp.ne')]

theorem crt_mean {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {N : ℕ} (hN : 0 < N) (hd : (∏ p ∈ s, p) ∣ N) (b : (p : ℕ) → Finset (ZMod p)) :
    (∑ n ∈ Icc 1 N, ∏ p ∈ s, avoid (b p) n) / (N : ℝ) =
      ∏ p ∈ s, (1 - ((b p).card : ℝ) / p) := by
  rw [mean_prime_prod hs hN hd (fun p => avoid (b p))]
  exact prod_congr rfl fun p hp => mean_avoid (hs p hp).pos (b p)

def banned (s t : Finset ℕ) (a : (p : ℕ) → ZMod p) (p : ℕ) : Finset (ZMod p) :=
  (if p ∈ s then {0} else ∅) ∪ (if p ∈ t then {a p} else ∅)

def forbidden (s t : Finset ℕ) (u p : ℕ) : ℝ :=
  if p ∈ s ∩ t then (if p ∣ u then 1 else 2) else 1

def density (s t : Finset ℕ) (u : ℕ) : ℝ := ∏ p ∈ s ∪ t, (1 - forbidden s t u p / p)

theorem mem_banned {s t : Finset ℕ} {a : (p : ℕ) → ZMod p} {p : ℕ} {x : ZMod p} :
    x ∈ banned s t a p ↔ (p ∈ s ∧ x = 0) ∨ (p ∈ t ∧ x = a p) := by
  by_cases h : p ∈ s <;> by_cases k : p ∈ t <;> simp [banned, h, k]

theorem card_banned {s t : Finset ℕ} {a : (p : ℕ) → ZMod p} {u p : ℕ}
    (ha : ∀ q ∈ t, a q = 0 ↔ q ∣ u) (hp : p ∈ s ∪ t) :
    ((banned s t a p).card : ℝ) = forbidden s t u p := by
  by_cases h : p ∈ s
  · by_cases k : p ∈ t
    · by_cases d : p ∣ u
      · simp [banned, forbidden, h, k, d, (ha p k).mpr d]
      · have ne : (0 : ZMod p) ≠ a p := Ne.symm (mt (ha p k).mp d)
        simp [banned, forbidden, h, k, d, card_pair ne]
    · simp [banned, forbidden, h, k]
  · have k := (mem_union.mp hp).resolve_left h
    simp [banned, forbidden, h, k]

theorem rough_pair {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) (a : (p : ℕ) → ZMod p) (n m : ℕ)
    (hm : ∀ p ∈ t, p ∣ m ↔ (n : ZMod p) = a p) :
    rough (∏ p ∈ s, p) n * rough (∏ p ∈ t, p) m =
      ∏ p ∈ s ∪ t, avoid (banned s t a p) n := by
  have good : ((∏ p ∈ s, p).Coprime n ∧ (∏ p ∈ t, p).Coprime m) ↔
      ∀ p ∈ s ∪ t, (n : ZMod p) ∉ banned s t a p := by
    rw [Nat.coprime_prod_left_iff, Nat.coprime_prod_left_iff]
    constructor
    · rintro ⟨h, k⟩ p _ hp
      rcases mem_banned.mp hp with ⟨hp, e⟩ | ⟨hp, e⟩
      · exact (hs p hp).coprime_iff_not_dvd.mp (h p hp) ((ZMod.natCast_eq_zero_iff n p).mp e)
      · exact (ht p hp).coprime_iff_not_dvd.mp (k p hp) ((hm p hp).mpr e)
    · intro h
      constructor
      · intro p hp
        apply (hs p hp).coprime_iff_not_dvd.mpr
        exact fun d => h p (mem_union_left _ hp) (mem_banned.mpr
          (Or.inl ⟨hp, (ZMod.natCast_eq_zero_iff n p).mpr d⟩))
      · intro p hp
        apply (ht p hp).coprime_iff_not_dvd.mpr
        exact fun d => h p (mem_union_right _ hp) (mem_banned.mpr (Or.inr ⟨hp, (hm p hp).mp d⟩))
  rw [rough, rough, ite_mul, one_mul, zero_mul, ← ite_and]
  symm
  split
  · next h =>
      refine prod_eq_one fun p hp => ?_
      simp only [avoid, good.mp h p hp, ite_false]
  · next h =>
      have he := mt good.mpr h
      push Not at he
      obtain ⟨p, hp, hb⟩ := he
      apply prod_eq_zero hp
      simp only [avoid, hb, ite_true]

theorem rough_mean {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) {P Q : ℕ} (hP : P = ∏ p ∈ s, p) (hQ : Q = ∏ p ∈ t, p)
    (u : ℕ) (a : (p : ℕ) → ZMod p) (m : ℕ → ℕ) (ha : ∀ p ∈ t, a p = 0 ↔ p ∣ u)
    (hm : ∀ n ∈ Icc 1 (P * Q), ∀ p ∈ t, p ∣ m n ↔ (n : ZMod p) = a p) :
    (∑ n ∈ Icc 1 (P * Q), rough P n * rough Q (m n)) / ((P * Q : ℕ) : ℝ) =
      density s t u := by
  have hN : 0 < P * Q := by
    rw [hP, hQ]
    exact Nat.mul_pos (prod_pos fun p hp => (hs p hp).pos) (prod_pos fun p hp => (ht p hp).pos)
  have hd : (∏ p ∈ s ∪ t, p) ∣ P * Q := by
    rw [hP, hQ, ← prod_union_inter]
    exact dvd_mul_right _ _
  have hst : ∀ p ∈ s ∪ t, Nat.Prime p := fun p hp => (mem_union.mp hp).elim (hs p) (ht p)
  calc
    _ = (∑ n ∈ Icc 1 (P * Q), ∏ p ∈ s ∪ t, avoid (banned s t a p) n) / ((P * Q : ℕ) : ℝ) := by
      congr 1
      refine sum_congr rfl fun n hn => ?_
      rw [hP, hQ]
      exact rough_pair hs ht a n (m n) (hm n hn)
    _ = _ := by
      rw [crt_mean hst hN hd (banned s t a)]
      refine prod_congr rfl fun p hp => ?_
      rw [card_banned ha hp]

theorem reflected_mean {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) {P Q : ℕ} (hP : P = ∏ p ∈ s, p) (hQ : Q = ∏ p ∈ t, p)
    (u : ℕ) :
    (∑ n ∈ Icc 1 (P * Q), rough P n * rough Q (u + P * Q - n)) / ((P * Q : ℕ) : ℝ) =
      density s t u := by
  refine rough_mean hs ht hP hQ u (fun p => (u : ZMod p)) (fun n => u + P * Q - n)
    (fun p _ => ZMod.natCast_eq_zero_iff u p) ?_
  intro n hn p hp
  have hle := (mem_Icc.mp hn).2.trans (Nat.le_add_left (P * Q) u)
  have hd : p ∣ Q := hQ.symm ▸ dvd_prod_of_mem (fun q : ℕ => q) hp
  have hz := (ZMod.natCast_eq_zero_iff (P * Q) p).mpr (dvd_mul_of_dvd_right hd P)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_add, hz, add_zero, sub_eq_zero]
  exact eq_comm

theorem shifted_mean {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) {P Q : ℕ} (hP : P = ∏ p ∈ s, p) (hQ : Q = ∏ p ∈ t, p)
    (u : ℕ) :
    (∑ n ∈ Icc 1 (P * Q), rough P n * rough Q (n + u)) / ((P * Q : ℕ) : ℝ) =
      density s t u := by
  refine rough_mean hs ht hP hQ u (fun p => -(u : ZMod p)) (fun n => n + u) ?_ ?_
  · intro p _
    rw [neg_eq_zero, ZMod.natCast_eq_zero_iff]
  · intro n _ p _
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]

theorem twin_mean {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) {P Q : ℕ} (hP : P = ∏ p ∈ s, p) (hQ : Q = ∏ p ∈ t, p) :
    (∑ n ∈ Icc 1 (P * Q), rough P n * rough Q (n + 2)) / ((P * Q : ℕ) : ℝ) =
      density s t 2 := shifted_mean hs ht hP hQ 2

def V (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - 1 / (p : ℝ))

def localFactor (u p : ℕ) : ℝ :=
  if p ∣ u then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2

def singular (s : Finset ℕ) (u : ℕ) : ℝ := ∏ p ∈ s, localFactor u p

theorem V_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < V s := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  have h : 1 < (p : ℝ) := by exact_mod_cast (hs p hp).one_lt
  exact (div_lt_one (by linarith : 0 < (p : ℝ))).mpr h

theorem density_eq {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (u : ℕ) :
    density s t u = V s * V t * singular (s ∩ t) u := by
  unfold density V singular
  rw [← prod_union_inter, mul_assoc, ← prod_mul_distrib]
  have he := prod_ite_mem (s ∪ t) (s ∩ t) (fun p => (1 - 1 / (p : ℝ)) * localFactor u p)
  rw [inter_eq_right.mpr inter_subset_union] at he
  rw [← he, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  unfold forbidden
  by_cases hp : p ∈ s ∩ t
  · rw [if_pos hp, if_pos hp]
    have h : 1 < (p : ℝ) := by exact_mod_cast (hs p (mem_inter.mp hp).1).one_lt
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold localFactor
    by_cases hd : p ∣ u <;> simp only [hd, if_true, if_false] <;> field_simp <;> ring
  · rw [if_neg hp, if_neg hp, mul_one]

theorem density_div {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) (u : ℕ) :
    density s t u / (V s * V t) = singular (s ∩ t) u := by
  rw [density_eq hs, mul_div_cancel_left₀ _ (mul_pos (V_pos hs) (V_pos ht)).ne']

theorem singular_eq {w : Finset ℕ} (hw : ∀ p ∈ w, Nat.Prime p) (h2 : 2 ∈ w) (u : ℕ) :
    singular w u = if Even u then
      (2 * ∏ p ∈ w.filter (2 < ·), (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
        ∏ p ∈ (w.filter (2 < ·)).filter (· ∣ u), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      else 0 := by
  have he : w.erase 2 = w.filter (2 < ·) := by
    ext p
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hne, hp⟩
      exact ⟨hp, lt_of_le_of_ne (hw p hp).two_le (Ne.symm hne)⟩
    · rintro ⟨hp, h⟩
      exact ⟨h.ne', hp⟩
  rw [singular, ← mul_prod_erase w (localFactor u) h2, he]
  by_cases h : Even u
  · have hd := even_iff_two_dvd.mp h
    have htwo : localFactor u 2 = 2 := by norm_num [localFactor, hd]
    rw [if_pos h, htwo, mul_assoc, prod_filter (fun p => p ∣ u), ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    unfold localFactor
    by_cases d : p ∣ u
    · rw [if_pos d, if_pos d]
      have hlt : 2 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp
      ring
    · rw [if_neg d, if_neg d, mul_one]
  · have hd := mt even_iff_two_dvd.mpr h
    have htwo : localFactor u 2 = 0 := by norm_num [localFactor, hd]
    rw [if_neg h, htwo, zero_mul]

end
end R06Density

namespace R06Growth

open Filter Finset Real
open scoped Topology

noncomputable section

def primes (z : ℝ) : Finset ℕ := (Icc 2 ⌊z⌋₊).filter Nat.Prime

def V (z : ℝ) : ℝ := ∏ p ∈ primes z, (1 - 1 / (p : ℝ))

def cut (N : ℕ) : ℝ := Real.exp (2 * Real.log N * Real.sqrt (Real.log (Real.log (Real.log N))) / Real.log (Real.log N))

lemma logTop : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma loglogTop : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
  tendsto_log_atTop.comp logTop

lemma logloglogTop : Tendsto (fun N : ℕ => log (log (log N))) atTop atTop :=
  tendsto_log_atTop.comp loglogTop

theorem log_rpow_le_cut (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, (Real.log N) ^ A ≤ cut N := by
  filter_upwards [logTop.eventually_gt_atTop 0, loglogTop.eventually_gt_atTop 0,
    logloglogTop.eventually_ge_atTop 1,
    ((tendsto_exp_div_pow_atTop 2).comp loglogTop).eventually_ge_atTop A] with N hn hl ht h
  change A ≤ exp (log (log N)) / log (log N) ^ 2 at h
  rw [exp_log hn, le_div_iff₀ (by positivity)] at h
  have hs : 1 ≤ sqrt (log (log (log N))) :=
    (le_sqrt zero_le_one (zero_le_one.trans ht)).2 (by simpa using ht)
  rw [rpow_def_of_pos hn, cut, exp_le_exp, le_div_iff₀ hl]
  calc
    _ = A * log (log N) ^ 2 := by ring
    _ ≤ log N := h
    _ ≤ _ := by nlinarith only [hn, mul_le_mul_of_nonneg_left hs hn.le]

lemma tendsto_cut : Tendsto cut atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [logTop.eventually_ge_atTop b, log_rpow_le_cut 1] with N h k
  exact h.trans (by simpa only [rpow_one] using k)

lemma log_cut_le_mul (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, log (cut N) ≤ c * log N := by
  filter_upwards [logTop.eventually_gt_atTop 0, loglogTop.eventually_gt_atTop 0,
    (tendsto_sqrt_atTop.comp loglogTop).eventually_ge_atTop (2 / c)] with N hn hl h
  change 2 / c ≤ sqrt (log (log N)) at h
  rw [div_le_iff₀ hc] at h
  have hh : 2 * sqrt (log (log (log N))) ≤ c * log (log N) := by
    calc
      _ ≤ 2 * sqrt (log (log N)) :=
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt (log_le_self hl.le)) (by norm_num)
      _ ≤ sqrt (log (log N)) * c * sqrt (log (log N)) :=
        mul_le_mul_of_nonneg_right h (sqrt_nonneg _)
      _ = c * log (log N) := by rw [mul_comm _ c, mul_assoc, ← sq, sq_sqrt hl.le]
  rw [cut, log_exp, div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right hh hn.le]

lemma primes_eq (z : ℝ) : primes z = Nat.primesLE ⌊z⌋₊ := by
  ext p
  rw [primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

lemma V_pos (z : ℝ) : 0 < V z := by
  unfold V
  refine Finset.prod_pos fun p hp => ?_
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))

-- Mertens product limit: PrimeDistributionChebyshev (lixiang90).
lemma tendsto_log_mul_V : Tendsto (fun z : ℝ => log z * V z) atTop
    (𝓝 (exp (-eulerMascheroniConstant))) := by
  simpa only [V, primes_eq, one_div] using
    AnalyticNumberTheory.PrimeDistribution.mertens_third_theorem_tendsto

theorem inv_V_cut_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 0 < V (cut N) ∧ (V (cut N))⁻¹ ≤ c * Real.log N := by
  let b := exp (-eulerMascheroniConstant) / 2
  have hb : 0 < b := half_pos (exp_pos _)
  have hb' : b < exp (-eulerMascheroniConstant) := half_lt_self (exp_pos _)
  filter_upwards [(tendsto_log_mul_V.comp tendsto_cut).eventually_const_lt hb',
    log_cut_le_mul (c * b) (mul_pos hc hb)] with N h hle
  change b < log (cut N) * V (cut N) at h
  refine ⟨V_pos _, le_of_mul_le_mul_left ?_ hb⟩
  calc
    b * (V (cut N))⁻¹ ≤ log (cut N) * V (cut N) * (V (cut N))⁻¹ :=
      mul_le_mul_of_nonneg_right h.le (inv_nonneg.mpr (V_pos _).le)
    _ = log (cut N) := by rw [mul_assoc, mul_inv_cancel₀ (V_pos _).ne', mul_one]
    _ ≤ c * b * log N := hle
    _ = b * (c * log N) := by ring

lemma log_window {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ 2 * y) :
    log x ≤ log y + 1 := by
  have k := log_le_log hx h
  rw [log_mul (by norm_num) hy.ne'] at k
  linarith only [k, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h₁ : y ≤ 2 * x) (h₂ : x ≤ 2 * y)
    (hlog : 5 ≤ log y) :
    0 < log x ∧ log y ≤ 2 * log x ∧ log x ≤ 2 * log y ∧
      3 / 4 * log y ≤ log x ∧ log x ≤ 6 / 5 * log y := by
  have hu := log_window hx hy h₂
  have hl := log_window hy hx h₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hu, hl, hlog]

theorem window_rpow_le_cut :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ 2 * X → X ≤ 2 * N →
      (X : ℝ) ^ (Real.sqrt (Real.log (Real.log (Real.log X))) / Real.log (Real.log X)) ≤ cut N := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), logTop.eventually_ge_atTop 5,
    loglogTop.eventually_ge_atTop 5, logloglogTop.eventually_ge_atTop 5] with N hn h₁ h₂ h₃
  intro X hx hy
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hnx : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hx
  have hxn : (X : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hy
  have hx' : 0 < (X : ℝ) := by linarith only [hn', hnx]
  have hN : 0 < log N := by linarith only [h₁]
  have hL : 0 < log (log N) := by linarith only [h₂]
  have hT : 0 < log (log (log N)) := by linarith only [h₃]
  obtain ⟨hX, k₁, k₂, _, hxy⟩ := log_step hx' hn' hnx hxn h₁
  obtain ⟨hB, _, k₃, hlo, _⟩ := log_step hX hN k₁ k₂ h₂
  have hs : sqrt (log (log (log X))) ≤ 5 / 4 * sqrt (log (log (log N))) := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt hT.le]
    linarith only [log_window hB hL k₃, h₃]
  rw [rpow_def_of_pos hx', cut, exp_le_exp, ← mul_div_assoc, div_le_div_iff₀ hB hL]
  calc
    _ ≤ (6 / 5 * log N * (5 / 4 * sqrt (log (log (log N))))) * log (log N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hxy hs (sqrt_nonneg _) (by positivity)) hL.le
    _ = 2 * log N * sqrt (log (log (log N))) * (3 / 4 * log (log N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

end
end R06Growth

namespace R06LabelsTail

variable {ι Ω J : Type*} [Fintype Ω]

theorem single_mgf (q : Ω → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1)
    (X : Ω → ℝ) {B : ℝ} (hX : ∀ a b, |X a - X b| ≤ B) (t : ℝ) :
    (∑ a, q a * Real.exp (t * (X a - ∑ b, q b * X b))) ≤ Real.exp ((t * B) ^ 2 / 2) := by
  let K := fun a b => q a * (q b * Real.exp (t * (X a - X b)))
  have hj : (∑ a, q a * Real.exp (t * (X a - ∑ b, q b * X b))) ≤ ∑ a, ∑ b, K a b := by
    apply Finset.sum_le_sum
    intro a _
    unfold K
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hq a)
    have hc := convexOn_exp.map_sum_le (p := fun b => t * (X a - X b))
      (fun b _ => hq b) hs (fun _ _ => Set.mem_univ _)
    have he : (∑ b, q b * (t * (X a - X b))) = t * (X a - ∑ b, q b * X b) := by
      calc
        _ = ∑ b, t * (q b * (X a - X b)) := Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
        _ = _ := by
          rw [← Finset.mul_sum]
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    simpa only [smul_eq_mul, he] using hc
  have hk : (∑ a, ∑ b, (K a b + K b a)) ≤
      ∑ a, ∑ b, q b * (q a * (2 * Real.exp ((t * B) ^ 2 / 2))) := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    have hc : Real.cosh (t * (X a - X b)) ≤ Real.exp ((t * B) ^ 2 / 2) := by
      refine le_trans (Real.cosh_le_cosh.mpr ?_) (Real.cosh_le_exp_half_sq (t * B))
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hX a b).trans (le_abs_self B)) (abs_nonneg t)
    calc
      _ = q b * (q a * (2 * Real.cosh (t * (X a - X b)))) := by
        unfold K
        rw [Real.cosh_eq, show -(t * (X a - X b)) = t * (X b - X a) by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc (by norm_num)) (hq a)) (hq b)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul] at hk
  rw [show (∑ a, ∑ b, K b a) = ∑ a, ∑ b, K a b from Finset.sum_comm] at hk
  exact hj.trans (by linarith only [hk])

def Bounded (f : (ι → Ω) → ℝ) (B : ℝ) : Prop :=
  ∀ (i : ι) (x y : ι → Ω), (∀ k, k ≠ i → x k = y k) → |f x - f y| ≤ B

variable [DecidableEq ι]

noncomputable def average (p : ι → Ω → ℝ) (i : ι) (f : (ι → Ω) → ℝ) (x : ι → Ω) : ℝ :=
  ∑ a, p i a * f (Function.update x i a)

theorem bounded_average (p : ι → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i, ∑ a, p i a = 1) (i : ι) {f : (ι → Ω) → ℝ} {B : ℝ} (hf : Bounded f B) :
    Bounded (average p i f) B := by
  intro j x y hxy
  unfold average
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, p i a * B := by
      apply Finset.sum_le_sum
      intro a _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp i a)]
      refine mul_le_mul_of_nonneg_left (hf j _ _ ?_) (hp i a)
      intro k hk
      by_cases h : k = i
      · subst k
        simp only [Function.update_self]
      · simp only [Function.update_of_ne h, hxy k hk]
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

variable [Fintype ι]

noncomputable def weight (p : ι → Ω → ℝ) (x : ι → Ω) : ℝ := ∏ i, p i (x i)

noncomputable def expect (p : ι → Ω → ℝ) (f : (ι → Ω) → ℝ) : ℝ :=
  ∑ x, weight p x * f x

omit [DecidableEq ι] [Fintype Ω] in
theorem weight_nonneg {p : ι → Ω → ℝ} (hp : ∀ i a, 0 ≤ p i a) (x : ι → Ω) :
    0 ≤ weight p x := Finset.prod_nonneg fun i _ => hp i (x i)

theorem weight_sum (p : ι → Ω → ℝ) (hs : ∀ i, ∑ a, p i a = 1) :
    ∑ x, weight p x = 1 := by
  simpa [hs, weight] using (Fintype.prod_sum (κ := fun _ : ι => Ω) p).symm

theorem expect_average (p : ι → Ω → ℝ) (hs : ∀ i, ∑ a, p i a = 1)
    (i : ι) (f : (ι → Ω) → ℝ) : expect p (average p i f) = expect p f := by
  let g : ((ι → Ω) × Ω) → ((ι → Ω) × Ω) := fun z => (Function.update z.1 i z.2, z.1 i)
  have hg : Function.Involutive g := by
    intro z
    simp [g, Function.update_idem]
  let e : ((ι → Ω) × Ω) ≃ ((ι → Ω) × Ω) := ⟨g, g, hg, hg⟩
  let K : ((ι → Ω) × Ω) → ℝ := fun z => weight p z.1 * (p i z.2 * f z.1)
  calc
    _ = ∑ z, K (e z) := by
      rw [Fintype.sum_prod_type]
      unfold expect
      apply Finset.sum_congr rfl
      intro x _
      unfold average
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change weight p x * (p i a * f (Function.update x i a)) =
        weight p (Function.update x i a) * (p i (x i) * f (Function.update x i a))
      have he : (∏ j ∈ Finset.univ.erase i, p j (Function.update x i a j)) =
          ∏ j ∈ Finset.univ.erase i, p j (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      unfold weight
      rw [← Finset.mul_prod_erase _ (fun j => p j (x j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j => p j (Function.update x i a j)) (Finset.mem_univ i),
          Function.update_self, he]
      ring
    _ = ∑ z, K z := Equiv.sum_comp e K
    _ = expect p f := by
      rw [Fintype.sum_prod_type]
      simp only [K, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul, expect]

theorem mgf_step (p : ι → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (i : ι) {f : (ι → Ω) → ℝ} {B : ℝ} (hf : Bounded f B) (t : ℝ) :
    expect p (fun x => Real.exp (t * (f x - expect p f))) ≤ Real.exp ((t * B) ^ 2 / 2) *
      expect p (fun x => Real.exp (t * (average p i f x - expect p (average p i f)))) := by
  rw [expect_average p hs i f, ← expect_average p hs i (fun x => Real.exp (t * (f x - expect p f)))]
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_left_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp x)
  have hX : ∀ a b, |f (Function.update x i a) - f (Function.update x i b)| ≤ B := by
    intro a b
    apply hf i
    intro k hk
    simp only [Function.update_of_ne hk]
  have h := single_mgf (p i) (hp i) (hs i) (fun a => f (Function.update x i a)) hX t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply le_of_eq
  unfold average
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_assoc, ← Real.exp_add, ← mul_add, sub_add_sub_cancel]

theorem mgf_on (p : ι → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (s : Finset ι) {f : (ι → Ω) → ℝ} {B : ℝ} (hf : Bounded f B)
    (hd : ∀ x y, (∀ k ∈ s, x k = y k) → f x = f y) (t : ℝ) :
    expect p (fun x => Real.exp (t * (f x - expect p f))) ≤
      Real.exp ((s.card : ℝ) * ((t * B) ^ 2 / 2)) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hc (x : ι → Ω) : expect p f = f x := by
      calc
        _ = ∑ y, weight p y * f x := by
          unfold expect
          apply Finset.sum_congr rfl
          intro y _
          rw [hd y x (by simp)]
        _ = f x := by rw [← Finset.sum_mul, weight_sum p hs, one_mul]
    calc
      _ = ∑ x, weight p x := by
        change (∑ x, weight p x * Real.exp (t * (f x - expect p f))) = _
        apply Finset.sum_congr rfl
        intro x _
        rw [hc x, sub_self, mul_zero, Real.exp_zero, mul_one]
      _ ≤ _ := by simp [weight_sum p hs]
  | @insert i s hi ih =>
    have hd' : ∀ x y, (∀ k ∈ s, x k = y k) → average p i f x = average p i f y := by
      intro x y hxy
      unfold average
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      apply hd
      intro k hk
      by_cases h : k = i
      · subst k
        simp only [Function.update_self]
      · simp only [Function.update_of_ne h, hxy k ((Finset.mem_insert.mp hk).resolve_left h)]
    have h := ih (bounded_average p hp hs i hf) hd'
    refine (mgf_step p hp hs i hf t).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    apply le_of_eq
    congr 1
    ring

theorem mgf (p : ι → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {f : (ι → Ω) → ℝ} {B : ℝ} (hf : Bounded f B) (t : ℝ) :
    expect p (fun x => Real.exp (t * (f x - expect p f))) ≤
      Real.exp ((Fintype.card ι : ℝ) * ((t * B) ^ 2 / 2)) := by
  exact mgf_on p hp hs Finset.univ hf (fun x y h =>
    congrArg f (funext fun k => h k (Finset.mem_univ k))) t

theorem optimal_exponent (N B U : ℝ) (hB : 0 < B) :
    N * ((U / (N * B ^ 2) * B) ^ 2 / 2) - U / (N * B ^ 2) * U = -U ^ 2 / (2 * N * B ^ 2) := by
  by_cases hn : N = 0
  · simp [hn]
  · field_simp
    ring

theorem tail (p : ι → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {f : (ι → Ω) → ℝ} {B U : ℝ} (hB : 0 < B) (hU : 0 < U) (hf : Bounded f B) :
    expect p (fun x => if U < |f x - expect p f| then 1 else 0) ≤
      2 * Real.exp (-U ^ 2 / (2 * (Fintype.card ι : ℝ) * B ^ 2)) := by
  let N := (Fintype.card ι : ℝ)
  let t := U / (N * B ^ 2)
  have ht : 0 ≤ t := by unfold t N; positivity
  let G : ℝ → (ι → Ω) → ℝ := fun u x => Real.exp (u * (f x - expect p f))
  have hg (u : ℝ) : expect p (G u) ≤ Real.exp (N * ((u * B) ^ 2 / 2)) := mgf p hp hs hf u
  have hpt (x : ι → Ω) : (if U < |f x - expect p f| then (1 : ℝ) else 0) * Real.exp (t * U) ≤
      G t x + G (-t) x := by
    unfold G
    split_ifs with h
    · rw [one_mul]
      rcases lt_abs.mp h with h | h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht))
          (Real.exp_pos _).le
      · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
        rw [Real.exp_le_exp, neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left h.le ht
    · rw [zero_mul]
      exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc
    _ ≤ (expect p (G t) + expect p (G (-t))) / Real.exp (t * U) := by
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      unfold expect
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt x) (weight_nonneg hp x)
    _ ≤ (Real.exp (N * ((t * B) ^ 2 / 2)) + Real.exp (N * (((-t) * B) ^ 2 / 2))) /
          Real.exp (t * U) := div_le_div_of_nonneg_right (add_le_add (hg t) (hg (-t))) (Real.exp_pos _).le
    _ = _ := by
      rw [neg_mul, neg_sq, ← two_mul, mul_div_assoc, ← Real.exp_sub]
      exact congrArg (fun z => 2 * Real.exp z) (optimal_exponent N B U hB)

variable [Fintype J]

theorem simultaneous (p : ι → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (F : J → (ι → Ω) → ℝ) {B U : ℝ} (hB : 0 < B) (hU : 0 < U)
    (hF : ∀ (j : J) (i : ι) (x y : ι → Ω), (∀ k, k ≠ i → x k = y k) → |F j x - F j y| ≤ B)
    (hsmall : 2 * (Fintype.card J : ℝ) * Real.exp (-U ^ 2 / (2 * (Fintype.card ι : ℝ) * B ^ 2)) < 1) :
    ∃ x : ι → Ω, ∀ j, |F j x - ∑ y : ι → Ω, (∏ i, p i (y i)) * F j y| ≤ U := by
  let I : J → (ι → Ω) → ℝ := fun j x => if U < |F j x - expect p (F j)| then 1 else 0
  have total : (∑ j, expect p (I j)) < 1 := by
    calc
      _ ≤ ∑ _j : J, 2 * Real.exp (-U ^ 2 / (2 * (Fintype.card ι : ℝ) * B ^ 2)) :=
        Finset.sum_le_sum fun j _ => tail p hp hs (f := F j) hB hU (hF j)
      _ = 2 * (Fintype.card J : ℝ) * Real.exp (-U ^ 2 / (2 * (Fintype.card ι : ℝ) * B ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ < 1 := hsmall
  by_contra hall
  push Not at hall
  apply total.not_ge
  calc
    (1 : ℝ) = ∑ x, weight p x := (weight_sum p hs).symm
    _ ≤ ∑ x, ∑ j, weight p x * I j x := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨j, hj⟩ := hall x
      have hj' : U < |F j x - expect p (F j)| := hj
      have hn : ∀ k ∈ (Finset.univ : Finset J), 0 ≤ weight p x * I k x := by
        intro k _
        exact mul_nonneg (weight_nonneg hp x) (by unfold I; split <;> norm_num)
      simpa only [I, ite_eq_left hj', mul_one] using Finset.single_le_sum hn (Finset.mem_univ j)
    _ = ∑ j, expect p (I j) := Finset.sum_comm

end R06LabelsTail

namespace R06Span

open Finset
noncomputable section

variable {M : ℕ} (W : Finset ℕ) (D : ℕ) (cell : ℕ → Fin M) (w : ℕ → ℝ)

def vec (i : Fin M) (d r : ℕ) : EuclideanSpace ℝ W :=
  WithLp.toLp 2 (fun m : W => if cell m = i ∧ m.val % d = r then w m else 0)

def family (a : Fin M × Fin D × Fin D) : EuclideanSpace ℝ W :=
  vec W cell w a.1 (a.2.1.val + 1) (a.2.2.val % (a.2.1.val + 1))

def E : Submodule ℝ (EuclideanSpace ℝ W) :=
  Submodule.span ℝ (Set.range (family W D cell w))

theorem finrank_le : Module.finrank ℝ (E W D cell w) ≤ M * D ^ 2 := by
  refine (finrank_range_le_card (R := ℝ) (family W D cell w)).trans ?_
  simp [sq]

theorem vec_mem (i : Fin M) {d r : ℕ} (hd : 0 < d) (hD : d ≤ D) (hr : r < d) :
    vec W cell w i d r ∈ E W D cell w := by
  apply Submodule.subset_span
  refine ⟨(i, ⟨d - 1, by omega⟩, ⟨r, by omega⟩), ?_⟩
  simp only [family, Nat.sub_add_cancel hd, Nat.mod_eq_of_lt hr]

theorem eval_sum {α : Type*} (s : Finset α) (v : α → EuclideanSpace ℝ W) (m : W) :
    (∑ a ∈ s, v a) m = ∑ a ∈ s, v a m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; rfl
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; rfl

def part (i : Fin M) (f : W → ℝ) : EuclideanSpace ℝ W :=
  WithLp.toLp 2 (fun m : W => if cell m = i then w m * f m else 0)

theorem mem_of_cells (v : W → ℝ)
    (h : ∀ i : Fin M, ∃ f : W → ℝ, (∀ m : W, cell m = i → v m = w m * f m) ∧
      part W cell w i f ∈ E W D cell w) :
    (WithLp.toLp 2 v : EuclideanSpace ℝ W) ∈ E W D cell w := by
  choose f hf hm using h
  have he : (WithLp.toLp 2 v : EuclideanSpace ℝ W) = ∑ i, part W cell w i (f i) := by
    apply PiLp.ext
    intro m
    rw [eval_sum]
    simp only [part, PiLp.toLp_apply, Fintype.sum_ite_eq]
    exact hf _ m rfl
  rw [he]
  exact (E W D cell w).sum_mem fun i _ => hm i

theorem part_sum_mem {α : Type*} (i : Fin M) (s : Finset α) (f : α → W → ℝ)
    (h : ∀ a ∈ s, part W cell w i (f a) ∈ E W D cell w) :
    part W cell w i (fun m => ∑ a ∈ s, f a m) ∈ E W D cell w := by
  have he : part W cell w i (fun m => ∑ a ∈ s, f a m) = ∑ a ∈ s, part W cell w i (f a) := by
    apply PiLp.ext
    intro m
    rw [eval_sum]
    by_cases hi : cell m = i <;> simp [part, hi, mul_sum]
  rw [he]
  exact (E W D cell w).sum_mem h

theorem part_mem (i : Fin M) (f : W → ℝ) {d : ℕ} (hd : 0 < d) (hD : d ≤ D)
    (hf : ∀ m n : W, cell m = i → cell n = i → Nat.ModEq d m.val n.val → f m = f n) :
    part W cell w i f ∈ E W D cell w := by
  have hx : ∀ r : ℕ, ∃ x : ℝ, ∀ m : W, cell m = i → m.val % d = r → f m = x := by
    intro r
    by_cases hr : ∃ n : W, cell n = i ∧ n.val % d = r
    · obtain ⟨n, hn, hn'⟩ := hr
      exact ⟨f n, fun m hm hm' => hf m n hm hn (hm'.trans hn'.symm)⟩
    · exact ⟨0, fun m hm hm' => (hr ⟨m, hm, hm'⟩).elim⟩
  choose g hg using hx
  have he : part W cell w i f = ∑ r ∈ range d, g r • vec W cell w i d r := by
    apply PiLp.ext
    intro m
    rw [eval_sum]
    simp only [part, vec, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : cell m = i
    · simp only [hi, true_and, ite_true, mul_ite, mul_zero]
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ hd)), hg _ m hi rfl, mul_comm]
    · simp [hi]
  rw [he]
  exact (E W D cell w).sum_mem fun r hr =>
    (E W D cell w).smul_mem _ (vec_mem W D cell w i hd hD (mem_range.mp hr))

theorem periodic_sum_mem {α : Type*} (v : W → ℝ)
    (h : ∀ i : Fin M, ∃ (s : Finset α) (g : α → ℕ → ℝ),
      (∀ m : W, cell m = i → v m = w m * ∑ a ∈ s, g a m) ∧
      (∀ a ∈ s, ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ Function.Periodic (g a) d)) :
    (WithLp.toLp 2 v : EuclideanSpace ℝ W) ∈ E W D cell w := by
  apply mem_of_cells
  intro i
  obtain ⟨s, g, he, hp⟩ := h i
  refine ⟨fun m => ∑ a ∈ s, g a m, he, ?_⟩
  refine part_sum_mem W D cell w i s (fun a m => g a m) ?_
  intro a ha
  obtain ⟨d, hd, hD, hper⟩ := hp a ha
  refine part_mem W D cell w i _ hd hD ?_
  intro m n _ _ hmn
  exact (hper.map_mod_nat m.val).symm.trans
    ((congrArg (g a) (show m.val % d = n.val % d from hmn)).trans (hper.map_mod_nat n.val))

theorem reflected_congr {t m n d e a b : ℕ} {z : ℕ → ℤ}
    (hm : m ≤ t) (hn : n ≤ t)
    (ha : (a : ℤ) = (t : ℤ) - m + z (m % 6))
    (hb : (b : ℤ) = (t : ℤ) - n + z (n % 6))
    (h : Nat.ModEq (6 * (d * e)) m n) :
    m % 6 = n % 6 ∧ (d ∣ t - m ↔ d ∣ t - n) ∧ (e ∣ a ↔ e ∣ b) := by
  have h6 : m % 6 = n % 6 := h.of_dvd (dvd_mul_right 6 (d * e))
  have hd := Int.natCast_modEq_iff.mpr (h.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right d e) 6))
  have he := Int.natCast_modEq_iff.mpr (h.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left e d) 6))
  refine ⟨h6, ?_, ?_⟩
  · rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast (m := d) (n := t - n),
      Int.natCast_sub hm, Int.natCast_sub hn]
    exact (hd.sub_left (t : ℤ)).dvd_iff
  · rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast (m := e) (n := b), ha, hb, h6]
    exact ((he.sub_left (t : ℤ)).add_right _).dvd_iff

theorem part_pattern_mem (i : Fin M) {t d e R : ℕ}
    (hd : 0 < d ∧ d ≤ R) (he : 0 < e ∧ e ≤ R) (hD : 6 * R ^ 2 ≤ D)
    (y : W → ℕ) (z : ℕ → ℤ) (c : ℕ → ℝ) (F : ℕ → Bool → Bool → ℝ)
    (h : ∀ m : W, cell m = i → c (m.val % 6) ≠ 0 → m.val ≤ t ∧
      (y m : ℤ) = (t : ℤ) - m.val + z (m.val % 6)) :
    part W cell w i (fun m => c (m.val % 6) *
      F (m.val % 6) (decide (d ∣ t - m.val)) (decide (e ∣ y m))) ∈ E W D cell w := by
  have hp : 0 < 6 * (d * e) := Nat.mul_pos (by decide) (Nat.mul_pos hd.1 he.1)
  have hle : 6 * (d * e) ≤ D := by
    rw [sq] at hD
    exact (Nat.mul_le_mul_left 6 (Nat.mul_le_mul hd.2 he.2)).trans hD
  refine part_mem W D cell w i _ hp hle ?_
  intro m n hm hn hmn
  have h6 : m.val % 6 = n.val % 6 := hmn.of_dvd (dvd_mul_right 6 (d * e))
  by_cases hc : c (n.val % 6) = 0
  · simp [h6, hc]
  obtain ⟨hmt, hmy⟩ := h m hm (by rwa [h6])
  obtain ⟨hnt, hny⟩ := h n hn hc
  obtain ⟨_, h₁, h₂⟩ := reflected_congr (z := z) hmt hnt hmy hny hmn
  simp only [h6, decide_eq_decide.mpr h₁, decide_eq_decide.mpr h₂]

theorem pattern_mem {t d e R : ℕ}
    (hd : 0 < d ∧ d ≤ R) (he : 0 < e ∧ e ≤ R) (hD : 6 * R ^ 2 ≤ D)
    (y : W → ℕ) (z : Fin M → ℕ → ℤ) (c : Fin M → ℕ → ℝ)
    (F : Fin M → ℕ → Bool → Bool → ℝ)
    (h : ∀ m : W, c (cell m) (m.val % 6) ≠ 0 → m.val ≤ t ∧
      (y m : ℤ) = (t : ℤ) - m.val + z (cell m) (m.val % 6)) :
    (WithLp.toLp 2 (fun m : W => w m * (c (cell m) (m.val % 6) *
      F (cell m) (m.val % 6) (decide (d ∣ t - m.val)) (decide (e ∣ y m)))) :
        EuclideanSpace ℝ W) ∈ E W D cell w := by
  apply mem_of_cells
  intro i
  refine ⟨fun m => c i (m.val % 6) * F i (m.val % 6) (decide (d ∣ t - m.val))
    (decide (e ∣ y m)), ?_, ?_⟩
  · intro m hm
    rw [hm]
  refine part_pattern_mem W D cell w i (t := t) hd he hD y (z i) (c i) (F i) ?_
  intro m hm
  simpa only [hm] using h m

theorem product_mem {t R : ℕ} (hD : 6 * R ^ 2 ≤ D)
    (s u : Fin M → Finset ℕ) (hs : ∀ i, ∀ d ∈ s i, 0 < d ∧ d ≤ R)
    (hu : ∀ i, ∀ e ∈ u i, 0 < e ∧ e ≤ R)
    (y : W → ℕ) (z : Fin M → ℕ → ℤ) (c : Fin M → ℕ → ℝ)
    (A B : Fin M → ℕ → ℕ → Bool → ℝ)
    (h : ∀ m : W, c (cell m) (m.val % 6) ≠ 0 → m.val ≤ t ∧
      (y m : ℤ) = (t : ℤ) - m.val + z (cell m) (m.val % 6)) :
    (WithLp.toLp 2 (fun m : W => w m * (c (cell m) (m.val % 6) *
      ((∑ d ∈ s (cell m), A (cell m) (m.val % 6) d (decide (d ∣ t - m.val))) *
       (∑ e ∈ u (cell m), B (cell m) (m.val % 6) e (decide (e ∣ y m)))))) :
        EuclideanSpace ℝ W) ∈ E W D cell w := by
  apply mem_of_cells
  intro i
  let f (d e : ℕ) (m : W) := c i (m.val % 6) *
    (A i (m.val % 6) d (decide (d ∣ t - m.val)) * B i (m.val % 6) e (decide (e ∣ y m)))
  refine ⟨fun m => ∑ d ∈ s i, ∑ e ∈ u i, f d e m, ?_, ?_⟩
  · intro m hm
    rw [hm, sum_mul_sum]
    simp only [mul_sum, f]
  refine part_sum_mem W D cell w i (s i) (fun d m => ∑ e ∈ u i, f d e m) ?_
  intro d hd
  refine part_sum_mem W D cell w i (u i) (f d) ?_
  intro e he
  refine part_pattern_mem W D cell w i (t := t) (hs i d hd) (hu i e he) hD y (z i) (c i)
    (fun r a b => A i r d a * B i r e b) ?_
  intro m hm
  simpa only [hm] using h m

theorem trunc_mem {t : ℕ} {R : ℝ} (hR : 0 ≤ R) (hD : 6 * R ^ 2 ≤ (D : ℝ))
    (P Q : Fin M → ℕ) (y : W → ℕ) (z : Fin M → ℕ → ℤ) (c : Fin M → ℕ → ℝ)
    (h : ∀ m : W, c (cell m) (m.val % 6) ≠ 0 → m.val ≤ t ∧
      (y m : ℤ) = (t : ℤ) - m.val + z (cell m) (m.val % 6)) :
    (WithLp.toLp 2 (fun m : W => w m * (c (cell m) (m.val % 6) *
      (TwinR06Trunc.trunc (P (cell m)) R (t - m.val) *
       TwinR06Trunc.trunc (Q (cell m)) R (y m)))) : EuclideanSpace ℝ W) ∈ E W D cell w := by
  let s (p : ℕ) := p.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R)
  have hs (p : ℕ) (d : ℕ) (hd : d ∈ s p) : 0 < d ∧ d ≤ ⌊R⌋₊ :=
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, Nat.le_floor (mem_filter.mp hd).2⟩
  have hle : 6 * ⌊R⌋₊ ^ 2 ≤ D := by
    have hle' : (6 : ℝ) * (⌊R⌋₊ : ℝ) ^ 2 ≤ (D : ℝ) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.floor_le hR) 2)
        (by norm_num : (0 : ℝ) ≤ 6)).trans hD
    exact_mod_cast hle'
  let A (_ : Fin M) (_ d : ℕ) (b : Bool) := if b then (ArithmeticFunction.moebius d : ℝ) else 0
  simpa only [TwinR06Trunc.trunc, s, A, decide_eq_true_eq] using
    product_mem W D cell w hle (fun i => s (P i)) (fun i => s (Q i))
      (fun i => hs (P i)) (fun i => hs (Q i)) y z c A A h

theorem trunc_twins_mem {t : ℕ} {R : ℝ} (hR : 0 ≤ R) (hD : 6 * R ^ 2 ≤ (D : ℝ))
    (P Q : Fin M → ℕ) (plus : Fin M → ℕ → Bool) (c : Fin M → ℕ → ℝ)
    (h : ∀ m : W, c (cell m) (m.val % 6) ≠ 0 →
      if plus (cell m) (m.val % 6) then m.val ≤ t else m.val + 2 ≤ t) :
    (WithLp.toLp 2 (fun m : W => w m * (c (cell m) (m.val % 6) *
      (TwinR06Trunc.trunc (P (cell m)) R (t - m.val) *
       TwinR06Trunc.trunc (Q (cell m)) R
         (if plus (cell m) (m.val % 6) then t - m.val + 2 else t - m.val - 2)))) :
        EuclideanSpace ℝ W) ∈ E W D cell w := by
  refine trunc_mem W D cell w (t := t) hR hD P Q
    (fun m => if plus (cell m) (m.val % 6) then t - m.val + 2 else t - m.val - 2)
    (fun i r => if plus i r then 2 else -2) c ?_
  intro m hc
  specialize h m hc
  cases hp : plus (cell m) (m.val % 6) <;> simp [hp] at h ⊢ <;> omega

end
end R06Span

namespace R06Joint

open Finset Filter Ref06Max Ref06Proj R06PairTail R06LinearTail
open scoped BigOperators Classical

section

variable {Ω : Type*} [Fintype Ω]

private def Rare (p : Ω → Prop) [DecidablePred p] (c : ℝ) : Prop :=
  (𝔼 w, if p w then (1 : ℝ) else 0) ≤ c

private theorem rare_or {p q : Ω → Prop} [DecidablePred p] [DecidablePred q]
    {c d : ℝ} (hp : Rare p c) (hq : Rare q d) :
    Rare (fun w => p w ∨ q w) (c + d) := by
  unfold Rare at *
  refine le_trans ?_ (add_le_add hp hq)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro w _
  by_cases h : p w <;> by_cases k : q w <;> norm_num [h, k]

variable [Nonempty Ω]

private theorem avoid {p : Ω → Prop} [DecidablePred p] {c : ℝ}
    (hp : Rare p c) (hc : c < 1) : ∃ w, ¬p w := by
  by_contra! h
  unfold Rare at hp
  simp only [ite_eq_left (h _), Fintype.expect_const] at hp
  exact hc.not_ge hp

private theorem rare_of_sum (p : Ω → Prop) [DecidablePred p] (n r : ℝ)
    (hs : (∑ w, if p w then (1 : ℝ) else 0) ≤ n * ((Fintype.card Ω : ℝ) * 2 * r))
    (hc : n * (2 * r) ≤ 1 / 8) : Rare p (1 / 8) := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  unfold Rare
  rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ hΩ]
  refine hs.trans ?_
  calc
    _ = n * (2 * r) * (Fintype.card Ω : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hΩ.le

private theorem rare_of_mean (f : Ω → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ w, 0 ≤ f w) (hm : (𝔼 w, f w) ≤ d / 8) :
    Rare (fun w => d < f w) (1 / 8) := by
  unfold Rare
  rcases hd.eq_or_lt with he | ht
  · subst d
    have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    rw [expect_eq_sum_div_card, card_univ, zero_div, div_le_iff₀ hΩ, zero_mul] at hm
    have hz (w : Ω) : ¬0 < f w := not_lt.mpr
      ((single_le_sum (fun i _ => hf i) (mem_univ w)).trans hm)
    simp only [ite_eq_right (hz _), Fintype.expect_const]
    norm_num
  · refine le_of_mul_le_mul_right ?_ ht
    rw [expect_mul]
    refine le_trans ?_ (hm.trans_eq (show d / 8 = (1 / 8) * d by ring))
    apply expect_le_expect
    intro w _
    split
    · rename_i h
      rw [one_mul]
      exact h.le
    · rw [zero_mul]
      exact hf w

end

private theorem rare_peaks (W T : Finset ℕ) (a : ℕ → ℝ) :
    Rare (fun w : ↥W → Bool => 32 * (∑ n ∈ W, a n ^ 2) ^ 2 <
      ∑ s ∈ T, intervalPeak W a w s ^ 2) (1 / 8) := by
  apply rare_of_mean (fun w => ∑ s ∈ T, intervalPeak W a w s ^ 2)
  · positivity
  · exact fun _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact (maximal_energy W a T).trans_eq (by ring)

theorem corr_energy (W T : Finset ℕ) (a : ℕ → ℝ) (w : ↥W → Bool)
    (I : ℕ → Finset ℕ) (hi : ∀ s ∈ T, (I s : Set ℕ).OrdConnected) :
    (∑ s ∈ T, corr W a w (I s) s ^ 2) ≤ ∑ s ∈ T, intervalPeak W a w s ^ 2 :=
  sum_le_sum fun s hs => sq_le_sq.mpr
    ((corr_le_intervalPeak W a w s (I s) (hi s hs)).trans (le_abs_self _))

section

variable {J J' J'' : Type*} [Fintype J] [Fintype J'] [Fintype J'']

def Budget (W : Finset ℕ) (E : Submodule ℝ (EuclideanSpace ℝ ↥W))
    (v : J → ↥W → ℝ) (l : J' → ↥W → ℝ) (b : J'' → ℕ → ℝ)
    (D M R L V B Q : ℝ) : Prop :=
  0 < D ∧ 0 < M ∧ 0 < R ∧ 0 < L ∧ 0 < V ∧ 0 ≤ B ∧ 0 ≤ Q ∧
  (Module.finrank ℝ E : ℝ) ≤ D / 8 ∧
  (∀ j, ∃ e : ↥W → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ↥W) ∈ E ∧
    (∑ i, (v j i - e i) ^ 2) ≤ R) ∧
  (∀ j, (∑ i, l j i ^ 2) ≤ L) ∧
  (∀ j, ∀ n ∈ W, |b j n| ≤ B) ∧
  (Fintype.card J : ℝ) * (2 * Real.exp (-(M ^ 2) / (2 * R))) ≤ 1 / 8 ∧
  (Fintype.card J' : ℝ) * (2 * Real.exp (-(V ^ 2) / (2 * L))) ≤ 1 / 8 ∧
  (Fintype.card J'' : ℝ) * (2 * Real.exp (-(Q ^ 2) / (8 * (W.card : ℝ) * B ^ 2))) ≤ 1 / 8

def Raw (W T : Finset ℕ) (a₀ a₂ : ℕ → ℝ) (E : Submodule ℝ (EuclideanSpace ℝ ↥W))
    (v : J → ↥W → ℝ) (l : J' → ↥W → ℝ) (b : J'' → ℕ → ℝ) (t : J'' → ℕ)
    (D M V B Q : ℝ) (w : ↥W → Bool) : Prop :=
  (∑ i, project E (sign w) i ^ 2) ≤ D ∧
  (∀ j, |∑ i, sign w i * (v j i - project E (v j) i)| ≤ M) ∧
  (∀ j, |∑ i, sign w i * l j i| ≤ V) ∧
  (∀ j, |reflection W (b j) (t j) w| < Q + B) ∧
  (∑ s ∈ T, intervalPeak W a₀ w s ^ 2) ≤ 32 * (∑ n ∈ W, a₀ n ^ 2) ^ 2 ∧
  (∑ s ∈ T, intervalPeak W a₂ w s ^ 2) ≤ 32 * (∑ n ∈ W, a₂ n ^ 2) ^ 2

set_option maxHeartbeats 800000 in
theorem exists_joint_sign (W T : Finset ℕ) (a₀ a₂ : ℕ → ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ ↥W))
    (v : J → ↥W → ℝ) (l : J' → ↥W → ℝ) (b : J'' → ℕ → ℝ) (t : J'' → ℕ)
    {D M R L V B Q : ℝ} (h : Budget W E v l b D M R L V B Q) :
    ∃ w, Raw W T a₀ a₂ E v l b t D M V B Q w := by
  obtain ⟨hD, hM, hR, hL, hV, hB, hQ, hdim, hv, hl, hb, hr, hs, hq⟩ := h
  have hp : Rare (fun w : ↥W → Bool => D < ∑ i, project E (sign w) i ^ 2) (1 / 8) := by
    refine rare_of_mean _ hD.le (fun _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
    rw [expect_eq_sum_div_card, card_univ, avg_project_energy]
    exact hdim
  have hv' : Rare (fun w : ↥W → Bool => ∃ j ∈ (univ : Finset J),
      M < |∑ i, sign w i * (v j i - project E (v j) i)|) (1 / 8) := by
    refine rare_of_sum _ _ _ ?_ hr
    simpa only [card_univ] using projected_tail_union E univ v (fun j _ => hv j) hR hM
  have hl' : Rare (fun w : ↥W → Bool => ∃ j ∈ (univ : Finset J'),
      V < |∑ i, sign w i * l j i|) (1 / 8) := by
    refine rare_of_sum _ _ _ ?_ hs
    simpa only [card_univ] using linear_tail_union univ l (fun j _ => hl j) hL hV
  have hb' : Rare (fun w : ↥W → Bool => ∃ j ∈ (univ : Finset J''),
      Q + B ≤ |reflection W (b j) (t j) w|) (1 / 8) := by
    unfold Rare
    refine le_trans ?_ hq
    simpa only [card_univ] using reflection_union W univ b t B Q hB hQ (fun j _ => hb j)
  have hu := rare_or (rare_or hp hv') (rare_or (rare_or hl' hb')
    (rare_or (rare_peaks W T a₀) (rare_peaks W T a₂)))
  obtain ⟨w, hw⟩ := avoid hu (by norm_num)
  simp only [not_or] at hw
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := hw
  exact ⟨w, le_of_not_gt h₁, fun j => le_of_not_gt fun g => h₂ ⟨j, mem_univ _, g⟩,
    fun j => le_of_not_gt fun g => h₃ ⟨j, mem_univ _, g⟩,
    fun j => lt_of_not_ge fun g => h₄ ⟨j, mem_univ _, g⟩,
    le_of_not_gt h₅, le_of_not_gt h₆⟩

end

universe u

theorem eventually_joint_sign :
    ∀ᶠ N : ℕ in atTop, ∀ {J : Type u} {J' J'' : Type*} [Fintype J] [Fintype J'] [Fintype J'']
      (W T : Finset ℕ) (a₀ a₂ : ℕ → ℝ) (E : Submodule ℝ (EuclideanSpace ℝ ↥W))
      (v : J → ↥W → ℝ) (l : J' → ↥W → ℝ) (b : J'' → ℕ → ℝ) (t : J'' → ℕ)
      {R L V B Q : ℝ}, W.card ≤ N → Fintype.card J ≤ N ^ 6 →
      (∀ j i, |v j i| ≤ (Real.log N) ^ 3) →
      Budget W E v l b ((N : ℝ) ^ (0.08 : ℝ)) (Real.sqrt N) R L V B Q →
      ∃ w, Raw W T a₀ a₂ E v l b t ((N : ℝ) ^ (0.08 : ℝ)) (Real.sqrt N) V B Q w ∧
      ∃ σ : ↥W → ℝ, (∀ i, |σ i| = 1) ∧ (∑ i, |σ i - sign w i| ≤ (N : ℝ) ^ (0.61 : ℝ)) ∧
        ∀ j, |∑ i, σ i * v j i| ≤ 3 * Real.sqrt N := by
  filter_upwards [R06Correct.eventually_signing_transfer.{0,u}] with N hN
  intro J J' J'' _ _ _ W T a₀ a₂ E v l b t R L V B Q hW hJ hv h
  obtain ⟨w, hw⟩ := exists_joint_sign W T a₀ a₂ E v l b t h
  have hc : Fintype.card ↥W ≤ N := by simpa using hW
  exact ⟨w, hw, hN hc hJ (sign w) v E (sign_abs w) hv hw.1 hw.2.1⟩

end R06Joint

namespace R06Edited

open Finset Ref06Conv

noncomputable section

def UniformEnergy (u : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ I : Finset ℕ, (I : Set ℕ).OrdConnected → ∀ J : Finset ℕ, energy I J u ≤ B

private def cover (I J : Finset ℕ) := J ∪ I.biUnion (fun x => I.image fun y => x + y)

private theorem cover_mem (I J : Finset ℕ) : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ cover I J :=
  fun x hx y hy => mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y, hy, rfl⟩⟩)

private theorem cover_le (I J : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ t ∈ J, conv I u v t ^ 2) ≤ ∑ t ∈ cover I J, conv I u v t ^ 2 :=
  sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => sq_nonneg _

theorem UniformEnergy.add {u v : ℕ → ℝ} {A B : ℝ} (hu : UniformEnergy u A)
    (hv : UniformEnergy v B) : UniformEnergy (u + v) (8 * (A + B)) := by
  intro I hI J
  refine (cover_le I J (u + v) (u + v)).trans ((energy_add (cover_mem I J) u v).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add (hu I hI _) (hv I hI _)) (by norm_num)

theorem UniformEnergy.mixed {u v : ℕ → ℝ} {B : ℝ} (hu : UniformEnergy u B)
    (hv : UniformEnergy v B) (I : Finset ℕ) (hI : (I : Set ℕ).OrdConnected) (J : Finset ℕ) :
    (∑ t ∈ J, conv I u v t ^ 2) ≤ B := by
  have ha := hu I hI (cover I J)
  have hb := hv I hI (cover I J)
  calc
    _ ≤ _ := cover_le I J u v
    _ ≤ _ := conv_sq_le (cover_mem I J) u v
    _ ≤ Real.sqrt B * Real.sqrt B := mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = B := by rw [← sq, Real.sq_sqrt ((energy_nonneg _ _ _).trans ha)]

def moved (j : ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ := if j ≤ n then u (n - j) else 0

theorem moved_add (j : ℕ) (u : ℕ → ℝ) (n : ℕ) : moved j u (n + j) = u n := by
  simp [moved]

def pull (I : Finset ℕ) (j : ℕ) := (I.filter (j ≤ ·)).image fun n => n - j

theorem mem_pull {I : Finset ℕ} {j n : ℕ} : n ∈ pull I j ↔ n + j ∈ I := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    obtain ⟨hi, hj⟩ := mem_filter.mp hm
    rwa [Nat.sub_add_cancel hj]
  · intro h
    exact mem_image.mpr ⟨n + j, mem_filter.mpr ⟨h, by omega⟩, Nat.add_sub_cancel n j⟩

theorem pull_connected {I : Finset ℕ} (hI : (I : Set ℕ).OrdConnected) (j : ℕ) :
    (pull I j : Set ℕ).OrdConnected := by
  constructor
  intro x hx y hy z hz
  exact mem_pull.mpr (hI.out (mem_pull.mp hx) (mem_pull.mp hy)
    ⟨Nat.add_le_add_right hz.1 j, Nat.add_le_add_right hz.2 j⟩)

private theorem sum_pull (I : Finset ℕ) (j : ℕ) (f : ℕ → ℝ) (h : ∀ n, n < j → f n = 0) :
    ∑ n ∈ I, f n = ∑ m ∈ pull I j, f (m + j) := by
  calc
    _ = ∑ n ∈ I with j ≤ n, f n := by
      symm
      apply sum_subset (filter_subset _ _)
      exact fun n hn hn' => h n (lt_of_not_ge fun hj => hn' (mem_filter.mpr ⟨hn, hj⟩))
    _ = _ := by
      symm
      apply sum_bij (fun m _ => m + j)
      · exact fun m hm => mem_filter.mpr ⟨mem_pull.mp hm, by omega⟩
      · intro m _ n _ he; omega
      · intro n hn
        obtain ⟨hi, hj⟩ := mem_filter.mp hn
        exact ⟨n - j, mem_pull.mpr (by rwa [Nat.sub_add_cancel hj]), Nat.sub_add_cancel hj⟩
      · exact fun _ _ => rfl

theorem conv_moved (I : Finset ℕ) (j : ℕ) (u v : ℕ → ℝ) (t : ℕ) :
    conv I (moved j u) (moved j v) t = moved (j + j) (conv (pull I j) u v) t := by
  calc
    _ = ∑ x ∈ pull I j, ∑ y ∈ pull I j,
        if x + j + (y + j) = t then u x * v y else 0 := by
      unfold conv pairs
      refine (sum_pull I j _ ?_).trans ?_
      · intro n hn; simp [moved, hn.not_ge]
      refine sum_congr rfl fun x _ => ?_
      refine (sum_pull I j _ ?_).trans ?_
      · intro n hn; simp [moved, hn.not_ge]
      simp only [moved_add]
    _ = _ := by
      unfold moved conv pairs
      split
      · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        change (if x + j + (y + j) = t then u x * v y else 0) =
          (if x + y = t - (j + j) then u x * v y else 0)
        split_ifs <;> first | rfl | omega
      · exact sum_eq_zero fun x _ => sum_eq_zero fun y _ => ite_eq_right (by omega)

theorem energy_moved (I J : Finset ℕ) (j : ℕ) (u : ℕ → ℝ) :
    energy I J (moved j u) = energy (pull I j) (pull J (j + j)) u := by
  unfold energy
  simp_rw [conv_moved]
  refine (sum_pull J (j + j) _ ?_).trans ?_
  · intro n hn; simp [moved, hn.not_ge]
  simp only [moved_add]

theorem UniformEnergy.move {u : ℕ → ℝ} {B : ℝ} (hu : UniformEnergy u B) (j : ℕ) :
    UniformEnergy (moved j u) B := by
  intro I hI J
  rw [energy_moved]
  exact hu _ (pull_connected hI j) _

theorem conv_as_sum (I : Finset ℕ) (u v : ℕ → ℝ) (t : ℕ) :
    conv I u v t = ∑ n ∈ I, if n ≤ t ∧ t - n ∈ I then u n * v (t - n) else 0 := by
  simp only [conv, pairs]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n ≤ t ∧ t - n ∈ I
  · rw [ite_eq_left h, sum_eq_single_of_mem (t - n) h.2, ite_eq_left (Nat.add_sub_of_le h.1)]
    exact fun y _ hy => ite_eq_right (show n + y ≠ t by omega)
  · rw [ite_eq_right h]
    refine sum_eq_zero fun y hy => ite_eq_right ?_
    intro he
    change n + y = t at he
    exact h ⟨by omega, (show y = t - n by omega) ▸ hy⟩

def weighted (W : Finset ℕ) (a : ℕ → ℝ) (σ : ↥W → ℝ) (n : ℕ) : ℝ :=
  if h : n ∈ W then a n * σ ⟨n, h⟩ else 0

theorem rad_eq_sign {W : Finset ℕ} (w : ↥W → Bool) (i : ↥W) :
    Ref06Max.rad (w i) = Ref06Proj.sign w i := rfl

theorem signed_eq_weighted (W : Finset ℕ) (a : ℕ → ℝ) (w : ↥W → Bool) :
    Ref06Max.signed W a w = weighted W a (Ref06Proj.sign w) := by
  funext n
  by_cases h : n ∈ W <;> simp [Ref06Max.signed, weighted, h, rad_eq_sign]

theorem raw_energy {N : ℕ} {W : Finset ℕ} {a : ℕ → ℝ} {w : ↥W → Bool} {R : ℝ}
    (hW : W ⊆ Icc 1 (2 * N))
    (hR : (∑ t ∈ Icc 0 (4 * N + 4), Ref06Max.intervalPeak W a w t ^ 2) ≤ R) :
    UniformEnergy (weighted W a (Ref06Proj.sign w)) R := by
  intro I hI J
  rw [← signed_eq_weighted, energy]
  simp_rw [conv_as_sum, ← Ref06Max.corr_eq_sum]
  calc
    _ = ∑ t ∈ J ∩ Icc 0 (4 * N + 4), Ref06Max.corr W a w I t ^ 2 := by
      symm
      apply sum_subset inter_subset_left
      intro t ht hn
      have hf : Ref06Max.fiber W t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hxy := (mem_filter.mp hp).2
        have hx := (mem_Icc.mp (hW p.1.property)).2
        have hy := (mem_Icc.mp (hW p.2.property)).2
        exact hn (mem_inter.mpr ⟨ht, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩)
      simp [Ref06Max.corr, hf]
    _ ≤ ∑ t ∈ J ∩ Icc 0 (4 * N + 4), Ref06Max.intervalPeak W a w t ^ 2 := by
      exact sum_le_sum fun t _ => sq_le_sq.mpr
        ((Ref06Max.corr_le_intervalPeak W a w t I hI).trans (le_abs_self _))
    _ ≤ ∑ t ∈ Icc 0 (4 * N + 4), Ref06Max.intervalPeak W a w t ^ 2 :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
    _ ≤ R := hR

theorem edit_energy {W : Finset ℕ} {a : ℕ → ℝ} {w : ↥W → Bool} {σ : ↥W → ℝ} {K L : ℝ}
    (hσ : ∀ i, |σ i| = 1) (hK : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K)
    (ha : ∀ n ∈ W, |a n| ≤ L) (I J : Finset ℕ) :
    energy I J (weighted W a σ - weighted W a (Ref06Proj.sign w)) ≤ 2 * K ^ 3 * L ^ 4 := by
  let e := weighted W a σ - weighted W a (Ref06Proj.sign w)
  have hm (i : ↥W) : |e i.val| ≤ |L| * |σ i - Ref06Proj.sign w i| := by
    simp only [e, Pi.sub_apply, weighted, dite_eq_left i.property, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right ((ha _ i.property).trans (le_abs_self L)) (abs_nonneg _)
  have hz (n : ℕ) (hn : n ∉ W) : e n = 0 := by simp [e, weighted, hn]
  have h₁ : ∑ n ∈ I, |e n| ≤ |L| * K := by
    calc
      _ = ∑ n ∈ I ∩ W, |e n| := by
        symm
        apply sum_subset inter_subset_left
        intro n hn hn'
        rw [hz n (fun hw => hn' (mem_inter.mpr ⟨hn, hw⟩)), abs_zero]
      _ ≤ ∑ n ∈ W, |e n| := sum_le_sum_of_subset_of_nonneg inter_subset_right
        fun _ _ _ => abs_nonneg _
      _ = ∑ i : ↥W, |e i.val| := by rw [← sum_attach W (fun n => |e n|), attach_eq_univ]
      _ ≤ ∑ i : ↥W, |L| * |σ i - Ref06Proj.sign w i| := sum_le_sum fun i _ => hm i
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hK (abs_nonneg _)
  have hb (n : ℕ) : |e n| ≤ |L| * 2 := by
    by_cases hn : n ∈ W
    · refine (hm ⟨n, hn⟩).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      refine (abs_sub _ _).trans ?_
      rw [hσ, Ref06Proj.sign_abs]; norm_num
    · rw [hz n hn, abs_zero]; positivity
  have h₂ : ∑ n ∈ I, e n ^ 2 ≤ |L| * 2 * (|L| * K) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ |L| * 2))
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hb n) (abs_nonneg _)
  have h₀ : 0 ≤ ∑ n ∈ I, |e n| := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ _ := young_self I J e
    _ ≤ (|L| * K) ^ 2 * (|L| * 2 * (|L| * K)) := mul_le_mul
      ((sq_le_sq₀ h₀ (h₀.trans h₁)).mpr h₁) h₂ (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = 2 * K ^ 3 * (|L| ^ 2) ^ 2 := by ring
    _ = _ := by rw [sq_abs]; ring

theorem corrected_shift {N : ℕ} {W : Finset ℕ} {a : ℕ → ℝ} {w : ↥W → Bool}
    {σ : ↥W → ℝ} {R K L : ℝ} (hW : W ⊆ Icc 1 (2 * N))
    (hR : (∑ t ∈ Icc 0 (4 * N + 4), Ref06Max.intervalPeak W a w t ^ 2) ≤ R)
    (hσ : ∀ i, |σ i| = 1) (hK : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K)
    (ha : ∀ n ∈ W, |a n| ≤ L) (j : ℕ) :
    UniformEnergy (moved j (weighted W a σ)) (16 * (R + K ^ 3 * L ^ 4)) := by
  have he : UniformEnergy (weighted W a σ - weighted W a (Ref06Proj.sign w))
      (2 * K ^ 3 * L ^ 4) := fun I _ J => edit_energy hσ hK ha I J
  have h := (raw_energy hW hR).add he
  rw [add_sub_cancel] at h
  have hR₀ : 0 ≤ R := (sum_nonneg fun _ _ => sq_nonneg _).trans hR
  intro I hI J
  exact (h.move j I hI J).trans (by linarith only [hR₀])

def logWeight (j m : ℕ) : ℝ := Real.log (m + j : ℕ)

def branch (W : Finset ℕ) (σ : ↥W → ℝ) (j : ℕ) := moved j (weighted W (logWeight j) σ)

theorem branch_apply (W : Finset ℕ) (σ : ↥W → ℝ) (j n : ℕ) :
    branch W σ j n = if h : j ≤ n ∧ n - j ∈ W then Real.log n * σ ⟨n - j, h.2⟩ else 0 := by
  by_cases hj : j ≤ n
  · by_cases hn : n - j ∈ W <;> simp [branch, moved, weighted, logWeight, hj, hn,
      Nat.sub_add_cancel hj]
  · simp [branch, moved, hj]

def LogBlock (W : Finset ℕ) (σ : ↥W → ℝ) (B : ℝ) : Prop :=
  ∀ j : ℕ, j = 0 ∨ j = 2 → UniformEnergy (branch W σ j) B

theorem log_block {N : ℕ} {W : Finset ℕ} {w : ↥W → Bool} {σ : ↥W → ℝ} {R K : ℝ}
    (hW : W ⊆ Icc 1 (2 * N))
    (h₀ : (∑ t ∈ Icc 0 (4 * N + 4), Ref06Max.intervalPeak W (fun n => Real.log n) w t ^ 2) ≤ R)
    (h₂ : (∑ t ∈ Icc 0 (4 * N + 4),
      Ref06Max.intervalPeak W (fun n => Real.log ((n : ℝ) + 2)) w t ^ 2) ≤ R)
    (hσ : ∀ i, |σ i| = 1) (hK : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K) :
    LogBlock W σ (16 * (R + K ^ 3 * Real.log (2 * (N : ℝ) + 2) ^ 4)) := by
  intro j hj
  refine corrected_shift (a := logWeight j) hW ?_ hσ hK ?_ j
  · rcases hj with rfl | rfl
    · rw [show logWeight 0 = (fun n : ℕ => Real.log n) by funext n; simp [logWeight]]
      exact h₀
    · rw [show logWeight 2 = (fun n : ℕ => Real.log ((n : ℝ) + 2)) by funext n; simp [logWeight]]
      exact h₂
  · intro n hn
    obtain ⟨h₁, h₂'⟩ := mem_Icc.mp (hW hn)
    have hpos : 1 ≤ ((n + j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + j by omega)
    rw [logWeight, abs_of_nonneg (Real.log_nonneg hpos)]
    apply Real.log_le_log (by linarith only [hpos])
    exact_mod_cast (show n + j ≤ 2 * N + 2 by omega)

theorem mixed_blocks {W V : Finset ℕ} {σ : ↥W → ℝ} {τ : ↥V → ℝ} {A B : ℝ}
    (hW : LogBlock W σ A) (hV : LogBlock V τ B)
    (I : Finset ℕ) (hI : (I : Set ℕ).OrdConnected) (J : Finset ℕ) :
    (∑ t ∈ J, conv I (branch W σ 2 + branch V τ 2) (branch W σ 0 + branch V τ 0) t ^ 2) ≤
      8 * (A + B) :=
  ((hW 2 (Or.inr rfl)).add (hV 2 (Or.inr rfl))).mixed
    ((hW 0 (Or.inl rfl)).add (hV 0 (Or.inl rfl))) I hI J

theorem terminal_mixed {W V : Finset ℕ} {σ : ↥W → ℝ} {τ : ↥V → ℝ} {A B : ℝ}
    (hW : LogBlock W σ A) (hV : LogBlock V τ B) (X : ℕ) (q r : TwinR06Terminal.Kernel)
    (hq : ∀ n ∈ Ioc X (2 * X), q n = branch W σ 2 n + branch V τ 2 n)
    (hr : ∀ n ∈ Ioc X (2 * X), r n = branch W σ 0 n + branch V τ 0 n) :
    TwinR06Terminal.energy X q r ≤ 8 * (A + B) := by
  have hi : (Ioc X (2 * X) : Set ℕ).OrdConnected := by rw [coe_Ioc]; exact Set.ordConnected_Ioc
  refine le_trans (le_of_eq ?_) (mixed_blocks hW hV _ hi (Ioc (2 * X) (4 * X)))
  refine sum_congr rfl fun t ht => congrArg (fun z : ℝ => z ^ 2) ?_
  rw [conv_as_sum, TwinR06Terminal.conv, TwinR06Terminal.D, TwinR06Terminal.I, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hn' := (mem_Ioc.mp hn).2
  have ht' := (mem_Ioc.mp ht).1
  have hnt : n ≤ t := by omega
  by_cases hm : t - n ∈ Ioc X (2 * X)
  · simp only [hnt, hm, and_self, ite_true, hq n hn, hr _ hm, Pi.add_apply]
  · simp [hm]

end

end R06Edited
