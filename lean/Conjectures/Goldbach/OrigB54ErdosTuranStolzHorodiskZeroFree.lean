import Mathlib
open Finset
namespace B54Zero

lemma geom (z : ℂ) (hz : ‖z‖ < 1) (f : ℕ → ℂ) (B : ℝ)
    (n : ℕ) (h : ∀ j < n, ‖f j‖ ≤ B) :
    ‖∑ j ∈ range n, f j * z^j‖ ≤ B * ((1 - ‖z‖^n) / (1 - ‖z‖)) := by
  calc
    _ ≤ ∑ j ∈ range n, B * ‖z‖^j := by
      apply norm_sum_le_of_le
      intro i hi
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)) (by positivity)
    _ = _ := by
      rw [← mul_sum, geom_sum_eq hz.ne]
      congr 1
      rw [← neg_div_neg_eq]
      simp

lemma conv (A : Finset ℕ) (z : ℂ) (T : ℕ)
    (h : ∀ a ∈ A, ∀ b ∈ A, a+b < T) :
    (∑ n ∈ range T, ((∑ a ∈ A, (A.filter (fun b => a + b = n)).card : ℕ) : ℂ) * z^n) =
    (∑ a ∈ A, z^a)^2 := by
  simp only [Nat.cast_sum, sum_mul, sq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have aux (n : ℕ) :
      ((A.filter (fun b => a+b=n)).card : ℂ) * z^n =
      ∑ b ∈ A, if a+b=n then z^n else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [aux]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [← pow_add]
  simp [h a ha b hb, add_comm b a]

lemma abel (z : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range (n+1), f j * z^j) =
    (1-z) * (∑ j ∈ range n, (∑ i ∈ range (j+1), f i) * z^j) +
    (∑ i ∈ range (n+1), f i) * z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ (n+1), ih, sum_range_succ (fun j => (∑ i ∈ range (j+1), f i) * z^j) n, sum_range_succ f (n+1), pow_succ]
    ring

lemma ratio (z : ℂ) (hz : ‖z‖ < 1) : 1 ≤ ‖1-z‖ / (1-‖z‖) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - ‖z‖), one_mul]
  simpa using norm_sub_norm_le (1 : ℂ) z

lemma center (z : ℂ) (hz : ‖z‖ < 1) (r : ℕ → ℂ) (N L : ℕ)
    (zero : (∑ i ∈ range (N+L), r i * z^i) = 0)
    (b B : ℝ) (hb : 0 ≤ b) (hB : b ≤ B)
    (ht : ∀ j, ‖r j - (b : ℂ)‖ ≤ B) :
    b ≤ ‖1-z‖ * ‖∑ i ∈ range N, (r i - (b : ℂ)) * z^i‖ +
      ‖1-z‖ / (1-‖z‖) * B * ‖z‖^N := by
  let f (i : ℕ) := r i - (b : ℂ)
  let S := ∑ i ∈ range N, f i * z^i
  let U := ∑ i ∈ range L, f (N+i) * z^i
  have he : (∑ i ∈ range (N+L), f i * z^i) = S + z^N * U := by
    rw [sum_range_add]
    unfold S U
    rw [mul_sum]
    simp_rw [pow_add, mul_left_comm (z^N)]
  have hd : (1-z) * (S + z^N * U) = -(b : ℂ) * (1-z^(N+L)) := by
    rw [← he]
    simp only [f, sub_mul, sum_sub_distrib, zero, ← mul_sum]
    rw [← mul_neg_geom_sum z (N+L)]
    ring
  have hi : (b : ℂ) = -((1-z)*S) + z^N * ((b : ℂ)*z^L - (1-z)*U) := by
    rw [pow_add] at hd
    linear_combination hd
  have hu : ‖U‖ ≤ B * ((1-‖z‖^L)/(1-‖z‖)) :=
    geom z hz (fun i => f (N+i)) B L (fun i _ => ht _)
  have ht' : ‖(b : ℂ)*z^L - (1-z)*U‖ ≤ ‖1-z‖/(1-‖z‖)*B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb, norm_pow]
    have hq : b ≤ ‖1-z‖/(1-‖z‖)*B :=
      hB.trans (le_mul_of_one_le_left (hb.trans hB) (ratio z hz))
    calc
      _ ≤ ‖1-z‖/(1-‖z‖)*B * ‖z‖^L + ‖1-z‖ * (B * ((1-‖z‖^L)/(1-‖z‖))) :=
        (add_le_add (mul_le_mul_of_nonneg_right hq (by positivity))
          (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
      _ = _ := by ring
  calc
    b = ‖(b : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    _ ≤ _ := by
      conv_lhs => rw [hi]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul, norm_pow, mul_comm (‖z‖^N)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht' (by positivity))

lemma partial_bound (z : ℂ) (hz : ‖z‖ < 1) (f : ℕ → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (n : ℕ) (h : ∀ j < n, ‖∑ i ∈ range (j+1), f i‖ ≤ D) (hn : 1 ≤ n) :
    ‖∑ i ∈ range n, f i * z^i‖ ≤ ‖1-z‖ * (D / (1-‖z‖)) + D * ‖z‖^(n-1) := by
  obtain _ | n := n
  · omega
  rw [abel, Nat.add_sub_cancel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (h n (by omega)) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (geom z hz (fun j => ∑ i ∈ range (j+1), f i) D n
    (fun j hj => h j (by omega))).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hD
    (sub_le_self _ (by positivity))) (by linarith)

end B54Zero
open B54Zero

set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.OrigB54ErdosTuranStolzHorodiskZeroFree : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (N C : ℕ) (rbar MD : ℝ) (z : ℂ),
  1 ≤ N → 2 ≤ C → 0 < rbar → 0 ≤ MD → ‖z‖ < 1 →
  let rA : ℕ → ℕ := fun n => A.sum (fun a => (A.filter (fun b => a + b = n)).card)
  let PA : ℂ := A.sum (fun a => z ^ a)
  (∀ n < N, 1 ≤ rA n ∧ rA n ≤ C) →
  (∀ n : ℕ, rA n ≤ C) →
  ((‖1 - z‖ / (1 - ‖z‖) < ((C : ℝ) + 1) / ((C : ℝ) - 1 + 2 * ‖z‖ ^ N) → PA ≠ 0) ∧
   ((∀ m < N, |(Finset.Icc 0 m).sum (fun n => (rA n : ℝ) - rbar)| ≤ MD) →
    (‖1 - z‖ ^ 2 / (1 - ‖z‖)) * MD + ‖1 - z‖ * MD * ‖z‖ ^ (N - 1) +
      (‖1 - z‖ / (1 - ‖z‖)) * ((C : ℝ) + rbar) * ‖z‖ ^ N < rbar →
    PA ≠ 0))) := by
  classical
  intro A N C b D z hN hC hb hD hz r P hpre hall
  let R (i : ℕ) : ℂ := (r i : ℂ)
  let L := A.sup id + A.sup id + 1
  have hzero (hp : P = 0) : (∑ i ∈ range (N+L), R i * z^i) = 0 := by
    have he := conv A z (N+L) (by
      intro a ha x hx
      have h1 : a ≤ A.sup id := le_sup (f := id) ha
      have h2 : x ≤ A.sup id := le_sup (f := id) hx
      unfold L
      omega)
    refine Eq.trans ?_ (he.trans (show P^2 = 0 by rw [hp]; norm_num))
    apply sum_congr rfl
    intro i _
    unfold R r
    congr 3
    funext a
    congr
  have hc : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hr (i : ℕ) : (r i : ℝ) ≤ C := by exact_mod_cast hall i
  have hn (i : ℕ) (t : ℝ) : ‖R i - (t : ℂ)‖ = |(r i : ℝ) - t| := by
    unfold R
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  constructor
  · intro h hp
    let t := ((C : ℝ)+1)/2
    have ht : 0 ≤ t := by unfold t; linarith
    have hu (i : ℕ) : ‖R i - (t : ℂ)‖ ≤ t := by
      rw [hn, abs_le]
      unfold t
      constructor <;> linarith [hr i, Nat.cast_nonneg (α := ℝ) (r i)]
    have hv (i : ℕ) (hi : i < N) : ‖R i - (t : ℂ)‖ ≤ t-1 := by
      have h1 : (1 : ℝ) ≤ r i := by exact_mod_cast (hpre i hi).1
      rw [hn, abs_le]
      unfold t
      constructor <;> linarith [hr i]
    have he := center z hz R N L (hzero hp) t t ht le_rfl hu
    have hg := geom z hz (fun i => R i - (t : ℂ)) (t-1) N hv
    have hi : t ≤ ‖1-z‖/(1-‖z‖) * ((C : ℝ)-1+2*‖z‖^N) / 2 := by
      refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left hg (norm_nonneg (1-z))) (le_refl _)).trans ?_)
      unfold t
      exact le_of_eq (by ring)
    have hpos : 0 < (C : ℝ)-1+2*‖z‖^N := by
      linarith [show 0 ≤ ‖z‖^N by positivity]
    rw [lt_div_iff₀ hpos] at h
    unfold t at hi
    linarith
  · intro h hsmall hp
    have hu (i : ℕ) : ‖R i - (b : ℂ)‖ ≤ (C : ℝ)+b := by
      rw [hn, abs_le]
      constructor <;> linarith [hr i, Nat.cast_nonneg (α := ℝ) (r i)]
    have hv (j : ℕ) (hj : j < N) : ‖∑ i ∈ range (j+1), (R i - (b : ℂ))‖ ≤ D := by
      have h1 := h j hj
      rw [← Nat.range_succ_eq_Icc_zero, ← Real.norm_eq_abs, ← Complex.norm_real] at h1
      push_cast at h1
      exact h1
    have he := center z hz R N L (hzero hp) b ((C : ℝ)+b) hb.le (by linarith) hu
    have hg := partial_bound z hz (fun i => R i - (b : ℂ)) D hD N hv hN
    apply (not_le.mpr hsmall)
    refine he.trans ?_
    apply add_le_add_left
    exact (mul_le_mul_of_nonneg_left hg (norm_nonneg (1-z))).trans_eq (by ring)
