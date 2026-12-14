import Conjectures.Goldbach.Anon03Single.AsICov
import Conjectures.Goldbach.Anon03Single.AsIBigCS
import Conjectures.Goldbach.Anon03Single.AsIBigDiag

/-! The off-diagonal error of the centered Ramanujan sums is uniform in
the four indices. The surviving diagonal retains both endpoint divisors. -/

open Finset
open scoped Classical
namespace ASingle.TI

private lemma big_endpt_sq {X h p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ((min (endpt X h p) (endpt X h q) : ℕ) : ℝ)^2 ≤ (X:ℝ)^2 / ((p:ℝ)*q) := by
  let T := min (endpt X h p) (endpt X h q)
  have hm (d : ℕ) (hd : T ≤ endpt X h d) : (T:ℝ)*d ≤ X := by
    have h : T*d ≤ X := (Nat.mul_le_mul_right d hd).trans
      ((Nat.div_mul_le_self (X-1-h) d).trans (by omega))
    exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]
  change (T:ℝ)^2 * ((p:ℝ)*q) ≤ (X:ℝ)^2
  rw [sq, mul_mul_mul_comm, sq]
  exact mul_le_mul (hm p (min_le_left _ _)) (hm q (min_le_right _ _))
    (by positivity) (by positivity)

private lemma big_error {X R Q : ℕ} {P : Finset ℕ} (hP : P ⊆ Ioc R Q) :
    (∑ _p ∈ P, ∑ _q ∈ P, ∑ _r ∈ Ioc R Q, ∑ _s ∈ Ioc R Q,
      2 * (X:ℝ) * (Q:ℝ)^4 * Lg X^8) ≤ 2 * X * (Q:ℝ)^8 * Lg X^8 := by
  have hI : ((Ioc R Q).card:ℝ) ≤ Q :=
    Nat.cast_le.mpr ((Nat.card_Ioc R Q).le.trans (Nat.sub_le _ _))
  have hc : (P.card:ℝ) ≤ Q := (Nat.cast_le.mpr (card_le_card hP)).trans hI
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (Q:ℝ)*(Q*(Q*(Q*(2 * (X:ℝ) * (Q:ℝ)^4 * Lg X^8)))) := by gcongr
    _ = _ := by ring

private lemma big_cov_term {X h R Q p q r s : ℕ} {P : Finset ℕ}
    (hR : 1 ≤ R) (hP : P ⊆ Ioc R Q)
    (a : ℕ → ℕ → ℝ) (ha : ∀ p ∈ P, ∀ r ∈ Ioc R Q, a p r ≠ 0 → p.Coprime r ∧ h.Coprime r)
    (ha0 : ∀ p ∈ P, ∀ r ∈ Ioc R Q, |a p r| ≤ Lg X ^ 4)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ Ioc R Q) (hs : s ∈ Ioc R Q) :
    |a p r| * |a q s| *
      |∑ t ∈ Icc 1 (min (endpt X h p) (endpt X h q)),
        (t:ℝ) * rc r (p*t+h) * rc s (q*t+h)| ≤
    (if r = s then |a p r| * |a q r| * ((X:ℝ)^2 / ((p:ℝ)*q) * kern r p q) else 0) +
      2 * (X:ℝ) * (Q:ℝ)^4 * Lg X^8 := by
  let T := min (endpt X h p) (endpt X h q)
  have hk : 0 ≤ kern r p q := by
    unfold kern
    exact sum_nonneg fun _ _ => by split <;> positivity
  have hnn : 0 ≤ (if r = s then |a p r| * |a q r| *
      ((X:ℝ)^2 / ((p:ℝ)*q) * kern r p q) else 0) := by split <;> positivity
  by_cases hpr : a p r = 0
  · rw [hpr, abs_zero, zero_mul, zero_mul]
    exact add_nonneg (by split <;> positivity) (by positivity)
  by_cases hqs : a q s = 0
  · rw [hqs, abs_zero, mul_zero, zero_mul]
    exact add_nonneg hnn (by positivity)
  obtain ⟨hpc, hhc⟩ := ha p hp r hr hpr
  have hqc := (ha q hq s hs hqs).1
  have hpq := (mem_Ioc.mp (hP hp)).1
  have hqq := (mem_Ioc.mp (hP hq)).1
  obtain ⟨hr₀, hr₁⟩ := mem_Ioc.mp hr
  obtain ⟨hs₀, hs₁⟩ := mem_Ioc.mp hs
  have ht : T ≤ X := (min_le_left _ _).trans
    ((Nat.div_le_self (X-1-h) p).trans (by omega))
  have hcov := cov (T := T) (by omega : 1 ≤ r) (by omega : 1 ≤ s) hpc hqc hhc
  refine (mul_le_mul_of_nonneg_left hcov (by positivity : 0 ≤ |a p r| * |a q s|)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · split
    · subst s
      have hb : (T:ℝ)^2 ≤ (X:ℝ)^2 / ((p:ℝ)*q) :=
        big_endpt_sq (by omega : 0 < p) (by omega : 0 < q)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hk) (by positivity)
    · rw [mul_zero]
  · calc
      _ ≤ Lg X ^ 4 * Lg X ^ 4 * (2 * (X:ℝ) * (Q:ℝ)^2 * (Q:ℝ)^2) := by
        gcongr
        · exact ha0 p hp r hr
        · exact ha0 q hq s hs
      _ = _ := by ring

lemma bil_big {X h R Q : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R) (hQ : Q ≤ X)
    (P : Finset ℕ) (hP : P ⊆ Ioc R Q) (σ G : ℕ → ℂ)
    (hσ : ∀ n, ‖σ n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1)
    (a : ℕ → ℕ → ℝ) (ha : ∀ p ∈ P, ∀ r ∈ Ioc R Q, a p r ≠ 0 → p.Coprime r ∧ h.Coprime r)
    (ha0 : ∀ p ∈ P, ∀ r ∈ Ioc R Q, |a p r| ≤ Lg X ^ 4)
    (ha1 : ∀ p ∈ P, ∀ r ∈ Ioc R Q, |a p r| ≤ (r.divisors.card:ℝ)^3 * Lg X ^ 8 / (r:ℝ)) :
  ‖bil X h P σ G (big R Q a h)‖ ^ 2 ≤ 10 * Lg X ^ 150 * ((X:ℝ)^2 / R + X * (Q:ℝ)^8) := by
  have hl : 1 ≤ Lg X :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hX))
  have hl₀ : 0 ≤ Lg X := zero_le_one.trans hl
  have hcs := bil_big_cs (h := h) (R := R) (Q := Q) hX P σ G hσ hG a
  have hdiag := bil_big_diag hX hR hQ P hP a ha1
  have hsum := sum_le_sum (s := P) fun p hp => sum_le_sum (s := P) fun q hq =>
    sum_le_sum (s := Ioc R Q) fun r hr => sum_le_sum (s := Ioc R Q) fun s hs =>
      big_cov_term hR hP a ha ha0 hp hq hr hs
  simp only [sum_add_distrib] at hsum
  have hmain :
      (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ Ioc R Q, ∑ s ∈ Ioc R Q,
        if r = s then |a p r| * |a q r| * ((X:ℝ)^2 / ((p:ℝ)*q) * kern r p q) else 0) ≤
      6 * Lg X ^ 146 * ((X:ℝ)^2 / R) := by
    refine le_trans (le_of_eq ?_) hdiag
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r hr => ?_
    exact sum_ite_eq_of_mem _ r (fun _ =>
      |a p r| * |a q r| * ((X:ℝ)^2 / ((p:ℝ)*q) * kern r p q)) hr
  refine (hcs.trans (mul_le_mul_of_nonneg_left
    (hsum.trans (add_le_add hmain (big_error hP))) hl₀)).trans ?_
  calc
    _ = 6 * Lg X ^ 147 * ((X:ℝ)^2 / R) + 2 * Lg X ^ 9 * (X * (Q:ℝ)^8) := by ring
    _ ≤ 10 * Lg X ^ 150 * ((X:ℝ)^2 / R) + 10 * Lg X ^ 150 * (X * (Q:ℝ)^8) := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      · exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hl (by decide))
          (pow_nonneg hl₀ _) (by norm_num)
      · exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hl (by decide))
          (pow_nonneg hl₀ _) (by norm_num)
    _ = _ := by ring

end ASingle.TI
