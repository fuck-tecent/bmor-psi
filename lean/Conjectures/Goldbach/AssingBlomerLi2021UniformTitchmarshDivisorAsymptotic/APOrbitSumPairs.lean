import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitSparse

/-! Total size of the short pair contribution. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


open MeanSum
variable {b : ℕ} {S r : ℝ}

private theorem charge_bad {T U G R A B : ℝ}
    (hu : 100 ≤ U) (hG : 0 ≤ G) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (h : R ≤ B) (hw : 1 ≤ T ∨ U ≤ 10*G) :
    R ≤ A + B*T + 10*B/U*G := by
  have hU : 0 < U := by linarith
  rcases hw with hw|hw
  · exact h.trans ((le_mul_of_one_le_right hB hw).trans
      ((le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right (by positivity))))
  have hf : B ≤ 10*B/U*G := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hU,mul_comm 10 B,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hB
  exact h.trans (hf.trans (le_add_of_nonneg_left (by positivity)))

private theorem bound_sum {R A B F G U : ℝ} (h : R ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hU : 100 ≤ U) (hG : 0 ≤ G) : R ≤ A + B*F + 10*B/U*G := by
  have : 0 < U := by linarith
  exact h.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

private theorem charge : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c b n m : ℕ} {a : ℤ},
    Pad x M N Q c b a → Short N c a n → Short N c a m →
    ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    ‖total M Q c b n m a S r‖ ≤ M/L x^9993 + M*L x^4*failed x n +
      10*(M*L x^4)/W x*(n.gcd m:ℝ) := by
  filter_upwards [total_save,tendsto_L.eventually (eventually_ge_atTop ‖majorHat 0‖)]
    with x hx ht
  intro M N Q c b n m a p hn hm S r hs hS hr
  have hl := zero_lt_one.trans_le p.lone
  by_cases h : clear x n ∧ n ≠ m ∧ (n.gcd m:ℝ) ≤ W x
  · exact bound_sum (hx p hn hm h.2.1 h.1 h.2.2 hs hS hr) (by positivity)
      failed_nonneg p.wlo (Nat.cast_nonneg _)
  refine charge_bad p.wlo (Nat.cast_nonneg _) failed_nonneg (by positivity) (by positivity)
      (total_abs p ht hm) ?_
  by_cases hf : clear x n
  · right
    by_cases hne : n = m
    · subst m
      rw [Nat.gcd_self]
      exact (W_le p.box).trans (by exact_mod_cast hn.lo)
    exact le_trans (le_of_not_ge (fun hh => h ⟨hf,hne,hh⟩))
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
  · left
    simp [failed,hf]

private theorem account {A : Finset ℕ} {T U F V B : ℝ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    (hA : (A.card:ℝ) ≤ N) (hT : 0 ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hB : 0 ≤ B) (hf : ∀ n ∈ A, 0 ≤ f n)
    (hf' : (∑ n ∈ A, f n) ≤ F) (hg : ∀ n ∈ A, (∑ m ∈ A, g n m) ≤ T) :
    (∑ n ∈ A, ∑ m ∈ A, (B + U*f n + V*g n m)) ≤
      N*(N*B) + N*(U*F) + N*(V*T) := by
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · gcongr
  · rw [mul_left_comm U]
    exact mul_le_mul hA (mul_le_mul_of_nonneg_left hf' hU)
      (mul_nonneg hU (sum_nonneg hf)) (by positivity)
  · refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hg) hV) ?_
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_right hA (by positivity)

private theorem scalar_sum {T U : ℝ} (hT : 100 ≤ T) (hU : U = T^10000) :
    N*(N*(M/T^9993)) + N*(M*T^4*(2*N/U)) + N*(10*(M*T^4)/U*(T*N)) ≤
        M * (N:ℝ)^2 / T^9990 := by
  subst U
  have ht : (1:ℝ) ≤ T := by linarith
  have hp : 0 < T := zero_lt_one.trans_le ht
  have hh : T^7 + 2*T^4 + 10*T^5 ≤ T^10 := by
    have ha := pow_le_pow_right₀ ht (by decide : 4 ≤ 7)
    have hb := pow_le_pow_right₀ ht (by decide : 5 ≤ 7)
    have hc := le_self_pow₀ ht (by decide : 3 ≠ 0)
    linarith only [ha,hb,mul_le_mul_of_nonneg_left (hT.trans hc) (pow_nonneg hp.le 7),
      pow_nonneg hp.le 7]
  calc
    _ = M * (N:ℝ)^2 / T^10000 * (T^7 + 2*T^4 + 10*T^5) := by
      field_simp
    _ ≤ M * (N:ℝ)^2 / T^10000 * T^10 :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp

theorem total_sum : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c b : ℕ} {a : ℤ},
    Pad x M N Q c b a → ∀ {A : Finset ℕ}, (∀ n ∈ A, Short N c a n) →
    ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    (∑ n ∈ A, ∑ m ∈ A, ‖total M Q c b n m a S r‖) ≤ M * (N:ℝ)^2 / L x^9990 := by
  filter_upwards [charge] with x hx
  intro M N Q c b a p A hA S r hs hS hr
  have ha : A ⊆ Icc 1 N := fun n hn => mem_Icc.mpr
    ⟨le_trans (by decide) (p.nlarge (hA n hn)),(hA n hn).hi⟩
  have hf : 0 ≤ L x := zero_le_one.trans p.lone
  have hu : 0 ≤ W x := (by norm_num : (0:ℝ) ≤ 100).trans p.wlo
  refine le_trans (sum_le_sum fun n hn => sum_le_sum fun m hm =>
    hx p (hA n hn) (hA m hm) hs hS hr) ?_
  refine le_trans ?_ (scalar_sum (N:=N) (M:=M) (U:=W x) p.large rfl)
  exact account (g:=fun n m => (n.gcd m:ℝ)) (f:=failed x) (card_bound ha)
    (mul_nonneg hf (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf 4))
    (div_nonneg (by positivity) hu) (by positivity)
    (fun _ _ => failed_nonneg) (fail_count p ha) (fun n hn => gcd_count p (hA n hn) ha)

end Frame

end TDAP.Complete
end
