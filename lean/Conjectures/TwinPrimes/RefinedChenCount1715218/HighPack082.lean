import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack058

section PartHighMainAux

namespace Chen1715.High

open Finset
open scoped Classical

noncomputable section

theorem totient_ratio_le_divisors {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/(n.totient:ℝ) ≤ n.divisors.card := by
  rw [cast_totient_product n]
  have hF (p : ℕ) (hp : p ∈ n.primeFactors) : (1:ℝ)/2 ≤ 1 - (1:ℝ)/p := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp']
  let R : ℝ := ∏ p ∈ n.primeFactors, (1-(1:ℝ)/p)
  have hR0 : 0 < R := prod_pos fun p hp => (by norm_num : (0:ℝ)<1/2).trans_le (hF p hp)
  have hc : (n:ℝ)/(n*R) = R⁻¹ := by
    have h₀ : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp
  change (n:ℝ)/(n*R) ≤ _
  rw [hc]
  have hC : (1/2:ℝ)^n.primeFactors.card ≤ R := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) hF
  have h₂ : (2:ℝ)^n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← prod_const]
    exact_mod_cast (show (∏ _p ∈ n.primeFactors, (2:ℕ)) ≤ _ from
      prod_le_prod fun p hp => by
        have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
          (Nat.dvd_of_mem_primeFactors hp)
        omega)
  have hP := inv_le_inv₀ hR0 (by positivity : (0:ℝ)<(1/2:ℝ)^n.primeFactors.card) |>.mpr hC
  have hP' : R⁻¹ ≤ (2:ℝ)^n.primeFactors.card := by
    simpa only [one_div,inv_pow,inv_inv] using hP
  exact hP'.trans h₂

theorem accepted_drop {E e q t i : ℕ} (he : e ∈ aux E) (h : ¬accepted q t i e) :
    E ≠ 1 ∧ e.Prime ∧ E < e ∧ e ∣ q*t*i := by
  unfold aux at he
  split_ifs at he with hE
  · have he' : e=1 := mem_singleton.mp he
    subst e
    exact False.elim (h (by simp [accepted]))
  · obtain ⟨he',heP⟩ := mem_filter.mp he
    exact ⟨hE,heP,(mem_Ioc.mp he').1,not_not.mp ((coprime_conditions_iff heP).not.mp h)⟩

theorem bad_with_aux_subset {E : ℕ} (A T : Finset ℕ) {m i : ℕ}
    (hm : 0 < m) (hi : 0 < i) :
    (∑ q ∈ A, ∑ t ∈ T, ∑ e ∈ aux E,
      if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then (1:ℝ) else 0) ≤
    ((m*i+2).divisors.card:ℝ)^2 * (((m*i+2)*(m*i)).divisors.card:ℝ) := by
  have h : (∑ q ∈ A, ∑ t ∈ T, ∑ e ∈ aux E,
      if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then (1:ℝ) else 0) ≤
      ((badAuxiliary A T (aux E) m i).card:ℝ) := by
    rw [card_eq_sum_ones]
    push_cast
    unfold badAuxiliary
    simp only [Finset.sum_filter, Finset.sum_product]
    refine sum_le_sum fun q _ => sum_le_sum fun t _ => sum_le_sum fun e he => ?_
    split_ifs with hh hh'
    · exact le_rfl
    · exact False.elim (hh' ⟨hh.2,(accepted_drop he hh.1).2.2.2⟩)
    · norm_num
    · exact le_rfl
  exact h.trans (by exact_mod_cast card_badAuxiliary_le A T (aux E) hm hi)

private theorem mod_prod_qti_nonzero {q t i : ℕ} (hq : 0 < q) (ht : 0 < t) (hi : 0 < i) :
    q*t*i ≠ 0 := (Nat.mul_pos (Nat.mul_pos hq ht) hi).ne'

theorem card_rejected {E q t i : ℕ} (hq : 0 < q) (ht : 0 < t) (hi : 0 < i) :
    ((aux E).filter (fun e => ¬ accepted q t i e)).card ≤ (q*t*i).divisors.card := by
  apply card_le_card
  intro e he
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact Nat.mem_divisors.mpr ⟨(accepted_drop he h).2.2.2, mod_prod_qti_nonzero hq ht hi⟩

theorem card_rejected_one {q t i : ℕ} :
    ((aux 1).filter (fun e => ¬ accepted q t i e)).card = 0 := by simp [aux,accepted]

end
end Chen1715.High

end PartHighMainAux

section PartHighErrBounds

namespace Chen1715.High

open Finset
open scoped Classical

noncomputable section

def W (q t m i : ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) : ℂ :=
  (B m:ℂ)*(F i:ℂ)*α q*β t

private theorem card_long_le (M : ℕ) : (longRow M).card ≤ M := by
  exact (card_filter_le _ _).trans_eq (by rw [Nat.card_Ioc]; omega)

private theorem card_short (N : ℕ) : (shortRow N).card = N := by
  unfold shortRow
  rw [Nat.card_Ioc]
  omega

private theorem long_subset (M : ℕ) : longRow M ⊆ Icc 1 (2*M) := by
  intro m hm
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
  exact mem_Icc.mpr ⟨by omega,hu⟩

private theorem short_pos {N i : ℕ} (hi : i ∈ shortRow N) : 0 < i :=
  Nat.zero_lt_of_lt (mem_Ioc.mp hi).1

theorem center_column_norm {M N : ℕ} (Q T : Finset ℕ)
    (α β : ℕ → ℂ) (B F : ℕ → ℝ) {C P D : ℝ}
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hQ : 0 ∉ Q) (hT : 0 ∉ T)
    (hW : ∀ m ∈ longRow M, ∀ i ∈ shortRow N, ∀ q ∈ Q, ∀ t ∈ T,
      ‖W q t m i α β B F‖ ≤ C)
    (hPrime : ∀ t ∈ T, β t ≠ 0 → primeMass t ≤ P)
    (hφ : ∀ q ∈ Q, ∀ t ∈ T, ‖(1:ℝ)/((q*t).totient:ℝ)‖ ≤ D) :
    ‖mainColumn M N Q T α β B F‖ ≤
      (Q.card:ℝ)*T.card*N*(C*(4*(M:ℝ))*P*D) := by
  let f (q t i m : ℕ) : ℝ :=
    ‖W q t m i α β B F * ((rowMain q t m i - exactMain q t m i : ℝ):ℂ)‖
  have hs : (∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T, f q t i m) =
    ∑ q ∈ Q, ∑ t ∈ T, ∑ i ∈ shortRow N, ∑ m ∈ longRow M, f q t i m := by
    calc
      _ = ∑ m ∈ longRow M, ∑ q ∈ Q, ∑ t ∈ T, ∑ i ∈ shortRow N, f q t i m := by
        apply sum_congr rfl
        intro m _
        calc
          _ = ∑ q ∈ Q, ∑ i ∈ shortRow N, ∑ t ∈ T, f q t i m := sum_comm
          _ = _ := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q ∈ Q, ∑ m ∈ longRow M, ∑ t ∈ T, ∑ i ∈ shortRow N, f q t i m := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro q _
        calc
          _ = ∑ t ∈ T, ∑ m ∈ longRow M, ∑ i ∈ shortRow N, f q t i m := sum_comm
          _ = _ := sum_congr rfl fun _ _ => sum_comm
  have hterm (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T) (i : ℕ) (hi : i ∈ shortRow N) :
      (∑ m ∈ longRow M, ‖W q t m i α β B F * ((rowMain q t m i - exactMain q t m i : ℝ):ℂ)‖) ≤
        C*(4*(M:ℝ))*P*D := by
    by_cases hb : β t = 0
    · simp [W,hb]
      positivity
    have hqp : 0 < q := Nat.pos_of_ne_zero (fun h => hQ (h ▸ hq))
    have htp : 0 < t := Nat.pos_of_ne_zero (fun h => hT (h ▸ ht))
    have hPos : 0 ≤ 1/((q*t).totient:ℝ) := by positivity
    calc
      _ ≤ ∑ m ∈ longRow M, C *
        |(if m.Coprime t then (1:ℝ)/((q*t).totient) else 0) - 1/((q.totient:ℝ)*t)| := by
        apply sum_le_sum
        intro m hm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul (hW m hm i hi q hq t ht) exactMain_sub_rowMain (abs_nonneg _) hC
      _ ≤ C*((2*((2*M:ℕ):ℝ))*primeMass t/((q*t).totient:ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_center_loss (longRow M) (long_subset M) hqp htp) hC
      _ = C*(4*(M:ℝ))*primeMass t*(1/((q*t).totient:ℝ)) := by push_cast; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hPrime t ht hb) (by positivity))
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg hPos] using hφ q hq t ht) hPos (by positivity)
  unfold mainColumn cellSum
  change ‖∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T,
    W q t m i α β B F * ((rowMain q t m i - exactMain q t m i : ℝ):ℂ)‖ ≤ _
  calc
    _ ≤ ∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T,
      ‖W q t m i α β B F * ((rowMain q t m i - exactMain q t m i : ℝ):ℂ)‖ := by
      refine (norm_sum_le ..).trans (sum_le_sum fun m _ => (norm_sum_le ..).trans ?_)
      refine sum_le_sum fun i _ => (norm_sum_le ..).trans (sum_le_sum fun q _ => norm_sum_le ..)
    _ ≤ _ := by
      change (∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T, f q t i m) ≤ _
      rw [hs]
      refine (sum_le_sum fun q hq => sum_le_sum fun t ht =>
        sum_le_sum fun i hi => hterm q hq t ht i hi).trans_eq ?_
      simp only [sum_const, nsmul_eq_mul, card_short]
      ring

private theorem cellSum_aux_swap {M N E : ℕ} (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ e ∈ aux E, cellSum M N Q T α β B F (fun q t m i => g e q t m i)) =
    ∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T, ∑ e ∈ aux E,
      W q t m i α β B F*g e q t m i := by
  unfold cellSum W
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  exact sum_comm

set_option maxHeartbeats 1000000 in
theorem discarded_count_norm {M N E : ℕ} (Q T : Finset ℕ)
    (α β : ℕ → ℂ) (B F : ℕ → ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hW : ∀ m ∈ longRow M, ∀ i ∈ shortRow N, ∀ q ∈ Q, ∀ t ∈ T,
      ‖W q t m i α β B F‖ ≤ C)
    (hτ : ∀ m ∈ longRow M, ∀ i ∈ shortRow N,
      ((m*i+2).divisors.card:ℝ) ≤ D ∧ (((m*i+2)*(m*i)).divisors.card:ℝ) ≤ D) :
    ‖∑ e ∈ aux E, discardedCount M N Q T α β B F e‖ ≤ (M:ℝ)*N*(C*D^3) := by
  unfold discardedCount
  rw [cellSum_aux_swap]
  have hrow (m : ℕ) (hm : m ∈ longRow M) (i : ℕ) (hi : i ∈ shortRow N) :
      ‖∑ q ∈ Q, ∑ t ∈ T, ∑ e ∈ aux E,
        W q t m i α β B F * (if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then 1 else 0)‖ ≤ C*D^3 := by
    have hm₀ := (long_subset M hm |> mem_Icc.mp).1
    have hC' := bad_with_aux_subset (E := E) Q T (by omega : 0 < m) (short_pos hi)
    have hD' := hτ m hm i hi
    have hh : ((m*i+2).divisors.card:ℝ)^2 * (((m*i+2)*(m*i)).divisors.card:ℝ) ≤ D^3 := by
      rw [pow_succ D 2]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hD'.1 _) hD'.2
        (Nat.cast_nonneg _) (by positivity)
    calc
      _ ≤ ∑ q ∈ Q, ∑ t ∈ T, ∑ e ∈ aux E,
          ‖W q t m i α β B F * (if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then 1 else 0)‖ := by
        refine (norm_sum_le ..).trans (sum_le_sum fun q _ => (norm_sum_le ..).trans ?_)
        exact sum_le_sum fun t _ => norm_sum_le ..
      _ ≤ ∑ q ∈ Q, ∑ t ∈ T, ∑ e ∈ aux E,
          C*(if ¬ accepted q t i e ∧ q*t ∣ m*i+2 then 1 else 0) := by
        refine sum_le_sum fun q hq => sum_le_sum fun t ht => sum_le_sum fun e _ => ?_
        split_ifs <;> simp only [mul_one,mul_zero,norm_zero] <;> first | exact hW m hm i hi q hq t ht | exact le_rfl
      _ ≤ _ := by
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hC'.trans hh) hC
  calc
    _ ≤ ∑ m ∈ longRow M, ∑ i ∈ shortRow N, C*D^3 := by
      refine (norm_sum_le ..).trans (sum_le_sum fun m hm => (norm_sum_le ..).trans ?_)
      exact sum_le_sum (hrow m hm)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, card_short]
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_long_le M))
        (show 0 ≤ (N:ℝ)*(C*D^3) by positivity)
      exact h.trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem discarded_main_norm {M N E : ℕ} (Q T : Finset ℕ)
    (α β : ℕ → ℂ) (B F : ℕ → ℝ) {C D R : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : 0 ∉ Q) (hT : 0 ∉ T)
    (hW : ∀ m ∈ longRow M, ∀ i ∈ shortRow N, ∀ q ∈ Q, ∀ t ∈ T,
      ‖W q t m i α β B F‖ ≤ C)
    (hτ : ∀ i ∈ shortRow N, ∀ q ∈ Q, ∀ t ∈ T, ((q*t*i).divisors.card:ℝ) ≤ D)
    (hφ : ∀ q ∈ Q, ∀ t ∈ T, ‖(1:ℝ)/((q*t).totient:ℝ)‖ ≤ R) :
    ‖∑ e ∈ aux E, discardedMain M N Q T α β B F e‖ ≤ (M:ℝ)*N*(Q.card:ℝ)*T.card*(C*D*R) := by
  unfold discardedMain
  rw [cellSum_aux_swap]
  have hrow (m : ℕ) (hm : m ∈ longRow M) (i : ℕ) (hi : i ∈ shortRow N)
      (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T) :
      ‖∑ e ∈ aux E,
        W q t m i α β B F * (if ¬ accepted q t i e then (rowMain q t m i:ℂ) else 0)‖ ≤ C*D*R := by
    have hqp : 0 < q := Nat.pos_of_ne_zero (fun h => hQ (h ▸ hq))
    have htp : 0 < t := Nat.pos_of_ne_zero (fun h => hT (h ▸ ht))
    have hPos : 0 ≤ 1/((q*t).totient:ℝ) := by positivity
    have hRow : ‖(rowMain q t m i:ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs, rowMain]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        have ht' := (reciprocal_totient_loss hqp htp).1
        have hφ' := hφ q hq t ht
        rw [Real.norm_eq_abs,abs_of_nonneg hPos] at hφ'
        linarith only [ht',hφ']
      · simpa only [abs_zero] using hR
    have hcard : (((aux E).filter (fun e => ¬ accepted q t i e)).card:ℝ) ≤ D := by
      exact (Nat.cast_le.mpr (card_rejected hqp htp (short_pos hi))).trans (hτ i hi q hq t ht)
    calc
      _ ≤ ∑ e ∈ aux E,
        ‖W q t m i α β B F * (if ¬ accepted q t i e then (rowMain q t m i:ℂ) else 0)‖ := norm_sum_le ..
      _ ≤ ∑ e ∈ aux E, (if ¬ accepted q t i e then C*R else 0) := by
        apply sum_le_sum
        intro e _
        by_cases h : ¬ accepted q t i e
        · rw [ite_eq_left h,ite_eq_left h,norm_mul]
          exact mul_le_mul (hW m hm i hi q hq t ht) hRow (norm_nonneg _) hC
        · rw [ite_eq_right h,ite_eq_right h,mul_zero,norm_zero]
      _ = (((aux E).filter (fun e => ¬ accepted q t i e)).card:ℝ)*(C*R) := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC hR)).trans_eq (by ring)
  calc
    _ ≤ ∑ m ∈ longRow M, ∑ i ∈ shortRow N, ∑ q ∈ Q, ∑ t ∈ T, C*D*R := by
      refine (norm_sum_le ..).trans (sum_le_sum fun m hm => (norm_sum_le ..).trans ?_)
      refine sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum fun q hq =>
        (norm_sum_le ..).trans (sum_le_sum fun t ht => hrow m hm i hi q hq t ht))
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, card_short]
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_long_le M))
        (show 0 ≤ (N:ℝ)*(Q.card*(T.card*(C*D*R))) by positivity)
      calc
        _ ≤ (M:ℝ)*(N*(Q.card*(T.card*(C*D*R)))) := h
        _ = _ := by ring

theorem discard_one {M N : ℕ} (Q T : Finset ℕ)
    (α β : ℕ → ℂ) (B F : ℕ → ℝ) :
    discardedCount M N Q T α β B F 1 = 0 ∧ discardedMain M N Q T α β B F 1 = 0 := by
  simp [discardedCount,discardedMain,cellSum,accepted]

end
end Chen1715.High

end PartHighErrBounds

section PartHighAverageBound

namespace Chen1715.High

open Finset
open scoped Classical

noncomputable section

def averageRow (M N E : ℕ) (Q T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) : ℂ :=
  (∑ e ∈ aux E, rowColumn M N Q T α β B F e)/(aux E).card

theorem average_difference {M N E : ℕ} (Q T : Finset ℕ)
    (α β : ℕ → ℂ) (B F : ℕ → ℝ) (he : (aux E).Nonempty) :
    exactColumn M N Q T α β B F - averageRow M N E Q T α β B F =
      mainColumn M N Q T α β B F +
      ((∑ e ∈ aux E, discardedCount M N Q T α β B F e) -
        (∑ e ∈ aux E, discardedMain M N Q T α β B F e))/(aux E).card := by
  have h : ((aux E).card:ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr he).ne'
  have hEq := sum_congr (s₁ := aux E) rfl (fun e _ => exact_sub_row M N Q T α β B F e)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hEq
  unfold averageRow
  field_simp [h]
  linear_combination hEq

theorem average_difference_bound {M N E : ℕ} (Q T : Finset ℕ)
    (α β : ℕ → ℂ) (B F : ℕ → ℝ) (he : (aux E).Nonempty)
    {U V W : ℝ}
    (h₁ : ‖mainColumn M N Q T α β B F‖ ≤ U)
    (h₂ : ‖∑ e ∈ aux E, discardedCount M N Q T α β B F e‖ ≤ V)
    (h₃ : ‖∑ e ∈ aux E, discardedMain M N Q T α β B F e‖ ≤ W) :
    ‖exactColumn M N Q T α β B F - averageRow M N E Q T α β B F‖ ≤
      U + (V+W)/((aux E).card:ℝ) := by
  rw [average_difference Q T α β B F he]
  refine (norm_add_le ..).trans (add_le_add h₁ ?_)
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sub_le ..).trans (add_le_add h₂ h₃))
    (Nat.cast_nonneg _)

theorem average_difference_one {M N : ℕ} (Q T : Finset ℕ)
    (α β : ℕ → ℂ) (B F : ℕ → ℝ) :
    exactColumn M N Q T α β B F - averageRow M N 1 Q T α β B F =
      mainColumn M N Q T α β B F := by
  have he : (aux 1).Nonempty := by simp [aux]
  rw [average_difference Q T α β B F he]
  obtain ⟨hC,hM⟩ := discard_one (M := M) (N := N) Q T α β B F
  simp [aux,hC,hM]

end
end Chen1715.High

end PartHighAverageBound
