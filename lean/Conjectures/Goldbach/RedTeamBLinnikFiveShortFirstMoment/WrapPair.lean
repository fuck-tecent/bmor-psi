import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.FinishDefs
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineDefs

/-! Removing the modular wrap in a sum of prime pairs. The local weights are from
BlueLinnikSubpowerTripleVariance.FiberTests and BinaryReduction. -/

open Finset GBLin
open GBLin.Fiber (primeAt normW)

namespace Five

private lemma wrap_primeAt {M : ℕ} (hM : 0 < M) (N t : ℕ) :
    0 ≤ primeAt M N t ∧ primeAt M N t ≤ pw t := by
  have hw : normW M ≤ 1 := by
    unfold normW
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.totient_le M
  have hw₀ : 0 ≤ normW M := by unfold normW; positivity
  unfold primeAt
  split
  · exact ⟨mul_nonneg hw₀ (pw_nonneg _), mul_le_of_le_one_left (pw_nonneg _) hw⟩
  · exact ⟨le_rfl, pw_nonneg _⟩

private lemma wrap_pw_log {p n : ℕ} (h : p ≤ n) : pw p ≤ Real.log n := by
  unfold pw
  split
  · next hp =>
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
  · exact Real.log_natCast_nonneg _

private lemma wrap_interval {p q n N s : ℕ} (hN : N ≤ n) (hs : s < n)
    (hp : p < N) (hq : q < N) (h : (p : ZMod N) + q + s = (n : ZMod N))
    (hne : p + q ≠ n - s) :
    p ∈ range (n-N+1) ∪ Ico (N-s) N := by
  rw [mem_union, mem_range, mem_Ico]
  rcases lt_or_gt_of_ne (show p + q + s ≠ n by omega) with hlt|hgt
  · have hd : N ∣ n - (p + q + s) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlt.le, Nat.cast_add, Nat.cast_add, h, sub_self]
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    omega
  · have hd : N ∣ p + q + s - n := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hgt.le, Nat.cast_add, Nat.cast_add, h, sub_self]
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hd
    omega

theorem wrap_pair {n N s M T : ℕ} [NeZero T]
    (he : N = M*T) (hN : N ≤ n) (hs : s < n)
    (p q : ZMod T → ℕ) (hp : ∀ t, p t < N) (hq : ∀ t, q t < N)
    (hi : Function.Injective p)
    (h : ∀ t, (p t : ZMod N) + q t + s = (n : ZMod N)) :
    (∑ t : ZMod T, primeAt M N (p t) * primeAt M N (q t)) ≤
      Five.rep (n-s) + 2 * ((n-N:ℕ) + s + 1 : ℝ) * (Real.log n)^2 := by
  have hM : 0 < M := by
    by_contra! h0
    have := hp 0
    simp [he, Nat.eq_zero_of_le_zero h0] at this
  let F (t : ZMod T) := primeAt M N (p t) * primeAt M N (q t)
  have hF (t : ZMod T) : F t ≤ pw (p t) * pw (q t) :=
    mul_le_mul (wrap_primeAt hM _ _).2 (wrap_primeAt hM _ _).2
      (wrap_primeAt hM _ _).1 (pw_nonneg _)
  let S := univ.filter fun t => p t + q t = n - s
  let E := univ.filter fun t => p t + q t ≠ n - s
  have hS : (∑ t ∈ S, F t) ≤ Five.rep (n-s) := by
    have hsub : S.image p ⊆ range (n-s+1) := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hr
      have heq := (mem_filter.mp ht).2
      rw [mem_range]
      omega
    calc
      _ ≤ ∑ t ∈ S, pw (p t) * pw (n-s-p t) := by
        apply sum_le_sum
        intro t ht
        have heq := (mem_filter.mp ht).2
        rw [show n-s-p t = q t by omega]
        exact hF t
      _ = ∑ r ∈ S.image p, pw r * pw (n-s-r) := by rw [sum_image hi.injOn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (pw_nonneg _) (pw_nonneg _))
  have hcard : E.card ≤ n-N+s+1 := by
    have hmaps : Set.MapsTo p E (range (n-N+1) ∪ Ico (N-s) N : Finset ℕ) := by
      intro t ht
      exact wrap_interval hN hs (hp t) (hq t) (h t) (mem_filter.mp ht).2
    refine (card_le_card_of_injOn p hmaps hi.injOn).trans ((card_union_le _ _).trans ?_)
    rw [card_range, Nat.card_Ico]
    omega
  have hE : (∑ t ∈ E, F t) ≤ 2 * ((n-N:ℕ) + s + 1 : ℝ) * (Real.log n)^2 := by
    calc
      _ ≤ ∑ _t ∈ E, (Real.log n)^2 := by
        apply sum_le_sum
        intro t _
        rw [sq]
        exact (hF t).trans (mul_le_mul (wrap_pw_log ((hp t).le.trans hN))
          (wrap_pw_log ((hq t).le.trans hN)) (pw_nonneg _) (Real.log_natCast_nonneg _))
      _ = (E.card:ℝ) * (Real.log n)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hc : (E.card:ℝ) ≤ ((n-N:ℕ) + s + 1 : ℝ) := by exact_mod_cast hcard
        linarith [Nat.cast_nonneg (α := ℝ) E.card]
  rw [← sum_filter_add_sum_filter_not univ (fun t => p t + q t = n - s) F]
  exact add_le_add hS hE

end Five
