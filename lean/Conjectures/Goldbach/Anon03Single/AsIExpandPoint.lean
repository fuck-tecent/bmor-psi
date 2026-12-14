import Conjectures.Goldbach.Anon03Single.AsIExpandDefs

/-!
Use the smooth and rough decomposition from ChowlaCore
(Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation, Apache-2.0).
The truncated divisor sum is complete whenever the smooth part of the
whole product is below the cutoff.
-/

open Finset ArithmeticFunction ChowlaCore
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

private lemma divides_smooth {z n e : ℕ} (hn : 1 ≤ n) :
    e ∣ smoothPart z n ↔ e ∣ n ∧ isSmooth z e := by
  have hs := smoothPart_isSmooth z n
  have hr := roughPart_isRough z n
  have heq := smoothPart_mul_roughPart z n hn
  constructor
  · intro hd
    have hen : e ∣ n := heq ▸ dvd_mul_of_dvd_left hd _
    refine ⟨hen, Nat.pos_of_dvd_of_pos hd hs.1, fun p hp => hs.2 p ?_⟩
    exact Nat.primeFactors_mono hd (Nat.ne_of_gt hs.1) hp
  · rintro ⟨hd, hsm⟩
    rw [← heq] at hd
    exact (coprime_of_isSmooth_isRough hsm hr).dvd_of_dvd_mul_right hd

private lemma sum_smooth {z S h m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : m ∣ n)
    (hc : m.Coprime h) (ht : smoothPart z n < S) :
    (∑ e ∈ smooth z S h, if e ∣ m then (moebius e : ℝ) else 0) =
    if ∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬p ∣ m then 1 else 0 := by
  have hs := smoothPart_isSmooth z m
  have hs0 := Nat.ne_of_gt hs.1
  have hdiv : smoothPart z m ∣ m := ((divides_smooth hm).mp (dvd_refl _)).1
  have hset : (smooth z S h).filter (fun e => e ∣ m) = (smoothPart z m).divisors := by
    ext e
    simp only [smooth, mem_filter, mem_Icc, Nat.mem_divisors, hs0, ne_eq, not_false_eq_true,
      and_true, divides_smooth hm]
    constructor
    · exact fun he => ⟨he.2, he.1.2.1⟩
    · rintro ⟨he, hsm⟩
      have hes := (divides_smooth hn).mpr ⟨he.trans hd,hsm⟩
      have hle := Nat.le_of_dvd (smoothPart_isSmooth z n).1 hes
      exact ⟨⟨⟨hsm.1, hle.trans ht.le⟩,hsm,hc.of_dvd_left he⟩,he⟩
  have hiff : smoothPart z m = 1 ↔
      ∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬p ∣ m := by
    constructor
    · intro he p hp hpm
      obtain ⟨hi,hpr,_⟩ := mem_filter.mp hp
      have hsm : isSmooth z p := by
        refine ⟨hpr.one_le, ?_⟩
        rw [hpr.primeFactors]
        simpa using (mem_Icc.mp hi).2
      have hpdiv := (divides_smooth hm).mpr ⟨hpm,hsm⟩
      exact hpr.not_dvd_one (he ▸ hpdiv)
    · intro hno
      by_contra he
      obtain ⟨p,hpr,hp⟩ := Nat.exists_prime_and_dvd he
      have hpz := hs.2 p (Nat.mem_primeFactors.mpr ⟨hpr,hp,hs0⟩)
      exact hno p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,hpz⟩,hpr,
        hc.of_dvd_left (hp.trans hdiv)⟩) (hp.trans hdiv)
  rw [← sum_filter, hset]
  have hsum := congrArg (fun f : ArithmeticFunction ℝ => f (smoothPart z m))
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply, hiff] using hsum

private lemma sum_smooth_abs {m n : ℕ} (hn : 1 ≤ n) (hd : m ∣ n) (z S h : ℕ) :
    |∑ e ∈ smooth z S h, if e ∣ m then (moebius e : ℝ) else 0| ≤
      (n.divisors.card : ℝ) := by
  have hsub : (smooth z S h).filter (fun e => e ∣ m) ⊆ n.divisors :=
    fun _ he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2.trans hd, Nat.ne_of_gt hn⟩
  rw [← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ (smooth z S h).filter (fun e => e ∣ m), (1 : ℝ) :=
      sum_le_sum fun e _ => by exact_mod_cast abs_moebius_le_one (n := e)
    _ ≤ (n.divisors.card : ℝ) := by simpa using Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)

lemma expand_point {z S W h X s d₁ d₂ m : ℕ}
    (hs : s ∈ smooth z S h) (hm : 1 ≤ m) (hx : s*d₁*d₂*m ≤ X)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (F : ℕ → ℂ) (hF0 : F 0 = 0) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hFC : ∀ v, F v ≠ 0 → v.Coprime h) :
    let n := s*d₁*d₂*m
    let P₁ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
    |(if m.Coprime h ∧ (∀ p ∈ P₁, ¬p ∣ m) ∧ W < d₁*d₂*m then (F (n-h)).re else 0) -
      (∑ e ∈ smooth z S h, if e ∣ m then (moebius e : ℝ) else 0) * (F (n-h)).re| ≤
      if n ≤ S*W ∨ n ∈ tailSet z S X then 2 * (n.divisors.card : ℝ) else 0 := by
  intro n P₁
  obtain ⟨hs1,hsS⟩ := mem_Icc.mp (mem_filter.mp hs).1
  have hn : 1 ≤ n := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs1 hd₁) hd₂) hm
  have hd : m ∣ n := dvd_mul_left _ _
  by_cases he : n ≤ S*W ∨ n ∈ tailSet z S X
  · rw [ite_eq_left he]
    have hb := (Complex.abs_re_le_norm _).trans (hF (n-h))
    have ht : (1 : ℝ) ≤ n.divisors.card := by
      exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hn⟩⟩ :
        0 < n.divisors.card)
    refine (abs_sub _ _).trans ?_
    rw [two_mul, abs_mul]
    apply add_le_add
    · split
      · exact hb.trans ht
      · simp
    · exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (sum_smooth_abs hn hd z S h)
  rw [ite_eq_right he]
  by_cases hne : F (n-h) = 0
  · simp [hne]
  have hh : h ≤ n := by
    by_contra! hl
    exact hne ((congrArg F (Nat.sub_eq_zero_of_le hl.le)).trans hF0)
  have hc : m.Coprime h := ((Nat.coprime_sub_self_left hh).mp (hFC _ hne)).of_dvd_left hd
  have ht : smoothPart z n < S := by
    by_contra! hl
    exact he (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hx⟩,hl⟩))
  have hw : W < d₁*d₂*m := by
    by_contra! hl
    apply he
    left
    exact (show n = s*(d₁*d₂*m) by unfold n; ring).trans_le (Nat.mul_le_mul hsS hl)
  rw [sum_smooth hm hn hd hc ht]
  dsimp only [P₁]
  split_ifs with h₁ h₂ h₃
  · simp
  · exact (h₂ h₁.2.1).elim
  · exact (h₁ ⟨hc,h₃,hw⟩).elim
  · simp

end ASingle.TI
