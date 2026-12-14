import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace Goldbach.IsolatedLoggap

open Finset Filter
open scoped ArithmeticFunction Topology

private noncomputable def rejectedMangoldt (H m : ℕ) : ℝ :=
  if H < m ∧ m.Prime then 0 else Λ m

private theorem rejectedMangoldt_nonneg (H m : ℕ) : 0 ≤ rejectedMangoldt H m := by
  unfold rejectedMangoldt
  split <;> positivity

private theorem rejectedMangoldt_sum_le {N H : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ range (N + 1), rejectedMangoldt H m ≤
      (2 * Real.sqrt N + ((H + 1 : ℕ) : ℝ)) * Real.log N := by
  let powers (m : ℕ) : ℝ := if m.Prime then 0 else Λ m
  let small (m : ℕ) : ℝ := if m ≤ H then Λ m else 0
  have hpowers : ∑ m ∈ range (N + 1), powers m = Chebyshev.psi N - Chebyshev.theta N := by
    rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    have heq (m : ℕ) : powers m = Λ m - if m.Prime then Real.log m else 0 := by
      by_cases hm : m.Prime <;> simp [powers, hm, ArithmeticFunction.vonMangoldt_apply_prime]
    simp [heq, sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, sum_filter]
  have hsmall : ∑ m ∈ range (N + 1), small m ≤ ((H + 1 : ℕ) : ℝ) * Real.log N := by
    simp only [small, ← sum_filter]
    calc
      _ ≤ ∑ _m ∈ (range (N + 1)).filter (fun m => m ≤ H), Real.log N := by
        apply sum_le_sum
        intro m hm
        have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hm).1)
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa using Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by exact_mod_cast hmN))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hN))
        exact_mod_cast (card_le_card (t := range (H + 1)) (fun m hm =>
          mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hm).2))).trans_eq (card_range _)
  have hterm (m : ℕ) : rejectedMangoldt H m ≤ powers m + small m := by
    by_cases hp : m.Prime <;> by_cases hs : H < m <;>
      simp [rejectedMangoldt, powers, small, hp, hs, Nat.le_of_not_gt, Nat.not_le_of_gt]
  calc
    _ ≤ ∑ m ∈ range (N + 1), (powers m + small m) := sum_le_sum fun m _ => hterm m
    _ ≤ _ := by
      rw [sum_add_distrib, hpowers, add_mul]
      exact add_le_add (Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)) hsmall



noncomputable def ternaryRejectedBound (N H : ℕ) : ℝ :=
  3 * ((N : ℝ) + 1) * (Real.log N)^3 * (2 * Real.sqrt N + ((H : ℝ) + 1))



theorem exists_ternary_primes_of_weight_exceeds_rejectedBound {N H : ℕ} (hN : 1 ≤ N)
    {T : Finset (ℕ × ℕ × ℕ)} (htotal : ∀ t ∈ T, t.1 + t.2.1 + t.2.2 = N)
    {f g w : ℕ → ℝ}
    (hf : ∀ m ≤ N, 0 ≤ f m ∧ f m ≤ Λ m)
    (hg : ∀ m ≤ N, 0 ≤ g m ∧ g m ≤ Λ m)
    (hw : ∀ m ≤ N, 0 ≤ w m ∧ w m ≤ Λ m)
    (hcount : ternaryRejectedBound N H < ∑ t ∈ T, f t.1 * g t.2.1 * w t.2.2) :
    ∃ t ∈ T, (H < t.1 ∧ t.1.Prime) ∧ (H < t.2.1 ∧ t.2.1.Prime) ∧
      (H < t.2.2 ∧ t.2.2.Prime) := by
  classical
  let L := Real.log (N : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  have hΛ (m : ℕ) (hm : m ≤ N) : Λ m ≤ L := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hL
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by exact_mod_cast hm))
  have hslice (F : (ℕ × ℕ × ℕ) → ℕ × ℕ) (hF : Set.InjOn F T)
      (hFbound : ∀ t ∈ T, (F t).1 ≤ N ∧ (F t).2 ≤ N) :
      ∑ t ∈ T, rejectedMangoldt H (F t).1 ≤
        ((N : ℝ) + 1) * ((2 * Real.sqrt N + ((H : ℝ) + 1)) * L) := by
    let R := range (N + 1)
    have hsub : T.image F ⊆ R ×ˢ R := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hFbound t ht).1),
        mem_range.mpr (Nat.lt_succ_of_le (hFbound t ht).2)⟩
    calc
      _ ≤ ∑ t ∈ R ×ˢ R, rejectedMangoldt H t.1 :=
        sum_le_sum_of_injOn F hF hsub (fun _ _ => le_rfl)
          (fun t _ _ => rejectedMangoldt_nonneg H t.1)
      _ = ((N : ℝ) + 1) * (∑ m ∈ R, rejectedMangoldt H m) := by
        simp [R, sum_product, nsmul_eq_mul, ← mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [R, L, Nat.cast_add, Nat.cast_one] using rejectedMangoldt_sum_le (H := H) hN
  have hfirst := hslice (fun t => (t.1, t.2.1)) (by
    rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ ha' heq
    have h₁ : a + b + c = N := htotal _ ha
    have h₂ : a' + b' + c' = N := htotal _ ha'
    change (a,b) = (a',b') at heq
    simp only [Prod.mk.injEq] at heq ⊢
    omega) (fun t ht => by have h := htotal t ht; exact ⟨by omega, by omega⟩)
  have hsecond := hslice (fun t => (t.2.1, t.2.2)) (by
    rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ ha' heq
    have h₁ : a + b + c = N := htotal _ ha
    have h₂ : a' + b' + c' = N := htotal _ ha'
    change (b,c) = (b',c') at heq
    simp only [Prod.mk.injEq] at heq ⊢
    omega) (fun t ht => by have h := htotal t ht; exact ⟨by omega, by omega⟩)
  have hthird := hslice (fun t => (t.2.2, t.1)) (by
    rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ ha' heq
    have h₁ : a + b + c = N := htotal _ ha
    have h₂ : a' + b' + c' = N := htotal _ ha'
    change (c,a) = (c',a') at heq
    simp only [Prod.mk.injEq] at heq ⊢
    omega) (fun t ht => by have h := htotal t ht; exact ⟨by omega, by omega⟩)
  by_contra hnone
  have hterm (t : ℕ × ℕ × ℕ) (ht : t ∈ T) :
      f t.1 * g t.2.1 * w t.2.2 ≤
        (rejectedMangoldt H t.1 + rejectedMangoldt H t.2.1 + rejectedMangoldt H t.2.2) * L^2 := by
    have hsum := htotal t ht
    obtain ⟨hf₀, hf₁⟩ := hf t.1 (by omega)
    obtain ⟨hg₀, hg₁⟩ := hg t.2.1 (by omega)
    obtain ⟨hw₀, hw₁⟩ := hw t.2.2 (by omega)
    have hfL := hf₁.trans (hΛ t.1 (by omega))
    have hgL := hg₁.trans (hΛ t.2.1 (by omega))
    have hwL := hw₁.trans (hΛ t.2.2 (by omega))
    have ha := rejectedMangoldt_nonneg H t.1
    have hb := rejectedMangoldt_nonneg H t.2.1
    have hc := rejectedMangoldt_nonneg H t.2.2
    have hblock : ¬ ((H < t.1 ∧ t.1.Prime) ∧ (H < t.2.1 ∧ t.2.1.Prime) ∧
        (H < t.2.2 ∧ t.2.2.Prime)) := fun hgot => hnone ⟨t, ht, hgot⟩
    have hfail : ¬ (H < t.1 ∧ t.1.Prime) ∨ ¬ (H < t.2.1 ∧ t.2.1.Prime) ∨
        ¬ (H < t.2.2 ∧ t.2.2.Prime) := by
      exact (not_and_or.mp hblock).imp id not_and_or.mp
    rw [sq]
    rcases hfail with hbad | hbad | hbad
    · have hbad' : f t.1 ≤ rejectedMangoldt H t.1 := by simpa [rejectedMangoldt, hbad] using hf₁
      calc
        _ ≤ rejectedMangoldt H t.1 * L * L := by gcongr
        _ ≤ _ := by rw [mul_assoc]; gcongr; linarith
    · have hbad' : g t.2.1 ≤ rejectedMangoldt H t.2.1 := by
        simpa [rejectedMangoldt, hbad] using hg₁
      calc
        _ ≤ L * rejectedMangoldt H t.2.1 * L := by gcongr
        _ ≤ _ := by rw [mul_comm L, mul_assoc]; gcongr; linarith
    · have hbad' : w t.2.2 ≤ rejectedMangoldt H t.2.2 := by
        simpa [rejectedMangoldt, hbad] using hw₁
      calc
        _ ≤ L * L * rejectedMangoldt H t.2.2 := by gcongr
        _ ≤ _ := by rw [mul_comm (L * L)]; gcongr; linarith
  have hsum := add_le_add (add_le_add hfirst hsecond) hthird
  apply (not_lt_of_ge ?_) hcount
  calc
    _ ≤ ∑ t ∈ T, (rejectedMangoldt H t.1 + rejectedMangoldt H t.2.1 +
        rejectedMangoldt H t.2.2) * L^2 := sum_le_sum hterm
    _ ≤ ternaryRejectedBound N H := by
      rw [← sum_mul, sum_add_distrib, sum_add_distrib]
      refine (mul_le_mul_of_nonneg_right hsum (sq_nonneg L)).trans_eq ?_
      unfold L ternaryRejectedBound
      ring



theorem eventually_ternaryRejectedBound_lt {κ c : ℝ} (hκ : κ < 1/4) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ Real.sqrt N →
      ternaryRejectedBound N H < c * (N : ℝ)^(2-2*κ : ℝ) := by
  let δ : ℝ := 1/2-2*κ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hε : 0 < c/48 := by positivity
  have hlog := ((isLittleO_log_rpow_rpow_atTop 3 hδ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound hε
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog] with N hN hL
  intro H hH
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hlog₀ := Real.log_nonneg hN₁
  have hlog' : (Real.log (N : ℝ))^3 ≤ c/48 * (N : ℝ)^δ := by
    have h3 : (Real.log (N : ℝ))^(3 : ℝ) = (Real.log (N : ℝ))^(3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog₀ 3),
      abs_of_nonneg (Real.rpow_nonneg hN₀.le _), h3] using hL
  have hsqrt : 1 ≤ Real.sqrt (N : ℝ) := by simpa using Real.sqrt_le_sqrt hN₁
  have hsqrt' : 2 * Real.sqrt (N : ℝ) + ((H : ℝ) + 1) ≤ 4 * Real.sqrt (N : ℝ) := by linarith
  have hnum : (N : ℝ) + 1 ≤ 2 * N := by linarith
  have hrpow : (N : ℝ) * (N : ℝ)^δ * Real.sqrt (N : ℝ) = (N : ℝ)^(2-2*κ : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
    congr 1
    dsimp [δ]
    ring
  calc
    _ ≤ 3 * (2 * (N : ℝ)) * (c/48 * (N : ℝ)^δ) * (4 * Real.sqrt N) := by
      unfold ternaryRejectedBound
      gcongr
    _ = (c/2) * (N : ℝ)^(2-2*κ : ℝ) := by rw [← hrpow]; ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hN₀ _)

end Goldbach.IsolatedLoggap
