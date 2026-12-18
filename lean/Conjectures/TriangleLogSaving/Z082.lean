import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Conjectures.TriangleLogSaving.A062

open Finset ArithmeticFunction

namespace TriangleZ082

-- The exceptional summands are non-primes and the prime 2.
private noncomputable def exc (n : ℕ) : ℝ :=
  (if ¬ n.Prime then vonMangoldt n else 0) + (if n = 2 then vonMangoldt n else 0)

private lemma exc_nn (n : ℕ) : 0 ≤ exc n := by
  unfold exc
  exact add_nonneg (ite_nonneg vonMangoldt_nonneg le_rfl) (ite_nonneg vonMangoldt_nonneg le_rfl)

private lemma log_bound (x : ℝ) (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.sqrt_eq_rpow]
  linarith

private lemma weight_le {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    vonMangoldt n ≤ Real.log (k : ℝ) := by
  have h : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact vonMangoldt_le_log.trans (Real.log_le_log h (by exact_mod_cast hnk))

private lemma exc_sum (B : ℝ) (hb : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ B * Real.sqrt x)
    (k : ℕ) (hk : 3 ≤ k) :
    (∑ n ∈ Icc 1 (k - 1), exc n) ≤ (|B| + 2) * Real.sqrt k := by
  unfold exc
  rw [sum_add_distrib, ← sum_filter, sum_ite_eq', ite_eq_left
    (show 2 ∈ Icc 1 (k - 1) by rw [mem_Icc]; omega), add_mul]
  refine add_le_add ?_ ((weight_le (by decide : 1 ≤ 2) (by omega : 2 ≤ k)).trans
    (log_bound _ (Nat.cast_nonneg k)))
  have h := hb (k : ℝ)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _)))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn₁
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁, by omega⟩, hn₂⟩

private lemma flip (k : ℕ) :
    (∑ a ∈ Icc 1 (k - 1), exc (k - a)) = ∑ a ∈ Icc 1 (k - 1), exc a := by
  refine sum_bij (fun a _ => k - a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_Icc] at ha ⊢
    omega
  · intro a ha b hb he
    rw [mem_Icc] at ha hb
    omega
  · intro b hb
    rw [mem_Icc] at hb
    exact ⟨k-b, by rw [mem_Icc]; omega, by omega⟩

private lemma exc_eq (n : ℕ) (h : ¬(n.Prime ∧ n ≠ 2)) :
    exc n = vonMangoldt n := by
  by_cases hn : n = 2
  · subst n
    simp [exc, Nat.prime_two]
  have hp : ¬n.Prime := fun hp => h ⟨hp, hn⟩
  simp [exc, hp, hn]

private noncomputable def mainTerm (k a : ℕ) : ℝ :=
  if Even k ∧ a.Prime ∧ (k - a).Prime then (Real.log (k : ℝ)) ^ 2 else 0

private lemma split_term (k a : ℕ) (ha : a ∈ Icc 1 (k - 1)) :
    vonMangoldt a * vonMangoldt (k - a) ≤
      mainTerm k a + Real.log k * (exc a + exc (k - a)) := by
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
  have h₁ := weight_le ha₁ (by omega : a ≤ k)
  have h₂ := weight_le (by omega : 1 ≤ k - a) (Nat.sub_le k a)
  have hl : 0 ≤ Real.log k := vonMangoldt_nonneg.trans h₁
  have hm : 0 ≤ mainTerm k a := ite_nonneg (sq_nonneg _) le_rfl
  by_cases hp : a.Prime ∧ a ≠ 2
  · by_cases hq : (k - a).Prime ∧ k - a ≠ 2
    · have he := (hp.1.odd_of_ne_two hp.2).add_odd (hq.1.odd_of_ne_two hq.2)
      rw [Nat.add_sub_of_le (by omega : a ≤ k)] at he
      unfold mainTerm
      rw [ite_eq_left ⟨he, hp.1, hq.1⟩, sq]
      exact (mul_le_mul h₁ h₂ vonMangoldt_nonneg hl).trans
        (le_add_of_nonneg_right (mul_nonneg hl (add_nonneg (exc_nn _) (exc_nn _))))
    · rw [exc_eq _ hq]
      exact le_add_of_nonneg_of_le hm (mul_le_mul h₁
        (le_add_of_nonneg_left (exc_nn _)) vonMangoldt_nonneg hl)
  · rw [exc_eq _ hp, mul_comm (vonMangoldt a)]
    exact le_add_of_nonneg_of_le hm (mul_le_mul h₂
      (le_add_of_nonneg_right (exc_nn _)) vonMangoldt_nonneg hl)

private noncomputable def series (c : ℝ) (k : ℕ) : ℝ :=
  if Even k then
    2 * c * ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
  else 0

private lemma series_nn {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 ≤ series c k := by
  unfold series
  refine ite_nonneg (mul_nonneg (by positivity) (prod_nonneg ?_)) le_rfl
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  have h2 : 0 < (p : ℝ) - 2 := by linarith
  positivity

private lemma sieve_sum (c D : ℝ) (hc : 0 < c) (hD : 0 < D)
    (hs : ∀ k : ℕ, 4 ≤ k → Even k →
        (((Icc 2 k).filter (fun p => Nat.Prime p ∧ Nat.Prime (k - p))).card : ℝ)
          ≤ D * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) *
              ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)))
    (k : ℕ) (hk : 3 ≤ k) :
    (∑ a ∈ Icc 1 (k - 1), mainTerm k a) ≤ k * (D / (2 * c) * series c k) := by
  by_cases he : Even k
  · have hk4 : 4 ≤ k := by obtain ⟨m,hm⟩ := he; omega
    have hl : 0 < Real.log (k : ℝ) := Real.log_pos
      (by exact_mod_cast (show 1 < k by omega))
    have hsub : (Icc 1 (k - 1)).filter (fun a => Even k ∧ a.Prime ∧ (k - a).Prime) ⊆
        (Icc 2 k).filter (fun a => a.Prime ∧ (k - a).Prime) := by
      intro a ha
      obtain ⟨hm,_,hp,hq⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, (mem_Icc.mp hm).2.trans (Nat.sub_le k 1)⟩, hp, hq⟩
    unfold mainTerm series
    rw [← sum_filter, sum_const, nsmul_eq_mul, ite_eq_left he]
    refine (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card hsub)).trans (hs k hk4 he)) (sq_nonneg _)).trans_eq ?_
    field_simp
  · simp [mainTerm, series, he]

private lemma convolution (B c A : ℝ) (hc : 0 < c) (hA : 0 < A)
    (hb : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ B * Real.sqrt x)
    (hm : ∀ k : ℕ, 3 ≤ k → (∑ a ∈ Icc 1 (k - 1), mainTerm k a) ≤ k * (A * series c k))
    (N k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ N) :
    (∑ a ∈ Icc 1 (k - 1), vonMangoldt a * vonMangoldt (k - a)) ≤
      (N : ℝ) * (A * series c k + 4 * (|B| + 2)) := by
  have he : Real.log k * ((∑ a ∈ Icc 1 (k - 1), exc a) +
      ∑ a ∈ Icc 1 (k - 1), exc (k - a)) ≤ (k : ℝ) * (4 * (|B| + 2)) := by
    rw [flip]
    have hs := exc_sum B hb k hk
    have hp := sum_nonneg (s := Icc 1 (k - 1)) (fun a _ => exc_nn a)
    refine (mul_le_mul (log_bound _ (Nat.cast_nonneg k)) (add_le_add hs hs)
      (add_nonneg hp hp) (by positivity)).trans_eq ?_
    calc
      _ = Real.sqrt k ^ 2 * (4 * (|B| + 2)) := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (sum_le_sum fun a ha => split_term k a ha).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
  refine (add_le_add (hm k hk) he).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkn)
    (add_nonneg (mul_nonneg hA.le (series_nn hc _)) (by positivity))

-- The centering estimate for the singular series was proved in A06.2.
private lemma short_mean {c K : ℝ} (hK : 0 < K)
    (h : ∀ N a H : ℕ, 2 ≤ N → a + H ≤ N →
      |∑ k ∈ Ioc a (a + H), (series c k - 1)| ≤ K * Real.log (2 * (N : ℝ)))
    (N H : ℕ) (hN : 4 ≤ N) (hH : H ≤ N) :
    (∑ k ∈ Ioc (N - H) N, series c k) ≤
      (1 + 2 * K) * ((H : ℝ) + Real.log (N : ℝ)) := by
  have hv := h N (N - H) H (by omega) (by omega)
  rw [Nat.sub_add_cancel hH, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Ioc, show N - (N - H) = H by omega] at hv
  have h₂ : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hlog : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log N := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h₂]
  have hb := ((le_abs_self _).trans hv).trans (mul_le_mul_of_nonneg_left hlog hK.le)
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  linarith [mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) H)]

end TriangleZ082
open TriangleZ082

theorem Conjectures.TriangleLogSaving.Z082 : (∀ (C0 : ℝ), 0 < C0 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N H : ℕ),
      4 ≤ N → 1 ≤ H → H ≤ N / 2 →
      (∀ k : ℕ, 4 ≤ k → Even k →
        (((Finset.Icc 2 k).filter (fun p => Nat.Prime p ∧ Nat.Prime (k - p))).card : ℝ)
          ≤ C0 * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) *
              ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) →
      (∑ k ∈ Finset.Ioc (N - H) N,
        ∑ a ∈ Finset.Icc 1 (k - 1),
          ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (k - a))
        ≤ C * (N : ℝ) * ((H : ℝ) + Real.log (N : ℝ))) := by
  intro C0 hC0
  obtain ⟨c, K, hc, hK, _, hmean⟩ := Conjectures.TriangleLogSaving.A062
  obtain ⟨B, hb⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := C0 / (2 * c)
  let E := 4 * (|B| + 2)
  have hA : 0 < A := by unfold A; positivity
  have hE : 0 < E := by unfold E; positivity
  refine ⟨A * (1 + 2 * K) + E, by positivity, ?_⟩
  intro N H hN _hH hHN hs
  have hm := short_mean (c := c) hK hmean N H hN (by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N by omega))
  calc
    _ ≤ ∑ k ∈ Ioc (N - H) N, (N : ℝ) * (A * series c k + E) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hk
      exact convolution B c A hc hA hb (sieve_sum c C0 hc hC0 hs) N k (by omega) h₂
    _ = (N : ℝ) * (A * (∑ k ∈ Ioc (N - H) N, series c k) + H * E) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ioc,
        show N - (N - H) = H by omega]
    _ ≤ (N : ℝ) * (A * ((1 + 2 * K) * ((H : ℝ) + Real.log N)) +
        ((H : ℝ) + Real.log N) * E) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm hA.le)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hlog) hE.le)) (Nat.cast_nonneg _)
    _ = _ := by ring
