import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIProofV
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmB
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmC

/-! Block (c) (owner KTc3): auxiliary inputs for the Type I estimate: the prime number theorem
on the ranges `(qlo, qhi]` (from the pointwise progression bound), and the structure of the
multiplier set of a family (coprimality, `∑ 1/a`, size). -/

namespace KcSec10.TypeI

open Finset
open scoped BigOperators Classical
open KcSatheTarget

/-- `θ(Y) = ∑_{p ≤ Y} log p`. -/
noncomputable def thetaN (Y : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 Y, if n.Prime then Real.log (n : ℝ) else 0

lemma thetaN_le_one (Y : ℕ) (hY : Y ≤ 1) : thetaN Y = 0 := by
  unfold thetaN
  apply Finset.sum_eq_zero
  intro n hn
  have := Finset.mem_Ioc.mp hn
  have hn1 : n = 1 := by omega
  subst hn1; simp [Nat.not_prime_one]

lemma psi_eq (Y : ℕ) :
    (∑ k ∈ (Finset.range (Y + 1)).filter (fun k => Nat.mod k 1 = Nat.mod 0 1),
        ArithmeticFunction.vonMangoldt k) =
      thetaN Y + ∑ n ∈ (Finset.Ioc 0 Y).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
  have hf : (Finset.range (Y + 1)).filter (fun k => Nat.mod k 1 = Nat.mod 0 1) =
      insert 0 (Finset.Ioc 0 Y) := by
    have hm : ∀ k : ℕ, Nat.mod k 1 = 0 := fun k => Nat.mod_one k
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc,
      hm, eq_self_iff_true, and_true]; omega
  rw [hf, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 Y) Nat.Prime]
  congr 1
  unfold thetaN
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro n _
  split_ifs with h
  · exact ArithmeticFunction.vonMangoldt_apply_prime h
  · rfl

/-- `|θ(Y) - Y| ≤ C √N (log N)^2` for `Y ≤ N`. -/
theorem theta_err : ∃ Cp : ℝ, 1 ≤ Cp ∧ ∀ N Y : ℕ, 3 ≤ N → Y ≤ N →
    |thetaN Y - (Y : ℝ)| ≤ Cp * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
  obtain ⟨C, hC, hG⟩ := grh_psi
  refine ⟨4 * C + 4, by linarith, ?_⟩
  intro N Y hN hYN
  have hNpos : (0 : ℝ) < N := by positivity
  set L := Real.log (N : ℝ)
  have hL1 : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le hNpos]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsqN : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
  have hRHS : 4 ≤ (4 * C + 4) * Real.sqrt (N : ℝ) * L ^ 2 := by
    have h1 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have h2 : 4 ≤ 4 * C + 4 := by linarith
    calc (4 : ℝ) = 4 * 1 * 1 := by ring
      _ ≤ (4 * C + 4) * Real.sqrt (N : ℝ) * L ^ 2 := by gcongr
  by_cases hY : Y ≤ 1
  · rw [thetaN_le_one Y hY, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have : (Y : ℝ) ≤ 1 := by exact_mod_cast hY
    linarith
  push_neg at hY
  have h1 := hG 1 0 Y one_pos (Nat.coprime_zero_left 1 |>.mpr rfl) (by omega)
  rw [psi_eq Y, Nat.totient_one, Nat.cast_one, div_one] at h1
  have h2 := sum_not_prime_vonMangoldt_le Y
  have h3 : 0 ≤ ∑ n ∈ (Finset.Ioc 0 Y).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hYN' : (Y : ℝ) ≤ N := by exact_mod_cast hYN
  have hsqY : Real.sqrt (Y : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hYN'
  have hl1 : Real.log (2 * 1 * (Y : ℝ)) ≤ 2 * L := by
    have : 2 * ((1 : ℕ) : ℝ) * (Y : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast; nlinarith
    have h := Real.log_le_log (by have : (2 : ℝ) ≤ Y := by exact_mod_cast hY
                                  positivity) this
    rw [Real.log_pow] at h; push_cast at h ⊢; linarith
  have hl1' : 0 ≤ Real.log (2 * 1 * (Y : ℝ)) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ Y := by exact_mod_cast hY
    push_cast; linarith
  have hl2 : Real.log ((Y : ℝ) + 2) ≤ 2 * L := by
    have : (Y : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have h := Real.log_le_log (by positivity) this
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hl2' : 0 ≤ Real.log ((Y : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
  have hA : C * Real.sqrt (Y : ℝ) * Real.log (2 * 1 * (Y : ℝ)) ^ 2 ≤
      4 * C * Real.sqrt (N : ℝ) * L ^ 2 := by
    have : Real.log (2 * 1 * (Y : ℝ)) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ hl1' hl1 2
    calc C * Real.sqrt (Y : ℝ) * Real.log (2 * 1 * (Y : ℝ)) ^ 2
        ≤ C * Real.sqrt (N : ℝ) * (2 * L) ^ 2 := by gcongr
      _ = 4 * C * Real.sqrt (N : ℝ) * L ^ 2 := by ring
  have hB : 2 * Real.sqrt (Y : ℝ) * Real.log ((Y : ℝ) + 2) ≤ 4 * Real.sqrt (N : ℝ) * L ^ 2 := by
    have hLL : L ≤ L ^ 2 := by nlinarith
    calc 2 * Real.sqrt (Y : ℝ) * Real.log ((Y : ℝ) + 2) ≤ 2 * Real.sqrt (N : ℝ) * (2 * L) := by
          gcongr
      _ = 4 * Real.sqrt (N : ℝ) * L := by ring
      _ ≤ 4 * Real.sqrt (N : ℝ) * L ^ 2 := by gcongr
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, hA, hB, h2, h3]

/-- The sum of `log q` over primes in `(Y1, Y2]` versus `Y2 - Y1`. -/
lemma sum_log_Ioc (Y1 Y2 : ℕ) (h : Y1 ≤ Y2) :
    ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, Real.log (q : ℝ) = thetaN Y2 - thetaN Y1 := by
  unfold thetaN
  rw [Finset.sum_filter, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le Y1) h]
  ring

/-- Prime number theorem on the range of `q` of one multiplier. -/
theorem sum_log_qrange (Cp : ℝ) (hCp : 1 ≤ Cp)
    (hth : ∀ N Y : ℕ, 3 ≤ N → Y ≤ N →
      |thetaN Y - (Y : ℝ)| ≤ Cp * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)
    (N a : ℕ) (x y : ℝ) (hN : 3 ≤ N) (ha : 1 ≤ a) (hx : 0 < x) (hxy : x ≤ y)
    (hy : (a : ℝ) < (N : ℝ) - y) :
    |(∑ q ∈ (Finset.Ioc (qlo N a y) (qhi N a x)).filter Nat.Prime, Real.log (q : ℝ)) -
        (y - x) / (a : ℝ)| ≤
      2 * Cp * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 + 1 := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set r := ((N : ℝ) - y) / (a : ℝ) with hr
  set s := ((N : ℝ) - x) / (a : ℝ) with hs
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hapos]; linarith
  have hsr : s - r = (y - x) / (a : ℝ) := by rw [hs, hr]; field_simp; ring
  have hs0 : 0 ≤ s := by rw [hs]; apply div_nonneg _ hapos.le; linarith
  have hsN : s ≤ N := by
    rw [hs, div_le_iff₀ hapos]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  -- the integer ends
  have hY2a : (qhi N a x : ℝ) ≤ s := Nat.floor_le hs0
  have hY2b : s < (qhi N a x : ℝ) + 1 := Nat.lt_floor_add_one s
  have hc1 : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hY1eq : ((qlo N a y : ℕ) : ℝ) + 1 = (⌈r⌉₊ : ℝ) := by
    unfold qlo; rw [← hr]; push_cast [Nat.cast_sub hc1]; ring
  have hY1a : r ≤ ((qlo N a y : ℕ) : ℝ) + 1 := by rw [hY1eq]; exact Nat.le_ceil r
  have hY1b : ((qlo N a y : ℕ) : ℝ) + 1 < r + 1 := by rw [hY1eq]; exact Nat.ceil_lt_add_one (by linarith)
  have hY2N : qhi N a x ≤ N := by
    have : (qhi N a x : ℝ) ≤ N := le_trans hY2a hsN
    exact_mod_cast this
  have hY1N : qlo N a y ≤ N := by
    have hrN : r ≤ N := by
      rw [hr, div_le_iff₀ hapos]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith
    have : (qlo N a y : ℝ) ≤ N := by linarith
    exact_mod_cast this
  set E := Cp * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  rw [← hsr]
  by_cases h12 : qlo N a y ≤ qhi N a x
  · rw [sum_log_Ioc _ _ h12]
    have e2 := hth N (qhi N a x) hN hY2N
    have e1 := hth N (qlo N a y) hN hY1N
    rw [← hE] at e1 e2
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · push_neg at h12
    rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg]
    have h12' : ((qhi N a x : ℕ) : ℝ) + 1 ≤ (qlo N a y : ℝ) := by exact_mod_cast h12
    have hrs : r ≤ s := by
      rw [hr, hs]; exact div_le_div_of_nonneg_right (by linarith) hapos.le
    rw [abs_le]; constructor <;> linarith

end KcSec10.TypeI
