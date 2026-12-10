import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmB
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmC

/-! Block (c), assembly part F (owner KTc): the standard family `λ_{i+1} = 7^i B log L`:
separation, the family conditions, and the bounds `a ≤ L^(2k 7^k B)`, `|A| ≤ L^(2k 7^k B)`,
`∑_a S_a(N)/a ≤ 2^k 2e (L+2) (1 + 2·7^k B log L)^k`. -/

namespace KcSec10.TypeI

open Finset
open Classical

variable {N k : ℕ} {B : ℝ}

theorem stdLam_succ (N : ℕ) (B : ℝ) (i : ℕ) :
    KcThm114.stdLam N B (i + 1) = (7 : ℝ) ^ i * B * Real.log (Real.log (N : ℝ)) := by
  unfold KcThm114.stdLam
  rw [show ((i + 1 : ℕ) : ℝ) - 1 = (i : ℝ) by push_cast; ring, Real.rpow_natCast]

theorem stdLam_nonneg (hB : 0 ≤ B) (hLg : 0 ≤ Real.log (Real.log (N : ℝ))) (i : ℕ) :
    0 ≤ KcThm114.stdLam N B (i + 1) := by
  rw [stdLam_succ]; positivity

theorem stdLam_le (hB : 0 ≤ B) (hLg : 0 ≤ Real.log (Real.log (N : ℝ))) (i : Fin k) :
    KcThm114.stdLam N B ((i : ℕ) + 1) ≤ (7 : ℝ) ^ k * B * Real.log (Real.log (N : ℝ)) := by
  rw [stdLam_succ]
  have : (7 : ℝ) ^ (i : ℕ) ≤ 7 ^ k := pow_le_pow_right₀ (by norm_num) i.2.le
  gcongr

theorem stdLam_sep (hB : 0 ≤ B) (hLg : 0 ≤ Real.log (Real.log (N : ℝ))) :
    ∀ i j : Fin k, i < j → 2 * KcThm114.stdLam N B ((i : ℕ) + 1) ≤ KcThm114.stdLam N B ((j : ℕ) + 1) := by
  intro i j hij
  rw [stdLam_succ, stdLam_succ]
  have h1 : (i : ℕ) + 1 ≤ j := hij
  have : 2 * (7 : ℝ) ^ (i : ℕ) ≤ 7 ^ (j : ℕ) := by
    calc 2 * (7 : ℝ) ^ (i : ℕ) ≤ 7 * 7 ^ (i : ℕ) := by gcongr; norm_num
      _ = 7 ^ ((i : ℕ) + 1) := by ring
      _ ≤ 7 ^ (j : ℕ) := pow_le_pow_right₀ (by norm_num) h1
  have h2 : 0 ≤ B * Real.log (Real.log (N : ℝ)) := mul_nonneg hB hLg
  nlinarith

theorem stdLam_family (hB : 0 ≤ B) (θ₂ : ℝ)
    (hk : (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂) :
    KcThm26.Family N k (KcThm114.stdLam N B) B θ₂ := by
  refine ⟨?_, hk, ?_⟩
  · rw [show (1 : ℕ) = 0 + 1 from rfl, stdLam_succ]; simp
  · intro i hi _
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [stdLam_succ, stdLam_succ]; ring_nf; exact le_rfl

/-- `exp (2 λ_{i+1}) ≤ L^(2 · 7^k B)`. -/
theorem exp_two_stdLam_le (hB : 0 ≤ B) (hL : 1 ≤ Real.log (N : ℝ)) (i : Fin k) :
    Real.exp (2 * KcThm114.stdLam N B ((i : ℕ) + 1)) ≤
      Real.log (N : ℝ) ^ (2 * (7 : ℝ) ^ k * B) := by
  have hLg : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL
  rw [Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have := stdLam_le (N := N) hB hLg i
  nlinarith

theorem prod_exp_le (hB : 0 ≤ B) (hL : 1 ≤ Real.log (N : ℝ)) :
    ∏ i : Fin k, Real.exp (2 * KcThm114.stdLam N B ((i : ℕ) + 1)) ≤
      Real.log (N : ℝ) ^ (2 * k * (7 : ℝ) ^ k * B) := by
  calc ∏ i : Fin k, Real.exp (2 * KcThm114.stdLam N B ((i : ℕ) + 1))
      ≤ ∏ _i : Fin k, Real.log (N : ℝ) ^ (2 * (7 : ℝ) ^ k * B) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => exp_two_stdLam_le hB hL i)
    _ = (Real.log (N : ℝ) ^ (2 * (7 : ℝ) ^ k * B)) ^ k := by
        rw [prod_const, card_univ, Fintype.card_fin]
    _ = Real.log (N : ℝ) ^ (2 * k * (7 : ℝ) ^ k * B) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf

theorem aset_le_std (hB : 0 ≤ B) (hL : 1 ≤ Real.log (N : ℝ)) {a : ℕ}
    (ha : a ∈ KcThm114.Aset N k (KcThm114.stdLam N B)) :
    (a : ℝ) ≤ Real.log (N : ℝ) ^ (2 * k * (7 : ℝ) ^ k * B) :=
  (aset_le (stdLam_sep hB (Real.log_nonneg hL)) ha).trans (prod_exp_le hB hL)

theorem card_aset_std (hB : 0 ≤ B) (hL : 1 ≤ Real.log (N : ℝ)) :
    ((KcThm114.Aset N k (KcThm114.stdLam N B)).card : ℝ) ≤
      Real.log (N : ℝ) ^ (2 * k * (7 : ℝ) ^ k * B) := by
  have h := card_aset_le (N := N) (k := k) (stdLam_sep hB (Real.log_nonneg hL))
  calc ((KcThm114.Aset N k (KcThm114.stdLam N B)).card : ℝ)
      ≤ ((∏ i, (KcThm26.markSet N k (KcThm114.stdLam N B) i).card : ℕ) : ℝ) := by exact_mod_cast h
    _ = ∏ i, ((KcThm26.markSet N k (KcThm114.stdLam N B) i).card : ℝ) := by push_cast; rfl
    _ ≤ ∏ i : Fin k, Real.exp (2 * KcThm114.stdLam N B ((i : ℕ) + 1)) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => card_markSet_le i)
    _ ≤ _ := prod_exp_le hB hL

theorem sum_Sa_div_std (hB : 0 ≤ B) (hN : 3 ≤ N) (hL : 1 ≤ Real.log (N : ℝ)) :
    ∑ a ∈ KcThm114.Aset N k (KcThm114.stdLam N B), KcThm114.Sa N a / (a : ℝ) ≤
      2 ^ k * (2 * Real.exp 1 * (Real.log (N : ℝ) + 2)) *
        (1 + 2 * ((7 : ℝ) ^ k * B * Real.log (Real.log (N : ℝ)))) ^ k := by
  have hLg : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL
  obtain ⟨s0, s1⟩ := sing_bounds N hN
  have hsa : ∀ a ∈ KcThm114.Aset N k (KcThm114.stdLam N B),
      KcThm114.Sa N a / (a : ℝ) ≤ 2 ^ k * KcThm114.Sing N * ((1 : ℝ) / (a : ℝ)) := by
    intro a ha
    have hcard : a.primeFactors.card = k := by
      unfold KcThm114.Aset at ha; exact (mem_filter.mp ha).2.2.1
    obtain ⟨_, h1⟩ := sa_bounds N a hN
    rw [hcard] at h1
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hinv := sum_inv_aset_le (N := N) (k := k) (stdLam_sep hB hLg)
  have hmark : ∏ i : Fin k, ∑ ℓ ∈ KcThm26.markSet N k (KcThm114.stdLam N B) i, (1 : ℝ) / (ℓ : ℝ) ≤
      (1 + 2 * ((7 : ℝ) ^ k * B * Real.log (Real.log (N : ℝ)))) ^ k := by
    calc ∏ i : Fin k, ∑ ℓ ∈ KcThm26.markSet N k (KcThm114.stdLam N B) i, (1 : ℝ) / (ℓ : ℝ)
        ≤ ∏ _i : Fin k, (1 + 2 * ((7 : ℝ) ^ k * B * Real.log (Real.log (N : ℝ)))) := by
          refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun i _ => ?_
          refine (sum_inv_markSet_le i (stdLam_nonneg hB hLg i)).trans ?_
          have := stdLam_le (N := N) hB hLg i
          linarith
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  calc ∑ a ∈ KcThm114.Aset N k (KcThm114.stdLam N B), KcThm114.Sa N a / (a : ℝ)
      ≤ ∑ a ∈ KcThm114.Aset N k (KcThm114.stdLam N B), 2 ^ k * KcThm114.Sing N * ((1 : ℝ) / (a : ℝ)) :=
        sum_le_sum hsa
    _ = 2 ^ k * KcThm114.Sing N * ∑ a ∈ KcThm114.Aset N k (KcThm114.stdLam N B), (1 : ℝ) / (a : ℝ) := by
        rw [mul_sum]
    _ ≤ 2 ^ k * (2 * Real.exp 1 * (Real.log (N : ℝ) + 2)) *
        (1 + 2 * ((7 : ℝ) ^ k * B * Real.log (Real.log (N : ℝ)))) ^ k := by
        gcongr
        exact hinv.trans hmark

end KcSec10.TypeI
