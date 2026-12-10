import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ExceptionalModuli
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallCore

open scoped BigOperators Classical
open Finset Filter MeasureTheory CaiChenCore CaiSmallCore

namespace CaiGrhPrimeAP

/-! ### 1. GRH Hypothesis Interface and Chebyshev `ψ` / `θ` / `π` Definitions -/

/-- Exact statement of `Conjectures.Goldbach.GrhProgressionError` under GRH, kept abstract so
all pure-Mathlib helper modules avoid importing `Main` / `Lib.Speed`. -/
def GrhPsiHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
      (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (q.totient : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

noncomputable def psiAP (q a X : ℕ) : ℝ :=
  Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
    (fun k => ArithmeticFunction.vonMangoldt k)

noncomputable def thetaAP (q a X : ℕ) : ℝ :=
  Finset.sum ((Finset.range (X + 1)).filter (fun k => k.Prime ∧ Nat.mod k q = Nat.mod a q))
    (fun k => Real.log (k : ℝ))

noncomputable def piIocAP (A B q a : ℕ) : ℕ :=
  ((Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q)).card

noncomputable def invLogSum (A B : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc A B, (Real.log (n : ℝ))⁻¹

/-! ### 2. Bound on `ψ(X; q, a) - θ(X; q, a)` -/

private lemma vonMangoldt_eq_log_of_prime {k : ℕ} (hk : k.Prime) :
    ArithmeticFunction.vonMangoldt k = Real.log (k : ℝ) :=
  ArithmeticFunction.vonMangoldt_apply_prime hk

private lemma vonMangoldt_le_log_of_le {k X : ℕ} (hkX : k ≤ X) (hX : 1 ≤ X) :
    ArithmeticFunction.vonMangoldt k ≤ Real.log (X : ℝ) := by
  have h1 : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ArithmeticFunction.map_zero]
    exact Real.log_nonneg (by exact_mod_cast hX)
  · exact h1.trans (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hk0))
      (by exact_mod_cast hkX))

lemma psiAP_sub_thetaAP_bounds {q a X : ℕ} (hX : 2 ≤ X) :
    0 ≤ psiAP q a X - thetaAP q a X ∧
    psiAP q a X - thetaAP q a X ≤ 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hsplit : psiAP q a X = thetaAP q a X +
      ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k := by
    unfold psiAP thetaAP
    have h1 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
      Nat.Prime (fun k => ArithmeticFunction.vonMangoldt k)).symm
    have hf1 : ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q)).filter Nat.Prime =
        (Finset.range (X + 1)).filter (fun k => k.Prime ∧ Nat.mod k q = Nat.mod a q) := by
      ext k; simp only [Finset.mem_filter]; tauto
    have hf2 : ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q)).filter (fun k => ¬ k.Prime) =
        (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q) := by
      ext k; simp only [Finset.mem_filter]; tauto
    rw [hf1, hf2] at h1
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    exact vonMangoldt_eq_log_of_prime (Finset.mem_filter.mp hk).2.1
  have hdiff_eq : psiAP q a X - thetaAP q a X =
      ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k := by linarith
  rw [hdiff_eq]
  constructor
  · exact Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt_nonneg
  · set S := (Finset.range (X + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
    have hdrop :
        ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
          ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
      have h1 :
          ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
            ArithmeticFunction.vonMangoldt k ≤
          ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime),
            ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by
            rcases Finset.mem_filter.mp hk with ⟨hR, hnp, _⟩
            exact Finset.mem_filter.mpr ⟨hR, hnp⟩)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have h2 : ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime),
            ArithmeticFunction.vonMangoldt k = ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
        symm
        refine Finset.sum_subset (fun k hk => by
          rcases Finset.mem_filter.mp hk with ⟨hR, _, hnp⟩
          exact Finset.mem_filter.mpr ⟨hR, hnp⟩) fun k hk hnot => ?_
        have hnp : ¬ k.Prime := (Finset.mem_filter.mp hk).2
        have hR : k ∈ Finset.range (X + 1) := (Finset.mem_filter.mp hk).1
        have hnpp : ¬ IsPrimePow k := fun hpp => hnot (Finset.mem_filter.mpr ⟨hR, hpp, hnp⟩)
        exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp
      linarith
    set P := Finset.Icc 2 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)
    have hS_sub : S ⊆ P.image (fun pm => pm.1 ^ pm.2) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hR, hpp, hnp⟩
      have hkX : k ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
      rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, m, hpP, hm0, rfl⟩
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        subst hm1
        rw [pow_one] at hnp
        exact hnp hpP
      have hp2 : 2 ≤ p := hpP.two_le
      have hp_sq : p * p ≤ X := by
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hpP.pos hm2
          _ ≤ X := hkX
      have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr hp_sq
      have hm_le : m ≤ Nat.log 2 X := by
        refine Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
        exact (Nat.pow_le_pow_left hp2 m).trans hkX
      exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp2, hp_le⟩, Finset.mem_Icc.mpr ⟨hm2, hm_le⟩⟩, rfl⟩
    have hScard : S.card ≤ Nat.sqrt X * Nat.log 2 X := by
      calc S.card ≤ (P.image (fun pm => pm.1 ^ pm.2)).card := Finset.card_le_card hS_sub
        _ ≤ P.card := Finset.card_image_le
        _ = (Finset.Icc 2 (Nat.sqrt X)).card * (Finset.Icc 2 (Nat.log 2 X)).card := Finset.card_product _ _
        _ ≤ Nat.sqrt X * Nat.log 2 X := by
            refine Nat.mul_le_mul ?_ ?_
            · rw [Nat.card_Icc]; omega
            · rw [Nat.card_Icc]; omega
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hsum_S : ∑ k ∈ S, ArithmeticFunction.vonMangoldt k ≤ (S.card : ℝ) * Real.log (X : ℝ) := by
      calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
          ≤ ∑ _k ∈ S, Real.log (X : ℝ) := Finset.sum_le_sum fun k hk =>
              vonMangoldt_le_log_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) (by omega)
        _ = (S.card : ℝ) * Real.log (X : ℝ) := by simp
    have hsqrt_le : ((Nat.sqrt X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) hXpos.le, ← Nat.cast_pow, sq]
      exact_mod_cast Nat.sqrt_le X
    have hlog2_le : ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have h1 := nat_log2_le_real_log_div hX
      have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log (X : ℝ) / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact h1.trans hdiv
    have hScard_R : (S.card : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      calc (S.card : ℝ)
          ≤ ((Nat.sqrt X : ℕ) : ℝ) * ((Nat.log 2 X : ℕ) : ℝ) := by exact_mod_cast hScard
        _ ≤ Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) :=
            mul_le_mul hsqrt_le hlog2_le (by positivity) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
    calc ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
            ArithmeticFunction.vonMangoldt k
        ≤ ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := hdrop
      _ ≤ (S.card : ℝ) * Real.log (X : ℝ) := hsum_S
      _ ≤ (2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right hScard_R hlogX_nn
      _ = 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

/-- Uniform GRH bound for `thetaAP q a n` for ALL `n ≤ B` (including `n = 0, 1`), given `2 ≤ B`. -/
theorem grh_thetaAP_error_le_of_le (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a B n : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ B → n ≤ B →
      |thetaAP q a n - (n : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by
  rcases hGRH with ⟨C₀, hC₀, hPsi⟩
  refine ⟨C₀ + 4, by linarith, fun q a B n hq hcop hB hnB => ?_⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have h2qB_ge4 : (4 : ℝ) ≤ 2 * (q : ℝ) * (B : ℝ) := by nlinarith
  have hlog2qB_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (B : ℝ)) := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    exact hlog4.trans (Real.log_le_log (by norm_num) h2qB_ge4)
  have hsqrtB_ge1 : (1 : ℝ) ≤ Real.sqrt (B : ℝ) := by
    rw [Real.le_sqrt zero_le_one hBpos.le]; linarith
  by_cases hn2 : 2 ≤ n
  · have hpsi := hPsi q a n hq hcop hn2
    have hdiff := psiAP_sub_thetaAP_bounds (q := q) (a := a) hn2
    have hlog_n_le : Real.log (n : ℝ) ≤ Real.log (2 * (q : ℝ) * (B : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by
        have hnR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
        nlinarith)
    have hlog_2qn_le : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ Real.log (2 * (q : ℝ) * (B : ℝ)) :=
      Real.log_le_log (by positivity) (by
        have hnR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
        nlinarith)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (B : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hnB)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog2qn_nn : 0 ≤ Real.log (2 * (q : ℝ) * (n : ℝ)) :=
      Real.log_nonneg (by
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith)
    have hpsi_B : |psiAP q a n - (n : ℝ) / (q.totient : ℝ)| ≤
        C₀ * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by
      refine hpsi.trans ?_
      have hsq := pow_le_pow_left₀ hlog2qn_nn hlog_2qn_le 2
      have h1 := mul_le_mul hsqrt_le hsq (by positivity) (Real.sqrt_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 hC₀.le
      linarith
    have hdiff_B : |psiAP q a n - thetaAP q a n| ≤
        2 * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by
      rw [abs_of_nonneg hdiff.1]
      refine hdiff.2.trans ?_
      have hsq := pow_le_pow_left₀ hlogn_nn hlog_n_le 2
      have h1 := mul_le_mul hsqrt_le hsq (by positivity) (Real.sqrt_nonneg _)
      linarith
    have htri : |thetaAP q a n - (n : ℝ) / (q.totient : ℝ)| ≤
        |psiAP q a n - (n : ℝ) / (q.totient : ℝ)| + |psiAP q a n - thetaAP q a n| := by
      have heq : thetaAP q a n - (n : ℝ) / (q.totient : ℝ) =
          (psiAP q a n - (n : ℝ) / (q.totient : ℝ)) - (psiAP q a n - thetaAP q a n) := by ring
      rw [heq]
      exact abs_sub _ _
    have hpos_term : 0 ≤ Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by positivity
    linarith
  · have hn1 : n ≤ 1 := by omega
    have hth0 : thetaAP q a n = 0 := by
      unfold thetaAP
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hkP : k.Prime := (Finset.mem_filter.mp hk).2.1
      have := hkP.two_le
      omega
    rw [hth0, zero_sub, abs_neg]
    have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hdiv_le1 : |(n : ℝ) / (q.totient : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      calc (n : ℝ) / (q.totient : ℝ) ≤ (1 : ℝ) / (1 : ℝ) :=
            div_le_div₀ zero_le_one (by exact_mod_cast hn1) zero_lt_one hphi1
        _ = 1 := div_one 1
    have hge1 : (1 : ℝ) ≤ Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by nlinarith
      nlinarith
    nlinarith

/-! ### 3. Finite Abel Summation on `Finset.Ioc` and `π((A, B]; q, a)` Error -/

lemma abel_sum_Ioc (S w : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * w n =
      (S B - S A) * w B + ∑ n ∈ Finset.Ioo A B, (S n - S A) * (w n - w (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Ioc A k := by simp only [Finset.mem_Ioc]; omega
    rw [hIoc, Finset.sum_insert hnot1, ih]
    simp only [Nat.add_sub_cancel]
    by_cases hAk : A = k
    · subst hAk
      have hIoo : Finset.Ioo A (A + 1) = ∅ := by
        ext n; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hIoo, Finset.Ioo_self, Finset.sum_empty]
      ring
    · have hIoo : Finset.Ioo A (k + 1) = insert k (Finset.Ioo A k) := by
        ext n; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Ioo A k := by simp only [Finset.mem_Ioo]; omega
      rw [hIoo, Finset.sum_insert hnot2]
      ring

private lemma telescope_Ioo (w : ℕ → ℝ) {A B : ℕ} (hAB : A < B) :
    w B + ∑ n ∈ Finset.Ioo A B, (w n - w (n + 1)) = w (A + 1) := by
  have hAB1 : A + 1 ≤ B := hAB
  induction B, hAB1 using Nat.le_induction with
  | base =>
    have hIoo : Finset.Ioo A (A + 1) = ∅ := by
      ext n; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hIoo, Finset.sum_empty, add_zero]
  | succ k hk ih =>
    have hIoo : Finset.Ioo A (k + 1) = insert k (Finset.Ioo A k) := by
      ext n; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ioo A k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoo, Finset.sum_insert hnot]
    linarith [ih (by omega)]

private lemma thetaAP_sub_pred (q a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    thetaAP q a n - thetaAP q a (n - 1) =
      if n.Prime ∧ Nat.mod n q = Nat.mod a q then Real.log (n : ℝ) else 0 := by
  unfold thetaAP
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]
    ring
  · ring

/-- GRH short-interval prime progression error:
`|π((A, B]; q, a) - invLogSum A B / φ(q)| ≤ C * √B * (log(2 q B))^2 / log(A + 1)`. -/
theorem grh_piIocAP_error (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a A B : ℕ, 0 < q → Nat.Coprime a q → 1 ≤ A → A < B →
      |(piIocAP A B q a : ℝ) - invLogSum A B / (q.totient : ℝ)| ≤
        C * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 / Real.log ((A + 1 : ℕ) : ℝ) := by
  obtain ⟨C₁, hC₁, hTh⟩ := grh_thetaAP_error_le_of_le hGRH
  refine ⟨2 * C₁, by positivity, fun q a A B hq hcop hA hAB => ?_⟩
  have hB2 : 2 ≤ B := by omega
  set E : ℝ := C₁ * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  set S : ℕ → ℝ := fun n => thetaAP q a n - (n : ℝ) / (q.totient : ℝ)
  set w : ℕ → ℝ := fun n => (Real.log (n : ℝ))⁻¹
  have hS_bd : ∀ n : ℕ, n ≤ B → |S n| ≤ E := fun n hn => hTh q a B n hq hcop hB2 hn
  have hLHS : ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * w n =
      (piIocAP A B q a : ℝ) - invLogSum A B / (q.totient : ℝ) := by
    have hterm : ∀ n ∈ Finset.Ioc A B,
        (S n - S (n - 1)) * w n =
          (if n.Prime ∧ Nat.mod n q = Nat.mod a q then (1 : ℝ) else 0) -
          (Real.log (n : ℝ))⁻¹ / (q.totient : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hstep : S n - S (n - 1) =
          (if n.Prime ∧ Nat.mod n q = Nat.mod a q then Real.log (n : ℝ) else 0) -
          1 / (q.totient : ℝ) := by
        dsimp only [S]
        have h1 := thetaAP_sub_pred q a (by omega : 1 ≤ n)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast, sub_div]
        linarith
      rw [hstep]
      dsimp only [w]
      split_ifs
      · rw [sub_mul, mul_inv_cancel₀ hlogn_pos.ne']; ring
      · rw [zero_sub, neg_mul, zero_sub]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    · unfold piIocAP
      rw [← Finset.sum_filter]
      simp
    · unfold invLogSum
      rw [Finset.sum_div]
  rw [← hLHS, abel_sum_Ioc S w A B hAB.le]
  have hwB_nn : 0 ≤ w B := inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B)))
  have hdiff_nn : ∀ n ∈ Finset.Ioo A B, 0 ≤ w n - w (n + 1) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioo.mp hn).1; omega
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (Nat.le_succ n))
    dsimp only [w]
    linarith [inv_anti₀ hlogn hle]
  have hSA : |S A| ≤ E := hS_bd A hAB.le
  have hSB : |S B - S A| ≤ 2 * E := (abs_sub _ _).trans (by linarith [hS_bd B le_rfl, hSA])
  calc |(S B - S A) * w B + ∑ n ∈ Finset.Ioo A B, (S n - S A) * (w n - w (n + 1))|
      ≤ |(S B - S A) * w B| + |∑ n ∈ Finset.Ioo A B, (S n - S A) * (w n - w (n + 1))| :=
        abs_add_le _ _
    _ ≤ (2 * E) * w B + ∑ n ∈ Finset.Ioo A B, |(S n - S A) * (w n - w (n + 1))| := by
        refine add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _)
        rw [abs_mul, abs_of_nonneg hwB_nn]
        exact mul_le_mul_of_nonneg_right hSB hwB_nn
    _ ≤ (2 * E) * w B + ∑ n ∈ Finset.Ioo A B, (2 * E) * (w n - w (n + 1)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun n hn => ?_)
        rw [abs_mul, abs_of_nonneg (hdiff_nn n hn)]
        have hSn : |S n - S A| ≤ 2 * E :=
          (abs_sub _ _).trans (by linarith [hS_bd n (Finset.mem_Ioo.mp hn).2.le, hSA])
        exact mul_le_mul_of_nonneg_right hSn (hdiff_nn n hn)
    _ = (2 * E) * (w B + ∑ n ∈ Finset.Ioo A B, (w n - w (n + 1))) := by
        rw [← Finset.mul_sum]; ring
    _ = (2 * E) * w (A + 1) := by rw [telescope_Ioo w hAB]
    _ = 2 * C₁ * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 /
          Real.log ((A + 1 : ℕ) : ℝ) := by
        dsimp only [E, w]; ring

/-! ### 4. Character Sum and Short-Interval `q = 1` Corollaries -/

private lemma nat_mod_eq_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h

private lemma nat_mod_one (a : ℕ) : Nat.mod a 1 = 0 := Nat.mod_one a

private lemma sum_nonprincipal_dirichlet_eq_zero {r : ℕ} [NeZero r]
    {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) :
    ∑ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r), ψ (c : ZMod r) = 0 := by
  have hex_u : ∃ u : (ZMod r)ˣ, ψ (u : ZMod r) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hψ
    refine MulChar.ext fun u => ?_
    rw [hall u, MulChar.one_apply u.isUnit]
  rcases hex_u with ⟨u, hu⟩
  let eMul : ZMod r ≃ ZMod r :=
    { toFun := fun x => (u : ZMod r) * x
      invFun := fun x => ((u⁻¹ : (ZMod r)ˣ) : ZMod r) * x
      left_inv := fun x => by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  have hsum_univ : ∑ x : ZMod r, ψ x = 0 := by
    have hmul : ψ (u : ZMod r) * ∑ x : ZMod r, ψ x = ∑ x : ZMod r, ψ x := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod r, ψ (u : ZMod r) * ψ x
          = ∑ x : ZMod r, ψ ((u : ZMod r) * x) := Finset.sum_congr rfl fun x _ => (map_mul ψ _ _).symm
        _ = ∑ x : ZMod r, ψ x := Fintype.sum_equiv eMul _ _ (fun _ => rfl)
    have hfact : (ψ (u : ZMod r) - 1) * ∑ x : ZMod r, ψ x = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hu)
  have hrange_eq : ∑ c ∈ Finset.range r, ψ (c : ZMod r) = ∑ x : ZMod r, ψ x := by
    rw [← Fin.sum_univ_eq_sum_range (fun c => ψ (c : ZMod r)) r]
    let eFin : Fin r ≃ ZMod r :=
      { toFun := fun i => (i.val : ZMod r)
        invFun := fun x => ⟨x.val, x.val_lt⟩
        left_inv := fun i => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
        right_inv := fun x => ZMod.natCast_zmod_val x }
    exact Fintype.sum_equiv eFin _ _ (fun _ => rfl)
  rw [← hsum_univ, ← hrange_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hcop : Nat.Coprime c r
  · rw [ite_eq_left hcop]
  · have hnu : ¬ IsUnit (c : ZMod r) := fun h => hcop ((ZMod.isUnit_iff_coprime c r).mp h)
    rw [ite_eq_right hcop, MulChar.map_nonunit ψ hnu]

private lemma coprime_mod_iff_grh (p r : ℕ) : Nat.Coprime (Nat.mod p r) r ↔ Nat.Coprime p r := by
  have h1 : Nat.gcd (Nat.mod p r) r = Nat.gcd p r := by
    rw [Nat.gcd_comm p r, Nat.gcd_rec r p, Nat.gcd_comm]
    exact Nat.gcd_comm _ _
  exact ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩

/-- GRH bound on non-principal Dirichlet character sums over primes in `(A, B]`. -/
theorem grh_char_sum_primes_Ioc (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r A B : ℕ) (ψ : DirichletCharacter ℂ r),
      1 ≤ r → ψ ≠ 1 → 1 ≤ A → A < B →
      ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, ψ (p : ZMod r)‖ ≤
        C * (r.totient : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (r : ℝ) * (B : ℝ))) ^ 2 /
          Real.log ((A + 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hpi⟩ := grh_piIocAP_error hGRH
  refine ⟨C, hC, fun r A B ψ hr hψ hA hAB => ?_⟩
  have : NeZero r := ⟨by omega⟩
  let R := (Finset.range r).filter (fun c => Nat.Coprime c r)
  have hsum_zero : ∑ c ∈ R, ψ (c : ZMod r) = 0 := sum_nonprincipal_dirichlet_eq_zero hψ
  have hfilt_cop :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, ψ (p : ZMod r) =
      ∑ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.Coprime p r), ψ (p : ZMod r) := by
    have h1 : (Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.Coprime p r) =
        ((Finset.Ioc A B).filter Nat.Prime).filter (fun p => Nat.Coprime p r) := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [h1]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hcop : Nat.Coprime p r
    · rw [ite_eq_left hcop]
    · have hnu : ¬ IsUnit (p : ZMod r) := fun h => hcop ((ZMod.isUnit_iff_coprime p r).mp h)
      rw [ite_eq_right hcop, MulChar.map_nonunit ψ hnu]
  have hgroup :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, ψ (p : ZMod r) =
      ∑ c ∈ R, ψ (c : ZMod r) * (piIocAP A B r c : ℂ) := by
    rw [hfilt_cop]
    have hmaps : ∀ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.Coprime p r),
        Nat.mod p r ∈ R := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)),
        (coprime_mod_iff_grh p r).mpr (Finset.mem_filter.mp hp).2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcopc : Nat.Coprime c r := (Finset.mem_filter.mp hc).2
    have hclt : c < r := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hfib : ((Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.Coprime p r)).filter
        (fun p => Nat.mod p r = c) =
        (Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.mod p r = Nat.mod c r) := by
      rw [nat_mod_eq_of_lt hclt]
      ext p; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hI, hp, _⟩, hmod⟩; exact ⟨hI, hp, hmod⟩
      · rintro ⟨hI, hp, hmod⟩; exact ⟨⟨hI, hp, (coprime_mod_iff_grh p r).mp (hmod.symm ▸ hcopc)⟩, hmod⟩
    have hconst : ∀ p ∈ ((Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.Coprime p r)).filter
        (fun p => Nat.mod p r = c), ψ (p : ZMod r) = ψ (c : ZMod r) := by
      intro p hp
      have hmod : Nat.mod p r = c := (Finset.mem_filter.mp hp).2
      have hz : (p : ZMod r) = (c : ZMod r) := by
        rw [ZMod.natCast_eq_natCast_iff']
        change Nat.mod p r = Nat.mod c r
        rw [nat_mod_eq_of_lt hclt]; exact hmod
      rw [hz]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib]
    unfold piIocAP
    ring
  have hsub :
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, ψ (p : ZMod r) =
      ∑ c ∈ R, ψ (c : ZMod r) * (((piIocAP A B r c : ℝ) - invLogSum A B / (r.totient : ℝ) : ℝ) : ℂ) := by
    rw [hgroup]
    have hzero : ∑ c ∈ R, ψ (c : ZMod r) * ((invLogSum A B / (r.totient : ℝ) : ℝ) : ℂ) = 0 := by
      rw [← Finset.sum_mul, hsum_zero, zero_mul]
    rw [← sub_zero (∑ c ∈ R, ψ (c : ZMod r) * (piIocAP A B r c : ℂ)), ← hzero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  have hcardR : R.card = r.totient := by
    dsimp [R]; rw [Nat.totient]; congr 1; ext c; simp [Nat.coprime_comm]
  rw [hsub]
  calc ‖∑ c ∈ R, ψ (c : ZMod r) *
          (((piIocAP A B r c : ℝ) - invLogSum A B / (r.totient : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ c ∈ R, ‖ψ (c : ZMod r) *
          (((piIocAP A B r c : ℝ) - invLogSum A B / (r.totient : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ R, (C * Real.sqrt (B : ℝ) * (Real.log (2 * (r : ℝ) * (B : ℝ))) ^ 2 /
          Real.log ((A + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ψ.norm_le_one _)).trans
          (hpi r c A B (by omega) (Finset.mem_filter.mp hc).2 hA hAB)
    _ = (r.totient : ℝ) * (C * Real.sqrt (B : ℝ) * (Real.log (2 * (r : ℝ) * (B : ℝ))) ^ 2 /
          Real.log ((A + 1 : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hcardR]
    _ = C * (r.totient : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (r : ℝ) * (B : ℝ))) ^ 2 /
          Real.log ((A + 1 : ℕ) : ℝ) := by ring

/-- Short-interval prime upper bound at modulus `q = 1` under GRH. -/
theorem grh_pi_Ioc_upper (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℕ, 1 ≤ A → A < B →
      (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) ≤
        ((B - A : ℕ) : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) +
        C * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 / Real.log ((A + 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hpi⟩ := grh_piIocAP_error hGRH
  refine ⟨C, hC, fun A B hA hAB => ?_⟩
  have h1 := hpi 1 0 A B (by omega) (Nat.coprime_one_right 0) hA hAB
  have hcnt : piIocAP A B 1 0 = ((Finset.Ioc A B).filter Nat.Prime).card := by
    unfold piIocAP
    congr 1; ext p
    simp [nat_mod_one]
  rw [hcnt, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h1
  have hlogA_pos : 0 < Real.log ((A + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < A + 1))
  have hinv_le : invLogSum A B ≤ ((B - A : ℕ) : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) := by
    unfold invLogSum
    calc ∑ n ∈ Finset.Ioc A B, (Real.log (n : ℝ))⁻¹
        ≤ ∑ _n ∈ Finset.Ioc A B, (Real.log ((A + 1 : ℕ) : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hAn : A + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
          exact inv_anti₀ hlogA_pos (Real.log_le_log (by positivity) (by exact_mod_cast hAn))
      _ = ((B - A : ℕ) : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, div_eq_mul_inv]
  linarith [(abs_le.mp h1).2]

/-! ### 5. Comparing `invLogSum 1 ⌊x⌋₊` to `li2 x` and Bounding `directRemErrorSmall` -/

private lemma invLogSum_sub_li2_le {x : ℝ} (hx : 2 ≤ x) :
    |invLogSum 1 ⌊x⌋₊ - li2 x| ≤ 4 := by
  set M : ℕ := ⌊x⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hx
  have hMle : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxlt : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hinv2_le : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlog2 (by norm_num)]; linarith
  have hli_split : li2 x = (∫ u in (2 : ℝ)..(M : ℝ), (Real.log u)⁻¹) +
      ∫ u in (M : ℝ)..x, (Real.log u)⁻¹ := by
    rw [li2_eq_integral hx]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_inv_log (by norm_num)).intervalIntegrable_of_Icc (by exact_mod_cast hM2))
      ((continuousOn_inv_log (by exact_mod_cast (by omega : 1 < M))).intervalIntegrable_of_Icc hMle)).symm
  have htail : 0 ≤ ∫ u in (M : ℝ)..x, (Real.log u)⁻¹ ∧
      ∫ u in (M : ℝ)..x, (Real.log u)⁻¹ ≤ (Real.log 2)⁻¹ := by
    constructor
    · refine intervalIntegral.integral_nonneg hMle fun u hu => ?_
      exact inv_nonneg.mpr (Real.log_nonneg (by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        linarith [hu.1]))
    · have hi : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume (M : ℝ) x :=
        (continuousOn_inv_log (by exact_mod_cast (by omega : 1 < M))).intervalIntegrable_of_Icc hMle
      have hle := intervalIntegral.integral_mono_on hMle hi intervalIntegrable_const fun u hu =>
        inv_anti₀ hlog2 (Real.log_le_log (by norm_num) (by
          have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
          linarith [hu.1]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hxM : x - (M : ℝ) ≤ 1 := by linarith
      calc ∫ u in (M : ℝ)..x, (Real.log u)⁻¹ ≤ (x - (M : ℝ)) * (Real.log 2)⁻¹ := hle
        _ ≤ 1 * (Real.log 2)⁻¹ := mul_le_mul_of_nonneg_right hxM (inv_nonneg.mpr hlog2.le)
        _ = (Real.log 2)⁻¹ := one_mul _
  have hstep : ∀ k : ℕ, 2 ≤ k →
      invLogSum 1 k - (Real.log 2)⁻¹ ≤ ∫ u in (2 : ℝ)..(k : ℝ), (Real.log u)⁻¹ ∧
      ∫ u in (2 : ℝ)..(k : ℝ), (Real.log u)⁻¹ ≤ invLogSum 1 k - (Real.log (k : ℝ))⁻¹ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [invLogSum, Nat.cast_ofNat, intervalIntegral.integral_same]
      have hIoc : Finset.Ioc 1 2 = {2} := by ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hIoc, Finset.sum_singleton]
      norm_num
    | succ m hm ih =>
      have hIoc : Finset.Ioc 1 (m + 1) = insert (m + 1) (Finset.Ioc 1 m) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hinv_succ : invLogSum 1 (m + 1) = invLogSum 1 m + (Real.log ((m + 1 : ℕ) : ℝ))⁻¹ := by
        unfold invLogSum
        rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), add_comm]
      have hint_succ : ∫ u in (2 : ℝ)..((m + 1 : ℕ) : ℝ), (Real.log u)⁻¹ =
          (∫ u in (2 : ℝ)..(m : ℝ), (Real.log u)⁻¹) +
          ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (Real.log u)⁻¹ :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((continuousOn_inv_log (by norm_num)).intervalIntegrable_of_Icc (by exact_mod_cast hm))
          ((continuousOn_inv_log (by exact_mod_cast (by omega : 1 < m))).intervalIntegrable_of_Icc
            (by exact_mod_cast Nat.le_succ m))).symm
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hi_unit : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (continuousOn_inv_log (by exact_mod_cast (by omega : 1 < m))).intervalIntegrable_of_Icc hm_le
      have hunit_lo : (Real.log ((m + 1 : ℕ) : ℝ))⁻¹ ≤ ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (Real.log u)⁻¹ := by
        have h := intervalIntegral.integral_mono_on hm_le intervalIntegrable_const hi_unit fun u hu =>
          inv_anti₀ (Real.log_pos (by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith [hu.1])) (Real.log_le_log (by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith [hu.1]) hu.2)
        rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one] at h
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hunit_hi : ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (Real.log u)⁻¹ ≤ (Real.log (m : ℝ))⁻¹ := by
        have h := intervalIntegral.integral_mono_on hm_le hi_unit intervalIntegrable_const fun u hu =>
          inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hu.1)
        rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one] at h
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      constructor
      · rw [hinv_succ, hint_succ]; linarith [ih.1, hunit_lo]
      · rw [hinv_succ, hint_succ]; linarith [ih.2, hunit_hi]
  have hMstep := hstep M hM2
  have hinvM_nn : 0 ≤ (Real.log (M : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M)))
  rw [hli_split, abs_le]
  constructor <;> linarith [hMstep.1, hMstep.2, htail.1, htail.2, hinv2_le, hinvM_nn]

/-- Pointwise GRH bound on `CaiChenCore.primeAPError x q` for `2 ≤ x`, `1 ≤ q`. -/
theorem grh_primeAPError_le (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ), 2 ≤ x → 1 ≤ q →
      primeAPError x q ≤ C * Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2 := by
  obtain ⟨C, hC, hpi⟩ := grh_piIocAP_error hGRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨2 * C + 4, by positivity, fun x q hx hq => ?_⟩
  have hq0 : q ≠ 0 := by omega
  set M : ℕ := ⌊x⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hx
  have hMle : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hMle
  have h2qM_ge4 : (4 : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) := by
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hMR : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    nlinarith
  have h2qx_ge4 : (4 : ℝ) ≤ 2 * (q : ℝ) * x := by
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hlog_le : Real.log (2 * (q : ℝ) * (M : ℝ)) ≤ Real.log (2 * (q : ℝ) * x) :=
    Real.log_le_log (by linarith) (by
      have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith)
  have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogM_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (M : ℝ)) :=
    hlog4_ge1.trans (Real.log_le_log (by norm_num) h2qM_ge4)
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * x) :=
    hlog4_ge1.trans (Real.log_le_log (by norm_num) h2qx_ge4)
  have hsqrtx_ge1 : (1 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
  have hterm_ge1 : (1 : ℝ) ≤ Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2 := by
    have : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * x)) ^ 2 := by nlinarith
    nlinarith
  unfold primeAPError
  rw [dite_eq_right hq0]
  refine Finset.sup'_le _ _ fun c hc => ?_
  have hclt : c < q := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
  have hcop : Nat.Coprime c q := (Finset.mem_filter.mp hc).2
  have hcnt : primeAPCount x q c = piIocAP 1 M q c := by
    unfold primeAPCount piIocAP
    rw [nat_mod_eq_of_lt hclt]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, hpP, hmod⟩; exact ⟨⟨by have := hpP.two_le; omega, h2⟩, hpP, hmod⟩
    · rintro ⟨⟨h1, h2⟩, hpP, hmod⟩; exact ⟨⟨by omega, h2⟩, hpP, hmod⟩
  rw [hcnt]
  have h1 := hpi q c 1 M (by omega) hcop le_rfl (by omega)
  have h2 := invLogSum_sub_li2_le hx
  have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h2_div : |invLogSum 1 M / (q.totient : ℝ) - li2 x / (q.totient : ℝ)| ≤ 4 := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (q.totient : ℝ))]
    calc |invLogSum 1 M - li2 x| / (q.totient : ℝ)
        ≤ 4 / 1 := div_le_div₀ (by norm_num) h2 zero_lt_one hphi1
      _ = 4 := div_one 4
  have htri : |(piIocAP 1 M q c : ℝ) - li2 x / (q.totient : ℝ)| ≤
      |(piIocAP 1 M q c : ℝ) - invLogSum 1 M / (q.totient : ℝ)| +
      |invLogSum 1 M / (q.totient : ℝ) - li2 x / (q.totient : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((piIocAP 1 M q c : ℝ) - invLogSum 1 M / (q.totient : ℝ))
      (invLogSum 1 M / (q.totient : ℝ) - li2 x / (q.totient : ℝ))
  have h1_le : C * Real.sqrt (M : ℝ) * (Real.log (2 * (q : ℝ) * (M : ℝ))) ^ 2 /
        Real.log ((1 + 1 : ℕ) : ℝ) ≤
      2 * C * Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2 := by
    have hlog11 : Real.log ((1 + 1 : ℕ) : ℝ) = Real.log 2 := by norm_num
    rw [hlog11]
    have hnum : C * Real.sqrt (M : ℝ) * (Real.log (2 * (q : ℝ) * (M : ℝ))) ^ 2 ≤
        C * Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by linarith) hlog_le 2
      have hmul := mul_le_mul hsqrt_le hsq (by positivity) (Real.sqrt_nonneg _)
      have hmulC := mul_le_mul_of_nonneg_left hmul hC.le
      linarith
    rw [div_le_iff₀ hlog2]
    have hnn : 0 ≤ C * Real.sqrt x * (Real.log (2 * (q : ℝ) * x)) ^ 2 := by positivity
    nlinarith
  linarith

/-- Total direct-sieve remainder error bound at `X = N^(19/20)` under GRH:
`directRemErrorSmall N ≤ XReal N / (Real.log N)^9` for all large `N`
(in fact with power saving `N^(21/2500)`). -/
theorem directRemErrorSmall_bound (hGRH : GrhPsiHyp) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      directRemErrorSmall N ≤ XReal N / (Real.log (N : ℝ)) ^ 9 := by
  obtain ⟨C, hC, hErr⟩ := grh_primeAPError_le hGRH
  set K : ℝ := C * (2 : ℝ) ^ 8 * 9
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_log_pow_le_rpow
    (c := 1 / K) (α := (21 : ℝ) / 2500) (by positivity) (by norm_num) 19
  refine ⟨max 1048576 N₁, le_max_left _ _, fun N hN => ?_⟩
  have hNbig : 1048576 ≤ N := (le_max_left _ _).trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast (by omega : 4 ≤ N))))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  set M : ℕ := ⌊(N : ℝ) ^ θ⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_rpow hN1.le (by unfold θ; norm_num))
  have hM_le : (M : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hM_leN : (M : ℝ) ≤ (N : ℝ) :=
    hM_le.trans (Real.rpow_le_self_of_one_le hN1.le (by unfold θ; norm_num))
  have htau : ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3) ≤
      (N : ℝ) ^ θ * (2 * Real.log (N : ℝ)) ^ 8 := by
    have h1 : ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3) ≤
        (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3) / (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hdiv : (1 : ℝ) ≤ (M : ℝ) / (k : ℝ) :=
        (one_le_div hk1).mpr (by exact_mod_cast (Finset.mem_Icc.mp hk).2)
      calc ((k.divisors.card : ℝ) ^ 3) = 1 * _ := (one_mul _).symm
        _ ≤ ((M : ℝ) / (k : ℝ)) * _ := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (M : ℝ) * (((k.divisors.card : ℝ) ^ 3) / (k : ℝ)) := by ring
    have hlogM : 1 + Real.log (M : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      linarith [Real.log_le_log (by exact_mod_cast hM1 : (0 : ℝ) < M) hM_leN]
    have hlogM_nn : 0 ≤ 1 + Real.log (M : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ M)]
    exact (h1.trans (mul_le_mul_of_nonneg_left
      (CaiExceptionalModuli.sum_divisors_pow_div_le 3 M hM1) (by positivity))).trans
      (mul_le_mul hM_le (pow_le_pow_left₀ hlogM_nn hlogM 8) (by positivity) (by positivity))
  have hsqrtX : Real.sqrt (XReal N) = (N : ℝ) ^ ((19 : ℝ) / 40) := by
    unfold XReal
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    norm_num
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      primeAPError (XReal N) k ≤ 9 * C * (N : ℝ) ^ ((19 : ℝ) / 40) * (Real.log (N : ℝ)) ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have h1 := hErr (XReal N) k (XReal_ge_two hNbig) hk1
    have hk_leN : (k : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hkM : (k : ℝ) ≤ M).trans hM_leN
    have hX_leN : XReal N ≤ (N : ℝ) := (XReal_le_half hNbig).trans (by linarith)
    have h2kX : 2 * (k : ℝ) * XReal N ≤ (N : ℝ) ^ (3 : ℕ) := by
      have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      calc 2 * (k : ℝ) * XReal N ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by
            have h1' : 2 * (k : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
            exact mul_le_mul h1' hX_leN (XReal_pos (by omega)).le (by positivity)
        _ = (N : ℝ) ^ (3 : ℕ) := by ring
    have hlog_le : Real.log (2 * (k : ℝ) * XReal N) ≤ 3 * Real.log (N : ℝ) := by
      have h := Real.log_le_log (mul_pos (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < k))) (XReal_pos (by omega))) h2kX
      rw [Real.log_pow] at h
      simpa using h
    have hlog_nn : 0 ≤ Real.log (2 * (k : ℝ) * XReal N) :=
      Real.log_nonneg (by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hX2 : (2 : ℝ) ≤ XReal N := XReal_ge_two hNbig
        nlinarith)
    have hsq : (Real.log (2 * (k : ℝ) * XReal N)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
      calc (Real.log (2 * (k : ℝ) * XReal N)) ^ 2
          ≤ (3 * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
        _ = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
    rw [hsqrtX] at h1
    calc primeAPError (XReal N) k
        ≤ C * (N : ℝ) ^ ((19 : ℝ) / 40) * (Real.log (2 * (k : ℝ) * XReal N)) ^ 2 := h1
      _ ≤ C * (N : ℝ) ^ ((19 : ℝ) / 40) * (9 * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 9 * C * (N : ℝ) ^ ((19 : ℝ) / 40) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hsum : directRemErrorSmall N ≤
      K * (N : ℝ) ^ (θ + (19 : ℝ) / 40) * (Real.log (N : ℝ)) ^ 10 := by
    unfold directRemErrorSmall
    calc ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3) * primeAPError (XReal N) k
        ≤ ∑ k ∈ Finset.Icc 1 M,
            ((k.divisors.card : ℝ) ^ 3) * (9 * C * (N : ℝ) ^ ((19 : ℝ) / 40) * (Real.log (N : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hterm k hk) (by positivity)
      _ = (∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3)) *
            (9 * C * (N : ℝ) ^ ((19 : ℝ) / 40) * (Real.log (N : ℝ)) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((N : ℝ) ^ θ * (2 * Real.log (N : ℝ)) ^ 8) *
            (9 * C * (N : ℝ) ^ ((19 : ℝ) / 40) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right htau (by positivity)
      _ = K * ((N : ℝ) ^ θ * (N : ℝ) ^ ((19 : ℝ) / 40)) * (Real.log (N : ℝ)) ^ 10 := by
          dsimp [K]; rw [mul_pow]; ring
      _ = K * (N : ℝ) ^ (θ + (19 : ℝ) / 40) * (Real.log (N : ℝ)) ^ 10 := by
          rw [← Real.rpow_add hNpos]
  have hlog19 := hN₁ N ((le_max_right _ _).trans hN)
  have hKmul : K * (Real.log (N : ℝ)) ^ 19 ≤ (N : ℝ) ^ ((21 : ℝ) / 2500) := by
    have h := mul_le_mul_of_nonneg_left hlog19 hK.le
    have hid : K * (1 / K * (N : ℝ) ^ ((21 : ℝ) / 2500)) = (N : ℝ) ^ ((21 : ℝ) / 2500) := by
      field_simp [hK.ne']
    linarith
  refine hsum.trans ?_
  rw [le_div_iff₀ (pow_pos hlogN_pos 9)]
  calc K * (N : ℝ) ^ (θ + (19 : ℝ) / 40) * (Real.log (N : ℝ)) ^ 10 * (Real.log (N : ℝ)) ^ 9
      = (N : ℝ) ^ (θ + (19 : ℝ) / 40) * (K * (Real.log (N : ℝ)) ^ 19) := by ring
    _ ≤ (N : ℝ) ^ (θ + (19 : ℝ) / 40) * (N : ℝ) ^ ((21 : ℝ) / 2500) :=
        mul_le_mul_of_nonneg_left hKmul (by positivity)
    _ = (N : ℝ) ^ ((θ + (19 : ℝ) / 40) + (21 : ℝ) / 2500) := (Real.rpow_add hNpos _ _).symm
    _ = XReal N := by unfold XReal θ; congr 1; norm_num

end CaiGrhPrimeAP
