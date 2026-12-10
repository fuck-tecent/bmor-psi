import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharDecompZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeIPrincipalZ

/-!
# Principal-Character Evaluation for the Type II Bottom Strip (`S_bot_log` and `S_bot_rem`)

Evaluates the principal-character sums arising from the Vaughan Type II bottom strip
`m ∈ Ioc W uT` (`uT < 2 * W`), `u ∈ Ioc lo hi`:
when `v = N - m * u` is swapped outside `m`, `m` runs over an interval `Ioc M₁(v) M₂(v)` with
`W ≤ M₁(v) ≤ M₂(v) ≤ 2 * W`, so both `∑ μ(m)/φ(m)` and `∑ -(μ(m) log m)/φ(m)` cancel between
`M₂(v)` and `M₁(v)` down to `O((1 + S0) * Err_rough)` without any main term!
-/

namespace KcOmegaTargetModmV2.TypeISbotPrincipalZ

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.CharDecompZ
open KcOmegaTargetModmV2.TypeIPrincipalZ
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-- Exact interval-inversion equivalence: for `1 ≤ a`, `1 ≤ h`, `m * h < N`, `v < N`:
`v ∈ Ioc (N - m * h - 1) (N - m * l - 1)` iff `(N - v - 1) / h < m` and (`l = 0 ∨ m ≤ (N - v - 1) / l`). -/
lemma mem_Ioc_sub_mul_iff {N m l h v : ℕ} (hh : 1 ≤ h) (hlh : l ≤ h)
    (hmh : m * h < N) (hv : v < N) :
    v ∈ Finset.Ioc (N - m * h - 1) (N - m * l - 1) ↔
      (N - v - 1) / h < m ∧ (l = 0 ∨ m ≤ (N - v - 1) / l) := by
  have hml : m * l ≤ m * h := Nat.mul_le_mul_left m hlh
  rw [Finset.mem_Ioc]
  have hlo_iff : N - m * h - 1 < v ↔ (N - v - 1) / h < m := by
    rw [Nat.div_lt_iff_lt_mul hh]
    omega
  have hhi_iff : v ≤ N - m * l - 1 ↔ l = 0 ∨ m ≤ (N - v - 1) / l := by
    by_cases hl0 : l = 0
    · subst hl0; simp; omega
    · have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
      simp only [hl0, false_or, Nat.le_div_iff_mul_le hl_pos]
      omega
  exact and_congr hlo_iff hhi_iff

/-- Principal-character bound for the Type II bottom-strip log sum `S_bot_log`.
Because `m` runs over `Ioc M₁(v) M₂(v) ⊆ Ioc W (2 * W)`, the `S0 (N * v) / E1 z (N * v)` main
term cancels identically between `M₂(v)` and `M₁(v)`. -/
lemma principal_Sbot_log_eval {z N W uT lo hi R₁ : ℕ} {E_r S0_max : ℝ}
    (_hz : 8 ≤ z) (hW : 16 ≤ W) (h2WN : 2 * W ≤ N) (huT : uT ≤ 2 * W)
    (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi) (huThi : uT * hi < N)
    (hEr_nn : 0 ≤ E_r) (hS0_nn : 0 ≤ S0_max)
    (hS0_bd : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ N * N → S0 M ≤ S0_max)
    (hRough : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ N * N → ∀ X : ℕ, W ≤ X → X ≤ 2 * W →
      |∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime M ∧ isRoughZ z m),
          (μ m : ℝ) / (Nat.totient m : ℝ)| ≤ E_r ∧
      |(∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime M ∧ isRoughZ z m),
          -(μ m : ℝ) * Real.log (m : ℝ) / (Nat.totient m : ℝ)) - S0 M / E1 z M| ≤
        (1 + S0 M) * E_r)
    (F : ℕ → ℂ) (hF : ∀ v, ‖F v‖ ≤ 1) :
    let S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    let L := Real.log (N : ℝ)
    ‖∑ m ∈ (Finset.Ioc W uT).filter (fun m => m.Coprime N ∧ isRoughZ z m),
        (μ m : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((m * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ v ∈ (Finset.Ioc (N - m * hi - 1) (N - m * lo - 1)).filter
            (fun v => v.Coprime (N * m * ∏ p ∈ s, p) ∧ Even (N * v)),
            ((Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F v‖ ≤
      (N : ℝ) * Real.exp (2 * S_P1) * (2 * L * E_r + 2 * (1 + S0_max) * E_r) := by
  intro S1 S_P1 L
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set M_set := (Finset.Ioc W uT).filter (fun m => m.Coprime N ∧ isRoughZ z m)
  set V_all := (Finset.Ioc 0 (N - 1)).filter (fun v => v.Coprime N ∧ Even (N * v))
  have hm_cop_s : ∀ m ∈ M_set, ∀ s ∈ S1, m.Coprime (∏ p ∈ s, p) := by
    intro m hm s hs
    have hm_rough := (Finset.mem_filter.mp hm).2.2
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpr := (Finset.mem_filter.mp (hsP hp)).2.1
    have hpz := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsP hp)).1).2
    refine (hpr.coprime_iff_not_dvd.mpr fun hpm => ?_).symm
    have hgt := hm_rough.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpm, by have := hm_rough.1; omega⟩)
    omega
  -- Swap `v ∈ V_all` outside `(m, s)`
  have hswap :
      (∑ m ∈ M_set, (μ m : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((m * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ v ∈ (Finset.Ioc (N - m * hi - 1) (N - m * lo - 1)).filter
            (fun v => v.Coprime (N * m * ∏ p ∈ s, p) ∧ Even (N * v)),
            ((Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F v) =
      ∑ v ∈ V_all,
        ((∑ s ∈ S1.filter (fun s => v.Coprime (∏ p ∈ s, p)),
            (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) : ℝ) : ℂ) *
        (((Real.log ((N - v : ℕ) : ℝ) *
            (∑ m ∈ (Finset.Ioc (max W ((N - v - 1) / hi)) (min uT ((N - v - 1) / lo))).filter
                (fun m => m.Coprime (N * v) ∧ isRoughZ z m), (μ m : ℝ) / (Nat.totient m : ℝ)) +
          ∑ m ∈ (Finset.Ioc (max W ((N - v - 1) / hi)) (min uT ((N - v - 1) / lo))).filter
              (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
            -(μ m : ℝ) * Real.log (m : ℝ) / (Nat.totient m : ℝ)) : ℝ) : ℂ) * F v := by
    have h1 : ∀ m ∈ M_set,
        (μ m : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((m * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ v ∈ (Finset.Ioc (N - m * hi - 1) (N - m * lo - 1)).filter
            (fun v => v.Coprime (N * m * ∏ p ∈ s, p) ∧ Even (N * v)),
            ((Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F v =
        ∑ v ∈ V_all, ∑ s ∈ S1,
          if v ∈ Finset.Ioc (N - m * hi - 1) (N - m * lo - 1) ∧ v.Coprime m ∧ v.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (((μ m : ℝ) / (Nat.totient m : ℝ)) * (Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ))) : ℂ) * F v
          else 0 := by
      intro m hm
      have hm_le : m ≤ uT := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
      have hmhi : m * hi < N := lt_of_le_of_lt (Nat.mul_le_mul_right hi hm_le) huThi
      rw [Finset.mul_sum]
      have hs_rew : ∀ s ∈ S1,
          (μ m : ℂ) * (((-1 : ℂ) ^ s.card / (((m * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ v ∈ (Finset.Ioc (N - m * hi - 1) (N - m * lo - 1)).filter
              (fun v => v.Coprime (N * m * ∏ p ∈ s, p) ∧ Even (N * v)),
              ((Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F v) =
          ∑ v ∈ V_all,
            if v ∈ Finset.Ioc (N - m * hi - 1) (N - m * lo - 1) ∧ v.Coprime m ∧ v.Coprime (∏ p ∈ s, p) then
              (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                (((μ m : ℝ) / (Nat.totient m : ℝ)) * (Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ))) : ℂ) * F v
            else 0 := by
        intro s hs
        have hsub : (Finset.Ioc (N - m * hi - 1) (N - m * lo - 1)).filter
              (fun v => v.Coprime (N * m * ∏ p ∈ s, p) ∧ Even (N * v)) =
            V_all.filter (fun v => v ∈ Finset.Ioc (N - m * hi - 1) (N - m * lo - 1) ∧
              v.Coprime m ∧ v.Coprime (∏ p ∈ s, p)) := by
          ext v
          simp only [V_all, Finset.mem_filter, Finset.mem_Ioc, mul_assoc, Nat.coprime_mul_iff_right]
          constructor
          · rintro ⟨⟨hlo, hhi⟩, ⟨hvN, hvm, hvs⟩, hvEv⟩
            exact ⟨⟨⟨by omega, by omega⟩, hvN, hvEv⟩, ⟨hlo, hhi⟩, hvm, hvs⟩
          · rintro ⟨⟨_, hvN, hvEv⟩, ⟨hlo, hhi⟩, hvm, hvs⟩
            exact ⟨⟨hlo, hhi⟩, ⟨hvN, hvm, hvs⟩, hvEv⟩
        rw [hsub, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := V_all)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hphi : ((m * ∏ p ∈ s, p).totient : ℂ) = (m.totient : ℂ) * (((∏ p ∈ s, p).totient : ℕ) : ℂ) := by
          exact_mod_cast Nat.totient_mul (hm_cop_s m hm s hs)
        split_ifs
        · rw [hphi]; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hs_rew, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1
    have hv_ltN : v < N := by omega
    have hM_filt : (Finset.Ioc (max W ((N - v - 1) / hi)) (min uT ((N - v - 1) / lo))).filter
          (fun m => m.Coprime (N * v) ∧ isRoughZ z m) =
        M_set.filter (fun m => v ∈ Finset.Ioc (N - m * hi - 1) (N - m * lo - 1) ∧ v.Coprime m) := by
      ext m
      simp only [M_set, Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, le_min_iff,
        Nat.coprime_mul_iff_right, Nat.coprime_comm]
      constructor
      · rintro ⟨⟨⟨hWm, hhim⟩, hmuT, hmlo⟩, ⟨hmN, hmv⟩, hm_r⟩
        have hmhi : m * hi < N := lt_of_le_of_lt (Nat.mul_le_mul_right hi hmuT) huThi
        have hmem := Finset.mem_Ioc.mp ((mem_Ioc_sub_mul_iff (by omega : 1 ≤ hi) hlohi hmhi hv_ltN).mpr ⟨hhim, Or.inr hmlo⟩)
        exact ⟨⟨⟨hWm, hmuT⟩, hmN, hm_r⟩, hmem, hmv⟩
      · rintro ⟨⟨⟨hWm, hmuT⟩, hmN, hm_r⟩, hmem, hmv⟩
        have hmhi : m * hi < N := lt_of_le_of_lt (Nat.mul_le_mul_right hi hmuT) huThi
        rcases (mem_Ioc_sub_mul_iff (by omega : 1 ≤ hi) hlohi hmhi hv_ltN).mp (Finset.mem_Ioc.mpr hmem) with ⟨hhim, hlo_or⟩
        have hmlo : m ≤ (N - v - 1) / lo := hlo_or.resolve_left (by omega)
        exact ⟨⟨⟨hWm, hhim⟩, hmuT, hmlo⟩, ⟨hmN, hmv⟩, hm_r⟩
    rw [hM_filt]
    have hpull : (∑ m ∈ M_set, ∑ s ∈ S1,
          if v ∈ Finset.Ioc (N - m * hi - 1) (N - m * lo - 1) ∧ v.Coprime m ∧ v.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (((μ m : ℝ) / (Nat.totient m : ℝ)) * (Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ))) : ℂ) * F v
          else 0) =
        (∑ s ∈ S1.filter (fun s => v.Coprime (∏ p ∈ s, p)),
          (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) : ℝ) : ℂ)) *
        (∑ m ∈ M_set.filter (fun m => v ∈ Finset.Ioc (N - m * hi - 1) (N - m * lo - 1) ∧ v.Coprime m),
          ((((μ m : ℝ) / (Nat.totient m : ℝ)) * (Real.log ((N - v : ℕ) : ℝ) - Real.log (m : ℝ)) : ℝ) : ℂ)) * F v := by
      rw [Finset.sum_comm, Finset.sum_filter (s := S1), Finset.sum_filter (s := M_set), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hvs : v.Coprime (∏ p ∈ s, p)
      · rw [ite_eq_left hvs, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by
          by_cases hm : v ∈ Finset.Ioc (N - m * hi - 1) (N - m * lo - 1) ∧ v.Coprime m
          · rw [ite_eq_left ⟨hm.1, hm.2, hvs⟩, ite_eq_left hm]; push_cast; ring
          · rw [ite_eq_right (fun h => hm ⟨h.1, h.2.1⟩), ite_eq_right hm]; ring
      · rw [ite_eq_right hvs, zero_mul, zero_mul]
        exact Finset.sum_eq_zero fun m _ => by simp [hvs]
    rw [hpull]
    congr 1; congr 1
    · rw [Complex.ofReal_sum]
    · rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by push_cast; ring
  rw [hswap]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ v ∈ V_all, ‖_‖
      ≤ ∑ _v ∈ V_all, Real.exp (2 * S_P1) * (2 * L * E_r + 2 * (1 + S0_max) * E_r) := by
        refine Finset.sum_le_sum fun v hv => ?_
        rcases Finset.mem_filter.mp hv with ⟨hvI, _, hvEv⟩
        rcases Finset.mem_Ioc.mp hvI with ⟨hv_pos, hv_le⟩
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (hF v) (by positivity)).trans ?_
        rw [mul_one]
        have hEapp : |∑ s ∈ S1.filter (fun s => v.Coprime (∏ p ∈ s, p)),
            (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| ≤ Real.exp (2 * S_P1) := by
          calc _ ≤ ∑ s ∈ S1.filter (fun s => v.Coprime (∏ p ∈ s, p)),
                  |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ s ∈ S1.filter (fun s => v.Coprime (∏ p ∈ s, p)),
                  (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                Finset.sum_congr rfl fun s _ => by
                  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
            _ ≤ ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            _ ≤ Real.exp (2 * S_P1) := sum_bonf_inv_totient_le_exp
        set M1 := max W ((N - v - 1) / hi)
        set M2 := min uT ((N - v - 1) / lo)
        have hinner : |Real.log ((N - v : ℕ) : ℝ) *
              (∑ m ∈ (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m), (μ m : ℝ) / (Nat.totient m : ℝ)) +
            ∑ m ∈ (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
              -(μ m : ℝ) * Real.log (m : ℝ) / (Nat.totient m : ℝ)| ≤
            2 * L * E_r + 2 * (1 + S0_max) * E_r := by
          by_cases hlt : M1 < M2
          · have hM1_ge : W ≤ M1 := le_max_left _ _
            have hM2_le : M2 ≤ 2 * W := (min_le_left _ _).trans huT
            have hM1_le : M1 ≤ 2 * W := hlt.le.trans hM2_le
            have hM2_ge : W ≤ M2 := hM1_ge.trans hlt.le
            have hNv2 : 2 ≤ N * v := by nlinarith
            have hNv_le : N * v ≤ N * N := Nat.mul_le_mul_left N (by omega)
            have hR1 := hRough (N * v) hNv2 hvEv hNv_le M1 hM1_ge hM1_le
            have hR2 := hRough (N * v) hNv2 hvEv hNv_le M2 hM2_ge hM2_le
            have hS0v := hS0_bd (N * v) hNv2 hvEv hNv_le
            have hIoc_split : ∀ g : ℕ → ℝ,
                (∑ m ∈ (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m), g m) =
                (∑ m ∈ (Finset.Icc 1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m), g m) -
                (∑ m ∈ (Finset.Icc 1 M1).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m), g m) := by
              intro g
              have hU : Finset.Icc 1 M2 = Finset.Icc 1 M1 ∪ Finset.Ioc M1 M2 := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
              have hD : Disjoint (Finset.Icc 1 M1) (Finset.Ioc M1 M2) :=
                Finset.disjoint_left.mpr fun m h1 h2 => by
                  have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
              have hfU : (Finset.Icc 1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m) =
                  (Finset.Icc 1 M1).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m) ∪
                  (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m) := by
                rw [hU, Finset.filter_union]
              rw [hfU, Finset.sum_union (Finset.disjoint_filter_filter hD)]; ring
            have hd1 : |∑ m ∈ (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                (μ m : ℝ) / (Nat.totient m : ℝ)| ≤ 2 * E_r := by
              rw [hIoc_split]; exact (abs_sub _ _).trans (by linarith [hR1.1, hR2.1])
            have hd2 : |∑ m ∈ (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                -(μ m : ℝ) * Real.log (m : ℝ) / (Nat.totient m : ℝ)| ≤ 2 * (1 + S0_max) * E_r := by
              rw [hIoc_split]
              set A2 := ∑ m ∈ (Finset.Icc 1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                  -(μ m : ℝ) * Real.log (m : ℝ) / (Nat.totient m : ℝ)
              set A1 := ∑ m ∈ (Finset.Icc 1 M1).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                  -(μ m : ℝ) * Real.log (m : ℝ) / (Nat.totient m : ℝ)
              have hsub : A2 - A1 = (A2 - S0 (N * v) / E1 z (N * v)) - (A1 - S0 (N * v) / E1 z (N * v)) := by ring
              rw [hsub]
              have hb1 : |A1 - S0 (N * v) / E1 z (N * v)| ≤ (1 + S0_max) * E_r :=
                hR1.2.trans (mul_le_mul_of_nonneg_right (by linarith) hEr_nn)
              have hb2 : |A2 - S0 (N * v) / E1 z (N * v)| ≤ (1 + S0_max) * E_r :=
                hR2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hEr_nn)
              exact (abs_sub _ _).trans (by linarith)
            have hlog_bd : |Real.log ((N - v : ℕ) : ℝ)| ≤ L := by
              rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - v)))]
              exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (Nat.sub_le N v))
            refine (abs_add_le _ _).trans (add_le_add ?_ hd2)
            rw [abs_mul]
            calc |Real.log ((N - v : ℕ) : ℝ)| * |∑ m ∈ _, _| ≤ L * (2 * E_r) :=
                  mul_le_mul hlog_bd hd1 (abs_nonneg _) hL_nn
              _ = 2 * L * E_r := by ring
          · have hemp : Finset.Ioc M1 M2 = ∅ := Finset.Ioc_eq_empty hlt
            rw [hemp, Finset.filter_empty, Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero, abs_zero]
            positivity
        exact mul_le_mul hEapp hinner (abs_nonneg _) (Real.exp_nonneg _)
    _ = (V_all.card : ℝ) * (Real.exp (2 * S_P1) * (2 * L * E_r + 2 * (1 + S0_max) * E_r)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (Real.exp (2 * S_P1) * (2 * L * E_r + 2 * (1 + S0_max) * E_r)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
    _ = _ := by ring

/-- Principal-character bound for the Type II bottom-strip remainder sum `S_bot_rem`. -/
lemma principal_Sbot_rem_eval {z N W uT lo hi R₁ : ℕ} {E_r : ℝ}
    (hz : 8 ≤ z) (hW : 16 ≤ W) (h2W2N : 2 * W * W ≤ N) (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ))
    (huT : uT ≤ 2 * W) (hlohi : lo ≤ hi) (huThi : uT * hi < N)
    (hEr_nn : 0 ≤ E_r)
    (hRough1 : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ N * N * N → ∀ X : ℕ, W ≤ X → X ≤ 2 * W →
      |∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime M ∧ isRoughZ z m),
          (μ m : ℝ) / (Nat.totient m : ℝ)| ≤ E_r)
    (F : ℕ → ℂ) (hF : ∀ v, ‖F v‖ ≤ 1) :
    let S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    let L := Real.log (N : ℝ)
    ‖∑ m ∈ (Finset.Ioc W uT).filter (fun m => m.Coprime N ∧ isRoughZ z m),
      ∑ r ∈ (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ isRoughZ z r),
        (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((m * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ v ∈ (Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1)).filter
              (fun v => v.Coprime (N * (m * r) * ∏ p ∈ s, p) ∧ Even (N * v)), F v‖ ≤
      (N : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
        (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) := by
  intro S1 S_P1 L
  have hWN : W ≤ N := by nlinarith
  have h2WN : 2 * W ≤ N := by nlinarith
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set M_set := (Finset.Ioc W uT).filter (fun m => m.Coprime N ∧ isRoughZ z m)
  set R_set := (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ isRoughZ z r)
  set V_all := (Finset.Ioc 0 (N - 1)).filter (fun v => v.Coprime N ∧ Even (N * v))
  have hmr_cop_s : ∀ m ∈ M_set, ∀ r ∈ R_set, ∀ s ∈ S1, (m * r).Coprime (∏ p ∈ s, p) := by
    intro m hm r hr s hs
    have hm_r := (Finset.mem_filter.mp hm).2.2
    have hr_r := (Finset.mem_filter.mp hr).2.2
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpr := (Finset.mem_filter.mp (hsP hp)).2.1
    have hpz := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsP hp)).1).2
    refine (hpr.coprime_iff_not_dvd.mpr fun hpmr => ?_).symm
    rcases hpr.dvd_mul.mp hpmr with hpm | hpr'
    · have := hm_r.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpm, by have := hm_r.1; omega⟩); omega
    · have := hr_r.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpr', by have := hr_r.1; omega⟩); omega
  -- Swap `v ∈ V_all` and `r ∈ R_set` outside `(m, s)`
  have hswap :
      (∑ m ∈ M_set, ∑ r ∈ R_set, (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((m * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ v ∈ (Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1)).filter
              (fun v => v.Coprime (N * (m * r) * ∏ p ∈ s, p) ∧ Even (N * v)), F v) =
      ∑ v ∈ V_all,
        ((∑ s ∈ S1.filter (fun s => v.Coprime (∏ p ∈ s, p)),
            (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) : ℝ) : ℂ) *
        ((∑ r ∈ R_set.filter (fun r => v.Coprime r ∧ 1 ≤ hi / r),
            ArithmeticFunction.vonMangoldt r *
              ∑ m ∈ (Finset.Ioc (max W ((N - v - 1) / (r * (hi / r))))
                  (if lo / r = 0 then uT else min uT ((N - v - 1) / (r * (lo / r))))).filter
                  (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                (μ m : ℝ) / (((m * r).totient : ℕ) : ℝ) : ℝ) : ℂ) * F v := by
    have h1 : ∀ m ∈ M_set, ∀ r ∈ R_set,
        (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((m * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ v ∈ (Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1)).filter
              (fun v => v.Coprime (N * (m * r) * ∏ p ∈ s, p) ∧ Even (N * v)), F v =
        ∑ v ∈ V_all, ∑ s ∈ S1,
          if v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧
              v.Coprime m ∧ v.Coprime r ∧ v.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ m : ℝ) / (((m * r).totient : ℕ) : ℝ))) : ℂ) * F v
          else 0 := by
      intro m hm r hr
      have hm_le : m ≤ uT := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
      have hmr_hi : (m * r) * (hi / r) < N := by
        have h1 : r * (hi / r) ≤ hi := Nat.mul_div_le hi r
        have h2 : m * (r * (hi / r)) ≤ uT * hi := Nat.mul_le_mul hm_le h1
        have h3 : (m * r) * (hi / r) = m * (r * (hi / r)) := by ring
        omega
      rw [Finset.mul_sum]
      have hs_rew : ∀ s ∈ S1,
          (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            (((-1 : ℂ) ^ s.card / ((((m * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ v ∈ (Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1)).filter
                (fun v => v.Coprime (N * (m * r) * ∏ p ∈ s, p) ∧ Even (N * v)), F v) =
          ∑ v ∈ V_all,
            if v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧
                v.Coprime m ∧ v.Coprime r ∧ v.Coprime (∏ p ∈ s, p) then
              (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                (ArithmeticFunction.vonMangoldt r * ((μ m : ℝ) / (((m * r).totient : ℕ) : ℝ))) : ℂ) * F v
            else 0 := by
        intro s hs
        have hsub : (Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1)).filter
              (fun v => v.Coprime (N * (m * r) * ∏ p ∈ s, p) ∧ Even (N * v)) =
            V_all.filter (fun v => v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧
              v.Coprime m ∧ v.Coprime r ∧ v.Coprime (∏ p ∈ s, p)) := by
          ext v
          simp only [V_all, Finset.mem_filter, Finset.mem_Ioc, mul_assoc, Nat.coprime_mul_iff_right]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨hvN, hvm, hvr, hvs⟩, hvEv⟩
            exact ⟨⟨⟨by omega, by omega⟩, hvN, hvEv⟩, ⟨h1, h2⟩, hvm, hvr, hvs⟩
          · rintro ⟨⟨_, hvN, hvEv⟩, ⟨h1, h2⟩, hvm, hvr, hvs⟩
            exact ⟨⟨h1, h2⟩, ⟨hvN, hvm, hvr, hvs⟩, hvEv⟩
        rw [hsub, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := V_all)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hphi : (((m * r) * ∏ p ∈ s, p).totient : ℂ) =
            ((m * r).totient : ℂ) * (((∏ p ∈ s, p).totient : ℕ) : ℂ) := by
          exact_mod_cast Nat.totient_mul (hmr_cop_s m hm r hr s hs)
        split_ifs
        · rw [hphi]; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hs_rew, Finset.sum_comm]
    have h2 : (∑ m ∈ M_set, ∑ r ∈ R_set,
          (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((m * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ v ∈ (Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1)).filter
                (fun v => v.Coprime (N * (m * r) * ∏ p ∈ s, p) ∧ Even (N * v)), F v) =
        ∑ m ∈ M_set, ∑ v ∈ V_all, ∑ r ∈ R_set, ∑ s ∈ S1,
          if v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧
              v.Coprime m ∧ v.Coprime r ∧ v.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ m : ℝ) / (((m * r).totient : ℕ) : ℝ))) : ℂ) * F v
          else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_congr rfl (fun r hr => h1 m hm r hr), Finset.sum_comm]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1
    have hv_ltN : v < N := by omega
    -- Swap `m, r, s` → `s, r, m`
    have h3 : (∑ m ∈ M_set, ∑ r ∈ R_set, ∑ s ∈ S1,
          if v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧
              v.Coprime m ∧ v.Coprime r ∧ v.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ m : ℝ) / (((m * r).totient : ℕ) : ℝ))) : ℂ) * F v
          else 0) =
        ∑ s ∈ S1, ∑ r ∈ R_set, ∑ m ∈ M_set,
          if v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧
              v.Coprime m ∧ v.Coprime r ∧ v.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ m : ℝ) / (((m * r).totient : ℕ) : ℝ))) : ℂ) * F v
          else 0 := by
      rw [Finset.sum_comm]
      have hmid : ∀ r ∈ R_set, (∑ m ∈ M_set, ∑ s ∈ S1,
            if v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧
                v.Coprime m ∧ v.Coprime r ∧ v.Coprime (∏ p ∈ s, p) then
              (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                (ArithmeticFunction.vonMangoldt r * ((μ m : ℝ) / (((m * r).totient : ℕ) : ℝ))) : ℂ) * F v
            else 0) =
          ∑ s ∈ S1, ∑ m ∈ M_set,
            if v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧
                v.Coprime m ∧ v.Coprime r ∧ v.Coprime (∏ p ∈ s, p) then
              (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                (ArithmeticFunction.vonMangoldt r * ((μ m : ℝ) / (((m * r).totient : ℕ) : ℝ))) : ℂ) * F v
            else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hmid, Finset.sum_comm]
    rw [h3, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_filter (s := S1), Finset.sum_filter (s := R_set)]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hvs : v.Coprime (∏ p ∈ s, p)
    · rw [ite_eq_left hvs, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      by_cases hhr : 1 ≤ hi / r
      · have hM_filt : (Finset.Ioc (max W ((N - v - 1) / (r * (hi / r))))
              (if lo / r = 0 then uT else min uT ((N - v - 1) / (r * (lo / r))))).filter
              (fun m => m.Coprime (N * v) ∧ isRoughZ z m) =
            M_set.filter (fun m => v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧ v.Coprime m) := by
          ext m
          simp only [M_set, Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, Nat.coprime_mul_iff_right, Nat.coprime_comm]
          have hrh_pos : 1 ≤ r * (hi / r) := Nat.mul_pos hr1 hhr
          have hrl_le_rh : r * (lo / r) ≤ r * (hi / r) := Nat.mul_le_mul_left r (Nat.div_le_div_right hlohi)
          constructor
          · rintro ⟨⟨⟨hWm, hhim⟩, hm_hi⟩, ⟨hmN, hmv⟩, hm_r⟩
            have hmuT : m ≤ uT := by
              by_cases h0 : lo / r = 0
              · rwa [ite_eq_left h0] at hm_hi
              · rw [ite_eq_right h0] at hm_hi; exact (le_min_iff.mp hm_hi).1
            have hmrh : m * (r * (hi / r)) < N := by
              have h1 : r * (hi / r) ≤ hi := Nat.mul_div_le hi r
              exact lt_of_le_of_lt (Nat.mul_le_mul hmuT h1) huThi
            have hlo_cond : r * (lo / r) = 0 ∨ m ≤ (N - v - 1) / (r * (lo / r)) := by
              by_cases h0 : lo / r = 0
              · exact Or.inl (by rw [h0, mul_zero])
              · rw [ite_eq_right h0] at hm_hi; exact Or.inr (le_min_iff.mp hm_hi).2
            have hmem := Finset.mem_Ioc.mp ((mem_Ioc_sub_mul_iff hrh_pos hrl_le_rh hmrh hv_ltN).mpr ⟨hhim, hlo_cond⟩)
            have hmul1 : (m * r) * (hi / r) = m * (r * (hi / r)) := by ring
            have hmul2 : (m * r) * (lo / r) = m * (r * (lo / r)) := by ring
            rw [hmul1, hmul2]; exact ⟨⟨⟨hWm, hmuT⟩, hmN, hm_r⟩, hmem, hmv⟩
          · rintro ⟨⟨⟨hWm, hmuT⟩, hmN, hm_r⟩, hmem, hmv⟩
            have hmul1 : (m * r) * (hi / r) = m * (r * (hi / r)) := by ring
            have hmul2 : (m * r) * (lo / r) = m * (r * (lo / r)) := by ring
            rw [hmul1, hmul2] at hmem
            have hmrh : m * (r * (hi / r)) < N := by
              have h1 : r * (hi / r) ≤ hi := Nat.mul_div_le hi r
              exact lt_of_le_of_lt (Nat.mul_le_mul hmuT h1) huThi
            rcases (mem_Ioc_sub_mul_iff hrh_pos hrl_le_rh hmrh hv_ltN).mp (Finset.mem_Ioc.mpr hmem) with ⟨hhim, hlo_or⟩
            have hm_hi : m ≤ if lo / r = 0 then uT else min uT ((N - v - 1) / (r * (lo / r))) := by
              by_cases h0 : lo / r = 0
              · rw [ite_eq_left h0]; exact hmuT
              · rw [ite_eq_right h0]
                have hne : r * (lo / r) ≠ 0 := Nat.mul_ne_zero (by omega) h0
                exact le_min hmuT (hlo_or.resolve_left hne)
            exact ⟨⟨⟨hWm, hhim⟩, hm_hi⟩, ⟨hmN, hmv⟩, hm_r⟩
        by_cases hvr : v.Coprime r
        · rw [ite_eq_left ⟨hvr, hhr⟩, hM_filt, Complex.ofReal_mul, Complex.ofReal_sum,
            Finset.sum_filter (s := M_set), Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by
            by_cases hm : v ∈ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) ∧ v.Coprime m
            · rw [ite_eq_left ⟨hm.1, hm.2, hvr, hvs⟩, ite_eq_left hm]; push_cast; ring
            · rw [ite_eq_right (fun h => hm ⟨h.1, h.2.1⟩), ite_eq_right hm]; ring
        · rw [ite_eq_right (fun h => hvr h.1), mul_zero, zero_mul]
          exact Finset.sum_eq_zero fun m _ => by simp [hvr]
      · have hhi0 : hi / r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun h => hhr h)
        have hlo0 : lo / r = 0 := Nat.eq_zero_of_le_zero (hhi0 ▸ Nat.div_le_div_right hlohi)
        have hne : ¬ (v.Coprime r ∧ 1 ≤ hi / r) := fun h => hhr h.2
        rw [ite_eq_right hne, mul_zero, zero_mul]
        have hemp : ∀ m, v ∉ Finset.Ioc (N - (m * r) * (hi / r) - 1) (N - (m * r) * (lo / r) - 1) := by
          intro m; rw [hhi0, hlo0, mul_zero, Finset.Ioc_eq_empty (lt_irrefl _)]; simp
        exact Finset.sum_eq_zero fun m _ => by simp [hemp m]
    · rw [ite_eq_right hvs]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => by simp [hvs]
  rw [hswap]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ v ∈ V_all, ‖_‖
      ≤ ∑ _v ∈ V_all, Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
          (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) := by
        refine Finset.sum_le_sum fun v hv => ?_
        rcases Finset.mem_filter.mp hv with ⟨hvI, _, hvEv⟩
        rcases Finset.mem_Ioc.mp hvI with ⟨hv_pos, hv_le⟩
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (hF v) (by positivity)).trans ?_
        rw [mul_one]
        have hEapp : |∑ s ∈ S1.filter (fun s => v.Coprime (∏ p ∈ s, p)),
            (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| ≤ Real.exp (2 * S_P1) := by
          calc _ ≤ ∑ s ∈ S1.filter (fun s => v.Coprime (∏ p ∈ s, p)),
                  (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ => by
                  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)])
            _ ≤ ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            _ ≤ Real.exp (2 * S_P1) := sum_bonf_inv_totient_le_exp
        have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
        have hlog2W : 0 ≤ Real.log ((2 * W : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * W))
        have hr_sum : |∑ r ∈ R_set.filter (fun r => v.Coprime r ∧ 1 ≤ hi / r),
            ArithmeticFunction.vonMangoldt r *
              ∑ m ∈ (Finset.Ioc (max W ((N - v - 1) / (r * (hi / r))))
                  (if lo / r = 0 then uT else min uT ((N - v - 1) / (r * (lo / r))))).filter
                  (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                (μ m : ℝ) / (((m * r).totient : ℕ) : ℝ)| ≤
            (3 * L * (1 + Real.log (W : ℝ))) * (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) := by
          calc _ ≤ ∑ r ∈ R_set.filter (fun r => v.Coprime r ∧ 1 ≤ hi / r),
                  (L * (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))) * ((1 : ℝ) / (r.totient : ℝ)) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
                have hrR := (Finset.mem_filter.mp hr).1
                rcases Finset.mem_filter.mp hrR with ⟨hrI, _, hr_rough⟩
                rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                by_cases hLr0 : ArithmeticFunction.vonMangoldt r = 0
                · rw [hLr0, zero_mul]; positivity
                · have hpp : IsPrimePow r := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLr0
                  have hLr_le : ArithmeticFunction.vonMangoldt r ≤ L :=
                    ArithmeticFunction.vonMangoldt_le_log.trans
                      (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hrI).1)
                        (by exact_mod_cast ((Finset.mem_Icc.mp hrI).2.trans hWN)))
                  set M1 := max W ((N - v - 1) / (r * (hi / r)))
                  set M2 := if lo / r = 0 then uT else min uT ((N - v - 1) / (r * (lo / r)))
                  have hm_bd : |∑ m ∈ (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                      (μ m : ℝ) / (((m * r).totient : ℕ) : ℝ)| ≤
                      (1 / (r.totient : ℝ)) * (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) := by
                    by_cases hlt : M1 < M2
                    · have hM1_ge : W ≤ M1 := le_max_left _ _
                      have hM2_le : M2 ≤ 2 * W := by
                        dsimp only [M2]; split_ifs
                        · exact huT
                        · exact (min_le_left _ _).trans huT
                      have hM1_le : M1 ≤ 2 * W := hlt.le.trans hM2_le
                      have hM2_ge : W ≤ M2 := hM1_ge.trans hlt.le
                      have hNvr2 : 2 ≤ N * v * r := by
                        have hN2 : 2 ≤ N := by nlinarith only [hW, h2W2N]
                        have hNv : 2 ≤ N * v := by nlinarith only [hN2, hv_pos]
                        have hr1 := (Finset.mem_Icc.mp hrI).1
                        nlinarith only [hNv, hr1]
                      have hNvr_le : N * v * r ≤ N * N * N :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left N (by omega)) ((Finset.mem_Icc.mp hrI).2.trans hWN)
                      have hOff1 := hRough1 (N * v * r) hNvr2 (hvEv.mul_right r) hNvr_le M1 hM1_ge hM1_le
                      have hOff2 := hRough1 (N * v * r) hNvr2 (hvEv.mul_right r) hNvr_le M2 hM2_ge hM2_le
                      have hb1 := rough_moebius_div_totient_mul_primePow_le hz (by omega) (hM1_le.trans h2WN) hlog hpp hr_rough hEr_nn hOff1
                      have hb2 := rough_moebius_div_totient_mul_primePow_le hz (by omega) (hM2_le.trans h2WN) hlog hpp hr_rough hEr_nn hOff2
                      have hlog1 : Real.log (M1 : ℝ) ≤ Real.log ((2 * W : ℕ) : ℝ) :=
                        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hM1_le)
                      have hlog2 : Real.log (M2 : ℝ) ≤ Real.log ((2 * W : ℕ) : ℝ) :=
                        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hM2_le)
                      have hIoc_split : (∑ m ∈ (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                            (μ m : ℝ) / (((m * r).totient : ℕ) : ℝ)) =
                          (∑ m ∈ (Finset.Icc 1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                            (μ m : ℝ) / (((m * r).totient : ℕ) : ℝ)) -
                          (∑ m ∈ (Finset.Icc 1 M1).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                            (μ m : ℝ) / (((m * r).totient : ℕ) : ℝ)) := by
                        have hU : Finset.Icc 1 M2 = Finset.Icc 1 M1 ∪ Finset.Ioc M1 M2 := by
                          ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
                        have hD : Disjoint (Finset.Icc 1 M1) (Finset.Ioc M1 M2) :=
                          Finset.disjoint_left.mpr fun m h1 h2 => by
                            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
                        have hfU : (Finset.Icc 1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m) =
                            (Finset.Icc 1 M1).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m) ∪
                            (Finset.Ioc M1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m) := by
                          rw [hU, Finset.filter_union]
                        rw [hfU, Finset.sum_union (Finset.disjoint_filter_filter hD)]; ring
                      rw [hIoc_split]
                      have h1' : (1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log (M1 : ℝ)) / (z : ℝ)) ≤
                          (1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) :=
                        mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg z))) (by positivity)
                      have h2' : (1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log (M2 : ℝ)) / (z : ℝ)) ≤
                          (1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) :=
                        mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg z))) (by positivity)
                      have hb1' : |∑ m ∈ (Finset.Icc 1 M1).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                          (μ m : ℝ) / (((m * r).totient : ℕ) : ℝ)| ≤
                          (1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) := hb1.trans h1'
                      have hb2' : |∑ m ∈ (Finset.Icc 1 M2).filter (fun m => m.Coprime (N * v) ∧ isRoughZ z m),
                          (μ m : ℝ) / (((m * r).totient : ℕ) : ℝ)| ≤
                          (1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ)) := hb2.trans h2'
                      exact (abs_sub _ _).trans ((add_le_add hb2' hb1').trans_eq (by ring))
                    · rw [Finset.Ioc_eq_empty hlt, Finset.filter_empty, Finset.sum_empty, abs_zero]; positivity
                  calc ArithmeticFunction.vonMangoldt r * |∑ m ∈ _, _|
                      ≤ L * ((1 / (r.totient : ℝ)) * (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))) :=
                        mul_le_mul hLr_le hm_bd (abs_nonneg _) hL_nn
                    _ = _ := by ring
            _ = (L * (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))) *
                  ∑ r ∈ R_set.filter (fun r => v.Coprime r ∧ 1 ≤ hi / r), (1 : ℝ) / (r.totient : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ (L * (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))) * (3 * (1 + Real.log (W : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)).trans
                  (sum_rough_inv_totient_le hz (by omega) hWN hlog)
                have hrR := (Finset.mem_filter.mp hr).1
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hrR).1, (Finset.mem_filter.mp hrR).2.2⟩
            _ = _ := by ring
        calc _ ≤ Real.exp (2 * S_P1) * ((3 * L * (1 + Real.log (W : ℝ))) *
              (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))) :=
              mul_le_mul hEapp hr_sum (abs_nonneg _) (Real.exp_nonneg _)
          _ = _ := by ring
    _ = (V_all.card : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
          (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
          (2 * E_r + 6 * (1 + Real.log ((2 * W : ℕ) : ℝ)) / (z : ℝ))) := by
        have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
        have hlog2W : 0 ≤ Real.log ((2 * W : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * W))
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
    _ = _ := by ring

end

end KcOmegaTargetModmV2.TypeISbotPrincipalZ
