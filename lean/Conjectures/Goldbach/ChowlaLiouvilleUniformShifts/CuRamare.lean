import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
open Finset ArithmeticFunction ChowlaLiouvilleTop
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU

/- Adapted from ChowlaTypicalLiouvilleCancellation, the square-divisor count
   and the Ramare Cauchy-Schwarz bound. We keep the signed energy and use
   its negative frequencies for the positive differences m * n - h. -/

/-- For prime `p` coprime to `h` with `p^2 ≤ M`, the number of pairs `(m, n) ∈ Ioc M (2*M) × Ioc N (2*N)`
with `p^2 ∣ m * n - h` (and `h < m * n`) is at most `2 * M * N / p^2`. -/
lemma card_psq_dvd_shift_le {h M N p : ℕ} (hp : p.Prime) (hph : p.Coprime h)
    (hp2M : p ^ 2 ≤ M) :
    (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
      (fun mn => h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h)).card : ℝ) ≤
      2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hper_n : ∀ n ∈ Ioc N (2 * N),
      ((Ioc M (2 * M)).filter (fun m => h < m * n ∧ p ^ 2 ∣ m * n - h)).card ≤
        M / p ^ 2 + 1 := by
    intro n _
    set S := (Ioc M (2 * M)).filter (fun m => h < m * n ∧ p ^ 2 ∣ m * n - h)
    by_cases hne : S.Nonempty
    · let m₀ := S.min' hne
      have hm₀ : m₀ ∈ S := Finset.min'_mem S hne
      have hm₀_I := mem_Ioc.mp (mem_filter.mp hm₀).1
      have hm₀_lt := (mem_filter.mp hm₀).2.1
      have hm₀_dvd := (mem_filter.mp hm₀).2.2
      have hnp : ¬ p ∣ n := by
        intro hpn
        have hp_diff : p ∣ m₀ * n - h := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hm₀_dvd
        have hp_mn : p ∣ m₀ * n := dvd_mul_of_dvd_right hpn m₀
        have hp_h : p ∣ h := by
          have : h = m₀ * n - (m₀ * n - h) := by omega
          rw [this]; exact Nat.dvd_sub hp_mn hp_diff
        exact hp.not_dvd_one (hph.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_h)
      have hcop_p2 : (p ^ 2).Coprime n := (hp.coprime_iff_not_dvd.mpr hnp).pow_left 2
      have hmaps : ∀ m ∈ S, (m - m₀) / p ^ 2 ∈ range (M / p ^ 2 + 1) := fun m hm => by
        have hm_I := mem_Ioc.mp (mem_filter.mp hm).1
        have hle : m₀ ≤ m := Finset.min'_le S m hm
        have hdiff_le : m - m₀ ≤ M := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdiff_le))
      have hinj : Set.InjOn (fun m => (m - m₀) / p ^ 2) (S : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ hq
        have h1_ge : m₀ ≤ m₁ := Finset.min'_le S m₁ hm₁
        have h2_ge : m₀ ≤ m₂ := Finset.min'_le S m₂ hm₂
        have hdvd_diff : ∀ m ∈ S, p ^ 2 ∣ (m - m₀) := fun m hm => by
          have hge : m₀ ≤ m := Finset.min'_le S m hm
          have hlt := (mem_filter.mp hm).2.1
          have hd := (mem_filter.mp hm).2.2
          have hsub : (m - m₀) * n = (m * n - h) - (m₀ * n - h) := by
            rw [Nat.sub_mul]
            omega
          have hdvd_mul : p ^ 2 ∣ (m - m₀) * n := by
            rw [hsub]; exact Nat.dvd_sub hd hm₀_dvd
          exact hcop_p2.dvd_of_dvd_mul_right hdvd_mul
        have h1_mul := Nat.div_mul_cancel (hdvd_diff m₁ hm₁)
        have h2_mul := Nat.div_mul_cancel (hdvd_diff m₂ hm₂)
        dsimp only at hq
        have heq_sub : m₁ - m₀ = m₂ - m₀ := by rw [← h1_mul, ← h2_mul, hq]
        omega
      calc S.card ≤ (range (M / p ^ 2 + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = M / p ^ 2 + 1 := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  have hfib : ((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
        (fun mn => h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h)).card =
      ∑ n ∈ Ioc N (2 * N),
        ((Ioc M (2 * M)).filter (fun m => h < m * n ∧ p ^ 2 ∣ m * n - h)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.card_filter]
  have hcard_le : ((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
        (fun mn => h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h)).card ≤
      N * (M / p ^ 2 + 1) := by
    rw [hfib]
    calc ∑ n ∈ Ioc N (2 * N),
            ((Ioc M (2 * M)).filter (fun m => h < m * n ∧ p ^ 2 ∣ m * n - h)).card
        ≤ ∑ _n ∈ Ioc N (2 * N), (M / p ^ 2 + 1) := sum_le_sum hper_n
      _ = (Ioc N (2 * N)).card * (M / p ^ 2 + 1) := by simp
      _ = N * (M / p ^ 2 + 1) := by rw [Nat.card_Ioc]; congr 1; omega
  have h2div : ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) / ((p : ℝ) ^ 2) := by
    have h1 : 1 ≤ M / p ^ 2 := Nat.div_pos hp2M hp2_pos
    have h2 : M / p ^ 2 + 1 ≤ 2 * (M / p ^ 2) := by omega
    have h3 : ((M / p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((p : ℝ) ^ 2) := by
      have hp2R : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hp2_pos
      rw [le_div_iff₀ hp2R]
      exact_mod_cast Nat.div_mul_le_self M (p ^ 2)
    have h2R : ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * ((M / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
    calc ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * ((M / p ^ 2 : ℕ) : ℝ) := h2R
      _ ≤ 2 * ((M : ℝ) / ((p : ℝ) ^ 2)) := by linarith
      _ = 2 * (M : ℝ) / ((p : ℝ) ^ 2) := by ring
  calc (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
          (fun mn => h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h)).card : ℝ)
      ≤ ((N * (M / p ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (N : ℝ) * ((M / p ^ 2 + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) * (2 * (M : ℝ) / ((p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2div (Nat.cast_nonneg N)
    _ = 2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by push_cast; ring

set_option maxHeartbeats 800000 in
/-- Bridge from a bilinear dyadic box `Ioc M (2 * M) × Ioc N (2 * N)` with a factorizable
Ramare-active target weight `F` to `ramareEnergy` + `p^2`-excision error. -/
lemma ramare_cs_energy_bound {k X h M N K_j : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ X)
    {Cβ pMin E_bd : ℝ} (hCβ : 0 ≤ Cβ) (hpMin : 4 ≤ pMin) (hEbd : 0 ≤ E_bd)
    (hV_pos : ∀ i : Fin k, 0 < P.V i)
    (hpool : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime h ∧ pMin ≤ (p : ℝ) ∧ p ^ 2 ≤ M)
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ K_j)
    (α β F F_q : ℕ → ℂ)
    (hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ 1)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → m * n < X)
    (hF0 : F 0 = 0)
    (hF_bd : ∀ v, ‖F v‖ ≤ 1) (hFq_bd : ∀ q, ‖F_q q‖ ≤ 1)
    (hF_supp : ∀ v, F v ≠ 0 →
      ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card)
    (hF_fac : ∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F (a * q) = F_q q)
    (henergy : ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ),
      ‖ChowlaMinor.ramareEnergy P h M N α β j‖ ≤ E_bd * (2 : ℝ) ^ j) :
    let V : ℝ := ∏ i : Fin k, P.V i
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n - h)‖ ≤
      3 * ((K_j + 2 : ℕ) : ℝ) * V * Real.sqrt ((X : ℝ) * E_bd) +
      8 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by
  intro V
  have hVpos : 0 < V := Finset.prod_pos fun i _ => hV_pos i
  let ω : Fin k → ℕ → ℕ := fun i n => ((P.pool i).filter (fun p => p ∣ n)).card
  let w : ℕ → ℝ := fun q => ((∏ i : Fin k, (1 + ω i q) : ℕ) : ℝ)
  have hw_ge1 : ∀ q, 1 ≤ w q := fun q => by
    dsimp [w]; exact_mod_cast Finset.one_le_prod fun i _ => Nat.le_add_right 1 _
  -- Expand the positive difference into weighted divisors from the prime pools.
  let mainSum : ℂ :=
    ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
      ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ m * n - h),
        if h < m * n then α m * β n * (((1 / w ((m * n - h) / a) : ℝ) : ℂ) * F_q ((m * n - h) / a)) else 0
  have hexcise :
      ‖(∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n - h)) - mainSum‖ ≤
        8 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by
    have hdiff_eq :
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n - h)) - mainSum =
        ∑ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          α mn.1 * β mn.2 *
            (F (mn.1 * mn.2 - h) -
              ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ mn.1 * mn.2 - h),
                if h < mn.1 * mn.2 then
                  (((1 / w ((mn.1 * mn.2 - h) / a) : ℝ) : ℂ) * F_q ((mn.1 * mn.2 - h) / a))
                else 0) := by
      dsimp only [mainSum]
      rw [← Finset.sum_sub_distrib, Finset.sum_product]
      refine sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hdiff_eq]
    -- Each nonzero term has h < mn.1 * mn.2 and ∃ i, ∃ p ∈ P.pool i, p^2 ∣ mn.1 * mn.2 - h
    have hpt : ∀ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
        ‖α mn.1 * β mn.2 *
          (F (mn.1 * mn.2 - h) -
            ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ mn.1 * mn.2 - h),
              if h < mn.1 * mn.2 then
                (((1 / w ((mn.1 * mn.2 - h) / a) : ℝ) : ℂ) * F_q ((mn.1 * mn.2 - h) / a))
              else 0)‖ ≤
          if h < mn.1 * mn.2 ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ mn.1 * mn.2 - h then
            2 * Cβ
          else 0 := by
      intro mn hmn
      rcases mem_product.mp hmn with ⟨hm, hn⟩
      by_cases hlt : h < mn.1 * mn.2
      · set v := mn.1 * mn.2 - h
        have hv1 : 1 ≤ v := by omega
        by_cases hsq : ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ v
        · rw [ite_eq_left ⟨hlt, hsq⟩]
          rw [norm_mul, norm_mul]
          have hsum_le1 :
              ‖∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                if h < mn.1 * mn.2 then (((1 / w (v / a) : ℝ) : ℂ) * F_q (v / a)) else 0‖ ≤ 1 := by
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), (1 : ℝ) / w (v / a) := by
                  refine sum_le_sum fun a _ => ?_
                  have hw_nn : 0 ≤ (1 : ℝ) / w (v / a) := one_div_nonneg.mpr (by linarith [hw_ge1 (v / a)])
                  rw [ite_eq_left hlt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
                  exact (mul_le_mul_of_nonneg_left (hFq_bd _) hw_nn).trans_eq (mul_one _)
              _ ≤ 1 := ramare_weight_sum_le_one P hv1
          have hdiff_le2 :
              ‖F v - ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                if h < mn.1 * mn.2 then (((1 / w (v / a) : ℝ) : ℂ) * F_q (v / a)) else 0‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hF_bd v, hsum_le1])
          have hα1 := hα_bd mn.1 hm
          have hβ1 := hβ_bd mn.2 hn
          calc ‖α mn.1‖ * ‖β mn.2‖ * ‖_‖ ≤ (1 * Cβ) * 2 :=
                mul_le_mul (mul_le_mul hα1 hβ1 (norm_nonneg _) zero_le_one) hdiff_le2 (norm_nonneg _) (mul_nonneg zero_le_one hCβ)
            _ = 2 * Cβ := by ring
        · rw [ite_eq_right (fun hc => hsq hc.2)]
          push Not at hsq
          have hzero : F v -
              ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                (if h < mn.1 * mn.2 then (((1 / w (v / a) : ℝ) : ℂ) * F_q (v / a)) else 0) = 0 := by
            have ha_cop : ∀ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), a.Coprime (v / a) := by
              intro a ha
              rcases mem_filter.mp ha with ⟨haP, hav⟩
              rcases mem_image.mp haP with ⟨tup, htup, rfl⟩
              have hmem := Fintype.mem_piFinset.mp htup
              refine Nat.Coprime.prod_left fun i _ => ?_
              have hpr := P.prime_mem i (tup i) (hmem i)
              refine hpr.coprime_iff_not_dvd.mpr fun hdv_q => ?_
              have hmul : (∏ j : Fin k, tup j) * (v / ∏ j : Fin k, tup j) = v := Nat.mul_div_cancel' hav
              have hp2 : (tup i) ^ 2 ∣ v := by
                rw [← hmul, sq]
                exact mul_dvd_mul (Finset.dvd_prod_of_mem tup (mem_univ i)) hdv_q
              exact hsq i (tup i) (hmem i) hp2
            have hFq_eq : ∀ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), F_q (v / a) = F v := by
              intro a ha
              rcases mem_filter.mp ha with ⟨haP, hav⟩
              have hq1 : 1 ≤ v / a := Nat.div_pos (Nat.le_of_dvd hv1 hav)
                (by rcases mem_image.mp haP with ⟨tup, htup, rfl⟩; exact Finset.one_le_prod fun i _ => (P.prime_mem i _ (Fintype.mem_piFinset.mp htup i)).one_le)
              have h := hF_fac a haP (v / a) hq1 (ha_cop a ha)
              rw [Nat.mul_div_cancel' hav] at h
              exact h.symm
            have hram := ChowlaBoxRamare.ramare_active_indicator P.pool P.prime_mem P.disjoint_pools v hv1 hsq
            dsimp only at hram
            have hramC : (if ∀ i : Fin k, 1 ≤ ω i v then (1 : ℂ) else 0) =
                ∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v), ((1 / w (v / a) : ℝ) : ℂ) := by
              have h1 := congrArg (fun x : ℝ => (x : ℂ)) hram
              simpa [ChowlaMinor.prodSet, ω, w, apply_ite Complex.ofReal] using h1
            have hrhs_eq :
                (∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ v),
                  if h < mn.1 * mn.2 then (((1 / w (v / a) : ℝ) : ℂ) * F_q (v / a)) else 0) =
                (if ∀ i : Fin k, 1 ≤ ω i v then (1 : ℂ) else 0) * F v := by
              rw [hramC, Finset.sum_mul]
              refine sum_congr rfl fun a ha => ?_
              rw [ite_eq_left hlt, hFq_eq a ha]
            rw [hrhs_eq]
            by_cases hFv : F v = 0
            · simp [hFv]
            · rw [ite_eq_left (hF_supp v hFv), one_mul, sub_self]
          rw [hzero, mul_zero, norm_zero]
      · simp [hlt, Nat.sub_eq_zero_of_le (not_lt.mp hlt), hF0]
    refine (norm_sum_le _ _).trans ((sum_le_sum hpt).trans ?_)
    have hunion_le :
        (∑ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          if h < mn.1 * mn.2 ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ mn.1 * mn.2 - h then 2 * Cβ else 0) ≤
        (2 * Cβ) * ∑ i : Fin k, ∑ p ∈ P.pool i,
          (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter (fun mn => h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h)).card : ℝ) := by
      have h1 : ∀ mn ∈ Ioc M (2 * M) ×ˢ Ioc N (2 * N),
          (if h < mn.1 * mn.2 ∧ ∃ i : Fin k, ∃ p ∈ P.pool i, p ^ 2 ∣ mn.1 * mn.2 - h then 2 * Cβ else 0) ≤
          (2 * Cβ) * ∑ i : Fin k, ∑ p ∈ P.pool i,
            if h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h then (1 : ℝ) else 0 := by
        intro mn _
        split_ifs with hc
        · rcases hc with ⟨hlt, i0, p0, hp0, hd0⟩
          have hge1 : (1 : ℝ) ≤ ∑ i : Fin k, ∑ p ∈ P.pool i,
              if h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h then (1 : ℝ) else 0 := by
            have hinner : (1 : ℝ) ≤ ∑ p ∈ P.pool i0,
                if h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h then (1 : ℝ) else 0 := by
              have hs := Finset.single_le_sum
                (f := fun p => if h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hp0
              rwa [ite_eq_left ⟨hlt, hd0⟩] at hs
            have houter := Finset.single_le_sum
              (f := fun i => ∑ p ∈ P.pool i, if h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h then (1 : ℝ) else 0)
              (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (mem_univ i0)
            linarith
          nlinarith
        · exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      refine (sum_le_sum h1).trans_eq ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.sum_boole, Finset.card_filter]
    refine hunion_le.trans ?_
    have hper_i : ∀ i : Fin k,
        ∑ p ∈ P.pool i,
          (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter (fun mn => h < mn.1 * mn.2 ∧ p ^ 2 ∣ mn.1 * mn.2 - h)).card : ℝ) ≤
        4 * ((M * N : ℕ) : ℝ) / pMin := fun i => by
      calc ∑ p ∈ P.pool i, _
          ≤ ∑ p ∈ P.pool i, (2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2)) :=
            sum_le_sum fun p hp => card_psq_dvd_shift_le (P.prime_mem i p hp) (hpool i p hp).1 (hpool i p hp).2.2
        _ = (2 * ((M * N : ℕ) : ℝ)) * ∑ p ∈ P.pool i, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun p _ => by ring
        _ ≤ (2 * ((M * N : ℕ) : ℝ)) * (2 / pMin) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le (P.pool i) hpMin fun p hp => (hpool i p hp).2.1) (by positivity)
        _ = 4 * ((M * N : ℕ) : ℝ) / pMin := by ring
    calc (2 * Cβ) * ∑ i : Fin k, ∑ p ∈ P.pool i, _
        ≤ (2 * Cβ) * ∑ _i : Fin k, (4 * ((M * N : ℕ) : ℝ) / pMin) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hper_i i) (by linarith)
      _ = 8 * (k : ℝ) * Cβ * ((M * N : ℕ) : ℝ) / pMin := by simp; ring
  -- Step 2: Dyadic j-split of mainSum via GoldbachVaughan.qnj + Cauchy-Schwarz in q
  let Sj : ℤ → ℂ := fun j =>
    ∑ a ∈ ChowlaMinor.prodSet P, (GoldbachVaughan.jv j a : ℂ) *
      ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        if h < m * n ∧ a ∣ m * n - h then
          α m * β n * (((1 / w ((m * n - h) / a) : ℝ) : ℂ) * F_q ((m * n - h) / a))
        else 0
  have hmain_eq : mainSum = ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), Sj j := by
    dsimp only [mainSum, Sj]
    have h1 : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N),
        (∑ a ∈ (ChowlaMinor.prodSet P).filter (fun a => a ∣ m * n - h),
          if h < m * n then α m * β n * (((1 / w ((m * n - h) / a) : ℝ) : ℂ) * F_q ((m * n - h) / a)) else 0) =
        ∑ a ∈ ChowlaMinor.prodSet P,
          (∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), (GoldbachVaughan.jv j a : ℂ)) *
            (if h < m * n ∧ a ∣ m * n - h then
              α m * β n * (((1 / w ((m * n - h) / a) : ℝ) : ℂ) * F_q ((m * n - h) / a))
            else 0) := fun m _ n _ => by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := by
        rcases mem_image.mp ha with ⟨tup, htup, rfl⟩
        exact Finset.one_le_prod fun i _ => (P.prime_mem i _ (Fintype.mem_piFinset.mp htup i)).one_le
      have hqnj : ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), (GoldbachVaughan.jv j a : ℂ) = 1 := by
        exact_mod_cast GoldbachVaughan.qnj ha1 (ha_lt a ha)
      rw [hqnj, one_mul]
      by_cases h1 : a ∣ m * n - h <;> by_cases h2 : h < m * n <;> simp [h1, h2]
    rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => h1 m hm n hn]
    have hsw : ∀ (G : ℕ → ℕ → ℕ → ℤ → ℂ),
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ a ∈ ChowlaMinor.prodSet P, ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), G m n a j) =
        ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ∑ a ∈ ChowlaMinor.prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), G m n a j := by
      intro G
      have w1 : ∀ m n, (∑ a ∈ ChowlaMinor.prodSet P, ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), G m n a j) =
          ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ∑ a ∈ ChowlaMinor.prodSet P, G m n a j := fun _ _ => Finset.sum_comm
      simp_rw [w1]
      rw [sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    rw [hsw]
    refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum]
  -- Bound the contribution from each dyadic scale.
  have hSj_le : ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ‖Sj j‖ ≤ 3 * V * Real.sqrt ((X : ℝ) * E_bd) := by
    intro j hj
    set Y : ℝ := (2 : ℝ) ^ j
    have hY : 0 < Y := by dsimp [Y]; positivity
    by_cases hYX : (X : ℝ) < Y
    · have h0 : Sj j = 0 := by
        dsimp only [Sj]
        refine sum_eq_zero fun a _ => ?_
        by_cases hjv : GoldbachVaughan.jv j a = 0
        · simp [hjv]
        · have hav := GoldbachVaughan.q0v hjv
          have hha : X < a := by exact_mod_cast hYX.trans hav.2.1
          have hinner : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
              if h < m * n ∧ a ∣ m * n - h then
                α m * β n * (((1 / w ((m * n - h) / a) : ℝ) : ℂ) * F_q ((m * n - h) / a))
              else 0) = 0 := by
            refine sum_eq_zero fun m hm => sum_eq_zero fun n hn => ?_
            by_cases hβ0 : β n = 0
            · simp [hβ0]
            have hmn := hmn_lt m hm n hn hβ0
            refine ite_eq_right ?_
            rintro ⟨hlt, hdvd⟩
            have hle := Nat.le_of_dvd (by omega : 0 < m * n - h) hdvd
            omega
          rw [hinner, mul_zero]
      rw [h0, norm_zero]; positivity
    · push Not at hYX
      set Qtop : ℕ := ⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1
      let Zq : ℤ → ℂ := fun q =>
        ∑ a ∈ ChowlaMinor.prodSet P, (GoldbachVaughan.jv j a : ℂ) *
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            if (h : ℤ) - (m * n : ℤ) = (a : ℤ) * q then α m * β n else 0
      -- For m * n > h, the positive natural quotient contributes at -q in Zq.
      have hSj_fib : Sj j =
          ∑ q ∈ Icc 1 Qtop, (((1 / w q : ℝ) : ℂ) * F_q q) * Zq (-(q : ℤ)) := by
        dsimp only [Sj, Zq]
        symm
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun m hm => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun n hn => ?_
        by_cases hjv : GoldbachVaughan.jv j a = 0
        · simp [hjv]
        · have hav := GoldbachVaughan.q0v hjv
          by_cases hc : h < m * n ∧ a ∣ m * n - h
          · rcases hc with ⟨hlt, hdvd⟩
            set q0 : ℕ := (m * n - h) / a
            have hq0_eq : (h : ℤ) - (m * n : ℤ) = (a : ℤ) * -(q0 : ℤ) := by
              have hmul : a * q0 = m * n - h := Nat.mul_div_cancel' hdvd
              zify [hlt.le] at hmul ⊢; linarith
            have hq0_mem : q0 ∈ Icc 1 Qtop := by
              refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hav.1, ?_⟩
              have hq0_le : (q0 : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / Y := by
                rw [le_div_iff₀ hY]
                have h1 : (q0 : ℝ) * Y ≤ (q0 : ℝ) * (a : ℝ) :=
                  mul_le_mul_of_nonneg_left hav.2.1.le (Nat.cast_nonneg _)
                have h2 : (q0 : ℝ) * (a : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) := by
                  have hmn := Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2
                  have hprod : a * q0 ≤ 4 * M * N + h := by
                    rw [show a * q0 = m * n - h from Nat.mul_div_cancel' hdvd]
                    exact (Nat.sub_le _ _).trans (hmn.trans (by nlinarith))
                  rw [mul_comm]; exact_mod_cast hprod
                exact h1.trans h2
              have htop : ((4 * M * N + h : ℕ) : ℝ) / Y < (Qtop : ℝ) := by
                dsimp [Qtop]; push_cast; exact Nat.lt_floor_add_one _
              exact_mod_cast (hq0_le.trans_lt htop).le
            rw [ite_eq_left ⟨hlt, hdvd⟩]
            rw [Finset.sum_eq_single q0]
            · rw [ite_eq_left hq0_eq]; ring
            · intro q _ hne
              have hne_eq : ¬ ((h : ℤ) - (m * n : ℤ) = (a : ℤ) * -(q : ℤ)) := fun heq => by
                have : -(q : ℤ) = -(q0 : ℤ) := mul_left_cancel₀ (by have := hav.1; omega : (a : ℤ) ≠ 0) (heq.symm.trans hq0_eq)
                exact hne (by omega)
              rw [ite_eq_right hne_eq]; ring
            · intro hnm; exact absurd hq0_mem hnm
          · rw [ite_eq_right hc, mul_zero]
            refine sum_eq_zero fun q hq => ?_
            have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
            have hne_eq : ¬ ((h : ℤ) - (m * n : ℤ) = (a : ℤ) * -(q : ℤ)) := fun heq => by
              apply hc
              have hpos_aq : (0 : ℤ) < (a : ℤ) * (q : ℤ) :=
                mul_pos (by exact_mod_cast hav.1) (by exact_mod_cast hq1)
              rw [mul_neg] at heq
              have hlt : h < m * n := by omega
              have hdvd : a ∣ m * n - h := ⟨q, by omega⟩
              exact ⟨hlt, hdvd⟩
            rw [ite_eq_right hne_eq]; ring
      have hCS : ‖Sj j‖ ^ 2 ≤ (Qtop : ℝ) * ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
        have htri : ‖Sj j‖ ≤ ∑ q ∈ Icc 1 Qtop, (1 : ℝ) * ‖Zq (-(q : ℤ))‖ := by
          rw [hSj_fib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith [hw_ge1 q]))]
          have h1 : 1 / w q ≤ 1 := div_le_one_of_le₀ (hw_ge1 q) (by linarith [hw_ge1 q])
          have h2 : (1 / w q) * ‖F_q q‖ ≤ 1 := (mul_le_mul h1 (hFq_bd q) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          nlinarith [norm_nonneg (Zq (-(q : ℤ)))]
        have hsq1 : ‖Sj j‖ ^ 2 ≤ (∑ q ∈ Icc 1 Qtop, (1 : ℝ) * ‖Zq (-(q : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 Qtop) (fun _ => (1 : ℝ)) (fun q => ‖Zq (-(q : ℤ))‖)
        have hcard : ∑ _q ∈ Icc 1 Qtop, (1 : ℝ) ^ 2 = (Qtop : ℝ) := by simp [Nat.card_Icc]
        rw [hcard] at hcs
        have hsub : ∑ q ∈ Icc 1 Qtop, ‖Zq (-(q : ℤ))‖ ^ 2 ≤ ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
          have hinj : Set.InjOn (fun q : ℕ => -(q : ℤ)) (Icc 1 Qtop : Set ℕ) := fun x _ y _ h => by dsimp only at h; omega
          have hmaps : (Icc 1 Qtop).image (fun q : ℕ => -(q : ℤ)) ⊆ Icc (-(Qtop : ℤ)) (Qtop : ℤ) := by
            intro z hz
            rcases mem_image.mp hz with ⟨q, hq, rfl⟩
            rcases mem_Icc.mp hq with ⟨h1, h2⟩
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_image (f := fun z : ℤ => ‖Zq z‖ ^ 2) (fun x hx y hy h => hinj hx hy h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => sq_nonneg _
        exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg Qtop)))
      have henergy_eq : ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (‖Zq q‖ ^ 2 : ℂ) =
          ((V ^ 2 : ℝ) : ℂ) * ChowlaMinor.ramareEnergy P h M N α β j := by
        unfold ChowlaMinor.ramareEnergy
        have hV2 : ((V ^ 2 : ℝ) : ℂ) * (((V ^ (-2 : ℝ) : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_natCast V 2, ← Real.rpow_add hVpos]
          norm_num
        rw [← mul_assoc, hV2, one_mul]
        have hnorm_sq : ∀ q : ℤ, (‖Zq q‖ ^ 2 : ℂ) = Zq q * star (Zq q) := fun q => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        simp_rw [hnorm_sq]
        dsimp only [Zq]
        simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        -- Swap q inside a, b
        have hsw : ∀ (G : ℤ → ℕ → ℕ → ℂ),
            (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ a ∈ ChowlaMinor.prodSet P, ∑ b ∈ ChowlaMinor.prodSet P, G q a b) =
            ∑ a ∈ ChowlaMinor.prodSet P, ∑ b ∈ ChowlaMinor.prodSet P, ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), G q a b := by
          intro G; rw [Finset.sum_comm]; refine sum_congr rfl fun a _ => Finset.sum_comm
        rw [hsw]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        refine sum_congr rfl fun q _ => ?_
        simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
        have hja : star (GoldbachVaughan.jv j b : ℂ) = (GoldbachVaughan.jv j b : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        by_cases h1 : (h : ℤ) - (m * n : ℤ) = (a : ℤ) * q <;>
          by_cases h2 : (h : ℤ) - (r * s : ℤ) = (b : ℤ) * q <;>
          simp [h1, h2, hja]
        ring
      have hZq_le : ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 ≤ V ^ 2 * (E_bd * Y) := by
        have hre : (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (‖Zq q‖ ^ 2 : ℂ)).re =
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ‖Zq q‖ ^ 2 := by
          rw [Complex.re_sum]
          exact sum_congr rfl fun q _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← hre, henergy_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (henergy j hj)) (sq_nonneg V)
      -- The signed energy retains its original cutoff. The scale X controls both summands.
      have hQtop_le : (Qtop : ℝ) ≤ 6 * (X : ℝ) / Y := by
        have hfl : (⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / Y :=
          Nat.floor_le (by positivity)
        have h5X : ((4 * M * N + h : ℕ) : ℝ) ≤ 5 * (X : ℝ) := by
          have : 4 * M * N + h ≤ 5 * X := by nlinarith
          exact_mod_cast this
        have h1 : (1 : ℝ) ≤ (X : ℝ) / Y := (one_le_div hY).mpr hYX
        dsimp only [Qtop]; rw [Nat.cast_add, Nat.cast_one]
        have hdiv : ((4 * M * N + h : ℕ) : ℝ) / Y ≤ 5 * (X : ℝ) / Y :=
          div_le_div_of_nonneg_right h5X hY.le
        have : 5 * (X : ℝ) / Y + (X : ℝ) / Y = 6 * (X : ℝ) / Y := by ring
        linarith
      have hsq_fin : ‖Sj j‖ ^ 2 ≤ (3 * V * Real.sqrt ((X : ℝ) * E_bd)) ^ 2 := by
        calc ‖Sj j‖ ^ 2 ≤ (Qtop : ℝ) * (V ^ 2 * (E_bd * Y)) :=
              hCS.trans (mul_le_mul_of_nonneg_left hZq_le (Nat.cast_nonneg Qtop))
          _ ≤ (6 * (X : ℝ) / Y) * (V ^ 2 * (E_bd * Y)) :=
              mul_le_mul_of_nonneg_right hQtop_le (by positivity)
          _ = 6 * V ^ 2 * ((X : ℝ) * E_bd) := by field_simp [hY.ne']
          _ ≤ 9 * V ^ 2 * ((X : ℝ) * E_bd) := by
              have : 0 ≤ V ^ 2 * ((X : ℝ) * E_bd) := by positivity
              nlinarith
          _ = (3 * V * Real.sqrt ((X : ℝ) * E_bd)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_fin
  have hmain_le : ‖mainSum‖ ≤ 3 * ((K_j + 2 : ℕ) : ℝ) * V * Real.sqrt ((X : ℝ) * E_bd) := by
    rw [hmain_eq]
    calc ‖∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), Sj j‖
        ≤ ∑ j ∈ Icc (-1 : ℤ) (K_j : ℤ), ‖Sj j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Icc (-1 : ℤ) (K_j : ℤ), (3 * V * Real.sqrt ((X : ℝ) * E_bd)) := sum_le_sum hSj_le
      _ = ((Icc (-1 : ℤ) (K_j : ℤ)).card : ℝ) * (3 * V * Real.sqrt ((X : ℝ) * E_bd)) := by simp
      _ = 3 * ((K_j + 2 : ℕ) : ℝ) * V * Real.sqrt ((X : ℝ) * E_bd) := by
          rw [Int.card_Icc]; have : ((K_j : ℤ) + 1 - (-1 : ℤ)).toNat = K_j + 2 := by omega
          rw [this]; ring
  have htri : ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n - h)‖ ≤
      ‖(∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n - h)) - mainSum‖ + ‖mainSum‖ := by
    have := norm_add_le ((∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F (m * n - h)) - mainSum) mainSum
    rwa [sub_add_cancel] at this
  linarith

end CU
end
