import Conjectures.Goldbach.PcSphericalMeanSquare.LowDigitModel

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open PCMom PCFourier PCDist
open scoped Classical

namespace PCSphere

theorem totient_sq_inv_le {s : ℕ} (hs : 1 ≤ s) :
    1 / ((s.totient : ℝ) ^ 2) ≤ (8000000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have htot_pos : (0 : ℝ) < (s.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs
  have hsp2_pos : (0 : ℝ) < (s : ℝ) + 2 := by positivity
  let r1 : ℝ := Real.sqrt ((s : ℝ) + 2)
  let r2 : ℝ := Real.sqrt r1
  let t : ℝ := Real.sqrt r2
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr hsp2_pos
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr hr1_pos
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hr2_pos
  have ht2 : t ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  have hr2_sq : r2 ^ 2 = r1 := Real.sq_sqrt hr1_pos.le
  have hr1_sq : r1 ^ 2 = (s : ℝ) + 2 := Real.sq_sqrt hsp2_pos.le
  have ht8 : t ^ 8 = (s : ℝ) + 2 := by
    calc
      t ^ 8 = ((t ^ 2) ^ 2) ^ 2 := by ring
      _ = (s : ℝ) + 2 := by rw [ht2, hr2_sq, hr1_sq]
  have hlog_eq : Real.log ((s : ℝ) + 2) = 8 * Real.log t := by
    rw [← ht8, Real.log_pow]
    norm_num
  have hlog_le : Real.log ((s : ℝ) + 2) ≤ 8 * t := by
    rw [hlog_eq]
    have h1 := Real.log_le_sub_one_of_pos ht_pos
    linarith
  have hlog_nn : 0 ≤ Real.log ((s : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hdiv_tot : (s : ℝ) / (s.totient : ℝ) ≤ 30 * (Real.log ((s : ℝ) + 2)) ^ 2 :=
    div_totient_le hs
  have hdiv_sq : ((s : ℝ) / (s.totient : ℝ)) ^ 2 ≤ 900 * (8 * t) ^ 4 := by
    have h1 : (Real.log ((s : ℝ) + 2)) ^ 2 ≤ (8 * t) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have h2 : (s : ℝ) / (s.totient : ℝ) ≤ 30 * (8 * t) ^ 2 :=
      hdiv_tot.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    calc
      ((s : ℝ) / (s.totient : ℝ)) ^ 2 ≤ (30 * (8 * t) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      _ = 900 * (8 * t) ^ 4 := by ring
  have ht4_le : t ^ 4 ≤ 2 * Real.sqrt (s : ℝ) := by
    have hsq_le : (t ^ 4) ^ 2 ≤ (2 * Real.sqrt (s : ℝ)) ^ 2 := by
      have hlhs : (t ^ 4) ^ 2 = (s : ℝ) + 2 := by
        calc
          (t ^ 4) ^ 2 = t ^ 8 := by ring
          _ = (s : ℝ) + 2 := ht8
      have hrhs : (2 * Real.sqrt (s : ℝ)) ^ 2 = 4 * (s : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hs_pos.le]
        ring
      rw [hlhs, hrhs]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hdiv_sq2 : ((s : ℝ) / (s.totient : ℝ)) ^ 2 ≤ (8000000 : ℝ) * Real.sqrt (s : ℝ) := by
    calc
      ((s : ℝ) / (s.totient : ℝ)) ^ 2 ≤ 900 * (4096 * t ^ 4) := by
        convert hdiv_sq using 1; ring
      _ ≤ 900 * (4096 * (2 * Real.sqrt (s : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht4_le (by norm_num)) (by norm_num)
      _ ≤ (8000000 : ℝ) * Real.sqrt (s : ℝ) := by
        have hsq_nn : 0 ≤ Real.sqrt (s : ℝ) := Real.sqrt_nonneg _
        linarith
  have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  rw [div_le_div_iff₀ (sq_pos_of_pos htot_pos) (mul_pos hs_pos hsqrt_pos), one_mul]
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos htot_pos)] at hdiv_sq2
  have hss : (s : ℝ) ^ 2 = (s : ℝ) * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) := by
    rw [Real.mul_self_sqrt hs_pos.le, sq]
  nlinarith [hdiv_sq2, hs_pos, hsqrt_pos]

theorem inv_mul_sqrt_step {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      2 / Real.sqrt ((m : ℝ) - 1) - 2 / Real.sqrt (m : ℝ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let a : ℝ := Real.sqrt ((m : ℝ) - 1)
  let c : ℝ := Real.sqrt (m : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hac_le : a ≤ c := Real.sqrt_le_sqrt (by linarith)
  have ha_sq : a ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hc_sq : c ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have hdiff_sq : (c - a) * (c + a) = 1 := by nlinarith [ha_sq, hc_sq]
  have hden_le : (c + a) * a * c ≤ 2 * (m : ℝ) * c := by
    have h1 : (c + a) * a ≤ 2 * c ^ 2 := by nlinarith [hac_le, hc_pos, ha_pos]
    calc
      (c + a) * a * c ≤ (2 * c ^ 2) * c := mul_le_mul_of_nonneg_right h1 hc_pos.le
      _ = 2 * (m : ℝ) * c := by rw [hc_sq]
  change 1 / ((m : ℝ) * c) ≤ 2 / a - 2 / c
  rw [div_sub_div _ _ ha_pos.ne' hc_pos.ne',
    div_le_div_iff₀ (mul_pos (by linarith) hc_pos) (mul_pos ha_pos hc_pos)]
  have h2ca : (2 * c - a * 2) * ((m : ℝ) * c) * (c + a) = 2 * (m : ℝ) * c := by
    calc
      (2 * c - a * 2) * ((m : ℝ) * c) * (c + a) = 2 * (m : ℝ) * c * ((c - a) * (c + a)) := by ring
      _ = 2 * (m : ℝ) * c := by rw [hdiff_sq, mul_one]
  have hpos_ca : 0 < c + a := by positivity
  apply le_of_mul_le_mul_right _ hpos_ca
  rw [h2ca]
  linarith [hden_le]

theorem inv_mul_sqrt_sum_ge2 {s₁ : ℕ} (hs₁ : 2 ≤ s₁) (N : ℕ) :
    ∑ m ∈ Ico s₁ (s₁ + N), 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      2 / Real.sqrt ((s₁ : ℝ) - 1) := by
  have htele : ∀ K : ℕ,
      ∑ m ∈ Ico s₁ (s₁ + K), 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        2 / Real.sqrt ((s₁ : ℝ) - 1) - 2 / Real.sqrt (((s₁ + K : ℕ) : ℝ) - 1) := by
    intro K
    induction K with
    | zero =>
      simp
    | succ K ih =>
      rw [← add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right s₁ K),
        sum_insert right_notMem_Ico]
      have hstep := inv_mul_sqrt_step (show 2 ≤ s₁ + K by omega)
      have heq1 : (((s₁ + K + 1 : ℕ) : ℝ) - 1) = ((s₁ + K : ℕ) : ℝ) := by
        push_cast; ring
      rw [heq1]
      linarith
  have hpos_end : 0 ≤ 2 / Real.sqrt (((s₁ + N : ℕ) : ℝ) - 1) := by positivity
  linarith [htele N]

theorem inv_mul_sqrt_sum_le {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (K : ℕ) :
    ∑ s ∈ Ico s₀ K, 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) ≤ 3 / Real.sqrt (s₀ : ℝ) := by
  by_cases hs2 : 2 ≤ s₀
  · have hsub : Ico s₀ K ⊆ Ico s₀ (s₀ + K) := Ico_subset_Ico_right (Nat.le_add_left K s₀)
    have h1 : ∑ s ∈ Ico s₀ K, 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) ≤
        2 / Real.sqrt ((s₀ : ℝ) - 1) :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (inv_mul_sqrt_sum_ge2 hs2 K)
    refine h1.trans ?_
    have hs₀_r : (2 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs2
    have hp1 : 0 < Real.sqrt ((s₀ : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hp0 : 0 < Real.sqrt (s₀ : ℝ) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_div_iff₀ hp1 hp0]
    have hsq : (2 * Real.sqrt (s₀ : ℝ)) ^ 2 ≤ (3 * Real.sqrt ((s₀ : ℝ) - 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  · have hs1 : s₀ = 1 := by omega
    subst s₀
    have hsub : Ico 1 K ⊆ insert 1 (Ico 2 (2 + K)) := by
      intro x hx
      obtain ⟨hx1, hxK⟩ := mem_Ico.mp hx
      by_cases hx_eq : x = 1
      · exact mem_insert.mpr (Or.inl hx_eq)
      · exact mem_insert.mpr (Or.inr (mem_Ico.mpr ⟨by omega, by omega⟩))
    have hnot : (1 : ℕ) ∉ Ico 2 (2 + K) := fun h => by
      have := (mem_Ico.mp h).1; omega
    calc
      ∑ s ∈ Ico 1 K, 1 / ((s : ℝ) * Real.sqrt (s : ℝ))
        ≤ ∑ s ∈ insert 1 (Ico 2 (2 + K)), 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 / (((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)) +
            ∑ s ∈ Ico 2 (2 + K), 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) :=
          sum_insert hnot
      _ ≤ 1 + 2 / Real.sqrt ((2 : ℝ) - 1) := by
          have hge2 := inv_mul_sqrt_sum_ge2 (show 2 ≤ 2 by decide) K
          have h1_val : 1 / (((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)) = 1 := by
            simp [Real.sqrt_one]
          linarith
      _ = 3 / Real.sqrt ((1 : ℕ) : ℝ) := by
          norm_num [Real.sqrt_one]

theorem sqrt_prod_nat (S : Finset ℕ) (f : ℕ → ℕ) :
    Real.sqrt (∏ x ∈ S, (f x : ℝ)) = ∏ x ∈ S, Real.sqrt (f x : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [Real.sqrt_one]
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Real.sqrt_mul (Nat.cast_nonneg (f a)), ih]

theorem sqrt_div_totient_squarefree_le {g : ℕ} (hsq : Squarefree g) :
    Real.sqrt (g : ℝ) / (g.totient : ℝ) ≤ 2 := by
  have hg_eq : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
  rw [hg_eq, totient_squarefree_eq hsq, sqrt_prod_nat, ← prod_div_distrib]
  let P_le2 := g.primeFactors.filter (fun p : ℕ => p ≤ 2)
  let P_gt2 := g.primeFactors.filter (fun p : ℕ => ¬ p ≤ 2)
  rw [← prod_filter_mul_prod_filter_not g.primeFactors (fun p : ℕ => p ≤ 2)]
  have hgt : ∏ p ∈ P_gt2, (Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
    refine prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
      exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
    · have hnot2 := (mem_filter.mp hp).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      rw [div_le_one (by linarith)]
      have hsq_p : (Real.sqrt (p : ℝ)) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        nlinarith
      exact le_of_sq_le_sq hsq_p (by linarith)
  have hle : ∏ p ∈ P_le2, (Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ≤ 2 := by
    by_cases h2 : 2 ∈ P_le2
    · have heq2 : P_le2 = {2} := by
        ext p
        simp only [P_le2, mem_filter, mem_singleton]
        constructor
        · rintro ⟨hp, hle2⟩
          have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          omega
        · rintro rfl
          exact ⟨(mem_filter.mp h2).1, le_rfl⟩
      rw [heq2, prod_singleton]
      have hsq2 : Real.sqrt (2 : ℝ) ≤ 2 := by
        have : (Real.sqrt (2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq this (by norm_num)
      push_cast
      linarith
    · have hemp : P_le2 = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hp_pf, hle2⟩ := mem_filter.mp hp
        have hp2 := (Nat.prime_of_mem_primeFactors hp_pf).two_le
        have hp_eq2 : p = 2 := by omega
        subst p
        exact h2 hp
      rw [hemp, prod_empty]
      norm_num
  have hnn_gt : 0 ≤ ∏ p ∈ P_gt2, (Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) := by
    refine prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
    exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
  exact (mul_le_mul hle hgt hnn_gt (by norm_num)).trans_eq (mul_one 2)

theorem ramR_natAbs_eq (q : ℕ) (N : ℤ) : ramR q (N.natAbs : ℤ) = ramR q N := by
  rcases Int.natAbs_eq N with h | h
  · rw [← h]
  · conv_rhs => rw [h, ramR_neg]

theorem squarefree_tail_sum_le {N : ℤ} {M : ℕ} (hN : N ≠ 0) (hM : 1 ≤ M)
    (S : Finset ℕ) (hS : ∀ r ∈ S, Squarefree r ∧ M < r) :
    ∑ r ∈ S, |ramR r N| / ((r.totient : ℝ) ^ 2) ≤
      (48000000 : ℝ) * (N.natAbs.divisors.card : ℝ) / Real.sqrt (M : ℝ) := by
  let A := N.natAbs
  have hA_pos : 1 ≤ A := Int.natAbs_pos.mpr hN
  let K_hi := S.sup id + 1
  let G_set := A.divisors.filter Squarefree
  let Target := G_set.sigma (fun g => Ico (M / g + 1) K_hi)
  let φ_map : ℕ → Sigma (fun _ : ℕ => ℕ) := fun r => ⟨r.gcd A, r / r.gcd A⟩
  have hmaps : ∀ r ∈ S, φ_map r ∈ Target := by
    intro r hr
    obtain ⟨hsq_r, hMr⟩ := hS r hr
    let g := r.gcd A
    have hgd_r : g ∣ r := Nat.gcd_dvd_left r A
    have hgd_A : g ∣ A := Nat.gcd_dvd_right r A
    have hsq_g : Squarefree g := hsq_r.squarefree_of_dvd hgd_r
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero hsq_g.ne_zero
    let s := r / g
    have hgs : g * s = r := Nat.mul_div_cancel' hgd_r
    have hs_gt : M / g + 1 ≤ s := by
      have h1 : g * (M / g) ≤ M := Nat.mul_div_le M g
      have h2 : g * (M / g) < g * s := h1.trans_lt (hgs.symm ▸ hMr)
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h2)
    have hr_le_sup : r ≤ S.sup id := le_sup (f := id) hr
    have hs_lt : s < K_hi :=
      lt_of_le_of_lt ((Nat.div_le_self r g).trans hr_le_sup) (Nat.lt_succ_self _)
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgd_A, by omega⟩, hsq_g⟩,
      mem_Ico.mpr ⟨hs_gt, hs_lt⟩⟩
  have hinj : Set.InjOn φ_map ((S : Finset ℕ) : Set ℕ) := by
    intro r₁ _ r₂ _ heq
    have e1 : (φ_map r₁).1 * (φ_map r₁).2 = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ A)
    have e2 : (φ_map r₂).1 * (φ_map r₂).2 = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ A)
    rw [← e1, ← e2, heq]
  have hterm : ∀ r ∈ S,
      |ramR r N| / ((r.totient : ℝ) ^ 2) =
        (1 / ((φ_map r).1.totient : ℝ)) * (1 / (((φ_map r).2.totient : ℝ) ^ 2)) := by
    intro r hr
    obtain ⟨hsq_r, _⟩ := hS r hr
    let g := r.gcd A
    let s := r / g
    have hgd_r : g ∣ r := Nat.gcd_dvd_left r A
    have hgs : g * s = r := Nat.mul_div_cancel' hgd_r
    have hcop_gs : g.Coprime s := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have h1 : p ∣ g := dvd_trans hpd (Nat.gcd_dvd_left g s)
      have h2 : p ∣ s := dvd_trans hpd (Nat.gcd_dvd_right g s)
      exact hp.not_isUnit (hsq_r p (hgs ▸ mul_dvd_mul h1 h2))
    have htot_mul : (r.totient : ℝ) = (g.totient : ℝ) * (s.totient : ℝ) := by
      rw [← hgs, Nat.totient_mul hcop_gs, Nat.cast_mul]
    have hdiv_eq := ramR_div_totient_eq hsq_r A
    rw [ramR_natAbs_eq] at hdiv_eq
    have hr_tot_ne : (r.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq_r.ne_zero)).ne'
    have hg_tot_ne : (g.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq_r.squarefree_of_dvd hgd_r).ne_zero)).ne'
    have hs_tot_ne : (s.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq_r.squarefree_of_dvd (Nat.div_dvd_of_dvd hgd_r)).ne_zero)).ne'
    change |ramR r N| / ((r.totient : ℝ) ^ 2) =
      (1 / (g.totient : ℝ)) * (1 / ((s.totient : ℝ) ^ 2))
    calc
      |ramR r N| / ((r.totient : ℝ) ^ 2) =
          (|ramR r N| / (r.totient : ℝ)) * (1 / (r.totient : ℝ)) := by ring
      _ = (1 / (s.totient : ℝ)) * (1 / ((g.totient : ℝ) * (s.totient : ℝ))) := by
          rw [hdiv_eq, htot_mul]
      _ = (1 / (g.totient : ℝ)) * (1 / ((s.totient : ℝ) ^ 2)) := by ring
  calc
    ∑ r ∈ S, |ramR r N| / ((r.totient : ℝ) ^ 2)
      = ∑ r ∈ S, (1 / ((φ_map r).1.totient : ℝ)) * (1 / (((φ_map r).2.totient : ℝ) ^ 2)) :=
        sum_congr rfl hterm
    _ = ∑ p ∈ S.image φ_map, (1 / (p.1.totient : ℝ)) * (1 / ((p.2.totient : ℝ) ^ 2)) :=
        (sum_image (f := fun p : Sigma (fun _ : ℕ => ℕ) =>
          (1 / (p.1.totient : ℝ)) * (1 / ((p.2.totient : ℝ) ^ 2))) hinj).symm
    _ ≤ ∑ p ∈ Target, (1 / (p.1.totient : ℝ)) * (1 / ((p.2.totient : ℝ) ^ 2)) :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
    _ = ∑ g ∈ G_set, (1 / (g.totient : ℝ)) *
          ∑ s ∈ Ico (M / g + 1) K_hi, 1 / ((s.totient : ℝ) ^ 2) := by
        dsimp only [Target]
        rw [sum_sigma]
        refine sum_congr rfl fun g _ => ?_
        dsimp only
        exact (mul_sum _ _ _).symm
    _ ≤ (48000000 : ℝ) * (A.divisors.card : ℝ) / Real.sqrt (M : ℝ) := by
        have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM
        have hg_each : ∀ g ∈ G_set,
            (1 / (g.totient : ℝ)) * ∑ s ∈ Ico (M / g + 1) K_hi, 1 / ((s.totient : ℝ) ^ 2) ≤
              (48000000 : ℝ) / Real.sqrt (M : ℝ) := by
          intro g hg
          obtain ⟨hg_div, hsq_g⟩ := mem_filter.mp hg
          have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors hg_div
          have hs_inner : ∑ s ∈ Ico (M / g + 1) K_hi, 1 / ((s.totient : ℝ) ^ 2) ≤
              (24000000 : ℝ) * Real.sqrt (g : ℝ) / Real.sqrt (M : ℝ) := by
            have h1 : ∑ s ∈ Ico (M / g + 1) K_hi, 1 / ((s.totient : ℝ) ^ 2) ≤
                (8000000 : ℝ) * ∑ s ∈ Ico (M / g + 1) K_hi, 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
              rw [mul_sum]
              refine sum_le_sum fun s hs => ?_
              have hs1 : 1 ≤ s := le_trans (Nat.succ_pos _) (mem_Ico.mp hs).1
              simpa only [mul_div_assoc', mul_one] using totient_sq_inv_le hs1
            have h2 := inv_mul_sqrt_sum_le (Nat.succ_pos (M / g)) K_hi
            have h3 : 3 / Real.sqrt ((M / g + 1 : ℕ) : ℝ) ≤
                3 * Real.sqrt (g : ℝ) / Real.sqrt (M : ℝ) := by
              have hlt_mg : M < g * (M / g + 1) := by
                have h := Nat.lt_div_mul_add (a := M) hg_pos
                nlinarith
              have hle_mg : (M : ℝ) ≤ (g : ℝ) * ((M / g + 1 : ℕ) : ℝ) := by
                exact_mod_cast hlt_mg.le
              have hsq_mg : Real.sqrt (M : ℝ) ≤
                  Real.sqrt (g : ℝ) * Real.sqrt ((M / g + 1 : ℕ) : ℝ) := by
                rw [← Real.sqrt_mul (Nat.cast_nonneg g)]
                exact Real.sqrt_le_sqrt hle_mg
              have hp1 : 0 < Real.sqrt ((M / g + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
              have hp2 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
              rw [div_le_div_iff₀ hp1 hp2]
              nlinarith [hsq_mg]
            calc
              ∑ s ∈ Ico (M / g + 1) K_hi, 1 / ((s.totient : ℝ) ^ 2)
                ≤ (8000000 : ℝ) * (3 * Real.sqrt (g : ℝ) / Real.sqrt (M : ℝ)) :=
                  h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num))
              _ = (24000000 : ℝ) * Real.sqrt (g : ℝ) / Real.sqrt (M : ℝ) := by ring
          have hg_sq := sqrt_div_totient_squarefree_le hsq_g
          calc
            (1 / (g.totient : ℝ)) * ∑ s ∈ Ico (M / g + 1) K_hi, 1 / ((s.totient : ℝ) ^ 2)
              ≤ (1 / (g.totient : ℝ)) * ((24000000 : ℝ) * Real.sqrt (g : ℝ) / Real.sqrt (M : ℝ)) :=
                mul_le_mul_of_nonneg_left hs_inner (by positivity)
            _ = ((24000000 : ℝ) / Real.sqrt (M : ℝ)) * (Real.sqrt (g : ℝ) / (g.totient : ℝ)) := by
                ring
            _ ≤ ((24000000 : ℝ) / Real.sqrt (M : ℝ)) * 2 :=
                mul_le_mul_of_nonneg_left hg_sq (by positivity)
            _ = (48000000 : ℝ) / Real.sqrt (M : ℝ) := by ring
        calc
          ∑ g ∈ G_set, (1 / (g.totient : ℝ)) * ∑ s ∈ Ico (M / g + 1) K_hi, 1 / ((s.totient : ℝ) ^ 2)
            ≤ ∑ _g ∈ G_set, ((48000000 : ℝ) / Real.sqrt (M : ℝ)) := sum_le_sum hg_each
          _ ≤ ∑ _g ∈ A.divisors, ((48000000 : ℝ) / Real.sqrt (M : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          _ = (48000000 : ℝ) * (A.divisors.card : ℝ) / Real.sqrt (M : ℝ) := by
              rw [sum_const, nsmul_eq_mul]; ring

theorem euler_prod_range_eq (b : ℕ) (N : ℤ) (K : ℕ) :
    ∏ p ∈ range K, (1 + euler_term b N p) =
      ∑ r ∈ ((range K).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ b)).powerset.image
          (fun s => ∏ p ∈ s, p),
        ramR r N / ((r.totient : ℝ) ^ 2) := by
  let P_K := (range K).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ b)
  have hfil : ∏ p ∈ range K, (1 + euler_term b N p) = ∏ p ∈ P_K, (1 + euler_term b N p) := by
    rw [← prod_filter_mul_prod_filter_not (range K) (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ b)]
    have h1 : ∏ p ∈ (range K).filter (fun p : ℕ => ¬ (Nat.Prime p ∧ ¬ p ∣ b)),
        (1 + euler_term b N p) = 1 := by
      refine prod_eq_one fun p hp => ?_
      have hnot := (mem_filter.mp hp).2
      unfold euler_term
      rw [ite_eq_right_iff.mpr fun h => (hnot h).elim, add_zero]
    rw [h1, mul_one]
  rw [hfil, prod_one_add]
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p)
      ((P_K.powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro s₁ h₁ s₂ h₂ heq
    dsimp only at heq
    have p₁ : ∀ p ∈ s₁, Nat.Prime p := fun p hp => (mem_filter.mp (mem_powerset.mp h₁ hp)).2.1
    have p₂ : ∀ p ∈ s₂, Nat.Prime p := fun p hp => (mem_filter.mp (mem_powerset.mp h₂ hp)).2.1
    rw [← Nat.primeFactors_prod p₁, ← Nat.primeFactors_prod p₂, heq]
  rw [sum_image hinj]
  refine sum_congr rfl fun s hs => ?_
  have hsp : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ b :=
    fun p hp => (mem_filter.mp (mem_powerset.mp hs hp)).2
  induction s using Finset.induction_on with
  | empty =>
    simp [ramR]
  | insert p s hps ih =>
    have hp := (hsp p (mem_insert_self p s)).1
    have hnpb := (hsp p (mem_insert_self p s)).2
    have hs' : ∀ q ∈ s, Nat.Prime q ∧ ¬ q ∣ b := fun q hq => hsp q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hp (hs' q hq).1).mpr fun he => hps (he ▸ hq)
    have hpos_s : 1 ≤ ∏ q ∈ s, q := prod_pos fun q hq => (hs' q hq).1.pos
    rw [prod_insert hps, prod_insert hps,
      ih (mem_powerset.mpr fun q hq => mem_powerset.mp hs (mem_insert_of_mem hq)) hs',
      ramR_mul_coprime hp.one_le hpos_s hcop, Nat.totient_mul hcop, Nat.totient_prime hp,
      Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    have het : euler_term b N p = ramR p N / (((p : ℝ) - 1) ^ 2) := by
      unfold euler_term
      rw [ite_eq_left_iff.mpr fun h => (h ⟨hp, hnpb⟩).elim, ramR_prime hp]
      split_ifs <;> ring
    rw [het, div_mul_div_comm, ← mul_pow]

theorem euler_tprod_sub_finite_le {b M : ℕ} {N : ℤ} (_hb : 1 ≤ b) (hN : N ≠ 0) (hM : 1 ≤ M) :
    |(∏' p : ℕ, (1 + euler_term b N p)) -
      (∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ r.Coprime b),
        ramR r N / ((r.totient : ℝ) ^ 2))| ≤
      (48000000 : ℝ) * (N.natAbs.divisors.card : ℝ) / Real.sqrt (M : ℝ) := by
  let Fin_sum := ∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ r.Coprime b),
    ramR r N / ((r.totient : ℝ) ^ 2)
  have htend : Filter.Tendsto
      (fun K : ℕ => |(∏ p ∈ range K, (1 + euler_term b N p)) - Fin_sum|)
      Filter.atTop
      (nhds |(∏' p : ℕ, (1 + euler_term b N p)) - Fin_sum|) :=
    (((euler_multipliable b N hN).hasProd.tendsto_prod_nat).sub_const Fin_sum).abs
  refine le_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  refine ⟨M + 1, fun K hK => ?_⟩
  rw [euler_prod_range_eq b N K]
  let P_K := (range K).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ b)
  let Img_K := P_K.powerset.image (fun s => ∏ p ∈ s, p)
  let S_fin := (Icc 1 M).filter (fun r => Squarefree r ∧ r.Coprime b)
  have hsub : S_fin ⊆ Img_K := by
    intro r hr
    obtain ⟨hrI, hsq_r, hcop_rb⟩ := mem_filter.mp hr
    have hrM : r ≤ M := (mem_Icc.mp hrI).2
    refine mem_image.mpr ⟨r.primeFactors, mem_powerset.mpr fun p hp => ?_,
      Nat.prod_primeFactors_of_squarefree hsq_r⟩
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_le : p < K := lt_of_le_of_lt ((Nat.le_of_mem_primeFactors hp).trans hrM) hK
    have hnpb : ¬ p ∣ b := fun hpb =>
      hp_pr.not_dvd_one (hcop_rb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpb)
    exact mem_filter.mpr ⟨mem_range.mpr hp_le, hp_pr, hnpb⟩
  have hdiff_eq : (∑ r ∈ Img_K, ramR r N / ((r.totient : ℝ) ^ 2)) - Fin_sum =
      ∑ r ∈ Img_K \ S_fin, ramR r N / ((r.totient : ℝ) ^ 2) := by
    dsimp only [Fin_sum]
    rw [← sum_sdiff hsub, add_sub_cancel_right]
  rw [hdiff_eq]
  have htail_spec : ∀ r ∈ Img_K \ S_fin, Squarefree r ∧ M < r := by
    intro r hr
    obtain ⟨hr_img, hr_not⟩ := mem_sdiff.mp hr
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hr_img
    have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp (mem_powerset.mp hs hp)).2.1
    have hnpb : ∀ p ∈ s, ¬ p ∣ b := fun p hp => (mem_filter.mp (mem_powerset.mp hs hp)).2.2
    have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hsp
    have hsq : Squarefree (∏ p ∈ s, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
      rwa [hpf] at h
    have hcop_b : (∏ p ∈ s, p).Coprime b :=
      Nat.coprime_prod_left_iff.mpr fun p hp => (hsp p hp).coprime_iff_not_dvd.mpr (hnpb p hp)
    have hpos : 1 ≤ ∏ p ∈ s, p := prod_pos fun p hp => (hsp p hp).pos
    refine ⟨hsq, ?_⟩
    by_contra hle
    have hle' : ∏ p ∈ s, p ≤ M := Nat.le_of_not_lt hle
    exact hr_not (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle'⟩, hsq, hcop_b⟩)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have habs_eq : ∀ r : ℕ, |ramR r N / ((r.totient : ℝ) ^ 2)| =
      |ramR r N| / ((r.totient : ℝ) ^ 2) := fun r => by
    rw [abs_div]
    congr 1
    exact abs_of_nonneg (sq_nonneg _)
  simp_rw [habs_eq]
  exact squarefree_tail_sum_le hN hM (Img_K \ S_fin) htail_spec

theorem rho_euler_eq_sing_of {b dstep K : ℕ} {h : ℕ} (hpos : 0 < h)
    {σ : Fin h → ℤ} {ℓ r : Fin h → ℕ} {eps : ℤ}
    (hc : PCDist.Cases b dstep K) (_hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (_hr : ∀ j, r j ≤ K) (_hl : ∀ j, PCDist.Caps b dstep K (ℓ j))
    (he : eps = -1 ∨ eps = 1) (hN : N_of b dstep σ ℓ r eps ≠ 0) :
    let j₀ : Fin h := ⟨0, hpos⟩
    let I₀ := I_set b dstep σ ℓ r j₀
    let N := N_of b dstep σ ℓ r eps
    (((I₀.card : ℝ)⁻¹) *
      ∑ u₀ ∈ I₀,
        (∑ u ∈ rad_divs b, c_rad u (u₀ : ℤ)) *
          (∑ v ∈ rad_divs b, c_rad v (N + eps * (u₀ : ℤ)))) *
      (∏' p : ℕ, (1 + euler_term b N p)) =
      sing_of b dstep hpos σ ℓ r eps := by
  intro j₀ I₀ N
  have hb : 100 ≤ b := PCDist.base_large hc
  have hb1 : 1 ≤ b := by omega
  have houter : (((I₀.card : ℝ)⁻¹) *
      ∑ u₀ ∈ I₀,
        (∑ u ∈ rad_divs b, c_rad u (u₀ : ℤ)) *
          (∑ v ∈ rad_divs b, c_rad v (N + eps * (u₀ : ℤ)))) =
      (((I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) /
        (I₀.card : ℝ)) * ((b : ℝ) / (b.totient : ℝ)) ^ 2 := by
    have hterm : ∀ u₀ ∈ I₀,
        (∑ u ∈ rad_divs b, c_rad u (u₀ : ℤ)) *
          (∑ v ∈ rad_divs b, c_rad v (N + eps * (u₀ : ℤ))) =
        if Nat.Coprime u₀ b ∧ Int.gcd (N + eps * (u₀ : ℤ)) (b : ℤ) = 1 then
          ((b : ℝ) / (b.totient : ℝ)) ^ 2
        else 0 := by
      intro u₀ _
      rw [rad_divs_sum_coprime hb1 (u₀ : ℤ), rad_divs_sum_coprime hb1 (N + eps * (u₀ : ℤ))]
      have hgcd_u : (Int.gcd (u₀ : ℤ) (b : ℤ) = 1) ↔ Nat.Coprime u₀ b := by
        rw [Int.gcd_natCast_natCast]
      by_cases h1 : Nat.Coprime u₀ b
      · have h1z : Int.gcd (u₀ : ℤ) (b : ℤ) = 1 := hgcd_u.mpr h1
        rw [ite_eq_left_iff.mpr fun h => (h h1z).elim]
        by_cases h2 : Int.gcd (N + eps * (u₀ : ℤ)) (b : ℤ) = 1
        · rw [ite_eq_left_iff.mpr fun h => (h h2).elim,
              ite_eq_left_iff.mpr fun h => (h ⟨h1, h2⟩).elim, sq]
        · rw [ite_eq_right_iff.mpr fun h => (h2 h).elim,
              ite_eq_right_iff.mpr fun h => (h2 h.2).elim, mul_zero]
      · have h1z : Int.gcd (u₀ : ℤ) (b : ℤ) ≠ 1 := fun hz => h1 (hgcd_u.mp hz)
        rw [ite_eq_right_iff.mpr fun h => (h1z h).elim, zero_mul]
        symm
        exact ite_eq_right_iff.mpr fun h => (h1 h.1).elim
    rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  rw [houter]
  unfold sing_of
  dsimp only
  have hI0_eq : Icc (Int.toNat (max 0 ((b : ℤ) - 1 + σ j₀ * ((dstep * (ℓ j₀ + r j₀) : ℕ) : ℤ) - (b : ℤ) + 1)))
      (Int.toNat (min ((b : ℤ) - 1) ((b : ℤ) - 1 + σ j₀ * ((dstep * (ℓ j₀ + r j₀) : ℕ) : ℤ)))) = I₀ := rfl
  rw [hI0_eq, sing_tprod_eq]
  let ρ : ℝ := ((I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) /
    (I₀.card : ℝ)
  change ρ * ((b : ℝ) / (b.totient : ℝ)) ^ 2 * ∏' p : ℕ, (1 + euler_term b N p) =
    if N ≠ 0 ∧ Even N ∧ 0 < ρ then
      ρ * ((b : ℝ) / (b.totient : ℝ)) ^ 2 * ∏' p : ℕ, (1 + euler_term b N p)
    else 0
  have hρ_nn : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases hadm : N ≠ 0 ∧ Even N ∧ 0 < ρ
  · rw [ite_eq_left_iff.mpr fun h => (h hadm).elim]
  · rw [ite_eq_right_iff.mpr fun h => (hadm h).elim]
    by_cases hρ0 : ρ = 0
    · rw [hρ0, zero_mul, zero_mul]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
      have hnot_even : ¬ Even N := fun hev => hadm ⟨hN, hev, hρ_pos⟩
      by_cases hd2 : 2 ∣ b
      · exfalso
        have hfil_emp : I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro u hu
          obtain ⟨_, hcop_ub, hgcd_1⟩ := mem_filter.mp hu
          have hnu2 : ¬ (2 ∣ u) := fun hu2 =>
            Nat.prime_two.not_dvd_one (hcop_ub.gcd_eq_one ▸ Nat.dvd_gcd hu2 hd2)
          have hodd_N : Odd N := Int.not_even_iff_odd.mp hnot_even
          obtain ⟨kN, hkN⟩ := hodd_N
          have hu_odd : ∃ ku : ℕ, u = 2 * ku + 1 := ⟨u / 2, by omega⟩
          obtain ⟨ku, rfl⟩ := hu_odd
          have h2_dvd_Nu : (2 : ℤ) ∣ (N + eps * (((2 * ku + 1 : ℕ) : ℤ))) := by
            rw [hkN]
            rcases he with rfl | rfl
            · exact ⟨kN - (ku : ℤ), by push_cast; ring⟩
            · exact ⟨kN + (ku : ℤ) + 1, by push_cast; ring⟩
          have h2_dvd_b : (2 : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hd2
          have h2_gcd : 2 ∣ Int.gcd (N + eps * (((2 * ku + 1 : ℕ) : ℤ))) (b : ℤ) :=
            Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h2_dvd_Nu h2_dvd_b)
          rw [hgcd_1] at h2_gcd
          exact Nat.prime_two.not_dvd_one h2_gcd
        have hρ_zero : ρ = 0 := by dsimp only [ρ]; rw [hfil_emp, card_empty, Nat.cast_zero, zero_div]
        exact hρ0 hρ_zero
      · have hfac2 : 1 + euler_term b N 2 = 0 := by
          unfold euler_term
          have hndN : ¬ (((2 : ℕ) : ℤ) ∣ N) := fun ⟨m, hm⟩ =>
            hnot_even ⟨m, by push_cast at hm; linarith⟩
          rw [ite_eq_left_iff.mpr fun h => (h ⟨Nat.prime_two, hd2⟩).elim,
              ite_eq_right_iff.mpr fun h => (hndN h).elim]
          norm_num
        have hprod0 : (∏' p : ℕ, (1 + euler_term b N p)) = 0 := by
          have ht1 := (euler_multipliable b N hN).hasProd.tendsto_prod_nat
          have hev : (fun K : ℕ => ∏ p ∈ range K, (1 + euler_term b N p)) =ᶠ[Filter.atTop]
              (fun _ : ℕ => (0 : ℝ)) := by
            rw [Filter.EventuallyEq, Filter.eventually_atTop]
            refine ⟨3, fun K hK => prod_eq_zero (mem_range.mpr (by omega)) hfac2⟩
          exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' hev.symm)
        rw [hprod0, mul_zero]

end PCSphere
end
end SphMS
