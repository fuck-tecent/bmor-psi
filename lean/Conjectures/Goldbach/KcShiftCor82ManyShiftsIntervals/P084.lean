import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P043
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P065

/- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.PrimeList.
Source SHA256 679c9f9b27385ec333efef9ecaf3aef8f0691ea7f6d746f9b1f3775575c25d80; Git blob 16fea98216b65db8b34749f9e71f4f07c42d6ec7.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Prime-list averaging for the reduction (helper MF), forked from `primeList_union_bound`,
`activeProd_mul_prodCard` and `prodCard_div_activeProd` of
Conjectures.Goldbach.ChowlaMinorArcDeterminantForm (origin/main 94ecfa98c).
Substitutions: the marks `inInt j p`, `j ∈ Jp`, become `p ∈ markSet H k lam i`, `i : Fin k`;
the lower bound `exp(2^j L^(ε/8))` of a mark becomes `exp(lam (i+1)) ≥ exp(lam 1)`;
`exp(-L^(ε/8))` becomes `exp(-(lam 1))`; active products are written as one mark from each
class (see `inA_iff_prod`). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

open KcThm26

/-- Forked from `activeProd_mul_prodCard`. -/
lemma activeProd_mul_prodCard {H k J b d : ℕ} {lam : ℕ → ℝ} :
    let P := markSet H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧ c = ∏ i, ∏ p ∈ S i, p
    (∃ f : Fin k → ℕ, (∀ i, f i ∈ P i) ∧ b = ∏ i, f i) → isProdCard J d → Nat.Coprime b d →
      isProdCard (J + 1) (b * d) := by
  classical
  intro P isProdCard ⟨f, hf, hb_eq⟩ ⟨S, hS, hd_eq⟩ hcop
  have hfp : ∀ i, (f i).Prime := fun i => (mem_markSet.mp (hf i)).2.1
  have hnot : ∀ i, f i ∉ S i := by
    intro i hmem
    have h1 : f i ∣ b := by rw [hb_eq]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    have h2 : f i ∣ d := by
      rw [hd_eq]
      exact dvd_trans (Finset.dvd_prod_of_mem id hmem)
        (Finset.dvd_prod_of_mem (fun i => ∏ p ∈ S i, p) (Finset.mem_univ i))
    exact (hfp i).not_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2)
  refine ⟨fun i => insert (f i) (S i), fun i => ?_, ?_⟩
  · rcases Finset.mem_powersetCard.mp (hS i) with ⟨hSP, hScard⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (hf i) hSP, ?_⟩
    rw [Finset.card_insert_of_notMem (hnot i), hScard]
  · rw [hb_eq, hd_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_insert (hnot i)]

/-- Forked from `prodCard_div_activeProd`. -/
lemma prodCard_div_activeProd {H k J c b : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hk : 1 ≤ k) (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1)) :
    let P := markSet H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧ c = ∏ i, ∏ p ∈ S i, p
    isProdCard (J + 1) c → (∃ f : Fin k → ℕ, (∀ i, f i ∈ P i) ∧ b = ∏ i, f i) → b ∣ c →
      isProdCard J (c / b) ∧ Nat.Coprime b (c / b) := by
  classical
  intro P isProdCard hc ⟨f, hf, hb_eq⟩ hbc
  obtain ⟨hsq_c, _, _, _, _⟩ := prodCard_props hdisj hk hlam hle hc
  rcases hc with ⟨S, hS, hc_eq⟩
  have hcop : Nat.Coprime b (c / b) := by
    have hmul : b * (c / b) = c := Nat.mul_div_cancel' hbc
    rw [← hmul] at hsq_c
    exact (Nat.squarefree_mul_iff.mp hsq_c).1
  have hfj_mem : ∀ i, f i ∈ S i := by
    intro i
    have hfp : (f i).Prime := (mem_markSet.mp (hf i)).2.1
    have hdc : f i ∣ c :=
      dvd_trans (by rw [hb_eq]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)) hbc
    rw [hc_eq] at hdc
    rcases prime_dvd_finset_prod hfp hdc with ⟨i', _, hdvd'⟩
    rcases prime_dvd_finset_prod hfp hdvd' with ⟨p, hpS, hp_dvd⟩
    have hpP := (Finset.mem_powersetCard.mp (hS i')).1 hpS
    have hp_pr := (mem_markSet.mp hpP).2.1
    have hp_eq : f i = p := (Nat.prime_dvd_prime_iff_eq hfp hp_pr).mp hp_dvd
    have hi_eq : i = i' := by
      by_contra hne
      have hfi' : f i ∈ markSet H k lam i' := by rw [hp_eq]; exact hpP
      exact Finset.disjoint_left.mp (hdisj i i' hne) (hf i) hfi'
    subst hi_eq; rw [hp_eq]; exact hpS
  have hprod_eq : b * (∏ i, ∏ p ∈ (S i).erase (f i), p) = c := by
    rw [hb_eq, hc_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.mul_prod_erase (S i) id (hfj_mem i)
  have hb_pos : 0 < b := by
    rw [hb_eq]; exact Finset.prod_pos fun i _ => (mem_markSet.mp (hf i)).2.1.pos
  have hdiv_eq : c / b = ∏ i, ∏ p ∈ (S i).erase (f i), p := by
    rw [← hprod_eq, Nat.mul_div_cancel_left _ hb_pos]
  refine ⟨⟨fun i => (S i).erase (f i), fun i => ?_, hdiv_eq⟩, hcop⟩
  rcases Finset.mem_powersetCard.mp (hS i) with ⟨hSP, hScard⟩
  refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hSP, ?_⟩
  rw [Finset.card_erase_of_mem (hfj_mem i), hScard]; omega

open Classical in
/-- Forked from `primeList_union_bound` (the union bound over the prime lists of Lemma 5.3). -/
lemma primeList_union_bound {H k J Y M_bad : ℕ} {lam : ℕ → ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hJ : 1 ≤ J) (hM_pos : 1 ≤ M_bad) (hM_le : M_bad ≤ 16 * H ^ 4)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hVj_lo : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet H k lam i, (1 : ℝ) / (p : ℝ)) :
    let L := Real.log (H : ℝ)
    let P := markSet H k lam
    let V := Vmass H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧ c = ∏ i, ∏ p ∈ S i, p
    (AY H k lam Y).Nonempty →
      let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCard J)
      let W : ℝ := ∑ d ∈ D_J.filter (fun d => Nat.Coprime d M_bad),
        ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J)
      0 ≤ 1 - W ∧
        1 - W ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
  intro L P V isProdCard hAY_ne D_J W
  let V_j : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  have hVj_pos : ∀ i, 0 < V_j i := fun i => lt_of_lt_of_le (by norm_num) (hVj_lo i)
  let P'_j : Fin k → Finset ℕ := fun i => (P i).filter (fun p => ¬ p ∣ M_bad)
  let w_j : Fin k → ℝ := fun i =>
    ((Nat.factorial J : ℝ) / (V_j i) ^ J) *
      ∑ S ∈ (P'_j i).powersetCard J, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hsubP : ∀ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P'_j i).powersetCard J) →
      ∀ i, S i ∈ (P i).powersetCard J := by
    intro S hS i
    have h1 := Finset.mem_powersetCard.mp (hS i)
    exact Finset.mem_powersetCard.mpr ⟨h1.1.trans (Finset.filter_subset _ _), h1.2⟩
  have hpf : ∀ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard J) →
      (∏ i, ∏ p ∈ S i, p).primeFactors = Finset.univ.biUnion S := by
    intro S hS
    obtain ⟨heq, _, hmem⟩ := prodCard_eq_prod_biUnion hdisj S hS
    have hpr : ∀ p ∈ Finset.univ.biUnion S, p.Prime := fun p hp => by
      obtain ⟨i, hi⟩ := hmem p hp
      exact (mem_markSet.mp hi).2.1
    obtain ⟨_, h⟩ := squarefree_prod_distinct_primes (Finset.univ.biUnion S) id hpr
      (Set.injOn_id _)
    simp only [id, Finset.image_id] at h
    rw [heq]; exact h
  have hsub : ∀ Sa Sb : Fin k → Finset ℕ, (∀ i, Sa i ∈ (P i).powersetCard J) →
      (∀ i, Sb i ∈ (P i).powersetCard J) →
      Finset.univ.biUnion Sa = Finset.univ.biUnion Sb → ∀ i, Sa i ⊆ Sb i := by
    intro Sa Sb ha hb hU i p hp
    have hmem : p ∈ Finset.univ.biUnion Sb := by
      rw [← hU]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hmem
    by_cases hij : i = j
    · subst hij; exact hpj
    · exact absurd ((Finset.mem_powersetCard.mp (hb j)).1 hpj)
        (Finset.disjoint_left.mp (hdisj i j hij) ((Finset.mem_powersetCard.mp (ha i)).1 hp))
  have hW_eq_prod : W = ∏ i, w_j i := by
    have hprod_sum :
        ∏ i, w_j i =
          ∑ S ∈ Fintype.piFinset (fun i => (P'_j i).powersetCard J),
            ∏ i, (((Nat.factorial J : ℝ) / (V_j i) ^ J) * ∏ p ∈ S i, (1 : ℝ) / (p : ℝ)) := by
      calc ∏ i, w_j i
          = ∏ i, ∑ T ∈ (P'_j i).powersetCard J,
              (((Nat.factorial J : ℝ) / (V_j i) ^ J) * ∏ p ∈ T, (1 : ℝ) / (p : ℝ)) :=
            Finset.prod_congr rfl fun i _ => by dsimp only [w_j]; rw [Finset.mul_sum]
        _ = _ := Finset.prod_univ_sum _ _
    rw [hprod_sum]
    dsimp only [W]
    symm
    refine Finset.sum_nbij (fun S => ∏ i, ∏ p ∈ S i, p) ?_ ?_ ?_ ?_
    · intro S hS
      have hS_mem : ∀ i, S i ∈ (P'_j i).powersetCard J := Fintype.mem_piFinset.mp hS
      have hisP : isProdCard J (∏ i, ∏ p ∈ S i, p) := ⟨S, hsubP S hS_mem, rfl⟩
      have hge := (prodCard_props hdisj hk hlam hle hisP).2.2.2.2
      have hle' := prodCard_le_of_AY hdisj hAY_ne hisP
      have hd_pos : 1 ≤ ∏ i, ∏ p ∈ S i, p := by
        have : (1 : ℝ) ≤ ((∏ i, ∏ p ∈ S i, p : ℕ) : ℝ) :=
          le_trans (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg J) hlam.le)) hge
        exact_mod_cast this
      have hcop : Nat.Coprime (∏ i, ∏ p ∈ S i, p) M_bad := by
        refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun p hp => ?_
        have hp' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS_mem i)).1 hp)
        exact (mem_markSet.mp hp'.1).2.1.coprime_iff_not_dvd.mpr hp'.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hle'⟩, hisP⟩, hcop⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := hsubP S₁ (Fintype.mem_piFinset.mp hS₁)
      have h2 := hsubP S₂ (Fintype.mem_piFinset.mp hS₂)
      have hEq' : (∏ i, ∏ p ∈ S₁ i, p) = ∏ i, ∏ p ∈ S₂ i, p := hEq
      have hU : Finset.univ.biUnion S₁ = Finset.univ.biUnion S₂ := by
        rw [← hpf S₁ h1, ← hpf S₂ h2, hEq']
      funext i
      exact Finset.Subset.antisymm (hsub S₁ S₂ h1 h2 hU i) (hsub S₂ S₁ h2 h1 hU.symm i)
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hcop⟩
      rcases (Finset.mem_filter.mp hdD).2 with ⟨S, hS, hd_eq⟩
      refine ⟨S, Fintype.mem_piFinset.mpr fun i => ?_, hd_eq.symm⟩
      rcases Finset.mem_powersetCard.mp (hS i) with ⟨hSP, hScard⟩
      refine Finset.mem_powersetCard.mpr ⟨fun p hp => Finset.mem_filter.mpr ⟨hSP hp, ?_⟩, hScard⟩
      intro hpM
      have hp_pr := (mem_markSet.mp (hSP hp)).2.1
      have hp_dvd_d : p ∣ d := by
        rw [hd_eq]
        exact dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      exact hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_d hpM)
    · intro S _
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hVprod : ∏ i, (V_j i) ^ J = V ^ J := by rw [Finset.prod_pow]; rfl
      have hPprod : (∏ i, ∏ p ∈ S i, (1 : ℝ) / (p : ℝ)) =
          1 / ((∏ i, ∏ p ∈ S i, p : ℕ) : ℝ) := by
        simp_rw [one_div, Finset.prod_inv_distrib, Nat.cast_prod]
      rw [hVprod, hPprod]; ring
  have hM_pf : (M_bad.primeFactors.card : ℝ) ≤ 8 * L + 6 := by
    have h1 := primeFactors_card_le_two_log hM_pos
    have h2 : Real.log (M_bad : ℝ) ≤ Real.log (16 * (H : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hM_le)
    have h3 : Real.log (16 * (H : ℝ) ^ 4) = Real.log 16 + 4 * L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
    have h16 : Real.log 16 ≤ 3 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    linarith only [h1, h2, h3, h16]
  have hw_bounds : ∀ i, 0 ≤ w_j i ∧ w_j i ≤ 1 ∧
      1 - w_j i ≤ 30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
    intro i
    have hVj_p := hVj_pos i
    have hM_f : ∀ p ∈ P i, 0 ≤ (1 : ℝ) / (p : ℝ) ∧ (1 : ℝ) / (p : ℝ) ≤ Real.exp (-(lam 1)) := by
      intro p hp
      have hp_in := mem_markSet.mp hp
      have hgt : Real.exp (lam 1) < (p : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (hle i)) hp_in.2.2.2.1
      refine ⟨by positivity, ?_⟩
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hgt.le
    obtain ⟨hS0, hS1, hS2⟩ := powersetCard_sum_prod_bounds J
      (Finset.filter_subset (fun p : ℕ => ¬ p ∣ M_bad) (P i))
      (fun p => (1 : ℝ) / (p : ℝ)) (Real.exp_pos _).le hM_f
    set V'_j : ℝ := ∑ p ∈ P'_j i, (1 : ℝ) / (p : ℝ)
    set S_J : ℝ := (Nat.factorial J : ℝ) *
      ∑ T ∈ (P'_j i).powersetCard J, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)
    have hw_eq : w_j i = S_J / (V_j i) ^ J := by dsimp only [w_j, S_J]; ring
    have hV'_le : V'_j ≤ V_j i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hV_sub_V' : V_j i - V'_j ≤ (8 * L + 6) * Real.exp (-(lam 1)) := by
      have hsdiff : ∑ p ∈ P i \ P'_j i, (1 : ℝ) / (p : ℝ) + V'_j = V_j i :=
        Finset.sum_sdiff (Finset.filter_subset _ _)
      have hsub_pf : P i \ P'_j i ⊆ M_bad.primeFactors := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpnot⟩
        have hp_pr := (mem_markSet.mp hpP).2.1
        have hpdvd : p ∣ M_bad := by
          by_contra hnd; exact hpnot (Finset.mem_filter.mpr ⟨hpP, hnd⟩)
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpdvd, by omega⟩
      have hsum_le : ∑ p ∈ P i \ P'_j i, (1 : ℝ) / (p : ℝ) ≤
          (8 * L + 6) * Real.exp (-(lam 1)) := by
        calc ∑ p ∈ P i \ P'_j i, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ P i \ P'_j i, Real.exp (-(lam 1)) :=
              Finset.sum_le_sum fun p hp => (hM_f p (Finset.mem_sdiff.mp hp).1).2
          _ = ((P i \ P'_j i).card : ℝ) * Real.exp (-(lam 1)) := by simp
          _ ≤ (M_bad.primeFactors.card : ℝ) * Real.exp (-(lam 1)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_pf)
                (Real.exp_pos _).le
          _ ≤ (8 * L + 6) * Real.exp (-(lam 1)) :=
              mul_le_mul_of_nonneg_right hM_pf (Real.exp_pos _).le
      linarith only [hsdiff, hsum_le]
    have hw_nn : 0 ≤ w_j i := by rw [hw_eq]; exact div_nonneg hS0 (pow_nonneg hVj_p.le J)
    have hw_le1 : w_j i ≤ 1 := by
      rw [hw_eq, div_le_one (pow_pos hVj_p J)]
      exact hS1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hV'_le J)
    have hw_sub : 1 - w_j i ≤
        30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
      have hpow_split : (V_j i) ^ J = (V_j i) * (V_j i) ^ (J - 1) := by
        have hJeq : J = (J - 1) + 1 := by omega
        conv_lhs => rw [hJeq, pow_succ']
      have hdiv_eq : 1 - w_j i = ((V_j i) ^ J - S_J) / (V_j i) ^ J := by
        rw [hw_eq]; field_simp [(pow_pos hVj_p J).ne']
      have hnum_le : (V_j i) ^ J - S_J ≤
          (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) * (V_j i) ^ (J - 1) := by
        have hstep : (J : ℝ) ^ 2 * Real.exp (-(lam 1)) + (J : ℝ) * (V_j i - V'_j) ≤
            ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
          have h1 := mul_le_mul_of_nonneg_left hV_sub_V' (Nat.cast_nonneg J)
          linarith only [h1]
        exact hS2.trans (mul_le_mul_of_nonneg_right hstep (pow_nonneg hVj_p.le _))
      rw [hdiv_eq]
      have hinv_le : (1 : ℝ) / V_j i ≤ 30 := by
        rw [div_le_iff₀ hVj_p]; linarith [hVj_lo i]
      calc ((V_j i) ^ J - S_J) / (V_j i) ^ J
          = ((V_j i) ^ J - S_J) / (V_j i * (V_j i) ^ (J - 1)) := by rw [hpow_split]
        _ ≤ ((((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) * (V_j i) ^ (J - 1)) /
              (V_j i * (V_j i) ^ (J - 1)) :=
            div_le_div_of_nonneg_right hnum_le (mul_nonneg hVj_p.le (pow_nonneg hVj_p.le _))
        _ = (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) * (1 / V_j i) := by
            field_simp [hVj_p.ne', (pow_pos hVj_p (J - 1)).ne']
        _ ≤ (((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) * 30 :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by ring
    exact ⟨hw_nn, hw_le1, hw_sub⟩
  rw [hW_eq_prod]
  refine ⟨?_, ?_⟩
  · have hprod_le1 : ∏ i, w_j i ≤ 1 := by
      calc ∏ i, w_j i ≤ ∏ _i : Fin k, (1 : ℝ) :=
            prod_le_prod_nonneg (fun i _ => (hw_bounds i).1) (fun i _ => (hw_bounds i).2.1)
        _ = 1 := by simp
    linarith only [hprod_le1]
  · calc 1 - ∏ i, w_j i
        ≤ ∑ i, (1 - w_j i) :=
          one_sub_prod_le_sum Finset.univ w_j fun i _ => ⟨(hw_bounds i).1, (hw_bounds i).2.1⟩
      _ ≤ ∑ _i : Fin k, (30 * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) :=
          Finset.sum_le_sum fun i _ => (hw_bounds i).2.2
      _ = 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end KcThm26.MinRed

end
end SourcePart001

