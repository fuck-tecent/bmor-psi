import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs

open Finset BigOperators

namespace BettinChandee

lemma card_Lset_dvd_le {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {p q : ℕ} (hp : p ∈ Lset ∪ {1}) (hq : q ∈ Lset ∪ {1})
    (hpq : p ≠ q → p = 1 ∨ q = 1) :
    ((Lset.filter (fun ℓ => p ∣ ℓ ∧ q ∣ ℓ)).card : ℝ) ≤ 4 * (L : ℝ) / ((p + q : ℕ) : ℝ) := by
  have hL1 : 1 ≤ L := hA.1
  by_cases hp1 : p = 1
  · by_cases hq1 : q = 1
    · subst hp1; subst hq1
      have hcard : (Lset.filter (fun ℓ => 1 ∣ ℓ ∧ 1 ∣ ℓ)).card ≤ 2 * L :=
        (Finset.card_filter_le _ _).trans (isAmpSet_card_le hA)
      have hcardR : ((Lset.filter (fun ℓ => 1 ∣ ℓ ∧ 1 ∣ ℓ)).card : ℝ) ≤ 2 * (L : ℝ) := by
        exact_mod_cast hcard
      have hden : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hden]
      linarith only [hcardR]
    · subst hp1
      have hqL : q ∈ Lset := by
        rcases Finset.mem_union.mp hq with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) hq1
      have hq_info := hA.2 q hqL
      have hq_prime : q.Prime := by
        rcases hq_info.2.2 with h | h
        · exact absurd h hq1
        · exact h
      have hsub : Lset.filter (fun ℓ => 1 ∣ ℓ ∧ q ∣ ℓ) ⊆ {q} := by
        intro ℓ hℓ
        obtain ⟨hℓL, _, hqℓ⟩ := Finset.mem_filter.mp hℓ
        rw [Finset.mem_singleton]
        rcases (hA.2 ℓ hℓL).2.2 with rfl | hℓp
        · exact absurd (Nat.dvd_one.mp hqℓ) hq_prime.ne_one
        · exact ((Nat.prime_dvd_prime_iff_eq hq_prime hℓp).mp hqℓ).symm
      have hcard : ((Lset.filter (fun ℓ => 1 ∣ ℓ ∧ q ∣ ℓ)).card : ℝ) ≤ 1 := by
        have hle : (Lset.filter (fun ℓ => 1 ∣ ℓ ∧ q ∣ ℓ)).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        exact_mod_cast hle
      have hsum_le : ((1 + q : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by
        have : 1 + q ≤ 4 * L := by omega
        exact_mod_cast this
      have hsum_pos : (0 : ℝ) < ((1 + q : ℕ) : ℝ) := by positivity
      exact hcard.trans ((le_div_iff₀ hsum_pos).mpr (by linarith only [hsum_le]))
  · have hpL : p ∈ Lset := by
      rcases Finset.mem_union.mp hp with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h) hp1
    have hp_info := hA.2 p hpL
    have hp_prime : p.Prime := by
      rcases hp_info.2.2 with h | h
      · exact absurd h hp1
      · exact h
    have hsub : Lset.filter (fun ℓ => p ∣ ℓ ∧ q ∣ ℓ) ⊆ {p} := by
      intro ℓ hℓ
      obtain ⟨hℓL, hpℓ, _⟩ := Finset.mem_filter.mp hℓ
      rw [Finset.mem_singleton]
      rcases (hA.2 ℓ hℓL).2.2 with rfl | hℓp
      · exact absurd (Nat.dvd_one.mp hpℓ) hp_prime.ne_one
      · exact ((Nat.prime_dvd_prime_iff_eq hp_prime hℓp).mp hpℓ).symm
    have hcard : ((Lset.filter (fun ℓ => p ∣ ℓ ∧ q ∣ ℓ)).card : ℝ) ≤ 1 := by
      have hle : (Lset.filter (fun ℓ => p ∣ ℓ ∧ q ∣ ℓ)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      exact_mod_cast hle
    have hq_le : q ≤ 2 * L := by
      by_cases heq : p = q
      · omega
      · rcases hpq heq with h | h
        · exact absurd h hp1
        · omega
    have hsum_le : ((p + q : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by
      have : p + q ≤ 4 * L := by omega
      exact_mod_cast this
    have hsum_pos : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by
      have : 1 ≤ p + q := by omega
      exact_mod_cast this
    exact hcard.trans ((le_div_iff₀ hsum_pos).mpr (by linarith only [hsum_le]))

private lemma mem_innerSet_iff
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ} :
    (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ↔
      ℓ₁ ∈ Lset ∧ ℓ₂ ∈ Lset ∧ d ∈ dRange (dMax L M N / (q₁ * p₂)) ∧
      p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁ ∧ p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂ ∧
      Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁' * n₂') ∧
      Nat.Coprime ℓ₁ ℓ₂ ∧
      validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d := by
  classical
  unfold innerSet
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma sum_ite_one_le_indicator {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] (Q : Prop) [Decidable Q]
    (himp : ∀ x ∈ s, P x → Q)
    (huniq : ∀ x ∈ s, ∀ y ∈ s, P x → P y → x = y) :
    (∑ x ∈ s, if P x then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hex : ∃ x ∈ s, P x
  · obtain ⟨x₀, hx₀, hPx₀⟩ := hex
    have hQ : Q := himp x₀ hx₀ hPx₀
    rw [ite_eq_left_iff.mpr (fun h => absurd hQ h)]
    have heq : (∑ x ∈ s, if P x then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single x₀]
      · exact ite_eq_left_iff.mpr (fun h => absurd hPx₀ h)
      · intro y hy hne
        exact ite_eq_right_iff.mpr (fun hPy => absurd (huniq y hy x₀ hx₀ hPy hPx₀) hne)
      · intro hnot; exact absurd hx₀ hnot
    exact le_of_eq heq
  · push Not at hex
    have hzero : (∑ x ∈ s, if P x then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => ite_eq_right_iff.mpr (fun hPx => absurd hPx (hex x hx))
    rw [hzero]
    split_ifs <;> norm_num

private lemma deltaVal_swap (p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) (d d' : ℤ) (a₁ a₁' a₂ : ℕ) :
    deltaVal p₂ q₁ ℓ₁' ℓ₂' ℓ₁ ℓ₂ d' d a₁' a₁ a₂ =
      - deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ := by
  unfold deltaVal
  ring

private lemma norm_tbTerm_le (b p₁ p₂ q₁ q₂ n₁' n₂' : ℕ)
    (u u' : ℕ × ℕ × ℤ) (a₁ a₁' a₂ : ℕ) (ϑ : ℤ) (lam : ℝ) (ν : ℕ → ℂ) :
    ‖tbTerm b p₁ p₂ q₁ q₂ n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν‖ ≤
      (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 := by
  unfold tbTerm
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_eC, mul_one]
  nlinarith only [sq_nonneg (‖ν a₁‖ - ‖ν a₁'‖)]

private lemma coprime_d_natAbs_of_innerSet
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c) :
    Nat.Coprime d.natAbs (ℓ₁ / q₁) ∧ Nat.Coprime d.natAbs (ℓ₂ / p₂) := by
  obtain ⟨_, _, _, hp1, hq1, hp2, hq2, hcop_all, hcop12, hv⟩ := mem_innerSet_iff.mp hu
  have hd_dvd : d ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ := hv.2.1
  have h1_dvd : ℓ₁ / q₁ ∣ ℓ₁ := Nat.div_dvd_of_dvd hq1
  have h2_dvd : ℓ₂ / p₂ ∣ ℓ₂ := Nat.div_dvd_of_dvd hp2
  have hcop_l1_n2 : Nat.Coprime ℓ₁ n₂' :=
    (hcop_all.coprime_mul_left_right).coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)
  have hcop_l2_n1 : Nat.Coprime ℓ₂ n₁' :=
    ((hcop_all.coprime_mul_right_right).coprime_mul_left_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_n1_n2 : Nat.Coprime n₁' n₂' :=
    ((Finset.mem_filter.mp hn₂).2.coprime_mul_left_right).symm
  set X : ℕ := (ℓ₁ / q₁) * p₁ * n₁'
  set Y : ℕ := (ℓ₂ / p₂) * q₂ * n₂'
  have hcop_XY : Nat.Coprime X Y := by
    have c1 : Nat.Coprime ((ℓ₁ / q₁) * p₁) ((ℓ₂ / p₂) * q₂) :=
      ((hcop12.coprime_dvd_left h1_dvd).coprime_dvd_right h2_dvd).mul_right
        ((hcop12.coprime_dvd_left h1_dvd).coprime_dvd_right hq2) |>.mul_left
      (((hcop12.coprime_dvd_left hp1).coprime_dvd_right h2_dvd).mul_right
        ((hcop12.coprime_dvd_left hp1).coprime_dvd_right hq2))
    have c2 : Nat.Coprime ((ℓ₁ / q₁) * p₁) n₂' :=
      (hcop_l1_n2.coprime_dvd_left h1_dvd).mul_left (hcop_l1_n2.coprime_dvd_left hp1)
    have c3 : Nat.Coprime n₁' ((ℓ₂ / p₂) * q₂) :=
      (hcop_l2_n1.symm.coprime_dvd_right h2_dvd).mul_right (hcop_l2_n1.symm.coprime_dvd_right hq2)
    exact (c1.mul_right c2).mul_left (c3.mul_right hcop_n1_n2)
  have hd_sub : (d.natAbs : ℤ) ∣ (X : ℤ) - (Y : ℤ) :=
    (Int.natAbs_dvd.mpr dvd_rfl).trans hd_dvd
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd d.natAbs (ℓ₁ / q₁)
    have hg_d : (g : ℤ) ∣ (X : ℤ) - (Y : ℤ) :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans hd_sub
    have hg_X : g ∣ X := (Nat.gcd_dvd_right _ _).trans
      ((dvd_mul_right _ p₁).trans (dvd_mul_right _ n₁'))
    have hg_Y_int : (g : ℤ) ∣ (Y : ℤ) := by
      have h := dvd_sub (Int.natCast_dvd_natCast.mpr hg_X) hg_d
      simpa using h
    have hg_Y : g ∣ Y := Int.natCast_dvd_natCast.mp hg_Y_int
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hg_X hg_Y).trans (by rw [hcop_XY.gcd_eq_one]))
  · rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd d.natAbs (ℓ₂ / p₂)
    have hg_d : (g : ℤ) ∣ (X : ℤ) - (Y : ℤ) :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans hd_sub
    have hg_Y : g ∣ Y := (Nat.gcd_dvd_right _ _).trans
      ((dvd_mul_right _ q₂).trans (dvd_mul_right _ n₂'))
    have hg_X_int : (g : ℤ) ∣ (X : ℤ) := by
      have h := dvd_add hg_d (Int.natCast_dvd_natCast.mpr hg_Y)
      simpa using h
    have hg_X : g ∣ X := Int.natCast_dvd_natCast.mp hg_X_int
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hg_X hg_Y).trans (by rw [hcop_XY.gcd_eq_one]))

private lemma dvd_of_deltaVal_zero
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {d d' : ℤ}
    (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hcop_ll : Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (hdelta : deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0) :
    ℓ₁ ∣ a₂ * ℓ₁' ∧ ℓ₂ ∣ a₁ * ℓ₂' := by
  obtain ⟨_, _, _, _, hq1, hp2, _, _, _, _⟩ := mem_innerSet_iff.mp hu
  obtain ⟨_, _, _, _, hq1', hp2', _, _, _, _⟩ := mem_innerSet_iff.mp hu'
  obtain ⟨hcop_d1, hcop_d2⟩ := coprime_d_natAbs_of_innerSet hn₂ hu
  have h1_dvd : ℓ₁ / q₁ ∣ ℓ₁ * ℓ₁' := (Nat.div_dvd_of_dvd hq1).trans (dvd_mul_right _ _)
  have h1'_dvd : ℓ₁' / q₁ ∣ ℓ₁ * ℓ₁' := (Nat.div_dvd_of_dvd hq1').trans (dvd_mul_left _ _)
  have h2_dvd : ℓ₂ / p₂ ∣ ℓ₂ * ℓ₂' := (Nat.div_dvd_of_dvd hp2).trans (dvd_mul_right _ _)
  have h2'_dvd : ℓ₂' / p₂ ∣ ℓ₂ * ℓ₂' := (Nat.div_dvd_of_dvd hp2').trans (dvd_mul_left _ _)
  have hp2_dvd : p₂ ∣ ℓ₂ * ℓ₂' := hp2.trans (dvd_mul_right _ _)
  have hq1_dvd : q₁ ∣ ℓ₁ * ℓ₁' := hq1.trans (dvd_mul_right _ _)
  constructor
  · have hdivZ : ((ℓ₁ / q₁ : ℕ) : ℤ) ∣
        (a₂ : ℤ) * d * ((ℓ₁' / q₁ : ℕ) : ℤ) * ((ℓ₂ / p₂ : ℕ) : ℤ) *
          ((ℓ₂' / p₂ : ℕ) : ℤ) * (p₂ : ℤ) := by
      refine ⟨(a₂ : ℤ) * d' * ((ℓ₂ / p₂ : ℕ) : ℤ) * ((ℓ₂' / p₂ : ℕ) : ℤ) * (p₂ : ℤ) +
        (d * (a₁ : ℤ) * ((ℓ₂' / p₂ : ℕ) : ℤ) - d' * (a₁' : ℤ) * ((ℓ₂ / p₂ : ℕ) : ℤ)) *
          ((ℓ₁' / q₁ : ℕ) : ℤ) * (q₁ : ℤ), ?_⟩
      unfold deltaVal at hdelta
      linarith only [hdelta]
    have hdivN : ℓ₁ / q₁ ∣
        (a₂ * (ℓ₁' / q₁)) * (d.natAbs * (ℓ₂ / p₂) * (ℓ₂' / p₂) * p₂) := by
      have hna := Int.natAbs_dvd_natAbs.mpr hdivZ
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hna
      convert hna using 1
      ring
    have hcop_rem : Nat.Coprime (ℓ₁ / q₁) (d.natAbs * (ℓ₂ / p₂) * (ℓ₂' / p₂) * p₂) :=
      ((hcop_d1.symm.mul_right ((hcop_ll.coprime_dvd_left h1_dvd).coprime_dvd_right h2_dvd)).mul_right
        ((hcop_ll.coprime_dvd_left h1_dvd).coprime_dvd_right h2'_dvd)).mul_right
        ((hcop_ll.coprime_dvd_left h1_dvd).coprime_dvd_right hp2_dvd)
    have hq_div : ℓ₁ / q₁ ∣ a₂ * (ℓ₁' / q₁) := hcop_rem.dvd_of_dvd_mul_right hdivN
    have hmul := mul_dvd_mul_left q₁ hq_div
    rw [Nat.mul_div_cancel' hq1, ← mul_left_comm, Nat.mul_div_cancel' hq1'] at hmul
    exact hmul
  · have hdivZ : ((ℓ₂ / p₂ : ℕ) : ℤ) ∣
        d * (a₁ : ℤ) * ((ℓ₂' / p₂ : ℕ) : ℤ) * ((ℓ₁ / q₁ : ℕ) : ℤ) *
          ((ℓ₁' / q₁ : ℕ) : ℤ) * (q₁ : ℤ) := by
      refine ⟨(a₂ : ℤ) * (d * ((ℓ₁' / q₁ : ℕ) : ℤ) - d' * ((ℓ₁ / q₁ : ℕ) : ℤ)) *
          ((ℓ₂' / p₂ : ℕ) : ℤ) * (p₂ : ℤ) +
        d' * (a₁' : ℤ) * ((ℓ₁ / q₁ : ℕ) : ℤ) * ((ℓ₁' / q₁ : ℕ) : ℤ) * (q₁ : ℤ), ?_⟩
      unfold deltaVal at hdelta
      linarith only [hdelta]
    have hdivN : ℓ₂ / p₂ ∣
        (a₁ * (ℓ₂' / p₂)) * (d.natAbs * (ℓ₁ / q₁) * (ℓ₁' / q₁) * q₁) := by
      have hna := Int.natAbs_dvd_natAbs.mpr hdivZ
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hna
      convert hna using 1
      ring
    have hcop_rem : Nat.Coprime (ℓ₂ / p₂) (d.natAbs * (ℓ₁ / q₁) * (ℓ₁' / q₁) * q₁) :=
      ((hcop_d2.symm.mul_right ((hcop_ll.symm.coprime_dvd_left h2_dvd).coprime_dvd_right h1_dvd)).mul_right
        ((hcop_ll.symm.coprime_dvd_left h2_dvd).coprime_dvd_right h1'_dvd)).mul_right
        ((hcop_ll.symm.coprime_dvd_left h2_dvd).coprime_dvd_right hq1_dvd)
    have hp_div : ℓ₂ / p₂ ∣ a₁ * (ℓ₂' / p₂) := hcop_rem.dvd_of_dvd_mul_right hdivN
    have hmul := mul_dvd_mul_left p₂ hp_div
    rw [Nat.mul_div_cancel' hp2, ← mul_left_comm, Nat.mul_div_cancel' hp2'] at hmul
    exact hmul

private lemma a1'_unique_of_deltaVal_zero
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₁'' a₂ : ℕ} {d d' : ℤ}
    (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hd1 : deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
    (hd2 : deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁'' a₂ = 0) :
    a₁' = a₁'' := by
  have hpos := quadSet_pos hA hpq
  obtain ⟨hl1, hl2, _, _, hq1_dvd, hp2_dvd, _, _, _, _⟩ := mem_innerSet_iff.mp hu
  obtain ⟨hl1', _, _, _, hq1'_dvd, _, _, _, _, hv'⟩ := mem_innerSet_iff.mp hu'
  have hd'_ne : d' ≠ 0 := hv'.1
  have hlt1_pos : 0 < ℓ₁ / q₁ :=
    Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hl1) hq1_dvd) hpos.2.2.1
  have hlt1'_pos : 0 < ℓ₁' / q₁ :=
    Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hl1') hq1'_dvd) hpos.2.2.1
  have hlt2_pos : 0 < ℓ₂ / p₂ :=
    Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hl2) hp2_dvd) hpos.2.1
  have hdiff : d' * ((a₁' : ℤ) - (a₁'' : ℤ)) * ((ℓ₂ / p₂ : ℕ) : ℤ) *
      ((ℓ₁ / q₁ : ℕ) : ℤ) * ((ℓ₁' / q₁ : ℕ) : ℤ) * (q₁ : ℤ) = 0 := by
    unfold deltaVal at hd1 hd2
    linarith only [hd1, hd2]
  have hq1_ne : (q₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos.2.2.1)
  have hlt1_ne : ((ℓ₁ / q₁ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hlt1_pos.ne'
  have hlt1'_ne : ((ℓ₁' / q₁ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hlt1'_pos.ne'
  have hlt2_ne : ((ℓ₂ / p₂ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hlt2_pos.ne'
  have hsub : (a₁' : ℤ) - (a₁'' : ℤ) = 0 := by
    rcases mul_eq_zero.mp hdiff with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h hd'_ne
            · exact h
          · exact absurd h hlt2_ne
        · exact absurd h hlt1_ne
      · exact absurd h hlt1'_ne
    · exact absurd h hq1_ne
  omega

private lemma c_unique_of_innerSet
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c₁ c₂ ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hc₁ : c₁ ∈ cSet b q₁ p₂) (hc₂ : c₂ ∈ cSet b q₁ p₂)
    (hu₁ : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c₁)
    (hu₂ : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c₂) :
    c₁ = c₂ := by
  have hlt₁ : c₁ < b * q₁ * p₂ := Finset.mem_range.mp (Finset.mem_filter.mp hc₁).1
  have hlt₂ : c₂ < b * q₁ * p₂ := Finset.mem_range.mp (Finset.mem_filter.mp hc₂).1
  have hm₁ := (mem_innerSet_iff.mp hu₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hm₂ := (mem_innerSet_iff.mp hu₂).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmod : c₁ ≡ c₂ [MOD b * q₁ * p₂] := hm₁.symm.trans hm₂
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  exact hmod

private lemma mNum_ne_zero_of_validM
    {b η : ℕ} {M : ℝ} {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hv : validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d) :
    mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ ≠ 0 := by
  have hm := validM_mul_eq hv
  have hm_pos : 1 ≤ mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d := dyadic_pos hv.2.2.2.1
  have hne1 : ((mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d : ℕ) : ℤ) ≠ 0 := by omega
  rw [← hm]
  exact mul_ne_zero hne1 hv.1

private lemma mNum_natAbs_le
    {b L : ℕ} {N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℕ}
    (hN : 1 ≤ N) (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hℓ₁ : ℓ₁ ∈ Lset) (hℓ₂ : ℓ₂ ∈ Lset) :
    ((mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂).natAbs : ℝ) ≤ 2 * (L : ℝ) * N := by
  have hpos := quadSet_pos hA hpq
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hpos.1
  have hp2_ge1 : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hpos.2.1
  have hq1_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hpos.2.2.1
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hpos.2.2.2
  have hn1_le : (n₁' : ℝ) ≤ N / ((p₁ * p₂ : ℕ) : ℝ) :=
    dyadic_le (by positivity) (Finset.mem_filter.mp hn₁).1
  have hn2_le : (n₂' : ℝ) ≤ N / ((q₁ * q₂ : ℕ) : ℝ) :=
    dyadic_le (by positivity) (Finset.mem_filter.mp hn₂).1
  have hp1n1 : (p₁ : ℝ) * (n₁' : ℝ) ≤ N := by
    have h1 : (p₁ : ℝ) * (n₁' : ℝ) ≤ (p₁ : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hn1_le hp1_pos.le
    have h2 : (p₁ : ℝ) * (N / ((p₁ * p₂ : ℕ) : ℝ)) = N / (p₂ : ℝ) := by
      push_cast; field_simp [hp1_pos.ne']
    have h3 : N / (p₂ : ℝ) ≤ N := div_le_self (by linarith only [hN]) hp2_ge1
    linarith only [h1, h2, h3]
  have hq2n2 : (q₂ : ℝ) * (n₂' : ℝ) ≤ N := by
    have h1 : (q₂ : ℝ) * (n₂' : ℝ) ≤ (q₂ : ℝ) * (N / ((q₁ * q₂ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hn2_le hq2_pos.le
    have h2 : (q₂ : ℝ) * (N / ((q₁ * q₂ : ℕ) : ℝ)) = N / (q₁ : ℝ) := by
      push_cast; field_simp [hq2_pos.ne']
    have h3 : N / (q₁ : ℝ) ≤ N := div_le_self (by linarith only [hN]) hq1_ge1
    linarith only [h1, h2, h3]
  have hl1_le : ((ℓ₁ / q₁ : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
    have : ℓ₁ / q₁ ≤ 2 * L := (Nat.div_le_self ℓ₁ q₁).trans (hA.2 ℓ₁ hℓ₁).2.1
    exact_mod_cast this
  have hl2_le : ((ℓ₂ / p₂ : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
    have : ℓ₂ / p₂ ≤ 2 * L := (Nat.div_le_self ℓ₂ p₂).trans (hA.2 ℓ₂ hℓ₂).2.1
    exact_mod_cast this
  set x : ℕ := (ℓ₁ / q₁) * p₁ * n₁'
  set y : ℕ := (ℓ₂ / p₂) * q₂ * n₂'
  have hx_le : (x : ℝ) ≤ 2 * (L : ℝ) * N := by
    have hcast : (x : ℝ) = ((ℓ₁ / q₁ : ℕ) : ℝ) * ((p₁ : ℝ) * (n₁' : ℝ)) := by
      dsimp [x]; push_cast; ring
    rw [hcast]
    exact mul_le_mul hl1_le hp1n1 (by positivity) (by positivity)
  have hy_le : (y : ℝ) ≤ 2 * (L : ℝ) * N := by
    have hcast : (y : ℝ) = ((ℓ₂ / p₂ : ℕ) : ℝ) * ((q₂ : ℝ) * (n₂' : ℝ)) := by
      dsimp [y]; push_cast; ring
    rw [hcast]
    exact mul_le_mul hl2_le hq2n2 (by positivity) (by positivity)
  have hna_le : (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂).natAbs ≤ max x y := by
    unfold mNum
    change ((x : ℤ) - (y : ℤ)).natAbs ≤ max x y
    omega
  have hnaR : ((mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂).natAbs : ℝ) ≤ max (x : ℝ) (y : ℝ) := by
    exact_mod_cast hna_le
  exact hnaR.trans (max_le hx_le hy_le)

private lemma sum_signed_divisors_le (s : Finset ℤ) (k : ℤ)
    {C_div δ B : ℝ} (hC : 0 ≤ C_div) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((n.divisors).card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    (hkB : (k.natAbs : ℝ) ≤ B) :
    (∑ d ∈ s, if k ≠ 0 ∧ d ∣ k then (1 : ℝ) else 0) ≤ 2 * C_div * B ^ δ := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
    positivity
  · have hpos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
    have hsub : s.filter (fun d => k ≠ 0 ∧ d ∣ k) ⊆
        (k.natAbs.divisors).image (fun n : ℕ => (n : ℤ)) ∪
        (k.natAbs.divisors).image (fun n : ℕ => -(n : ℤ)) := by
      intro d hd
      have hdk : d ∣ k := (Finset.mem_filter.mp hd).2.2
      have hmem : d.natAbs ∈ k.natAbs.divisors :=
        Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hdk, Int.natAbs_ne_zero.mpr hk0⟩
      by_cases hnn : 0 ≤ d
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d.natAbs, hmem, Int.natAbs_of_nonneg hnn⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d.natAbs, hmem, by omega⟩)
    have hcard : (s.filter (fun d => k ≠ 0 ∧ d ∣ k)).card ≤ 2 * k.natAbs.divisors.card := by
      calc (s.filter (fun d => k ≠ 0 ∧ d ∣ k)).card
          ≤ ((k.natAbs.divisors).image (fun n : ℕ => (n : ℤ)) ∪
              (k.natAbs.divisors).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_le_card hsub
        _ ≤ ((k.natAbs.divisors).image (fun n : ℕ => (n : ℤ))).card +
              ((k.natAbs.divisors).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_union_le _ _
        _ ≤ k.natAbs.divisors.card + k.natAbs.divisors.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * k.natAbs.divisors.card := by omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcardR : ((s.filter (fun d => k ≠ 0 ∧ d ∣ k)).card : ℝ) ≤
        2 * (k.natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
    have hbound := hdiv k.natAbs hpos
    have hrpow : (k.natAbs : ℝ) ^ δ ≤ B ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hkB hδ
    have hstep : 2 * (C_div * (k.natAbs : ℝ) ^ δ) ≤ 2 * C_div * B ^ δ := by
      nlinarith only [hC, hrpow]
    linarith only [hcardR, hbound, hstep]

private lemma sum_nat_divisors_le (s : Finset ℕ) (m : ℕ) (hm : 1 ≤ m)
    {C_div δ B : ℝ} (hC : 0 ≤ C_div) (hδ : 0 ≤ δ)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((n.divisors).card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    (hmB : (m : ℝ) ≤ B) :
    (∑ ℓ ∈ s, if ℓ ∣ m then (1 : ℝ) else 0) ≤ C_div * B ^ δ := by
  have hsub : s.filter (fun ℓ => ℓ ∣ m) ⊆ m.divisors := by
    intro ℓ hℓ
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hℓ).2, by omega⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((s.filter (fun ℓ => ℓ ∣ m)).card : ℝ) ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hbound := hdiv m hm
  have hrpow : (m : ℝ) ^ δ ≤ B ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hmB hδ
  have hstep : C_div * (m : ℝ) ^ δ ≤ C_div * B ^ δ := mul_le_mul_of_nonneg_left hrpow hC
  exact hcard.trans (hbound.trans hstep)

private lemma ite_and4 (P₁ P₂ P₃ P₄ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃]
    [Decidable P₄] [Decidable (P₁ ∧ P₂ ∧ P₃ ∧ P₄)] :
    (if P₁ ∧ P₂ ∧ P₃ ∧ P₄ then (1 : ℝ) else 0) =
      ((if P₁ then (1 : ℝ) else 0) * (if P₂ then (1 : ℝ) else 0)) *
      (if P₃ then (1 : ℝ) else 0) * (if P₄ then (1 : ℝ) else 0) := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> by_cases h4 : P₄ <;>
    simp [h1, h2, h3, h4]

private lemma inner_c_a1'_bound
    {b η L : ℕ} {M N A : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' a₁ a₂ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} {d d' : ℤ}
    (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁') :
    (∑ c ∈ cSet b q₁ p₂, ∑ a₁' ∈ dyadic A,
      if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
          (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
          Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
          deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
      then (1 : ℝ) else 0) ≤
    if (ℓ₁ ∣ a₂ * ℓ₁' ∧ ℓ₂ ∣ a₁ * ℓ₂' ∧
        (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂) ∧
        (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂'))
    then 1 else 0 := by
  classical
  have h_a1' : ∀ c ∈ cSet b q₁ p₂,
      (∑ a₁' ∈ dyadic A,
        if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
            (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
            Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
            deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
        then (1 : ℝ) else 0) ≤
      if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
          (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
          ℓ₁ ∣ a₂ * ℓ₁' ∧ ℓ₂ ∣ a₁ * ℓ₂')
      then 1 else 0 := by
    intro c _
    refine sum_ite_one_le_indicator _ _ _ ?_ ?_
    · intro a₁' _ hP
      obtain ⟨hu, hu', hcop, hdel⟩ := hP
      obtain ⟨hd1, hd2⟩ := dvd_of_deltaVal_zero hn₂ hu hu' hcop hdel
      exact ⟨hu, hu', hd1, hd2⟩
    · intro x _ y _ hx hy
      exact a1'_unique_of_deltaVal_zero hA hpq hx.1 hx.2.1 hx.2.2.2 hy.2.2.2
  have h_c : (∑ c ∈ cSet b q₁ p₂,
      if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
          (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
          ℓ₁ ∣ a₂ * ℓ₁' ∧ ℓ₂ ∣ a₁ * ℓ₂')
      then (1 : ℝ) else 0) ≤
    if (ℓ₁ ∣ a₂ * ℓ₁' ∧ ℓ₂ ∣ a₁ * ℓ₂' ∧
        (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂) ∧
        (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂'))
    then 1 else 0 := by
    refine sum_ite_one_le_indicator _ _ _ ?_ ?_
    · intro c _ hQ
      obtain ⟨hu, hu', hd1, hd2⟩ := hQ
      have hv := (mem_innerSet_iff.mp hu).2.2.2.2.2.2.2.2.2
      have hv' := (mem_innerSet_iff.mp hu').2.2.2.2.2.2.2.2.2
      exact ⟨hd1, hd2, ⟨mNum_ne_zero_of_validM hv, hv.2.1⟩,
        ⟨mNum_ne_zero_of_validM hv', hv'.2.1⟩⟩
    · intro c₁ hc₁ c₂ hc₂ h1 h2
      exact c_unique_of_innerSet hc₁ hc₂ h1.1 h2.1
  exact (Finset.sum_le_sum h_a1').trans h_c

private lemma inner_sixfold_bound
    {b η L : ℕ} {M N A ε C_div : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' a₁ a₂ ℓ₁' ℓ₂' : ℕ}
    (hε : 0 < ε) (hC_pos : 0 < C_div)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((n.divisors).card : ℝ) ≤ C_div * (n : ℝ) ^ (ε / 4))
    (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (ha₁ : a₁ ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A)
    (hℓ₁' : ℓ₁' ∈ Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ))
    (hℓ₂' : ℓ₂' ∈ Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ)) :
    let L1 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ)
    let L2 := Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ)
    let DR := dRange (dMax L M N / (q₁ * p₂))
    ∑ ℓ₁ ∈ L1, ∑ ℓ₂ ∈ L2, ∑ d ∈ DR, ∑ d' ∈ DR,
      ∑ c ∈ cSet b q₁ p₂, ∑ a₁' ∈ dyadic A,
        (if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
            (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
            Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
            deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
         then (1 : ℝ) else 0) ≤
      4 * C_div ^ 4 * (2 * (L : ℝ) * N * A) ^ ε := by
  classical
  dsimp only
  set L1 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ)
  set L2 := Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ)
  set DR := dRange (dMax L M N / (q₁ * p₂))
  set B : ℝ := 2 * (L : ℝ) * N * A
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
  have hB_pos : 0 < B := by
    dsimp [B]; positivity
  have h2LN_le_B : 2 * (L : ℝ) * N ≤ B := by
    dsimp [B]
    have hnn : 0 ≤ 2 * (L : ℝ) * N := by positivity
    nlinarith only [hA_ge1, hnn]
  have hℓ₁'L : ℓ₁' ∈ Lset := (Finset.mem_filter.mp hℓ₁').1
  have hℓ₂'L : ℓ₂' ∈ Lset := (Finset.mem_filter.mp hℓ₂').1
  have hsum_le :
      (∑ ℓ₁ ∈ L1, ∑ ℓ₂ ∈ L2, ∑ d ∈ DR, ∑ d' ∈ DR,
        ∑ c ∈ cSet b q₁ p₂, ∑ a₁' ∈ dyadic A,
          if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
              (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
              Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
              deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
          then (1 : ℝ) else 0) ≤
      (∑ ℓ₁ ∈ L1, if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) *
      (∑ ℓ₂ ∈ L2, if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0) *
      (2 * C_div * B ^ (ε / 4)) * (2 * C_div * B ^ (ε / 4)) := by
    have hnum'_bound : (∑ d' ∈ DR,
        if (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂')
        then (1 : ℝ) else 0) ≤ 2 * C_div * B ^ (ε / 4) :=
      sum_signed_divisors_le DR (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂') hC_pos.le (by linarith only [hε])
        hB_pos.le hdiv ((mNum_natAbs_le hN hA hpq hn₁ hn₂ hℓ₁'L hℓ₂'L).trans h2LN_le_B)
    have h1 : ∀ ℓ₁ ∈ L1, ∀ ℓ₂ ∈ L2,
        (∑ d ∈ DR, ∑ d' ∈ DR,
          ∑ c ∈ cSet b q₁ p₂, ∑ a₁' ∈ dyadic A,
            if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
                (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
                Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
                deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
            then (1 : ℝ) else 0) ≤
        (if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) * (if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0) *
          (2 * C_div * B ^ (ε / 4)) * (2 * C_div * B ^ (ε / 4)) := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
      have hℓ₁L : ℓ₁ ∈ Lset := (Finset.mem_filter.mp hℓ₁).1
      have hℓ₂L : ℓ₂ ∈ Lset := (Finset.mem_filter.mp hℓ₂).1
      have hnum_bound : (∑ d ∈ DR,
          if (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂)
          then (1 : ℝ) else 0) ≤ 2 * C_div * B ^ (ε / 4) :=
        sum_signed_divisors_le DR (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂) hC_pos.le (by linarith only [hε])
          hB_pos.le hdiv ((mNum_natAbs_le hN hA hpq hn₁ hn₂ hℓ₁L hℓ₂L).trans h2LN_le_B)
      calc
        _ ≤ ∑ d ∈ DR, ∑ d' ∈ DR,
            if (ℓ₁ ∣ a₂ * ℓ₁' ∧ ℓ₂ ∣ a₁ * ℓ₂' ∧
                (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂) ∧
                (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂'))
            then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ =>
            inner_c_a1'_bound hA hpq hn₂
        _ = ∑ d ∈ DR, ∑ d' ∈ DR,
            ((if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) * (if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0)) *
            (if (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂)
              then (1 : ℝ) else 0) *
            (if (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂')
              then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ite_and4 _ _ _ _
        _ = (if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) * (if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0) *
            (∑ d ∈ DR, if (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂)
              then (1 : ℝ) else 0) *
            (∑ d' ∈ DR, if (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂')
              then (1 : ℝ) else 0) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) * (if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0) *
            (2 * C_div * B ^ (ε / 4)) * (2 * C_div * B ^ (ε / 4)) := by
          have hnn_ind : 0 ≤ (if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) *
              (if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have hnn_d' : 0 ≤ ∑ d' ∈ DR,
              if (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂')
              then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hm1 := mul_le_mul_of_nonneg_left hnum_bound hnn_ind
          exact mul_le_mul hm1 hnum'_bound hnn_d' (mul_nonneg hnn_ind (by positivity))
    calc
      _ ≤ ∑ ℓ₁ ∈ L1, ∑ ℓ₂ ∈ L2,
            (if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) * (if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0) *
              (2 * C_div * B ^ (ε / 4)) * (2 * C_div * B ^ (ε / 4)) :=
        Finset.sum_le_sum fun ℓ₁ hℓ₁ => Finset.sum_le_sum fun ℓ₂ hℓ₂ => h1 ℓ₁ hℓ₁ ℓ₂ hℓ₂
      _ = (∑ ℓ₁ ∈ L1, if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) *
          (∑ ℓ₂ ∈ L2, if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0) *
          (2 * C_div * B ^ (ε / 4)) * (2 * C_div * B ^ (ε / 4)) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hm1_pos : 1 ≤ a₂ * ℓ₁' := Nat.mul_pos (dyadic_pos ha₂) (isAmpSet_pos hA hℓ₁'L)
  have hm2_pos : 1 ≤ a₁ * ℓ₂' := Nat.mul_pos (dyadic_pos ha₁) (isAmpSet_pos hA hℓ₂'L)
  have hm1_le : ((a₂ * ℓ₁' : ℕ) : ℝ) ≤ B := by
    have ha2_le : (a₂ : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₂
    have hl1'_le : (ℓ₁' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₁' hℓ₁'L).2.1
    push_cast
    have hmul : (a₂ : ℝ) * (ℓ₁' : ℝ) ≤ A * (2 * (L : ℝ)) :=
      mul_le_mul ha2_le hl1'_le (Nat.cast_nonneg _) (by linarith only [hA_ge1])
    dsimp [B]
    have hnn : 0 ≤ 2 * (L : ℝ) * A := by positivity
    nlinarith only [hmul, hN, hnn]
  have hm2_le : ((a₁ * ℓ₂' : ℕ) : ℝ) ≤ B := by
    have ha1_le : (a₁ : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₁
    have hl2'_le : (ℓ₂' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₂' hℓ₂'L).2.1
    push_cast
    have hmul : (a₁ : ℝ) * (ℓ₂' : ℝ) ≤ A * (2 * (L : ℝ)) :=
      mul_le_mul ha1_le hl2'_le (Nat.cast_nonneg _) (by linarith only [hA_ge1])
    dsimp [B]
    have hnn : 0 ≤ 2 * (L : ℝ) * A := by positivity
    nlinarith only [hmul, hN, hnn]
  have hb1 : (∑ ℓ₁ ∈ L1, if ℓ₁ ∣ a₂ * ℓ₁' then (1 : ℝ) else 0) ≤ C_div * B ^ (ε / 4) :=
    sum_nat_divisors_le L1 (a₂ * ℓ₁') hm1_pos hC_pos.le (by linarith only [hε]) hdiv hm1_le
  have hb2 : (∑ ℓ₂ ∈ L2, if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0) ≤ C_div * B ^ (ε / 4) :=
    sum_nat_divisors_le L2 (a₁ * ℓ₂') hm2_pos hC_pos.le (by linarith only [hε]) hdiv hm2_le
  have hpow4 : (B ^ (ε / 4)) ^ 4 = B ^ ε := by
    rw [← Real.rpow_natCast (B ^ (ε / 4)) 4, ← Real.rpow_mul hB_pos.le]
    congr 1; ring
  have hprod : (C_div * B ^ (ε / 4)) * (C_div * B ^ (ε / 4)) *
      (2 * C_div * B ^ (ε / 4)) * (2 * C_div * B ^ (ε / 4)) = 4 * C_div ^ 4 * B ^ ε := by
    rw [← hpow4]; ring
  have hnn2 : 0 ≤ ∑ ℓ₂ ∈ L2, if ℓ₂ ∣ a₁ * ℓ₂' then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have h12 := mul_le_mul hb1 hb2 hnn2 (by positivity)
  have h123 := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ 2 * C_div * B ^ (ε / 4))
  have h1234 := mul_le_mul_of_nonneg_right h123 (by positivity : 0 ≤ 2 * C_div * B ^ (ε / 4))
  exact hsum_le.trans (h1234.trans (le_of_eq hprod))

private lemma sum_Q_inner_bound
    {b η L : ℕ} {M N A ε C_div : ℝ} {Lset : Finset ℕ} {ϑ : ℤ} {ν : ℕ → ℂ}
    {p₁ p₂ q₁ q₂ n₁' n₂' : ℕ}
    (hε : 0 < ε) (hC_pos : 0 < C_div)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((n.divisors).card : ℝ) ≤ C_div * (n : ℝ) ^ (ε / 4))
    (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hA : IsAmpSet L Lset)
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁') :
    (∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
      ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
      ∑ u' ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
      ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
            deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
        then ‖ν a₁‖ ^ 2 else 0) ≤
      (4 * C_div ^ 4 * (2 * (L : ℝ) * N * A) ^ ε) * (l2Norm (dyadic A) ν) ^ 2 *
        A * (4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ)) * (4 * (L : ℝ) / ((p₂ + q₂ : ℕ) : ℝ)) := by
  classical
  set L1 := Lset.filter (fun ℓ => p₁ ∣ ℓ ∧ q₁ ∣ ℓ)
  set L2 := Lset.filter (fun ℓ => p₂ ∣ ℓ ∧ q₂ ∣ ℓ)
  set DR := dRange (dMax L M N / (q₁ * p₂))
  set U0 := L1 ×ˢ L2 ×ˢ DR
  set S : ℕ → Finset (ℕ × ℕ × ℤ) := fun c => innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c
  have hS_sub : ∀ c, S c ⊆ U0 := by
    intro c u hu
    rcases u with ⟨ℓ₁, ℓ₂, d⟩
    obtain ⟨h1, h2, h3, hp1, hq1, hp2, hq2, _⟩ := mem_innerSet_iff.mp hu
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, hp1, hq1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h2, hp2, hq2⟩, h3⟩⟩
  have hS_eq : ∀ (c : ℕ) (f : (ℕ × ℕ × ℤ) → ℝ),
      ∑ u ∈ S c, f u = ∑ u ∈ U0, if u ∈ S c then f u else 0 := by
    intro c f
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun hu => ⟨hS_sub c hu, hu⟩, And.right⟩
  have hexp :
      (∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ S c, ∑ u' ∈ S c, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0) =
      ∑ a₂ ∈ dyadic A, ∑ ℓ₁' ∈ L1, ∑ ℓ₂' ∈ L2, ∑ a₁ ∈ dyadic A,
        ‖ν a₁‖ ^ 2 *
        (∑ ℓ₁ ∈ L1, ∑ ℓ₂ ∈ L2, ∑ d ∈ DR, ∑ d' ∈ DR,
          ∑ c ∈ cSet b q₁ p₂, ∑ a₁' ∈ dyadic A,
            if ((ℓ₁, ℓ₂, d) ∈ S c ∧ (ℓ₁', ℓ₂', d') ∈ S c ∧
                Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
                deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
            then (1 : ℝ) else 0) := by
    have h1 : ∀ c a₂,
        (∑ u ∈ S c, ∑ u' ∈ S c, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0) =
        ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (u ∈ S c ∧ u' ∈ S c ∧
              Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0 := by
      intro c a₂
      rw [hS_eq c]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ S c
      · rw [ite_eq_left_iff.mpr (fun h => absurd hu h), hS_eq c]
        refine Finset.sum_congr rfl fun u' _ => ?_
        by_cases hu' : u' ∈ S c
        · rw [ite_eq_left_iff.mpr (fun h => absurd hu' h)]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
          simp [hu, hu']
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hu')]
          exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hu']).symm
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hu)]
        exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hu]).symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_comm]
    have hmove :
        (∑ u ∈ U0, ∑ c ∈ cSet b q₁ p₂, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (u ∈ S c ∧ u' ∈ S c ∧
              Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0) =
        ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ u ∈ U0, ∑ c ∈ cSet b q₁ p₂, ∑ a₁' ∈ dyadic A,
          if (u ∈ S c ∧ u' ∈ S c ∧
              Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0 := by
      have ha : ∀ u ∈ U0,
          (∑ c ∈ cSet b q₁ p₂, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (u ∈ S c ∧ u' ∈ S c ∧
                Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁‖ ^ 2 else 0) =
          ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ c ∈ cSet b q₁ p₂, ∑ a₁' ∈ dyadic A,
            if (u ∈ S c ∧ u' ∈ S c ∧
                Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁‖ ^ 2 else 0 := by
        intro u _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => Finset.sum_comm
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => Finset.sum_comm
    rw [hmove]
    dsimp only [U0]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun ℓ₁' _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun ℓ₂' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_product]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁' _ => ?_
    split_ifs <;> ring
  rw [hexp]
  set K : ℝ := 4 * C_div ^ 4 * (2 * (L : ℝ) * N * A) ^ ε
  have hK_nn : 0 ≤ K := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
    dsimp [K]; positivity
  have houter_le :
      (∑ a₂ ∈ dyadic A, ∑ ℓ₁' ∈ L1, ∑ ℓ₂' ∈ L2, ∑ a₁ ∈ dyadic A,
        ‖ν a₁‖ ^ 2 *
        (∑ ℓ₁ ∈ L1, ∑ ℓ₂ ∈ L2, ∑ d ∈ DR, ∑ d' ∈ DR,
          ∑ c ∈ cSet b q₁ p₂, ∑ a₁' ∈ dyadic A,
            if ((ℓ₁, ℓ₂, d) ∈ S c ∧ (ℓ₁', ℓ₂', d') ∈ S c ∧
                Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
                deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
            then (1 : ℝ) else 0)) ≤
      ∑ a₂ ∈ dyadic A, ∑ ℓ₁' ∈ L1, ∑ ℓ₂' ∈ L2, ∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2 * K := by
    refine Finset.sum_le_sum fun a₂ ha₂ => Finset.sum_le_sum fun ℓ₁' hℓ₁' =>
      Finset.sum_le_sum fun ℓ₂' hℓ₂' => Finset.sum_le_sum fun a₁ ha₁ => ?_
    exact mul_le_mul_of_nonneg_left
      (inner_sixfold_bound hε hC_pos hdiv hN hA_ge1 hA hpq hn₁ hn₂ ha₁ ha₂ hℓ₁' hℓ₂')
      (sq_nonneg _)
  have houter_eval :
      (∑ a₂ ∈ dyadic A, ∑ ℓ₁' ∈ L1, ∑ ℓ₂' ∈ L2, ∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2 * K) =
      K * (l2Norm (dyadic A) ν) ^ 2 * ((dyadic A).card : ℝ) * (L1.card : ℝ) * (L2.card : ℝ) := by
    simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, l2Norm_sq]
    ring
  have hqp := Finset.mem_filter.mp hpq
  have hmem1 := (Finset.mem_product.mp hqp.1).1
  have hmem2 := (Finset.mem_product.mp (Finset.mem_product.mp hqp.1).2).1
  have hmem3 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hqp.1).2).2).1
  have hmem4 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hqp.1).2).2).2
  have hcardA : ((dyadic A).card : ℝ) ≤ A := dyadic_card_le (by linarith only [hA_ge1])
  have hcardL1 : (L1.card : ℝ) ≤ 4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ) :=
    card_Lset_dvd_le hA hmem1 hmem3 hqp.2.2.2.1
  have hcardL2 : (L2.card : ℝ) ≤ 4 * (L : ℝ) / ((p₂ + q₂ : ℕ) : ℝ) :=
    card_Lset_dvd_le hA hmem2 hmem4 hqp.2.2.2.2
  have hfac_nn : 0 ≤ K * (l2Norm (dyadic A) ν) ^ 2 := mul_nonneg hK_nn (sq_nonneg _)
  have hstep_A : K * (l2Norm (dyadic A) ν) ^ 2 * ((dyadic A).card : ℝ) ≤
      K * (l2Norm (dyadic A) ν) ^ 2 * A :=
    mul_le_mul_of_nonneg_left hcardA hfac_nn
  have hstep_L1 : K * (l2Norm (dyadic A) ν) ^ 2 * ((dyadic A).card : ℝ) * (L1.card : ℝ) ≤
      K * (l2Norm (dyadic A) ν) ^ 2 * A * (4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ)) :=
    mul_le_mul hstep_A hcardL1 (Nat.cast_nonneg _) (mul_nonneg hfac_nn (by linarith only [hA_ge1]))
  have hstep_L2 : K * (l2Norm (dyadic A) ν) ^ 2 * ((dyadic A).card : ℝ) * (L1.card : ℝ) * (L2.card : ℝ) ≤
      K * (l2Norm (dyadic A) ν) ^ 2 * A * (4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ)) *
        (4 * (L : ℝ) / ((p₂ + q₂ : ℕ) : ℝ)) :=
    mul_le_mul hstep_L1 hcardL2 (Nat.cast_nonneg _) (by
      have hL_nn : (0 : ℝ) ≤ 4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ) := by positivity
      exact mul_nonneg (mul_nonneg hfac_nn (by linarith only [hA_ge1])) hL_nn)
  exact houter_le.trans (by rw [houter_eval]; exact hstep_L2)

theorem sumVZero_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ) (ν : ℕ → ℂ)
        (p₁ p₂ q₁ q₂ : ℕ),
        1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 →
        IsAmpSet L Lset →
        (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ →
        ‖sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
          C * ((2 * (L : ℝ) * N * A) ^ ε) * (l2Norm (dyadic A) ν) ^ 2 *
            (A * (L : ℝ) ^ 2 * N ^ 2) /
              ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) *
                ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by
  classical
  obtain ⟨C_div, hC_pos, hdiv⟩ := divisor_bound (ε / 4) (by linarith only [hε])
  refine ⟨64 * C_div ^ 4, by positivity, ?_⟩
  intro b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ _hb _hη _hM hN hA_ge1 _hϑ hA hpq
  have htri :
      ‖sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
      ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
      ∑ n₂' ∈ n2Set b N q₁ q₂ n₁',
      ∑ c ∈ cSet b q₁ p₂,
      ∑ a₂ ∈ dyadic A,
      ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
      ∑ u' ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
      ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
            deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
        then ‖ν a₁‖ ^ 2 else 0 := by
    unfold sumVZero sumTbPred
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁' _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂' _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_)
    set S := innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c
    have hsym :
        (∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁'‖ ^ 2 else 0) =
        ∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
      have hiff :
          (Nat.Coprime (u'.1 * u.1) (u'.2.1 * u.2.1) ∧
            deltaVal p₂ q₁ u'.1 u'.2.1 u.1 u.2.1 u'.2.2 u.2.2 a₁' a₁ a₂ = 0) ↔
          (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
            deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0) := by
        rw [mul_comm u'.1 u.1, mul_comm u'.2.1 u.2.1, deltaVal_swap]
        simp
      simp [hiff]
    have hsplit :
        (∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 else 0) =
        ((∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁‖ ^ 2 else 0) +
         (∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁'‖ ^ 2 else 0)) / 2 := by
      simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
      split_ifs <;> ring
    have hfin :
        (∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 else 0) =
        ∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0 := by
      rw [hsplit, hsym]; ring
    calc
      _ ≤ ∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 else 0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁' _ => ?_)
        split_ifs with h1 h2 h2
        · exact norm_tbTerm_le b p₁ p₂ q₁ q₂ n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν
        · exfalso; exact h2 ⟨h1.1, h1.2.2⟩
        · rw [norm_zero]; positivity
        · rw [norm_zero]
      _ = _ := hfin
  set M0 : ℝ := (4 * C_div ^ 4 * (2 * (L : ℝ) * N * A) ^ ε) * (l2Norm (dyadic A) ν) ^ 2 *
    A * (4 * (L : ℝ) / ((p₁ + q₁ : ℕ) : ℝ)) * (4 * (L : ℝ) / ((p₂ + q₂ : ℕ) : ℝ))
  have hM0_nn : 0 ≤ M0 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
    dsimp [M0]; positivity
  have hsum_n :
      (∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
        ∑ n₂' ∈ n2Set b N q₁ q₂ n₁',
        ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
        ∑ u' ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0) ≤
      (N / ((p₁ : ℝ) * (p₂ : ℝ))) * (N / ((q₁ : ℝ) * (q₂ : ℝ))) * M0 := by
    have hcard_n1 : ((n1Set b N ϑ p₁ p₂).card : ℝ) ≤ N / ((p₁ : ℝ) * (p₂ : ℝ)) := by
      have hsub : (n1Set b N ϑ p₁ p₂).card ≤ (dyadic (N / ((p₁ * p₂ : ℕ) : ℝ))).card :=
        Finset.card_filter_le _ _
      have h1 : ((n1Set b N ϑ p₁ p₂).card : ℝ) ≤
          ((dyadic (N / ((p₁ * p₂ : ℕ) : ℝ))).card : ℝ) := by exact_mod_cast hsub
      have h2 := dyadic_card_le (X := N / ((p₁ * p₂ : ℕ) : ℝ)) (by positivity)
      exact h1.trans (h2.trans (le_of_eq (by push_cast; rfl)))
    have hcard_n2 : ∀ n₁' : ℕ, ((n2Set b N q₁ q₂ n₁').card : ℝ) ≤ N / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      intro n₁'
      have hsub : (n2Set b N q₁ q₂ n₁').card ≤ (dyadic (N / ((q₁ * q₂ : ℕ) : ℝ))).card :=
        Finset.card_filter_le _ _
      have h1 : ((n2Set b N q₁ q₂ n₁').card : ℝ) ≤
          ((dyadic (N / ((q₁ * q₂ : ℕ) : ℝ))).card : ℝ) := by exact_mod_cast hsub
      have h2 := dyadic_card_le (X := N / ((q₁ * q₂ : ℕ) : ℝ)) (by positivity)
      exact h1.trans (h2.trans (le_of_eq (by push_cast; rfl)))
    calc
      _ ≤ ∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ∑ _n₂' ∈ n2Set b N q₁ q₂ n₁', M0 :=
        Finset.sum_le_sum fun n₁' hn₁ => Finset.sum_le_sum fun n₂' hn₂ =>
          sum_Q_inner_bound hε hC_pos hdiv hN hA_ge1 hA hpq hn₁ hn₂
      _ = ∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ((n2Set b N q₁ q₂ n₁').card : ℝ) * M0 := by
        refine Finset.sum_congr rfl fun n₁' _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _n₁' ∈ n1Set b N ϑ p₁ p₂, (N / ((q₁ : ℝ) * (q₂ : ℝ))) * M0 :=
        Finset.sum_le_sum fun n₁' _ => mul_le_mul_of_nonneg_right (hcard_n2 n₁') hM0_nn
      _ = ((n1Set b N ϑ p₁ p₂).card : ℝ) * ((N / ((q₁ : ℝ) * (q₂ : ℝ))) * M0) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N / ((p₁ : ℝ) * (p₂ : ℝ))) * ((N / ((q₁ : ℝ) * (q₂ : ℝ))) * M0) :=
        mul_le_mul_of_nonneg_right hcard_n1 (mul_nonneg (by positivity) hM0_nn)
      _ = (N / ((p₁ : ℝ) * (p₂ : ℝ))) * (N / ((q₁ : ℝ) * (q₂ : ℝ))) * M0 := by ring
  have heq_rhs :
      (N / ((p₁ : ℝ) * (p₂ : ℝ))) * (N / ((q₁ : ℝ) * (q₂ : ℝ))) * M0 =
      64 * C_div ^ 4 * ((2 * (L : ℝ) * N * A) ^ ε) * (l2Norm (dyadic A) ν) ^ 2 *
        (A * (L : ℝ) ^ 2 * N ^ 2) /
          ((p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) *
            ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by
    dsimp [M0]
    ring
  exact htri.trans (hsum_n.trans (le_of_eq heq_rhs))

end BettinChandee
