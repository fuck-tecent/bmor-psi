import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagSetup
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagUStarHelpers
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagUStarKloosterman

open Finset BigOperators

namespace BettinChandee

/-! Part 5: Eliminating `c`, Counting `(u_gcd, u, u')`, and `sumUStarNonzero_bound` -/

private lemma c_congruence_of_nonempty
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hAmp : IsAmpSet L Lset)
    (hn₁ : n₁' ∈ n1Set b N ϑ 1 1)
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (hne : (n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')).Nonempty) :
    let A_c : ℤ := (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d'
    let B_ℓ : ℤ := (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₁' : ℤ)
    let u_gcd := Nat.gcd A_c.natAbs b
    A_c ≠ 0 ∧ u_gcd ∈ b.divisors ∧ u_gcd ≤ 4 * L * dMax L M N ∧
    Nat.Coprime ℓ₁ ℓ₂ ∧ Nat.Coprime ℓ₁' ℓ₂' ∧
    Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₂' u_gcd ∧
    (u_gcd : ℤ) ∣ A_c ∧ (u_gcd : ℤ) ∣ B_ℓ ∧
    A_c * (c : ℤ) ≡ B_ℓ * (n₁' : ℤ) [ZMOD (b : ℤ)] := by
  dsimp only
  obtain ⟨n₂'₀, hn₂'₀⟩ := hne
  obtain ⟨hn₂'₀_set, hu₀, hu'₀⟩ := Finset.mem_filter.mp hn₂'₀
  obtain ⟨hℓ1, hℓ2, hd_mem, _, _, _, _, hcop_u₀, hc12, hv₀⟩ := mem_innerSet_iff_ustar.mp hu₀
  obtain ⟨hℓ1', hℓ2', hd'_mem, _, _, _, _, hcop_u'₀, hc12', hv'₀⟩ := mem_innerSet_iff_ustar.mp hu'₀
  obtain ⟨_, _, hn₁_cop⟩ := Finset.mem_filter.mp hn₁
  have hup := uCase_props hAmp hℓ1 hℓ2 hℓ1' hℓ2' hc12 hc12' hnc
  have hne22' : ℓ₂ ≠ ℓ₂' := hup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcmd0 := coprime_md_of_innerSet_one hn₂'₀_set hu₀
  have hcmd'0 := coprime_md_of_innerSet_one hn₂'₀_set hu'₀
  set A_c : ℤ := (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d'
  set B_ℓ : ℤ := (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₁' : ℤ)
  set u_gcd := Nat.gcd A_c.natAbs b
  have hAc_ne : A_c ≠ 0 := by
    intro h0
    have heq : (ℓ₂' : ℤ) * d = (ℓ₂ : ℤ) * d' := sub_eq_zero.mp h0
    have hna : ℓ₂' * d.natAbs = ℓ₂ * d'.natAbs := by
      have := congrArg Int.natAbs heq
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    have hc_d_l2 : Nat.Coprime d.natAbs ℓ₂ :=
      hcmd0.2.coprime_dvd_right ((dvd_mul_right ℓ₂ n₂'₀).trans (dvd_mul_left _ _))
    have hc_d'_l2' : Nat.Coprime d'.natAbs ℓ₂' :=
      hcmd'0.2.coprime_dvd_right ((dvd_mul_right ℓ₂' n₂'₀).trans (dvd_mul_left _ _))
    have hdvd1 : ℓ₂ ∣ ℓ₂' := hc_d_l2.symm.dvd_of_dvd_mul_right ⟨d'.natAbs, hna⟩
    have hdvd2 : ℓ₂' ∣ ℓ₂ := hc_d'_l2'.symm.dvd_of_dvd_mul_right ⟨d.natAbs, hna.symm⟩
    exact hne22' (Nat.dvd_antisymm hdvd1 hdvd2)
  have hu_dvd_b : u_gcd ∣ b := Nat.gcd_dvd_right _ _
  have hu_mem : u_gcd ∈ b.divisors := Nat.mem_divisors.mpr ⟨hu_dvd_b, by omega⟩
  have hu_le : u_gcd ≤ 4 * L * dMax L M N := by
    have hpos : 1 ≤ A_c.natAbs := Int.natAbs_pos.mpr hAc_ne
    have h1 : u_gcd ≤ A_c.natAbs := Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)
    have hd_le : d.natAbs ≤ dMax L M N := by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1
      simp only [mul_one, Nat.div_one] at hI; omega
    have hd'_le : d'.natAbs ≤ dMax L M N := by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd'_mem).1
      simp only [mul_one, Nat.div_one] at hI; omega
    have hl2_le : ℓ₂ ≤ 2 * L := (hAmp.2 ℓ₂ hℓ2).2.1
    have hl2'_le : ℓ₂' ≤ 2 * L := (hAmp.2 ℓ₂' hℓ2').2.1
    have hna_le : A_c.natAbs ≤ ℓ₂' * d.natAbs + ℓ₂ * d'.natAbs := by
      dsimp only [A_c]
      have hsub := Int.natAbs_sub_le ((ℓ₂' : ℤ) * d) ((ℓ₂ : ℤ) * d')
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hsub
    have hmul : ℓ₂' * d.natAbs + ℓ₂ * d'.natAbs ≤ 4 * L * dMax L M N := by
      have t1 : ℓ₂' * d.natAbs ≤ (2 * L) * dMax L M N := Nat.mul_le_mul hl2'_le hd_le
      have t2 : ℓ₂ * d'.natAbs ≤ (2 * L) * dMax L M N := Nat.mul_le_mul hl2_le hd'_le
      calc ℓ₂' * d.natAbs + ℓ₂ * d'.natAbs
          ≤ (2 * L) * dMax L M N + (2 * L) * dMax L M N := add_le_add t1 t2
        _ = 4 * L * dMax L M N := by ring
    exact h1.trans (hna_le.trans hmul)
  have hcop_l2_b : Nat.Coprime ℓ₂ b :=
    (hcop_u₀.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_l2'_b : Nat.Coprime ℓ₂' b :=
    (hcop_u'₀.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left (dvd_mul_left ℓ₂' ℓ₁')
  have hcop_l2_u : Nat.Coprime ℓ₂ u_gcd := hcop_l2_b.coprime_dvd_right hu_dvd_b
  have hcop_l2'_u : Nat.Coprime ℓ₂' u_gcd := hcop_l2'_b.coprime_dvd_right hu_dvd_b
  have hu_dvd_Ac : (u_gcd : ℤ) ∣ A_c := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  -- Congruence A_c * c ≡ B_ℓ * n₁' [ZMOD b]
  set m₀ := mNat 1 1 1 1 n₁' n₂'₀ ℓ₁ ℓ₂ d
  set m'₀ := mNat 1 1 1 1 n₁' n₂'₀ ℓ₁' ℓ₂' d'
  have hm0_eq : (m₀ : ℤ) * d = (ℓ₁ : ℤ) * (n₁' : ℤ) - (ℓ₂ : ℤ) * (n₂'₀ : ℤ) := by
    have h := validM_mul_eq hv₀; unfold mNum at h; simpa only [Nat.div_one, mul_one, Nat.cast_mul] using h
  have hm'0_eq : (m'₀ : ℤ) * d' = (ℓ₁' : ℤ) * (n₁' : ℤ) - (ℓ₂' : ℤ) * (n₂'₀ : ℤ) := by
    have h := validM_mul_eq hv'₀; unfold mNum at h; simpa only [Nat.div_one, mul_one, Nat.cast_mul] using h
  have helim : (ℓ₂' : ℤ) * (m₀ : ℤ) * d - (ℓ₂ : ℤ) * (m'₀ : ℤ) * d' = B_ℓ * (n₁' : ℤ) := by
    dsimp only [B_ℓ]
    linear_combination (ℓ₂' : ℤ) * hm0_eq - (ℓ₂ : ℤ) * hm'0_eq
  have hm0_c : (m₀ : ℤ) ≡ (c : ℤ) [ZMOD (b : ℤ)] := by
    have h : m₀ ≡ c [MOD b * 1 * 1] := hv₀.2.2.2.2.2
    exact Int.natCast_modEq_iff.mpr (by simpa only [mul_one] using h)
  have hm'0_c : (m'₀ : ℤ) ≡ (c : ℤ) [ZMOD (b : ℤ)] := by
    have h : m'₀ ≡ c [MOD b * 1 * 1] := hv'₀.2.2.2.2.2
    exact Int.natCast_modEq_iff.mpr (by simpa only [mul_one] using h)
  have hcong : A_c * (c : ℤ) ≡ B_ℓ * (n₁' : ℤ) [ZMOD (b : ℤ)] := by
    rw [← helim]
    have h1 := ((hm0_c.symm.mul_left (ℓ₂' : ℤ)).mul_right d).sub
      ((hm'0_c.symm.mul_left (ℓ₂ : ℤ)).mul_right d')
    convert h1 using 1; dsimp only [A_c]; ring
  have hu_dvd_Bl : (u_gcd : ℤ) ∣ B_ℓ := by
    have h1 : A_c * (c : ℤ) ≡ B_ℓ * (n₁' : ℤ) [ZMOD (u_gcd : ℤ)] :=
      hcong.of_dvd (Int.natCast_dvd_natCast.mpr hu_dvd_b)
    have h2 : (u_gcd : ℤ) ∣ B_ℓ * (n₁' : ℤ) - A_c * (c : ℤ) := Int.modEq_iff_dvd.mp h1
    have h3 : (u_gcd : ℤ) ∣ B_ℓ * (n₁' : ℤ) := by
      have h4 := dvd_add h2 (dvd_mul_of_dvd_left hu_dvd_Ac (c : ℤ))
      simpa using h4
    have hcop_n1_u : Nat.Coprime n₁' u_gcd :=
      (hn₁_cop.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_right hu_dvd_b
    rw [Int.natCast_dvd] at h3 ⊢
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
    exact hcop_n1_u.symm.dvd_of_dvd_mul_right h3
  exact ⟨hAc_ne, hu_mem, hu_le, hc12, hc12', hcop_l2_u, hcop_l2'_u, hu_dvd_Ac, hu_dvd_Bl, hcong⟩

private lemma card_c_congruence_le {b : ℕ} (hb : 1 ≤ b) (A_c B_c : ℤ) :
    ((cSet b 1 1).filter (fun c : ℕ => A_c * (c : ℤ) ≡ B_c [ZMOD (b : ℤ)])).card ≤
      Nat.gcd A_c.natAbs b := by
  set S := (cSet b 1 1).filter (fun c : ℕ => A_c * (c : ℤ) ≡ B_c [ZMOD (b : ℤ)])
  set u := Nat.gcd A_c.natAbs b
  have hu_pos : 1 ≤ u := Nat.gcd_pos_of_pos_right _ hb
  by_cases hS : S.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hS
    have hc₀_mod : A_c * (c₀ : ℤ) ≡ B_c [ZMOD (b : ℤ)] := (Finset.mem_filter.mp hc₀).2
    set q := b / u
    have huq : u * q = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right A_c.natAbs b)
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) hu_pos
    have hmod_q : ∀ c ∈ S, c % q = c₀ % q := by
      intro c hc
      have hc_mod : A_c * (c : ℤ) ≡ B_c [ZMOD (b : ℤ)] := (Finset.mem_filter.mp hc).2
      have hdiff : (b : ℤ) ∣ A_c * ((c : ℤ) - (c₀ : ℤ)) := by
        have h1 := Int.modEq_iff_dvd.mp (hc₀_mod.trans hc_mod.symm)
        convert h1 using 1; ring
      have hna : b ∣ A_c.natAbs * ((c : ℤ) - (c₀ : ℤ)).natAbs := by
        have := Int.natCast_dvd.mp hdiff; rwa [Int.natAbs_mul] at this
      have hdiv_u : u * q ∣ u * ((A_c.natAbs / u) * ((c : ℤ) - (c₀ : ℤ)).natAbs) := by
        rw [huq, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]; exact hna
      have hq_dvd_mul : q ∣ (A_c.natAbs / u) * ((c : ℤ) - (c₀ : ℤ)).natAbs :=
        (mul_dvd_mul_iff_left (by omega : u ≠ 0)).mp hdiv_u
      have hcop_q : Nat.Coprime (A_c.natAbs / u) q := Nat.coprime_div_gcd_div_gcd hu_pos
      have hq_dvd : q ∣ ((c : ℤ) - (c₀ : ℤ)).natAbs := hcop_q.symm.dvd_of_dvd_mul_left hq_dvd_mul
      have hZ : (c : ℤ) ≡ (c₀ : ℤ) [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr (dvd_neg.mp (by convert Int.natCast_dvd.mpr hq_dvd using 1; ring))
      exact Int.natCast_modEq_iff.mp hZ
    have hcard : S.card ≤ (Finset.range u).card := by
      refine Finset.card_le_card_of_injOn (fun c => c / q) ?_ ?_
      · intro c hc
        have hc_lt : c < b := by
          have h := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
          simpa only [mul_one] using h
        rw [Finset.mem_coe, Finset.mem_range]
        exact (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [huq]; exact hc_lt)
      · intro c₁ hc₁ c₂ hc₂ hdiv
        dsimp only at hdiv
        have h1 : c₁ = q * (c₁ / q) + c₁ % q := (Nat.div_add_mod c₁ q).symm
        have h2 : c₂ = q * (c₂ / q) + c₂ % q := (Nat.div_add_mod c₂ q).symm
        rw [h1, h2, hdiv, hmod_q c₁ hc₁, hmod_q c₂ hc₂]
    simpa only [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _

private lemma card_dRange_mod_le {D u a : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime a u) (rhs : ℤ) :
    ((dRange D).filter (fun d : ℤ => (u : ℤ) ∣ (a : ℤ) * d - rhs)).card ≤ 2 * D / u + 1 := by
  set S := (dRange D).filter (fun d : ℤ => (u : ℤ) ∣ (a : ℤ) * d - rhs)
  by_cases hS : S.Nonempty
  · set d₀ := S.min' hS
    have hd₀_mem : d₀ ∈ S := S.min'_mem hS
    have hd₀_lo : -(D : ℤ) ≤ d₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd₀_mem).1).1).1
    have hd₀_dvd : (u : ℤ) ∣ (a : ℤ) * d₀ - rhs := (Finset.mem_filter.mp hd₀_mem).2
    have hcard : S.card ≤ (Finset.range (2 * D / u + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun d : ℤ => ((d - d₀) / (u : ℤ)).toNat) ?_ ?_
      · intro d hd
        have hd_hi : d ≤ (D : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).2
        have hd_ge : d₀ ≤ d := S.min'_le d hd
        have hsub_le : (d - d₀).toNat ≤ 2 * D := by omega
        have hdiv_le : ((d - d₀) / (u : ℤ)).toNat ≤ 2 * D / u := by
          have h1 : (d - d₀) / (u : ℤ) = (((d - d₀).toNat / u : ℕ) : ℤ) := by
            have hnn : 0 ≤ d - d₀ := by omega
            conv_lhs => rw [← Int.toNat_of_nonneg hnn]
            exact (Int.natCast_ediv (d - d₀).toNat u).symm
          rw [h1, Int.toNat_natCast]
          exact Nat.div_le_div_right hsub_le
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp only
        omega
      · intro d₁ hd₁ d₂ hd₂ hq
        dsimp only at hq
        have hdvd_diff : ∀ d ∈ S, (u : ℤ) ∣ d - d₀ := fun d hd => by
          have h1 : (u : ℤ) ∣ (a : ℤ) * (d - d₀) := by
            have h2 := dvd_sub (Finset.mem_filter.mp hd).2 hd₀_dvd
            convert h2 using 1; ring
          rw [Int.natCast_dvd] at h1 ⊢
          rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
          exact hcop.symm.dvd_of_dvd_mul_left h1
        have h1_ge : d₀ ≤ d₁ := S.min'_le d₁ hd₁
        have h2_ge : d₀ ≤ d₂ := S.min'_le d₂ hd₂
        have hu_pos : (0 : ℤ) < (u : ℤ) := by omega
        have hq1_nn : 0 ≤ (d₁ - d₀) / (u : ℤ) := Int.ediv_nonneg (by omega) hu_pos.le
        have hq2_nn : 0 ≤ (d₂ - d₀) / (u : ℤ) := Int.ediv_nonneg (by omega) hu_pos.le
        have hq_int : (d₁ - d₀) / (u : ℤ) = (d₂ - d₀) / (u : ℤ) := by
          rw [← Int.toNat_of_nonneg hq1_nn, ← Int.toNat_of_nonneg hq2_nn, hq]
        have heq1 : (u : ℤ) * ((d₁ - d₀) / (u : ℤ)) = d₁ - d₀ := Int.mul_ediv_cancel' (hdvd_diff d₁ hd₁)
        have heq2 : (u : ℤ) * ((d₂ - d₀) / (u : ℤ)) = d₂ - d₀ := Int.mul_ediv_cancel' (hdvd_diff d₂ hd₂)
        rw [hq_int] at heq1
        linarith only [heq1, heq2]
    simpa only [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _

private lemma card_Lset_mod_le {L u a : ℕ} {Lset : Finset ℕ}
    (hAmp : IsAmpSet L Lset) (_hu : 1 ≤ u) (hcop : Nat.Coprime a u) (rhs : ℤ) :
    (Lset.filter (fun ℓ : ℕ => (u : ℤ) ∣ (a : ℤ) * (ℓ : ℤ) - rhs)).card ≤ L / u + 1 := by
  set S := Lset.filter (fun ℓ : ℕ => (u : ℤ) ∣ (a : ℤ) * (ℓ : ℤ) - rhs)
  by_cases hS : S.Nonempty
  · set ℓ₀ := S.min' hS
    have hℓ₀_mem : ℓ₀ ∈ S := S.min'_mem hS
    have hℓ₀_lo : L ≤ ℓ₀ := (hAmp.2 ℓ₀ (Finset.mem_filter.mp hℓ₀_mem).1).1
    have hℓ₀_dvd : (u : ℤ) ∣ (a : ℤ) * (ℓ₀ : ℤ) - rhs := (Finset.mem_filter.mp hℓ₀_mem).2
    have hcard : S.card ≤ (Finset.range (L / u + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun ℓ : ℕ => (ℓ - ℓ₀) / u) ?_ ?_
      · intro ℓ hℓ
        have hℓ_hi : ℓ ≤ 2 * L := (hAmp.2 ℓ (Finset.mem_filter.mp hℓ).1).2.1
        have hdiv : (ℓ - ℓ₀) / u ≤ L / u := Nat.div_le_div_right (by omega)
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp only
        omega
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hq
        dsimp only at hq
        have hdvd_diff : ∀ ℓ ∈ S, u ∣ ℓ - ℓ₀ := fun ℓ hℓ => by
          have hge : ℓ₀ ≤ ℓ := S.min'_le ℓ hℓ
          have h1 : (u : ℤ) ∣ (a : ℤ) * ((ℓ - ℓ₀ : ℕ) : ℤ) := by
            have h2 := dvd_sub (Finset.mem_filter.mp hℓ).2 hℓ₀_dvd
            have hcast : ((ℓ - ℓ₀ : ℕ) : ℤ) = (ℓ : ℤ) - (ℓ₀ : ℤ) := Int.ofNat_sub hge
            rw [hcast]; convert h2 using 1; ring
          rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
          exact hcop.symm.dvd_of_dvd_mul_left h1
        have hge1 : ℓ₀ ≤ ℓ₁ := S.min'_le ℓ₁ hℓ₁
        have hge2 : ℓ₀ ≤ ℓ₂ := S.min'_le ℓ₂ hℓ₂
        have heq1 : u * ((ℓ₁ - ℓ₀) / u) = ℓ₁ - ℓ₀ := Nat.mul_div_cancel' (hdvd_diff ℓ₁ hℓ₁)
        have heq2 : u * ((ℓ₂ - ℓ₀) / u) = ℓ₂ - ℓ₀ := Nat.mul_div_cancel' (hdvd_diff ℓ₂ hℓ₂)
        rw [hq] at heq1
        omega
    simpa only [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _

private lemma card_dRange_le_ustar (D : ℕ) : ((dRange D).card : ℝ) ≤ 2 * (D : ℝ) := by
  have hsub : dRange D ⊆ (Finset.Icc 1 D).image (fun n : ℕ => (n : ℤ)) ∪
      (Finset.Icc 1 D).image (fun n : ℕ => -(n : ℤ)) := by
    intro d hd
    obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hd
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    by_cases hpos : 0 < d
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
  have hcard : (dRange D).card ≤ 2 * D := by
    calc (dRange D).card
        ≤ ((Finset.Icc 1 D).image (fun n : ℕ => (n : ℤ)) ∪
            (Finset.Icc 1 D).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 D).image (fun n : ℕ => (n : ℤ))).card +
            ((Finset.Icc 1 D).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 D).card + (Finset.Icc 1 D).card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * D := by simp; omega
  exact_mod_cast hcard

private lemma count_uu'_for_ugcd_le {L D₀ u_gcd : ℕ} {Lset : Finset ℕ}
    (hAmp : IsAmpSet L Lset) (hD₀ : 1 ≤ D₀) (hu : 1 ≤ u_gcd) (hu_le : u_gcd ≤ 4 * L * D₀) :
    let U_full := Lset ×ˢ Lset ×ˢ dRange D₀
    (u_gcd : ℝ) *
      (((U_full ×ˢ U_full).filter (fun p =>
        let u := p.1; let u' := p.2
        ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
        Nat.Coprime u.1 u.2.1 ∧ Nat.Coprime u'.1 u'.2.1 ∧
        Nat.Coprime u.2.1 u_gcd ∧ Nat.Coprime u'.2.1 u_gcd ∧
        (u_gcd : ℤ) ∣ (u'.2.1 : ℤ) * u.2.2 - (u.2.1 : ℤ) * u'.2.2 ∧
        (u_gcd : ℤ) ∣ (u'.2.1 : ℤ) * (u.1 : ℤ) - (u.2.1 : ℤ) * (u'.1 : ℤ))).card : ℝ) ≤
    192 * (L : ℝ) ^ 3 * (D₀ : ℝ) ^ 2 := by
  classical
  dsimp only
  set U_full := Lset ×ˢ Lset ×ˢ dRange D₀
  set DR := dRange D₀
  set P : (ℕ × ℕ × ℤ) × (ℕ × ℕ × ℤ) → Prop := fun p =>
    let u := p.1; let u' := p.2
    ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
    Nat.Coprime u.1 u.2.1 ∧ Nat.Coprime u'.1 u'.2.1 ∧
    Nat.Coprime u.2.1 u_gcd ∧ Nat.Coprime u'.2.1 u_gcd ∧
    (u_gcd : ℤ) ∣ (u'.2.1 : ℤ) * u.2.2 - (u.2.1 : ℤ) * u'.2.2 ∧
    (u_gcd : ℤ) ∣ (u'.2.1 : ℤ) * (u.1 : ℤ) - (u.2.1 : ℤ) * (u'.1 : ℤ)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAmp.1
  have hD1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
  have hu1 : (1 : ℝ) ≤ (u_gcd : ℝ) := by exact_mod_cast hu
  have hu_pos : (0 : ℝ) < (u_gcd : ℝ) := by linarith only [hu1]
  have hu_leR : (u_gcd : ℝ) ≤ 4 * (L : ℝ) * (D₀ : ℝ) := by exact_mod_cast hu_le
  have hcardL : (Lset.card : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast isAmpSet_card_le hAmp
  have hcardD : (DR.card : ℝ) ≤ 2 * (D₀ : ℝ) := card_dRange_le_ustar D₀
  have hd_cnt : ∀ ℓ₂ ℓ₂' : ℕ, ∀ d' : ℤ, Nat.Coprime ℓ₂' u_gcd →
      (∑ d ∈ DR, if (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d' then (1 : ℝ) else 0) ≤
        2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1 := by
    intro ℓ₂ ℓ₂' d' hcop
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ((DR.filter (fun d : ℤ => (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d')).card : ℝ) ≤
        ((2 * D₀ / u_gcd + 1 : ℕ) : ℝ) := by exact_mod_cast card_dRange_mod_le hu hcop ((ℓ₂ : ℤ) * d')
    have h2 : ((2 * D₀ / u_gcd : ℕ) : ℝ) ≤ 2 * (D₀ : ℝ) / (u_gcd : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      have : (2 * D₀ / u_gcd) * u_gcd ≤ 2 * D₀ := Nat.div_mul_le_self (2 * D₀) u_gcd
      exact_mod_cast this
    push_cast at h1; linarith only [h1, h2]
  have hL_cnt : ∀ a : ℕ, ∀ rhs : ℤ, Nat.Coprime a u_gcd →
      (∑ ℓ ∈ Lset, if (u_gcd : ℤ) ∣ (a : ℤ) * (ℓ : ℤ) - rhs then (1 : ℝ) else 0) ≤
        (L : ℝ) / (u_gcd : ℝ) + 1 := by
    intro a rhs hcop
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ((Lset.filter (fun ℓ : ℕ => (u_gcd : ℤ) ∣ (a : ℤ) * (ℓ : ℤ) - rhs)).card : ℝ) ≤
        ((L / u_gcd + 1 : ℕ) : ℝ) := by exact_mod_cast card_Lset_mod_le hAmp hu hcop rhs
    have h2 : ((L / u_gcd : ℕ) : ℝ) ≤ (L : ℝ) / (u_gcd : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      exact_mod_cast Nat.div_mul_le_self L u_gcd
    push_cast at h1; linarith only [h1, h2]
  -- Expand card as 6-fold sum and split into Cases C, A, B
  have hexp : (((U_full ×ˢ U_full).filter P).card : ℝ) ≤
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
        if (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) +
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
        if (ℓ₁ = ℓ₂' ∧ Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₂' u_gcd ∧
            (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) +
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
        if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) := by
    have hcard_sum : (((U_full ×ˢ U_full).filter P).card : ℝ) =
        ∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
          if P ((ℓ₁, ℓ₂, d), (ℓ₁', ℓ₂', d')) then (1 : ℝ) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      dsimp only [U_full]
      rw [Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_product]
      rfl
    rw [hcard_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ₁ h1 => Finset.sum_le_sum fun ℓ₂ h2 =>
      Finset.sum_le_sum fun ℓ₁' h1' => Finset.sum_le_sum fun ℓ₂' h2' =>
      Finset.sum_le_sum fun d' _ => Finset.sum_le_sum fun d _ => ?_
    by_cases hP : P ((ℓ₁, ℓ₂, d), (ℓ₁', ℓ₂', d'))
    · rw [ite_eq_left_iff.mpr (fun h => absurd hP h)]
      obtain ⟨hnc, hc12, hc12', hc2u, hc2'u, hdvd_d, hdvd_l⟩ := hP
      have hcases := not_coprime_mul_pair_cases hAmp h1 h2 h1' h2' hc12 hc12' hnc
      rcases hcases with ⟨heq, _⟩ | ⟨heq, _⟩
      · have hA_cond : ℓ₁ = ℓ₂' ∧ Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₂' u_gcd ∧
            (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d' := by
          refine ⟨heq, hc2u, hc2'u, ?_, hdvd_d⟩
          rw [← heq] at hdvd_l
          exact dvd_neg.mp (by convert hdvd_l using 1; ring)
        rw [ite_eq_left_iff.mpr (fun h => absurd hA_cond h)]
        split_ifs <;> norm_num
      · have hB_cond : ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d' := by
          refine ⟨heq, hc2'u, ?_, hdvd_d⟩
          rwa [heq] at hdvd_l
        rw [ite_eq_left_iff.mpr (fun h => absurd hB_cond h)]
        split_ifs <;> norm_num
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hP)]
      split_ifs <;> norm_num
  -- Bound the three sums (Case C, Case A, Case B)
  have hSumC :
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
        if (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) ≤
      (4 * (L : ℝ) ^ 2) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
    have hinner : ∀ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ,
        (∑ d' ∈ DR, ∑ d ∈ DR,
          if (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
              (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) ≤
        (if ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ then (1 : ℝ) else 0) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
      intro ℓ₁ ℓ₂ ℓ₁' ℓ₂'
      by_cases hC : ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂
      · rw [ite_eq_left_iff.mpr (fun h => absurd hC h), one_mul]
        by_cases hcop : Nat.Coprime ℓ₂' u_gcd
        · calc _ ≤ ∑ _d' ∈ DR, (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1) :=
                Finset.sum_le_sum fun d' _ => by
                  have hsim : (∑ d ∈ DR, if (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
                      (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) =
                      ∑ d ∈ DR, if (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d' then (1 : ℝ) else 0 :=
                    Finset.sum_congr rfl fun _ _ =>
                      if_congr ⟨fun h => h.2.2.2, fun h => ⟨hC.1, hC.2, hcop, h⟩⟩ rfl rfl
                  rw [hsim]; exact hd_cnt ℓ₂ ℓ₂' d' hcop
            _ = (DR.card : ℝ) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right hcardD (by positivity)
        · simp only [hcop, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]; positivity
      · have hzero : (∑ d' ∈ DR, ∑ d ∈ DR,
            if (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
                (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hC
        rw [hzero, ite_eq_right_iff.mpr (fun h => absurd h hC), zero_mul]
    calc _ ≤ (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
              if ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ then (1 : ℝ) else 0) *
            ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ℓ₁ _ => Finset.sum_le_sum fun ℓ₂ _ =>
            Finset.sum_le_sum fun ℓ₁' _ => Finset.sum_le_sum fun ℓ₂' _ => hinner ℓ₁ ℓ₂ ℓ₁' ℓ₂'
      _ ≤ (4 * (L : ℝ) ^ 2) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : ∀ ℓ₁ ∈ Lset, ∀ ℓ₂ ∈ Lset,
              (∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, if ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ then (1 : ℝ) else 0) ≤ 1 := by
            intro ℓ₁ _ ℓ₂ _
            calc _ ≤ ∑ ℓ₁' ∈ Lset, if ℓ₁' = ℓ₂ then (1 : ℝ) else 0 := by
                  refine Finset.sum_le_sum fun ℓ₁' _ => ?_
                  by_cases h2 : ℓ₁' = ℓ₂
                  · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
                    have hsub : Lset.filter (fun ℓ₂' => ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) ⊆ {ℓ₁} := fun x hx =>
                      Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2.1.symm
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
                    exact le_of_eq (Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.2 h2)
              _ ≤ 1 := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hsub : Lset.filter (fun ℓ₁' => ℓ₁' = ℓ₂) ⊆ {ℓ₂} := fun x hx =>
                    Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
                  exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
          calc _ ≤ ∑ _ℓ₁ ∈ Lset, ∑ _ℓ₂ ∈ Lset, (1 : ℝ) :=
                Finset.sum_le_sum fun ℓ₁ h1' => Finset.sum_le_sum fun ℓ₂ h2' => h1 ℓ₁ h1' ℓ₂ h2'
            _ = (Lset.card : ℝ) * (Lset.card : ℝ) := by simp
            _ ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) := mul_le_mul hcardL hcardL (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (L : ℝ) ^ 2 := by ring
  have hSumA :
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
        if (ℓ₁ = ℓ₂' ∧ Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₂' u_gcd ∧
            (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) ≤
      (4 * (L : ℝ) ^ 2) * ((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
    have h1 : ∀ ℓ₁ ∈ Lset, ∀ ℓ₂ ∈ Lset,
        (∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
          if (ℓ₁ = ℓ₂' ∧ Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₂' u_gcd ∧
              (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) ∧
              (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) ≤
        ((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
      intro ℓ₁ _ ℓ₂ _
      by_cases hc2 : Nat.Coprime ℓ₂ u_gcd
      · have hinner_l2' : ∀ ℓ₁' ∈ Lset,
            (∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
              if (ℓ₁ = ℓ₂' ∧ Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₂' u_gcd ∧
                  (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) ∧
                  (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) ≤
            (if (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) then (1 : ℝ) else 0) *
              ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
          intro ℓ₁' _
          by_cases hdvd : (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ)
          · rw [ite_eq_left_iff.mpr (fun h => absurd hdvd h), one_mul]
            by_cases h1in : ℓ₁ ∈ Lset ∧ Nat.Coprime ℓ₁ u_gcd
            · rw [Finset.sum_eq_single ℓ₁]
              · calc _ ≤ ∑ _d' ∈ DR, (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1) :=
                      Finset.sum_le_sum fun d' _ => by
                        have hsim : (∑ d ∈ DR, if (ℓ₁ = ℓ₁ ∧ Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₁ u_gcd ∧
                            (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) ∧
                            (u_gcd : ℤ) ∣ (ℓ₁ : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) =
                            ∑ d ∈ DR, if (u_gcd : ℤ) ∣ (ℓ₁ : ℤ) * d - (ℓ₂ : ℤ) * d' then (1 : ℝ) else 0 :=
                          Finset.sum_congr rfl fun _ _ =>
                            if_congr ⟨fun h => h.2.2.2.2, fun h => ⟨rfl, hc2, h1in.2, hdvd, h⟩⟩ rfl rfl
                        rw [hsim]; exact hd_cnt ℓ₂ ℓ₁ d' h1in.2
                  _ = (DR.card : ℝ) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ _ := mul_le_mul_of_nonneg_right hcardD (by positivity)
              · intro ℓ₂' _ hne
                exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  ite_eq_right_iff.mpr fun h => absurd h.1.symm hne
              · intro hnot; exact absurd h1in.1 hnot
            · have hzero : (∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
                  if (ℓ₁ = ℓ₂' ∧ Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₂' u_gcd ∧
                      (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) ∧
                      (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun ℓ₂' h2' => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  ite_eq_right_iff.mpr fun h => absurd ⟨h.1 ▸ h2', h.1 ▸ h.2.2.1⟩ h1in
              rw [hzero]; positivity
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hdvd), zero_mul]
            exact le_of_eq (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.2.2.2.1 hdvd)
        calc _ ≤ ∑ ℓ₁' ∈ Lset, (if (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) then (1 : ℝ) else 0) *
                ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := Finset.sum_le_sum hinner_l2'
          _ = (∑ ℓ₁' ∈ Lset, if (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) then (1 : ℝ) else 0) *
                ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := (Finset.sum_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (hL_cnt ℓ₂ ((ℓ₁ : ℤ) * (ℓ₁ : ℤ)) hc2) (by positivity)
      · have hzero : (∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
            if (ℓ₁ = ℓ₂' ∧ Nat.Coprime ℓ₂ u_gcd ∧ Nat.Coprime ℓ₂' u_gcd ∧
                (u_gcd : ℤ) ∣ (ℓ₂ : ℤ) * (ℓ₁' : ℤ) - (ℓ₁ : ℤ) * (ℓ₁ : ℤ) ∧
                (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.2.1 hc2
        rw [hzero]; positivity
    calc _ ≤ ∑ _ℓ₁ ∈ Lset, ∑ _ℓ₂ ∈ Lset,
              (((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) :=
          Finset.sum_le_sum fun ℓ₁ h1' => Finset.sum_le_sum fun ℓ₂ h2' => h1 ℓ₁ h1' ℓ₂ h2'
      _ = ((Lset.card : ℝ) * (Lset.card : ℝ)) *
            (((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (4 * (L : ℝ) ^ 2) *
            (((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (Lset.card : ℝ) * (Lset.card : ℝ) ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) :=
                mul_le_mul hcardL hcardL (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (L : ℝ) ^ 2 := by ring
      _ = _ := by ring
  have hSumB :
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
        if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
            (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) ≤
      (4 * (L : ℝ) ^ 2) * ((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
    have hreord :
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
          if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
              (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
              (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) =
        ∑ ℓ₂ ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ ℓ₁ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
          if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
              (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
              (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
      have hswap : ∀ ℓ₁ ∈ Lset,
          (∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
            if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
                (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
                (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) =
          ∑ ℓ₂' ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
            if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
                (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
                (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    rw [hreord]
    have h1 : ∀ ℓ₂ ∈ Lset, ∀ ℓ₂' ∈ Lset,
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
          if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
              (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
              (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) ≤
        ((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
      intro ℓ₂ h2 ℓ₂' _
      by_cases hc2' : Nat.Coprime ℓ₂' u_gcd
      · have hinner_l1' : ∀ ℓ₁ ∈ Lset,
            (∑ ℓ₁' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
              if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
                  (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
                  (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) ≤
            (if (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) then (1 : ℝ) else 0) *
              ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := by
          intro ℓ₁ _
          by_cases hdvd : (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ)
          · rw [ite_eq_left_iff.mpr (fun h => absurd hdvd h), one_mul, Finset.sum_eq_single ℓ₂]
            · calc _ ≤ ∑ _d' ∈ DR, (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1) :=
                    Finset.sum_le_sum fun d' _ => by
                      have hsim : (∑ d ∈ DR, if (ℓ₂ = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
                          (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
                          (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) =
                          ∑ d ∈ DR, if (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d' then (1 : ℝ) else 0 :=
                        Finset.sum_congr rfl fun _ _ =>
                          if_congr ⟨fun h => h.2.2.2, fun h => ⟨rfl, hc2', hdvd, h⟩⟩ rfl rfl
                      rw [hsim]; exact hd_cnt ℓ₂ ℓ₂' d' hc2'
                _ = (DR.card : ℝ) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ _ := mul_le_mul_of_nonneg_right hcardD (by positivity)
            · intro ℓ₁' _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                ite_eq_right_iff.mpr fun h => absurd h.1 hne
            · intro hnot; exact absurd h2 hnot
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hdvd), zero_mul]
            exact le_of_eq (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.2.2.1 hdvd)
        calc _ ≤ ∑ ℓ₁ ∈ Lset, (if (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) then (1 : ℝ) else 0) *
                ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := Finset.sum_le_sum hinner_l1'
          _ = (∑ ℓ₁ ∈ Lset, if (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) then (1 : ℝ) else 0) *
                ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1)) := (Finset.sum_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (hL_cnt ℓ₂' ((ℓ₂ : ℤ) * (ℓ₂ : ℤ)) hc2') (by positivity)
      · have hzero : (∑ ℓ₁ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ d' ∈ DR, ∑ d ∈ DR,
            if (ℓ₁' = ℓ₂ ∧ Nat.Coprime ℓ₂' u_gcd ∧
                (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₂ : ℤ) ∧
                (u_gcd : ℤ) ∣ (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d') then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.2.1 hc2'
        rw [hzero]; positivity
    calc _ ≤ ∑ _ℓ₂ ∈ Lset, ∑ _ℓ₂' ∈ Lset,
              (((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) :=
          Finset.sum_le_sum fun ℓ₂ h2' => Finset.sum_le_sum fun ℓ₂' h2'' => h1 ℓ₂ h2' ℓ₂' h2''
      _ = ((Lset.card : ℝ) * (Lset.card : ℝ)) *
            (((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (4 * (L : ℝ) ^ 2) *
            (((L : ℝ) / (u_gcd : ℝ) + 1) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (Lset.card : ℝ) * (Lset.card : ℝ) ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) :=
                mul_le_mul hcardL hcardL (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (L : ℝ) ^ 2 := by ring
      _ = _ := by ring
  -- Combine numeric bounds multiplied by u_gcd
  have halgC : (u_gcd : ℝ) * ((4 * (L : ℝ) ^ 2) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) ≤
      48 * (L : ℝ) ^ 3 * (D₀ : ℝ) ^ 2 := by
    have heq : (u_gcd : ℝ) * ((4 * (L : ℝ) ^ 2) * ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) =
        8 * (L : ℝ) ^ 2 * (D₀ : ℝ) * (2 * (D₀ : ℝ) + (u_gcd : ℝ)) := by field_simp [hu_pos.ne']; ring
    rw [heq]
    have h1 : 2 * (D₀ : ℝ) + (u_gcd : ℝ) ≤ 6 * (L : ℝ) * (D₀ : ℝ) := by
      have hD_le : (D₀ : ℝ) ≤ (L : ℝ) * (D₀ : ℝ) := by nlinarith only [hL1, hD1]
      linarith only [hD_le, hu_leR]
    have hnn : 0 ≤ 8 * (L : ℝ) ^ 2 * (D₀ : ℝ) := by positivity
    nlinarith only [h1, hnn]
  have halgAB : (u_gcd : ℝ) * ((4 * (L : ℝ) ^ 2) * ((L : ℝ) / (u_gcd : ℝ) + 1) *
      ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) ≤ 72 * (L : ℝ) ^ 3 * (D₀ : ℝ) ^ 2 := by
    have heq : (u_gcd : ℝ) * ((4 * (L : ℝ) ^ 2) * ((L : ℝ) / (u_gcd : ℝ) + 1) *
        ((2 * (D₀ : ℝ)) * (2 * (D₀ : ℝ) / (u_gcd : ℝ) + 1))) =
        8 * (L : ℝ) ^ 2 * (D₀ : ℝ) * (2 * (D₀ : ℝ) * (L : ℝ) / (u_gcd : ℝ) + 2 * (D₀ : ℝ) + (L : ℝ) + (u_gcd : ℝ)) := by
      field_simp [hu_pos.ne']; ring
    rw [heq]
    have hdiv_le : 2 * (D₀ : ℝ) * (L : ℝ) / (u_gcd : ℝ) ≤ 2 * (D₀ : ℝ) * (L : ℝ) :=
      div_le_self (by positivity) hu1
    have hD_le : (D₀ : ℝ) ≤ (D₀ : ℝ) * (L : ℝ) := by nlinarith only [hL1, hD1]
    have hL_le : (L : ℝ) ≤ (D₀ : ℝ) * (L : ℝ) := by nlinarith only [hL1, hD1]
    have hsum : 2 * (D₀ : ℝ) * (L : ℝ) / (u_gcd : ℝ) + 2 * (D₀ : ℝ) + (L : ℝ) + (u_gcd : ℝ) ≤
        9 * (D₀ : ℝ) * (L : ℝ) := by linarith only [hdiv_le, hD_le, hL_le, hu_leR]
    have hnn : 0 ≤ 8 * (L : ℝ) ^ 2 * (D₀ : ℝ) := by positivity
    nlinarith only [hsum, hnn]
  have htot := mul_le_mul_of_nonneg_left (hexp.trans (add_le_add (add_le_add hSumC hSumA) hSumB)) hu_pos.le
  linarith only [htot, halgC, halgAB]

private lemma deltaU_natAbs_le_Z6
    {b L ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {M N A : ℝ} {Lset : Finset ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A)
    (hAmp : IsAmpSet L Lset)
    (h1 : ℓ₁ ∈ Lset) (h2 : ℓ₂ ∈ Lset) (h1' : ℓ₁' ∈ Lset) (h2' : ℓ₂' ∈ Lset)
    (hc12 : Nat.Coprime ℓ₁ ℓ₂) (hc12' : Nat.Coprime ℓ₁' ℓ₂')
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (hd : d ∈ dRange (dMax L M N)) (hd' : d' ∈ dRange (dMax L M N))
    (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A) :
    ((deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs : ℝ) ≤ (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ 6 := by
  have hup := uCase_props hAmp h1 h2 h1' h2' hc12 hc12' hnc
  set P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set P₂ := uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAmp.1
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hd_le : |(d : ℝ)| ≤ 3 * (L : ℝ) * N := by
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hna : d.natAbs ≤ dMax L M N := by omega
    have h1' : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1']
    have h2' : (d.natAbs : ℝ) ≤ 3 * (L : ℝ) * N / M :=
      (by exact_mod_cast hna : (d.natAbs : ℝ) ≤ (dMax L M N : ℝ)).trans (Nat.floor_le (by positivity))
    exact h2'.trans (div_le_self (by positivity) hM)
  have hd'_le : |(d' : ℝ)| ≤ 3 * (L : ℝ) * N := by
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1
    have hna : d'.natAbs ≤ dMax L M N := by omega
    have h1' : |(d' : ℝ)| = (d'.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1']
    have h2' : (d'.natAbs : ℝ) ≤ 3 * (L : ℝ) * N / M :=
      (by exact_mod_cast hna : (d'.natAbs : ℝ) ≤ (dMax L M N : ℝ)).trans (Nat.floor_le (by positivity))
    exact h2'.trans (div_le_self (by positivity) hM)
  have hl1_le : (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hAmp.2 ℓ₁ h1).2.1
  have hl2_le : (ℓ₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hAmp.2 ℓ₂ h2).2.1
  have hl1'_le : (ℓ₁' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hAmp.2 ℓ₁' h1').2.1
  have hl2'_le : (ℓ₂' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hAmp.2 ℓ₂' h2').2.1
  have hP1_le : (P₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hup.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hP2_le : (P₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha1_le : (a₁ : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₁
  have ha1'_le : (a₁' : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₁'
  have ha2_le : (a₂ : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₂
  have hcast_abs : ((deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs : ℝ) =
      |(deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast_abs]
  have ht1 : |((a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)) * (P₂ : ℝ))| ≤
      24 * (L : ℝ) ^ 3 * N * A := by
    have hdiff : |(d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)| ≤ 12 * (L : ℝ) ^ 2 * N := by
      have hl1'_abs : |(ℓ₁' : ℝ)| = (ℓ₁' : ℝ) := abs_of_nonneg (Nat.cast_nonneg ℓ₁')
      have hl1_abs : |(ℓ₁ : ℝ)| = (ℓ₁ : ℝ) := abs_of_nonneg (Nat.cast_nonneg ℓ₁)
      calc |(d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)|
          ≤ |(d : ℝ) * (ℓ₁' : ℝ)| + |(d' : ℝ) * (ℓ₁ : ℝ)| := abs_sub _ _
        _ = |(d : ℝ)| * (ℓ₁' : ℝ) + |(d' : ℝ)| * (ℓ₁ : ℝ) := by
              rw [abs_mul, abs_mul, hl1'_abs, hl1_abs]
        _ ≤ (3 * (L : ℝ) * N) * (2 * (L : ℝ)) + (3 * (L : ℝ) * N) * (2 * (L : ℝ)) :=
              (add_le_add (mul_le_mul hd_le hl1'_le (Nat.cast_nonneg _) (by positivity))
                (mul_le_mul hd'_le hl1_le (Nat.cast_nonneg _) (by positivity)))
        _ = 12 * (L : ℝ) ^ 2 * N := by ring
    have ha2_abs : |(a₂ : ℝ)| = (a₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg a₂)
    have hP2_abs : |(P₂ : ℝ)| = (P₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg P₂)
    rw [abs_mul, abs_mul, ha2_abs, hP2_abs]
    calc (a₂ : ℝ) * |(d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)| * (P₂ : ℝ)
        ≤ A * (12 * (L : ℝ) ^ 2 * N) * (2 * (L : ℝ)) :=
          mul_le_mul (mul_le_mul ha2_le hdiff (abs_nonneg _) (by linarith only [hA_ge1]))
            hP2_le (Nat.cast_nonneg _) (by positivity)
      _ = 24 * (L : ℝ) ^ 3 * N * A := by ring
  have ht2 : |(((d : ℝ) * (a₁ : ℝ) * (ℓ₂' : ℝ) - (d' : ℝ) * (a₁' : ℝ) * (ℓ₂ : ℝ)) * (P₁ : ℝ))| ≤
      24 * (L : ℝ) ^ 3 * N * A := by
    have hdiff : |(d : ℝ) * (a₁ : ℝ) * (ℓ₂' : ℝ) - (d' : ℝ) * (a₁' : ℝ) * (ℓ₂ : ℝ)| ≤
        12 * (L : ℝ) ^ 2 * N * A := by
      have ha1_abs : |(a₁ : ℝ)| = (a₁ : ℝ) := abs_of_nonneg (Nat.cast_nonneg a₁)
      have ha1'_abs : |(a₁' : ℝ)| = (a₁' : ℝ) := abs_of_nonneg (Nat.cast_nonneg a₁')
      have hl2'_abs : |(ℓ₂' : ℝ)| = (ℓ₂' : ℝ) := abs_of_nonneg (Nat.cast_nonneg ℓ₂')
      have hl2_abs : |(ℓ₂ : ℝ)| = (ℓ₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg ℓ₂)
      calc _ ≤ |(d : ℝ) * (a₁ : ℝ) * (ℓ₂' : ℝ)| + |(d' : ℝ) * (a₁' : ℝ) * (ℓ₂ : ℝ)| := abs_sub _ _
        _ = |(d : ℝ)| * (a₁ : ℝ) * (ℓ₂' : ℝ) + |(d' : ℝ)| * (a₁' : ℝ) * (ℓ₂ : ℝ) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, ha1_abs, ha1'_abs, hl2'_abs, hl2_abs]
        _ ≤ (3 * (L : ℝ) * N) * A * (2 * (L : ℝ)) + (3 * (L : ℝ) * N) * A * (2 * (L : ℝ)) :=
              (add_le_add
                (mul_le_mul (mul_le_mul hd_le ha1_le (Nat.cast_nonneg _) (by positivity))
                  hl2'_le (Nat.cast_nonneg _) (by positivity))
                (mul_le_mul (mul_le_mul hd'_le ha1'_le (Nat.cast_nonneg _) (by positivity))
                  hl2_le (Nat.cast_nonneg _) (by positivity)))
        _ = 12 * (L : ℝ) ^ 2 * N * A := by ring
    have hP1_abs : |(P₁ : ℝ)| = (P₁ : ℝ) := abs_of_nonneg (Nat.cast_nonneg P₁)
    rw [abs_mul, hP1_abs]
    calc _ ≤ (12 * (L : ℝ) ^ 2 * N * A) * (2 * (L : ℝ)) :=
          mul_le_mul hdiff hP1_le (Nat.cast_nonneg _) (by positivity)
      _ = 24 * (L : ℝ) ^ 3 * N * A := by ring
  have h48 : |(deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ : ℝ)| ≤ 48 * (L : ℝ) ^ 3 * N * A := by
    unfold deltaU
    push_cast
    have h := abs_sub ((a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)) * (P₂ : ℝ))
      (((d : ℝ) * (a₁ : ℝ) * (ℓ₂' : ℝ) - (d' : ℝ) * (a₁' : ℝ) * (ℓ₂ : ℝ)) * (P₁ : ℝ))
    linarith only [h, ht1, ht2]
  have h64 : 48 * (L : ℝ) ^ 3 * N * A ≤ (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ 6 := by
    have hL36 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 6 := by
      have h1' : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
      nlinarith only [h1', show (L : ℝ) ^ 6 = (L : ℝ) ^ 3 * (L : ℝ) ^ 3 by ring]
    have hN16 : N ≤ N ^ 6 := by
      have h1' : (1 : ℝ) ≤ N ^ 5 := one_le_pow₀ hN
      nlinarith only [h1', hN, show N ^ 6 = N * N ^ 5 by ring]
    have hA16 : A ≤ A ^ 6 := by
      have h1' : (1 : ℝ) ≤ A ^ 5 := one_le_pow₀ hA_ge1
      nlinarith only [h1', hA_ge1, show A ^ 6 = A * A ^ 5 by ring]
    have hb6 : (1 : ℝ) ≤ (b : ℝ) ^ 6 := one_le_pow₀ hb1
    have hM6 : (1 : ℝ) ≤ M ^ 6 := one_le_pow₀ hM
    have hprod : (L : ℝ) ^ 3 * N * A ≤ (b : ℝ) ^ 6 * (L : ℝ) ^ 6 * M ^ 6 * N ^ 6 * A ^ 6 := by
      have h1' : (L : ℝ) ^ 3 * N * A ≤ (L : ℝ) ^ 6 * N ^ 6 * A ^ 6 :=
        mul_le_mul (mul_le_mul hL36 hN16 (by linarith only [hN]) (by positivity)) hA16 (by linarith only [hA_ge1]) (by positivity)
      have hbM6 : (1 : ℝ) ≤ (b : ℝ) ^ 6 * M ^ 6 := one_le_mul_of_one_le_of_one_le hb6 hM6
      have hnn : 0 ≤ (L : ℝ) ^ 6 * N ^ 6 * A ^ 6 := by positivity
      have heq : (b : ℝ) ^ 6 * (L : ℝ) ^ 6 * M ^ 6 * N ^ 6 * A ^ 6 =
          ((b : ℝ) ^ 6 * M ^ 6) * ((L : ℝ) ^ 6 * N ^ 6 * A ^ 6) := by ring
      rw [heq]; nlinarith only [h1', hbM6, hnn]
    have hpow6 : (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ 6 =
        64 * ((b : ℝ) ^ 6 * (L : ℝ) ^ 6 * M ^ 6 * N ^ 6 * A ^ 6) := by ring
    rw [hpow6]
    have hnn : 0 ≤ (L : ℝ) ^ 3 * N * A := by positivity
    nlinarith only [hprod, hnn]
  exact h48.trans h64

private lemma sumUStarNonzero_eq_swap (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (lam : ℝ) (ν : ℕ → ℂ) :
    let U_full := Lset ×ˢ Lset ×ˢ dRange (dMax L M N)
    sumUStarNonzero b η L M N A Lset ϑ lam ν =
      ∑ n₁' ∈ n1Set b N ϑ 1 1,
      ∑ c ∈ cSet b 1 1,
      ∑ a₂ ∈ dyadic A,
      ∑ u ∈ U_full, ∑ u' ∈ U_full,
      ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
            deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)
        then ν a₁ * starRingEnd ℂ (ν a₁') *
          ∑ n₂' ∈ n2ValidSet b η L M N Lset ϑ n₁' c u u',
            eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' u.1 u.2.1 u.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
                phaseDiff b (mNat 1 1 1 1 n₁' n₂' u'.1 u'.2.1 u'.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam)
        else 0 := by
  classical
  dsimp only
  set U_full := Lset ×ˢ Lset ×ˢ dRange (dMax L M N)
  unfold sumUStarNonzero sumTbPred
  refine Finset.sum_congr rfl fun n₁' _ => ?_
  have hS_sub : ∀ n₂' c, innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ⊆ U_full := fun n₂' c u hu => by
    rcases u with ⟨ℓ₁, ℓ₂, d⟩
    obtain ⟨h1, h2, h3, _⟩ := mem_innerSet_iff_ustar.mp hu
    exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, by simpa only [mul_one, Nat.div_one] using h3⟩⟩
  have hS_eq : ∀ (n₂' c : ℕ) (f : (ℕ × ℕ × ℤ) → ℂ),
      ∑ u ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c, f u =
      ∑ u ∈ U_full, if u ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c then f u else 0 := fun n₂' c f => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp only [Finset.mem_filter]; exact ⟨fun hu => ⟨hS_sub n₂' c hu, hu⟩, And.right⟩
  trans (∑ n₂' ∈ n2Set b N 1 1 n₁', ∑ c ∈ cSet b 1 1, ∑ a₂ ∈ dyadic A,
      ∑ u ∈ U_full, ∑ u' ∈ U_full, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if (u ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
            u' ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
            ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
            deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)
        then tbTerm b 1 1 1 1 n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν else 0)
  · refine Finset.sum_congr rfl fun n₂' _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun a₂ _ => ?_
    rw [hS_eq n₂' c]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c
    · rw [ite_eq_left_iff.mpr (fun h => absurd hu h), hS_eq n₂' c]
      refine Finset.sum_congr rfl fun u' _ => ?_
      by_cases hu' : u' ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c
      · rw [ite_eq_left_iff.mpr (fun h => absurd hu' h)]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
        dsimp only
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨hu, hu', h1⟩ h2
        · exact absurd h2.2.2 h1
        · rfl
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hu')]
        exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right_iff.mpr fun h => absurd h.2.1 hu').symm
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hu)]
      exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.1 hu).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁' _ => ?_
  by_cases hcond : ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
      deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    unfold n2ValidSet
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₂' _ => ?_
    by_cases hmem : u ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
        u' ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c
    · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hmem.1, hmem.2, hcond.1, hcond.2⟩ h),
        ite_eq_left_iff.mpr (fun h => absurd hmem h)]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1⟩ hmem),
        ite_eq_right_iff.mpr (fun h => absurd h hmem)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd ⟨h.2.2.1, h.2.2.2⟩ hcond

private lemma sumUStarNonzero_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ) (ν : ℕ → ℂ),
      1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      IsAmpSet L Lset →
      ‖sumUStarNonzero b η L M N A Lset ϑ lam ν‖ ≤
        C * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) := by
  classical
  obtain ⟨C_d, hC_d, hdiv⟩ := divisor_bound (ε / 16) (by linarith only [hε])
  refine ⟨1769472 * C_d ^ 5 * (1 + 4 / ε), by positivity, ?_⟩
  intro b η L M N A Lset ϑ lam ν hb hη hM hN hA_ge1 _hϑ hlam hAmp
  set D₀ := dMax L M N
  by_cases hD0 : D₀ = 0
  · have hrange0 : dRange (dMax L M N) = ∅ := by
      change dRange D₀ = ∅
      rw [hD0]; unfold dRange; ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, Nat.cast_zero, neg_zero, iff_false]
      omega
    have hzero : sumUStarNonzero b η L M N A Lset ϑ lam ν = 0 := by
      rw [sumUStarNonzero_eq_swap]
      have hU0 : Lset ×ˢ Lset ×ˢ dRange (dMax L M N) = ∅ := by rw [hrange0]; simp
      simp [hU0]
    rw [hzero, norm_zero]
    positivity
  · have hD₀_pos : 1 ≤ D₀ := by omega
    set Z : ℝ := 2 * (b : ℝ) * (L : ℝ) * M * N * A
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAmp.1
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hZ_ge1 : 1 ≤ Z := by
      have h4 := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 hL1) hM) hN) hA_ge1
      dsimp only [Z]; linarith only [h4]
    have hZ_pos : 0 < Z := by linarith only [hZ_ge1]
    have hCd1 : 1 ≤ C_d := by simpa using hdiv 1 le_rfl
    set U_full := Lset ×ˢ Lset ×ˢ dRange D₀
    set K_in : ℝ := 4608 * C_d ^ 3 * (1 + 4 / ε) * (Z ^ (ε / 2)) * (1 + (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N))
    have hKin_nn : 0 ≤ K_in := by dsimp only [K_in]; positivity
    set ug : (ℕ × ℕ × ℤ) → (ℕ × ℕ × ℤ) → ℕ := fun u u' =>
      Nat.gcd ((u'.2.1 : ℤ) * u.2.2 - (u.2.1 : ℤ) * u'.2.2).natAbs b
    set GoodUU' : (ℕ × ℕ × ℤ) → (ℕ × ℕ × ℤ) → Prop := fun u u' =>
      ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
      Nat.Coprime u.1 u.2.1 ∧ Nat.Coprime u'.1 u'.2.1 ∧
      ug u u' ∈ b.divisors.filter (· ≤ 4 * L * D₀) ∧
      Nat.Coprime u.2.1 (ug u u') ∧ Nat.Coprime u'.2.1 (ug u u') ∧
      (ug u u' : ℤ) ∣ (u'.2.1 : ℤ) * u.2.2 - (u.2.1 : ℤ) * u'.2.2 ∧
      (ug u u' : ℤ) ∣ (u'.2.1 : ℤ) * (u.1 : ℤ) - (u.2.1 : ℤ) * (u'.1 : ℤ)
    -- Step 1: triangle inequality + eliminate c
    have hstep1 :
        ‖sumUStarNonzero b η L M N A Lset ϑ lam ν‖ ≤
        ∑ n₁' ∈ n1Set b N ϑ 1 1, ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full,
          ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (GoodUU' u u' ∧ deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)
            then (ug u u' : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
              ((Nat.gcd (deltaU u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) +
               (L : ℝ) ^ 2 * Real.sqrt N)
            else 0 := by
      rw [sumUStarNonzero_eq_swap]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁' hn₁ => ?_)
      have hpull_c :
          ‖∑ c ∈ cSet b 1 1, ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full,
            ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
              if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                  deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)
              then ν a₁ * starRingEnd ℂ (ν a₁') *
                ∑ n₂' ∈ n2ValidSet b η L M N Lset ϑ n₁' c u u',
                  eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' u.1 u.2.1 u.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
                      phaseDiff b (mNat 1 1 1 1 n₁' n₂' u'.1 u'.2.1 u'.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam)
              else 0‖ ≤
          ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            ∑ c ∈ cSet b 1 1,
              if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                  deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 ∧
                  (n2ValidSet b η L M N Lset ϑ n₁' c u u').Nonempty)
              then ‖ν a₁‖ * ‖ν a₁'‖ *
                ‖∑ n₂' ∈ n2ValidSet b η L M N Lset ϑ n₁' c u u',
                  eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' u.1 u.2.1 u.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
                      phaseDiff b (mNat 1 1 1 1 n₁' n₂' u'.1 u'.2.1 u'.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam)‖
              else 0 := by
        have h1 :
            ‖∑ c ∈ cSet b 1 1, ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full,
              ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
                if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                    deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)
                then ν a₁ * starRingEnd ℂ (ν a₁') *
                  ∑ n₂' ∈ n2ValidSet b η L M N Lset ϑ n₁' c u u',
                    eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' u.1 u.2.1 u.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
                        phaseDiff b (mNat 1 1 1 1 n₁' n₂' u'.1 u'.2.1 u'.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam)
                else 0‖ ≤
            ∑ c ∈ cSet b 1 1, ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full,
              ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
                if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                    deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0 ∧
                    (n2ValidSet b η L M N Lset ϑ n₁' c u u').Nonempty)
                then ‖ν a₁‖ * ‖ν a₁'‖ *
                  ‖∑ n₂' ∈ n2ValidSet b η L M N Lset ϑ n₁' c u u',
                    eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' u.1 u.2.1 u.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
                        phaseDiff b (mNat 1 1 1 1 n₁' n₂' u'.1 u'.2.1 u'.2.2) (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam)‖
                else 0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁' _ => ?_)
          by_cases h1 : ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0
          · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]
            by_cases hne : (n2ValidSet b η L M N Lset ϑ n₁' c u u').Nonempty
            · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨h1.1, h1.2, hne⟩ h),
                norm_mul, norm_mul, Complex.norm_conj]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h.2.2 hne),
                Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero, norm_zero]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1⟩ h1), norm_zero]
        refine h1.trans (le_of_eq ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      refine hpull_c.trans (Finset.sum_le_sum fun a₂ ha₂ => Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun u' _ => Finset.sum_le_sum fun a₁ ha₁ => Finset.sum_le_sum fun a₁' ha₁' => ?_)
      rcases u with ⟨ℓ₁, ℓ₂, d⟩
      rcases u' with ⟨ℓ₁', ℓ₂', d'⟩
      by_cases hG : GoodUU' (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
          deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ ≠ 0
      · rw [ite_eq_left_iff.mpr (fun h => absurd hG h)]
        set T : ℝ := ‖ν a₁‖ * ‖ν a₁'‖ * K_in *
          ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) + (L : ℝ) ^ 2 * Real.sqrt N)
        have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
        set A_c : ℤ := (ℓ₂' : ℤ) * d - (ℓ₂ : ℤ) * d'
        set B_c : ℤ := ((ℓ₂' : ℤ) * (ℓ₁ : ℤ) - (ℓ₂ : ℤ) * (ℓ₁' : ℤ)) * (n₁' : ℤ)
        calc
          _ ≤ ∑ c ∈ cSet b 1 1, if A_c * (c : ℤ) ≡ B_c [ZMOD (b : ℤ)] then T else 0 := by
            refine Finset.sum_le_sum fun c hc => ?_
            by_cases hc_ok : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
                deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ ≠ 0 ∧
                (n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')).Nonempty
            · have hcc := c_congruence_of_nonempty hb hAmp hn₁ hc_ok.1 hc_ok.2.2
              rw [ite_eq_left_iff.mpr (fun h => absurd hc_ok h),
                ite_eq_left_iff.mpr (fun h => absurd hcc.2.2.2.2.2.2.2.2.2 h)]
              have hin := inner_n2_sum_bound hb hη hM hN hA_ge1 hlam hε hC_d hdiv hAmp
                hn₁ hc ha₁ ha₁' ha₂ hc_ok.1 hc_ok.2.2
              dsimp only at hin
              have hmul := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ ‖ν a₁‖ * ‖ν a₁'‖)
              calc _ ≤ _ := hmul
                _ = T := by dsimp only [T, K_in]; ring
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hc_ok)]
              split_ifs <;> linarith only [hT_nn]
          _ = (((cSet b 1 1).filter (fun c : ℕ => A_c * (c : ℤ) ≡ B_c [ZMOD (b : ℤ)])).card : ℝ) * T := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (ug (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') : ℝ) * T :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_c_congruence_le hb A_c B_c) hT_nn
          _ = _ := by dsimp only [T]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hG)]
        refine le_of_eq (Finset.sum_eq_zero fun c _ => ite_eq_right_iff.mpr fun hc_ok => ?_)
        have hcc := c_congruence_of_nonempty hb hAmp hn₁ hc_ok.1 hc_ok.2.2
        exact absurd ⟨⟨hc_ok.1, hcc.2.2.2.1, hcc.2.2.2.2.1,
          Finset.mem_filter.mpr ⟨hcc.2.1, hcc.2.2.1⟩,
          hcc.2.2.2.2.2.1, hcc.2.2.2.2.2.2.1, hcc.2.2.2.2.2.2.2.1, hcc.2.2.2.2.2.2.2.2.1⟩, hc_ok.2.1⟩ hG
    -- Step 2: swap n₁' inside and apply sum_gcd_dyadic_le
    have hstep2 :
        (∑ n₁' ∈ n1Set b N ϑ 1 1, ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full,
          ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (GoodUU' u u' ∧ deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)
            then (ug u u' : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
              ((Nat.gcd (deltaU u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) +
               (L : ℝ) ^ 2 * Real.sqrt N)
            else 0) ≤
        ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if GoodUU' u u'
          then (ug u u' : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
            (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))
          else 0 := by
      have hswap :
          (∑ n₁' ∈ n1Set b N ϑ 1 1, ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full,
            ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
              if (GoodUU' u u' ∧ deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)
              then (ug u u' : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
                ((Nat.gcd (deltaU u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) +
                 (L : ℝ) ^ 2 * Real.sqrt N)
              else 0) =
          ∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            ∑ n₁' ∈ n1Set b N ϑ 1 1,
              if (GoodUU' u u' ∧ deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)
              then (ug u u' : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
                ((Nat.gcd (deltaU u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂).natAbs n₁' : ℝ) +
                 (L : ℝ) ^ 2 * Real.sqrt N)
              else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun a₂ ha₂ => Finset.sum_le_sum fun u hu =>
        Finset.sum_le_sum fun u' hu' => Finset.sum_le_sum fun a₁ ha₁ => Finset.sum_le_sum fun a₁' ha₁' => ?_
      rcases u with ⟨ℓ₁, ℓ₂, d⟩
      rcases u' with ⟨ℓ₁', ℓ₂', d'⟩
      by_cases hG : GoodUU' (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')
      · rw [ite_eq_left_iff.mpr (fun h => absurd hG h)]
        by_cases hdel : deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ ≠ 0
        · have hrew_n1 :
              (∑ n₁' ∈ n1Set b N ϑ 1 1,
                if (GoodUU' (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') ∧
                    deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ ≠ 0)
                then (ug (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
                  ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) +
                   (L : ℝ) ^ 2 * Real.sqrt N)
                else 0) =
              (ug (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d') : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
                ∑ n₁' ∈ n1Set b N ϑ 1 1,
                  ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) +
                   (L : ℝ) ^ 2 * Real.sqrt N) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => ite_eq_left_iff.mpr (fun h => absurd ⟨hG, hdel⟩ h)
          rw [hrew_n1]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          obtain ⟨h1, h2d⟩ := Finset.mem_product.mp hu
          obtain ⟨h2, hd⟩ := Finset.mem_product.mp h2d
          obtain ⟨h1', h2'd'⟩ := Finset.mem_product.mp hu'
          obtain ⟨h2', hd'⟩ := Finset.mem_product.mp h2'd'
          have hdel_eq := deltaVal_eq_uCaseG_mul_deltaU (d := d) (d' := d') (a₁ := a₁) (a₁' := a₁') (a₂ := a₂)
            hAmp h1 h2 h1' h2' hG.2.1 hG.2.2.1 hG.1
          have hΔ_ne : deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hdel_eq; exact hdel hdel_eq
          have hΔ_pos : 1 ≤ (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs := Int.natAbs_pos.mpr hΔ_ne
          have hΔ_Z6 := deltaU_natAbs_le_Z6 hb hM hN hA_ge1 hAmp h1 h2 h1' h2'
            hG.2.1 hG.2.2.1 hG.1 hd hd' ha₁ ha₁' ha₂
          have hsub_n1 : n1Set b N ϑ 1 1 ⊆ dyadic N := by
            intro x hx; simpa only [mul_one, Nat.cast_one, div_one] using (Finset.mem_filter.mp hx).1
          have hτ_Δ : ((Nat.divisors (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs).card : ℝ) ≤
              C_d * Z ^ (3 * ε / 8) := by
            have hZ6 : (Z ^ 6) ^ (ε / 16) = Z ^ (3 * ε / 8) := by
              rw [← Real.rpow_natCast Z 6, ← Real.rpow_mul hZ_pos.le]; congr 1; ring
            calc _ ≤ C_d * ((deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs : ℝ) ^ (ε / 16) := hdiv _ hΔ_pos
              _ ≤ C_d * (Z ^ 6) ^ (ε / 16) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hΔ_Z6 (by linarith only [hε])) hC_d.le
              _ = C_d * Z ^ (3 * ε / 8) := by rw [hZ6]
          have hsum_gcd : ∑ n₁' ∈ dyadic N, (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) ≤
              C_d * Z ^ (3 * ε / 8) * N := by
            have hcomm : ∀ n₁' : ℕ, Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' =
                Nat.gcd n₁' (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs := fun n₁' => Nat.gcd_comm _ _
            simp_rw [hcomm]
            exact (sum_gcd_dyadic_le _ hΔ_pos N (by linarith only [hN])).trans
              (mul_le_mul_of_nonneg_right hτ_Δ (by linarith only [hN]))
          have hsum_c : ∑ _n₁' ∈ dyadic N, (L : ℝ) ^ 2 * Real.sqrt N ≤ (L : ℝ) ^ 2 * Real.sqrt N * N := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (dyadic_card_le (by linarith only [hN])) (by positivity)
          have h1L2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 * Real.sqrt N :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (Real.one_le_sqrt.mpr hN)
          have h1CZ : (1 : ℝ) ≤ C_d * Z ^ (3 * ε / 8) :=
            one_le_mul_of_one_le_of_one_le hCd1 (Real.one_le_rpow hZ_ge1 (by linarith only [hε]))
          calc ∑ n₁' ∈ n1Set b N ϑ 1 1,
                  ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) + (L : ℝ) ^ 2 * Real.sqrt N)
              ≤ ∑ n₁' ∈ dyadic N,
                  ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) + (L : ℝ) ^ 2 * Real.sqrt N) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_n1 fun _ _ _ => by positivity
            _ = (∑ n₁' ∈ dyadic N, (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ)) +
                (∑ _n₁' ∈ dyadic N, (L : ℝ) ^ 2 * Real.sqrt N) := Finset.sum_add_distrib
            _ ≤ C_d * Z ^ (3 * ε / 8) * N + (L : ℝ) ^ 2 * Real.sqrt N * N := add_le_add hsum_gcd hsum_c
            _ ≤ C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N) +
                C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N) := by
                have hnn1 : 0 ≤ C_d * Z ^ (3 * ε / 8) * N := by positivity
                have hnn2 : 0 ≤ (L : ℝ) ^ 2 * Real.sqrt N * N := by positivity
                refine add_le_add ?_ ?_
                · have : C_d * Z ^ (3 * ε / 8) * N * 1 ≤ C_d * Z ^ (3 * ε / 8) * N * ((L : ℝ) ^ 2 * Real.sqrt N) :=
                    mul_le_mul_of_nonneg_left h1L2 hnn1
                  linarith only [this]
                · nlinarith only [h1CZ, hnn2]
            _ = 2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N) := by ring
        · simp only [hG, hdel, and_false, ↓reduceIte, Finset.sum_const_zero]; positivity
      · simp only [hG, false_and, ↓reduceIte, Finset.sum_const_zero]; exact le_rfl
    -- Step 3: factor out (a₂, a₁, a₁') and count (u, u') via u_gcd fiberwise
    have hstep3_a :
        (∑ a₂ ∈ dyadic A, ∑ u ∈ U_full, ∑ u' ∈ U_full, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if GoodUU' u u'
          then (ug u u' : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
            (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))
          else 0) =
        ((dyadic A).card : ℝ) * (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 *
          (K_in * (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))) *
          (∑ p ∈ (U_full ×ˢ U_full).filter (fun p => GoodUU' p.1 p.2), (ug p.1 p.2 : ℝ)) := by
      have hfactor : ∀ u u',
          (∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if GoodUU' u u'
            then (ug u u' : ℝ) * (‖ν a₁‖ * ‖ν a₁'‖) * K_in *
              (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))
            else 0) =
          (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 *
            (K_in * (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))) *
            (if GoodUU' u u' then (ug u u' : ℝ) else 0) := by
        intro u u'
        by_cases hG : GoodUU' u u'
        · simp only [hG, ↓reduceIte]
          have hsq : (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 =
              ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A, ‖ν a₁‖ * ‖ν a₁'‖ := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => Finset.mul_sum _ _ _
          rw [hsq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁' _ => by ring
        · simp only [hG, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      simp_rw [hfactor]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hprod : (∑ u ∈ U_full, ∑ u' ∈ U_full,
            (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 *
              (K_in * (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))) *
              (if GoodUU' u u' then (ug u u' : ℝ) else 0)) =
          (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 *
            (K_in * (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))) *
            (∑ p ∈ (U_full ×ˢ U_full).filter (fun p => GoodUU' p.1 p.2), (ug p.1 p.2 : ℝ)) := by
        rw [← Finset.sum_product', Finset.sum_filter, ← Finset.mul_sum]
      rw [hprod]; ring
    have ha_bound : ((dyadic A).card : ℝ) * (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 ≤
        A ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by
      have h1 : (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 ≤ A * (l2Norm (dyadic A) ν) ^ 2 := by
        have hs := sum_norm_le_sqrt_X_mul_l2Norm (by linarith only [hA_ge1]) ν
        calc (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 ≤ (Real.sqrt A * l2Norm (dyadic A) ν) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hs 2
          _ = A * (l2Norm (dyadic A) ν) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith only [hA_ge1])]
      calc ((dyadic A).card : ℝ) * (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2
          ≤ A * (A * (l2Norm (dyadic A) ν) ^ 2) :=
            mul_le_mul (dyadic_card_le (by linarith only [hA_ge1])) h1 (sq_nonneg _) (by linarith only [hA_ge1])
        _ = A ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by ring
    have huu'_bound :
        (∑ p ∈ (U_full ×ˢ U_full).filter (fun p => GoodUU' p.1 p.2), (ug p.1 p.2 : ℝ)) ≤
        192 * C_d * Z ^ (ε / 16) * (L : ℝ) ^ 3 * (3 * (L : ℝ) * N / M) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := b.divisors.filter (· ≤ 4 * L * D₀))
        (g := fun p => ug p.1 p.2) (fun p hp => (Finset.mem_filter.mp hp).2.2.2.2.1)]
      have hfib : ∀ u_gcd ∈ b.divisors.filter (· ≤ 4 * L * D₀),
          (∑ p ∈ ((U_full ×ˢ U_full).filter (fun p => GoodUU' p.1 p.2)).filter (fun p => ug p.1 p.2 = u_gcd),
            (ug p.1 p.2 : ℝ)) ≤ 192 * (L : ℝ) ^ 3 * (D₀ : ℝ) ^ 2 := by
        intro u_gcd hu_mem
        obtain ⟨hu_div, hu_le⟩ := Finset.mem_filter.mp hu_mem
        have hu_pos : 1 ≤ u_gcd := Nat.pos_of_mem_divisors hu_div
        have hsub : ((U_full ×ˢ U_full).filter (fun p => GoodUU' p.1 p.2)).filter (fun p => ug p.1 p.2 = u_gcd) ⊆
            (U_full ×ˢ U_full).filter (fun p =>
              let u := p.1; let u' := p.2
              ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              Nat.Coprime u.1 u.2.1 ∧ Nat.Coprime u'.1 u'.2.1 ∧
              Nat.Coprime u.2.1 u_gcd ∧ Nat.Coprime u'.2.1 u_gcd ∧
              (u_gcd : ℤ) ∣ (u'.2.1 : ℤ) * u.2.2 - (u.2.1 : ℤ) * u'.2.2 ∧
              (u_gcd : ℤ) ∣ (u'.2.1 : ℤ) * (u.1 : ℤ) - (u.2.1 : ℤ) * (u'.1 : ℤ)) := by
          intro p hp
          obtain ⟨hp1, heq⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpU, hG⟩ := Finset.mem_filter.mp hp1
          dsimp only [GoodUU'] at hG
          rw [heq] at hG
          exact Finset.mem_filter.mpr ⟨hpU, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1,
            hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2⟩
        have hsum_eq :
            (∑ p ∈ ((U_full ×ˢ U_full).filter (fun p => GoodUU' p.1 p.2)).filter (fun p => ug p.1 p.2 = u_gcd),
              (ug p.1 p.2 : ℝ)) =
            (u_gcd : ℝ) *
              ((((U_full ×ˢ U_full).filter (fun p => GoodUU' p.1 p.2)).filter (fun p => ug p.1 p.2 = u_gcd)).card : ℝ) := by
          rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum_eq]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)).trans
          (count_uu'_for_ugcd_le hAmp hD₀_pos hu_pos hu_le)
      have hb_le_Z : (b : ℝ) ≤ Z := by
        have h1 : 1 ≤ 2 * (L : ℝ) * M * N * A := by
          have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hM) hN) hA_ge1
          linarith only [this]
        have hZeq : Z = (b : ℝ) * (2 * (L : ℝ) * M * N * A) := by dsimp only [Z]; ring
        rw [hZeq]; nlinarith only [h1, (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))]
      have hcard_b : ((b.divisors.filter (· ≤ 4 * L * D₀)).card : ℝ) ≤ C_d * Z ^ (ε / 16) := by
        have h1 : ((b.divisors.filter (· ≤ 4 * L * D₀)).card : ℝ) ≤ (b.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        exact h1.trans ((hdiv b hb).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hb_le_Z (by linarith only [hε])) hC_d.le))
      have hD0_le : (D₀ : ℝ) ^ 2 ≤ (3 * (L : ℝ) * N / M) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
      calc _ ≤ ∑ _u ∈ b.divisors.filter (· ≤ 4 * L * D₀), (192 * (L : ℝ) ^ 3 * (D₀ : ℝ) ^ 2) :=
              Finset.sum_le_sum hfib
        _ = ((b.divisors.filter (· ≤ 4 * L * D₀)).card : ℝ) * (192 * (L : ℝ) ^ 3 * (D₀ : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_d * Z ^ (ε / 16)) * (192 * (L : ℝ) ^ 3 * (3 * (L : ℝ) * N / M) ^ 2) :=
              mul_le_mul hcard_b (mul_le_mul_of_nonneg_left hD0_le (by positivity)) (by positivity) (by positivity)
        _ = 192 * C_d * Z ^ (ε / 16) * (L : ℝ) ^ 3 * (3 * (L : ℝ) * N / M) ^ 2 := by ring
    have hZ_all : Z ^ (ε / 2) * Z ^ (3 * ε / 8) * Z ^ (ε / 16) ≤ Z ^ ε := by
      rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
      exact Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by linarith only [hε])
    calc ‖sumUStarNonzero b η L M N A Lset ϑ lam ν‖
        ≤ ((dyadic A).card : ℝ) * (∑ a₁ ∈ dyadic A, ‖ν a₁‖) ^ 2 *
            (K_in * (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))) *
            (∑ p ∈ (U_full ×ˢ U_full).filter (fun p => GoodUU' p.1 p.2), (ug p.1 p.2 : ℝ)) :=
          (hstep1.trans hstep2).trans (le_of_eq hstep3_a)
      _ ≤ (A ^ 2 * (l2Norm (dyadic A) ν) ^ 2) *
            (K_in * (2 * C_d * Z ^ (3 * ε / 8) * ((L : ℝ) ^ 2 * Real.sqrt N * N))) *
            (192 * C_d * Z ^ (ε / 16) * (L : ℝ) ^ 3 * (3 * (L : ℝ) * N / M) ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ha_bound (by positivity)) huu'_bound
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 1769472 * C_d ^ 5 * (1 + 4 / ε) * (Z ^ (ε / 2) * Z ^ (3 * ε / 8) * Z ^ (ε / 16)) *
            (1 + (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)) * (l2Norm (dyadic A) ν) ^ 2 *
            (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) := by
          dsimp only [K_in]; ring
      _ ≤ 1769472 * C_d ^ 5 * (1 + 4 / ε) * Z ^ ε *
            (1 + (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)) * (l2Norm (dyadic A) ν) ^ 2 *
            (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) := by
          gcongr

/-! Part 6: Main Exported Theorem `sumUStar_bound` -/

theorem sumUStar_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
      (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ),
      1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      IsAmpSet L Lset →
      (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ →
      ‖sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N +
           A * (L : ℝ) ^ 2 * N ^ 2) /
            ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := by
  obtain ⟨C₁, hC₁, hZero⟩ := sumUStarZero_bound ε hε
  obtain ⟨C₂, hC₂, hNonzero⟩ := sumUStarNonzero_bound ε hε
  refine ⟨4 * (C₁ + C₂), by positivity, ?_⟩
  intro b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ hb hη hM hN hA_ge1 hϑ hlam hAmp hpq
  by_cases hones : p₁ = 1 ∧ p₂ = 1 ∧ q₁ = 1 ∧ q₂ = 1
  · rcases hones with ⟨rfl, rfl, rfl, rfl⟩
    rw [sumUStar_one_eq_add]
    have h1 := hZero b η L M N A Lset ϑ lam ν hb hη hM hN hA_ge1 hϑ hAmp
    have h2 := hNonzero b η L M N A Lset ϑ lam ν hb hη hM hN hA_ge1 hϑ hlam hAmp
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAmp.1
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hZ_ge : 2 * (L : ℝ) * N * A ≤ 2 * (b : ℝ) * (L : ℝ) * M * N * A := by
      have hbM : 1 ≤ (b : ℝ) * M := one_le_mul_of_one_le_of_one_le hb1 hM
      have hnn : 0 ≤ 2 * (L : ℝ) * N * A := by positivity
      have heq : 2 * (b : ℝ) * (L : ℝ) * M * N * A = ((b : ℝ) * M) * (2 * (L : ℝ) * N * A) := by ring
      rw [heq]; nlinarith only [hbM, hnn]
    have hrpow_le : (2 * (L : ℝ) * N * A) ^ ε ≤ (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε :=
      Real.rpow_le_rpow (by positivity) hZ_ge hε.le
    have hϑ_ge1 : (1 : ℝ) ≤ 1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N) := by
      have hnn : (0 : ℝ) ≤ (|ϑ| : ℝ) * A / ((b : ℝ) * M * N) := by positivity
      linarith only [hnn]
    have h1' : ‖sumUStarZero b η L M N A Lset ϑ lam ν‖ ≤
        (C₁ + C₂) * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 * (A * (L : ℝ) ^ 2 * N ^ 2) := by
      have h1a : C₁ * (2 * (L : ℝ) * N * A) ^ ε ≤
          (C₁ + C₂) * (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε :=
        mul_le_mul (by linarith only [hC₂]) hrpow_le (by positivity) (by positivity)
      have h1b : C₁ * (2 * (L : ℝ) * N * A) ^ ε * 1 ≤
          (C₁ + C₂) * (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε *
            (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) :=
        mul_le_mul h1a hϑ_ge1 zero_le_one (by positivity)
      rw [mul_one] at h1b
      have h1c := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1b (sq_nonneg (l2Norm (dyadic A) ν)))
        (by positivity : 0 ≤ A * (L : ℝ) ^ 2 * N ^ 2)
      exact h1.trans h1c
    have h2' : ‖sumUStarNonzero b η L M N A Lset ϑ lam ν‖ ≤
        (C₁ + C₂) * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) := by
      have hC_le : C₂ ≤ C₁ + C₂ := by linarith only [hC₁]
      have hnn : 0 ≤ ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) := by positivity
      have hmul : C₂ * (((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N)) ≤
          (C₁ + C₂) * (((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N)) :=
        mul_le_mul_of_nonneg_right hC_le hnn
      have h2_eq : C₂ * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) =
          C₂ * (((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N)) := by ring
      have hC_eq : (C₁ + C₂) * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) =
          (C₁ + C₂) * (((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N)) := by ring
      linarith only [h2, hmul, h2_eq, hC_eq]
    have hden : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ) = 4 := by norm_num
    rw [hden]
    have htri := norm_add_le (sumUStarZero b η L M N A Lset ϑ lam ν)
      (sumUStarNonzero b η L M N A Lset ϑ lam ν)
    have hcomb := add_le_add h1' h2'
    have hfinal :
        (C₁ + C₂) * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 * (A * (L : ℝ) ^ 2 * N ^ 2) +
        (C₁ + C₂) * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) =
        4 * (C₁ + C₂) * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N +
           A * (L : ℝ) ^ 2 * N ^ 2) / 4 := by ring
    exact htri.trans (hcomb.trans (le_of_eq hfinal))
  · rw [sumUStar_eq_zero_of_not_ones b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ hAmp hones, norm_zero]
    positivity

end BettinChandee
