import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.IntermediateStructure
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.ConcurrentLines
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.NonConcurrentLines

namespace Conjectures.Goldbach.GreenTao2013

open Classical

/-! ### Green-Tao Propositions 6.3, 6.1, and 6.13 (Strong Structure Theorem) -/

/-- Removing points from `P` increases the number of ordinary lines by at most `|P \ P'| * |P'|`. -/
lemma ordinaryLines_subset_le {P' P : Finset RP2} (hsub : P' ⊆ P) :
    (ordinaryLines P').card ≤ (ordinaryLines P).card + (P \ P').card * P'.card := by
  let S_new := (ordinaryLines P') \ (ordinaryLines P)
  have hsplit : (ordinaryLines P').card ≤ (ordinaryLines P).card + S_new.card := by
    have hcov : ordinaryLines P' ⊆ ordinaryLines P ∪ S_new := by
      intro l hl
      by_cases h : l ∈ ordinaryLines P
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hl, h⟩)
    exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  suffices hnew : S_new.card ≤ (P \ P').card * P'.card by omega
  let thru (q : RP2) : Finset RP2 := S_new.filter (fun l => incident q l)
  have hcov_new : S_new ⊆ (P \ P').biUnion thru := by
    intro l hl
    have hl_ord' := (Finset.mem_sdiff.mp hl).1
    have hl_notP := (Finset.mem_sdiff.mp hl).2
    have hl_lines' := (Finset.mem_filter.mp hl_ord').1
    have hl_card' : (linePoints P' l).card = 2 := (Finset.mem_filter.mp hl_ord').2
    have hl_sub_lp : linePoints P' l ⊆ linePoints P l :=
      fun p hp => Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    have hl_linesP : l ∈ linesOf P := by
      obtain ⟨⟨p1, p2⟩, hp12, rfl⟩ := Finset.mem_image.mp hl_lines'
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp12
      exact Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_offDiag.mpr ⟨hsub h1, hsub h2, hne⟩, rfl⟩
    have hl_cardP_ne2 : (linePoints P l).card ≠ 2 := fun h =>
      hl_notP (Finset.mem_filter.mpr ⟨hl_linesP, h⟩)
    have hl_cardP_ge2 : 2 ≤ (linePoints P l).card := two_le_card_linePoints hl_linesP
    have hsdiff_pos : 0 < (linePoints P l \ linePoints P' l).card := by
      rw [Finset.card_sdiff_of_subset hl_sub_lp, hl_card']; omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hsdiff_pos
    have hqP : q ∈ P := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1
    have hql : incident q l := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
    have hq_notP' : q ∉ P' := fun h => (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨h, hql⟩)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqP, hq_notP'⟩, Finset.mem_filter.mpr ⟨hl, hql⟩⟩
  calc S_new.card ≤ ((P \ P').biUnion thru).card := Finset.card_le_card hcov_new
    _ ≤ ∑ q ∈ P \ P', (thru q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ P \ P', P'.card := Finset.sum_le_sum (fun q hq => by
        have hq_notP' : q ∉ P' := (Finset.mem_sdiff.mp hq).2
        have hpick : ∀ l ∈ thru q, ∃ p ∈ P', incident p l := fun l hl => by
          have hl_ord' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).1
          have hpos : 0 < (linePoints P' l).card := by rw [(Finset.mem_filter.mp hl_ord').2]; omega
          obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
          exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
        let f : RP2 → RP2 := fun l =>
          if h : l ∈ thru q then Classical.choose (hpick l h) else q
        have hinj : Set.InjOn f ((thru q) : Set RP2) := by
          intro l1 hl1 l2 hl2 heq
          dsimp only [f] at heq
          have hl1' : l1 ∈ thru q := Finset.mem_coe.mp hl1
          have hl2' : l2 ∈ thru q := Finset.mem_coe.mp hl2
          simp only [hl1', hl2', ↓reduceDIte] at heq
          have hp1 := Classical.choose_spec (hpick l1 hl1)
          have hp2 := Classical.choose_spec (hpick l2 hl2)
          set p1 := Classical.choose (hpick l1 hl1)
          have hqne : q ≠ p1 := fun h => hq_notP' (h ▸ hp1.1)
          exact (join_unique hqne (Finset.mem_filter.mp hl1').2 hp1.2).trans
            (join_unique hqne (Finset.mem_filter.mp hl2').2 (heq ▸ hp2.2)).symm
        calc (thru q).card = ((thru q).image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ P'.card := Finset.card_le_card (fun p hp => by
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
              dsimp only [f]; simp only [hl, ↓reduceDIte]
              exact (Classical.choose_spec (hpick l hl)).1))
    _ = (P \ P').card * P'.card := by rw [Finset.sum_const, smul_eq_mul]

/-- Green-Tao Proposition 6.3: Unified lower bound for points on a union of `m ≥ 2` lines,
    each containing `≥ ε * n` points (combining concurrent Proposition 6.4 and non-concurrent Proposition 6.6). -/
theorem lines_union_prop_6_3 {P L : Finset RP2} {ε : ℝ}
    (hε : 0 < ε) (hL2 : 2 ≤ L.card)
    (hcov : ∀ p ∈ P, ∃ l ∈ L, incident p l)
    (hline : ∀ l ∈ L, ε * (P.card : ℝ) ≤ (linePoints P l).card)
    (hm_n : (L.card : ℝ) ^ 10000 ≤ (P.card : ℝ))
    (hε_n : ε⁻¹ ^ 10000 ≤ (P.card : ℝ))
    (hn_big : (2 : ℝ) ^ 50000 ≤ (P.card : ℝ)) :
    ε ^ 12 * (P.card : ℝ) ^ 2 / ((2 : ℝ) ^ 56 * (L.card : ℝ) ^ 6) ≤ (ordinaryLines P).card := by
  by_cases hconc : ∃ O : RP2, ∀ l ∈ L, incident O l
  · obtain ⟨O, hO⟩ := hconc
    set n := P.card
    set m := L.card
    have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ 50000).trans hn_big
    have hε_le1 : ε ≤ 1 := by
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < m)
      have h1 : ε * (n : ℝ) ≤ (linePoints P l).card := hline l hl
      have h2 : ((linePoints P l).card : ℝ) ≤ n := by exact_mod_cast Finset.card_filter_le _ _
      nlinarith only [h1, h2, hn1]
    have hεn_ge24 : 24 ≤ ε * (n : ℝ) := by
      have h1 : 24 * ε⁻¹ ≤ (n : ℝ) := by
        have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) :=
          (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 50000)).trans hn_big
        have h3 := mul_pow_le_of_le_pow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ ε⁻¹)
          (by norm_num : (0 : ℝ) ≤ 1) hn1 (by omega : 0 < 10000) h2k hε_n
          (by rw [one_pow]; exact hn1) (pa := 5) (pb := 1) (pc := 0) (by omega)
        have h24 : (24 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
        nlinarith only [h3, h24, show (0 : ℝ) ≤ ε⁻¹ by positivity]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
      rwa [← mul_assoc, mul_comm ε 24, mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), mul_one] at h2
    set t : ℕ := Nat.floor (ε * (n : ℝ)) - 2
    have hfl_ge24 : 24 ≤ Nat.floor (ε * (n : ℝ)) := Nat.le_floor hεn_ge24
    have ht10 : 10 ≤ t := by omega
    have hlt : ∀ l ∈ L, t + 2 ≤ (linePoints P l).card := fun l hl => by
      have h1 : Nat.floor (ε * (n : ℝ)) ≤ (linePoints P l).card := Nat.floor_le_of_le (hline l hl)
      omega
    have h64 := concurrent_lines_prop_6_4 P O L hL2 hO t ht10 hlt hcov
    have h64R : (t : ℝ) ^ 2 ≤ 100 * ((ordinaryLines P).card : ℝ) := by exact_mod_cast h64
    have ht_ge : ε * (n : ℝ) / 2 ≤ (t : ℝ) := by
      have h1 : ε * (n : ℝ) - 1 < (Nat.floor (ε * (n : ℝ)) : ℝ) := by
        have := Nat.lt_floor_add_one (ε * (n : ℝ)); linarith only [this]
      have ht_eq : (t : ℝ) = (Nat.floor (ε * (n : ℝ)) : ℝ) - 2 := by
        dsimp only [t]; rw [Nat.cast_sub (by omega)]; norm_num
      linarith only [h1, ht_eq, hεn_ge24]
    have hsq : ε ^ 2 * (n : ℝ) ^ 2 / 4 ≤ (t : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) ht_ge 2
      linarith only [h, show (ε * (n : ℝ) / 2) ^ 2 = ε ^ 2 * (n : ℝ) ^ 2 / 4 by ring]
    have hord2 : ε ^ 2 * (n : ℝ) ^ 2 / 400 ≤ (ordinaryLines P).card := by linarith only [h64R, hsq]
    have h1 : ε ^ 12 ≤ ε ^ 2 := by
      have : ε ^ 10 ≤ 1 := pow_le_one₀ (le_of_lt hε) hε_le1
      nlinarith only [this, show (0 : ℝ) ≤ ε ^ 2 by positivity, show ε ^ 12 = ε ^ 2 * ε ^ 10 by ring]
    have h2 : (400 : ℝ) ≤ (2 : ℝ) ^ 56 * (m : ℝ) ^ 6 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
      nlinarith only [hm6, show (400 : ℝ) ≤ (2 : ℝ) ^ 56 by norm_num]
    have h3 : ε ^ 12 / ((2 : ℝ) ^ 56 * (m : ℝ) ^ 6) ≤ ε ^ 2 / 400 :=
      div_le_div₀ (by positivity) h1 (by norm_num) h2
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    linarith only [hord2, h4, show ε ^ 12 / ((2 : ℝ) ^ 56 * (m : ℝ) ^ 6) * (n : ℝ) ^ 2 =
      ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 56 * (m : ℝ) ^ 6) by ring]
  · push Not at hconc
    exact nonconcurrent_lines_prop_6_6 hε hcov (fun O h => by obtain ⟨l, hl, hni⟩ := hconc O; exact hni (h l hl)) hline hm_n hε_n hn_big

/-- Descending threshold sequence for the pigeonhole step in Proposition 6.1. -/
private noncomputable def prop61Thresh (M : ℕ) : ℕ → ℝ
  | 0 => 1 / (6 * ((max M 1 : ℕ) : ℝ))
  | k + 1 => (prop61Thresh M k) ^ 12 / ((2 : ℝ) ^ 60 * ((max M 1 : ℕ) : ℝ) ^ 7)

private lemma prop61Thresh_pos (M k : ℕ) : 0 < prop61Thresh M k := by
  induction k with
  | zero => dsimp only [prop61Thresh]; positivity
  | succ k ih => dsimp only [prop61Thresh]; positivity

private lemma prop61Thresh_le_one (M k : ℕ) : prop61Thresh M k ≤ 1 := by
  induction k with
  | zero =>
    dsimp only [prop61Thresh]
    have h1 : (1 : ℝ) ≤ 6 * ((max M 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((max M 1 : ℕ) : ℝ) := by exact_mod_cast (le_max_right M 1)
      linarith only [this]
    exact div_le_one_of_le₀ h1 (by positivity)
  | succ k ih =>
    dsimp only [prop61Thresh]
    have hnum : (prop61Thresh M k) ^ 12 ≤ 1 := pow_le_one₀ (le_of_lt (prop61Thresh_pos M k)) ih
    have hden : (1 : ℝ) ≤ (2 : ℝ) ^ 60 * ((max M 1 : ℕ) : ℝ) ^ 7 := by
      have h1 : (1 : ℝ) ≤ ((max M 1 : ℕ) : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (le_max_right M 1))
      nlinarith only [h1, show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
    exact (div_le_one (by positivity)).mpr (hnum.trans hden)

private lemma prop61Thresh_anti (M : ℕ) : Antitone (prop61Thresh M) := by
  refine antitone_nat_of_succ_le (fun k => ?_)
  dsimp only [prop61Thresh]
  have hp := prop61Thresh_pos M k
  have h1 := prop61Thresh_le_one M k
  have hpow : (prop61Thresh M k) ^ 12 ≤ prop61Thresh M k := by
    have : (prop61Thresh M k) ^ 11 ≤ 1 := pow_le_one₀ (le_of_lt hp) h1
    nlinarith only [this, hp, show (prop61Thresh M k) ^ 12 = prop61Thresh M k * (prop61Thresh M k) ^ 11 by ring]
  have hden : (1 : ℝ) ≤ (2 : ℝ) ^ 60 * ((max M 1 : ℕ) : ℝ) ^ 7 := by
    have h1 : (1 : ℝ) ≤ ((max M 1 : ℕ) : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (le_max_right M 1))
    nlinarith only [h1, show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
  exact (div_le_iff₀ (by positivity)).mpr (hpow.trans (le_mul_of_one_le_right (le_of_lt hp) hden))

/-- Pigeonhole on a monotone chain of subsets of a finite set of size `≤ M`:
    there exists `k ≤ M` where two consecutive subsets are equal. -/
private lemma exists_plateau_finset {α : Type*} {L0 : Finset α} {M : ℕ}
    (hL0 : L0.card ≤ M) (f : ℕ → Finset α)
    (hsub : ∀ k, f k ⊆ L0) (hmono : ∀ k, f k ⊆ f (k + 1)) :
    ∃ k ≤ M, f k = f (k + 1) := by
  by_contra hall
  push Not at hall
  have hgrow : ∀ k ≤ M + 1, k ≤ (f k).card := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have hne : f k ≠ f (k + 1) := hall k (by omega)
      have hss : f k ⊂ f (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, hne⟩
      have hlt : (f k).card < (f (k + 1)).card := Finset.card_lt_card hss
      have := ih (by omega)
      omega
  have h1 := hgrow (M + 1) (le_refl _)
  have h2 := Finset.card_le_card (hsub (M + 1))
  omega

set_option maxRecDepth 2000 in
/-- Green-Tao Proposition 6.1: If `P` is covered by at most `M` lines and spans at most `K * |P|`
    ordinary lines, then for sufficiently large `|P| ≥ N0(M, K)`, all but at most `3 * K` points of `P`
    lie on a single line of the family. -/
theorem exists_lines_structure_prop_6_1 (M K : ℕ) :
    ∃ N0 : ℕ, ∀ (P : Finset RP2) (ls : List RP2),
      N0 ≤ P.card → ls.length ≤ M →
      (∀ p ∈ P, ∃ l ∈ ls, incident p l) →
      (ordinaryLines P).card ≤ K * P.card →
      ∃ l ∈ ls, (P.filter (fun p => ¬ incident p l)).card ≤ 3 * K := by
  set M1 : ℕ := max M 1
  set tMin : ℝ := prop61Thresh M (M + 1)
  have htMin_pos : 0 < tMin := prop61Thresh_pos M (M + 1)
  let N0 : ℕ := max (max (2 * (Nat.ceil ((2 : ℝ) ^ 50000) + 1)) (2 * (Nat.ceil ((M1 : ℝ) ^ 10000) + 1)))
    (max (2 * (Nat.ceil (tMin⁻¹ ^ 10000) + 1))
         (Nat.ceil (((K : ℝ) + 1) * (2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6 / tMin ^ 12) + 10))
  refine ⟨N0, fun P ls hcard hlen hcov hord => ?_⟩
  let L0 : Finset RP2 := ls.toFinset
  have hL0_card : L0.card ≤ M := (List.toFinset_card_le ls).trans hlen
  have hL0_M1 : L0.card ≤ M1 := hL0_card.trans (le_max_left M 1)
  have hM1_pos : (0 : ℝ) < M1 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1))
  by_cases hmaj : ∃ l ∈ L0, 2 * P.card ≤ 3 * (linePoints P l).card
  · obtain ⟨l, hl0, h23⟩ := hmaj
    exact ⟨l, List.mem_toFinset.mp hl0, lemma_6_2_single_line P l K hord h23⟩
  exfalso
  push Not at hmaj
  set n := P.card
  have hn_pos : 0 < n := by
    have : 10 ≤ N0 := le_trans (Nat.le_add_left 10 _) (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  let f : ℕ → Finset RP2 := fun k => L0.filter (fun l => prop61Thresh M k * (n : ℝ) ≤ (linePoints P l).card)
  have hf_sub : ∀ k, f k ⊆ L0 := fun _ => Finset.filter_subset _ _
  have hf_mono : ∀ k, f k ⊆ f (k + 1) := fun k l hl => by
    have h1 := Finset.mem_filter.mp hl
    have hle : prop61Thresh M (k + 1) * (n : ℝ) ≤ prop61Thresh M k * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (prop61Thresh_anti M (Nat.le_succ k)) (Nat.cast_nonneg n)
    exact Finset.mem_filter.mpr ⟨h1.1, hle.trans h1.2⟩
  obtain ⟨k, hkM, hplat⟩ := exists_plateau_finset hL0_card f hf_sub hf_mono
  let L' := f k
  have hL'_ge2 : 2 ≤ L'.card := by
    have hf0_le : (f 0).card ≤ L'.card := Finset.card_le_card (by
      have hle : prop61Thresh M k ≤ prop61Thresh M 0 := prop61Thresh_anti M (Nat.zero_le k)
      intro l hl; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1,
        (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans (Finset.mem_filter.mp hl).2⟩)
    suffices h2 : 2 ≤ (f 0).card by omega
    by_contra hlt2; push Not at hlt2
    have hcov_sum : (n : ℝ) ≤ ∑ l ∈ L0, ((linePoints P l).card : ℝ) := by
      have hsub : P ⊆ L0.biUnion (fun l => linePoints P l) := fun p hp => by
        obtain ⟨l, hl, hinc⟩ := hcov p hp
        exact Finset.mem_biUnion.mpr ⟨l, List.mem_toFinset.mpr hl, Finset.mem_filter.mpr ⟨hp, hinc⟩⟩
      have h1 : n ≤ ∑ l ∈ L0, (linePoints P l).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast h1
    have hsplit_sum : ∑ l ∈ L0, ((linePoints P l).card : ℝ) =
        (∑ l ∈ f 0, ((linePoints P l).card : ℝ)) + (∑ l ∈ L0 \ f 0, ((linePoints P l).card : ℝ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hf_sub 0)]
    have hsmall_sum : ∑ l ∈ L0 \ f 0, ((linePoints P l).card : ℝ) ≤ (n : ℝ) / 6 := by
      have hterm : ∀ l ∈ L0 \ f 0, ((linePoints P l).card : ℝ) ≤ (1 / (6 * (M1 : ℝ))) * (n : ℝ) := fun l hl => by
        have hnot : ¬ (prop61Thresh M 0 * (n : ℝ) ≤ (linePoints P l).card) := fun h =>
          (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hl).1, h⟩)
        dsimp only [prop61Thresh] at hnot; linarith only [hnot]
      calc ∑ l ∈ L0 \ f 0, ((linePoints P l).card : ℝ)
          ≤ ∑ _l ∈ L0 \ f 0, ((1 / (6 * (M1 : ℝ))) * (n : ℝ)) := Finset.sum_le_sum hterm
        _ = ((L0 \ f 0).card : ℝ) * ((1 / (6 * (M1 : ℝ))) * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M1 : ℝ) * ((1 / (6 * (M1 : ℝ))) * (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans hL0_M1)
        _ = (n : ℝ) / 6 := by field_simp [ne_of_gt hM1_pos]
    have hbig_sum : ∑ l ∈ f 0, ((linePoints P l).card : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
      have hterm : ∀ l ∈ f 0, ((linePoints P l).card : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := fun l hl => by
        have h := hmaj l ((hf_sub 0) hl)
        have hR : 3 * ((linePoints P l).card : ℝ) < 2 * (n : ℝ) := by exact_mod_cast h
        linarith only [hR]
      calc ∑ l ∈ f 0, ((linePoints P l).card : ℝ)
          ≤ ∑ _l ∈ f 0, ((2 / 3 : ℝ) * (n : ℝ)) := Finset.sum_le_sum hterm
        _ = ((f 0).card : ℝ) * ((2 / 3 : ℝ) * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * ((2 / 3 : ℝ) * (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (by omega : (f 0).card ≤ 1)
        _ = (2 / 3 : ℝ) * (n : ℝ) := one_mul _
    linarith only [hcov_sum, hsplit_sum, hsmall_sum, hbig_sum, hn_posR]
  -- Define P' = points covered by L'
  let P' := P.filter (fun p => ∃ l ∈ L', incident p l)
  have hP'_sub : P' ⊆ P := Finset.filter_subset _ _
  have hrem_card : ((P \ P').card : ℝ) ≤ (M1 : ℝ) * prop61Thresh M (k + 1) * (n : ℝ) := by
    have hsub : P \ P' ⊆ (L0 \ L').biUnion (fun l => linePoints P l) := by
      intro p hp
      have hpP := (Finset.mem_sdiff.mp hp).1
      have hp_not := (Finset.mem_sdiff.mp hp).2
      obtain ⟨l, hl_ls, hinc⟩ := hcov p hpP
      have hl0 : l ∈ L0 := List.mem_toFinset.mpr hl_ls
      have hl_not : l ∉ L' := fun hl' => hp_not (Finset.mem_filter.mpr ⟨hpP, l, hl', hinc⟩)
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_sdiff.mpr ⟨hl0, hl_not⟩, Finset.mem_filter.mpr ⟨hpP, hinc⟩⟩
    have h1 : ((P \ P').card : ℝ) ≤ ∑ l ∈ L0 \ L', ((linePoints P l).card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    have hterm : ∀ l ∈ L0 \ L', ((linePoints P l).card : ℝ) ≤ prop61Thresh M (k + 1) * (n : ℝ) := fun l hl => by
      have hl0 := (Finset.mem_sdiff.mp hl).1
      have hl_not : l ∉ f (k + 1) := by rw [← hplat]; exact (Finset.mem_sdiff.mp hl).2
      have hnot : ¬ (prop61Thresh M (k + 1) * (n : ℝ) ≤ (linePoints P l).card) := fun h =>
        hl_not (Finset.mem_filter.mpr ⟨hl0, h⟩)
      linarith only [hnot]
    calc ((P \ P').card : ℝ) ≤ ∑ l ∈ L0 \ L', ((linePoints P l).card : ℝ) := h1
      _ ≤ ∑ _l ∈ L0 \ L', (prop61Thresh M (k + 1) * (n : ℝ)) := Finset.sum_le_sum hterm
      _ = ((L0 \ L').card : ℝ) * (prop61Thresh M (k + 1) * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M1 : ℝ) * (prop61Thresh M (k + 1) * (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by have := prop61Thresh_pos M (k + 1); positivity)
          exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans hL0_M1)
      _ = (M1 : ℝ) * prop61Thresh M (k + 1) * (n : ℝ) := by ring
  have hP'_ge_half : (n : ℝ) / 2 ≤ P'.card := by
    have hMt : (M1 : ℝ) * prop61Thresh M (k + 1) ≤ 1 / 2 := by
      have h1 : prop61Thresh M (k + 1) ≤ prop61Thresh M 0 := prop61Thresh_anti M (Nat.zero_le _)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM1_pos)
      have h3 : (M1 : ℝ) * prop61Thresh M 0 = 1 / 6 := by
        dsimp only [prop61Thresh, M1]; field_simp [ne_of_gt hM1_pos]
      linarith only [h2, h3]
    have hsplit : (P \ P').card + P'.card = n := Finset.card_sdiff_add_card_eq_card hP'_sub
    have hsplitR : ((P \ P').card : ℝ) + P'.card = n := by exact_mod_cast hsplit
    have hrem2 : ((P \ P').card : ℝ) ≤ (n : ℝ) / 2 := by nlinarith only [hrem_card, hMt, hn_posR]
    linarith only [hsplitR, hrem2]
  -- Apply Proposition 6.3 to (P', L') with ε = prop61Thresh M k
  set ε : ℝ := prop61Thresh M k
  have hε_pos : 0 < ε := prop61Thresh_pos M k
  have htMin_le_ε : tMin ≤ ε := prop61Thresh_anti M (by omega : k ≤ M + 1)
  have hline' : ∀ l ∈ L', ε * (P'.card : ℝ) ≤ (linePoints P' l).card := fun l hl => by
    have hlp_eq : linePoints P' l = linePoints P l := by
      ext p; simp only [linePoints, Finset.mem_filter, P']
      exact ⟨fun ⟨⟨hpP, _⟩, hinc⟩ => ⟨hpP, hinc⟩, fun ⟨hpP, hinc⟩ => ⟨⟨hpP, ⟨l, hl, hinc⟩⟩, hinc⟩⟩
    rw [hlp_eq]
    have h1 : ε * (n : ℝ) ≤ (linePoints P l).card := (Finset.mem_filter.mp hl).2
    have h2 : (P'.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card hP'_sub
    nlinarith only [h1, h2, hε_pos]
  have hn'_50k : (2 : ℝ) ^ 50000 ≤ P'.card := by
    have h1 : 2 * (Nat.ceil ((2 : ℝ) ^ 50000) + 1) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcard
    have h1R : (2 : ℝ) * (Nat.ceil ((2 : ℝ) ^ 50000) : ℝ) ≤ n := by
      have : 2 * Nat.ceil ((2 : ℝ) ^ 50000) ≤ n := by omega
      exact_mod_cast this
    have hceil : (2 : ℝ) ^ 50000 ≤ (Nat.ceil ((2 : ℝ) ^ 50000) : ℝ) := Nat.le_ceil _
    linarith only [h1R, hceil, hP'_ge_half]
  have hm'_n : (L'.card : ℝ) ^ 10000 ≤ P'.card := by
    have h1 : 2 * (Nat.ceil ((M1 : ℝ) ^ 10000) + 1) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcard
    have h1R : (2 : ℝ) * (Nat.ceil ((M1 : ℝ) ^ 10000) : ℝ) ≤ n := by
      have : 2 * Nat.ceil ((M1 : ℝ) ^ 10000) ≤ n := by omega
      exact_mod_cast this
    have hceil : (M1 : ℝ) ^ 10000 ≤ (Nat.ceil ((M1 : ℝ) ^ 10000) : ℝ) := Nat.le_ceil _
    have hLm : (L'.card : ℝ) ≤ M1 := by exact_mod_cast ((Finset.card_le_card (hf_sub k)).trans hL0_M1)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hLm 10000
    linarith only [h1R, hceil, hP'_ge_half, hpow]
  have hε'_n : ε⁻¹ ^ 10000 ≤ P'.card := by
    have hinv : ε⁻¹ ≤ tMin⁻¹ := inv_anti₀ htMin_pos htMin_le_ε
    have hpow := pow_le_pow_left₀ (by positivity) hinv 10000
    have h1 : 2 * (Nat.ceil (tMin⁻¹ ^ 10000) + 1) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcard
    have h1R : (2 : ℝ) * (Nat.ceil (tMin⁻¹ ^ 10000) : ℝ) ≤ n := by
      have : 2 * Nat.ceil (tMin⁻¹ ^ 10000) ≤ n := by omega
      exact_mod_cast this
    have hceil : tMin⁻¹ ^ 10000 ≤ (Nat.ceil (tMin⁻¹ ^ 10000) : ℝ) := Nat.le_ceil _
    linarith only [hpow, h1R, hceil, hP'_ge_half]
  have h63 := lines_union_prop_6_3 hε_pos hL'_ge2
    (fun p hp => (Finset.mem_filter.mp hp).2) hline' hm'_n hε'_n hn'_50k
  -- Compare lower bound from Prop 6.3 with upper bound from ordinaryLines_subset_le
  have hup := ordinaryLines_subset_le hP'_sub
  have hupR : ((ordinaryLines P').card : ℝ) ≤ (K : ℝ) * (n : ℝ) + ((P \ P').card : ℝ) * (n : ℝ) := by
    have h1 : (ordinaryLines P').card ≤ K * n + (P \ P').card * n :=
      hup.trans (Nat.add_le_add hord (Nat.mul_le_mul_left _ (Finset.card_le_card hP'_sub)))
    exact_mod_cast h1
  have hlb_n : ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 58 * (M1 : ℝ) ^ 6) ≤ (ordinaryLines P').card := by
    have hLm : (L'.card : ℝ) ≤ M1 := by exact_mod_cast ((Finset.card_le_card (hf_sub k)).trans hL0_M1)
    have hL6 : (L'.card : ℝ) ^ 6 ≤ (M1 : ℝ) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLm 6
    have hsq : (n : ℝ) ^ 2 / 4 ≤ (P'.card : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hP'_ge_half 2
      linarith only [h, show ((n : ℝ) / 2) ^ 2 = (n : ℝ) ^ 2 / 4 by ring]
    have h1 : ε ^ 12 * ((n : ℝ) ^ 2 / 4) / ((2 : ℝ) ^ 56 * (M1 : ℝ) ^ 6) ≤
        ε ^ 12 * (P'.card : ℝ) ^ 2 / ((2 : ℝ) ^ 56 * (L'.card : ℝ) ^ 6) := by
      apply div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hsq (by positivity))
        (by
        have hLp : (0 : ℝ) < L'.card := by exact_mod_cast (by omega : 0 < L'.card)
        positivity)
        (mul_le_mul_of_nonneg_left hL6 (by positivity))
    have heq : ε ^ 12 * ((n : ℝ) ^ 2 / 4) / ((2 : ℝ) ^ 56 * (M1 : ℝ) ^ 6) =
        ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 58 * (M1 : ℝ) ^ 6) := by ring
    linarith only [h63, h1, heq]
  have hrem_n : ((P \ P').card : ℝ) * (n : ℝ) ≤ ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6) := by
    have h1 := mul_le_mul_of_nonneg_right hrem_card (Nat.cast_nonneg n)
    have h2 : (M1 : ℝ) * prop61Thresh M (k + 1) * (n : ℝ) * (n : ℝ) =
        ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6) := by
      dsimp only [ε, prop61Thresh]; field_simp [ne_of_gt hM1_pos]; ring
    linarith only [h1, h2]
  -- Now (3/4) * ε^12 * n^2 / (2^58 * M1^6) ≤ K * n, contradicting N0!
  have hKn : (K : ℝ) * (n : ℝ) < ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6) := by
    have hn_big2 : ((K : ℝ) + 1) * (2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6 / tMin ^ 12 < (n : ℝ) := by
      have h1 : Nat.ceil (((K : ℝ) + 1) * (2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6 / tMin ^ 12) + 1 ≤ n := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcard; omega
      have h1R : (Nat.ceil (((K : ℝ) + 1) * (2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6 / tMin ^ 12) : ℝ) + 1 ≤ n := by
        exact_mod_cast h1
      have hceil := Nat.le_ceil (((K : ℝ) + 1) * (2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6 / tMin ^ 12)
      linarith only [h1R, hceil]
    have hε12 : tMin ^ 12 ≤ ε ^ 12 := pow_le_pow_left₀ (le_of_lt htMin_pos) htMin_le_ε 12
    have hmul : ((K : ℝ) + 1) < ε ^ 12 * (n : ℝ) / ((2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < tMin ^ 12)).mp hn_big2
      rw [mul_comm (n : ℝ)] at h1
      have h2 : ((K : ℝ) + 1) * (2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6 < ε ^ 12 * (n : ℝ) :=
        lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hε12 (Nat.cast_nonneg n))
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6)).mpr (by linarith only [h2])
    have hKlt : (K : ℝ) < ε ^ 12 * (n : ℝ) / ((2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6) := by linarith only [hmul]
    have hmuln := mul_lt_mul_of_pos_right hKlt hn_posR
    linarith only [hmuln, show ε ^ 12 * (n : ℝ) / ((2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6) * (n : ℝ) =
      ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6) by ring]
  have h4 : ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 58 * (M1 : ℝ) ^ 6) =
      4 * (ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 60 * (M1 : ℝ) ^ 6)) := by ring
  linarith only [hupR, hlb_n, hrem_n, hKn, h4]

/-- Green-Tao Proposition 6.13 (Strong Structure Theorem): For any fixed `K`, there exist
    constants `N0, C` such that every non-collinear `P` with `|P| ≥ N0` and `≤ K * |P|` ordinary
    lines lies (up to `≤ C` points) on either:
    (i) an irreducible cubic,
    (ii) an irreducible conic plus one line (balanced up to `≤ C`), or
    (iii) a single line. -/
theorem strong_structure_prop_6_13 (K : ℕ) :
    ∃ N0 C : ℕ, ∀ P : Finset RP2, N0 ≤ P.card →
      (∀ l : RP2, linePoints P l ≠ P) →
      (ordinaryLines P).card ≤ K * P.card →
      (∃ F : CubicForm, IsIrredCubic F ∧
        (P.filter (fun p => ¬ vanishesCubic F p)).card ≤ C) ∨
      (∃ Q : QuadForm, IsIrredQuad Q ∧ ∃ l : RP2,
        (P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))).card ≤ C ∧
        (P.filter (fun p => vanishesQuad Q p)).card ≤ (P.filter (fun p => ¬ vanishesQuad Q p)).card + C ∧
        (P.filter (fun p => ¬ vanishesQuad Q p)).card ≤ (P.filter (fun p => vanishesQuad Q p)).card + C) ∨
      (∃ l : RP2, (P.filter (fun p => ¬ incident p l)).card ≤ C) := by
  set M5 := prop53M K
  set B5 := prop53B K
  set T5 := prop53T K
  set M_ii := M5 + 10 * B5
  set K_ii := 3 * (K + 9 * M5 ^ 2 + B5)
  set K_iii := 2 * (K + 9 * M5 ^ 2 + M5 * T5)
  obtain ⟨N_ii, h61_ii⟩ := exists_lines_structure_prop_6_1 M_ii K_ii
  obtain ⟨N_iii, h61_iii⟩ := exists_lines_structure_prop_6_1 M5 K_iii
  set C1 := 20 * M5 * B5
  set C2 := max (3 * K_ii) (30 * M5 * B5 + 1)
  set C3 := 3 * K_iii + (9 * M5 ^ 2 + M5 * T5)
  set C := max C1 (max C2 C3)
  set N0 := max (prop53N0 K) (max (3 * N_ii + 3 * (30 * M5 * B5 + 1) + 10)
    (2 * N_iii + 2 * (9 * M5 ^ 2 + M5 * T5) + 10))
  refine ⟨N0, C, fun P hcard hnc hord => ?_⟩
  have h53 := intermediate_structure_prop_5_3 P hnc K hord (le_trans (le_max_left _ _) hcard)
  rcases h53 with ⟨F, hF, hF_off⟩ | ⟨Q, hQ, ls, hls_len, hls_cov, hbal1, hbal2, hord_off⟩ | ⟨ls, hls_len, hoff⟩
  · -- Case (i): irreducible cubic
    exact Or.inl ⟨F, hF, hF_off.trans (le_max_left C1 _)⟩
  · -- Case (ii): irreducible conic + lines
    right; left
    let P_onQ := P.filter (fun p => vanishesQuad Q p)
    let P_offQ := P.filter (fun p => ¬ vanishesQuad Q p)
    have hsplit : P_onQ.card + P_offQ.card = P.card := Finset.card_filter_add_card_filter_not _
    change P_onQ.card ≤ P_offQ.card + 30 * M5 * B5 + 1 at hbal1
    change P_offQ.card ≤ P_onQ.card + 30 * M5 * B5 + 1 at hbal2
    have hN_ii_le : N_ii ≤ P_offQ.card := by
      have : 3 * N_ii + 3 * (30 * M5 * B5 + 1) + 10 ≤ P.card :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcard
      omega
    have hP_le_3off : P.card ≤ 3 * P_offQ.card := by
      have : 3 * (30 * M5 * B5 + 1) + 10 ≤ P.card := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcard; omega
      omega
    have hord_off' : (ordinaryLines P_offQ).card ≤ K_ii * P_offQ.card := by
      calc (ordinaryLines P_offQ).card ≤ (K + 9 * M5 ^ 2 + B5) * P.card := hord_off
        _ ≤ (K + 9 * M5 ^ 2 + B5) * (3 * P_offQ.card) := Nat.mul_le_mul_left _ hP_le_3off
        _ = K_ii * P_offQ.card := by dsimp only [K_ii]; ring
    obtain ⟨l, _, hl_off⟩ := h61_ii P_offQ ls hN_ii_le hls_len
      (fun p hp => hls_cov p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) hord_off'
    have hC_bal : 30 * M5 * B5 + 1 ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    refine ⟨Q, hQ, l, ?_, by change P_onQ.card ≤ P_offQ.card + C; omega, by change P_offQ.card ≤ P_onQ.card + C; omega⟩
    have hsub : P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l)) ⊆ P_offQ.filter (fun p => ¬ incident p l) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hnot⟩
      push Not at hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpP, hnot.1⟩, hnot.2⟩
    exact (Finset.card_le_card hsub).trans (hl_off.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
  · -- Case (iii): union of lines
    right; right
    let P_on := P.filter (fun p => ∃ l ∈ ls, incident p l)
    let P_off := P.filter (fun p => ∀ l ∈ ls, ¬ incident p l)
    have hsplit : P_on.card + P_off.card = P.card := by
      have heq : P_off = P.filter (fun p => ¬ ∃ l ∈ ls, incident p l) := by
        ext p; simp only [P_off, Finset.mem_filter, not_exists, not_and]
      rw [heq]; exact Finset.card_filter_add_card_filter_not _
    change P_off.card ≤ 9 * M5 ^ 2 + M5 * T5 at hoff
    have hN_iii_le : N_iii ≤ P_on.card := by
      have : 2 * N_iii + 2 * (9 * M5 ^ 2 + M5 * T5) + 10 ≤ P.card :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcard
      omega
    have hP_le_2on : P.card ≤ 2 * P_on.card := by
      have : 2 * (9 * M5 ^ 2 + M5 * T5) + 10 ≤ P.card := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcard; omega
      omega
    have hsdiff_eq : P \ P_on = P_off := by
      ext p; simp only [Finset.mem_sdiff, P_on, P_off, Finset.mem_filter, not_and, not_exists]
      exact ⟨fun ⟨hpP, h⟩ => ⟨hpP, h hpP⟩, fun ⟨hpP, h⟩ => ⟨hpP, fun _ => h⟩⟩
    have hord_on : (ordinaryLines P_on).card ≤ K_iii * P_on.card := by
      have h1 := ordinaryLines_subset_le (Finset.filter_subset _ P : P_on ⊆ P)
      rw [hsdiff_eq] at h1
      have h2 : (ordinaryLines P_on).card ≤ K * P.card + (9 * M5 ^ 2 + M5 * T5) * P_on.card :=
        h1.trans (Nat.add_le_add hord (Nat.mul_le_mul_right _ hoff))
      have h3 : K * P.card ≤ K * (2 * P_on.card) := Nat.mul_le_mul_left _ hP_le_2on
      have h4 : (9 * M5 ^ 2 + M5 * T5) * P_on.card ≤ 2 * (9 * M5 ^ 2 + M5 * T5) * P_on.card :=
        Nat.mul_le_mul_right _ (by omega)
      have hK_eq : K * (2 * P_on.card) + 2 * (9 * M5 ^ 2 + M5 * T5) * P_on.card = K_iii * P_on.card := by
        dsimp only [K_iii]; ring
      omega
    obtain ⟨l, _, hl_off⟩ := h61_iii P_on ls hN_iii_le hls_len
      (fun p hp => (Finset.mem_filter.mp hp).2) hord_on
    refine ⟨l, ?_⟩
    have hsub : P.filter (fun p => ¬ incident p l) ⊆ P_on.filter (fun p => ¬ incident p l) ∪ P_off := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hni⟩
      by_cases hon : ∃ l' ∈ ls, incident p l'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpP, hon⟩, hni⟩)
      · push Not at hon
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, hon⟩)
    have htot := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hl_off hoff)
    exact htot.trans (le_trans (le_max_right _ _) (le_max_right _ _))

end Conjectures.Goldbach.GreenTao2013
