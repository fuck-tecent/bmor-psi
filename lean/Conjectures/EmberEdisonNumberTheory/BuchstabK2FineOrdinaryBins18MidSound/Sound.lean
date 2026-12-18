import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTaylorMassSound.Mass
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18MidSound.Checker

/-! Middle-range validity from concatenating the elementary bin certificates. -/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small
open BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
open BuchstabSwitchingK2.FiniteSlabs.Bins18U19

private lemma oddPrimesIoc_union_disj {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    oddPrimesIoc A C = oddPrimesIoc A B ∪ oddPrimesIoc B C ∧
      Disjoint (oddPrimesIoc A B) (oddPrimesIoc B C) := by
  constructor
  · ext p
    simp only [oddPrimesIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ B
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hBC⟩, hp⟩
      · exact ⟨⟨lt_of_le_of_lt hAB h1, h2⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [oddPrimesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    lia
private lemma mergeSummary_cnt_sLo {A B C : ℕ} {a b : ElemSummary}
    (hAB : A ≤ B) (hBC : B ≤ C) (ha_nn : 0 ≤ a.sLo) (hb_nn : 0 ≤ b.sLo)
    (ha_cnt : a.cnt = (oddPrimesIoc A B).card) (hb_cnt : b.cnt = (oddPrimesIoc B C).card)
    (ha_sLo : (a.sLo : ℝ) / (PREC20 : ℝ) ≤ ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1)))
    (hb_sLo : (b.sLo : ℝ) / (PREC20 : ℝ) ≤ ∏ p ∈ oddPrimesIoc B C, (1 - (1 : ℝ) / ((p : ℝ) - 1))) :
    (mergeSummary a b).cnt = (oddPrimesIoc A C).card ∧
    0 ≤ (mergeSummary a b).sLo ∧
    ((mergeSummary a b).sLo : ℝ) / (PREC20 : ℝ) ≤
      ∏ p ∈ oddPrimesIoc A C, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  have hu := oddPrimesIoc_union_disj hAB hBC
  have hP20_int : (0 : ℤ) < (PREC20 : ℤ) := by unfold PREC20; decide
  have hP20_pos : (0 : ℝ) < (PREC20 : ℝ) := by unfold PREC20; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold mergeSummary; dsimp only; rw [ha_cnt, hb_cnt, hu.1, Finset.card_union_of_disjoint hu.2]
  · unfold mergeSummary floorDiv20; dsimp only
    rcases Int.eq_ofNat_of_zero_le (Int.mul_nonneg ha_nn hb_nn) with ⟨n, hn⟩
    rw [hn]; exact Int.natCast_nonneg _
  · unfold mergeSummary floorDiv20; dsimp only
    rw [hu.1, Finset.prod_union hu.2]
    rcases Int.eq_ofNat_of_zero_le (Int.mul_nonneg ha_nn hb_nn) with ⟨n, hn⟩
    rw [hn]
    have hnd := nat_div_real_le n PREC20 (by unfold PREC20; decide)
    have hnR : (n : ℝ) = (a.sLo : ℝ) * (b.sLo : ℝ) := by exact_mod_cast hn.symm
    have h1 : (((Int.ofNat (n / PREC20) : ℤ) : ℝ)) / (PREC20 : ℝ) ≤
        ((a.sLo : ℝ) / (PREC20 : ℝ)) * ((b.sLo : ℝ) / (PREC20 : ℝ)) := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hmul : ((n : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) =
          ((a.sLo : ℝ) / (PREC20 : ℝ)) * ((b.sLo : ℝ) / (PREC20 : ℝ)) := by rw [hnR]; ring
      exact (div_le_div_of_nonneg_right hnd hP20_pos.le).trans hmul.le
    exact h1.trans (mul_le_mul ha_sLo hb_sLo (div_nonneg (by exact_mod_cast hb_nn) hP20_pos.le)
      ((div_nonneg (by exact_mod_cast ha_nn) hP20_pos.le).trans ha_sLo))

private lemma takeMerge_bins18_sound :
    ∀ (k eStart cur : ℕ) (xs : List ElemSummary) (acc s : ElemSummary) (rest : List ElemSummary),
      eStart ≤ cur → cur + k ≤ 304 →
      (∀ t < xs.length, xs[t]? = some (certElemBin (cur + 1 + t))) →
      (∀ x ∈ xs, 0 ≤ x.sLo) →
      acc.cnt = (oddPrimesIoc (eps16 eStart) (eps16 cur)).card →
      0 ≤ acc.sLo →
      (acc.sLo : ℝ) / (PREC20 : ℝ) ≤
        ∏ p ∈ oddPrimesIoc (eps16 eStart) (eps16 cur), (1 - (1 : ℝ) / ((p : ℝ) - 1)) →
      takeMerge k xs acc = some (s, rest) →
      s.cnt = (oddPrimesIoc (eps16 eStart) (eps16 (cur + k))).card ∧
        0 ≤ s.sLo ∧
        ((s.sLo : ℝ) / (PREC20 : ℝ) ≤
          ∏ p ∈ oddPrimesIoc (eps16 eStart) (eps16 (cur + k)), (1 - (1 : ℝ) / ((p : ℝ) - 1))) ∧
        (∀ t < rest.length, rest[t]? = some (certElemBin (cur + k + 1 + t))) ∧
        (∀ x ∈ rest, 0 ≤ x.sLo)
  | 0, eStart, cur, xs, acc, s, rest, _, _, hxs, hnn, hcnt, hann, hsLo, htm => by
    unfold takeMerge at htm
    injection htm with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rw [Nat.add_zero]
    exact ⟨hcnt, hann, hsLo, hxs, hnn⟩
  | _ + 1, _, _, [], _, _, _, _, _, _, _, _, _, _, htm => by cases htm
  | k + 1, eStart, cur, x :: xs, acc, s, rest, hec, hk304, hxs, hnn, hcnt, hann, hsLo, htm => by
    unfold takeMerge at htm
    have hx_eq : x = certElemBin (cur + 1) := by
      have h0 := hxs 0 (Nat.zero_lt_succ _)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at h0
      exact h0
    have hxv0 := certElemBin_valid (j := cur + 1) (by lia) (by lia)
    have hxv : ElemSummaryValid (eps16 cur) (eps16 (cur + 1)) x := by
      rw [hx_eq]; simpa only [Nat.add_sub_cancel] using hxv0
    have hx_nn : 0 ≤ x.sLo := hnn x List.mem_cons_self
    have hm := mergeSummary_cnt_sLo
      (eps16_mono_le hec (by lia)) (eps16_mono_le (by lia) (by lia))
      hann hx_nn hcnt hxv.cnt_eq hsLo hxv.sLo_le
    have hxs' : ∀ t < xs.length, xs[t]? = some (certElemBin (cur + 1 + 1 + t)) := by
      intro t ht
      have h1 := hxs (t + 1) (Nat.succ_lt_succ ht)
      rw [List.getElem?_cons_succ, show cur + 1 + (t + 1) = cur + 1 + 1 + t by lia] at h1
      exact h1
    have hnn' : ∀ y ∈ xs, 0 ≤ y.sLo := fun y hy => hnn y (List.mem_cons_of_mem x hy)
    have hrec := takeMerge_bins18_sound k eStart (cur + 1) xs (mergeSummary acc x) s rest
      (by lia) (by lia) hxs' hnn' hm.1 hm.2.1 hm.2.2 htm
    have hck : cur + 1 + k = cur + (k + 1) := by lia
    rw [hck] at hrec
    exact hrec

private lemma takeSumMass_sound :
    ∀ (k eStart cur : ℕ) (ms : List ℕ) (acc : ℕ) (mr : MassRest),
      146 ≤ eStart → eStart ≤ cur → cur + k ≤ 304 →
      (∀ t < ms.length, ms[t]? = some (certMass36 (cur + 1 + t))) →
      ∑ p ∈ oddPrimesIoc (eps16 eStart) (eps16 cur), (1 : ℝ) / ((p : ℝ) - 1) ≤
        (acc : ℝ) / (P36 : ℝ) →
      takeSumMass k ms acc = some mr →
      (∑ p ∈ oddPrimesIoc (eps16 eStart) (eps16 (cur + k)), (1 : ℝ) / ((p : ℝ) - 1) ≤
        (mr.sum : ℝ) / (P36 : ℝ)) ∧
      (∀ t < mr.rest.length, mr.rest[t]? = some (certMass36 (cur + k + 1 + t)))
  | 0, eStart, cur, ms, acc, mr, _, _, _, hms, hacc, htm => by
    unfold takeSumMass at htm
    injection htm with hmr
    subst hmr
    rw [Nat.add_zero]
    exact ⟨hacc, hms⟩
  | _ + 1, _, _, [], _, _, _, _, _, _, _, htm => by cases htm
  | k + 1, eStart, cur, m :: ms, acc, mr, h146, hec, hk304, hms, hacc, htm => by
    unfold takeSumMass at htm
    have hm_eq : m = certMass36 (cur + 1) := by
      have h0 := hms 0 (Nat.zero_lt_succ _)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at h0
      exact h0
    have hmv0 := certMass36_valid (j := cur + 1) (by lia) (by lia)
    have hmv : ∑ p ∈ oddPrimesIoc (eps16 cur) (eps16 (cur + 1)), (1 : ℝ) / ((p : ℝ) - 1) ≤
        (m : ℝ) / (P36 : ℝ) := by
      rw [hm_eq]; simpa only [Nat.add_sub_cancel] using hmv0
    have hu := oddPrimesIoc_union_disj (eps16_mono_le hec (by lia)) (eps16_mono_le (Nat.le_succ cur) (by lia))
    have hacc' : ∑ p ∈ oddPrimesIoc (eps16 eStart) (eps16 (cur + 1)), (1 : ℝ) / ((p : ℝ) - 1) ≤
        ((acc + m : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hu.1, Finset.sum_union hu.2]
      have hadd : ((acc + m : ℕ) : ℝ) / (P36 : ℝ) = (acc : ℝ) / (P36 : ℝ) + (m : ℝ) / (P36 : ℝ) := by
        push_cast; ring
      linarith
    have hms' : ∀ t < ms.length, ms[t]? = some (certMass36 (cur + 1 + 1 + t)) := by
      intro t ht
      have h1 := hms (t + 1) (Nat.succ_lt_succ ht)
      rw [List.getElem?_cons_succ, show cur + 1 + (t + 1) = cur + 1 + 1 + t by lia] at h1
      exact h1
    have hrec := takeSumMass_sound k eStart (cur + 1) ms (acc + m) mr h146 (by lia) (by lia) hms' hacc' htm
    have hck : cur + 1 + k = cur + (k + 1) := by lia
    rw [hck] at hrec
    exact hrec

private lemma checkU19Box_sound {stepInv stride j : ℕ} {s : ElemSummary} {m36 : ℕ} {b : PrimeBin18}
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16) (hj : j * stride ≤ 304)
    (hcnt : s.cnt = (oddPrimesIoc (eps16 ((j - 1) * stride)) (eps16 (j * stride))).card)
    (hsLo : (s.sLo : ℝ) / (PREC20 : ℝ) ≤
      ∏ p ∈ oddPrimesIoc (eps16 ((j - 1) * stride)) (eps16 (j * stride)), (1 - (1 : ℝ) / ((p : ℝ) - 1)))
    (hm36 : ∑ p ∈ oddPrimesIoc (eps16 ((j - 1) * stride)) (eps16 (j * stride)), (1 : ℝ) / ((p : ℝ) - 1) ≤
      (m36 : ℝ) / (P36 : ℝ))
    (hchk : checkU19Box s m36 b = true) :
    PrimeBin18Valid stepInv j b := by
  have hbin := bin_eps16_eq hs hprod hj
  unfold checkU19Box at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hempty, hokCnt⟩, hmassNN⟩, hokMass⟩, hsurvPos⟩, hokSurv⟩
  have hP36_eq : (P36 : ℝ) = (S28 : ℝ) * (100000000 : ℝ) := by unfold P36 S28; norm_num
  have hS28_eq : (S28 : ℝ) = (PREC20 : ℝ) * (100000000 : ℝ) := by unfold S28 PREC20; norm_num
  have hP20_pos : (0 : ℝ) < (PREC20 : ℝ) := by unfold PREC20; norm_num
  refine ⟨?_, ?_, ?_, ?_, hmassNN, by lia, ?_⟩
  · rw [hempty]; exact List.nodup_nil
  · intro p hp; rw [hempty] at hp; cases hp
  · rw [hempty, List.toFinset_nil, Finset.sdiff_empty, hbin, ← hcnt]
    exact checkSciCount18_sound hokCnt
  · rw [hempty, List.toFinset_nil, Finset.sdiff_empty, hbin]
    have hmR : (m36 : ℝ) ≤ (b.restMassHi : ℝ) * (100000000 : ℝ) := by exact_mod_cast hokMass
    have hdiv : (m36 : ℝ) / (P36 : ℝ) ≤ (b.restMassHi : ℝ) / (S28 : ℝ) := by
      rw [hP36_eq, div_le_div_iff₀ (mul_pos S28_real_pos (by norm_num)) S28_real_pos]
      nlinarith only [hmR, S28_real_pos]
    exact hm36.trans hdiv
  · unfold oddPrimeBinSurvival
    rw [hbin]
    have hsR : (b.survLo18 : ℝ) ≤ (s.sLo : ℝ) * (100000000 : ℝ) := by exact_mod_cast hokSurv
    have hdiv : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ (s.sLo : ℝ) / (PREC20 : ℝ) := by
      rw [hS28_eq, div_le_div_iff₀ (by positivity) hP20_pos]
      nlinarith only [hsR, hP20_pos]
    exact hdiv.trans hsLo

private lemma checkU19Range_sound {stepInv stride : ℕ}
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16) :
    ∀ (n j0 : ℕ) (xs : List ElemSummary) (ms : List ℕ),
      1 ≤ j0 → 146 ≤ (j0 - 1) * stride → (j0 - 1 + n) * stride ≤ 304 →
      (∀ t < xs.length, xs[t]? = some (certElemBin ((j0 - 1) * stride + 1 + t))) →
      (∀ x ∈ xs, 0 ≤ x.sLo) →
      (∀ t < ms.length, ms[t]? = some (certMass36 ((j0 - 1) * stride + 1 + t))) →
      checkU19Range stepInv stride n j0 xs ms = true →
      ∀ j, j0 ≤ j → j < j0 + n → PrimeBin18Valid stepInv j (bins18For stepInv j)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hj1, hj2 => by lia
  | n + 1, j0, xs, ms, hj1, h146, h304, hxs, hnn, hms, hchk, j, hjj1, hjj2 => by
    unfold checkU19Range at hchk
    cases htm : takeMerge stride xs emptySummary with
    | none => rw [htm] at hchk; cases hchk
    | some sr =>
      rcases sr with ⟨s, rest⟩
      rw [htm] at hchk
      cases hts : takeSumMass stride ms 0 with
      | none => rw [hts] at hchk; cases hchk
      | some mr =>
        rw [hts] at hchk
        dsimp only at hchk
        split_ifs at hchk with hbox
        · have hemp_cnt : emptySummary.cnt = (oddPrimesIoc (eps16 ((j0 - 1) * stride)) (eps16 ((j0 - 1) * stride))).card := by
            simp [emptySummary, oddPrimesIoc]
          have hemp_sLo : (emptySummary.sLo : ℝ) / (PREC20 : ℝ) ≤
              ∏ p ∈ oddPrimesIoc (eps16 ((j0 - 1) * stride)) (eps16 ((j0 - 1) * stride)), (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
            have hP : (0 : ℝ) < (PREC20 : ℝ) := by unfold PREC20; norm_num
            simp [emptySummary, oddPrimesIoc, div_self hP.ne']
          have hcur_eq : (j0 - 1) * stride + stride = j0 * stride := by
            calc (j0 - 1) * stride + stride = (j0 - 1 + 1) * stride := by rw [Nat.add_mul, one_mul]
              _ = j0 * stride := by rw [Nat.sub_add_cancel hj1]
          have hj0_le304 : j0 * stride ≤ 304 := by
            have h1 : j0 ≤ j0 - 1 + (n + 1) := by lia
            exact (Nat.mul_le_mul_right stride h1).trans h304
          have htm_v := takeMerge_bins18_sound stride ((j0 - 1) * stride) ((j0 - 1) * stride) xs
            emptySummary s rest le_rfl (by rw [hcur_eq]; exact hj0_le304) hxs hnn hemp_cnt
            (by unfold emptySummary PREC20; decide) hemp_sLo htm
          have hts_v := takeSumMass_sound stride ((j0 - 1) * stride) ((j0 - 1) * stride) ms 0 mr
            h146 le_rfl (by rw [hcur_eq]; exact hj0_le304) hms (by simp [oddPrimesIoc]) hts
          rw [hcur_eq] at htm_v hts_v
          rcases eq_or_lt_of_le hjj1 with rfl | hlt
          · exact checkU19Box_sound hs hprod hj0_le304 htm_v.1 htm_v.2.2.1 hts_v.1 hbox
          · have hnext304 : (j0 + 1 - 1 + n) * stride ≤ 304 := by
              rw [show j0 + 1 - 1 + n = j0 - 1 + (n + 1) by lia]; exact h304
            have hnext146 : 146 ≤ (j0 + 1 - 1) * stride := by
              rw [Nat.add_sub_cancel]; exact h146.trans (Nat.mul_le_mul_right stride (Nat.sub_le j0 1))
            have hxs_next : ∀ t < rest.length, rest[t]? = some (certElemBin ((j0 + 1 - 1) * stride + 1 + t)) := by
              rw [Nat.add_sub_cancel]; exact htm_v.2.2.2.1
            have hms_next : ∀ t < mr.rest.length, mr.rest[t]? = some (certMass36 ((j0 + 1 - 1) * stride + 1 + t)) := by
              rw [Nat.add_sub_cancel]; exact hts_v.2
            exact checkU19Range_sound hs hprod n (j0 + 1) rest mr.rest
              (by lia) hnext146 hnext304 hxs_next htm_v.2.2.2.2 hms_next hchk j hlt (by lia)

private lemma evalShardRange_go_spec :
    ∀ (n cur : ℕ), (evalShardRange.go cur n).length = n ∧
      ∀ t < n, (evalShardRange.go cur n)[t]? = some (certElemBin (cur + t))
  | 0, cur => ⟨rfl, fun _ ht => by lia⟩
  | n + 1, cur => by
    have ih := evalShardRange_go_spec n (cur + 1)
    refine ⟨by simp [evalShardRange.go, ih.1], fun t ht => ?_⟩
    cases t with
    | zero => simp [evalShardRange.go]
    | succ t =>
      simp only [evalShardRange.go, List.getElem?_cons_succ]
      have h1 := ih.2 t (by lia)
      rwa [show cur + 1 + t = cur + (t + 1) by lia] at h1

private lemma evalMassShardRange_go_spec :
    ∀ (n cur : ℕ), (evalMassShardRange.go cur n).length = n ∧
      ∀ t < n, (evalMassShardRange.go cur n)[t]? = some (certMass36 (cur + t))
  | 0, cur => ⟨rfl, fun _ ht => by lia⟩
  | n + 1, cur => by
    have ih := evalMassShardRange_go_spec n (cur + 1)
    refine ⟨by simp [evalMassShardRange.go, ih.1], fun t ht => ?_⟩
    cases t with
    | zero => simp [evalMassShardRange.go]
    | succ t =>
      simp only [evalMassShardRange.go, List.getElem?_cons_succ]
      have h1 := ih.2 t (by lia)
      rwa [show cur + 1 + t = cur + (t + 1) by lia] at h1

private lemma drop_allShardSummaries_spec (d : ℕ) :
    (∀ t < (allShardSummaries.drop d).length,
      (allShardSummaries.drop d)[t]? = some (certElemBin (d + 1 + t))) ∧
    (∀ x ∈ allShardSummaries.drop d, 0 ≤ x.sLo) := by
  have hall : ∀ t < allShardSummaries.length, allShardSummaries[t]? = some (certElemBin (1 + t)) := by
    intro t ht
    rw [← evalShardRange_1_304] at ht ⊢
    unfold evalShardRange at ht ⊢
    simp only [show ¬ (304 < 1) by decide, ↓reduceIte] at ht ⊢
    have hsp := evalShardRange_go_spec (304 - 1 + 1) 1
    rw [hsp.1] at ht
    exact hsp.2 t ht
  constructor
  · intro t ht
    rw [List.getElem?_drop]
    have hlen : d + t < allShardSummaries.length := by
      rw [List.length_drop] at ht; lia
    have h1 := hall (d + t) hlen
    rwa [show 1 + (d + t) = d + 1 + t by lia] at h1
  · intro x hx
    have hm := List.mem_of_mem_drop hx
    have h := List.all_eq_true.mp allShardSummaries_sLo_nonneg x hm
    rw [bleInt_eq, decide_eq_true_eq] at h
    exact h

private lemma drop_allMass36_spec (d : ℕ) :
    ∀ t < (allMass36_147_304.drop d).length,
      (allMass36_147_304.drop d)[t]? = some (certMass36 (147 + d + t)) := by
  have hall : ∀ t < allMass36_147_304.length, allMass36_147_304[t]? = some (certMass36 (147 + t)) := by
    intro t ht
    rw [← evalMassShardRange_147_304] at ht ⊢
    unfold evalMassShardRange at ht ⊢
    simp only [show ¬ (304 < 147) by decide, ↓reduceIte] at ht ⊢
    have hsp := evalMassShardRange_go_spec (304 - 147 + 1) 147
    rw [hsp.1] at ht
    exact hsp.2 t ht
  intro t ht
  rw [List.getElem?_drop]
  have hlen : d + t < allMass36_147_304.length := by
    rw [List.length_drop] at ht; lia
  have h1 := hall (d + t) hlen
  rwa [show 147 + (d + t) = 147 + d + t by lia] at h1

private lemma bins18_u19_valid_8 :
    ∀ j, 74 ≤ j → j ≤ 152 → PrimeBin18Valid 8 j (bins18For 8 j) := by
  intro j hj1 hj2
  have hs := drop_allShardSummaries_spec 146
  have hm := drop_allMass36_spec 0
  exact checkU19Range_sound (by decide) (by decide) 79 74
    (allShardSummaries.drop 146) allMass36_147_304
    (by decide) (by decide) (by decide)
    (by simpa using hs.1) hs.2 (by simpa using hm) check_bins18_u19_8 j hj1 (by lia)

private lemma bins18_u19_valid_4 :
    ∀ j, 38 ≤ j → j ≤ 76 → PrimeBin18Valid 4 j (bins18For 4 j) := by
  intro j hj1 hj2
  have hs := drop_allShardSummaries_spec 148
  have hm := drop_allMass36_spec 2
  exact checkU19Range_sound (by decide) (by decide) 39 38
    (allShardSummaries.drop 148) (allMass36_147_304.drop 2)
    (by decide) (by decide) (by decide)
    (by simpa using hs.1) hs.2 (by simpa using hm) check_bins18_u19_4 j hj1 (by lia)

private lemma bins18_u19_valid_2 :
    ∀ j, 20 ≤ j → j ≤ 38 → PrimeBin18Valid 2 j (bins18For 2 j) := by
  intro j hj1 hj2
  have hs := drop_allShardSummaries_spec 152
  have hm := drop_allMass36_spec 6
  exact checkU19Range_sound (by decide) (by decide) 19 20
    (allShardSummaries.drop 152) (allMass36_147_304.drop 6)
    (by decide) (by decide) (by decide)
    (by simpa using hs.1) hs.2 (by simpa using hm) check_bins18_u19_2 j hj1 (by lia)

private lemma bins18_u19_valid_1 :
    ∀ j, 11 ≤ j → j ≤ 19 → PrimeBin18Valid 1 j (bins18For 1 j) := by
  intro j hj1 hj2
  have hs := drop_allShardSummaries_spec 160
  have hm := drop_allMass36_spec 14
  exact checkU19Range_sound (by decide) (by decide) 9 11
    (allShardSummaries.drop 160) (allMass36_147_304.drop 14)
    (by decide) (by decide) (by decide)
    (by simpa using hs.1) hs.2 (by simpa using hm) check_bins18_u19_1 j hj1 (by lia)

/-- The 146 bins checked using the elementary count, survival and 10^36 mass certificates. -/
theorem bins18_u19_valid :
    (∀ j, 74 ≤ j → j ≤ 152 → PrimeBin18Valid 8 j (bins18For 8 j)) ∧
    (∀ j, 38 ≤ j → j ≤ 76 → PrimeBin18Valid 4 j (bins18For 4 j)) ∧
    (∀ j, 20 ≤ j → j ≤ 38 → PrimeBin18Valid 2 j (bins18For 2 j)) ∧
    (∀ j, 11 ≤ j → j ≤ 19 → PrimeBin18Valid 1 j (bins18For 1 j)) :=
  ⟨bins18_u19_valid_8, bins18_u19_valid_4, bins18_u19_valid_2, bins18_u19_valid_1⟩

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
