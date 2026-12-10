import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Fintype.Pi
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Ford

namespace Conjectures.Goldbach.Ford

open Finset BigOperators Fin.NatCast

noncomputable section

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_nonneg hf).trans (add_le_add le_rfl ih)

private lemma flatMap_range_eq_finRange {α : Type*} :
    ∀ (k : ℕ) (f : Fin k → List α),
      (List.range k).flatMap (fun i => if h : i < k then f ⟨i, h⟩ else []) =
        (List.finRange k).flatMap f := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro f
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, dif_pos (Nat.lt_succ_self k)]
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    congr 1
    rw [List.flatMap_map]
    have hcongr : (List.range k).flatMap (fun i => if h : i < k + 1 then f ⟨i, h⟩ else []) =
        (List.range k).flatMap (fun i => if h : i < k then f (⟨i, h⟩ : Fin k).castSucc else []) := by
      refine List.flatMap_congr fun i hi => ?_
      have hik : i < k := List.mem_range.mp hi
      rw [dif_pos (Nat.lt_succ_of_lt hik), dif_pos hik]
      rfl
    rw [hcongr, ih (fun r => f r.castSucc)]

/-! ### Part 1: Restricted occupancy mass lower bound (`GoodWords`) -/

private def countOn {k : ℕ} (S : Finset (Fin k)) (u : {t : Fin k // t ∈ S} → Fin (k - 1))
    (i : Fin (k - 1)) : ℕ :=
  (S.attach.filter (fun t => u t = i)).card

private lemma total_countOn {k : ℕ} (S : Finset (Fin k))
    (u : {t : Fin k // t ∈ S} → Fin (k - 1)) :
    ∑ i : Fin (k - 1), countOn S u i = S.card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := S.attach) (t := (univ : Finset (Fin (k - 1))))
    (f := u) (fun _ _ => mem_univ _)
  simpa only [countOn, Finset.card_attach] using h.symm

/-- For `k ≥ 2`, `r : Fin k`, and `1 ≤ s ≤ k`, the `1 / f_0(w)` mass of words `w : Fin k → Fin k`
with `blockCount w r = s` is at most `(2^s / s!) * k^(k - 1)`. -/
theorem word_mass_fixed_count_le (k : ℕ) [NeZero k] (hk : 2 ≤ k) (r : Fin k) (s : ℕ)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    ∑ w ∈ (univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w r = s),
        1 / cyclicProductSum (blockFactor (blockCount w)) k 0 ≤
      ((2 : ℝ) ^ s / (s.factorial : ℝ)) * (k : ℝ) ^ (k - 1) := by
  classical
  let cost (w : Fin k → Fin k) : ℝ := 1 / cyclicProductSum (blockFactor (blockCount w)) k 0
  by_cases hfull : s = k
  · subst s
    have hfilt : (univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w r = k) =
        {fun _ => r} := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hc
        have hsub : (univ.filter (fun t : Fin k => w t = r)) = univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          simpa [blockCount] using hc.ge
        funext t
        have ht : t ∈ univ.filter (fun t : Fin k => w t = r) := by rw [hsub]; exact mem_univ t
        exact (mem_filter.mp ht).2
      · intro hw; subst hw; simp [blockCount]
    rw [hfilt, sum_singleton]
    have hge1 : (1 : ℝ) ≤ cyclicProductSum (blockFactor (blockCount (fun _ : Fin k => r))) k 0 := by
      unfold cyclicProductSum
      have hmem : k - 1 ∈ range k := mem_range.mpr (by omega)
      have hterm : ∏ i ∈ range ((k - 1) + 1), blockFactor (blockCount (fun _ : Fin k => r)) (0 + i) = 1 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        simp only [zero_add]
        rw [← Fin.prod_univ_eq_prod_range]
        have htot : ∑ i : Fin k, blockCount (fun _ : Fin k => r) i = k := by
          have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k))) (t := univ)
            (f := fun _ : Fin k => r) (fun _ _ => mem_univ _)
          simpa only [blockCount, card_univ, Fintype.card_fin] using h.symm
        simp [blockFactor, prod_div_distrib, prod_pow_eq_pow_sum, htot]
      calc (1 : ℝ) = ∏ i ∈ range ((k - 1) + 1), blockFactor (blockCount (fun _ : Fin k => r)) (0 + i) := hterm.symm
        _ ≤ ∑ h ∈ range k, ∏ i ∈ range (h + 1), blockFactor (blockCount (fun _ : Fin k => r)) (0 + i) :=
            Finset.single_le_sum (f := fun h => ∏ i ∈ range (h + 1), blockFactor (blockCount (fun _ : Fin k => r)) (0 + i))
              (fun h _ => prod_nonneg fun i _ => by unfold blockFactor; positivity) hmem
    have hc_le1 : 1 / cyclicProductSum (blockFactor (blockCount (fun _ : Fin k => r))) k 0 ≤ 1 :=
      (div_le_one (by linarith)).mpr hge1
    have hfac_le : (k.factorial : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ) ^ (k - 1) := by
      have hnat : k.factorial ≤ 2 ^ k * k ^ (k - 1) := by
        have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
        have h2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        have hpow : k ^ k = k * k ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
        rw [hpow] at h1
        exact h1.trans (Nat.mul_le_mul_right _ h2)
      exact_mod_cast hnat
    apply hc_le1.trans
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    exact hfac_le
  · have hs_lt : s < k := lt_of_le_of_ne hsk hfull
    have hk1_pos : 0 < k - 1 := by omega
    let km1 := k - 1
    have hkm1_eq : km1 + 1 = k := by omega
    haveI : NeZero km1 := ⟨by omega⟩
    let r' : Fin (km1 + 1) := r.cast hkm1_eq.symm
    let emb : Fin km1 ↪ Fin k := ⟨fun i => (r'.succAbove i).cast hkm1_eq, by
      intro a b h
      have h1 : r'.succAbove a = r'.succAbove b := Fin.ext (by simpa using congrArg Fin.val h)
      exact Fin.succAbove_right_injective h1⟩
    have hemb_ne : ∀ i : Fin km1, emb i ≠ r := by
      intro i h
      apply Fin.succAbove_ne r' i
      have hval : (r'.succAbove i).val = r.val := congrArg Fin.val h
      exact Fin.ext (by simpa [r'] using hval)
    have hemb_val : ∀ i : Fin km1, (emb i).val = if i.val < r.val then i.val else i.val + 1 := by
      intro i
      change (r'.succAbove i).val = if i.val < r.val then i.val else i.val + 1
      by_cases h : i.val < r.val
      · rw [if_pos h, Fin.succAbove_of_castSucc_lt r' i (by simpa [Fin.lt_def, r'] using h)]
        rfl
      · rw [if_neg h, Fin.succAbove_of_le_castSucc r' i (by
          change r'.val ≤ i.castSucc.val; dsimp [r']; omega)]
        rfl
    have hemb_surj : ∀ j : Fin k, j ≠ r → ∃ i : Fin km1, emb i = j := by
      intro j hj
      have hj' : j.cast hkm1_eq.symm ≠ r' := fun h => hj (Fin.ext (by simpa [r'] using congrArg Fin.val h))
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
      refine ⟨i, Fin.ext ?_⟩
      change (r'.succAbove i).val = j.val
      simpa using congrArg Fin.val hi
    let W_T (T : Finset (Fin k)) := (univ : Finset (Fin k → Fin k)).filter (fun w =>
      univ.filter (fun t => w t = r) = T)
    have hpart : (univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w r = s) =
        (univ.powersetCard s).biUnion W_T := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ, W_T]
      constructor
      · intro h; exact ⟨univ.filter (fun t => w t = r), h, rfl⟩
      · rintro ⟨T, hT, rfl⟩; exact hT
    have hdisj : ((univ.powersetCard s : Finset (Finset (Fin k))) : Set _).PairwiseDisjoint W_T := by
      intro T1 _ T2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart, sum_biUnion hdisj]
    have hfiber : ∀ T ∈ (univ : Finset (Fin k)).powersetCard s,
        ∑ w ∈ W_T T, cost w ≤ (2 : ℝ) ^ (s - 1) * (km1 : ℝ) ^ (k - s - 1) := by
      intro T hT
      have hT_card : T.card = s := (mem_powersetCard.mp hT).2
      let Sc : Finset (Fin k) := univ \ T
      have hSc_card : Sc.card = k - s := by
        rw [card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, hT_card]
      let U := {t : Fin k // t ∈ Sc} → Fin km1
      let mkW (u : U) : Fin k → Fin k := fun t => if ht : t ∈ Sc then emb (u ⟨t, ht⟩) else r
      have hmkW_mem : ∀ u : U, mkW u ∈ W_T T := by
        intro u
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        ext t
        simp only [mem_filter, mem_univ, true_and, mkW]
        by_cases ht : t ∈ Sc
        · rw [dif_pos ht]
          have hnt : t ∉ T := (mem_sdiff.mp ht).2
          exact ⟨fun h => absurd h (hemb_ne _), fun h => absurd h hnt⟩
        · rw [dif_neg ht]
          have htT : t ∈ T := by
            by_contra hnt; exact ht (mem_sdiff.mpr ⟨mem_univ t, hnt⟩)
          exact ⟨fun _ => htT, fun _ => rfl⟩
      have hmkW_bij : ∀ w ∈ W_T T, ∃! u : U, mkW u = w := by
        intro w hw
        have hTw : univ.filter (fun t => w t = r) = T := (mem_filter.mp hw).2
        have hne_r : ∀ t ∈ Sc, w t ≠ r := by
          intro t ht heq
          have : t ∈ T := by rw [← hTw]; exact mem_filter.mpr ⟨mem_univ t, heq⟩
          exact (mem_sdiff.mp ht).2 this
        let u0 : U := fun t => Classical.choose (hemb_surj (w t.1) (hne_r t.1 t.2))
        refine ⟨u0, ?_, ?_⟩
        · ext t
          dsimp only [mkW]
          by_cases ht : t ∈ Sc
          · rw [dif_pos ht]
            exact congrArg Fin.val (Classical.choose_spec (hemb_surj (w t) (hne_r t ht)))
          · rw [dif_neg ht]
            have htT : t ∈ T := by by_contra hnt; exact ht (mem_sdiff.mpr ⟨mem_univ t, hnt⟩)
            rw [← hTw] at htT
            exact congrArg Fin.val (mem_filter.mp htT).2.symm
        · intro u hu
          ext t
          have h1 := congrArg (fun f => f t.1) hu
          simp only [mkW, dif_pos t.2] at h1
          have h2 := Classical.choose_spec (hemb_surj (w t.1) (hne_r t.1 t.2))
          exact congrArg Fin.val (emb.injective (h1.trans h2.symm))
      have hsum_eq : ∑ w ∈ W_T T, cost w = ∑ u : U, cost (mkW u) := by
        refine (Finset.sum_bij (fun (u : U) _ => mkW u) (fun u _ => hmkW_mem u) ?_ ?_ (fun _ _ => rfl)).symm
        · intro u1 _ u2 _ heq
          obtain ⟨u0, _, huniq⟩ := hmkW_bij (mkW u1) (hmkW_mem u1)
          exact (huniq u1 rfl).trans (huniq u2 heq.symm).symm
        · intro w hw
          obtain ⟨u, hu, _⟩ := hmkW_bij w hw
          exact ⟨u, mem_univ u, hu⟩
      rw [hsum_eq]
      let gcost (u : U) (j : ℕ) : ℝ := 1 / cyclicProductSum (blockFactor (countOn Sc u)) km1 j
      have hcount_emb : ∀ (u : U) (i : Fin km1), blockCount (mkW u) (emb i) = countOn Sc u i := by
        intro u i
        unfold blockCount countOn
        have himg : (Sc.attach.filter (fun t => u t = i)).image Subtype.val =
            univ.filter (fun t => mkW u t = emb i) := by
          ext t
          simp only [mem_image, mem_filter, mem_attach, mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨t, ht, hu, rfl⟩
            simp [mkW, dif_pos ht, hu]
          · intro h
            by_cases ht : t ∈ Sc
            · simp only [mkW, dif_pos ht] at h
              exact ⟨t, ht, emb.injective h, rfl⟩
            · simp only [mkW, dif_neg ht] at h
              exact absurd h.symm (hemb_ne i)
        rw [← himg, card_image_of_injective _ Subtype.val_injective]
      have hcount_r : ∀ u : U, blockCount (mkW u) r = s := by
        intro u
        have := (mem_filter.mp (hmkW_mem u)).2
        unfold blockCount; rw [this, hT_card]
      have hcost_le : ∀ u : U, cost (mkW u) ≤ gcost u 0 := by
        intro u
        unfold cost gcost
        have hg_pos : 0 < cyclicProductSum (blockFactor (countOn Sc u)) km1 0 :=
          sum_pos (fun h _ => prod_pos fun i _ => by dsimp [blockFactor]; positivity)
            ⟨0, mem_range.mpr hk1_pos⟩
        apply one_div_le_one_div_of_le hg_pos
        unfold cyclicProductSum
        let injH (h : ℕ) : ℕ := if h < r.val then h else h + 1
        have hinj_mem : ∀ h ∈ range km1, injH h ∈ range k := by
          intro h hh; rw [mem_range] at hh ⊢; dsimp only [injH]; split_ifs <;> omega
        have hinj_inj : Set.InjOn injH (range km1 : Set ℕ) := by
          intro a _ b _ heq; dsimp only [injH] at heq; split_ifs at heq <;> omega
        have hterm_le : ∀ h ∈ range km1,
            ∏ i ∈ range (h + 1), blockFactor (countOn Sc u) (0 + i) ≤
              ∏ j ∈ range (injH h + 1), blockFactor (blockCount (mkW u)) (0 + j) := by
          intro h hh
          have hlt : h < km1 := mem_range.mp hh
          simp only [zero_add]
          by_cases hhr : h < r.val
          · have hinj_eq : injH h = h := if_pos hhr
            rw [hinj_eq]
            refine le_of_eq (Finset.prod_congr rfl fun i hi => ?_)
            have hi_lt : i < km1 := by have := mem_range.mp hi; omega
            have hir : i < r.val := by have := mem_range.mp hi; omega
            have hcast : ((i : Fin km1) : Fin km1).val = i := Nat.mod_eq_of_lt hi_lt
            have heq_emb : emb (i : Fin km1) = (i : Fin k) := by
              ext; rw [hemb_val, hcast, if_pos hir]; exact (Nat.mod_eq_of_lt (by omega : i < k)).symm
            unfold blockFactor
            rw [← heq_emb, hcount_emb]
          · have hinj_eq : injH h = h + 1 := if_neg hhr
            rw [hinj_eq]
            have hr_mem : r.val ∈ range (h + 2) := mem_range.mpr (by omega)
            rw [← Finset.mul_prod_erase _ _ hr_mem]
            have hxr_ge1 : (1 : ℝ) ≤ blockFactor (blockCount (mkW u)) r.val := by
              unfold blockFactor
              have hr_cast : ((r.val : ℕ) : Fin k) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
              rw [hr_cast, hcount_r]
              have h2s : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
                have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs1
                exact_mod_cast this
              linarith
            have hprod_eq : ∏ i ∈ range (h + 1), blockFactor (countOn Sc u) i =
                ∏ j ∈ (range (h + 2)).erase r.val, blockFactor (blockCount (mkW u)) j := by
              refine Finset.prod_bij (fun i _ => injH i) ?_ ?_ ?_ ?_
              · intro i hi
                have hi_lt := mem_range.mp hi
                rw [mem_erase, mem_range]
                dsimp only [injH]; split_ifs <;> omega
              · intro a ha b hb heq
                dsimp only [injH] at heq; split_ifs at heq <;> omega
              · intro j hj
                rw [mem_erase, mem_range] at hj
                by_cases hjr : j < r.val
                · exact ⟨j, mem_range.mpr (by omega), if_pos hjr⟩
                · exact ⟨j - 1, mem_range.mpr (by omega), by
                    dsimp only [injH]; rw [if_neg (by omega)]; omega⟩
              · intro i hi
                have hi_lt : i < km1 := by have := mem_range.mp hi; omega
                have hcast : ((i : Fin km1) : Fin km1).val = i := Nat.mod_eq_of_lt hi_lt
                have heq_emb : emb (i : Fin km1) = (injH i : Fin k) := by
                  ext
                  rw [hemb_val, hcast]
                  have hlt_k : injH i < k := by dsimp only [injH]; split_ifs <;> omega
                  rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt_k]
                unfold blockFactor
                rw [← heq_emb, hcount_emb]
            rw [← hprod_eq]
            have hnn : 0 ≤ ∏ i ∈ range (h + 1), blockFactor (countOn Sc u) i :=
              prod_nonneg fun i _ => by dsimp [blockFactor]; positivity
            nlinarith
        calc ∑ h ∈ range km1, ∏ i ∈ range (h + 1), blockFactor (countOn Sc u) (0 + i)
            ≤ ∑ h ∈ range km1, ∏ j ∈ range (injH h + 1), blockFactor (blockCount (mkW u)) (0 + j) :=
              sum_le_sum hterm_le
          _ = ∑ h ∈ (range km1).image injH, ∏ j ∈ range (h + 1), blockFactor (blockCount (mkW u)) (0 + j) :=
              (Finset.sum_image (f := fun h => ∏ j ∈ range (h + 1), blockFactor (blockCount (mkW u)) (0 + j))
                (fun a ha b hb heq => hinj_inj (mem_coe.mpr ha) (mem_coe.mpr hb) heq)).symm
          _ ≤ ∑ h ∈ range k, ∏ j ∈ range (h + 1), blockFactor (blockCount (mkW u)) (0 + j) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hinj_mem)
                (fun _ _ _ => prod_nonneg fun _ _ => by dsimp [blockFactor]; positivity)
      let shiftU (j : ℕ) : Equiv.Perm U := Equiv.piCongrRight (fun _ => Equiv.subRight (j : Fin km1))
      have hshift_eq : ∀ (j : ℕ) (u : U), gcost (shiftU j u) 0 = gcost u j := by
        intro j u
        unfold gcost cyclicProductSum
        congr 2; ext h; refine prod_congr rfl fun i _ => ?_
        unfold blockFactor countOn
        congr 3; ext t
        simp only [zero_add, Nat.cast_add, mem_filter, mem_attach, true_and, shiftU]
        change u t - (j : Fin km1) = (i : Fin km1) ↔ u t = (j : Fin km1) + (i : Fin km1)
        rw [sub_eq_iff_eq_add, add_comm]
      have hshift_sum : ∀ j : ℕ, ∑ u : U, gcost u j = ∑ u : U, gcost u 0 := fun j => by
        calc ∑ u : U, gcost u j = ∑ u : U, gcost (shiftU j u) 0 :=
              sum_congr rfl fun u _ => (hshift_eq j u).symm
          _ = ∑ u : U, gcost u 0 := Equiv.sum_comp (shiftU j) (fun u => gcost u 0)
      have hrec_u : ∀ u : U, ∑ j ∈ range km1, gcost u j ≤ (2 : ℝ) ^ (s - 1) := by
        intro u
        have hper : ∀ i, blockFactor (countOn Sc u) (km1 + i) = blockFactor (countOn Sc u) i := by
          intro i; simp [blockFactor]
        have hbd := (cyclic_reciprocal_bounds hk1_pos
          (x := blockFactor (countOn Sc u)) (fun i => by dsimp [blockFactor]; positivity) hper).2
        have hX_eq : ∏ i ∈ range km1, blockFactor (countOn Sc u) i = ((2 : ℝ) ^ (s - 1))⁻¹ := by
          rw [← Fin.prod_univ_eq_prod_range]
          simp only [blockFactor, prod_div_distrib, prod_pow_eq_pow_sum, prod_const, card_univ,
            Fintype.card_fin]
          have hsum_c : ∑ x : Fin km1, countOn Sc u (x.val : Fin km1) = k - s := by
            have h1 : ∑ x : Fin km1, countOn Sc u (x.val : Fin km1) = ∑ x : Fin km1, countOn Sc u x :=
              sum_congr rfl fun x _ => by simp
            rw [h1, total_countOn, hSc_card]
          rw [hsum_c]
          have hpow : (2 : ℝ) ^ km1 = (2 : ℝ) ^ (k - s) * (2 : ℝ) ^ (s - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          field_simp
        rw [hX_eq] at hbd
        have hle1 : ((2 : ℝ) ^ (s - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        rw [min_eq_right hle1, one_div, inv_inv] at hbd
        exact hbd
      have hU_card : (Fintype.card U : ℝ) = (km1 : ℝ) ^ (k - s) := by
        have h1 : Fintype.card U = km1 ^ Sc.card := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        rw [h1, hSc_card]; norm_cast
      have hkm1_pos : (0 : ℝ) < (km1 : ℝ) := by exact_mod_cast hk1_pos
      have hsum_g : (km1 : ℝ) * ∑ u : U, gcost u 0 ≤ (2 : ℝ) ^ (s - 1) * (km1 : ℝ) ^ (k - s) := by
        calc (km1 : ℝ) * ∑ u : U, gcost u 0
            = ∑ _j ∈ range km1, ∑ u : U, gcost u 0 := by simp
          _ = ∑ j ∈ range km1, ∑ u : U, gcost u j := sum_congr rfl fun j _ => (hshift_sum j).symm
          _ = ∑ u : U, ∑ j ∈ range km1, gcost u j := sum_comm
          _ ≤ ∑ _u : U, (2 : ℝ) ^ (s - 1) := sum_le_sum fun u _ => hrec_u u
          _ = (Fintype.card U : ℝ) * (2 : ℝ) ^ (s - 1) := by simp
          _ = (2 : ℝ) ^ (s - 1) * (km1 : ℝ) ^ (k - s) := by rw [hU_card]; ring
      have hsum_g_div : ∑ u : U, gcost u 0 ≤ (2 : ℝ) ^ (s - 1) * (km1 : ℝ) ^ (k - s - 1) := by
        rw [show (km1 : ℝ) ^ (k - s) = (km1 : ℝ) * (km1 : ℝ) ^ (k - s - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k - s)]] at hsum_g
        nlinarith
      exact (sum_le_sum fun u _ => hcost_le u).trans hsum_g_div
    have hchoose_bound : ((k.choose s : ℕ) : ℝ) * ((2 : ℝ) ^ (s - 1) * (km1 : ℝ) ^ (k - s - 1)) ≤
        ((2 : ℝ) ^ s / (s.factorial : ℝ)) * (k : ℝ) ^ (k - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hnat : k.choose s * s.factorial * km1 ^ (k - s - 1) ≤ k ^ (k - 1) := by
        have h1 : k.choose s * s.factorial = k.descFactorial s := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        have h2 : k.descFactorial s ≤ k ^ s := Nat.descFactorial_le_pow k s
        have h3 : km1 ^ (k - s - 1) ≤ k ^ (k - s - 1) := Nat.pow_le_pow_left (by omega) _
        calc k.choose s * s.factorial * km1 ^ (k - s - 1)
            ≤ k ^ s * k ^ (k - s - 1) := by rw [h1]; exact Nat.mul_le_mul h2 h3
          _ = k ^ (s + (k - s - 1)) := (pow_add k s (k - s - 1)).symm
          _ = k ^ (k - 1) := by congr 1; omega
      have hreal : ((k.choose s : ℕ) : ℝ) * (s.factorial : ℝ) * (km1 : ℝ) ^ (k - s - 1) ≤
          (k : ℝ) ^ (k - 1) := by exact_mod_cast hnat
      have h2s : (2 : ℝ) ^ (s - 1) ≤ (2 : ℝ) ^ s :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1)
      have hnn : 0 ≤ ((k.choose s : ℕ) : ℝ) * (s.factorial : ℝ) * (km1 : ℝ) ^ (k - s - 1) := by positivity
      calc ((k.choose s : ℕ) : ℝ) * ((2 : ℝ) ^ (s - 1) * (km1 : ℝ) ^ (k - s - 1)) * (s.factorial : ℝ)
          = ((2 : ℝ) ^ (s - 1)) * (((k.choose s : ℕ) : ℝ) * (s.factorial : ℝ) * (km1 : ℝ) ^ (k - s - 1)) := by ring
        _ ≤ (2 : ℝ) ^ s * (k : ℝ) ^ (k - 1) :=
            mul_le_mul h2s hreal hnn (by positivity)
    calc ∑ T ∈ (univ : Finset (Fin k)).powersetCard s, ∑ w ∈ W_T T, cost w
        ≤ ∑ _T ∈ (univ : Finset (Fin k)).powersetCard s, (2 : ℝ) ^ (s - 1) * (km1 : ℝ) ^ (k - s - 1) :=
          sum_le_sum hfiber
      _ = ((k.choose s : ℕ) : ℝ) * ((2 : ℝ) ^ (s - 1) * (km1 : ℝ) ^ (k - s - 1)) := by
          simp [Finset.card_powersetCard, Fintype.card_fin]
      _ ≤ ((2 : ℝ) ^ s / (s.factorial : ℝ)) * (k : ℝ) ^ (k - 1) := hchoose_bound

private lemma two_pow_div_factorial_le_half (m : ℕ) (hm : 4 ≤ m) :
    (2 : ℝ) ^ m / (m.factorial : ℝ) ≤ ((2 : ℝ) / 3) * ((1 : ℝ) / 2) ^ (m - 4) := by
  have haux : ∀ t : ℕ, (2 : ℝ) ^ (t + 4) / ((t + 4).factorial : ℝ) ≤ ((2 : ℝ) / 3) * ((1 : ℝ) / 2) ^ t := by
    intro t
    induction t with
    | zero => norm_num [Nat.factorial]
    | succ t ih =>
      have hfac : ((t + 5).factorial : ℝ) = ((t + 5 : ℕ) : ℝ) * ((t + 4).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (t + 4)
      have hge4 : (4 : ℝ) ≤ ((t + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ t + 5)
      rw [show t + 1 + 4 = (t + 4) + 1 by omega, pow_succ, show t + 4 + 1 = t + 5 by omega,
        hfac, pow_succ]
      calc (2 : ℝ) ^ (t + 4) * 2 / (((t + 5 : ℕ) : ℝ) * ((t + 4).factorial : ℝ))
          = ((2 : ℝ) ^ (t + 4) / ((t + 4).factorial : ℝ)) * (2 / ((t + 5 : ℕ) : ℝ)) := by ring
        _ ≤ (((2 : ℝ) / 3) * ((1 : ℝ) / 2) ^ t) * ((1 : ℝ) / 2) := by
            apply mul_le_mul ih
            · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            · positivity
            · positivity
        _ = ((2 : ℝ) / 3) * (((1 : ℝ) / 2) ^ t * ((1 : ℝ) / 2)) := by ring
  simpa [Nat.sub_add_cancel hm] using haux (m - 4)

private lemma two_pow_div_factorial_tail7 (m : ℕ) (hm : 7 ≤ m) :
    (2 : ℝ) ^ m / (m.factorial : ℝ) ≤ ((1 : ℝ) / 32) * ((1 : ℝ) / 2) ^ (m - 7) := by
  have haux : ∀ t : ℕ, (2 : ℝ) ^ (t + 7) / ((t + 7).factorial : ℝ) ≤
      ((1 : ℝ) / 32) * ((1 : ℝ) / 2) ^ t := by
    intro t
    induction t with
    | zero => norm_num [Nat.factorial]
    | succ t ih =>
      have hfac : ((t + 8).factorial : ℝ) = ((t + 8 : ℕ) : ℝ) * ((t + 7).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (t + 7)
      have hge4 : (4 : ℝ) ≤ ((t + 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ t + 8)
      rw [show t + 1 + 7 = (t + 7) + 1 by omega, pow_succ, show t + 7 + 1 = t + 8 by omega,
        hfac, pow_succ]
      calc (2 : ℝ) ^ (t + 7) * 2 / (((t + 8 : ℕ) : ℝ) * ((t + 7).factorial : ℝ))
          = ((2 : ℝ) ^ (t + 7) / ((t + 7).factorial : ℝ)) * (2 / ((t + 8 : ℕ) : ℝ)) := by ring
        _ ≤ (((1 : ℝ) / 32) * ((1 : ℝ) / 2) ^ t) * ((1 : ℝ) / 2) := by
            apply mul_le_mul ih
            · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            · positivity
            · positivity
        _ = (1 : ℝ) / 32 * (((1 : ℝ) / 2) ^ t * ((1 : ℝ) / 2)) := by ring
  simpa [Nat.sub_add_cancel hm] using haux (m - 7)

private lemma sum_half_pow_le_two (N : ℕ) : ∑ t ∈ range N, ((1 : ℝ) / 2) ^ t ≤ 2 := by
  have h : (∑ t ∈ range N, ((1 : ℝ) / 2) ^ t) + ((1 : ℝ) / 2) ^ (N - 1) ≤ 2 := by
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      cases n with
      | zero => norm_num
      | succ m =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [pow_succ]
        linarith
  linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2) (N - 1)]

/-- The set of good words `w : Fin k → Fin k` satisfying both linear occupancy control
`b_r ≤ r + 6` and exponential weight control `∑ r, b_r * 2^r ≤ 64 * 2^k`. -/
def goodWords (k : ℕ) : Finset (Fin k → Fin k) :=
  (univ : Finset (Fin k → Fin k)).filter (fun w =>
    (∀ r : Fin k, blockCount w r ≤ r.val + 6) ∧
    ∑ r : Fin k, blockCount w r * 2 ^ r.val ≤ 64 * 2 ^ k)

/-- Restricted occupancy mass lower bound: `goodWords k` retains at least `(1/2) * k^(k - 1)`
of the total reciprocal cyclic-sum mass `k^(k - 1)`. -/
theorem goodWords_mass_lower (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (1 : ℝ) / 2 * (k : ℝ) ^ (k - 1) ≤
      ∑ w ∈ goodWords k, 1 / cyclicProductSum (blockFactor (blockCount w)) k 0 := by
  classical
  let cost (w : Fin k → Fin k) : ℝ := 1 / cyclicProductSum (blockFactor (blockCount w)) k 0
  have hcost_nn : ∀ w, 0 ≤ cost w := fun w => by
    dsimp only [cost]
    exact div_nonneg zero_le_one (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by dsimp [blockFactor]; positivity)
  have htot : ∑ w : Fin k → Fin k, cost w = (k : ℝ) ^ (k - 1) := by
    have h1 := unrestricted_word_mass k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [hpow] at h1
    exact mul_left_cancel₀ hk_pos.ne' h1
  let Bad1 := (univ : Finset (Fin k → Fin k)).filter (fun w => ∃ r : Fin k, r.val + 7 ≤ blockCount w r)
  have hBad1 : ∑ w ∈ Bad1, cost w ≤ (1 : ℝ) / 8 * (k : ℝ) ^ (k - 1) := by
    let BadR (r : Fin k) := (univ : Finset (Fin k → Fin k)).filter (fun w => r.val + 7 ≤ blockCount w r)
    have hcov : Bad1 ⊆ (univ : Finset (Fin k)).biUnion BadR := by
      intro w hw
      obtain ⟨_, r, hr⟩ := mem_filter.mp hw
      exact mem_biUnion.mpr ⟨r, mem_univ r, mem_filter.mpr ⟨mem_univ w, hr⟩⟩
    have hBadR_le : ∀ r : Fin k, ∑ w ∈ BadR r, cost w ≤ ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ r.val * (k : ℝ) ^ (k - 1) := by
      intro r
      let fiber (s : ℕ) := (univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w r = s)
      have hcov_r : BadR r ⊆ (Icc (r.val + 7) k).biUnion fiber := by
        intro w hw
        have hle_k : blockCount w r ≤ k := by
          unfold blockCount
          exact (card_filter_le _ _).trans (by simp)
        exact mem_biUnion.mpr ⟨blockCount w r, mem_Icc.mpr ⟨(mem_filter.mp hw).2, hle_k⟩,
          mem_filter.mpr ⟨mem_univ w, rfl⟩⟩
      calc ∑ w ∈ BadR r, cost w
          ≤ ∑ w ∈ (Icc (r.val + 7) k).biUnion fiber, cost w :=
            sum_le_sum_of_subset_of_nonneg hcov_r (fun w _ _ => hcost_nn w)
        _ ≤ ∑ s ∈ Icc (r.val + 7) k, ∑ w ∈ fiber s, cost w :=
            sum_biUnion_le_nonneg _ _ hcost_nn
        _ ≤ ∑ s ∈ Icc (r.val + 7) k, ((2 : ℝ) ^ s / (s.factorial : ℝ)) * (k : ℝ) ^ (k - 1) := by
            refine sum_le_sum fun s hs => ?_
            have hsr := mem_Icc.mp hs
            exact word_mass_fixed_count_le k hk r s (by omega) hsr.2
        _ = (∑ s ∈ Icc (r.val + 7) k, (2 : ℝ) ^ s / (s.factorial : ℝ)) * (k : ℝ) ^ (k - 1) := (sum_mul _ _ _).symm
        _ ≤ (((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ r.val) * (k : ℝ) ^ (k - 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsum_tail : ∑ s ∈ Icc (r.val + 7) k, (2 : ℝ) ^ s / (s.factorial : ℝ) ≤
                ((1 : ℝ) / 32) * ((1 : ℝ) / 2) ^ r.val * ∑ t ∈ range (k + 1), ((1 : ℝ) / 2) ^ t := by
              rw [mul_sum]
              have hle_s : ∑ s ∈ Icc (r.val + 7) k, (2 : ℝ) ^ s / (s.factorial : ℝ) ≤
                  ∑ s ∈ Icc (r.val + 7) k, ((1 : ℝ) / 32) * ((1 : ℝ) / 2) ^ r.val * ((1 : ℝ) / 2) ^ (s - (r.val + 7)) := by
                refine sum_le_sum fun s hs => ?_
                have hsr := (mem_Icc.mp hs).1
                have h1 := two_pow_div_factorial_tail7 s (by omega)
                have hpow : ((1 : ℝ) / 2) ^ (s - 7) = ((1 : ℝ) / 2) ^ r.val * ((1 : ℝ) / 2) ^ (s - (r.val + 7)) := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow] at h1; linarith
              refine hle_s.trans ?_
              have himg : (Icc (r.val + 7) k).image (fun s => s - (r.val + 7)) ⊆ range (k + 1) := by
                intro t ht
                obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
                have := mem_Icc.mp hs
                exact mem_range.mpr (by omega)
              have hinj : ∀ a ∈ Icc (r.val + 7) k, ∀ b ∈ Icc (r.val + 7) k,
                  a - (r.val + 7) = b - (r.val + 7) → a = b := by
                intro a ha b hb heq
                have ha' := (mem_Icc.mp ha).1; have hb' := (mem_Icc.mp hb).1; omega
              rw [← Finset.sum_image (f := fun t => ((1 : ℝ) / 32) * ((1 : ℝ) / 2) ^ r.val * ((1 : ℝ) / 2) ^ t) hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
            have hgeo := sum_half_pow_le_two (k + 1)
            calc ∑ s ∈ Icc (r.val + 7) k, (2 : ℝ) ^ s / (s.factorial : ℝ)
                ≤ ((1 : ℝ) / 32) * ((1 : ℝ) / 2) ^ r.val * ∑ t ∈ range (k + 1), ((1 : ℝ) / 2) ^ t := hsum_tail
              _ ≤ ((1 : ℝ) / 32) * ((1 : ℝ) / 2) ^ r.val * 2 :=
                  mul_le_mul_of_nonneg_left hgeo (by positivity)
              _ = ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ r.val := by ring
    calc ∑ w ∈ Bad1, cost w
        ≤ ∑ w ∈ (univ : Finset (Fin k)).biUnion BadR, cost w :=
          sum_le_sum_of_subset_of_nonneg hcov (fun w _ _ => hcost_nn w)
      _ ≤ ∑ r : Fin k, ∑ w ∈ BadR r, cost w :=
          sum_biUnion_le_nonneg _ _ hcost_nn
      _ ≤ ∑ r : Fin k, ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ r.val * (k : ℝ) ^ (k - 1) :=
          sum_le_sum fun r _ => hBadR_le r
      _ = ((1 : ℝ) / 16) * (∑ r ∈ range k, ((1 : ℝ) / 2) ^ r) * (k : ℝ) ^ (k - 1) := by
          rw [← Fin.sum_univ_eq_sum_range, mul_sum, sum_mul]
      _ ≤ ((1 : ℝ) / 16) * 2 * (k : ℝ) ^ (k - 1) := by
          gcongr; exact sum_half_pow_le_two k
      _ = (1 : ℝ) / 8 * (k : ℝ) ^ (k - 1) := by ring
  let Bad2 := (univ : Finset (Fin k → Fin k)).filter (fun w =>
    64 * 2 ^ k < ∑ r : Fin k, blockCount w r * 2 ^ r.val)
  have hBad2 : ∑ w ∈ Bad2, cost w ≤ (1 : ℝ) / 4 * (k : ℝ) ^ (k - 1) := by
    have hsingle_exp : ∀ r : Fin k, ∑ w : Fin k → Fin k, (blockCount w r : ℝ) * cost w ≤
        16 * (k : ℝ) ^ (k - 1) := by
      intro r
      let fiber (s : ℕ) := (univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w r = s)
      have hpart_r : (univ : Finset (Fin k → Fin k)) = (range (k + 1)).biUnion fiber := by
        ext w
        simp only [mem_univ, mem_biUnion, mem_range, mem_filter, true_and, true_iff, fiber]
        have hle : blockCount w r ≤ k := by unfold blockCount; exact (card_filter_le _ _).trans (by simp)
        exact ⟨blockCount w r, by omega, rfl⟩
      have hdisj_r : ((range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fiber := by
        intro s1 _ s2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hsplit : ∑ w : Fin k → Fin k, (blockCount w r : ℝ) * cost w =
          ∑ s ∈ Icc 1 k, (s : ℝ) * ∑ w ∈ fiber s, cost w := by
        conv_lhs => rw [hpart_r, sum_biUnion hdisj_r]
        rw [Finset.sum_range_succ']
        have h0 : ∑ w ∈ fiber 0, (blockCount w r : ℝ) * cost w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [(mem_filter.mp hw).2]; simp
        rw [h0, add_zero]
        have hbij : ∑ i ∈ range k, ∑ w ∈ fiber (i + 1), (blockCount w r : ℝ) * cost w =
            ∑ s ∈ Icc 1 k, (s : ℝ) * ∑ w ∈ fiber s, cost w := by
          refine Finset.sum_bij (fun i _ => i + 1) (fun i hi => mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
            (fun a _ b _ h => by omega) (fun s hs => ⟨s - 1, mem_range.mpr (by have := mem_Icc.mp hs; omega), by have := mem_Icc.mp hs; omega⟩) ?_
          intro i _
          rw [mul_sum]
          refine sum_congr rfl fun w hw => ?_
          rw [(mem_filter.mp hw).2]
        exact hbij
      rw [hsplit]
      have hsum_exp_le : ∑ s ∈ Icc 1 k, (s : ℝ) * ((2 : ℝ) ^ s / (s.factorial : ℝ)) ≤ 16 := by
        have hrewrite : ∀ s ∈ Icc 1 k, (s : ℝ) * ((2 : ℝ) ^ s / (s.factorial : ℝ)) =
            2 * ((2 : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ)) := by
          intro s hs
          have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
          have hfac : (s.factorial : ℝ) = (s : ℝ) * ((s - 1).factorial : ℝ) := by
            cases s with
            | zero => omega
            | succ m =>
              simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          have hpow : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hs1]
          have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
          rw [hfac, hpow]
          field_simp [hs_ne]
        rw [sum_congr rfl hrewrite, ← mul_sum]
        have hshift_Icc : ∑ s ∈ Icc 1 k, (2 : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ) =
            ∑ m ∈ range k, (2 : ℝ) ^ m / (m.factorial : ℝ) := by
          refine Finset.sum_bij (fun s _ => s - 1)
            (fun s hs => mem_range.mpr (by have := mem_Icc.mp hs; omega))
            (fun a ha b hb h => by have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hb).1; omega)
            (fun m hm => ⟨m + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hm; omega⟩, by omega⟩)
            (fun _ _ => rfl)
        rw [hshift_Icc]
        have h8 : ∑ m ∈ range k, (2 : ℝ) ^ m / (m.factorial : ℝ) ≤ 8 := by
          have hsub : range k ⊆ range 4 ∪ (range k).filter (fun m => 4 ≤ m) := by
            intro m hm
            by_cases h4 : m < 4
            · exact mem_union_left _ (mem_range.mpr h4)
            · exact mem_union_right _ (mem_filter.mpr ⟨hm, by omega⟩)
          have hle1 : ∑ m ∈ range k, (2 : ℝ) ^ m / (m.factorial : ℝ) ≤
              (∑ m ∈ range 4, (2 : ℝ) ^ m / (m.factorial : ℝ)) +
              ∑ m ∈ (range k).filter (fun m => 4 ≤ m), (2 : ℝ) ^ m / (m.factorial : ℝ) :=
            (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
              (sum_union_le_nonneg (fun _ => by positivity))
          have hhead : ∑ m ∈ range 4, (2 : ℝ) ^ m / (m.factorial : ℝ) ≤ 19 / 3 := by
            change ∑ m ∈ range (0 + 1 + 1 + 1 + 1), (2 : ℝ) ^ m / (m.factorial : ℝ) ≤ 19 / 3
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num [Nat.factorial]
          have htail : ∑ m ∈ (range k).filter (fun m => 4 ≤ m), (2 : ℝ) ^ m / (m.factorial : ℝ) ≤ 4 / 3 := by
            calc ∑ m ∈ (range k).filter (fun m => 4 ≤ m), (2 : ℝ) ^ m / (m.factorial : ℝ)
                ≤ ∑ m ∈ (range k).filter (fun m => 4 ≤ m), ((2 : ℝ) / 3) * ((1 : ℝ) / 2) ^ (m - 4) :=
                  sum_le_sum fun m hm => two_pow_div_factorial_le_half m (mem_filter.mp hm).2
              _ = ((2 : ℝ) / 3) * ∑ m ∈ (range k).filter (fun m => 4 ≤ m), ((1 : ℝ) / 2) ^ (m - 4) :=
                  (mul_sum _ _ _).symm
              _ = ((2 : ℝ) / 3) * ∑ t ∈ ((range k).filter (fun m => 4 ≤ m)).image (fun m => m - 4), ((1 : ℝ) / 2) ^ t := by
                  congr 1
                  refine (Finset.sum_image ?_).symm
                  intro a ha b hb heq
                  have ha4 : 4 ≤ a := (mem_filter.mp (mem_coe.mp ha)).2
                  have hb4 : 4 ≤ b := (mem_filter.mp (mem_coe.mp hb)).2
                  dsimp only at heq
                  omega
              _ ≤ ((2 : ℝ) / 3) * ∑ t ∈ range k, ((1 : ℝ) / 2) ^ t := by
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                  intro t ht
                  obtain ⟨m, hm, rfl⟩ := mem_image.mp ht
                  have := mem_range.mp (mem_filter.mp hm).1
                  exact mem_range.mpr (by omega)
              _ ≤ ((2 : ℝ) / 3) * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two k) (by norm_num)
              _ = 4 / 3 := by ring
          linarith
        linarith
      calc ∑ s ∈ Icc 1 k, (s : ℝ) * ∑ w ∈ fiber s, cost w
          ≤ ∑ s ∈ Icc 1 k, (s : ℝ) * (((2 : ℝ) ^ s / (s.factorial : ℝ)) * (k : ℝ) ^ (k - 1)) := by
            refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg s)
            exact word_mass_fixed_count_le k hk r s (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
        _ = (∑ s ∈ Icc 1 k, (s : ℝ) * ((2 : ℝ) ^ s / (s.factorial : ℝ))) * (k : ℝ) ^ (k - 1) := by
            rw [sum_mul]; refine sum_congr rfl fun s _ => by ring
        _ ≤ 16 * (k : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_right hsum_exp_le (by positivity)
    have hmarkov_num : ∑ w : Fin k → Fin k,
        (∑ r : Fin k, (blockCount w r : ℝ) * (2 : ℝ) ^ r.val) * cost w ≤
        16 * (2 : ℝ) ^ k * (k : ℝ) ^ (k - 1) := by
      have hswap : ∑ w : Fin k → Fin k, (∑ r : Fin k, (blockCount w r : ℝ) * (2 : ℝ) ^ r.val) * cost w =
          ∑ r : Fin k, (2 : ℝ) ^ r.val * ∑ w : Fin k → Fin k, (blockCount w r : ℝ) * cost w := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun w _ => by ring
      rw [hswap]
      have h2sum : ∑ r : Fin k, (2 : ℝ) ^ r.val ≤ (2 : ℝ) ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i)]
        have hgeom : ∀ m : ℕ, ∑ i ∈ range m, (2 : ℝ) ^ i + 1 = (2 : ℝ) ^ m := by
          intro m
          induction m with
          | zero => norm_num
          | succ n ih => rw [sum_range_succ, pow_succ]; linarith
        linarith [hgeom k]
      calc ∑ r : Fin k, (2 : ℝ) ^ r.val * ∑ w : Fin k → Fin k, (blockCount w r : ℝ) * cost w
          ≤ ∑ r : Fin k, (2 : ℝ) ^ r.val * (16 * (k : ℝ) ^ (k - 1)) :=
            sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hsingle_exp r) (by positivity)
        _ = (∑ r : Fin k, (2 : ℝ) ^ r.val) * (16 * (k : ℝ) ^ (k - 1)) := (sum_mul _ _ _).symm
        _ ≤ (2 : ℝ) ^ k * (16 * (k : ℝ) ^ (k - 1)) := mul_le_mul_of_nonneg_right h2sum (by positivity)
        _ = 16 * (2 : ℝ) ^ k * (k : ℝ) ^ (k - 1) := by ring
    have hstep : (64 * (2 : ℝ) ^ k) * ∑ w ∈ Bad2, cost w ≤ 16 * (2 : ℝ) ^ k * (k : ℝ) ^ (k - 1) := by
      calc (64 * (2 : ℝ) ^ k) * ∑ w ∈ Bad2, cost w
          = ∑ w ∈ Bad2, (64 * (2 : ℝ) ^ k) * cost w := mul_sum _ _ _
        _ ≤ ∑ w ∈ Bad2, (∑ r : Fin k, (blockCount w r : ℝ) * (2 : ℝ) ^ r.val) * cost w := by
            refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (hcost_nn w)
            have hlt : 64 * 2 ^ k ≤ ∑ r : Fin k, blockCount w r * 2 ^ r.val := le_of_lt (mem_filter.mp hw).2
            exact_mod_cast hlt
        _ ≤ ∑ w : Fin k → Fin k, (∑ r : Fin k, (blockCount w r : ℝ) * (2 : ℝ) ^ r.val) * cost w :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ =>
              mul_nonneg (sum_nonneg fun _ _ => by positivity) (hcost_nn w))
        _ ≤ 16 * (2 : ℝ) ^ k * (k : ℝ) ^ (k - 1) := hmarkov_num
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    nlinarith
  have hcov_all : (univ : Finset (Fin k → Fin k)) ⊆ goodWords k ∪ (Bad1 ∪ Bad2) := by
    intro w _
    by_cases h1 : ∀ r : Fin k, blockCount w r ≤ r.val + 6
    · by_cases h2 : ∑ r : Fin k, blockCount w r * 2 ^ r.val ≤ 64 * 2 ^ k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, h1, h2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ w, by omega⟩))
    · push Not at h1
      obtain ⟨r, hr⟩ := h1
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ w, r, by omega⟩))
  have hsum_cov : ∑ w : Fin k → Fin k, cost w ≤
      (∑ w ∈ goodWords k, cost w) + (∑ w ∈ Bad1, cost w) + ∑ w ∈ Bad2, cost w := by
    have h1 := sum_le_sum_of_subset_of_nonneg hcov_all (fun w _ _ => hcost_nn w)
    have h2 := sum_union_le_nonneg (s := goodWords k) (t := Bad1 ∪ Bad2) hcost_nn
    have h3 := sum_union_le_nonneg (s := Bad1) (t := Bad2) hcost_nn
    linarith
  change (1 : ℝ) / 2 * (k : ℝ) ^ (k - 1) ≤ ∑ w ∈ goodWords k, cost w
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ (k - 1) := by positivity
  linarith [htot, hBad1, hBad2, hsum_cov, hk_nn]

/-! ### Part 2: Multinomial word fibers, ordered prime blocks, and `blockPenalty` -/

/-- Multinomial fiber count: the number of words `w : Fin k → Fin k` with `blockCount w = b`
satisfies `card * ∏ r, (b r)! = k!`. -/
lemma card_words_with_blockCount (k : ℕ) (b : Fin k → ℕ) (hb : ∑ r : Fin k, b r = k) :
    ((univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w = b)).card *
      ∏ r : Fin k, (b r).factorial = k.factorial := by
  classical
  have hgen : ∀ (n : ℕ) (S : Finset (Fin k)), S.card = n →
      ∀ (c : Fin k → ℕ), (∑ r : Fin k, c r = n) →
      ((univ : Finset ({x : Fin k // x ∈ S} → Fin k)).filter
        (fun w => ∀ r, (S.attach.filter (fun x => w x = r)).card = c r)).card *
        ∏ r : Fin k, (c r).factorial = n.factorial := by
    intro n
    induction n with
    | zero =>
      intro S hS c hc
      have hSe : S = ∅ := card_eq_zero.mp hS
      subst hSe
      have hc0 : ∀ r, c r = 0 := fun r => by
        have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ r)
        omega
      have hprod1 : ∏ r : Fin k, (c r).factorial = 1 :=
        Finset.prod_eq_one fun r _ => by rw [hc0 r]; rfl
      have hfilt_card : ((univ : Finset ({x : Fin k // x ∈ (∅ : Finset (Fin k))} → Fin k)).filter
          (fun w => ∀ r, ((∅ : Finset (Fin k)).attach.filter (fun x => w x = r)).card = c r)).card = 1 := by
        have hall : (univ : Finset ({x : Fin k // x ∈ (∅ : Finset (Fin k))} → Fin k)).filter
            (fun w => ∀ r, ((∅ : Finset (Fin k)).attach.filter (fun x => w x = r)).card = c r) = univ := by
          ext w; simp [hc0]
        rw [hall, card_univ, Fintype.card_fun, Fintype.card_coe, card_empty, pow_zero]
      rw [hfilt_card, hprod1]; rfl
    | succ n ih =>
      intro S hS c hc
      have hSne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨x0, hx0⟩ := hSne
      let S' := S.erase x0
      have hS'_card : S'.card = n := by rw [card_erase_of_mem hx0, hS]; omega
      let F (S1 : Finset (Fin k)) (c1 : Fin k → ℕ) :=
        (univ : Finset ({x : Fin k // x ∈ S1} → Fin k)).filter
          (fun w => ∀ r, (S1.attach.filter (fun x => w x = r)).card = c1 r)
      let posR := (univ : Finset (Fin k)).filter (fun r => 1 ≤ c r)
      let Fby (r0 : Fin k) := (F S c).filter (fun w => w ⟨x0, hx0⟩ = r0)
      have hpart : F S c = posR.biUnion Fby := by
        ext w
        simp only [mem_biUnion, Fby, mem_filter, mem_univ, true_and, posR]
        constructor
        · intro hw
          refine ⟨w ⟨x0, hx0⟩, ?_, hw, rfl⟩
          have hmem : (⟨x0, hx0⟩ : {x // x ∈ S}) ∈ S.attach.filter (fun x => w x = w ⟨x0, hx0⟩) :=
            mem_filter.mpr ⟨mem_attach _ _, rfl⟩
          have hpos : 0 < (S.attach.filter (fun x => w x = w ⟨x0, hx0⟩)).card := card_pos.mpr ⟨_, hmem⟩
          rw [(mem_filter.mp hw).2 (w ⟨x0, hx0⟩)] at hpos
          omega
        · rintro ⟨_, _, hw, _⟩; exact hw
      have hdisj : (posR : Set (Fin k)).PairwiseDisjoint Fby := by
        intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hcard_eq : ∀ r0 ∈ posR, (Fby r0).card = (F S' (Function.update c r0 (c r0 - 1))).card := by
        intro r0 hr0
        have hr0_ge : 1 ≤ c r0 := (mem_filter.mp hr0).2
        let res : ({x : Fin k // x ∈ S} → Fin k) → ({x : Fin k // x ∈ S'} → Fin k) :=
          fun w y => w ⟨y.1, (erase_subset x0 S) y.2⟩
        let extW : ({x : Fin k // x ∈ S'} → Fin k) → ({x : Fin k // x ∈ S} → Fin k) :=
          fun u x => if h : x.1 = x0 then r0 else u ⟨x.1, mem_erase.mpr ⟨h, x.2⟩⟩
        have hcount_split : ∀ (w : {x : Fin k // x ∈ S} → Fin k) (r : Fin k),
            (S.attach.filter (fun x => w x = r)).card =
              (if w ⟨x0, hx0⟩ = r then 1 else 0) + (S'.attach.filter (fun y => res w y = r)).card := by
          intro w r
          let A := S.attach.filter (fun x => w x = r)
          let A' := S'.attach.filter (fun y => res w y = r)
          have himg : A'.image (fun y => (⟨y.1, (erase_subset x0 S) y.2⟩ : {x // x ∈ S})) =
              A.erase ⟨x0, hx0⟩ := by
            ext ⟨x, hx⟩
            simp only [A, A', res, mem_image, mem_filter, mem_attach, mem_erase, true_and,
              Subtype.exists, ne_eq, Subtype.mk.injEq]
            constructor
            · rintro ⟨y, hyS', hw, rfl⟩
              exact ⟨(mem_erase.mp hyS').1, hw⟩
            · rintro ⟨hne, hw⟩
              exact ⟨x, mem_erase.mpr ⟨hne, hx⟩, hw, rfl⟩
          have hinj : Function.Injective (fun y : {x // x ∈ S'} =>
              (⟨y.1, (erase_subset x0 S) y.2⟩ : {x // x ∈ S})) := by
            intro a b h
            exact Subtype.ext (congrArg (fun z : {x // x ∈ S} => z.1) h)
          have hc' : A'.card = (A.erase ⟨x0, hx0⟩).card := by
            rw [← himg, card_image_of_injective _ hinj]
          change A.card = (if w ⟨x0, hx0⟩ = r then 1 else 0) + A'.card
          rw [hc']
          by_cases hwr : w ⟨x0, hx0⟩ = r
          · rw [if_pos hwr]
            have hmem : (⟨x0, hx0⟩ : {x // x ∈ S}) ∈ A := mem_filter.mpr ⟨mem_attach _ _, hwr⟩
            have h1 := card_erase_add_one hmem
            omega
          · rw [if_neg hwr, zero_add]
            have hnmem : (⟨x0, hx0⟩ : {x // x ∈ S}) ∉ A := fun h => hwr (mem_filter.mp h).2
            rw [erase_eq_of_notMem hnmem]
        refine Finset.card_bij (fun w _ => res w) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwF, hwx0⟩ := mem_filter.mp hw
          have hwc := (mem_filter.mp hwF).2
          rw [mem_filter]
          refine ⟨mem_univ _, fun r => ?_⟩
          have hs := hcount_split w r
          rw [hwc r, hwx0] at hs
          by_cases hrr : r = r0
          · subst hrr; simp only [↓reduceIte, Function.update_self] at hs ⊢; omega
          · rw [Function.update_of_ne hrr]
            rw [if_neg (Ne.symm hrr), zero_add] at hs
            omega
        · intro w1 hw1 w2 hw2 heq
          ext ⟨x, hx⟩
          by_cases hxx : x = x0
          · have hsub : (⟨x, hx⟩ : {x // x ∈ S}) = ⟨x0, hx0⟩ := Subtype.ext hxx
            rw [hsub]
            exact congrArg Fin.val ((mem_filter.mp hw1).2.trans (mem_filter.mp hw2).2.symm)
          · exact congrArg Fin.val (congrFun heq ⟨x, mem_erase.mpr ⟨hxx, hx⟩⟩)
        · intro u hu
          have huc := (mem_filter.mp hu).2
          refine ⟨extW u, ?_, ?_⟩
          · rw [mem_filter]
            refine ⟨mem_filter.mpr ⟨mem_univ _, fun r => ?_⟩, by simp [extW]⟩
            have hres : res (extW u) = u := by
              ext ⟨y, hy⟩; simp [res, extW, (mem_erase.mp hy).1]
            have hs := hcount_split (extW u) r
            rw [hres, huc r] at hs
            have hx0_val : extW u ⟨x0, hx0⟩ = r0 := by simp [extW]
            rw [hx0_val] at hs
            by_cases hrr : r = r0
            · subst hrr; simp only [↓reduceIte, Function.update_self] at hs; omega
            · rw [Function.update_of_ne hrr, if_neg (Ne.symm hrr), zero_add] at hs; omega
          · ext ⟨y, hy⟩; simp [res, extW, (mem_erase.mp hy).1]
      change (F S c).card * ∏ r : Fin k, (c r).factorial = (n + 1).factorial
      rw [hpart, card_biUnion hdisj, sum_mul]
      have hterm : ∀ r0 ∈ posR, (Fby r0).card * ∏ r : Fin k, (c r).factorial = c r0 * n.factorial := by
        intro r0 hr0
        have hr0_ge : 1 ≤ c r0 := (mem_filter.mp hr0).2
        let c' := Function.update c r0 (c r0 - 1)
        have hc'_sum : ∑ r : Fin k, c' r = n := by
          have h1 := Finset.add_sum_erase (univ : Finset (Fin k)) c (mem_univ r0)
          have h2 := Finset.add_sum_erase (univ : Finset (Fin k)) c' (mem_univ r0)
          have h3 : ∑ r ∈ univ.erase r0, c' r = ∑ r ∈ univ.erase r0, c r :=
            sum_congr rfl fun r hr => Function.update_of_ne (mem_erase.mp hr).1 _ _
          rw [h3] at h2
          rw [hc] at h1
          dsimp only [c'] at h2 ⊢
          rw [Function.update_self] at h2
          omega
        have hprod_rel : ∏ r : Fin k, (c r).factorial = c r0 * ∏ r : Fin k, (c' r).factorial := by
          rw [← Finset.mul_prod_erase (univ : Finset (Fin k)) (fun r => (c r).factorial) (mem_univ r0),
              ← Finset.mul_prod_erase (univ : Finset (Fin k)) (fun r => (c' r).factorial) (mem_univ r0)]
          have hrest : ∏ r ∈ univ.erase r0, (c' r).factorial = ∏ r ∈ univ.erase r0, (c r).factorial :=
            prod_congr rfl fun r hr => by dsimp only [c']; rw [Function.update_of_ne (mem_erase.mp hr).1]
          have hc'r0 : c' r0 = c r0 - 1 := Function.update_self r0 _ c
          have hfac_r0 : (c r0).factorial = c r0 * (c r0 - 1).factorial := by
            cases hcr : c r0 with
            | zero => omega
            | succ m => simp [Nat.factorial_succ]
          rw [hrest, hc'r0, ← mul_assoc, ← hfac_r0]
        rw [hcard_eq r0 hr0, hprod_rel, mul_left_comm, ih S' hS'_card c' hc'_sum]
      rw [sum_congr rfl hterm, ← sum_mul]
      have hsum_pos : ∑ r0 ∈ posR, c r0 = n + 1 := by
        rw [← hc]
        refine Finset.sum_subset (subset_univ posR) fun r _ hnr => ?_
        simp only [posR, mem_filter, mem_univ, true_and, not_le] at hnr
        omega
      rw [hsum_pos, Nat.factorial_succ]
  have h1 := hgen k univ (by simp) b hb
  let e : (Fin k → Fin k) ≃ ({x : Fin k // x ∈ (univ : Finset (Fin k))} → Fin k) :=
    ⟨fun w x => w x.1, fun u x => u ⟨x, mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
  have hcard_trans : ((univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w = b)).card =
      ((univ : Finset ({x : Fin k // x ∈ (univ : Finset (Fin k))} → Fin k)).filter
        (fun w => ∀ r, ((univ : Finset (Fin k)).attach.filter (fun x => w x = r)).card = b r)).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ (fun a _ b _ h => e.injective h) ?_
    · intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨mem_univ _, fun r => ?_⟩
      have hbc : blockCount w r = b r := congrFun hw.2 r
      rw [← hbc]
      unfold blockCount
      have himg : ((univ : Finset (Fin k)).attach.filter (fun x => e w x = r)).image Subtype.val =
          univ.filter (fun x => w x = r) := by
        ext x; simp [e]
      rw [← himg, card_image_of_injective _ Subtype.val_injective]
    · intro u hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      rw [mem_filter] at hu ⊢
      refine ⟨mem_univ _, funext fun r => ?_⟩
      rw [← hu.2 r]
      unfold blockCount
      have himg : ((univ : Finset (Fin k)).attach.filter (fun x => u x = r)).image Subtype.val =
          univ.filter (fun x => e.symm u x = r) := by
        ext x; simp [e]
      rw [← himg, card_image_of_injective _ Subtype.val_injective]
  rw [hcard_trans]
  exact h1

private lemma count_extensions_lower {α : Type*} [DecidableEq α] (P : Finset α) (m : ℕ)
    (f : Finset α → ℝ) :
    (∑ S ∈ P.powersetCard m, ∑ p ∈ P \ S, f (insert p S)) =
      (m + 1 : ℝ) * ∑ S ∈ P.powersetCard (m + 1), f S := by
  classical
  have hdouble : (∑ S ∈ P.powersetCard m, ∑ p ∈ P \ S, f (insert p S)) =
      ∑ S ∈ P.powersetCard (m + 1), ∑ _p ∈ S, f S := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun z _ => ⟨insert z.2 z.1, z.2⟩) (fun z _ => ⟨z.1.erase z.2, z.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨s, p⟩ h
      obtain ⟨hs, hp⟩ := mem_sigma.mp h
      obtain ⟨hsP, hk⟩ := mem_powersetCard.mp hs
      obtain ⟨hpP, hps⟩ := mem_sdiff.mp hp
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hpP hsP, by rw [card_insert_of_notMem hps, hk]⟩, mem_insert_self _ _⟩
    · rintro ⟨s, p⟩ h
      obtain ⟨hs, hp⟩ := mem_sigma.mp h
      obtain ⟨hsP, hk⟩ := mem_powersetCard.mp hs
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans hsP, by rw [card_erase_of_mem hp, hk]; omega⟩,
        mem_sdiff.mpr ⟨hsP hp, notMem_erase _ _⟩⟩
    · rintro ⟨s, p⟩ h; simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
    · rintro ⟨s, p⟩ h; simp only [insert_erase (mem_sigma.mp h).2]
    · intro _ _; rfl
  rw [hdouble, mul_sum]
  exact sum_congr rfl fun s hs => by simp [(mem_powersetCard.mp hs).2]

private lemma orderedCloseSum_nonneg (B : List (Finset ℕ × ℝ)) (a : ℕ) :
    0 ≤ orderedCloseSum B a := by
  induction B generalizing a with
  | nil => exact Nat.cast_nonneg _
  | cons v vs ih =>
    exact sum_nonneg fun p _ => mul_nonneg (ih (a * p)) (by positivity)

private lemma orderedCloseSum_replicate_ge (P : Finset ℕ) (u : ℝ) (rest : List (Finset ℕ × ℝ))
    (m : ℕ) :
    ∀ a : ℕ,
      (m.factorial : ℝ) * ∑ S ∈ P.powersetCard m,
          orderedCloseSum rest (a * ∏ p ∈ S, p) * ∏ p ∈ S, (p : ℝ)⁻¹ ≤
        orderedCloseSum (List.replicate m (P, u) ++ rest) a := by
  induction m with
  | zero =>
    intro a; simp
  | succ m ih =>
    intro a
    rw [List.replicate_succ, List.cons_append]
    change ((((m + 1).factorial : ℕ) : ℝ)) * _ ≤
      ∑ p ∈ P, orderedCloseSum (List.replicate m (P, u) ++ rest) (a * p) * (p : ℝ)⁻¹
    have hstep : ∑ p ∈ P,
        ((m.factorial : ℝ) * ∑ S ∈ P.powersetCard m,
          orderedCloseSum rest (a * p * ∏ q ∈ S, q) * ∏ q ∈ S, (q : ℝ)⁻¹) * (p : ℝ)⁻¹ ≤
        ∑ p ∈ P, orderedCloseSum (List.replicate m (P, u) ++ rest) (a * p) * (p : ℝ)⁻¹ :=
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (ih (a * p)) (by positivity)
    refine le_trans ?_ hstep
    have hswap : (m.factorial : ℝ) *
        (∑ S ∈ P.powersetCard m, ∑ p ∈ P \ S,
          orderedCloseSum rest (a * ∏ q ∈ insert p S, q) * ∏ q ∈ insert p S, (q : ℝ)⁻¹) ≤
        ∑ p ∈ P, ((m.factorial : ℝ) * ∑ S ∈ P.powersetCard m,
          orderedCloseSum rest (a * p * ∏ q ∈ S, q) * ∏ q ∈ S, (q : ℝ)⁻¹) * (p : ℝ)⁻¹ := by
      have hrhs : ∑ p ∈ P, ((m.factorial : ℝ) * ∑ S ∈ P.powersetCard m,
          orderedCloseSum rest (a * p * ∏ q ∈ S, q) * ∏ q ∈ S, (q : ℝ)⁻¹) * (p : ℝ)⁻¹ =
          (m.factorial : ℝ) * ∑ S ∈ P.powersetCard m, ∑ p ∈ P,
            orderedCloseSum rest (a * p * ∏ q ∈ S, q) * ((∏ q ∈ S, (q : ℝ)⁻¹) * (p : ℝ)⁻¹) := by
        conv_rhs => rw [sum_comm]
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_assoc, sum_mul, mul_sum, mul_sum]
        exact sum_congr rfl fun S _ => by ring
      rw [hrhs]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine sum_le_sum fun S _ => ?_
      have hcongr : ∑ p ∈ P \ S, orderedCloseSum rest (a * ∏ q ∈ insert p S, q) *
            ∏ q ∈ insert p S, (q : ℝ)⁻¹ =
          ∑ p ∈ P \ S, orderedCloseSum rest (a * p * ∏ q ∈ S, q) *
            ((∏ q ∈ S, (q : ℝ)⁻¹) * (p : ℝ)⁻¹) := by
        refine sum_congr rfl fun p hp => ?_
        have hps : p ∉ S := (mem_sdiff.mp hp).2
        rw [prod_insert hps, prod_insert hps, mul_assoc a p, mul_comm (p : ℝ)⁻¹]
      rw [hcongr]
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ =>
        mul_nonneg (orderedCloseSum_nonneg rest _) (by positivity))
    refine le_trans ?_ hswap
    rw [count_extensions_lower P m (fun S => orderedCloseSum rest (a * ∏ q ∈ S, q) * ∏ q ∈ S, (q : ℝ)⁻¹),
      ← mul_assoc]
    have hfac : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * (m + 1 : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]
    rw [hfac]

private lemma blockPenalty_append (xs ys : List (Finset ℕ × ℝ)) :
    blockPenalty (xs ++ ys) = blockPenalty xs + (2 : ℝ) ^ xs.length * blockPenalty ys := by
  induction xs with
  | nil => simp [blockPenalty]
  | cons v vs ih =>
    obtain ⟨P, u⟩ := v
    simp only [List.cons_append, blockPenalty, List.length_cons, ih, pow_succ]
    ring

private lemma blockPenalty_replicate (P : Finset ℕ) (u : ℝ) (m : ℕ) :
    blockPenalty (List.replicate m (P, u)) = ((2 : ℝ) ^ m - 1) * u := by
  induction m with
  | zero => simp [blockPenalty]
  | succ m ih =>
    rw [List.replicate_succ, blockPenalty, ih, pow_succ]
    ring

/-- Multi-block version: for `B_list` built from `k` blocks `(D r, u r)` repeated `b r` times,
`(∏ r, (b r)!) * ∑_{S ∈ piFinset} closePairs(∏ S) / (∏ S) ≤ orderedCloseSum B_list 1`. -/
lemma orderedCloseSum_profile_ge {k : ℕ}
    (D : Fin k → Finset ℕ) (u : Fin k → ℝ) (b : Fin k → ℕ) :
    let Blist : List (Finset ℕ × ℝ) :=
      (List.finRange k).flatMap (fun r => List.replicate (b r) (D r, u r))
    (∏ r : Fin k, ((b r).factorial : ℝ)) *
      ∑ S ∈ Fintype.piFinset (fun r : Fin k => (D r).powersetCard (b r)),
        (closePairs (∏ r : Fin k, ∏ p ∈ S r, p) : ℝ) * ∏ r : Fin k, ∏ p ∈ S r, (p : ℝ)⁻¹ ≤
      orderedCloseSum Blist 1 := by
  classical
  have hseg : ∀ (m : ℕ) (hm : m ≤ k) (a : ℕ) (rest : List (Finset ℕ × ℝ)),
      let sub : Finset (Fin k) := univ.filter (fun r => r.val < m)
      let Bseg : List (Finset ℕ × ℝ) :=
        (List.range m).flatMap (fun i =>
          if h : i < k then List.replicate (b ⟨i, h⟩) (D ⟨i, h⟩, u ⟨i, h⟩) else [])
      (∏ r ∈ sub, ((b r).factorial : ℝ)) *
        ∑ S ∈ Fintype.piFinset (fun r : {r : Fin k // r ∈ sub} => (D r.1).powersetCard (b r.1)),
          orderedCloseSum rest (a * ∏ r : {r : Fin k // r ∈ sub}, ∏ p ∈ S r, p) *
            ∏ r : {r : Fin k // r ∈ sub}, ∏ p ∈ S r, (p : ℝ)⁻¹ ≤
        orderedCloseSum (Bseg ++ rest) a := by
    intro m
    induction m with
    | zero =>
      intro hm a rest
      dsimp only
      let sub0 : Finset (Fin k) := univ.filter (fun r : Fin k => r.val < 0)
      have hsub : sub0 = ∅ := by ext r; simp [sub0]
      have hprod1 : ∏ r ∈ sub0, ((b r).factorial : ℝ) = 1 := by
        rw [hsub, prod_empty]
      change (∏ r ∈ sub0, ((b r).factorial : ℝ)) * _ ≤ _
      rw [hprod1, one_mul]
      let emptyFn : ∀ r : {r : Fin k // r ∈ sub0}, Finset ℕ :=
        fun r => False.elim (Nat.not_lt_zero _ (mem_filter.mp r.2).2)
      have hpi_eq : ∀ S ∈ Fintype.piFinset (fun r : {r : Fin k // r ∈ sub0} => (D r.1).powersetCard (b r.1)),
          S = emptyFn := by
        intro S _
        funext ⟨r, hr⟩
        exact False.elim (Nat.not_lt_zero _ (mem_filter.mp hr).2)
      have hmem_emp : emptyFn ∈ Fintype.piFinset (fun r : {r : Fin k // r ∈ sub0} => (D r.1).powersetCard (b r.1)) :=
        Fintype.mem_piFinset.mpr fun ⟨r, hr⟩ => False.elim (Nat.not_lt_zero _ (mem_filter.mp hr).2)
      rw [Finset.sum_eq_single emptyFn (fun S hS hne => absurd (hpi_eq S hS) hne) (fun h => absurd hmem_emp h)]
      have hemp : (univ : Finset {r : Fin k // r ∈ sub0}) = ∅ := by
        ext ⟨r, hr⟩; exact False.elim (Nat.not_lt_zero _ (mem_filter.mp hr).2)
      simp [hemp]
    | succ m ih =>
      intro hm a rest
      dsimp only
      have hm' : m < k := Nat.lt_of_succ_le hm
      let r0 : Fin k := ⟨m, hm'⟩
      let sub0 : Finset (Fin k) := univ.filter (fun r => r.val < m)
      let sub1 : Finset (Fin k) := univ.filter (fun r => r.val < m + 1)
      have hr0_not : r0 ∉ sub0 := by simp [sub0, r0]
      have hsub1 : sub1 = insert r0 sub0 := by
        ext r; simp only [sub1, sub0, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, r0]; omega
      let rep_r0 := List.replicate (b r0) (D r0, u r0)
      let B0 := (List.range m).flatMap (fun i =>
        if h : i < k then List.replicate (b ⟨i, h⟩) (D ⟨i, h⟩, u ⟨i, h⟩) else [])
      have hB1 : ((List.range (m + 1)).flatMap (fun i =>
          if h : i < k then List.replicate (b ⟨i, h⟩) (D ⟨i, h⟩, u ⟨i, h⟩) else [])) ++ rest =
          B0 ++ (rep_r0 ++ rest) := by
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, dif_pos hm', List.append_assoc, B0, rep_r0, r0]
      rw [hB1]
      have h1 := ih (Nat.le_of_lt hm') a (rep_r0 ++ rest)
      dsimp only at h1
      refine le_trans ?_ h1
      have hprod_sub1 : ∏ r ∈ sub1, ((b r).factorial : ℝ) =
          ((b r0).factorial : ℝ) * ∏ r ∈ sub0, ((b r).factorial : ℝ) := by
        rw [hsub1, prod_insert hr0_not]
      let P0 := Fintype.piFinset (fun r : {r : Fin k // r ∈ sub0} => (D r.1).powersetCard (b r.1))
      let P1 := Fintype.piFinset (fun r : {r : Fin k // r ∈ sub1} => (D r.1).powersetCard (b r.1))
      let splitMap (S : ∀ r : {r : Fin k // r ∈ sub1}, Finset ℕ) :
          (∀ r : {r : Fin k // r ∈ sub0}, Finset ℕ) × Finset ℕ :=
        (fun r => S ⟨r.1, by rw [hsub1]; exact mem_insert_of_mem r.2⟩,
         S ⟨r0, by rw [hsub1]; exact mem_insert_self _ _⟩)
      have hsum_split :
          ∑ S ∈ P1, orderedCloseSum rest (a * ∏ r : {r : Fin k // r ∈ sub1}, ∏ p ∈ S r, p) *
            ∏ r : {r : Fin k // r ∈ sub1}, ∏ p ∈ S r, (p : ℝ)⁻¹ =
          ∑ S0 ∈ P0, ∑ T ∈ (D r0).powersetCard (b r0),
            orderedCloseSum rest ((a * ∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, p) * ∏ p ∈ T, p) *
              ((∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, (p : ℝ)⁻¹) * ∏ p ∈ T, (p : ℝ)⁻¹) := by
        rw [← sum_product']
        refine Finset.sum_bij (fun S _ => splitMap S) ?_ ?_ ?_ ?_
        · intro S hS
          rw [Fintype.mem_piFinset] at hS
          exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun r => hS _, hS _⟩
        · intro S1 _ S2 _ heq
          funext ⟨r, hr⟩
          have hr' := hr
          rw [hsub1, mem_insert] at hr'
          rcases hr' with rfl | hr0
          · exact congrArg Prod.snd heq
          · exact congrFun (congrArg Prod.fst heq) ⟨r, hr0⟩
        · rintro ⟨S0, T⟩ hpair
          obtain ⟨hS0, hT⟩ := mem_product.mp hpair
          rw [Fintype.mem_piFinset] at hS0
          let S : ∀ r : {r : Fin k // r ∈ sub1}, Finset ℕ := fun r =>
            if h : r.1 = r0 then T else S0 ⟨r.1, (mem_insert.mp (hsub1 ▸ r.2)).resolve_left h⟩
          refine ⟨S, Fintype.mem_piFinset.mpr fun ⟨r, hr⟩ => ?_, ?_⟩
          · dsimp only [S]
            by_cases h : r = r0
            · rw [dif_pos h]; subst h; exact hT
            · rw [dif_neg h]; exact hS0 _
          · refine Prod.ext ?_ (by simp [splitMap, S])
            funext ⟨r, hr⟩
            have hne : r ≠ r0 := fun h => hr0_not (h ▸ hr)
            simp [splitMap, S, hne]
        · intro S _
          let r0' : {r : Fin k // r ∈ sub1} := ⟨r0, by rw [hsub1]; exact mem_insert_self _ _⟩
          let embSub : {r : Fin k // r ∈ sub0} → {r : Fin k // r ∈ sub1} :=
            fun r => ⟨r.1, by rw [hsub1]; exact mem_insert_of_mem r.2⟩
          have hemb_mem : ∀ r : {r : Fin k // r ∈ sub0}, embSub r ∈ (univ : Finset {r : Fin k // r ∈ sub1}).erase r0' := by
            intro r
            refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
            have hval : r.1 = r0 := congrArg Subtype.val h
            exact hr0_not (hval ▸ r.2)
          have hemb_inj : ∀ a ∈ (univ : Finset {r : Fin k // r ∈ sub0}),
              ∀ b ∈ (univ : Finset {r : Fin k // r ∈ sub0}), embSub a = embSub b → a = b := by
            intro a _ b _ h
            exact Subtype.ext (by simpa [embSub] using congrArg Subtype.val h)
          have hemb_surj : ∀ r ∈ (univ : Finset {r : Fin k // r ∈ sub1}).erase r0',
              ∃ r' : {r : Fin k // r ∈ sub0}, ∃ _ : r' ∈ (univ : Finset {r : Fin k // r ∈ sub0}), embSub r' = r := by
            intro r hr
            have h1 : r.1 ∈ insert r0 sub0 := hsub1 ▸ r.2
            have hne : r.1 ≠ r0 := fun he => (mem_erase.mp hr).1 (Subtype.ext he)
            exact ⟨⟨r.1, (mem_insert.mp h1).resolve_left hne⟩, mem_univ _, Subtype.ext rfl⟩
          have hprod_nat : ∏ r : {r : Fin k // r ∈ sub1}, ∏ p ∈ S r, p =
              (∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ (splitMap S).1 r, p) * ∏ p ∈ (splitMap S).2, p := by
            rw [← Finset.mul_prod_erase univ _ (mem_univ r0'), mul_comm]
            congr 1
            exact (Finset.prod_bij (fun r _ => embSub r) (fun r _ => hemb_mem r) hemb_inj hemb_surj (fun _ _ => rfl)).symm
          have hprod_real : ∏ r : {r : Fin k // r ∈ sub1}, ∏ p ∈ S r, (p : ℝ)⁻¹ =
              (∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ (splitMap S).1 r, (p : ℝ)⁻¹) *
                ∏ p ∈ (splitMap S).2, (p : ℝ)⁻¹ := by
            rw [← Finset.mul_prod_erase univ _ (mem_univ r0'), mul_comm]
            congr 1
            exact (Finset.prod_bij (fun r _ => embSub r) (fun r _ => hemb_mem r) hemb_inj hemb_surj (fun _ _ => rfl)).symm
          rw [hprod_nat, hprod_real, mul_assoc]
      change (∏ r ∈ sub1, ((b r).factorial : ℝ)) *
          ∑ S ∈ P1, orderedCloseSum rest (a * ∏ r : {r : Fin k // r ∈ sub1}, ∏ p ∈ S r, p) *
            ∏ r : {r : Fin k // r ∈ sub1}, ∏ p ∈ S r, (p : ℝ)⁻¹ ≤ _
      rw [hprod_sub1, hsum_split, mul_comm ((b r0).factorial : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
      rw [mul_sum]
      refine sum_le_sum fun S0 _ => ?_
      have hrep := orderedCloseSum_replicate_ge (D r0) (u r0) rest (b r0)
        (a * ∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, p)
      calc ((b r0).factorial : ℝ) * ∑ T ∈ (D r0).powersetCard (b r0),
              orderedCloseSum rest ((a * ∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, p) * ∏ p ∈ T, p) *
                ((∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, (p : ℝ)⁻¹) * ∏ p ∈ T, (p : ℝ)⁻¹)
          = (((b r0).factorial : ℝ) * ∑ T ∈ (D r0).powersetCard (b r0),
              orderedCloseSum rest ((a * ∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, p) * ∏ p ∈ T, p) *
                ∏ p ∈ T, (p : ℝ)⁻¹) *
            (∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, (p : ℝ)⁻¹) := by
              rw [mul_sum]
              conv_rhs => rw [mul_sum, sum_mul]
              exact sum_congr rfl fun T _ => by ring
        _ ≤ orderedCloseSum (rep_r0 ++ rest) (a * ∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, p) *
            (∏ r : {r : Fin k // r ∈ sub0}, ∏ p ∈ S0 r, (p : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hrep (prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
  have hfull := hseg k le_rfl 1 []
  dsimp only at hfull ⊢
  rw [List.append_nil, flatMap_range_eq_finRange k (fun r => List.replicate (b r) (D r, u r))] at hfull
  have hsub_univ : univ.filter (fun r : Fin k => r.val < k) = univ := by ext r; simp [r.isLt]
  refine le_trans ?_ hfull
  have hprod_eq : ∏ r : Fin k, ((b r).factorial : ℝ) =
      ∏ r ∈ univ.filter (fun r : Fin k => r.val < k), ((b r).factorial : ℝ) := by rw [hsub_univ]
  rw [hprod_eq]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  let subK := univ.filter (fun r : Fin k => r.val < k)
  let eqv : (Fin k → Finset ℕ) ≃ (∀ r : {r : Fin k // r ∈ subK}, Finset ℕ) :=
    ⟨fun S r => S r.1, fun S r => S ⟨r, mem_filter.mpr ⟨mem_univ r, r.isLt⟩⟩, fun _ => rfl, fun _ => rfl⟩
  refine le_of_eq (Finset.sum_bij (fun S _ => eqv S) ?_ (fun a _ b _ h => eqv.injective h) ?_ ?_)
  · intro S hS
    rw [Fintype.mem_piFinset] at hS ⊢; intro r; exact hS r.1
  · intro S hS
    refine ⟨eqv.symm S, ?_, eqv.apply_symm_apply S⟩
    rw [Fintype.mem_piFinset] at hS ⊢; intro r; exact hS _
  · intro S _
    have hp1 : ∏ r : Fin k, ∏ p ∈ S r, p = ∏ r : {r : Fin k // r ∈ subK}, ∏ p ∈ eqv S r, p := by
      refine Finset.prod_bij (fun r _ => ⟨r, mem_filter.mpr ⟨mem_univ r, r.isLt⟩⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun r _ => ⟨r.1, mem_univ _, rfl⟩) (fun _ _ => rfl)
    have hp2 : ∏ r : Fin k, ∏ p ∈ S r, (p : ℝ)⁻¹ = ∏ r : {r : Fin k // r ∈ subK}, ∏ p ∈ eqv S r, (p : ℝ)⁻¹ := by
      refine Finset.prod_bij (fun r _ => ⟨r, mem_filter.mpr ⟨mem_univ r, r.isLt⟩⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun r _ => ⟨r.1, mem_univ _, rfl⟩) (fun _ _ => rfl)
    simp only [orderedCloseSum, one_mul, hp1, hp2]
    rfl

/-- Exact bound on `blockPenalty` of the profile list in terms of `cyclicProductSum`. -/
lemma blockPenalty_profile_le {k : ℕ} [NeZero k] (J0 : ℕ)
    (D : Fin k → Finset ℕ) (b : Fin k → ℕ) :
    let Blist : List (Finset ℕ × ℝ) :=
      (List.finRange k).flatMap (fun r => List.replicate (b r) (D r, 8 / (2 : ℝ) ^ (J0 + r.val)))
    blockPenalty Blist ≤ (16 / (2 : ℝ) ^ J0) * cyclicProductSum (blockFactor b) k 0 := by
  have haux : ∀ (m : ℕ) (hm : m ≤ k),
      let Bseg : List (Finset ℕ × ℝ) :=
        (List.range m).flatMap (fun i =>
          if h : i < k then List.replicate (b ⟨i, h⟩) (D ⟨i, h⟩, 8 / (2 : ℝ) ^ (J0 + i)) else [])
      Bseg.length = (∑ i ∈ range m, if h : i < k then b ⟨i, h⟩ else 0) ∧
      blockPenalty Bseg ≤
        (16 / (2 : ℝ) ^ J0) * ∑ h ∈ range m, ∏ i ∈ range (h + 1), blockFactor b i := by
    intro m
    induction m with
    | zero => intro _; simp [blockPenalty]
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_le hm
      obtain ⟨hlen, hpen⟩ := ih (Nat.le_of_lt hm')
      dsimp only at hlen hpen ⊢
      have hB : (List.range (m + 1)).flatMap (fun i =>
          if h : i < k then List.replicate (b ⟨i, h⟩) (D ⟨i, h⟩, 8 / (2 : ℝ) ^ (J0 + i)) else []) =
          ((List.range m).flatMap (fun i =>
            if h : i < k then List.replicate (b ⟨i, h⟩) (D ⟨i, h⟩, 8 / (2 : ℝ) ^ (J0 + i)) else [])) ++
          List.replicate (b ⟨m, hm'⟩) (D ⟨m, hm'⟩, 8 / (2 : ℝ) ^ (J0 + m)) := by
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, dif_pos hm']
      rw [hB]
      constructor
      · rw [List.length_append, hlen, List.length_replicate, sum_range_succ, dif_pos hm']
      · rw [blockPenalty_append, blockPenalty_replicate, hlen, sum_range_succ, mul_add]
        apply add_le_add hpen
        have hterm : (2 : ℝ) ^ (∑ i ∈ range m, if h : i < k then b ⟨i, h⟩ else 0) *
            ((2 : ℝ) ^ b ⟨m, hm'⟩ - 1) * (8 / (2 : ℝ) ^ (J0 + m)) ≤
            (16 / (2 : ℝ) ^ J0) * ∏ i ∈ range (m + 1), blockFactor b i := by
          have hprod : ∏ i ∈ range (m + 1), blockFactor b i =
              (2 : ℝ) ^ (∑ i ∈ range (m + 1), if h : i < k then b ⟨i, h⟩ else 0) / (2 : ℝ) ^ (m + 1) := by
            unfold blockFactor
            rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_const, card_range]
            congr 2
            refine sum_congr rfl fun i hi => ?_
            have hik : i < k := by have := mem_range.mp hi; omega
            rw [dif_pos hik]
            congr 1; ext; exact Nat.mod_eq_of_lt hik
          rw [hprod, sum_range_succ, dif_pos hm', pow_add, pow_add, pow_succ]
          have hsub_le : (2 : ℝ) ^ b ⟨m, hm'⟩ - 1 ≤ (2 : ℝ) ^ b ⟨m, hm'⟩ := by linarith
          have hnn : 0 ≤ (2 : ℝ) ^ (∑ i ∈ range m, if h : i < k then b ⟨i, h⟩ else 0) *
              (8 / ((2 : ℝ) ^ J0 * (2 : ℝ) ^ m)) := by positivity
          calc (2 : ℝ) ^ (∑ i ∈ range m, if h : i < k then b ⟨i, h⟩ else 0) *
                ((2 : ℝ) ^ b ⟨m, hm'⟩ - 1) * (8 / ((2 : ℝ) ^ J0 * (2 : ℝ) ^ m))
              ≤ (2 : ℝ) ^ (∑ i ∈ range m, if h : i < k then b ⟨i, h⟩ else 0) *
                (2 : ℝ) ^ b ⟨m, hm'⟩ * (8 / ((2 : ℝ) ^ J0 * (2 : ℝ) ^ m)) := by nlinarith
            _ = (16 / (2 : ℝ) ^ J0) *
                ((2 : ℝ) ^ (∑ i ∈ range m, if h : i < k then b ⟨i, h⟩ else 0) *
                  (2 : ℝ) ^ b ⟨m, hm'⟩ / ((2 : ℝ) ^ m * 2)) := by field_simp; ring
        linarith
  have hfinal := (haux k le_rfl).2
  dsimp only at hfinal ⊢
  rw [flatMap_range_eq_finRange k (fun r => List.replicate (b r) (D r, 8 / (2 : ℝ) ^ (J0 + r.val)))] at hfinal
  simpa [cyclicProductSum] using hfinal

/-! ### Part 3: Elementary Stirling upper bound (`k! ≤ 4 √k (k/e)^k`) and squarefree helpers -/

private lemma two_mul_le_log_div (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log (1 + x) - Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      exact (((continuousAt_const.add continuousAt_id).log h1.ne').sub
        ((continuousAt_const.sub continuousAt_id).log h2.ne')).sub
        (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1.ne'
      have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h2.ne'
      have hd3 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact ((hd1.sub hd2).sub hd3).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1.ne'
      have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h2.ne'
      have hd3 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hdg : HasDerivAt g (1 / (1 + t) - -1 / (1 - t) - 2) t := (hd1.sub hd2).sub hd3
      rw [hdg.deriv]
      have hEq : 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [hEq]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  dsimp only [g] at hle
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at hle
  linarith

/-- Elementary Stirling upper bound: `k! ≤ 4 √k (k / e)^k` for all `k ≥ 1`. -/
lemma factorial_le_stirling (k : ℕ) (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ 4 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      norm_num [Nat.factorial]
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [← div_eq_mul_inv, one_le_div hpos]
      linarith
    | succ m =>
      let k := m + 1
      have hk1 : 1 ≤ k := by omega
      have hprev := ih hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
      have hstep : Real.exp 1 ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k := by
        have hlog_step : (1 : ℝ) ≤ ((k : ℝ) + (1 : ℝ) / 2) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          let x : ℝ := 1 / (2 * (k : ℝ) + 1)
          have hx0 : 0 ≤ x := by positivity
          have hx1 : x < 1 := by
            dsimp only [x]; rw [div_lt_one (by linarith)]; linarith
          have h2x := two_mul_le_log_div x hx0 hx1
          have hratio : (1 + x) / (1 - x) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
            dsimp only [x]; push_cast
            have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
            field_simp [hk_pos.ne', h2k1]; ring
          rw [← Real.log_div (by linarith) (by linarith), hratio] at h2x
          have hmul : ((k : ℝ) + (1 : ℝ) / 2) * (2 * x) = 1 := by
            dsimp only [x]; field_simp [show 2 * (k : ℝ) + 1 ≠ 0 by linarith]
          have hnn : 0 ≤ (k : ℝ) + (1 : ℝ) / 2 := by positivity
          nlinarith
        have hexp := Real.exp_le_exp.mpr hlog_step
        have hr_pos : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
        rw [add_mul, Real.exp_add, mul_comm (k : ℝ), Real.exp_mul, Real.exp_log hr_pos,
          Real.rpow_natCast, mul_comm ((1 : ℝ) / 2), Real.exp_mul, Real.exp_log hr_pos,
          ← Real.sqrt_eq_rpow] at hexp
        linarith
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      change ((k + 1).factorial : ℝ) ≤ 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)
      rw [hfac]
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq_eq : Real.sqrt (k : ℝ) * Real.sqrt (((k + 1 : ℕ) : ℝ) / (k : ℝ)) = Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul hk_pos.le, mul_div_cancel₀ _ hk_pos.ne']
      have hsimp : ((k : ℝ) / Real.exp 1) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
          ((k + 1 : ℕ) : ℝ) / Real.exp 1 := by field_simp [hk_pos.ne', he_pos.ne']
      calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) * (4 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
            mul_le_mul_of_nonneg_left hprev hk1_pos.le
        _ = (4 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k * (((k + 1 : ℕ) : ℝ) / Real.exp 1)) * Real.exp 1 := by
            field_simp [he_pos.ne']
        _ ≤ (4 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k * (((k + 1 : ℕ) : ℝ) / Real.exp 1)) *
            (Real.sqrt (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = 4 * (Real.sqrt (k : ℝ) * Real.sqrt (((k + 1 : ℕ) : ℝ) / (k : ℝ))) *
            ((((k : ℝ) / Real.exp 1) * (((k + 1 : ℕ) : ℝ) / (k : ℝ))) ^ k * (((k + 1 : ℕ) : ℝ) / Real.exp 1)) := by
            rw [mul_pow]; ring
        _ = 4 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
            rw [hsq_eq, hsimp, ← pow_succ]

/-- Squarefree product of distinct primes across pairwise disjoint prime sets has `2^(∑ |S r|)` divisors
and recovers the constituent sets via prime factorization. -/
lemma squarefree_profile_props {k : ℕ} {D : Fin k → Finset ℕ}
    (hdis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hpr : ∀ r, ∀ p ∈ D r, p.Prime)
    {S : Fin k → Finset ℕ} (hS : ∀ r, S r ⊆ D r) :
    let a := ∏ r : Fin k, ∏ p ∈ S r, p
    0 < a ∧ a.primeFactors = (univ : Finset (Fin k)).biUnion S ∧
    a.divisors.card = 2 ^ (∑ r : Fin k, (S r).card) := by
  classical
  let a := ∏ r : Fin k, ∏ p ∈ S r, p
  let U : Finset ℕ := (univ : Finset (Fin k)).biUnion S
  have hS_disj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S := fun i _ j _ hne =>
    (hdis i j hne).mono (hS i) (hS j)
  have hU_prime : ∀ p ∈ U, p.Prime := by
    intro p hp
    obtain ⟨r, _, hpr'⟩ := mem_biUnion.mp hp
    exact hpr r p (hS r hpr')
  have ha_eq : a = ∏ p ∈ U, p := (Finset.prod_biUnion hS_disj).symm
  have ha_pos : 0 < a := by
    rw [ha_eq]; exact prod_pos fun p hp => (hU_prime p hp).pos
  have hU_card : U.card = ∑ r : Fin k, (S r).card := Finset.card_biUnion hS_disj
  have hpf_all : ∀ V : Finset ℕ, (∀ p ∈ V, p.Prime) → (∏ p ∈ V, p).primeFactors = V := by
    intro V
    induction V using Finset.induction_on with
    | empty => intro _; simp
    | @insert q T hq ih =>
      intro hV
      have hq_pr : q.Prime := hV q (mem_insert_self q T)
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hV p (mem_insert_of_mem hp)
      have hT_pos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (hT_pr p hp).pos
      rw [prod_insert hq, Nat.primeFactors_mul hq_pr.ne_zero hT_pos.ne', hq_pr.primeFactors, ih hT_pr]
      ext x; simp
  have hpf : (∏ p ∈ U, p).primeFactors = U := hpf_all U hU_prime
  have hsf_all : ∀ V : Finset ℕ, (∀ p ∈ V, p.Prime) → Squarefree (∏ p ∈ V, p) := by
    intro V
    induction V using Finset.induction_on with
    | empty => intro _; simp
    | @insert q T hq ih =>
      intro hV
      have hq_pr : q.Prime := hV q (mem_insert_self q T)
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hV p (mem_insert_of_mem hp)
      rw [prod_insert hq, Nat.squarefree_mul_iff]
      refine ⟨?_, hq_pr.squarefree, ih hT_pr⟩
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      have hp_pr := hT_pr p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact (Nat.coprime_primes hq_pr hp_pr).mpr hne
  have hsf : Squarefree (∏ p ∈ U, p) := hsf_all U hU_prime
  have hdiv : (∏ p ∈ U, p).divisors.card = 2 ^ U.card := by
    have hU_ne : (∏ p ∈ U, p) ≠ 0 := (prod_pos fun p hp => (hU_prime p hp).pos).ne'
    have h1 := Nat.card_divisors hU_ne
    rw [h1, hpf]
    have hfac1 : ∀ p ∈ U, (∏ q ∈ U, q).factorization p = 1 := by
      intro p hp
      have hle : (∏ q ∈ U, q).factorization p ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hU_ne).mp hsf p
      have hge : 1 ≤ (∏ q ∈ U, q).factorization p :=
        ((hU_prime p hp).dvd_iff_one_le_factorization hU_ne).mp (dvd_prod_of_mem _ hp)
      omega
    calc ∏ p ∈ U, ((∏ q ∈ U, q).factorization p + 1)
        = ∏ _p ∈ U, 2 := prod_congr rfl fun p hp => by rw [hfac1 p hp]
      _ = 2 ^ U.card := by simp
  refine ⟨ha_pos, ?_, ?_⟩
  · change a.primeFactors = U
    rw [ha_eq]; exact hpf
  · change a.divisors.card = 2 ^ ∑ r : Fin k, (S r).card
    rw [ha_eq, hdiv, hU_card]

end

end Conjectures.Goldbach.Ford
