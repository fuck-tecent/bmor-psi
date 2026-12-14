import Conjectures.Oeis.A179967.H0CertTheoryUC
import Conjectures.Oeis.A179967.H0CertTheoryV
import Conjectures.Oeis.A179967.H0CertChk
import Conjectures.Oeis.A179967.Reductions

noncomputable section

namespace A179967H0Cert

open List


lemma u_step_sound (prev : BST) (lim : ℕ)
    (hprev : (BST.checkSortedCanonMass safeUC false 0 false 0 prev).1 = true)
    (hbound : ∀ p ∈ prev.toList, okBound lim p.1 = true) :
    ∀ M : S3, gPlusU prev M = if keepCond false lim M then gPlusU prev M else 0 := by
  have hp_spec := checkSortedCanonMass_spec safeUC prev false 0 false 0 hprev
  intro M
  by_cases hkeep : keepCond false lim M
  · simp [hkeep]
  · simp only [hkeep, ↓reduceIte]
    unfold gPlusU
    by_cases h0 : (0, 0) ∈ M
    · simp only [h0, ↓reduceIte]
      apply evalT_supp_fullKeys prev (fun _ => safeUC_lt) hprev
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hqeq⟩
      have hkeep_er : keepCond false lim (M.erase (0, 0)) := by
        rw [← hqeq]
        simp only [BST.fullKeys, BST.keys, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map] at hq
        rcases hq with ⟨p, hp, rfl⟩ | ⟨k, ⟨p, hp, rfl⟩, rfl⟩
        · rw [keepCond_iff_ok false lim (by simp) (KR_small p.1)]
          simp [toKey_KR (safeUC_lt (hp_spec.1 p hp).2.2.2), hbound p hp]
        · rw [KR_revKey (safeUC_lt (hp_spec.1 p hp).2.2.2), keepCond_revM, keepCond_iff_ok false lim (by simp) (KR_small p.1)]
          simp [toKey_KR (safeUC_lt (hp_spec.1 p hp).2.2.2), hbound p hp]
      apply hkeep
      unfold keepCond at hkeep_er ⊢
      have h1 : M.countP (·.1 = 2) = (M.erase (0, 0)).countP (·.1 = 2) := by
        rw [countP_fst_2, countP_fst_2, Multiset.count_erase_of_ne (by decide),
            Multiset.count_erase_of_ne (by decide), Multiset.count_erase_of_ne (by decide)]
      have h2 : M.countP (·.2 = 2) = (M.erase (0, 0)).countP (·.2 = 2) := by
        rw [countP_snd_2, countP_snd_2, Multiset.count_erase_of_ne (by decide),
            Multiset.count_erase_of_ne (by decide), Multiset.count_erase_of_ne (by decide)]
      rw [h1, h2]
      exact ⟨hkeep_er.1, hkeep_er.2.1, fun h => absurd h Bool.false_ne_true⟩
    · simp [h0]


/-! ## Assembly of Witness `fH0` and Verification of `H3` -/

theorem t0_sorted : (BST.checkSortedCanonMass safeUC false 0 false 0 T0).1 = true := by decide +kernel

theorem t0_okBound8 : ∀ p ∈ T0.toList, okBound 8 p.1 = true := by
  intro p hp
  simp only [T0, BST.toList, List.mem_singleton] at hp
  subst hp; decide

theorem t_sorted_of_and {safe : ℕ → Bool} {t : BST} {m : ℕ}
    (h : checkSortedMass safe t m = true) :
    (BST.checkSortedCanonMass safe false 0 false 0 t).1 = true := by
  unfold checkSortedMass at h
  dsimp only at h
  exact ((Bool.and_eq_true _ _).mp h).1

noncomputable def fH0 : ℕ → S3 → ℕ
  | 0 => evalT T0
  | 1 => gPlusU T0
  | 2 => evalT T1
  | 3 => evalT T2
  | 4 => gPlusU T2
  | 5 => evalT T3
  | 6 => evalT T4
  | 7 => gPlusU T4
  | 8 => evalT T5
  | 9 => evalT T6
  | 10 => gPlusU T6
  | 11 => evalT T7
  | 12 => evalT T8
  | 13 => gPlusU T8
  | 14 => evalT T9
  | 15 => evalT T10
  | 16 => gPlusU T10
  | 17 => evalT T11
  | 18 => evalT T12
  | 19 => gPlusU T12
  | 20 => evalT T13
  | _ => evalT T14

lemma fH0_zero (M : S3) : fH0 0 M = if M = 0 then 1 else 0 := by
  change evalT T0 M = _
  unfold evalT
  by_cases hM : M = 0
  · subst hM
    have hsm : smallM (0 : S3) := fun _ _ => by simp
    have htk : toKey (0 : S3) = 0 := by rw [toKey_expand]; simp
    simp only [hsm, htk, ↓reduceIte]
    decide
  · simp only [hM, ↓reduceIte]
    by_cases hsm : smallM M
    · simp only [hsm, ↓reduceIte]
      have htk_ne : toKey M ≠ 0 := by
        intro h0
        have := KR_toKey hsm
        rw [h0] at this
        have hkr0 : KR 0 = 0 := by unfold KR; simp
        rw [hkr0] at this
        exact hM this.symm
      have hrev_ne : revKey (toKey M) ≠ 0 := by
        intro hr0
        have := revKey_involutive (toKey_lt hsm)
        rw [hr0] at this
        exact htk_ne this.symm
      rw [BST.get_eq]
      unfold T0; rw [BST.getAux_leaf]
      by_cases hle : toKey M ≤ revKey (toKey M)
      · simp [hle, htk_ne]
      · simp [hle, hrev_ne]
    · simp [hsm]

lemma okR_fH0 : okR fH0 := by
  refine ⟨fH0_zero, ?_⟩
  have ht1 := t_sorted_of_and step_uc_0_sorted_mass
  have ht2 := t_sorted_of_and step_v_0_sorted_mass
  have ht3 := t_sorted_of_and step_uc_1_sorted_mass
  have ht4 := t_sorted_of_and step_v_1_sorted_mass
  have ht5 := t_sorted_of_and step_uc_2_sorted_mass
  have ht6 := t_sorted_of_and step_v_2_sorted_mass
  have ht7 := t_sorted_of_and step_uc_3_sorted_mass
  have ht8 := t_sorted_of_and step_v_3_sorted_mass
  have ht9 := t_sorted_of_and step_uc_4_sorted_mass
  have ht10 := t_sorted_of_and step_v_4_sorted_mass
  have ht11 := t_sorted_of_and step_uc_5_sorted_mass
  have ht12 := t_sorted_of_and step_v_5_sorted_mass
  have ht13 := t_sorted_of_and step_uc_6_sorted_mass
  intro s hs M
  interval_cases s
  · simpa [fH0, keepCond, gPlusU] using u_step_sound T0 8 t0_sorted t0_okBound8 M
  · simpa [fH0, stepUC_fn, keepCond] using uc_step_sound T0 T1 8 t0_sorted step_uc_0_sorted_mass step_uc_0_pred M
  · simpa [fH0, stepV_fn, keepCond] using v_step_sound T1 T2 false 7 (by simp) safeUC (fun _ => safeUC_imp_safeFinal) ht1 step_v_0_sorted_mass step_v_0_pred M
  · simpa [fH0, keepCond, gPlusU] using u_step_sound T2 7 ht2 (fun p hp => (checkPredV_spec T1 false 7 T2 step_v_0_pred p hp).1) M
  · simpa [fH0, stepUC_fn, keepCond] using uc_step_sound T2 T3 7 ht2 step_uc_1_sorted_mass step_uc_1_pred M
  · simpa [fH0, stepV_fn, keepCond] using v_step_sound T3 T4 false 6 (by simp) safeUC (fun _ => safeUC_imp_safeFinal) ht3 step_v_1_sorted_mass step_v_1_pred M
  · simpa [fH0, keepCond, gPlusU] using u_step_sound T4 6 ht4 (fun p hp => (checkPredV_spec T3 false 6 T4 step_v_1_pred p hp).1) M
  · simpa [fH0, stepUC_fn, keepCond] using uc_step_sound T4 T5 6 ht4 step_uc_2_sorted_mass step_uc_2_pred M
  · simpa [fH0, stepV_fn, keepCond] using v_step_sound T5 T6 false 5 (by simp) safeUC (fun _ => safeUC_imp_safeFinal) ht5 step_v_2_sorted_mass step_v_2_pred M
  · simpa [fH0, keepCond, gPlusU] using u_step_sound T6 5 ht6 (fun p hp => (checkPredV_spec T5 false 5 T6 step_v_2_pred p hp).1) M
  · simpa [fH0, stepUC_fn, keepCond] using uc_step_sound T6 T7 5 ht6 step_uc_3_sorted_mass step_uc_3_pred M
  · simpa [fH0, stepV_fn, keepCond] using v_step_sound T7 T8 false 4 (by simp) safeUC (fun _ => safeUC_imp_safeFinal) ht7 step_v_3_sorted_mass step_v_3_pred M
  · simpa [fH0, keepCond, gPlusU] using u_step_sound T8 4 ht8 (fun p hp => (checkPredV_spec T7 false 4 T8 step_v_3_pred p hp).1) M
  · simpa [fH0, stepUC_fn, keepCond] using uc_step_sound T8 T9 4 ht8 step_uc_4_sorted_mass step_uc_4_pred M
  · simpa [fH0, stepV_fn, keepCond] using v_step_sound T9 T10 false 3 (by simp) safeUC (fun _ => safeUC_imp_safeFinal) ht9 step_v_4_sorted_mass step_v_4_pred M
  · simpa [fH0, keepCond, gPlusU] using u_step_sound T10 3 ht10 (fun p hp => (checkPredV_spec T9 false 3 T10 step_v_4_pred p hp).1) M
  · simpa [fH0, stepUC_fn, keepCond] using uc_step_sound T10 T11 3 ht10 step_uc_5_sorted_mass step_uc_5_pred M
  · simpa [fH0, stepV_fn, keepCond] using v_step_sound T11 T12 false 2 (by simp) safeUC (fun _ => safeUC_imp_safeFinal) ht11 step_v_5_sorted_mass step_v_5_pred M
  · simpa [fH0, keepCond, gPlusU] using u_step_sound T12 2 ht12 (fun p hp => (checkPredV_spec T11 false 2 T12 step_v_5_pred p hp).1) M
  · simpa [fH0, stepUC_fn, keepCond] using uc_step_sound T12 T13 2 ht12 step_uc_6_sorted_mass step_uc_6_pred M
  · simpa [fH0, stepV_fn, keepCond] using v_step_sound T13 T14 true 1 (fun _ => rfl) safeFinal (fun _ h => h) ht13 step_v_6_sorted_mass step_v_6_pred M

lemma foldl_pack_congr (B : ℕ) (f g : ℕ → ℕ) (l : List ℕ) (acc : ℕ)
    (h : ∀ k ∈ l, f k = g k) :
    l.foldl (fun a k => a * B + f k) acc = l.foldl (fun a k => a * B + g k) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (List.mem_cons_self ..)]
    exact ih (acc * B + g x) (fun k hk => h k (List.mem_cons_of_mem x hk))

theorem h3_main :
    ∃ f, okR f ∧
      csR.foldl (fun a k => a * 3155000000 + f 21 (KR k)) 0 = 34575013192525133110760998591855155419816662186879511903108868748509697088697948502284711800301988790098648093071771601322456301247396854936453979515091117231660160569368724149627300161522180516017671440767732000885829985390003642032617921689086477748038621710160493914761164873460891721043488994043481675875104126781308945537286684588215326858381878197899899522885004082494348504223459062835164188488166487744957518291509246891541863691414155719652931465546179438483114452303270547382302096355721853880434575407957612978203911537811188519176118605236333077709989929421541288235709266103859072883110975401903523331105036 ∧
      ∀ k ∈ csR, f 21 (KR k) < 3155000000 := by
  refine ⟨fH0, okR_fH0, ?_, ?_⟩
  · have hcongr : ∀ k ∈ csR, fH0 21 (KR k) = T14.get k := by
      intro k hk
      have hlt : k < 134217728 := (blt_iff k 134217728).mp (List.all_eq_true.mp csR_lt k hk)
      exact evalT_KR T14 hlt
    rw [foldl_pack_congr 3155000000 (fun k => fH0 21 (KR k)) T14.get csR 0 hcongr]
    exact csR_pack
  · intro k hk
    have hlt : k < 134217728 := (blt_iff k 134217728).mp (List.all_eq_true.mp csR_lt k hk)
    have hbd : T14.get k < 3155000000 := (blt_iff _ _).mp (List.all_eq_true.mp csR_bound k hk)
    change evalT T14 (KR k) < 3155000000
    rw [evalT_KR T14 hlt]
    exact hbd

end A179967H0Cert

theorem A179967H0Cert.h4_r1_h2_r1_h3 : OMA.R_oeis_a179967_R1_H4_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a179967_R1_H4_R1_H2_R1.H3
  exact A179967H0Cert.h3_main
