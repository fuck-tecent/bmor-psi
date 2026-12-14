import Conjectures.Oeis.A179967.HalfGraphBulk1

noncomputable section

namespace A179967HalfGraphBulk

open A179967Paths


/-- Separate helper: given `F'` on `insert v S` and the unique path `p ∈ F'.paths` containing `v`,
remove `v` from `p` to recover `(F, ch)` on `S`. -/
noncomputable def removeDeadOfPathWithSpec {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (v : V) (hv : v ∉ S) (hty : ty v = .dead)
    (hE_left : ∀ x ∈ S, E x v ↔ ty x = .u)
    (hE_right : ∀ x ∈ S, E v x ↔ ty x = .u)
    (F' : ValidForest E ty (insert v S))
    (p : List V) (hpF : p ∈ F'.paths) (hvp : v ∈ p) :
    { res : Σ F : ValidForest E ty S, VChoice F //
      let pre := (splitAtElem v p).1
      let suf := (splitAtElem v p).2
      (pre ≠ [] → suf ≠ [] →
        res.1.paths = insert pre (insert suf (F'.paths.erase p)) ∧
        vChoiceRaw res.2 = Sum.inr (Sum.inr (pre, suf))) ∧
      (pre ≠ [] → suf = [] →
        res.1.paths = insert pre (F'.paths.erase p) ∧
        vChoiceRaw res.2 = Sum.inl pre) ∧
      (pre = [] →
        res.1.paths = insert suf (F'.paths.erase p) ∧
        vChoiceRaw res.2 = Sum.inr (Sum.inl suf)) } := by
  classical
  set pre := (splitAtElem v p).1
  set suf := (splitAtElem v p).2
  have hsp : p = pre ++ v :: suf := splitAtElem_spec v p hvp
  have hv_pre : v ∉ pre := splitAtElem_not_mem_left v p
  have hv_suf : v ∉ suf := splitAtElem_not_mem_right v (F'.nodup p hpF) hvp
  have hnd_p := F'.nodup p hpF
  have hnd_app : pre.Nodup ∧ (v :: suf).Nodup ∧ ∀ a ∈ pre, ∀ b ∈ v :: suf, a ≠ b := by
    rw [hsp, List.nodup_append] at hnd_p; exact hnd_p
  have hch_p : pre.IsChain E ∧ suf.IsChain E ∧
      (∀ h : pre ≠ [], E (pre.getLast h) v) ∧ (∀ h : suf ≠ [], E v (suf.head h)) := by
    have h := F'.chain p hpF; rw [hsp, isChain_append_cons_iff] at h; exact h
  have hpre_S : ∀ x ∈ pre, x ∈ S := fun x hx =>
    (Finset.mem_insert.mp (F'.mem_S_of_mem_path hpF (by rw [hsp]; exact List.mem_append_left _ hx))).resolve_left
      (fun h => hv_pre (h ▸ hx))
  have hsuf_S : ∀ x ∈ suf, x ∈ S := fun x hx =>
    (Finset.mem_insert.mp (F'.mem_S_of_mem_path hpF
      (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)))).resolve_left
      (fun h => hv_suf (h ▸ hx))
  have hpre_not_mem : pre ≠ [] → pre ∉ F'.paths.erase p := by
    intro hne hm
    rcases List.exists_mem_of_ne_nil pre hne with ⟨x, hx⟩
    exact F'.disjoint pre (Finset.mem_of_mem_erase hm) p hpF (Finset.mem_erase.mp hm).1 hx
      (by rw [hsp]; exact List.mem_append_left _ hx)
  have hsuf_not_mem : suf ≠ [] → suf ∉ F'.paths.erase p := by
    intro hne hm
    rcases List.exists_mem_of_ne_nil suf hne with ⟨x, hx⟩
    exact F'.disjoint suf (Finset.mem_of_mem_erase hm) p hpF (Finset.mem_erase.mp hm).1 hx
      (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hpre_tail : ∀ hne : pre ≠ [], pathTailType ty pre = .u := fun hne => by
    rw [pathTailType_eq_getLast ty hne, ← hE_left _ (hpre_S _ (List.getLast_mem hne))]
    exact hch_p.2.2.1 hne
  have hsuf_head : ∀ hne : suf ≠ [], pathHeadType ty suf = .u := fun hne => by
    rw [pathHeadType_eq_head ty hne, ← hE_right _ (hsuf_S _ (List.head_mem hne))]
    exact hch_p.2.2.2 hne
  have herase_S : ∀ q ∈ F'.paths.erase p, ∀ x ∈ q, x ∈ S := by
    intro q hq x hx
    have hne_v : x ≠ v := by
      rintro rfl
      exact (Finset.mem_erase.mp hq).1 (F'.eq_of_mem_mem (Finset.mem_of_mem_erase hq) hpF hx hvp)
    exact (Finset.mem_insert.mp (F'.mem_S_of_mem_path (Finset.mem_of_mem_erase hq) hx)).resolve_left hne_v
  by_cases hpre : pre ≠ []
  · by_cases hsuf : suf ≠ []
    · -- Merge case
      have hdisj_ps : List.Disjoint pre suf := fun a ha1 ha2 =>
        hnd_app.2.2 a ha1 a (List.mem_cons_of_mem v ha2) rfl
      have hne_ps : pre ≠ suf := fun heq => by
        rcases List.exists_mem_of_ne_nil pre hpre with ⟨x, hx⟩
        exact hdisj_ps hx (heq ▸ hx)
      have hp_head : pathHeadType ty p = pathHeadType ty pre := by
        rw [hsp]; exact pathHeadType_append_of_ne_nil ty hpre
      have hp_tail : pathTailType ty p = pathTailType ty suf := by
        rw [hsp, pathTailType_append_of_ne_nil ty pre (List.cons_ne_nil v suf),
            pathTailType_cons_of_ne_nil ty v hsuf]
      have hpre_nm2 : pre ∉ insert suf (F'.paths.erase p) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hne_ps, hpre_not_mem hpre⟩
      let F : ValidForest E ty S :=
        { paths := insert pre (insert suf (F'.paths.erase p))
          nonempty := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hpre
            · rcases Finset.mem_insert.mp hq' with rfl | hq''
              · exact hsuf
              · exact F'.nonempty q (Finset.mem_of_mem_erase hq'')
          nodup := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hnd_app.1
            · rcases Finset.mem_insert.mp hq' with rfl | hq''
              · exact (List.nodup_cons.mp hnd_app.2.1).2
              · exact F'.nodup q (Finset.mem_of_mem_erase hq'')
          chain := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hch_p.1
            · rcases Finset.mem_insert.mp hq' with rfl | hq''
              · exact hch_p.2.1
              · exact F'.chain q (Finset.mem_of_mem_erase hq'')
          disjoint := by
            intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
            rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
              rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
            · exact hne rfl
            · rcases Finset.mem_insert.mp hq₂' with rfl | hq₂''
              · exact hdisj_ps hx₁ hx₂
              · exact F'.disjoint p hpF q₂ (Finset.mem_of_mem_erase hq₂'')
                  (Finset.mem_erase.mp hq₂'').1.symm
                  (by rw [hsp]; exact List.mem_append_left _ hx₁) hx₂
            · rcases Finset.mem_insert.mp hq₁' with rfl | hq₁''
              · exact hdisj_ps hx₂ hx₁
              · exact F'.disjoint q₁ (Finset.mem_of_mem_erase hq₁'') p hpF
                  (Finset.mem_erase.mp hq₁'').1 hx₁
                  (by rw [hsp]; exact List.mem_append_left _ hx₂)
            · rcases Finset.mem_insert.mp hq₁' with rfl | hq₁'' <;>
                rcases Finset.mem_insert.mp hq₂' with rfl | hq₂''
              · exact hne rfl
              · exact F'.disjoint p hpF q₂ (Finset.mem_of_mem_erase hq₂'')
                  (Finset.mem_erase.mp hq₂'').1.symm
                  (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx₁)) hx₂
              · exact F'.disjoint q₁ (Finset.mem_of_mem_erase hq₁'') p hpF
                  (Finset.mem_erase.mp hq₁'').1 hx₁
                  (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx₂))
              · exact F'.disjoint q₁ (Finset.mem_of_mem_erase hq₁'')
                  q₂ (Finset.mem_of_mem_erase hq₂'') hne hx₁ hx₂
          cover := by
            intro x
            constructor
            · rintro ⟨q, hq, hxq⟩
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · exact hpre_S x hxq
              · rcases Finset.mem_insert.mp hq' with rfl | hq''
                · exact hsuf_S x hxq
                · exact herase_S q hq'' x hxq
            · intro hxS
              have hne_v : x ≠ v := fun h => hv (h ▸ hxS)
              rcases (F'.cover x).mpr (Finset.mem_insert_of_mem hxS) with ⟨q, hqF, hxq⟩
              by_cases hqp : q = p
              · subst hqp
                rw [hsp] at hxq
                rcases List.mem_append.mp hxq with h1 | h2
                · exact ⟨pre, Finset.mem_insert_self _ _, h1⟩
                · rcases List.mem_cons.mp h2 with rfl | h2'
                  · exact absurd rfl hne_v
                  · exact ⟨suf, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h2'⟩
              · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hqp, hqF⟩)), hxq⟩
          no_dead_dead := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · rintro ⟨_, ht⟩; rw [hpre_tail hpre] at ht; cases ht
            · rcases Finset.mem_insert.mp hq' with rfl | hq''
              · rintro ⟨hh, _⟩; rw [hsuf_head hsuf] at hh; cases hh
              · exact F'.no_dead_dead q (Finset.mem_of_mem_erase hq'')
          dead_head_le_one := by
            have h1 := card_filter_insert_of_not_mem (insert suf (F'.paths.erase p)) pre hpre_nm2
              (fun q => pathHeadType ty q = .dead)
            have h2 := card_filter_insert_of_not_mem (F'.paths.erase p) suf (hsuf_not_mem hsuf)
              (fun q => pathHeadType ty q = .dead)
            have he := card_filter_erase_add F'.paths p hpF (fun q => pathHeadType ty q = .dead)
            rw [hsuf_head hsuf] at h2
            rw [hp_head] at he
            simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h2
            have hle := F'.dead_head_le_one
            omega
          dead_tail_le_one := by
            have h1 := card_filter_insert_of_not_mem (insert suf (F'.paths.erase p)) pre hpre_nm2
              (fun q => pathTailType ty q = .dead)
            have h2 := card_filter_insert_of_not_mem (F'.paths.erase p) suf (hsuf_not_mem hsuf)
              (fun q => pathTailType ty q = .dead)
            have he := card_filter_erase_add F'.paths p hpF (fun q => pathTailType ty q = .dead)
            rw [hpre_tail hpre] at h1
            rw [hp_tail] at he
            simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h1
            have hle := F'.dead_tail_le_one
            omega }
      have hch_mem : (pre, suf) ∈ mergeChoices F := by
        rw [mem_mergeChoices]
        refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          hne_ps, hpre_tail hpre, hsuf_head hsuf, ?_⟩
        rw [← hp_head, ← hp_tail]
        exact F'.no_dead_dead p hpF
      exact ⟨⟨F, Sum.inr (Sum.inr ⟨(pre, suf), hch_mem⟩)⟩, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ hs => absurd hs hsuf, fun hp => absurd hp hpre⟩⟩
    · -- Append case
      have hsuf_nil : suf = [] := Classical.not_not.mp hsuf
      have hp_eq : p = pre ++ [v] := by simpa [hsuf_nil] using hsp
      have hp_head : pathHeadType ty p = pathHeadType ty pre := by
        rw [hp_eq]; exact pathHeadType_append_of_ne_nil ty hpre
      have hp_tail : pathTailType ty p = .dead := by
        rw [hp_eq, pathTailType_append_of_ne_nil ty pre (List.cons_ne_nil v []),
            pathTailType_singleton, hty]
      have hpre_hd_nd : pathHeadType ty pre ≠ .dead := fun hh =>
        F'.no_dead_dead p hpF ⟨hp_head.trans hh, hp_tail⟩
      let F : ValidForest E ty S :=
        { paths := insert pre (F'.paths.erase p)
          nonempty := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hpre
            · exact F'.nonempty q (Finset.mem_of_mem_erase hq')
          nodup := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hnd_app.1
            · exact F'.nodup q (Finset.mem_of_mem_erase hq')
          chain := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hch_p.1
            · exact F'.chain q (Finset.mem_of_mem_erase hq')
          disjoint := by
            intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
            rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
              rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
            · exact hne rfl
            · exact F'.disjoint p hpF q₂ (Finset.mem_of_mem_erase hq₂')
                (Finset.mem_erase.mp hq₂').1.symm
                (by rw [hp_eq]; exact List.mem_append_left _ hx₁) hx₂
            · exact F'.disjoint q₁ (Finset.mem_of_mem_erase hq₁') p hpF
                (Finset.mem_erase.mp hq₁').1 hx₁
                (by rw [hp_eq]; exact List.mem_append_left _ hx₂)
            · exact F'.disjoint q₁ (Finset.mem_of_mem_erase hq₁')
                q₂ (Finset.mem_of_mem_erase hq₂') hne hx₁ hx₂
          cover := by
            intro x
            constructor
            · rintro ⟨q, hq, hxq⟩
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · exact hpre_S x hxq
              · exact herase_S q hq' x hxq
            · intro hxS
              have hne_v : x ≠ v := fun h => hv (h ▸ hxS)
              rcases (F'.cover x).mpr (Finset.mem_insert_of_mem hxS) with ⟨q, hqF, hxq⟩
              by_cases hqp : q = p
              · subst hqp
                rw [hp_eq] at hxq
                rcases List.mem_append.mp hxq with h1 | h2
                · exact ⟨pre, Finset.mem_insert_self _ _, h1⟩
                · exact absurd (List.mem_singleton.mp h2) hne_v
              · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqp, hqF⟩), hxq⟩
          no_dead_dead := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · rintro ⟨_, ht⟩; rw [hpre_tail hpre] at ht; cases ht
            · exact F'.no_dead_dead q (Finset.mem_of_mem_erase hq')
          dead_head_le_one := by
            have h := card_filter_replace_one F'.paths hpF (hpre_not_mem hpre)
              (fun q => pathHeadType ty q = .dead)
            rw [hp_head] at h
            have hle := F'.dead_head_le_one
            omega
          dead_tail_le_one := by
            have h := card_filter_replace_one F'.paths hpF (hpre_not_mem hpre)
              (fun q => pathTailType ty q = .dead)
            rw [hp_tail, hpre_tail hpre] at h
            simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h
            have hle := F'.dead_tail_le_one
            omega }
      have hdt0 : F.sig.ut + F.sig.vt = 0 := by
        rw [← F.dead_tail_eq_ut_add_vt]
        have h := card_filter_replace_one F'.paths hpF (hpre_not_mem hpre)
          (fun q => pathTailType ty q = .dead)
        rw [hp_tail, hpre_tail hpre] at h
        simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h
        have hle := F'.dead_tail_le_one
        change ((insert pre (F'.paths.erase p)).filter (fun q => pathTailType ty q = .dead)).card = 0
        omega
      have hch_mem : pre ∈ appendChoices F := by
        rw [mem_appendChoices]
        exact ⟨hdt0, Finset.mem_insert_self _ _, hpre_tail hpre, hpre_hd_nd⟩
      exact ⟨⟨F, Sum.inl ⟨pre, hch_mem⟩⟩, ⟨fun _ hs => absurd hs hsuf, fun _ _ => ⟨rfl, rfl⟩, fun hp => absurd hp hpre⟩⟩
  · -- Prepend case
    have hpre_nil : pre = [] := Classical.not_not.mp hpre
    have hsuf : suf ≠ [] := by
      intro hnil
      have hpv : p = [v] := by simpa [hpre_nil, hnil] using hsp
      exact F'.no_dead_dead p hpF ⟨by simp [hpv, hty], by simp [hpv, hty]⟩
    have hp_eq : p = v :: suf := by simpa [hpre_nil] using hsp
    have hp_head : pathHeadType ty p = .dead := by simp [hp_eq, hty]
    have hp_tail : pathTailType ty p = pathTailType ty suf := by
      rw [hp_eq]; exact pathTailType_cons_of_ne_nil ty v hsuf
    have hsuf_tl_nd : pathTailType ty suf ≠ .dead := fun ht =>
      F'.no_dead_dead p hpF ⟨hp_head, hp_tail.trans ht⟩
    let F : ValidForest E ty S :=
      { paths := insert suf (F'.paths.erase p)
        nonempty := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hsuf
          · exact F'.nonempty q (Finset.mem_of_mem_erase hq')
        nodup := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact (List.nodup_cons.mp hnd_app.2.1).2
          · exact F'.nodup q (Finset.mem_of_mem_erase hq')
        chain := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hch_p.2.1
          · exact F'.chain q (Finset.mem_of_mem_erase hq')
        disjoint := by
          intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
          rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
            rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
          · exact hne rfl
          · exact F'.disjoint p hpF q₂ (Finset.mem_of_mem_erase hq₂')
              (Finset.mem_erase.mp hq₂').1.symm
              (by rw [hp_eq]; exact List.mem_cons_of_mem v hx₁) hx₂
          · exact F'.disjoint q₁ (Finset.mem_of_mem_erase hq₁') p hpF
              (Finset.mem_erase.mp hq₁').1 hx₁
              (by rw [hp_eq]; exact List.mem_cons_of_mem v hx₂)
          · exact F'.disjoint q₁ (Finset.mem_of_mem_erase hq₁')
              q₂ (Finset.mem_of_mem_erase hq₂') hne hx₁ hx₂
        cover := by
          intro x
          constructor
          · rintro ⟨q, hq, hxq⟩
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hsuf_S x hxq
            · exact herase_S q hq' x hxq
          · intro hxS
            have hne_v : x ≠ v := fun h => hv (h ▸ hxS)
            rcases (F'.cover x).mpr (Finset.mem_insert_of_mem hxS) with ⟨q, hqF, hxq⟩
            by_cases hqp : q = p
            · subst hqp
              rw [hp_eq] at hxq
              rcases List.mem_cons.mp hxq with rfl | h2
              · exact absurd rfl hne_v
              · exact ⟨suf, Finset.mem_insert_self _ _, h2⟩
            · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqp, hqF⟩), hxq⟩
        no_dead_dead := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · rintro ⟨hh, _⟩; rw [hsuf_head hsuf] at hh; cases hh
          · exact F'.no_dead_dead q (Finset.mem_of_mem_erase hq')
        dead_head_le_one := by
          have h := card_filter_replace_one F'.paths hpF (hsuf_not_mem hsuf)
            (fun q => pathHeadType ty q = .dead)
          rw [hp_head, hsuf_head hsuf] at h
          simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h
          have hle := F'.dead_head_le_one
          omega
        dead_tail_le_one := by
          have h := card_filter_replace_one F'.paths hpF (hsuf_not_mem hsuf)
            (fun q => pathTailType ty q = .dead)
          rw [hp_tail] at h
          have hle := F'.dead_tail_le_one
          omega }
    have hdh0 : F.sig.su + F.sig.sv = 0 := by
      rw [← F.dead_head_eq_su_add_sv]
      have h := card_filter_replace_one F'.paths hpF (hsuf_not_mem hsuf)
        (fun q => pathHeadType ty q = .dead)
      rw [hp_head, hsuf_head hsuf] at h
      simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h
      have hle := F'.dead_head_le_one
      change ((insert suf (F'.paths.erase p)).filter (fun q => pathHeadType ty q = .dead)).card = 0
      omega
    have hch_mem : suf ∈ prependChoices F := by
      rw [mem_prependChoices]
      exact ⟨hdh0, Finset.mem_insert_self _ _, hsuf_head hsuf, hsuf_tl_nd⟩
    exact ⟨⟨F, Sum.inr (Sum.inl ⟨suf, hch_mem⟩)⟩, ⟨fun hp _ => absurd hp hpre, fun hp _ => absurd hp hpre, fun _ => ⟨rfl, rfl⟩⟩⟩

noncomputable def removeDeadOfPath {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (v : V) (hv : v ∉ S) (hty : ty v = .dead)
    (hE_left : ∀ x ∈ S, E x v ↔ ty x = .u)
    (hE_right : ∀ x ∈ S, E v x ↔ ty x = .u)
    (F' : ValidForest E ty (insert v S))
    (p : List V) (hpF : p ∈ F'.paths) (hvp : v ∈ p) :
    Σ F : ValidForest E ty S, VChoice F :=
  (removeDeadOfPathWithSpec v hv hty hE_left hE_right F' p hpF hvp).val

theorem removeDeadOfPath_spec {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (v : V) (hv : v ∉ S) (hty : ty v = .dead)
    (hE_left : ∀ x ∈ S, E x v ↔ ty x = .u)
    (hE_right : ∀ x ∈ S, E v x ↔ ty x = .u)
    (F' : ValidForest E ty (insert v S))
    (p : List V) (hpF : p ∈ F'.paths) (hvp : v ∈ p) :
    let res := removeDeadOfPath v hv hty hE_left hE_right F' p hpF hvp
    let pre := (splitAtElem v p).1
    let suf := (splitAtElem v p).2
    (pre ≠ [] → suf ≠ [] →
      res.1.paths = insert pre (insert suf (F'.paths.erase p)) ∧
      vChoiceRaw res.2 = Sum.inr (Sum.inr (pre, suf))) ∧
    (pre ≠ [] → suf = [] →
      res.1.paths = insert pre (F'.paths.erase p) ∧
      vChoiceRaw res.2 = Sum.inl pre) ∧
    (pre = [] →
      res.1.paths = insert suf (F'.paths.erase p) ∧
      vChoiceRaw res.2 = Sum.inr (Sum.inl suf)) :=
  (removeDeadOfPathWithSpec v hv hty hE_left hE_right F' p hpF hvp).property

noncomputable def removeDead {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (v : V) (hv : v ∉ S) (hty : ty v = .dead)
    (hE_left : ∀ x ∈ S, E x v ↔ ty x = .u)
    (hE_right : ∀ x ∈ S, E v x ↔ ty x = .u)
    (F' : ValidForest E ty (insert v S)) :
    Σ F : ValidForest E ty S, VChoice F :=
  let hex := (F'.cover v).mpr (Finset.mem_insert_self v S)
  removeDeadOfPath v hv hty hE_left hE_right F'
    (Classical.choose hex) (Classical.choose_spec hex).1 (Classical.choose_spec hex).2

theorem removeDead_eq_of_path {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (v : V) (hv : v ∉ S) (hty : ty v = .dead)
    (hE_left : ∀ x ∈ S, E x v ↔ ty x = .u)
    (hE_right : ∀ x ∈ S, E v x ↔ ty x = .u)
    (F' : ValidForest E ty (insert v S))
    (p : List V) (hpF : p ∈ F'.paths) (hvp : v ∈ p) :
    removeDead v hv hty hE_left hE_right F' =
      removeDeadOfPath v hv hty hE_left hE_right F' p hpF hvp := by
  unfold removeDead
  set hex := (F'.cover v).mpr (Finset.mem_insert_self v S)
  have hpeq : Classical.choose hex = p :=
    F'.eq_of_mem_mem (Classical.choose_spec hex).1 hpF (Classical.choose_spec hex).2 hvp
  cases hpeq
  rfl

/-- Bijection for inserting a `.dead`-vertex `v` whose `E`-neighbors in `S` are exactly `.u`. -/
noncomputable def insertDeadEquiv {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (v : V) (hv : v ∉ S) (hty : ty v = .dead)
    (hE_left : ∀ x ∈ S, E x v ↔ ty x = .u)
    (hE_right : ∀ x ∈ S, E v x ↔ ty x = .u) :
    (Σ F : ValidForest E ty S, VChoice F) ≃ ValidForest E ty (insert v S) where
  toFun := fun ⟨F, ch⟩ => insertDeadApply v hv hty hE_left hE_right F ch
  invFun := removeDead v hv hty hE_left hE_right
  left_inv := by
    rintro ⟨F, ch⟩
    have hv_not_in : ∀ p ∈ F.paths, v ∉ p := fun p hp hvp => hv (F.mem_S_of_mem_path hp hvp)
    rcases ch with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨⟨c1, c2⟩, hmem⟩
    · -- append
      let ⟨_, hcF, _, _⟩ := (mem_appendChoices F c).mp hc
      let F' := insertDeadApply v hv hty hE_left hE_right F (Sum.inl ⟨c, hc⟩)
      have hpF : c ++ [v] ∈ F'.paths := Finset.mem_insert_self _ _
      have hvp : v ∈ c ++ [v] := List.mem_append_right c (List.mem_singleton_self v)
      rw [removeDead_eq_of_path v hv hty hE_left hE_right F' (c ++ [v]) hpF hvp]
      have hsp := removeDeadOfPath_spec v hv hty hE_left hE_right F' (c ++ [v]) hpF hvp
      have hsplit : splitAtElem v (c ++ [v]) = (c, []) := splitAtElem_append v c [] (hv_not_in c hcF)
      have hres := hsp.2.1 (by rw [hsplit]; exact F.nonempty c hcF) (by rw [hsplit])
      rw [hsplit] at hres
      have hp_not_mem : c ++ [v] ∉ F.paths.erase c := fun hm =>
        hv_not_in (c ++ [v]) (Finset.mem_of_mem_erase hm) hvp
      refine sigma_vChoice_ext ?_ hres.2
      rw [hres.1]
      show insert c ((insert (c ++ [v]) (F.paths.erase c)).erase (c ++ [v])) = F.paths
      rw [Finset.erase_insert hp_not_mem, Finset.insert_erase hcF]
    · -- prepend
      let ⟨_, hcF, _, _⟩ := (mem_prependChoices F c).mp hc
      let F' := insertDeadApply v hv hty hE_left hE_right F (Sum.inr (Sum.inl ⟨c, hc⟩))
      have hpF : v :: c ∈ F'.paths := Finset.mem_insert_self _ _
      have hvp : v ∈ v :: c := List.mem_cons_self
      rw [removeDead_eq_of_path v hv hty hE_left hE_right F' (v :: c) hpF hvp]
      have hsp := removeDeadOfPath_spec v hv hty hE_left hE_right F' (v :: c) hpF hvp
      have hsplit : splitAtElem v (v :: c) = ([], c) := by simp [splitAtElem]
      have hres := hsp.2.2 (by rw [hsplit])
      rw [hsplit] at hres
      have hp_not_mem : v :: c ∉ F.paths.erase c := fun hm =>
        hv_not_in (v :: c) (Finset.mem_of_mem_erase hm) hvp
      refine sigma_vChoice_ext ?_ hres.2
      rw [hres.1]
      show insert c ((insert (v :: c) (F.paths.erase c)).erase (v :: c)) = F.paths
      rw [Finset.erase_insert hp_not_mem, Finset.insert_erase hcF]
    · -- merge
      let ⟨hc1F, hc2F, hne12, _, _, _⟩ := (mem_mergeChoices F c1 c2).mp hmem
      let F' := insertDeadApply v hv hty hE_left hE_right F (Sum.inr (Sum.inr ⟨(c1, c2), hmem⟩))
      have hpF : c1 ++ v :: c2 ∈ F'.paths := Finset.mem_insert_self _ _
      have hvp : v ∈ c1 ++ v :: c2 := List.mem_append_right c1 List.mem_cons_self
      rw [removeDead_eq_of_path v hv hty hE_left hE_right F' (c1 ++ v :: c2) hpF hvp]
      have hsp := removeDeadOfPath_spec v hv hty hE_left hE_right F' (c1 ++ v :: c2) hpF hvp
      have hsplit : splitAtElem v (c1 ++ v :: c2) = (c1, c2) :=
        splitAtElem_append v c1 c2 (hv_not_in c1 hc1F)
      have hres := hsp.1 (by rw [hsplit]; exact F.nonempty c1 hc1F) (by rw [hsplit]; exact F.nonempty c2 hc2F)
      rw [hsplit] at hres
      have hp_not_mem : c1 ++ v :: c2 ∉ (F.paths.erase c1).erase c2 := fun hm =>
        hv_not_in (c1 ++ v :: c2) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)) hvp
      have hc2_mem1 : c2 ∈ F.paths.erase c1 := Finset.mem_erase.mpr ⟨hne12.symm, hc2F⟩
      refine sigma_vChoice_ext ?_ hres.2
      rw [hres.1]
      show insert c1 (insert c2 ((insert (c1 ++ v :: c2) ((F.paths.erase c1).erase c2)).erase (c1 ++ v :: c2))) = F.paths
      rw [Finset.erase_insert hp_not_mem, Finset.insert_erase hc2_mem1, Finset.insert_erase hc1F]
  right_inv := by
    intro F'
    apply ValidForest.ext
    set hex := (F'.cover v).mpr (Finset.mem_insert_self v S)
    set p := Classical.choose hex
    have hpF : p ∈ F'.paths := (Classical.choose_spec hex).1
    have hvp : v ∈ p := (Classical.choose_spec hex).2
    set pre := (splitAtElem v p).1
    set suf := (splitAtElem v p).2
    have hsp : p = pre ++ v :: suf := splitAtElem_spec v p hvp
    have hpre_not_mem : pre ≠ [] → pre ∉ F'.paths.erase p := by
      intro hne hm
      rcases List.exists_mem_of_ne_nil pre hne with ⟨x, hx⟩
      exact F'.disjoint pre (Finset.mem_of_mem_erase hm) p hpF (Finset.mem_erase.mp hm).1 hx
        (by rw [hsp]; exact List.mem_append_left _ hx)
    have hsuf_not_mem : suf ≠ [] → suf ∉ F'.paths.erase p := by
      intro hne hm
      rcases List.exists_mem_of_ne_nil suf hne with ⟨x, hx⟩
      exact F'.disjoint suf (Finset.mem_of_mem_erase hm) p hpF (Finset.mem_erase.mp hm).1 hx
        (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hspec := removeDeadOfPath_spec v hv hty hE_left hE_right F' p hpF hvp
    change (insertDeadApply v hv hty hE_left hE_right
      (removeDeadOfPath v hv hty hE_left hE_right F' p hpF hvp).1
      (removeDeadOfPath v hv hty hE_left hE_right F' p hpF hvp).2).paths = F'.paths
    set res := removeDeadOfPath v hv hty hE_left hE_right F' p hpF hvp
    by_cases hpre : pre ≠ []
    · by_cases hsuf : suf ≠ []
      · have hr := hspec.1 hpre hsuf
        rcases hch : res.2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨⟨c1, c2⟩, hm⟩
        · simp [hch, vChoiceRaw] at hr
        · simp [hch, vChoiceRaw] at hr
        · simp only [hch, vChoiceRaw, Sum.inr.injEq, Prod.mk.injEq] at hr
          rcases hr with ⟨hpaths, hc1, hc2⟩
          have hnd_p := F'.nodup p hpF
          rw [hsp, List.nodup_append] at hnd_p
          have hne_ps : pre ≠ suf := fun heq => by
            rcases List.exists_mem_of_ne_nil pre hpre with ⟨x, hx⟩
            exact hnd_p.2.2 x hx x (List.mem_cons_of_mem v (heq ▸ hx)) rfl
          have hpre_nm2 : pre ∉ insert suf (F'.paths.erase p) := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hne_ps, hpre_not_mem hpre⟩
          change insert (c1 ++ v :: c2) ((res.1.paths.erase c1).erase c2) = F'.paths
          rw [hc1, hc2, hpaths, Finset.erase_insert hpre_nm2, Finset.erase_insert (hsuf_not_mem hsuf),
              ← hsp, Finset.insert_erase hpF]
      · have hsuf_nil : suf = [] := Classical.not_not.mp hsuf
        have hr := hspec.2.1 hpre hsuf_nil
        rcases hch : res.2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨⟨c1, c2⟩, hm⟩
        · simp only [hch, vChoiceRaw, Sum.inl.injEq] at hr
          rcases hr with ⟨hpaths, hc_eq⟩
          have hp_eq : p = pre ++ [v] := by simpa [hsuf_nil] using hsp
          change insert (c ++ [v]) (res.1.paths.erase c) = F'.paths
          rw [hc_eq, hpaths, Finset.erase_insert (hpre_not_mem hpre), ← hp_eq, Finset.insert_erase hpF]
        · simp [hch, vChoiceRaw] at hr
        · simp [hch, vChoiceRaw] at hr
    · have hpre_nil : pre = [] := Classical.not_not.mp hpre
      have hsuf_ne : suf ≠ [] := fun hnil => by
        have hpv : p = [v] := by simpa [hpre_nil, hnil] using hsp
        exact F'.no_dead_dead p hpF ⟨by simp [hpv, hty], by simp [hpv, hty]⟩
      have hr := hspec.2.2 hpre_nil
      rcases hch : res.2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨⟨c1, c2⟩, hm⟩
      · simp [hch, vChoiceRaw] at hr
      · simp only [hch, vChoiceRaw, Sum.inr.injEq, Sum.inl.injEq] at hr
        rcases hr with ⟨hpaths, hc_eq⟩
        have hp_eq : p = v :: suf := by simpa [hpre_nil] using hsp
        change insert (v :: c) (res.1.paths.erase c) = F'.paths
        rw [hc_eq, hpaths, Finset.erase_insert (hsuf_not_mem hsuf_ne), ← hp_eq, Finset.insert_erase hpF]
      · simp [hch, vChoiceRaw] at hr

/-! ### Exact `vStepCoeff`, `bulkStepCoeff`, and `bulkStep` -/

noncomputable def vStepCoeff (s s' : State8) : ℕ :=
  (if s.ut + s.vt = 0 ∧ s.uu > 0 ∧
      s' = ⟨s.uu - 1, s.uv, s.vu, s.vv, s.su, 1, s.sv, 0⟩ then s.uu else 0) +
  (if s.ut + s.vt = 0 ∧ s.vu > 0 ∧
      s' = ⟨s.uu, s.uv, s.vu - 1, s.vv, s.su, 0, s.sv, 1⟩ then s.vu else 0) +
  (if s.su + s.sv = 0 ∧ s.uu > 0 ∧
      s' = ⟨s.uu - 1, s.uv, s.vu, s.vv, 1, s.ut, 0, s.vt⟩ then s.uu else 0) +
  (if s.su + s.sv = 0 ∧ s.uv > 0 ∧
      s' = ⟨s.uu, s.uv - 1, s.vu, s.vv, 0, s.ut, 1, s.vt⟩ then s.uv else 0) +
  (if s.uu > 0 ∧
      s' = ⟨s.uu - 1, s.uv, s.vu, s.vv, s.su, s.ut, s.sv, s.vt⟩
      then s.uu * ((s.uu - 1) + s.uv + s.ut + s.vu + s.su) else 0) +
  (if s.vu > 0 ∧ s.uv > 0 ∧
      s' = ⟨s.uu, s.uv - 1, s.vu - 1, s.vv + 1, s.su, s.ut, s.sv, s.vt⟩
      then s.vu * s.uv else 0) +
  (if s.vu > 0 ∧ s.ut = 1 ∧ s.vt = 0 ∧
      s' = ⟨s.uu, s.uv, s.vu - 1, s.vv, s.su, 0, s.sv, 1⟩ then s.vu else 0) +
  (if s.su = 1 ∧ s.sv = 0 ∧ s.uv > 0 ∧
      s' = ⟨s.uu, s.uv - 1, s.vu, s.vv, 0, s.ut, 1, s.vt⟩ then s.uv else 0)

noncomputable def bulkStepCoeff (s s' : State8) : ℕ :=
  vStepCoeff (addU s) s'

noncomputable def bulkStep (vec : State8 → ℕ) (s' : State8) : ℕ :=
  (if s'.ut = 1 ∧ s'.vt = 0 then
      vec ⟨s'.uu, s'.uv, s'.vu, s'.vv, s'.su, 0, s'.sv, 0⟩ * (s'.uu + 1) else 0) +
  (if 1 ≤ s'.uu ∧ s'.ut = 0 ∧ s'.vt = 1 then
      vec ⟨s'.uu - 1, s'.uv, s'.vu + 1, s'.vv, s'.su, 0, s'.sv, 0⟩ * (s'.vu + 1) else 0) +
  (if s'.su = 1 ∧ s'.sv = 0 then
      vec ⟨s'.uu, s'.uv, s'.vu, s'.vv, 0, s'.ut, 0, s'.vt⟩ * (s'.uu + 1) else 0) +
  (if 1 ≤ s'.uu ∧ s'.su = 0 ∧ s'.sv = 1 then
      vec ⟨s'.uu - 1, s'.uv + 1, s'.vu, s'.vv, 0, s'.ut, 0, s'.vt⟩ * (s'.uv + 1) else 0) +
  vec s' * ((s'.uu + 1) * (s'.uu + s'.uv + s'.ut + s'.vu + s'.su)) +
  (if 1 ≤ s'.uu ∧ 1 ≤ s'.vv then
      vec ⟨s'.uu - 1, s'.uv + 1, s'.vu + 1, s'.vv - 1, s'.su, s'.ut, s'.sv, s'.vt⟩ *
        ((s'.vu + 1) * (s'.uv + 1)) else 0) +
  (if 1 ≤ s'.uu ∧ s'.ut = 0 ∧ s'.vt = 1 then
      vec ⟨s'.uu - 1, s'.uv, s'.vu + 1, s'.vv, s'.su, 1, s'.sv, 0⟩ * (s'.vu + 1) else 0) +
  (if 1 ≤ s'.uu ∧ s'.su = 0 ∧ s'.sv = 1 then
      vec ⟨s'.uu - 1, s'.uv + 1, s'.vu, s'.vv, 1, s'.ut, 0, s'.vt⟩ * (s'.uv + 1) else 0)

noncomputable def bulkPredecessors (s' : State8) : Finset State8 :=
  { ⟨s'.uu, s'.uv, s'.vu, s'.vv, s'.su, 0, s'.sv, 0⟩,
    ⟨s'.uu - 1, s'.uv, s'.vu + 1, s'.vv, s'.su, 0, s'.sv, 0⟩,
    ⟨s'.uu, s'.uv, s'.vu, s'.vv, 0, s'.ut, 0, s'.vt⟩,
    ⟨s'.uu - 1, s'.uv + 1, s'.vu, s'.vv, 0, s'.ut, 0, s'.vt⟩,
    s',
    ⟨s'.uu - 1, s'.uv + 1, s'.vu + 1, s'.vv - 1, s'.su, s'.ut, s'.sv, s'.vt⟩,
    ⟨s'.uu - 1, s'.uv, s'.vu + 1, s'.vv, s'.su, 1, s'.sv, 0⟩,
    ⟨s'.uu - 1, s'.uv + 1, s'.vu, s'.vv, 1, s'.ut, 0, s'.vt⟩ }

theorem ite_eq_ite_of_iff {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℕ}
    (hiff : P ↔ Q) (hval : P → a = b) :
    (if P then a else 0) = (if Q then b else 0) := by
  by_cases hP : P
  · have hQ : Q := hiff.mp hP
    simp only [hP, hQ, ↓reduceIte, hval hP]
  · have hQ : ¬ Q := fun hq => hP (hiff.mpr hq)
    simp only [hP, hQ, ↓reduceIte]

theorem bulkStep_eq_sum_of_subset (vec : State8 → ℕ) (s' : State8)
    (T : Finset State8) (hT : bulkPredecessors s' ⊆ T) :
    bulkStep vec s' = ∑ s ∈ T, vec s * bulkStepCoeff s s' := by
  have hsingle : ∀ (P : Prop) [Decidable P] (p0 : State8) (w : ℕ)
      (f : State8 → ℕ),
      p0 ∈ T →
      (∀ s, f s = if P ∧ s = p0 then w else 0) →
      (∑ s ∈ T, vec s * f s) = if P then vec p0 * w else 0 := by
    intro P _ p0 w f hp0 hf
    by_cases hP : P
    · simp only [hP, ↓reduceIte]
      rw [Finset.sum_eq_single p0]
      · simp [hf, hP]
      · intro s _ hne; simp [hf, hne]
      · intro hnot; exact absurd hp0 hnot
    · simp only [hP, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [hf, hP]
  rcases s' with ⟨uu', uv', vu', vv', su', ut', sv', vt'⟩
  have hmem : ∀ x ∈ bulkPredecessors ⟨uu', uv', vu', vv', su', ut', sv', vt'⟩, x ∈ T :=
    fun x hx => hT hx
  unfold bulkStepCoeff vStepCoeff addU
  simp only [Nat.add_sub_cancel, Nat.succ_pos', true_and, mul_add, Finset.sum_add_distrib]
  unfold bulkStep
  simp only
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  · -- Term 1
    symm
    refine hsingle (ut' = 1 ∧ vt' = 0) ⟨uu', uv', vu', vv', su', 0, sv', 0⟩ (uu' + 1) _
      (hmem _ (by simp [bulkPredecessors])) fun s => ?_
    rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
    dsimp only
    refine ite_eq_ite_of_iff ?_ (fun ⟨_, heq⟩ => by cases heq; rfl)
    constructor
    · rintro ⟨h0, heq⟩; cases heq
      exact ⟨⟨rfl, rfl⟩, by congr 1 <;> omega⟩
    · rintro ⟨⟨rfl, rfl⟩, heq⟩; cases heq; exact ⟨rfl, rfl⟩
  · -- Term 2
    symm
    refine hsingle (1 ≤ uu' ∧ ut' = 0 ∧ vt' = 1) ⟨uu' - 1, uv', vu' + 1, vv', su', 0, sv', 0⟩ (vu' + 1) _
      (hmem _ (by simp [bulkPredecessors])) fun s => ?_
    rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
    dsimp only
    refine ite_eq_ite_of_iff ?_ (fun ⟨_, hvu, heq⟩ => by cases heq; omega)
    constructor
    · rintro ⟨h0, hvu, heq⟩; cases heq
      exact ⟨⟨by omega, rfl, rfl⟩, by congr 1 <;> omega⟩
    · rintro ⟨⟨huu, rfl, rfl⟩, heq⟩; cases heq
      exact ⟨rfl, by omega, by congr 1; omega⟩
  · -- Term 3
    symm
    refine hsingle (su' = 1 ∧ sv' = 0) ⟨uu', uv', vu', vv', 0, ut', 0, vt'⟩ (uu' + 1) _
      (hmem _ (by simp [bulkPredecessors])) fun s => ?_
    rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
    dsimp only
    refine ite_eq_ite_of_iff ?_ (fun ⟨_, heq⟩ => by cases heq; rfl)
    constructor
    · rintro ⟨h0, heq⟩; cases heq
      exact ⟨⟨rfl, rfl⟩, by congr 1 <;> omega⟩
    · rintro ⟨⟨rfl, rfl⟩, heq⟩; cases heq; exact ⟨rfl, rfl⟩
  · -- Term 4
    symm
    refine hsingle (1 ≤ uu' ∧ su' = 0 ∧ sv' = 1) ⟨uu' - 1, uv' + 1, vu', vv', 0, ut', 0, vt'⟩ (uv' + 1) _
      (hmem _ (by simp [bulkPredecessors])) fun s => ?_
    rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
    dsimp only
    refine ite_eq_ite_of_iff ?_ (fun ⟨_, huv, heq⟩ => by cases heq; omega)
    constructor
    · rintro ⟨h0, huv, heq⟩; cases heq
      exact ⟨⟨by omega, rfl, rfl⟩, by congr 1 <;> omega⟩
    · rintro ⟨⟨huu, rfl, rfl⟩, heq⟩; cases heq
      exact ⟨rfl, by omega, by congr 1; omega⟩
  · -- Term 5 (diagonal)
    have h5 := hsingle True ⟨uu', uv', vu', vv', su', ut', sv', vt'⟩
      ((uu' + 1) * (uu' + uv' + ut' + vu' + su'))
      (fun x => if State8.mk uu' uv' vu' vv' su' ut' sv' vt' = ⟨x.uu, x.uv, x.vu, x.vv, x.su, x.ut, x.sv, x.vt⟩
        then (x.uu + 1) * x.uu + (x.uu + 1) * x.uv + (x.uu + 1) * x.ut + (x.uu + 1) * x.vu + (x.uu + 1) * x.su else 0)
      (hmem _ (by simp [bulkPredecessors])) fun s => by
        rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
        dsimp only
        refine ite_eq_ite_of_iff ?_ (fun heq => by cases heq; ring)
        exact ⟨fun h => ⟨trivial, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    simp only [↓reduceIte] at h5
    exact h5.symm
  · -- Term 6
    symm
    refine hsingle (1 ≤ uu' ∧ 1 ≤ vv') ⟨uu' - 1, uv' + 1, vu' + 1, vv' - 1, su', ut', sv', vt'⟩
      ((vu' + 1) * (uv' + 1)) _
      (hmem _ (by simp [bulkPredecessors])) fun s => ?_
    rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
    dsimp only
    refine ite_eq_ite_of_iff ?_ (fun ⟨hvu, huv, heq⟩ => by cases heq; congr 1 <;> omega)
    constructor
    · rintro ⟨hvu, huv, heq⟩; cases heq
      exact ⟨⟨by omega, by omega⟩, by congr 1 <;> omega⟩
    · rintro ⟨⟨huu, hvv⟩, heq⟩; cases heq
      exact ⟨by omega, by omega, by congr 1 <;> omega⟩
  · -- Term 7
    symm
    refine hsingle (1 ≤ uu' ∧ ut' = 0 ∧ vt' = 1) ⟨uu' - 1, uv', vu' + 1, vv', su', 1, sv', 0⟩ (vu' + 1) _
      (hmem _ (by simp [bulkPredecessors])) fun s => ?_
    rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
    dsimp only
    refine ite_eq_ite_of_iff ?_ (fun ⟨hvu, _, _, heq⟩ => by cases heq; omega)
    constructor
    · rintro ⟨hvu, hut, hvt, heq⟩; cases heq
      exact ⟨⟨by omega, rfl, rfl⟩, by congr 1; omega⟩
    · rintro ⟨⟨huu, rfl, rfl⟩, heq⟩; cases heq
      exact ⟨by omega, rfl, rfl, by congr 1; omega⟩
  · -- Term 8
    symm
    refine hsingle (1 ≤ uu' ∧ su' = 0 ∧ sv' = 1) ⟨uu' - 1, uv' + 1, vu', vv', 1, ut', 0, vt'⟩ (uv' + 1) _
      (hmem _ (by simp [bulkPredecessors])) fun s => ?_
    rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
    dsimp only
    refine ite_eq_ite_of_iff ?_ (fun ⟨_, _, huv, heq⟩ => by cases heq; omega)
    constructor
    · rintro ⟨hsu, hsv, huv, heq⟩; cases heq
      exact ⟨⟨by omega, rfl, rfl⟩, by congr 1; omega⟩
    · rintro ⟨⟨huu, rfl, rfl⟩, heq⟩; cases heq
      exact ⟨rfl, rfl, by omega, by congr 1; omega⟩

theorem bulkStepCoeff_ne_zero_imp_mem_predecessors {s s' : State8}
    (h : bulkStepCoeff s s' ≠ 0) : s ∈ bulkPredecessors s' := by
  by_contra hnot
  have h1 := bulkStep_eq_sum_of_subset (fun x => if x = s then 1 else 0) s'
    (bulkPredecessors s') (Finset.Subset.refl _)
  have h2 := bulkStep_eq_sum_of_subset (fun x => if x = s then 1 else 0) s'
    (insert s (bulkPredecessors s')) (Finset.subset_insert s _)
  rw [Finset.sum_insert hnot] at h2
  have hzero : (∑ x ∈ bulkPredecessors s', (if x = s then 1 else 0) * bulkStepCoeff x s') = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x ≠ s := fun heq => hnot (heq ▸ hx)
    simp [hne]
  rw [hzero] at h1 h2
  simp only [↓reduceIte, one_mul, Nat.add_zero] at h2
  exact h (h2.symm.trans h1)

theorem bulkStep_eq_finsum (vec : State8 → ℕ) (s' : State8) :
    bulkStep vec s' = ∑ᶠ s : State8, vec s * bulkStepCoeff s s' := by
  rw [bulkStep_eq_sum_of_subset vec s' (bulkPredecessors s') (Finset.Subset.refl _)]
  symm
  refine finsum_eq_sum_of_support_subset _ (s := bulkPredecessors s') ?_
  intro s hs
  rw [Function.mem_support] at hs
  exact bulkStepCoeff_ne_zero_imp_mem_predecessors (fun h0 => hs (by simp [h0]))

theorem nat_add_ne_zero_or {a b : ℕ} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a = 0
  · right; omega
  · left; exact ha

theorem ite_ne_zero_cond {P : Prop} [Decidable P] {a : ℕ}
    (h : (if P then a else 0) ≠ 0) : P := by
  by_contra hP
  simp only [hP, ↓reduceIte] at h
  exact h rfl

theorem bulkStepCoeff_preserves_bounded {s s' : State8}
    (hb : BoundedState s) (h : bulkStepCoeff s s' ≠ 0) : BoundedState s' := by
  rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
  rcases s' with ⟨uu', uv', vu', vv', su', ut', sv', vt'⟩
  rcases hb with ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [bulkStepCoeff, vStepCoeff, addU, Nat.add_sub_cancel, Nat.succ_pos', true_and] at h
  unfold BoundedState
  dsimp only
  rcases nat_add_ne_zero_or h with h | h8
  · rcases nat_add_ne_zero_or h with h | h7
    · rcases nat_add_ne_zero_or h with h | h6
      · rcases nat_add_ne_zero_or h with h | h5
        · rcases nat_add_ne_zero_or h with h | h4'
          · rcases nat_add_ne_zero_or h with h | h3'
            · rcases nat_add_ne_zero_or h with h1' | h2'
              · rcases ite_ne_zero_cond h1' with ⟨_, heq⟩; cases heq; exact ⟨by omega, by omega, by omega, by omega⟩
              · rcases ite_ne_zero_cond h2' with ⟨_, _, heq⟩; cases heq; exact ⟨by omega, by omega, by omega, by omega⟩
            · rcases ite_ne_zero_cond h3' with ⟨_, heq⟩; cases heq; exact ⟨by omega, by omega, by omega, by omega⟩
          · rcases ite_ne_zero_cond h4' with ⟨_, _, heq⟩; cases heq; exact ⟨by omega, by omega, by omega, by omega⟩
        · have heq := ite_ne_zero_cond h5; cases heq; exact ⟨by omega, by omega, by omega, by omega⟩
      · rcases ite_ne_zero_cond h6 with ⟨_, _, heq⟩; cases heq; exact ⟨by omega, by omega, by omega, by omega⟩
    · rcases ite_ne_zero_cond h7 with ⟨_, _, _, heq⟩; cases heq; exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases ite_ne_zero_cond h8 with ⟨_, _, _, heq⟩; cases heq; exact ⟨by omega, by omega, by omega, by omega⟩

theorem bulkStep_eq_zero_of_not_bounded {vec : State8 → ℕ}
    (hvec : ∀ s, ¬ BoundedState s → vec s = 0) {s' : State8} (hs' : ¬ BoundedState s') :
    bulkStep vec s' = 0 := by
  rw [bulkStep_eq_sum_of_subset vec s' (bulkPredecessors s') (Finset.Subset.refl _)]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h0 : bulkStepCoeff s s' = 0
  · simp [h0]
  · have hnb : ¬ BoundedState s := fun hb => hs' (bulkStepCoeff_preserves_bounded hb h0)
    simp [hvec s hnb]

theorem bulkStep_iter_eq_zero_of_not_bounded (k : ℕ) {s : State8} (hs : ¬ BoundedState s) :
    ((bulkStep^[k]) countH0) s = 0 := by
  induction k generalizing s with
  | zero => exact countH0_eq_zero_of_not_bounded hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bulkStep_eq_zero_of_not_bounded (fun x hx => ih hx) hs

theorem bulkStep_eq_sum_stateBox {vec : State8 → ℕ}
    (hvec : ∀ s, ¬ BoundedState s → vec s = 0) (s' : State8) :
    bulkStep vec s' = ∑ s ∈ stateBox, vec s * bulkStepCoeff s s' := by
  rw [bulkStep_eq_sum_of_subset vec s' (stateBox ∪ bulkPredecessors s') Finset.subset_union_right]
  symm
  refine Finset.sum_subset Finset.subset_union_left ?_
  intro s _ hs
  have hnb : ¬ BoundedState s := fun hb => hs hb.mem_stateBox
  simp [hvec s hnb]

/-! ### Counting `VChoice` Signatures (`card_vChoice_with_sig`) -/

theorem card_filter_eq_const {α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β]
    (A : Finset α) (f : α → β) (target b : β) (hf : ∀ x ∈ A, f x = target) :
    (A.filter (fun x => f x = b)).card = if target = b then A.card else 0 := by
  by_cases h : target = b
  · simp only [h, ↓reduceIte]
    congr 1
    rw [Finset.filter_true_of_mem]
    intro x hx; rw [hf x hx, h]
  · simp only [h, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hf x hx]
    exact h

theorem card_subtype_mem_eq_filter {α : Type*} [DecidableEq α] (A : Finset α)
    (P : α → Prop) [DecidablePred P] :
    Fintype.card { x : { y // y ∈ A } // P x.val } = (A.filter P).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨x, hx⟩, hP⟩ => ⟨x, Finset.mem_filter.mpr ⟨hx, hP⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, (Finset.mem_filter.mp hx).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

theorem sig_replace_one_of_types {V : Type*} [DecidableEq V]
    {ty : V → EndType} (paths : Finset (List V)) {c p : List V}
    (hc : c ∈ paths) (hp : p ∉ paths.erase c)
    {a b a' b' : EndType}
    (hca : pathHeadType ty c = a) (hcb : pathTailType ty c = b)
    (hpa : pathHeadType ty p = a') (hpb : pathTailType ty p = b')
    (x y : EndType) :
    (pathsOfType ty (insert p (paths.erase c)) x y).card +
        (if a = x ∧ b = y then 1 else 0) =
      (pathsOfType ty paths x y).card +
        (if a' = x ∧ b' = y then 1 else 0) := by
  have h := card_filter_replace_one paths hc hp
    (fun q => pathHeadType ty q = x ∧ pathTailType ty q = y)
  simpa [pathsOfType, hca, hcb, hpa, hpb] using h

theorem sig_replace_two_of_types {V : Type*} [DecidableEq V]
    {ty : V → EndType} (paths : Finset (List V)) {c1 c2 p : List V}
    (hc1 : c1 ∈ paths) (hc2 : c2 ∈ paths) (hne : c1 ≠ c2)
    (hp : p ∉ (paths.erase c1).erase c2)
    {a1 b1 a2 b2 a' b' : EndType}
    (h1a : pathHeadType ty c1 = a1) (h1b : pathTailType ty c1 = b1)
    (h2a : pathHeadType ty c2 = a2) (h2b : pathTailType ty c2 = b2)
    (hpa : pathHeadType ty p = a') (hpb : pathTailType ty p = b')
    (x y : EndType) :
    (pathsOfType ty (insert p ((paths.erase c1).erase c2)) x y).card +
        (if a1 = x ∧ b1 = y then 1 else 0) +
        (if a2 = x ∧ b2 = y then 1 else 0) =
      (pathsOfType ty paths x y).card +
        (if a' = x ∧ b' = y then 1 else 0) := by
  have h := card_filter_replace_two paths hc1 hc2 hne hp
    (fun q => pathHeadType ty q = x ∧ pathTailType ty q = y)
  simpa [pathsOfType, h1a, h1b, h2a, h2b, hpa, hpb] using h

theorem card_vChoice_with_sig {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (v : V) (hv : v ∉ S) (hty : ty v = .dead)
    (hE_left : ∀ x ∈ S, E x v ↔ ty x = .u)
    (hE_right : ∀ x ∈ S, E v x ↔ ty x = .u)
    (F : ValidForest E ty S) (s' : State8) :
    Fintype.card { ch : VChoice F // (insertDeadApply v hv hty hE_left hE_right F ch).sig = s' } =
      vStepCoeff F.sig s' := by
  classical
  have hv_not_in : ∀ p ∈ F.paths, v ∉ p := fun p hp hvp => hv (F.mem_S_of_mem_path hp hvp)
  -- Helper: sig of replace_one and replace_two on raw Finset.paths
  let sigA : List V → State8 := fun c => forestSig ty (insert (c ++ [v]) (F.paths.erase c))
  let sigP : List V → State8 := fun c => forestSig ty (insert (v :: c) (F.paths.erase c))
  let sigM : List V × List V → State8 := fun q =>
    forestSig ty (insert (q.1 ++ v :: q.2) ((F.paths.erase q.1).erase q.2))
  -- Split the card of the sum subtype into 3 Finset filter cardinalities
  have hsplit : Fintype.card { ch : VChoice F // (insertDeadApply v hv hty hE_left hE_right F ch).sig = s' } =
      ((appendChoices F).filter (fun c => sigA c = s')).card +
      ((prependChoices F).filter (fun c => sigP c = s')).card +
      ((mergeChoices F).filter (fun q => sigM q = s')).card := by
    let e1 : { ch : VChoice F // (insertDeadApply v hv hty hE_left hE_right F ch).sig = s' } ≃
        { c : { x // x ∈ appendChoices F } // sigA c.val = s' } ⊕
        ({ c : { x // x ∈ prependChoices F } // sigP c.val = s' } ⊕
         { q : { x // x ∈ mergeChoices F } // sigM q.val = s' }) :=
      { toFun := fun ⟨ch, hch⟩ => match ch with
          | Sum.inl c => Sum.inl ⟨c, hch⟩
          | Sum.inr (Sum.inl c) => Sum.inr (Sum.inl ⟨c, hch⟩)
          | Sum.inr (Sum.inr q) => Sum.inr (Sum.inr ⟨q, hch⟩)
        invFun := fun
          | Sum.inl ⟨c, hc⟩ => ⟨Sum.inl c, hc⟩
          | Sum.inr (Sum.inl ⟨c, hc⟩) => ⟨Sum.inr (Sum.inl c), hc⟩
          | Sum.inr (Sum.inr ⟨q, hq⟩) => ⟨Sum.inr (Sum.inr q), hq⟩
        left_inv := fun ⟨ch, _⟩ => by rcases ch with _ | _ | _ <;> rfl
        right_inv := fun x => by rcases x with _ | _ | _ <;> rfl }
    rw [Fintype.card_congr e1, Fintype.card_sum, Fintype.card_sum, ← Nat.add_assoc]
    have hA := card_subtype_mem_eq_filter (appendChoices F) (fun c => sigA c = s')
    have hP := card_subtype_mem_eq_filter (prependChoices F) (fun c => sigP c = s')
    have hM := card_subtype_mem_eq_filter (mergeChoices F) (fun q => sigM q = s')
    omega
  rw [hsplit]
  -- Abbreviations for the 8 path buckets
  let Puu := pathsOfType ty F.paths .u .u
  let Puv := pathsOfType ty F.paths .u .v
  let Pvu := pathsOfType ty F.paths .v .u
  let Pvv := pathsOfType ty F.paths .v .v
  let Psu := pathsOfType ty F.paths .dead .u
  let Put := pathsOfType ty F.paths .u .dead
  let Psv := pathsOfType ty F.paths .dead .v
  let Pvt := pathsOfType ty F.paths .v .dead
  have hdisj : ∀ a₁ b₁ a₂ b₂ : EndType, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
      Disjoint (pathsOfType ty F.paths a₁ b₁) (pathsOfType ty F.paths a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [pathsOfType, Finset.mem_filter] at h1 h2
    rcases hne with ha | hb
    · exact ha (h1.2.1.symm.trans h2.2.1)
    · exact hb (h1.2.2.symm.trans h2.2.2)
  have hsu_sv := F.su_add_sv_le_one
  have hut_vt := F.ut_add_vt_le_one
  -- 1. Evaluate `appendChoices` term
  have hApp : ((appendChoices F).filter (fun c => sigA c = s')).card =
      (if F.sig.ut + F.sig.vt = 0 ∧ F.sig.uu > 0 ∧
          s' = ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, F.sig.su, 1, F.sig.sv, 0⟩ then F.sig.uu else 0) +
      (if F.sig.ut + F.sig.vt = 0 ∧ F.sig.vu > 0 ∧
          s' = ⟨F.sig.uu, F.sig.uv, F.sig.vu - 1, F.sig.vv, F.sig.su, 0, F.sig.sv, 1⟩ then F.sig.vu else 0) := by
    unfold appendChoices
    by_cases hdt0 : F.sig.ut + F.sig.vt = 0
    · simp only [hdt0, ↓reduceIte, Finset.filter_union]
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (hdisj .u .u .v .u (Or.inl (by intro h; cases h))))]
      have h1 : (Puu.filter (fun c => sigA c = s')).card =
          if F.sig.uu > 0 ∧ s' = ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, F.sig.su, 1, F.sig.sv, 0⟩
          then F.sig.uu else 0 := by
        rw [card_filter_eq_const Puu sigA
          ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, F.sig.su, 1, F.sig.sv, 0⟩ s']
        · change (if _ then F.sig.uu else 0) = _
          by_cases huu : F.sig.uu > 0
          · simp only [huu, true_and, eq_comm]
          · have h0 : F.sig.uu = 0 := by omega
            simp [h0]
        · intro c hc
          simp only [Puu, pathsOfType, Finset.mem_filter] at hc
          rcases hc with ⟨hcF, hh, ht⟩
          have hp_nm : c ++ [v] ∉ F.paths.erase c := fun hm =>
            hv_not_in _ (Finset.mem_of_mem_erase hm) (List.mem_append_right c (List.mem_singleton_self v))
          have hpa : pathHeadType ty (c ++ [v]) = .u :=
            (pathHeadType_append_of_ne_nil ty (F.nonempty c hcF)).trans hh
          have hpb : pathTailType ty (c ++ [v]) = .dead := by
            simpa [hty] using pathTailType_append_of_ne_nil ty c (List.cons_ne_nil v [])
          have hpos : 1 ≤ F.sig.uu := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hh, ht⟩⟩
          have hupd := sig_replace_one_of_types F.paths hcF hp_nm hh ht hpa hpb
          apply State8.ext <;> dsimp only [sigA, ValidForest.sig, forestSig] at hdt0 hpos ⊢
          · have := hupd .u .u; simp only [and_self, reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .u .v; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .v .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .v .v; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .dead .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .u .dead; simp only [reduceCtorEq, and_false, and_self, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .dead .v; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .v .dead; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
      have h2 : (Pvu.filter (fun c => sigA c = s')).card =
          if F.sig.vu > 0 ∧ s' = ⟨F.sig.uu, F.sig.uv, F.sig.vu - 1, F.sig.vv, F.sig.su, 0, F.sig.sv, 1⟩
          then F.sig.vu else 0 := by
        rw [card_filter_eq_const Pvu sigA
          ⟨F.sig.uu, F.sig.uv, F.sig.vu - 1, F.sig.vv, F.sig.su, 0, F.sig.sv, 1⟩ s']
        · change (if _ then F.sig.vu else 0) = _
          by_cases hvu : F.sig.vu > 0
          · simp only [hvu, true_and, eq_comm]
          · have h0 : F.sig.vu = 0 := by omega
            simp [h0]
        · intro c hc
          simp only [Pvu, pathsOfType, Finset.mem_filter] at hc
          rcases hc with ⟨hcF, hh, ht⟩
          have hp_nm : c ++ [v] ∉ F.paths.erase c := fun hm =>
            hv_not_in _ (Finset.mem_of_mem_erase hm) (List.mem_append_right c (List.mem_singleton_self v))
          have hpa : pathHeadType ty (c ++ [v]) = .v :=
            (pathHeadType_append_of_ne_nil ty (F.nonempty c hcF)).trans hh
          have hpb : pathTailType ty (c ++ [v]) = .dead := by
            simpa [hty] using pathTailType_append_of_ne_nil ty c (List.cons_ne_nil v [])
          have hpos : 1 ≤ F.sig.vu := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hh, ht⟩⟩
          have hupd := sig_replace_one_of_types F.paths hcF hp_nm hh ht hpa hpb
          apply State8.ext <;> dsimp only [sigA, ValidForest.sig, forestSig] at hdt0 hpos ⊢
          · have := hupd .u .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .u .v; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .v .u; simp only [and_self, reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .v .v; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .dead .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .u .dead; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .dead .v; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .v .dead; simp only [reduceCtorEq, and_false, and_self, ↓reduceIte, Nat.add_zero] at this; omega
      simp only [true_and]
      exact congrArg₂ (· + ·) h1 h2
    · simp only [hdt0, false_and, ↓reduceIte, Finset.filter_empty, Finset.card_empty]
  -- 2. Evaluate `prependChoices` term
  have hPre : ((prependChoices F).filter (fun c => sigP c = s')).card =
      (if F.sig.su + F.sig.sv = 0 ∧ F.sig.uu > 0 ∧
          s' = ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, 1, F.sig.ut, 0, F.sig.vt⟩ then F.sig.uu else 0) +
      (if F.sig.su + F.sig.sv = 0 ∧ F.sig.uv > 0 ∧
          s' = ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu, F.sig.vv, 0, F.sig.ut, 1, F.sig.vt⟩ then F.sig.uv else 0) := by
    unfold prependChoices
    by_cases hdh0 : F.sig.su + F.sig.sv = 0
    · simp only [hdh0, ↓reduceIte, Finset.filter_union]
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (hdisj .u .u .u .v (Or.inr (by intro h; cases h))))]
      have h1 : (Puu.filter (fun c => sigP c = s')).card =
          if F.sig.uu > 0 ∧ s' = ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, 1, F.sig.ut, 0, F.sig.vt⟩
          then F.sig.uu else 0 := by
        rw [card_filter_eq_const Puu sigP
          ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, 1, F.sig.ut, 0, F.sig.vt⟩ s']
        · change (if _ then F.sig.uu else 0) = _
          by_cases huu : F.sig.uu > 0
          · simp only [huu, true_and, eq_comm]
          · have h0 : F.sig.uu = 0 := by omega
            simp [h0]
        · intro c hc
          simp only [Puu, pathsOfType, Finset.mem_filter] at hc
          rcases hc with ⟨hcF, hh, ht⟩
          have hp_nm : v :: c ∉ F.paths.erase c := fun hm =>
            hv_not_in _ (Finset.mem_of_mem_erase hm) List.mem_cons_self
          have hpa : pathHeadType ty (v :: c) = .dead := by simp [hty]
          have hpb : pathTailType ty (v :: c) = .u :=
            (pathTailType_cons_of_ne_nil ty v (F.nonempty c hcF)).trans ht
          have hpos : 1 ≤ F.sig.uu := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hh, ht⟩⟩
          have hupd := sig_replace_one_of_types F.paths hcF hp_nm hh ht hpa hpb
          apply State8.ext <;> dsimp only [sigP, ValidForest.sig, forestSig] at hdh0 hpos ⊢
          · have := hupd .u .u; simp only [and_self, reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .u .v; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .v .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .v .v; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .dead .u; simp only [reduceCtorEq, false_and, and_self, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .u .dead; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .dead .v; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .v .dead; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
      have h2 : (Puv.filter (fun c => sigP c = s')).card =
          if F.sig.uv > 0 ∧ s' = ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu, F.sig.vv, 0, F.sig.ut, 1, F.sig.vt⟩
          then F.sig.uv else 0 := by
        rw [card_filter_eq_const Puv sigP
          ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu, F.sig.vv, 0, F.sig.ut, 1, F.sig.vt⟩ s']
        · change (if _ then F.sig.uv else 0) = _
          by_cases huv : F.sig.uv > 0
          · simp only [huv, true_and, eq_comm]
          · have h0 : F.sig.uv = 0 := by omega
            simp [h0]
        · intro c hc
          simp only [Puv, pathsOfType, Finset.mem_filter] at hc
          rcases hc with ⟨hcF, hh, ht⟩
          have hp_nm : v :: c ∉ F.paths.erase c := fun hm =>
            hv_not_in _ (Finset.mem_of_mem_erase hm) List.mem_cons_self
          have hpa : pathHeadType ty (v :: c) = .dead := by simp [hty]
          have hpb : pathTailType ty (v :: c) = .v :=
            (pathTailType_cons_of_ne_nil ty v (F.nonempty c hcF)).trans ht
          have hpos : 1 ≤ F.sig.uv := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hh, ht⟩⟩
          have hupd := sig_replace_one_of_types F.paths hcF hp_nm hh ht hpa hpb
          apply State8.ext <;> dsimp only [sigP, ValidForest.sig, forestSig] at hdh0 hpos ⊢
          · have := hupd .u .u; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .u .v; simp only [and_self, reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .v .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .v .v; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .dead .u; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .u .dead; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
          · have := hupd .dead .v; simp only [reduceCtorEq, false_and, and_self, ↓reduceIte, Nat.add_zero] at this; omega
          · have := hupd .v .dead; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
      simp only [true_and]
      exact congrArg₂ (· + ·) h1 h2
    · simp only [hdh0, false_and, ↓reduceIte, Finset.filter_empty, Finset.card_empty]
  -- 3. Evaluate `mergeChoices` term (8 pairwise disjoint pieces)
  have hMrg : ((mergeChoices F).filter (fun q => sigM q = s')).card =
      (if F.sig.uu > 0 ∧
          s' = ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, F.sig.su, F.sig.ut, F.sig.sv, F.sig.vt⟩
          then F.sig.uu * ((F.sig.uu - 1) + F.sig.uv + F.sig.ut + F.sig.vu + F.sig.su) else 0) +
      (if F.sig.vu > 0 ∧ F.sig.uv > 0 ∧
          s' = ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu - 1, F.sig.vv + 1, F.sig.su, F.sig.ut, F.sig.sv, F.sig.vt⟩
          then F.sig.vu * F.sig.uv else 0) +
      (if F.sig.vu > 0 ∧ F.sig.ut = 1 ∧ F.sig.vt = 0 ∧
          s' = ⟨F.sig.uu, F.sig.uv, F.sig.vu - 1, F.sig.vv, F.sig.su, 0, F.sig.sv, 1⟩ then F.sig.vu else 0) +
      (if F.sig.su = 1 ∧ F.sig.sv = 0 ∧ F.sig.uv > 0 ∧
          s' = ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu, F.sig.vv, 0, F.sig.ut, 1, F.sig.vt⟩ then F.sig.uv else 0) := by
    let M1 := Puu.offDiag
    let M2 := Puu ×ˢ Puv
    let M3 := Puu ×ˢ Put
    let M4 := Pvu ×ˢ Puu
    let M5 := Psu ×ˢ Puu
    let M6 := Pvu ×ˢ Puv
    let M7 := Pvu ×ˢ Put
    let M8 := Psu ×ˢ Puv
    have hdisj_pair : ∀ (A₁ B₁ A₂ B₂ : Finset (List V)),
        (Disjoint A₁ A₂ ∨ Disjoint B₁ B₂) → Disjoint (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) := by
      intro A₁ B₁ A₂ B₂ h
      rw [Finset.disjoint_left]; intro q hq1 hq2
      simp only [Finset.mem_product] at hq1 hq2
      rcases h with hA | hB
      · exact Finset.disjoint_left.mp hA hq1.1 hq2.1
      · exact Finset.disjoint_left.mp hB hq1.2 hq2.2
    have hM1_sub : M1 ⊆ Puu ×ˢ Puu := fun q hq => by
      rcases Finset.mem_offDiag.mp hq with ⟨h1, h2, _⟩
      exact Finset.mem_product.mpr ⟨h1, h2⟩
    have hd_M1 : ∀ (A₂ B₂ : Finset (List V)),
        (Disjoint Puu A₂ ∨ Disjoint Puu B₂) → Disjoint M1 (A₂ ×ˢ B₂) := fun A₂ B₂ h =>
      Disjoint.mono_left hM1_sub (hdisj_pair Puu Puu A₂ B₂ h)
    -- Split the 8-way union of filters
    have hunion : ((mergeChoices F).filter (fun q => sigM q = s')).card =
        (M1.filter (fun q => sigM q = s')).card +
        (M2.filter (fun q => sigM q = s')).card +
        (M3.filter (fun q => sigM q = s')).card +
        (M4.filter (fun q => sigM q = s')).card +
        (M5.filter (fun q => sigM q = s')).card +
        (M6.filter (fun q => sigM q = s')).card +
        (M7.filter (fun q => sigM q = s')).card +
        (M8.filter (fun q => sigM q = s')).card := by
      change (((M1 ∪ M2 ∪ M3 ∪ M4 ∪ M5 ∪ M6 ∪ M7 ∪ M8).filter _).card) = _
      simp only [Finset.filter_union]
      repeat rw [Finset.card_union_of_disjoint]
      · exact Finset.disjoint_filter_filter (hd_M1 Puu Puv (Or.inr (hdisj .u .u .u .v (Or.inr (by intro h; cases h)))))
      · simp only [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter_filter (hd_M1 Puu Put (Or.inr (hdisj .u .u .u .dead (Or.inr (by intro h; cases h))))),
               Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inr (hdisj .u .v .u .dead (Or.inr (by intro h; cases h)))))⟩
      · simp only [Finset.disjoint_union_left]
        exact ⟨⟨Finset.disjoint_filter_filter (hd_M1 Pvu Puu (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h))))),
                Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h)))))⟩,
               Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h)))))⟩
      · simp only [Finset.disjoint_union_left]
        exact ⟨⟨⟨Finset.disjoint_filter_filter (hd_M1 Psu Puu (Or.inl (hdisj .u .u .dead .u (Or.inl (by intro h; cases h))))),
                 Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .dead .u (Or.inl (by intro h; cases h)))))⟩,
                Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .dead .u (Or.inl (by intro h; cases h)))))⟩,
               Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .v .u .dead .u (Or.inl (by intro h; cases h)))))⟩
      · simp only [Finset.disjoint_union_left]
        exact ⟨⟨⟨⟨Finset.disjoint_filter_filter (hd_M1 Pvu Puv (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h))))),
                  Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h)))))⟩,
                 Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h)))))⟩,
                Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inr (hdisj .u .u .u .v (Or.inr (by intro h; cases h)))))⟩,
               Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .dead .u .v .u (Or.inl (by intro h; cases h)))))⟩
      · simp only [Finset.disjoint_union_left]
        exact ⟨⟨⟨⟨⟨Finset.disjoint_filter_filter (hd_M1 Pvu Put (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h))))),
                   Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h)))))⟩,
                  Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .v .u (Or.inl (by intro h; cases h)))))⟩,
                 Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inr (hdisj .u .u .u .dead (Or.inr (by intro h; cases h)))))⟩,
                Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .dead .u .v .u (Or.inl (by intro h; cases h)))))⟩,
               Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inr (hdisj .u .v .u .dead (Or.inr (by intro h; cases h)))))⟩
      · simp only [Finset.disjoint_union_left]
        exact ⟨⟨⟨⟨⟨⟨Finset.disjoint_filter_filter (hd_M1 Psu Puv (Or.inl (hdisj .u .u .dead .u (Or.inl (by intro h; cases h))))),
                    Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .dead .u (Or.inl (by intro h; cases h)))))⟩,
                   Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .u .u .dead .u (Or.inl (by intro h; cases h)))))⟩,
                  Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .v .u .dead .u (Or.inl (by intro h; cases h)))))⟩,
                 Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inr (hdisj .u .u .u .v (Or.inr (by intro h; cases h)))))⟩,
                Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .v .u .dead .u (Or.inl (by intro h; cases h)))))⟩,
               Finset.disjoint_filter_filter (hdisj_pair _ _ _ _ (Or.inl (hdisj .v .u .dead .u (Or.inl (by intro h; cases h)))))⟩
    rw [hunion]
    -- Helper to compute `sigM (c1, c2)` given the types of `c1` and `c2`
    have hsigM_diag : ∀ c1 c2, c1 ∈ F.paths → c2 ∈ F.paths → c1 ≠ c2 →
        ((pathHeadType ty c1 = .u ∧ pathTailType ty c1 = .u ∧ pathHeadType ty c2 = .u) ∨
         (pathTailType ty c1 = .u ∧ pathHeadType ty c2 = .u ∧ pathTailType ty c2 = .u)) →
        sigM (c1, c2) = ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, F.sig.su, F.sig.ut, F.sig.sv, F.sig.vt⟩ := by
      intro c1 c2 hc1 hc2 hne hcase
      have hp_nm : c1 ++ v :: c2 ∉ (F.paths.erase c1).erase c2 := fun hm =>
        hv_not_in _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
          (List.mem_append_right c1 List.mem_cons_self)
      have hpa : pathHeadType ty (c1 ++ v :: c2) = pathHeadType ty c1 :=
        pathHeadType_append_of_ne_nil ty (F.nonempty c1 hc1)
      have hpb : pathTailType ty (c1 ++ v :: c2) = pathTailType ty c2 := by
        rw [pathTailType_append_of_ne_nil ty c1 (List.cons_ne_nil v c2),
            pathTailType_cons_of_ne_nil ty v (F.nonempty c2 hc2)]
      have hupd := sig_replace_two_of_types F.paths hc1 hc2 hne hp_nm rfl rfl rfl rfl hpa hpb
      rcases hcase with ⟨hh1, ht1, hh2⟩ | ⟨ht1, hh2, ht2⟩
      · have hpos : 1 ≤ F.sig.uu := Finset.card_pos.mpr ⟨c1, Finset.mem_filter.mpr ⟨hc1, hh1, ht1⟩⟩
        apply State8.ext <;> dsimp only [sigM, ValidForest.sig, forestSig] at hpos ⊢
        · have := hupd .u .u; rw [hh1, ht1, hh2] at this
          simp only [and_self, true_and, ↓reduceIte] at this; omega
        · have := hupd .u .v; rw [hh1, ht1, hh2] at this
          simp only [reduceCtorEq, and_false, true_and, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .u; rw [hh1, ht1, hh2] at this
          simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .v; rw [hh1, ht1, hh2] at this
          simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .dead .u; rw [hh1, ht1, hh2] at this
          simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .u .dead; rw [hh1, ht1, hh2] at this
          simp only [reduceCtorEq, and_false, true_and, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .dead .v; rw [hh1, ht1, hh2] at this
          simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .dead; rw [hh1, ht1, hh2] at this
          simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; omega
      · have hpos : 1 ≤ F.sig.uu := Finset.card_pos.mpr ⟨c2, Finset.mem_filter.mpr ⟨hc2, hh2, ht2⟩⟩
        apply State8.ext <;> dsimp only [sigM, ValidForest.sig, forestSig] at hpos ⊢
        · have := hupd .u .u; rw [ht1, hh2, ht2] at this
          simp only [and_self, and_true, ↓reduceIte] at this; omega
        · have := hupd .u .v; rw [ht1, hh2, ht2] at this
          simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .u; rw [ht1, hh2, ht2] at this
          simp only [reduceCtorEq, and_true, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .v; rw [ht1, hh2, ht2] at this
          simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .dead .u; rw [ht1, hh2, ht2] at this
          simp only [reduceCtorEq, and_true, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .u .dead; rw [ht1, hh2, ht2] at this
          simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .dead .v; rw [ht1, hh2, ht2] at this
          simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .dead; rw [ht1, hh2, ht2] at this
          simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
    let diagTgt : State8 := ⟨F.sig.uu - 1, F.sig.uv, F.sig.vu, F.sig.vv, F.sig.su, F.sig.ut, F.sig.sv, F.sig.vt⟩
    have hM1 : (M1.filter (fun q => sigM q = s')).card = if diagTgt = s' then F.sig.uu * (F.sig.uu - 1) else 0 := by
      rw [card_filter_eq_const M1 sigM diagTgt s']
      · have hc : M1.card = F.sig.uu * (F.sig.uu - 1) := by
          simp only [M1, Finset.offDiag_card]
          change F.sig.uu * F.sig.uu - F.sig.uu = F.sig.uu * (F.sig.uu - 1)
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [hc]
      · rintro ⟨c1, c2⟩ hq
        simp only [M1, Finset.mem_offDiag, Puu, pathsOfType, Finset.mem_filter] at hq
        exact hsigM_diag c1 c2 hq.1.1 hq.2.1.1 hq.2.2 (Or.inl ⟨hq.1.2.1, hq.1.2.2, hq.2.1.2.1⟩)
    have hM2 : (M2.filter (fun q => sigM q = s')).card = if diagTgt = s' then F.sig.uu * F.sig.uv else 0 := by
      rw [card_filter_eq_const M2 sigM diagTgt s']
      · simp only [M2, Finset.card_product]; rfl
      · rintro ⟨c1, c2⟩ hq
        simp only [M2, Finset.mem_product, Puu, Puv, pathsOfType, Finset.mem_filter] at hq
        have hne : c1 ≠ c2 := fun h => by subst h; rw [hq.1.2.2] at hq; cases hq.2.2.2
        exact hsigM_diag c1 c2 hq.1.1 hq.2.1 hne (Or.inl ⟨hq.1.2.1, hq.1.2.2, hq.2.2.1⟩)
    have hM3 : (M3.filter (fun q => sigM q = s')).card = if diagTgt = s' then F.sig.uu * F.sig.ut else 0 := by
      rw [card_filter_eq_const M3 sigM diagTgt s']
      · simp only [M3, Finset.card_product]; rfl
      · rintro ⟨c1, c2⟩ hq
        simp only [M3, Finset.mem_product, Puu, Put, pathsOfType, Finset.mem_filter] at hq
        have hne : c1 ≠ c2 := fun h => by subst h; rw [hq.1.2.2] at hq; cases hq.2.2.2
        exact hsigM_diag c1 c2 hq.1.1 hq.2.1 hne (Or.inl ⟨hq.1.2.1, hq.1.2.2, hq.2.2.1⟩)
    have hM4 : (M4.filter (fun q => sigM q = s')).card = if diagTgt = s' then F.sig.vu * F.sig.uu else 0 := by
      rw [card_filter_eq_const M4 sigM diagTgt s']
      · simp only [M4, Finset.card_product]; rfl
      · rintro ⟨c1, c2⟩ hq
        simp only [M4, Finset.mem_product, Pvu, Puu, pathsOfType, Finset.mem_filter] at hq
        have hne : c1 ≠ c2 := fun h => by subst h; rw [hq.1.2.1] at hq; cases hq.2.2.1
        exact hsigM_diag c1 c2 hq.1.1 hq.2.1 hne (Or.inr ⟨hq.1.2.2, hq.2.2.1, hq.2.2.2⟩)
    have hM5 : (M5.filter (fun q => sigM q = s')).card = if diagTgt = s' then F.sig.su * F.sig.uu else 0 := by
      rw [card_filter_eq_const M5 sigM diagTgt s']
      · simp only [M5, Finset.card_product]; rfl
      · rintro ⟨c1, c2⟩ hq
        simp only [M5, Finset.mem_product, Psu, Puu, pathsOfType, Finset.mem_filter] at hq
        have hne : c1 ≠ c2 := fun h => by subst h; rw [hq.1.2.1] at hq; cases hq.2.2.1
        exact hsigM_diag c1 c2 hq.1.1 hq.2.1 hne (Or.inr ⟨hq.1.2.2, hq.2.2.1, hq.2.2.2⟩)
    have hM6 : (M6.filter (fun q => sigM q = s')).card =
        if F.sig.vu > 0 ∧ F.sig.uv > 0 ∧
            s' = ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu - 1, F.sig.vv + 1, F.sig.su, F.sig.ut, F.sig.sv, F.sig.vt⟩
        then F.sig.vu * F.sig.uv else 0 := by
      rw [card_filter_eq_const M6 sigM
        ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu - 1, F.sig.vv + 1, F.sig.su, F.sig.ut, F.sig.sv, F.sig.vt⟩ s']
      · simp only [M6, Finset.card_product]
        change (if _ then F.sig.vu * F.sig.uv else 0) = _
        by_cases hpos : F.sig.vu > 0 ∧ F.sig.uv > 0
        · simp only [hpos.1, hpos.2, true_and, eq_comm]
        · have h0 : F.sig.vu * F.sig.uv = 0 := by
            by_cases h1 : F.sig.vu = 0
            · simp [h1]
            · have h2 : F.sig.uv = 0 := by omega
              simp [h2]
          have hneg : ¬ (F.sig.vu > 0 ∧ F.sig.uv > 0 ∧
              s' = ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu - 1, F.sig.vv + 1, F.sig.su, F.sig.ut, F.sig.sv, F.sig.vt⟩) :=
            fun ⟨h1, h2, _⟩ => hpos ⟨h1, h2⟩
          simp only [h0, ite_self, hneg, ↓reduceIte]
      · rintro ⟨c1, c2⟩ hq
        simp only [M6, Finset.mem_product, Pvu, Puv, pathsOfType, Finset.mem_filter] at hq
        rcases hq with ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩
        have hne : c1 ≠ c2 := fun h => by subst h; rw [hh1] at hh2; cases hh2
        have hp_nm : c1 ++ v :: c2 ∉ (F.paths.erase c1).erase c2 := fun hm =>
          hv_not_in _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            (List.mem_append_right c1 List.mem_cons_self)
        have hpa : pathHeadType ty (c1 ++ v :: c2) = .v :=
          (pathHeadType_append_of_ne_nil ty (F.nonempty c1 hc1)).trans hh1
        have hpb : pathTailType ty (c1 ++ v :: c2) = .v := by
          rw [pathTailType_append_of_ne_nil ty c1 (List.cons_ne_nil v c2),
              pathTailType_cons_of_ne_nil ty v (F.nonempty c2 hc2), ht2]
        have hpos1 : 1 ≤ F.sig.vu := Finset.card_pos.mpr ⟨c1, Finset.mem_filter.mpr ⟨hc1, hh1, ht1⟩⟩
        have hpos2 : 1 ≤ F.sig.uv := Finset.card_pos.mpr ⟨c2, Finset.mem_filter.mpr ⟨hc2, hh2, ht2⟩⟩
        have hupd := sig_replace_two_of_types F.paths hc1 hc2 hne hp_nm hh1 ht1 hh2 ht2 hpa hpb
        apply State8.ext <;> dsimp only [sigM, ValidForest.sig, forestSig] at hpos1 hpos2 ⊢
        · have := hupd .u .u; simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .u .v; simp only [reduceCtorEq, false_and, and_self, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .u; simp only [and_self, reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .v; simp only [reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .dead .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .u .dead; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .dead .v; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .v .dead; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
    have hM7 : (M7.filter (fun q => sigM q = s')).card =
        if F.sig.vu > 0 ∧ F.sig.ut = 1 ∧ F.sig.vt = 0 ∧
            s' = ⟨F.sig.uu, F.sig.uv, F.sig.vu - 1, F.sig.vv, F.sig.su, 0, F.sig.sv, 1⟩
        then F.sig.vu else 0 := by
      rw [card_filter_eq_const M7 sigM
        ⟨F.sig.uu, F.sig.uv, F.sig.vu - 1, F.sig.vv, F.sig.su, 0, F.sig.sv, 1⟩ s']
      · simp only [M7, Finset.card_product]
        change (if _ then F.sig.vu * F.sig.ut else 0) = _
        by_cases hpos : F.sig.vu > 0 ∧ F.sig.ut = 1 ∧ F.sig.vt = 0
        · simp only [hpos.1, hpos.2.1, hpos.2.2, true_and, Nat.mul_one, eq_comm]
        · have h0 : F.sig.vu * F.sig.ut = 0 := by
            by_cases h1 : F.sig.vu = 0
            · simp [h1]
            · have h2 : F.sig.ut = 0 := by omega
              simp [h2]
          have hneg : ¬ (F.sig.vu > 0 ∧ F.sig.ut = 1 ∧ F.sig.vt = 0 ∧
              s' = ⟨F.sig.uu, F.sig.uv, F.sig.vu - 1, F.sig.vv, F.sig.su, 0, F.sig.sv, 1⟩) :=
            fun ⟨h1, h2, h3, _⟩ => hpos ⟨h1, h2, h3⟩
          simp only [h0, ite_self, hneg, ↓reduceIte]
      · rintro ⟨c1, c2⟩ hq
        simp only [M7, Finset.mem_product, Pvu, Put, pathsOfType, Finset.mem_filter] at hq
        rcases hq with ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩
        have hne : c1 ≠ c2 := fun h => by subst h; rw [hh1] at hh2; cases hh2
        have hp_nm : c1 ++ v :: c2 ∉ (F.paths.erase c1).erase c2 := fun hm =>
          hv_not_in _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            (List.mem_append_right c1 List.mem_cons_self)
        have hpa : pathHeadType ty (c1 ++ v :: c2) = .v :=
          (pathHeadType_append_of_ne_nil ty (F.nonempty c1 hc1)).trans hh1
        have hpb : pathTailType ty (c1 ++ v :: c2) = .dead := by
          rw [pathTailType_append_of_ne_nil ty c1 (List.cons_ne_nil v c2),
              pathTailType_cons_of_ne_nil ty v (F.nonempty c2 hc2), ht2]
        have hpos1 : 1 ≤ F.sig.vu := Finset.card_pos.mpr ⟨c1, Finset.mem_filter.mpr ⟨hc1, hh1, ht1⟩⟩
        have hpos2 : 1 ≤ F.sig.ut := Finset.card_pos.mpr ⟨c2, Finset.mem_filter.mpr ⟨hc2, hh2, ht2⟩⟩
        have hupd := sig_replace_two_of_types F.paths hc1 hc2 hne hp_nm hh1 ht1 hh2 ht2 hpa hpb
        apply State8.ext <;> dsimp only [sigM, ValidForest.sig, forestSig] at hpos1 hpos2 hut_vt ⊢
        · have := hupd .u .u; simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .u .v; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .v .u; simp only [and_self, reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .v; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .dead .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .u .dead; simp only [reduceCtorEq, false_and, and_self, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .dead .v; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .v .dead; simp only [reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, Nat.add_zero] at this; omega
    have hM8 : (M8.filter (fun q => sigM q = s')).card =
        if F.sig.su = 1 ∧ F.sig.sv = 0 ∧ F.sig.uv > 0 ∧
            s' = ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu, F.sig.vv, 0, F.sig.ut, 1, F.sig.vt⟩
        then F.sig.uv else 0 := by
      rw [card_filter_eq_const M8 sigM
        ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu, F.sig.vv, 0, F.sig.ut, 1, F.sig.vt⟩ s']
      · simp only [M8, Finset.card_product]
        change (if _ then F.sig.su * F.sig.uv else 0) = _
        by_cases hpos : F.sig.su = 1 ∧ F.sig.sv = 0 ∧ F.sig.uv > 0
        · simp only [hpos.1, hpos.2.1, hpos.2.2, true_and, Nat.one_mul, eq_comm]
        · have h0 : F.sig.su * F.sig.uv = 0 := by
            by_cases h1 : F.sig.uv = 0
            · simp [h1]
            · have h2 : F.sig.su = 0 := by omega
              simp [h2]
          have hneg : ¬ (F.sig.su = 1 ∧ F.sig.sv = 0 ∧ F.sig.uv > 0 ∧
              s' = ⟨F.sig.uu, F.sig.uv - 1, F.sig.vu, F.sig.vv, 0, F.sig.ut, 1, F.sig.vt⟩) :=
            fun ⟨h1, h2, h3, _⟩ => hpos ⟨h1, h2, h3⟩
          simp only [h0, ite_self, hneg, ↓reduceIte]
      · rintro ⟨c1, c2⟩ hq
        simp only [M8, Finset.mem_product, Psu, Puv, pathsOfType, Finset.mem_filter] at hq
        rcases hq with ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩
        have hne : c1 ≠ c2 := fun h => by subst h; rw [hh1] at hh2; cases hh2
        have hp_nm : c1 ++ v :: c2 ∉ (F.paths.erase c1).erase c2 := fun hm =>
          hv_not_in _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            (List.mem_append_right c1 List.mem_cons_self)
        have hpa : pathHeadType ty (c1 ++ v :: c2) = .dead :=
          (pathHeadType_append_of_ne_nil ty (F.nonempty c1 hc1)).trans hh1
        have hpb : pathTailType ty (c1 ++ v :: c2) = .v := by
          rw [pathTailType_append_of_ne_nil ty c1 (List.cons_ne_nil v c2),
              pathTailType_cons_of_ne_nil ty v (F.nonempty c2 hc2), ht2]
        have hpos1 : 1 ≤ F.sig.su := Finset.card_pos.mpr ⟨c1, Finset.mem_filter.mpr ⟨hc1, hh1, ht1⟩⟩
        have hpos2 : 1 ≤ F.sig.uv := Finset.card_pos.mpr ⟨c2, Finset.mem_filter.mpr ⟨hc2, hh2, ht2⟩⟩
        have hupd := sig_replace_two_of_types F.paths hc1 hc2 hne hp_nm hh1 ht1 hh2 ht2 hpa hpb
        apply State8.ext <;> dsimp only [sigM, ValidForest.sig, forestSig] at hpos1 hpos2 hsu_sv ⊢
        · have := hupd .u .u; simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .u .v; simp only [reduceCtorEq, false_and, and_self, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .u; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .v .v; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .dead .u; simp only [and_self, reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .u .dead; simp only [reduceCtorEq, and_false, ↓reduceIte, Nat.add_zero] at this; exact this
        · have := hupd .dead .v; simp only [reduceCtorEq, and_false, false_and, and_self, ↓reduceIte, Nat.add_zero] at this; omega
        · have := hupd .v .dead; simp only [reduceCtorEq, false_and, ↓reduceIte, Nat.add_zero] at this; exact this
    have hdiag_sum :
        (if diagTgt = s' then F.sig.uu * (F.sig.uu - 1) else 0) +
        (if diagTgt = s' then F.sig.uu * F.sig.uv else 0) +
        (if diagTgt = s' then F.sig.uu * F.sig.ut else 0) +
        (if diagTgt = s' then F.sig.vu * F.sig.uu else 0) +
        (if diagTgt = s' then F.sig.su * F.sig.uu else 0) =
        if F.sig.uu > 0 ∧ s' = diagTgt
        then F.sig.uu * ((F.sig.uu - 1) + F.sig.uv + F.sig.ut + F.sig.vu + F.sig.su) else 0 := by
      by_cases h1 : diagTgt = s'
      · by_cases h2 : F.sig.uu > 0
        · simp only [h1, h2, true_and, ↓reduceIte]; ring
        · have h0 : F.sig.uu = 0 := by omega
          simp [h0]
      · have h1' : s' ≠ diagTgt := Ne.symm h1
        simp [h1, h1']
    rw [hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hdiag_sum]
  rw [hApp, hPre, hMrg]
  unfold vStepCoeff
  omega

/-! ### Bijection 2: Single-Step Bulk `(u_t, v_t)` Transfer Theorem -/

/-- Exact single-step bulk transfer: for `n ≥ 6` and `t < n - 6`,
`countStep n (t + 1) s' = bulkStep (countStep n t) s'`. -/
theorem countStep_succ (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) (s' : State8) :
    countStep n (t + 1) s' = bulkStep (countStep n t) s' := by
  classical
  let u := uBulk n hn t ht
  let v := vBulk n hn t ht
  have hu_nm : u ∉ stageSet n t := uBulk_not_mem_stageSet n hn t ht
  have hv_nm : v ∉ insert u (stageSet n t) := vBulk_not_mem_insert_uBulk n hn t ht
  have hS : stageSet n (t + 1) = insert v (insert u (stageSet n t)) := stageSet_succ n hn t ht
  let eU : ValidStepForest n t ≃ ValidForest (EdgeNoK n) (endType n) (insert u (stageSet n t)) :=
    insertIsolatedEquiv u hu_nm (endType_uBulk n hn t ht)
      (fun x hx => edgeNoK_uBulk_stageSet_false n hn t ht hx)
      (fun x hx => edgeNoK_uBulk_stageSet_false_right n hn t ht hx)
  let eV : (Σ F : ValidForest (EdgeNoK n) (endType n) (insert u (stageSet n t)), VChoice F) ≃
      ValidForest (EdgeNoK n) (endType n) (insert v (insert u (stageSet n t))) :=
    insertDeadEquiv v hv_nm (endType_vBulk n hn t ht)
      (fun x hx => edgeNoK_vBulk_iff_endType_u n hn t ht hx)
      (fun x hx => edgeNoK_vBulk_iff_endType_u_right n hn t ht hx)
  -- Step 1: Transport `countStep n (t + 1) s'` across `hS` and `eV`
  have hstep1 : countStep n (t + 1) s' =
      ∑ F : ValidForest (EdgeNoK n) (endType n) (insert u (stageSet n t)),
        vStepCoeff F.sig s' := by
    unfold countStep ValidStepForest
    have hcast : Fintype.card { F' : ValidForest (EdgeNoK n) (endType n) (stageSet n (t + 1)) // F'.sig = s' } =
        Fintype.card { F' : ValidForest (EdgeNoK n) (endType n) (insert v (insert u (stageSet n t))) // F'.sig = s' } :=
      congrArg (fun S' => Fintype.card { F' : ValidForest (EdgeNoK n) (endType n) S' // F'.sig = s' }) hS
    rw [hcast]
    let eSub : (Σ F : ValidForest (EdgeNoK n) (endType n) (insert u (stageSet n t)),
          { ch : VChoice F // (eV ⟨F, ch⟩).sig = s' }) ≃
        { F' : ValidForest (EdgeNoK n) (endType n) (insert v (insert u (stageSet n t))) // F'.sig = s' } :=
      { toFun := fun ⟨F, ⟨ch, hch⟩⟩ => ⟨eV ⟨F, ch⟩, hch⟩
        invFun := fun ⟨F', hF'⟩ => ⟨(eV.symm F').1, ⟨(eV.symm F').2, by simp [hF']⟩⟩
        left_inv := fun ⟨F, ⟨ch, hch⟩⟩ => by
          have hpair : ∀ (x y : Σ G : ValidForest (EdgeNoK n) (endType n) (insert u (stageSet n t)), VChoice G)
              (hx : (eV x).sig = s') (hy : (eV y).sig = s'),
              x = y →
              (⟨x.1, ⟨x.2, hx⟩⟩ : Σ G, { c : VChoice G // (eV ⟨G, c⟩).sig = s' }) = ⟨y.1, ⟨y.2, hy⟩⟩ := by
            rintro x y hx hy rfl; rfl
          exact hpair (eV.symm (eV ⟨F, ch⟩)) ⟨F, ch⟩ _ hch (eV.left_inv ⟨F, ch⟩)
        right_inv := fun ⟨F', hF'⟩ => Subtype.ext (eV.right_inv F') }
    rw [← Fintype.card_congr eSub, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun F _ => ?_
    change Fintype.card { ch : VChoice F // (insertDeadApply v hv_nm (endType_vBulk n hn t ht)
      (fun x hx => edgeNoK_vBulk_iff_endType_u n hn t ht hx)
      (fun x hx => edgeNoK_vBulk_iff_endType_u_right n hn t ht hx) F ch).sig = s' } = vStepCoeff F.sig s'
    exact card_vChoice_with_sig v hv_nm (endType_vBulk n hn t ht)
      (fun x hx => edgeNoK_vBulk_iff_endType_u n hn t ht hx)
      (fun x hx => edgeNoK_vBulk_iff_endType_u_right n hn t ht hx) F s'
  -- Step 2: Reindex sum over `F` via `eU`
  have hstep2 : (∑ F : ValidForest (EdgeNoK n) (endType n) (insert u (stageSet n t)),
        vStepCoeff F.sig s') =
      ∑ F : ValidStepForest n t, bulkStepCoeff F.sig s' := by
    rw [← Equiv.sum_comp eU]
    refine Finset.sum_congr rfl fun F _ => ?_
    change vStepCoeff (insertIsolatedEquiv u hu_nm _ _ _ F).sig s' = bulkStepCoeff F.sig s'
    rw [insertIsolatedEquiv_sig]
    rfl
  -- Step 3: Group by `F.sig` and match `bulkStep`
  rw [hstep1, hstep2]
  let T : Finset State8 :=
    (Finset.univ : Finset (ValidStepForest n t)).image ValidForest.sig ∪ bulkPredecessors s'
  rw [bulkStep_eq_sum_of_subset (countStep n t) s' T Finset.subset_union_right]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ValidForest.sig) (t := T)
    (fun F _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ F)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hconst : (∑ F ∈ Finset.univ.filter (fun F : ValidStepForest n t => F.sig = s),
      bulkStepCoeff F.sig s') =
      (Finset.univ.filter (fun F : ValidStepForest n t => F.sig = s)).card * bulkStepCoeff s s' := by
    rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]), Finset.sum_const, smul_eq_mul]
  rw [hconst]
  congr 1
  unfold countStep
  rw [Fintype.card_subtype]

/-- Single-step bulk transfer in `finsum` form:
`countStep n (t + 1) s' = ∑ᶠ s : State8, countStep n t s * bulkStepCoeff s s'`. -/
theorem countStep_succ_eq_finsum (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) (s' : State8) :
    countStep n (t + 1) s' = ∑ᶠ s : State8, countStep n t s * bulkStepCoeff s s' := by
  rw [countStep_succ n hn t ht s', bulkStep_eq_finsum]

/-- Single-step bulk transfer summed over the fixed finite box `stateBox`. -/
theorem countStep_succ_eq_sum_stateBox (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) (s' : State8) :
    countStep n (t + 1) s' = ∑ s ∈ stateBox, countStep n t s * bulkStepCoeff s s' := by
  have hiter : ∀ k ≤ n - 6, countStep n k = (bulkStep^[k]) countH0 := by
    intro k hk
    induction k with
    | zero => funext s; exact countStep_zero_eq_countH0 n hn s
    | succ k ih =>
      funext s
      rw [countStep_succ n hn k (by omega) s, ih (by omega), Function.iterate_succ_apply']
  rw [countStep_succ n hn t ht s', hiter t (by omega)]
  exact bulkStep_eq_sum_stateBox (fun s hs => bulkStep_iter_eq_zero_of_not_bounded t hs) s'

/-! ## Concluding Theorems -/

/-- By induction on `t = 0 .. n - 6`, `countStep n t = (bulkStep^[t]) countH0`. -/
theorem countStep_eq_iterate (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t ≤ n - 6) :
    countStep n t = (bulkStep^[t]) countH0 := by
  induction t with
  | zero =>
    funext s
    exact countStep_zero_eq_countH0 n hn s
  | succ t ih =>
    funext s
    rw [countStep_succ n hn t (by omega) s, ih (by omega), Function.iterate_succ_apply']

/-- At `t = n - 6`, the full-graph `EdgeNoK`-forest count equals `(bulkStep^[n - 6]) countH0`. -/
theorem countStep_full_eq_iterate (n : ℕ) (hn : 6 ≤ n) :
    countStep n (n - 6) = (bulkStep^[n - 6]) countH0 :=
  countStep_eq_iterate n hn (n - 6) (le_refl _)

theorem card_fullForest_with_sig (n : ℕ) (hn : 6 ≤ n) (s : State8) :
    Fintype.card { F : ValidForest (EdgeNoK n) (endType n) Finset.univ // F.sig = s } =
      ((bulkStep^[n - 6]) countH0) s := by
  have h := congrFun (countStep_full_eq_iterate n hn) s
  unfold countStep ValidStepForest at h
  rw [stageSet_full n hn] at h
  exact h

theorem fullForest_sig_bounded (n : ℕ) (hn : 6 ≤ n)
    (F : ValidForest (EdgeNoK n) (endType n) Finset.univ) :
    BoundedState F.sig := by
  by_contra hnb
  have hcard := card_fullForest_with_sig n hn F.sig
  rw [bulkStep_iter_eq_zero_of_not_bounded (n - 6) hnb] at hcard
  have hpos : 0 < Fintype.card { G : ValidForest (EdgeNoK n) (endType n) Finset.univ // G.sig = F.sig } :=
    Fintype.card_pos_iff.mpr ⟨⟨F, rfl⟩⟩
  omega

/-- Main concluding theorem (summed over `stateBox`):
for any `n ≥ 6` and any closure formula `closeKUV : State8 → ℕ` matching `ValidGluing`,
`Fintype.card (HamiltonOrdering n) = ∑ s ∈ stateBox, ((bulkStep^[n - 6]) countH0) s * closeKUV s`. -/
theorem card_hamiltonOrdering_eq_sum_stateBox (n : ℕ) (hn : 6 ≤ n)
    (closeKUV : State8 → ℕ)
    (hClose : ∀ F : ValidForest (EdgeNoK n) (endType n) Finset.univ,
      Fintype.card (ValidGluing n F) = closeKUV F.sig) :
    Fintype.card (HamiltonOrdering n) =
      ∑ s ∈ stateBox, ((bulkStep^[n - 6]) countH0) s * closeKUV s := by
  classical
  rw [Fintype.card_congr (hamiltonOrderingEquivForestGluing n hn), Fintype.card_sigma]
  rw [Finset.sum_congr rfl (fun F _ => hClose F)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ValidForest.sig) (t := stateBox)
    (fun F _ => (fullForest_sig_bounded n hn F).mem_stateBox)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]),
      Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype, card_fullForest_with_sig n hn s]

/-- Main concluding theorem (in `finsum` form over all `State8`). -/
theorem card_hamiltonOrdering_eq_finsum (n : ℕ) (hn : 6 ≤ n)
    (closeKUV : State8 → ℕ)
    (hClose : ∀ F : ValidForest (EdgeNoK n) (endType n) Finset.univ,
      Fintype.card (ValidGluing n F) = closeKUV F.sig) :
    Fintype.card (HamiltonOrdering n) =
      ∑ᶠ s : State8, ((bulkStep^[n - 6]) countH0) s * closeKUV s := by
  rw [card_hamiltonOrdering_eq_sum_stateBox n hn closeKUV hClose]
  symm
  refine finsum_eq_sum_of_support_subset _ (s := stateBox) ?_
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hnot
  have hnb : ¬ BoundedState s := fun hb => hnot hb.mem_stateBox
  rw [bulkStep_iter_eq_zero_of_not_bounded (n - 6) hnb, zero_mul] at hs
  exact hs rfl

/-- Corollary directly for `OMA.S_oeis_a179967.a n`. -/
theorem a_eq_sum_stateBox (n : ℕ) (hn : 6 ≤ n)
    (closeKUV : State8 → ℕ)
    (hClose : ∀ F : ValidForest (EdgeNoK n) (endType n) Finset.univ,
      Fintype.card (ValidGluing n F) = closeKUV F.sig) :
    OMA.S_oeis_a179967.a n =
      ∑ s ∈ stateBox, ((bulkStep^[n - 6]) countH0) s * closeKUV s := by
  rw [count_eq_hamiltonOrderings]
  exact card_hamiltonOrdering_eq_sum_stateBox n hn closeKUV hClose

/-- Signature of an abstract labeled component family `ht : ι → EndType × EndType`. -/
noncomputable def sigOfHT {ι : Type*} [Fintype ι] (ht : ι → EndType × EndType) : State8 where
  uu := (Finset.univ.filter fun i => ht i = (.u, .u)).card
  uv := (Finset.univ.filter fun i => ht i = (.u, .v)).card
  vu := (Finset.univ.filter fun i => ht i = (.v, .u)).card
  vv := (Finset.univ.filter fun i => ht i = (.v, .v)).card
  su := (Finset.univ.filter fun i => ht i = (.dead, .u)).card
  ut := (Finset.univ.filter fun i => ht i = (.u, .dead)).card
  sv := (Finset.univ.filter fun i => ht i = (.dead, .v)).card
  vt := (Finset.univ.filter fun i => ht i = (.v, .dead)).card

theorem sigOfHT_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (ht : ι₂ → EndType × EndType) :
    sigOfHT (ht ∘ e) = sigOfHT ht := by
  have hc : ∀ p : EndType × EndType,
      (Finset.univ.filter fun i : ι₁ => ht (e i) = p).card =
      (Finset.univ.filter fun j : ι₂ => ht j = p).card := by
    intro p
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
  apply State8.ext <;> exact hc _

theorem sigOfHT_forestHT {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) :
    sigOfHT (forestHT F) = F.sig := by
  have hc : ∀ a b : EndType,
      (Finset.univ.filter fun p : F.paths => forestHT F p = (a, b)).card =
      (pathsOfType ty F.paths a b).card := by
    intro a b
    rw [← Fintype.card_subtype, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨p, hp⟩, h⟩ =>
          ⟨p, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
        invFun := fun ⟨p, hp⟩ =>
          ⟨⟨p, (Finset.mem_filter.mp hp).1⟩, Prod.ext (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  apply State8.ext <;> exact hc _ _

/-- Concluding theorem taking an abstract `ValidCompPerm` closure hypothesis (for direct wiring
with `EulerClosure.lean`). -/
theorem card_hamiltonOrdering_of_compPerm_closure (n : ℕ) (hn : 6 ≤ n)
    (closeKUV : State8 → ℕ)
    (hClosePerm : ∀ (k : ℕ) (ht : Fin k → EndType × EndType),
      (∀ i, ht i ≠ (.dead, .dead)) →
      (sigOfHT ht).su + (sigOfHT ht).sv ≤ 1 →
      (sigOfHT ht).ut + (sigOfHT ht).vt ≤ 1 →
      Fintype.card (ValidCompPerm ht) = closeKUV (sigOfHT ht)) :
    Fintype.card (HamiltonOrdering n) =
      ∑ s ∈ stateBox, ((bulkStep^[n - 6]) countH0) s * closeKUV s := by
  classical
  refine card_hamiltonOrdering_eq_sum_stateBox n hn closeKUV ?_
  intro F
  let k := Fintype.card F.paths
  let e : Fin k ≃ F.paths := (Fintype.equivFin F.paths).symm
  let ht : Fin k → EndType × EndType := forestHT F ∘ e
  have hsig : sigOfHT ht = F.sig := (sigOfHT_comp_equiv e (forestHT F)).trans (sigOfHT_forestHT F)
  have hord : ValidCompOrdering (forestHT F) ≃ ValidCompOrdering ht :=
    { toFun := fun L =>
        ⟨L.val.map e.symm, L.property.1.map e.symm.injective,
          fun i => List.mem_map.mpr ⟨e i, L.property.2.1 (e i), e.symm_apply_apply i⟩,
          (isChain_map_iff e.symm (fun u v => by simp [ht]) L.val).mpr L.property.2.2⟩
      invFun := fun L =>
        ⟨L.val.map e, L.property.1.map e.injective,
          fun j => List.mem_map.mpr ⟨e.symm j, L.property.2.1 (e.symm j), e.apply_symm_apply j⟩,
          (isChain_map_iff e (fun u v => by simp [ht]) L.val).mpr L.property.2.2⟩
      left_inv := fun L => Subtype.ext (by simp [List.map_map])
      right_inv := fun L => Subtype.ext (by simp [List.map_map]) }
  rw [Fintype.card_congr (validGluingEquivCompOrdering n F),
      Fintype.card_congr hord,
      Fintype.card_congr (validCompOrderingEquivPerm ht),
      hClosePerm k ht
        (fun i h => F.no_dead_dead (e i).val (e i).property ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)
        (hsig ▸ F.su_add_sv_le_one)
        (hsig ▸ F.ut_add_vt_le_one),
      hsig]


end A179967HalfGraphBulk
