import Mathlib

theorem Conjectures.LonelyRunner.BadSetInsertionAndSavingInduction : (by
  classical
  exact
    let vol : Set ℝ → ℝ := fun s => MeasureTheory.volume.real s
    ∀ (B : ℕ → Set ℝ) (J : ℕ → ℕ → ℚ) (cap : ℕ → ℕ → ℕ → ℚ)
        (ok : ℕ → ℕ → ℕ → Prop),
      let pos : Finset ℕ → Prop := fun T => ∀ v ∈ T, 0 < v
      let good : Finset ℕ → Prop := fun T =>
        ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → ok a b c
      let save : Finset ℕ → ℝ := fun T =>
        (T.card : ℝ)/10 - vol {x : ℝ | ∃ v ∈ T, x ∈ B v}
      let gain : ℕ → ℕ → ℕ → ℝ := fun a b c => vol (B a ∩ (B b ∪ B c))
      let cert : Finset ℕ → ℚ → Prop := fun T s =>
        ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a < b ∧ b < c ∧
          let F : Finset ℕ := {a,b,c}
          ∃ u v : ℕ → ℕ,
            (∀ x ∈ T \ F, u x ∈ F ∧ v x ∈ F ∧ u x ≠ v x) ∧
            s ≤ J a b + J a c + J b c - cap a b c +
              ∑ x ∈ T \ F, (J x (u x) + J x (v x) - cap x (u x) (v x))
      (∀ v : ℕ, 0 < v → MeasurableSet (B v) ∧ B v ⊆ Set.Ioo 0 1 ∧ vol (B v) = 1/10) →
      (∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → vol (B a ∩ B b) = (J a b : ℝ)) →
      (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ≠ b → a ≠ c → b ≠ c →
        vol (B a ∩ B b ∩ B c) ≤ (cap a b c : ℝ)) →
      (∀ a b c : ℕ, 0 < a → a < b → b < c → (3 : ℝ)/190 ≤ save {a,b,c}) →
      (∀ a b c : ℕ, 0 < a → a < b → b < c → ¬ ok a b c →
        (7 : ℝ)/500 ≤ max (gain a b c) (max (gain b a c) (gain c a b))) →
      (∀ T : Finset ℕ, pos T → good T → T.card = 4 → cert T (31/1008)) →
      (∀ T : Finset ℕ, pos T → good T → T.card = 5 → cert T (1957/42900)) →
      (∀ T : Finset ℕ, pos T → T.card = 6 → ¬ good T) →
        (∀ T : Finset ℕ, pos T → ∀ s : ℚ, cert T s → (s : ℝ) ≤ save T) ∧
        ∀ T : Finset ℕ, pos T → 3 ≤ T.card → T.card ≤ 11 →
          (3 : ℝ)/190 + ((T.card : ℝ)-3)*(7/500) ≤ save T) := by
  classical
  intro vol B J cap ok pos good save gain cert hB hJ hcap h3 hfail h4 h5 h6
  let unionSet : Finset ℕ → Set ℝ := fun T => {x : ℝ | ∃ v ∈ T, x ∈ B v}
  have hfin : ∀ {S : Set ℝ}, S ⊆ Set.Ioo 0 1 → MeasureTheory.volume S ≠ ⊤ := by
    intro S hS
    exact MeasureTheory.measure_ne_top_of_subset hS (by simp [Real.volume_Ioo])
  have hpie : ∀ {X Y : Set ℝ}, MeasurableSet Y → X ⊆ Set.Ioo 0 1 → Y ⊆ Set.Ioo 0 1 →
      vol (X ∪ Y) + vol (X ∩ Y) = vol X + vol Y := by
    intro X Y hY hXsub hYsub
    have h := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume) X hY
    have hU := hfin (Set.union_subset hXsub hYsub)
    have hI : MeasureTheory.volume (X ∩ Y) ≠ ⊤ := hfin (Set.inter_subset_left.trans hXsub)
    have hX := hfin hXsub
    have hY' := hfin hYsub
    have h' := congrArg ENNReal.toReal h
    dsimp [vol, MeasureTheory.Measure.real]
    rw [ENNReal.toReal_add hU hI, ENNReal.toReal_add hX hY'] at h'
    exact h'
  have hU_meas : ∀ (T : Finset ℕ), pos T → MeasurableSet (unionSet T) := by
    intro T hT
    have hEq : unionSet T = ⋃ v ∈ T, B v := by
      ext x
      simp [unionSet]
    rw [hEq]
    exact Finset.measurableSet_biUnion T fun v hv => (hB v (hT v hv)).1
  have hU_sub : ∀ (T : Finset ℕ), pos T → unionSet T ⊆ Set.Ioo 0 1 := by
    intro T hT x ⟨v, hv, hxv⟩
    exact (hB v (hT v hv)).2.1 hxv
  have hsave_insert : ∀ {x : ℕ} {S : Finset ℕ}, 0 < x → pos S → x ∉ S →
      save (insert x S) = save S + vol (B x ∩ unionSet S) := by
    intro x S hx hS hxS
    have hEq : unionSet (insert x S) = B x ∪ unionSet S := by
      ext y
      simp [unionSet]
    have hpie' := hpie (hU_meas S hS) (hB x hx).2.1 (hU_sub S hS)
    have hBx : vol (B x) = 1 / 10 := (hB x hx).2.2
    have hcard : ((insert x S).card : ℝ) = (S.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hxS]
      push_cast
      ring
    change ((insert x S).card : ℝ) / 10 - vol (unionSet (insert x S)) =
      (S.card : ℝ) / 10 - vol (unionSet S) + vol (B x ∩ unionSet S)
    rw [hEq, hcard]
    linarith
  have hgain_lb : ∀ {x u v : ℕ} {S : Finset ℕ}, 0 < x → x ∉ S → pos S →
      u ∈ S → v ∈ S → u ≠ v →
      ((J x u + J x v - cap x u v : ℚ) : ℝ) ≤ vol (B x ∩ unionSet S) := by
    intro x u v S hx hxS hS hu hv huv
    have hxu : x ≠ u := fun h => hxS (h ▸ hu)
    have hxv : x ≠ v := fun h => hxS (h ▸ hv)
    have hsub1 : B x ∩ (B u ∪ B v) ⊆ B x ∩ unionSet S := by
      intro y ⟨hyx, hyuv⟩
      refine ⟨hyx, ?_⟩
      rcases hyuv with hyu | hyv
      · exact ⟨u, hu, hyu⟩
      · exact ⟨v, hv, hyv⟩
    have hmono : vol (B x ∩ (B u ∪ B v)) ≤ vol (B x ∩ unionSet S) :=
      MeasureTheory.measureReal_mono hsub1 (hfin (Set.inter_subset_left.trans (hB x hx).2.1))
    have hdist : B x ∩ (B u ∪ B v) = (B x ∩ B u) ∪ (B x ∩ B v) :=
      Set.inter_union_distrib_left (B x) (B u) (B v)
    have hinter : (B x ∩ B u) ∩ (B x ∩ B v) = B x ∩ B u ∩ B v := by
      ext y
      simp [and_left_comm, and_assoc]
    have hmeas_xv : MeasurableSet (B x ∩ B v) :=
      (hB x hx).1.inter (hB v (hS v hv)).1
    have hsub_xu : B x ∩ B u ⊆ Set.Ioo 0 1 :=
      Set.inter_subset_left.trans (hB x hx).2.1
    have hsub_xv : B x ∩ B v ⊆ Set.Ioo 0 1 :=
      Set.inter_subset_left.trans (hB x hx).2.1
    have hpie' := hpie hmeas_xv hsub_xu hsub_xv
    rw [← hdist, hinter] at hpie'
    have hJxu : vol (B x ∩ B u) = (J x u : ℝ) := hJ x u hx (hS u hu) hxu
    have hJxv : vol (B x ∩ B v) = (J x v : ℝ) := hJ x v hx (hS v hv) hxv
    have hcapxuv : vol (B x ∩ B u ∩ B v) ≤ (cap x u v : ℝ) :=
      hcap x u v hx (hS u hu) (hS v hv) hxu hxv huv
    push_cast
    linarith
  have hcert : ∀ T : Finset ℕ, pos T → ∀ s : ℚ,
      (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a < b ∧ b < c ∧
        let F : Finset ℕ := {a, b, c}
        ∃ u v : ℕ → ℕ,
          (∀ x ∈ T \ F, u x ∈ F ∧ v x ∈ F ∧ u x ≠ v x) ∧
          s ≤ J a b + J a c + J b c - cap a b c +
            ∑ x ∈ T \ F, (J x (u x) + J x (v x) - cap x (u x) (v x))) →
      (s : ℝ) ≤ save T := by
    intro T hT s ⟨a, ha, b, hb, c, hc, hab, hbc, u, v, huv, hs⟩
    let F : Finset ℕ := {a, b, c}
    have hF_sub : F ⊆ T := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hF_pos : pos F := fun x hx => hT x (hF_sub hx)
    have hbc_ne : b ≠ c := ne_of_lt hbc
    have hab_ne : a ≠ b := ne_of_lt hab
    have hac_ne : a ≠ c := ne_of_lt (lt_trans hab hbc)
    have hF_base : ((J a b + J a c + J b c - cap a b c : ℚ) : ℝ) ≤ save F := by
      have hsc : save ({c} : Finset ℕ) = 0 := by
        have hUc : unionSet ({c} : Finset ℕ) = B c := by
          ext y
          simp [unionSet]
        change (({c} : Finset ℕ).card : ℝ) / 10 - vol (unionSet {c}) = 0
        rw [hUc, Finset.card_singleton, Nat.cast_one, (hB c (hT c hc)).2.2]
        ring
      have hpos_c : pos ({c} : Finset ℕ) := fun x hx => by
        rw [Finset.mem_singleton] at hx
        exact hx ▸ hT c hc
      have hbc_mem : b ∉ ({c} : Finset ℕ) := by
        simpa [Finset.mem_singleton] using hbc_ne
      have hsbc : save ({b, c} : Finset ℕ) = (J b c : ℝ) := by
        have h1 := hsave_insert (hT b hb) hpos_c hbc_mem
        have hU : unionSet ({c} : Finset ℕ) = B c := by
          ext y
          simp [unionSet]
        rw [hU, hsc, zero_add, hJ b c (hT b hb) (hT c hc) hbc_ne] at h1
        exact h1
      have hpos_bc : pos ({b, c} : Finset ℕ) := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxb | hxc
        · exact hxb ▸ hT b hb
        · exact hxc ▸ hT c hc
      have ha_mem : a ∉ ({b, c} : Finset ℕ) := by
        simp [Finset.mem_insert, Finset.mem_singleton, hab_ne, hac_ne]
      have h2 := hsave_insert (hT a ha) hpos_bc ha_mem
      have hgainF := hgain_lb (x := a) (u := b) (v := c) (S := {b, c})
        (hT a ha) ha_mem hpos_bc (by simp) (by simp) hbc_ne
      change ((J a b + J a c - cap a b c : ℚ) : ℝ) ≤ vol (B a ∩ unionSet {b, c}) at hgainF
      have hFeq : F = insert a {b, c} := rfl
      rw [hFeq, h2, hsbc]
      push_cast at hgainF ⊢
      linarith
    have hind : ∀ R : Finset ℕ, R ⊆ T \ F →
        ((J a b + J a c + J b c - cap a b c +
          ∑ x ∈ R, (J x (u x) + J x (v x) - cap x (u x) (v x)) : ℚ) : ℝ) ≤
          save (F ∪ R) := by
      intro R
      induction R using Finset.induction_on with
      | empty =>
        intro _
        simpa using hF_base
      | @insert x R hxR ih =>
        intro hsub
        have hxTF : x ∈ T \ F := hsub (Finset.mem_insert_self x R)
        have hRsub : R ⊆ T \ F := Finset.Subset.trans (Finset.subset_insert x R) hsub
        have ih' := ih hRsub
        have hxF : x ∉ F := (Finset.mem_sdiff.mp hxTF).2
        have hxFR : x ∉ F ∪ R := by simp [Finset.mem_union, hxF, hxR]
        have hxpos : 0 < x := hT x (Finset.sdiff_subset hxTF)
        have hFRpos : pos (F ∪ R) := by
          intro y hy
          rcases Finset.mem_union.mp hy with hyF | hyR
          · exact hF_pos y hyF
          · exact hT y (Finset.sdiff_subset (hRsub hyR))
        have huvx := huv x hxTF
        have hux : u x ∈ F ∪ R := Finset.mem_union_left R huvx.1
        have hvx : v x ∈ F ∪ R := Finset.mem_union_left R huvx.2.1
        have hgainx := hgain_lb hxpos hxFR hFRpos hux hvx huvx.2.2
        have hstep := hsave_insert hxpos hFRpos hxFR
        rw [show F ∪ insert x R = insert x (F ∪ R) by
          ext y; simp [Finset.mem_union, Finset.mem_insert]]
        rw [hstep, Finset.sum_insert hxR]
        push_cast at ih' hgainx ⊢
        linarith
    have hs' : (s : ℝ) ≤ ((J a b + J a c + J b c - cap a b c +
        ∑ x ∈ T \ F, (J x (u x) + J x (v x) - cap x (u x) (v x)) : ℚ) : ℝ) := by
      exact_mod_cast hs
    have hfin_ineq := hind (T \ F) (Finset.Subset.refl _)
    rw [Finset.union_sdiff_of_subset hF_sub] at hfin_ineq
    exact hs'.trans hfin_ineq
  refine ⟨hcert, ?_⟩
  intro T hT h3le hle11
  suffices hgen : ∀ n : ℕ, 3 ≤ n → ∀ S : Finset ℕ, pos S → S.card = n →
      (3 : ℝ) / 190 + ((n : ℝ) - 3) * (7 / 500) ≤ save S by
    exact hgen T.card h3le T hT rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn S hS hcard
    by_cases hn3 : n = 3
    · subst hn3
      rw [Finset.card_eq_three] at hcard
      rcases hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      have hsort : ∃ a b c : ℕ, a < b ∧ b < c ∧ ({x, y, z} : Finset ℕ) = {a, b, c} := by
        rcases lt_trichotomy x y with h1 | rfl | h1
        · rcases lt_trichotomy y z with h2 | rfl | h2
          · exact ⟨x, y, z, h1, h2, rfl⟩
          · exact False.elim (hyz rfl)
          · rcases lt_trichotomy x z with h3' | rfl | h3'
            · exact ⟨x, z, y, h3', h2, by ext w; simp [or_comm]⟩
            · exact False.elim (hxz rfl)
            · exact ⟨z, x, y, h3', h1, by ext w; simp [or_left_comm, or_comm]⟩
        · exact False.elim (hxy rfl)
        · rcases lt_trichotomy x z with h2 | rfl | h2
          · exact ⟨y, x, z, h1, h2, by ext w; simp [or_left_comm]⟩
          · exact False.elim (hxz rfl)
          · rcases lt_trichotomy y z with h3' | rfl | h3'
            · exact ⟨y, z, x, h3', h2, by ext w; simp [or_left_comm, or_comm]⟩
            · exact False.elim (hyz rfl)
            · exact ⟨z, y, x, h3', h1, by ext w; simp [or_left_comm, or_comm]⟩
      rcases hsort with ⟨a, b, c, hab, hbc, heq⟩
      have ha : 0 < a := hS a (by rw [heq]; simp)
      have hbase := h3 a b c ha hab hbc
      rw [← heq] at hbase
      simpa using hbase
    · have hn4 : 4 ≤ n := by omega
      by_cases hgood : good S
      · by_cases hn4' : n = 4
        · subst hn4'
          have hcert4 := h4 S hS hgood hcard
          have hsave4 := hcert S hS (31 / 1008) hcert4
          have hnum : (3 : ℝ) / 190 + ((4 : ℝ) - 3) * (7 / 500) ≤ ((31 / 1008 : ℚ) : ℝ) := by
            norm_num
          exact hnum.trans hsave4
        · by_cases hn5 : n = 5
          · subst hn5
            have hcert5 := h5 S hS hgood hcard
            have hsave5 := hcert S hS (1957 / 42900) hcert5
            have hnum : (3 : ℝ) / 190 + ((5 : ℝ) - 3) * (7 / 500) ≤ ((1957 / 42900 : ℚ) : ℝ) := by
              norm_num
            exact hnum.trans hsave5
          · have hn6 : 6 ≤ S.card := by omega
            obtain ⟨U, hUS, hUcard⟩ := Finset.exists_subset_card_eq hn6
            have hUpos : pos U := fun v hv => hS v (hUS hv)
            have hUbad := h6 U hUpos hUcard
            exfalso
            apply hUbad
            intro a ha b hb c hc hab hbc
            exact hgood a (hUS ha) b (hUS hb) c (hUS hc) hab hbc
      · dsimp [good] at hgood
        push Not at hgood
        rcases hgood with ⟨a, ha, b, hb, c, hc, hab, hbc, hnotok⟩
        have hfg := hfail a b c (hS a ha) hab hbc hnotok
        have hinsert_step : ∀ {w p q : ℕ}, w ∈ S → p ∈ S → q ∈ S →
            w ≠ p → w ≠ q → (7 : ℝ) / 500 ≤ gain w p q →
            (3 : ℝ) / 190 + ((n : ℝ) - 3) * (7 / 500) ≤ save S := by
          intro w p q hw hp hq hwp hwq hgw
          let S' := S.erase w
          have hcard' : S'.card = n - 1 := by
            rw [Finset.card_erase_of_mem hw, hcard]
          have hpos' : pos S' := fun v hv => hS v (Finset.erase_subset w S hv)
          have hih := ih (n - 1) (by omega) (by omega) S' hpos' hcard'
          have hwS' : w ∉ S' := Finset.notMem_erase w S
          have hSw : insert w S' = S := Finset.insert_erase hw
          have hstep := hsave_insert (hS w hw) hpos' hwS'
          rw [hSw] at hstep
          have hpS' : p ∈ S' := Finset.mem_erase.mpr ⟨hwp.symm, hp⟩
          have hqS' : q ∈ S' := Finset.mem_erase.mpr ⟨hwq.symm, hq⟩
          have hsub : B w ∩ (B p ∪ B q) ⊆ B w ∩ unionSet S' := by
            intro y ⟨hyw, hypq⟩
            refine ⟨hyw, ?_⟩
            rcases hypq with hyp | hyq
            · exact ⟨p, hpS', hyp⟩
            · exact ⟨q, hqS', hyq⟩
          have hmono : gain w p q ≤ vol (B w ∩ unionSet S') :=
            MeasureTheory.measureReal_mono hsub
              (hfin (Set.inter_subset_left.trans (hB w (hS w hw)).2.1))
          have hncast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]
            simp
          rw [hncast] at hih
          linarith
        rcases le_max_iff.mp hfg with hg1 | hg23
        · exact hinsert_step ha hb hc (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc)) hg1
        · rcases le_max_iff.mp hg23 with hg2 | hg3
          · exact hinsert_step hb ha hc (ne_of_gt hab) (ne_of_lt hbc) hg2
          · exact hinsert_step hc ha hb (ne_of_gt (lt_trans hab hbc)) (ne_of_gt hbc) hg3
