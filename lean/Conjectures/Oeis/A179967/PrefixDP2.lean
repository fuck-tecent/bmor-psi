import Conjectures.Oeis.A179967.PrefixDP1

noncomputable section

namespace A179967PrefixDP


/-! ## Section 5: Exact Dead-State Pruning Soundness -/

section DeadStatePruning

/-- Every signature occurring in `M` comes from a vertex in `prefixSet order s`. -/
noncomputable def AllSigsInImage {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (s : ℕ) (M : Multiset (α × α)) : Prop :=
  ∀ p ∈ M, (∃ u ∈ prefixSet order s, sched.sig s u = p.1) ∧
    (∃ v ∈ prefixSet order s, sched.sig s v = p.2)

theorem allSigsInImage_zero {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} (sched : SigSchedule adj order α) :
    AllSigsInImage sched 0 0 := by
  intro p hp
  exact False.elim (Multiset.notMem_zero p hp)

theorem allSigsInImage_forestProj {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (s : ℕ) (F : PrefixForest adj order s) :
    AllSigsInImage sched s (forestProj sched s F) := by
  intro pair hpair
  unfold forestProj at hpair
  rw [Multiset.mem_map] at hpair
  rcases hpair with ⟨p, hp, rfl⟩
  exact ⟨⟨p.head, F.subset_verts p hp p.head p.head_mem, rfl⟩,
    ⟨p.tail, F.subset_verts p hp p.tail p.tail_mem, rfl⟩⟩

theorem allSigsInImage_of_unprunedDP_ne_zero {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hadj_symm : ∀ u v, adj u v ↔ adj v u)
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s ≤ m) {M : Multiset (α × α)}
    (hne : unprunedDP sched s M ≠ 0) :
    AllSigsInImage sched s M := by
  rw [unprunedDP_eq_forestCount hadj_symm sched s hs M] at hne
  unfold forestCount at hne
  rcases Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne) with ⟨⟨F, hF⟩⟩
  rw [← hF]
  exact allSigsInImage_forestProj sched s F

theorem sig_step_in_image {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m) {a : α}
    (ha : ∃ u ∈ prefixSet order s, sched.sig s u = a) :
    ∃ u ∈ prefixSet order (s + 1), sched.sig (s + 1) u = (sched.stepInfo s a).2 := by
  rcases ha with ⟨u, hu, rfl⟩
  refine ⟨u, ?_, (sched.next_spec s hs u hu).symm⟩
  rw [prefixSet_succ order hs]
  exact Finset.mem_insert_of_mem hu

theorem newSig_in_image {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m) :
    ∃ u ∈ prefixSet order (s + 1), sched.sig (s + 1) u = sched.newSig s := by
  refine ⟨order ⟨s, hs⟩, ?_, sched.new_spec s hs⟩
  rw [prefixSet_succ order hs]
  exact Finset.mem_insert_self _ _

theorem allSigsInImage_step {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m)
    {M M' : Multiset (α × α)} (himg : AllSigsInImage sched s M)
    (hstep : M' ∈ rawTransitions (sched.stepInfo s) (sched.newSig s) M) :
    AllSigsInImage sched (s + 1) M' := by
  have hremap : ∀ R : Multiset (α × α), (∀ p ∈ R, p ∈ M) →
      ∀ pair ∈ R.map (fun p => ((sched.stepInfo s p.1).2, (sched.stepInfo s p.2).2)),
        (∃ u ∈ prefixSet order (s + 1), sched.sig (s + 1) u = pair.1) ∧
        (∃ v ∈ prefixSet order (s + 1), sched.sig (s + 1) v = pair.2) := by
    intro R hR pair hpair
    rw [Multiset.mem_map] at hpair
    rcases hpair with ⟨p, hpR, rfl⟩
    have hp := himg p (hR p hpR)
    exact ⟨sig_step_in_image sched hs hp.1, sig_step_in_image sched hs hp.2⟩
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, _, rfl⟩ | ⟨p, R, hpR, _, rfl⟩ | ⟨p, q, R, hpqR, _, _, rfl⟩
  · intro pair hpair
    rcases Multiset.mem_cons.mp hpair with rfl | hrest
    · exact ⟨newSig_in_image sched hs, newSig_in_image sched hs⟩
    · exact hremap M (fun _ h => h) pair hrest
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p R
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx
    intro pair hpair
    rcases Multiset.mem_cons.mp hpair with rfl | hrest
    · exact ⟨sig_step_in_image sched hs (himg p hpM).1, newSig_in_image sched hs⟩
    · exact hremap R hRM pair hrest
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p R
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx
    intro pair hpair
    rcases Multiset.mem_cons.mp hpair with rfl | hrest
    · exact ⟨newSig_in_image sched hs, sig_step_in_image sched hs (himg p hpM).2⟩
    · exact hremap R hRM pair hrest
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p (q ::ₘ R)
    have hqM : q ∈ M := hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self q R)
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx =>
      hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)
    intro pair hpair
    rcases Multiset.mem_cons.mp hpair with rfl | hrest
    · exact ⟨sig_step_in_image sched hs (himg p hpM).1, sig_step_in_image sched hs (himg q hqM).2⟩
    · exact hremap R hRM pair hrest

/-- Reachability of a valid terminal multiset at step `m` via raw transitions. -/
inductive CanReach {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) :
    ℕ → Multiset (α × α) → Prop where
  | done (M : Multiset (α × α)) : termValid M → CanReach sched termValid m M
  | step (s : ℕ) (hs : s < m) (M M' : Multiset (α × α)) :
      M' ∈ rawTransitions (sched.stepInfo s) (sched.newSig s) M →
      CanReach sched termValid (s + 1) M' →
      CanReach sched termValid s M

/-- Restrict a finitely supported distribution by a boolean predicate. -/
noncomputable def filterDist {α : Type*} [DecidableEq α]
    (keep : Multiset (α × α) → Bool) (d : Multiset (α × α) →₀ ℕ) :
    Multiset (α × α) →₀ ℕ :=
  d.filter (fun M => keep M = true)

theorem filterDist_apply {α : Type*} [DecidableEq α]
    (keep : Multiset (α × α) → Bool) (d : Multiset (α × α) →₀ ℕ) (M : Multiset (α × α)) :
    filterDist keep d M = if keep M = true then d M else 0 := by
  unfold filterDist
  exact Finsupp.filter_apply (fun M => keep M = true) d M

/-- Pruned compressed multiset DP applying `keep s` after each step `s`. -/
noncomputable def prunedDP {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (keep : ℕ → Multiset (α × α) → Bool) :
    ℕ → (Multiset (α × α) →₀ ℕ)
  | 0 => filterDist (keep 0) (Finsupp.single 0 1)
  | s + 1 => filterDist (keep (s + 1))
      (stepDist (sched.stepInfo s) (sched.newSig s) (prunedDP sched keep s))

theorem stepDist_mono {α : Type*} [DecidableEq α]
    (info : α → Bool × α) (wft : α)
    {d₁ d₂ : Multiset (α × α) →₀ ℕ} (hle : ∀ M, d₁ M ≤ d₂ M) (M' : Multiset (α × α)) :
    stepDist info wft d₁ M' ≤ stepDist info wft d₂ M' := by
  rw [stepDist_apply, stepDist_apply]
  have hsub : d₁.support ⊆ d₂.support := by
    intro M hM
    rw [Finsupp.mem_support_iff] at hM ⊢
    intro h0
    have := hle M
    omega
  calc
    ∑ M ∈ d₁.support, d₁ M * (rawTransitions info wft M).count M'
      ≤ ∑ M ∈ d₁.support, d₂ M * (rawTransitions info wft M).count M' :=
        Finset.sum_le_sum (fun M _ => Nat.mul_le_mul_right _ (hle M))
    _ ≤ ∑ M ∈ d₂.support, d₂ M * (rawTransitions info wft M).count M' :=
        Finset.sum_le_sum_of_subset hsub

theorem prunedDP_le_unprunedDP {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (keep : ℕ → Multiset (α × α) → Bool) :
    ∀ s M, prunedDP sched keep s M ≤ unprunedDP sched s M := by
  intro s
  induction s with
  | zero =>
    intro M
    unfold prunedDP unprunedDP
    rw [filterDist_apply]
    split_ifs <;> omega
  | succ s ih =>
    intro M'
    unfold prunedDP unprunedDP
    rw [filterDist_apply]
    split_ifs
    · exact stepDist_mono (sched.stepInfo s) (sched.newSig s) ih M'
    · exact Nat.zero_le _

/-- Soundness of dead-state pruning: any predicate preserving all states with a valid completion
    preserves exact counts on all completable states. -/
theorem prunedDP_eq_unprunedDP_of_canReach {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hadj_symm : ∀ u v, adj u v ↔ adj v u)
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (keep : ℕ → Multiset (α × α) → Bool)
    (hkeep : ∀ s ≤ m, ∀ M, AllSigsInImage sched s M →
      CanReach sched termValid s M → keep s M = true) :
    ∀ s ≤ m, ∀ M, AllSigsInImage sched s M → CanReach sched termValid s M →
      prunedDP sched keep s M = unprunedDP sched s M := by
  intro s hs
  induction s with
  | zero =>
    intro M himg hreach
    unfold prunedDP unprunedDP
    rw [filterDist_apply]
    simp [hkeep 0 hs M himg hreach]
  | succ s ih =>
    have hs_lt : s < m := Nat.lt_of_succ_le hs
    have ih' := ih (Nat.le_of_lt hs_lt)
    intro M' himg' hreach'
    unfold prunedDP unprunedDP
    rw [filterDist_apply]
    simp only [hkeep (s + 1) hs M' himg' hreach', ↓reduceIte]
    rw [stepDist_apply, stepDist_apply]
    have hsub : (prunedDP sched keep s).support ⊆ (unprunedDP sched s).support := by
      intro M hM
      rw [Finsupp.mem_support_iff] at hM ⊢
      intro h0
      have := prunedDP_le_unprunedDP sched keep s M
      omega
    have hterm_eq : ∀ M ∈ (unprunedDP sched s).support,
        prunedDP sched keep s M *
          (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' =
        unprunedDP sched s M *
          (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' := by
      intro M hM
      by_cases hcnt : (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' = 0
      · simp [hcnt]
      · have hmem : M' ∈ rawTransitions (sched.stepInfo s) (sched.newSig s) M :=
          Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
        have himgM : AllSigsInImage sched s M :=
          allSigsInImage_of_unprunedDP_ne_zero hadj_symm sched (Nat.le_of_lt hs_lt)
            (Finsupp.mem_support_iff.mp hM)
        have hreachM : CanReach sched termValid s M :=
          CanReach.step s hs_lt M M' hmem hreach'
        rw [ih' M himgM hreachM]
    calc
      ∑ M ∈ (prunedDP sched keep s).support,
          prunedDP sched keep s M *
            (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M'
        = ∑ M ∈ (unprunedDP sched s).support,
          prunedDP sched keep s M *
            (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' := by
            apply Finset.sum_subset hsub
            intro M _ hnot
            rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
      _ = ∑ M ∈ (unprunedDP sched s).support,
          unprunedDP sched s M *
            (rawTransitions (sched.stepInfo s) (sched.newSig s) M).count M' :=
          Finset.sum_congr rfl hterm_eq

/-- At the final step `m`, the pruned DP equals the exact forest count on every valid terminal `M`. -/
theorem prunedDP_terminal_eq_forestCount {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hadj_symm : ∀ u v, adj u v ↔ adj v u)
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (keep : ℕ → Multiset (α × α) → Bool)
    (hkeep : ∀ s ≤ m, ∀ M, AllSigsInImage sched s M →
      CanReach sched termValid s M → keep s M = true)
    (M : Multiset (α × α)) (hM : termValid M) :
    prunedDP sched keep m M = forestCount sched m M := by
  rw [← unprunedDP_eq_forestCount hadj_symm sched m le_rfl M]
  by_cases h0 : unprunedDP sched m M = 0
  · have hle := prunedDP_le_unprunedDP sched keep m M
    omega
  · exact prunedDP_eq_unprunedDP_of_canReach hadj_symm sched termValid keep hkeep
      m le_rfl M (allSigsInImage_of_unprunedDP_ne_zero hadj_symm sched le_rfl h0)
      (CanReach.done M hM)

/-! ### Exact Dead-State Pruning Invariants -/

noncomputable def countPredHead {α : Type*} (P : α → Prop) [DecidablePred P]
    (M : Multiset (α × α)) : ℕ :=
  (M.filter (fun p => P p.1)).card

noncomputable def countPredTail {α : Type*} (P : α → Prop) [DecidablePred P]
    (M : Multiset (α × α)) : ℕ :=
  (M.filter (fun p => P p.2)).card

noncomputable def countHead {α : Type*} [DecidableEq α] (dead : α) (M : Multiset (α × α)) : ℕ :=
  countPredHead (fun a => a = dead) M

noncomputable def countTail {α : Type*} [DecidableEq α] (dead : α) (M : Multiset (α × α)) : ℕ :=
  countPredTail (fun a => a = dead) M

noncomputable def IsValidTerminal {α : Type*} [DecidableEq α] (dead : α) (M : Multiset (α × α)) : Prop :=
  countHead dead M ≤ 1 ∧ countTail dead M ≤ 1 ∧ ((dead, dead) ∈ M → M.card = 1)

instance instDecidablePredIsValidTerminal {α : Type*} [DecidableEq α] (dead : α) :
    DecidablePred (IsValidTerminal dead) := fun M => by
  unfold IsValidTerminal
  infer_instance

/-- Number of remaining steps `t ∈ [s, m)` satisfying a boolean step flag. -/
noncomputable def remFlagCount (flag : ℕ → Bool) (m s : ℕ) : ℕ :=
  ((Finset.Ico s m).filter (fun t => flag t = true)).card

/-- Kernel-reducible structural computation of `remFlagCount`. -/
noncomputable def remFlagCountAux (flag : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, k + 1 => (if flag s then 1 else 0) + remFlagCountAux flag (s + 1) k

noncomputable def remFlagCountNat (flag : ℕ → Bool) (m s : ℕ) : ℕ :=
  remFlagCountAux flag s (m - s)

theorem remFlagCount_full (flag : ℕ → Bool) (m : ℕ) :
    remFlagCount flag m m = 0 := by
  simp [remFlagCount]

theorem remFlagCount_step (flag : ℕ → Bool) {m s : ℕ} (hs : s < m) :
    remFlagCount flag m s = remFlagCount flag m (s + 1) + (if flag s = true then 1 else 0) := by
  unfold remFlagCount
  have hico : Finset.Ico s m = insert s (Finset.Ico (s + 1) m) := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : s ∉ Finset.Ico (s + 1) m := by simp
  rw [hico, Finset.filter_insert]
  split_ifs with hflag
  · rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
  · omega

theorem remFlagCountNat_eq (flag : ℕ → Bool) (m s : ℕ) :
    remFlagCountNat flag m s = remFlagCount flag m s := by
  suffices h : ∀ k s, s + k = m → remFlagCountAux flag s k = remFlagCount flag m s by
    by_cases hle : s ≤ m
    · exact h (m - s) s (by omega)
    · have hsub : m - s = 0 := by omega
      unfold remFlagCountNat remFlagCount
      rw [hsub, remFlagCountAux]
      have hemp : Finset.Ico s m = ∅ := Finset.Ico_eq_empty (by omega)
      simp [hemp]
  intro k
  induction k with
  | zero =>
    intro s hs
    subst hs
    simp [remFlagCountAux, remFlagCount_full]
  | succ k ih =>
    intro s hs
    have hlt : s < m := by omega
    rw [remFlagCountAux, remFlagCount_step flag hlt, ih (s + 1) (by omega), Nat.add_comm]

theorem countPredHead_cons {α : Type*} (P : α → Prop) [DecidablePred P]
    (p : α × α) (R : Multiset (α × α)) :
    countPredHead P (p ::ₘ R) = (if P p.1 then 1 else 0) + countPredHead P R := by
  unfold countPredHead
  rw [Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

theorem countPredTail_cons {α : Type*} (P : α → Prop) [DecidablePred P]
    (p : α × α) (R : Multiset (α × α)) :
    countPredTail P (p ::ₘ R) = (if P p.2 then 1 else 0) + countPredTail P R := by
  unfold countPredTail
  rw [Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

theorem card_filter_le_of_imp {β : Type*} {P Q : β → Prop}
    [DecidablePred P] [DecidablePred Q] {R : Multiset β} (himp : ∀ x ∈ R, P x → Q x) :
    (R.filter P).card ≤ (R.filter Q).card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hsub : ∀ x ∈ s, P x → Q x := fun x hx => himp x (Multiset.mem_cons_of_mem hx)
    have ha := himp a (Multiset.mem_cons_self a s)
    have ih' := ih hsub
    rw [Multiset.filter_cons, Multiset.filter_cons]
    split_ifs with h1 h2 h2
    · simp; omega
    · exact False.elim (h2 (ha h1))
    · simp; omega
    · simp [ih']

theorem countPredHead_le_map_remap {α : Type*} {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] {info : α → Bool × α} {R : Multiset (α × α)}
    (hpres : ∀ p ∈ R, P p.1 → Q (info p.1).2) :
    countPredHead P R ≤ countPredHead Q (R.map (fun p => ((info p.1).2, (info p.2).2))) := by
  unfold countPredHead
  rw [Multiset.filter_map, Multiset.card_map]
  exact card_filter_le_of_imp hpres

theorem countPredTail_le_map_remap {α : Type*} {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] {info : α → Bool × α} {R : Multiset (α × α)}
    (hpres : ∀ p ∈ R, P p.2 → Q (info p.2).2) :
    countPredTail P R ≤ countPredTail Q (R.map (fun p => ((info p.1).2, (info p.2).2))) := by
  unfold countPredTail
  rw [Multiset.filter_map, Multiset.card_map]
  exact card_filter_le_of_imp hpres

/-- One-step deadline bound on `countPredHead` and `countPredTail`. -/
theorem countPred_step_le {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) {s : ℕ} (hs : s < m)
    (P : ℕ → α → Prop) [∀ t, DecidablePred (P t)] (canConsume : ℕ → Bool)
    (hpres : ∀ u ∈ prefixSet order s, P s (sched.sig s u) → P (s + 1) (sched.sig (s + 1) u))
    (hcons : ∀ u ∈ prefixSet order s, P s (sched.sig s u) → adj u (order ⟨s, hs⟩) →
      canConsume s = true)
    {M M' : Multiset (α × α)} (himg : AllSigsInImage sched s M)
    (hstep : M' ∈ rawTransitions (sched.stepInfo s) (sched.newSig s) M) :
    countPredHead (P s) M ≤ countPredHead (P (s + 1)) M' + (if canConsume s = true then 1 else 0) ∧
    countPredTail (P s) M ≤ countPredTail (P (s + 1)) M' + (if canConsume s = true then 1 else 0) := by
  have hpres_a : ∀ a, (∃ u ∈ prefixSet order s, sched.sig s u = a) →
      P s a → P (s + 1) (sched.stepInfo s a).2 := by
    rintro a ⟨u, hu, rfl⟩ hPa
    rw [sched.next_spec s hs u hu]
    exact hpres u hu hPa
  have hcons_a : ∀ a, (∃ u ∈ prefixSet order s, sched.sig s u = a) →
      P s a → (sched.stepInfo s a).1 = true → canConsume s = true := by
    rintro a ⟨u, hu, rfl⟩ hPa hadj
    exact hcons u hu hPa ((sched.adj_spec s hs u hu).mp hadj)
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, hadj, rfl⟩ | ⟨p, R, hpR, hadj, rfl⟩ |
      ⟨p, q, R, hpqR, hadj1, hadj2, rfl⟩
  · have hH := countPredHead_le_map_remap (info := sched.stepInfo s) (R := M)
      (fun p hp => hpres_a p.1 (himg p hp).1)
    have hT := countPredTail_le_map_remap (info := sched.stepInfo s) (R := M)
      (fun p hp => hpres_a p.2 (himg p hp).2)
    rw [countPredHead_cons, countPredTail_cons]
    constructor <;> omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p R
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx
    have hH := countPredHead_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.1 (himg x (hRM x hx)).1)
    have hT := countPredTail_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.2 (himg x (hRM x hx)).2)
    have hpH : P s p.1 → P (s + 1) (sched.stepInfo s p.1).2 := hpres_a p.1 (himg p hpM).1
    have hpT : P s p.2 → canConsume s = true := fun h => hcons_a p.2 (himg p hpM).2 h hadj
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1
      · have h1' := hpH h1
        simp only [h1, h1', ↓reduceIte]
        omega
      · simp only [h1, ↓reduceIte]
        split_ifs <;> omega
    · by_cases h2 : P s p.2
      · have hc := hpT h2
        simp only [h2, hc, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h2, ↓reduceIte]
        split_ifs <;> omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p R
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx
    have hH := countPredHead_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.1 (himg x (hRM x hx)).1)
    have hT := countPredTail_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.2 (himg x (hRM x hx)).2)
    have hpH : P s p.1 → canConsume s = true := fun h => hcons_a p.1 (himg p hpM).1 h hadj
    have hpT : P s p.2 → P (s + 1) (sched.stepInfo s p.2).2 := hpres_a p.2 (himg p hpM).2
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1
      · have hc := hpH h1
        simp only [h1, hc, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h1, ↓reduceIte]
        split_ifs <;> omega
    · by_cases h2 : P s p.2
      · have h2' := hpT h2
        simp only [h2, h2', ↓reduceIte]
        omega
      · simp only [h2, ↓reduceIte]
        split_ifs <;> omega
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have hpM : p ∈ M := hEq ▸ Multiset.mem_cons_self p (q ::ₘ R)
    have hqM : q ∈ M := hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self q R)
    have hRM : ∀ x ∈ R, x ∈ M := fun x hx =>
      hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)
    have hH := countPredHead_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.1 (himg x (hRM x hx)).1)
    have hT := countPredTail_le_map_remap (info := sched.stepInfo s) (R := R)
      (fun x hx => hpres_a x.2 (himg x (hRM x hx)).2)
    have hpH : P s p.1 → P (s + 1) (sched.stepInfo s p.1).2 := hpres_a p.1 (himg p hpM).1
    have hqH : P s q.1 → canConsume s = true := fun h => hcons_a q.1 (himg q hqM).1 h hadj2
    have hpT : P s p.2 → canConsume s = true := fun h => hcons_a p.2 (himg p hpM).2 h hadj1
    have hqT : P s q.2 → P (s + 1) (sched.stepInfo s q.2).2 := hpres_a q.2 (himg q hqM).2
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredHead_cons,
      countPredTail_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1 <;> by_cases h2 : P s q.1
      · have hc := hqH h2
        have h1' := hpH h1
        simp only [h1, h2, h1', hc, ↓reduceIte]
        omega
      · have h1' := hpH h1
        simp only [h1, h2, h1', ↓reduceIte]
        omega
      · have hc := hqH h2
        simp only [h1, h2, hc, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> omega
    · by_cases h1 : P s p.2 <;> by_cases h2 : P s q.2
      · have hc := hpT h1
        have h2' := hqT h2
        simp only [h1, h2, h2', hc, ↓reduceIte]
        omega
      · have hc := hpT h1
        simp only [h1, h2, hc, ↓reduceIte]
        split_ifs <;> omega
      · have h2' := hqT h2
        simp only [h1, h2, h2', ↓reduceIte]
        omega
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> omega

/-- General deadline bound (covers BOTH `gs ≤ 1, ge ≤ 1` AND the `H_0` `#C_act` deadline bound). -/
theorem canReach_deadline_bound {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (P : ℕ → α → Prop) [∀ t, DecidablePred (P t)] (canConsume : ℕ → Bool) (B : ℕ)
    (hpres : ∀ s < m, ∀ u ∈ prefixSet order s,
      P s (sched.sig s u) → P (s + 1) (sched.sig (s + 1) u))
    (hcons : ∀ s (hs : s < m), ∀ u ∈ prefixSet order s,
      P s (sched.sig s u) → adj u (order ⟨s, hs⟩) → canConsume s = true)
    (hterm : ∀ M, AllSigsInImage sched m M → termValid M →
      countPredHead (P m) M ≤ B ∧ countPredTail (P m) M ≤ B)
    {s : ℕ} {M : Multiset (α × α)}
    (himg : AllSigsInImage sched s M) (hreach : CanReach sched termValid s M) :
    countPredHead (P s) M ≤ B + remFlagCount canConsume m s ∧
    countPredTail (P s) M ≤ B + remFlagCount canConsume m s := by
  induction hreach with
  | done M hval =>
    rw [remFlagCount_full, Nat.add_zero]
    exact hterm M himg hval
  | step s hs M M' hstep _ ih =>
    have himg' := allSigsInImage_step sched hs himg hstep
    have hih := ih himg'
    have h1 := countPred_step_le sched hs P canConsume (hpres s hs) (hcons s hs) himg hstep
    rw [remFlagCount_step canConsume hs]
    constructor <;> omega

/-- Pruning Rule: at most 1 dead head and at most 1 dead tail (`gs ≤ 1 ∧ ge ≤ 1`). -/
theorem canReach_dead_head_tail_le_one {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) (dead : α)
    (hdead : ∀ s < m, sched.stepInfo s dead = (false, dead))
    (hterm : ∀ M, termValid M → countHead dead M ≤ 1 ∧ countTail dead M ≤ 1)
    {s : ℕ} {M : Multiset (α × α)}
    (himg : AllSigsInImage sched s M) (hreach : CanReach sched termValid s M) :
    countHead dead M ≤ 1 ∧ countTail dead M ≤ 1 := by
  have h := canReach_deadline_bound sched termValid (fun _ a => a = dead) (fun _ => false) 1
    (fun s hs u hu heq => by
      have h1 := sched.next_spec s hs u hu
      rw [heq, hdead s hs] at h1
      exact h1.symm)
    (fun s hs u hu heq hadj => by
      have h1 := (sched.adj_spec s hs u hu).mpr hadj
      rw [heq, hdead s hs] at h1
      exact False.elim (Bool.false_ne_true h1))
    (fun M _ hval => hterm M hval)
    himg hreach
  have hzero : remFlagCount (fun _ => false) m s = 0 := by
    simp [remFlagCount]
  simpa [countHead, countTail, hzero] using h

/-- One-step persistence of `(dead, dead)` with `card ≥ 2`. -/
theorem dead_pair_step_persists {α : Type*} {info : α → Bool × α} {wft dead : α}
    (hdead : info dead = (false, dead))
    {M M' : Multiset (α × α)} (hmem : (dead, dead) ∈ M)
    (hstep : M' ∈ rawTransitions info wft M) :
    (dead, dead) ∈ M' ∧ 2 ≤ M'.card := by
  have hremap_dead : ((info dead).2, (info dead).2) = (dead, dead) := by simp [hdead]
  have hdead_false : (info dead).1 = false := by simp [hdead]
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, hadj, rfl⟩ | ⟨p, R, hpR, hadj, rfl⟩ |
      ⟨p, q, R, hpqR, hadj1, hadj2, rfl⟩
  · have hpos : 1 ≤ M.card := Multiset.card_pos_iff_exists_mem.mpr ⟨(dead, dead), hmem⟩
    refine ⟨Multiset.mem_cons_of_mem ?_, ?_⟩
    · exact Multiset.mem_map.mpr ⟨(dead, dead), hmem, hremap_dead⟩
    · simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpne : p ≠ (dead, dead) := by
      intro heq; rw [heq, hdead_false] at hadj; exact Bool.false_ne_true hadj
    have hmemR : (dead, dead) ∈ R := by
      rw [← hEq, Multiset.mem_cons] at hmem
      exact hmem.resolve_left (Ne.symm hpne)
    have hpos : 1 ≤ R.card := Multiset.card_pos_iff_exists_mem.mpr ⟨(dead, dead), hmemR⟩
    refine ⟨Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨(dead, dead), hmemR, hremap_dead⟩), ?_⟩
    simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hpne : p ≠ (dead, dead) := by
      intro heq; rw [heq, hdead_false] at hadj; exact Bool.false_ne_true hadj
    have hmemR : (dead, dead) ∈ R := by
      rw [← hEq, Multiset.mem_cons] at hmem
      exact hmem.resolve_left (Ne.symm hpne)
    have hpos : 1 ≤ R.card := Multiset.card_pos_iff_exists_mem.mpr ⟨(dead, dead), hmemR⟩
    refine ⟨Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨(dead, dead), hmemR, hremap_dead⟩), ?_⟩
    simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have hpne : p ≠ (dead, dead) := by
      intro heq; rw [heq, hdead_false] at hadj1; exact Bool.false_ne_true hadj1
    have hqne : q ≠ (dead, dead) := by
      intro heq; rw [heq, hdead_false] at hadj2; exact Bool.false_ne_true hadj2
    have hmemR : (dead, dead) ∈ R := by
      rw [← hEq, Multiset.mem_cons, Multiset.mem_cons] at hmem
      rcases hmem with heq | heq | hR
      · exact False.elim (hpne heq.symm)
      · exact False.elim (hqne heq.symm)
      · exact hR
    have hpos : 1 ≤ R.card := Multiset.card_pos_iff_exists_mem.mpr ⟨(dead, dead), hmemR⟩
    refine ⟨Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨(dead, dead), hmemR, hremap_dead⟩), ?_⟩
    simp only [Multiset.card_cons, Multiset.card_map]; omega

theorem canReach_not_dead_pair_ge_two {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) (dead : α)
    (hdead : ∀ s < m, sched.stepInfo s dead = (false, dead))
    (hterm : ∀ M, termValid M → (dead, dead) ∈ M → M.card = 1)
    {s : ℕ} {M : Multiset (α × α)}
    (hreach : CanReach sched termValid s M) :
    (dead, dead) ∈ M → 2 ≤ M.card → False := by
  induction hreach with
  | done M hval =>
    intro hmem hge
    have h1 := hterm M hval hmem
    omega
  | step s hs M M' hstep _ ih =>
    intro hmem _
    have hnext := dead_pair_step_persists (hdead s hs) hmem hstep
    exact ih hnext.1 hnext.2

/-- Pruning Rule: a `(dead, dead)` component can NEVER occur before `s = m` (and only with `card = 1` at `s = m`). -/
theorem canReach_dead_pair_only_final {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) (dead : α)
    (hdead : ∀ s < m, sched.stepInfo s dead = (false, dead))
    (hterm : ∀ M, termValid M → (dead, dead) ∈ M → M.card = 1)
    {s : ℕ} {M : Multiset (α × α)}
    (hreach : CanReach sched termValid s M) (hmem : (dead, dead) ∈ M) :
    s = m ∧ M.card = 1 := by
  cases hreach with
  | done _ hval => exact ⟨rfl, hterm M hval hmem⟩
  | step s hs M M' hstep hreach' =>
    have hnext := dead_pair_step_persists (hdead s hs) hmem hstep
    exact False.elim (canReach_not_dead_pair_ge_two sched termValid dead hdead hterm hreach'
      hnext.1 hnext.2)

/-- Pruning Rule (stronger): if valid terminal states forbid `(dead, dead)` completely,
    no completable state at any `s ≤ m` can contain `(dead, dead)`. -/
theorem canReach_no_dead_pair {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop) (dead : α)
    (hdead : ∀ s < m, sched.stepInfo s dead = (false, dead))
    (hterm : ∀ M, termValid M → (dead, dead) ∉ M)
    {s : ℕ} {M : Multiset (α × α)}
    (hreach : CanReach sched termValid s M) :
    (dead, dead) ∉ M := by
  induction hreach with
  | done M hval => exact hterm M hval
  | step s hs M M' hstep _ ih =>
    intro hmem
    exact ih (dead_pair_step_persists (hdead s hs) hmem hstep).1

/-- One-step component count change: drops by at most 1; increases by 1 when no earlier neighbors exist. -/
theorem rawTransitions_card_step {α : Type*} {info : α → Bool × α} {wft : α}
    {M M' : Multiset (α × α)} (hstep : M' ∈ rawTransitions info wft M) :
    M.card ≤ M'.card + 1 := by
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, _, rfl⟩ | ⟨p, R, hpR, _, rfl⟩ |
      ⟨p, q, R, hpqR, _, _, rfl⟩
  · simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectOne_mem_spec hpR
    rw [← hEq]; simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectOne_mem_spec hpR
    rw [← hEq]; simp only [Multiset.card_cons, Multiset.card_map]; omega
  · have hEq := multisetSelectTwo_mem_spec hpqR
    rw [← hEq]; simp only [Multiset.card_cons, Multiset.card_map]; omega

theorem rawTransitions_card_forced_add {α : Type*} {info : α → Bool × α} {wft : α}
    {M M' : Multiset (α × α)}
    (hno : ∀ p ∈ M, (info p.1).1 = false ∧ (info p.2).1 = false)
    (hstep : M' ∈ rawTransitions info wft M) :
    M'.card = M.card + 1 := by
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, hadj, rfl⟩ | ⟨p, R, hpR, hadj, rfl⟩ |
      ⟨p, q, R, hpqR, hadj1, _, rfl⟩
  · simp only [Multiset.card_cons, Multiset.card_map]
  · have hEq := multisetSelectOne_mem_spec hpR
    have h0 := (hno p (hEq ▸ Multiset.mem_cons_self p R)).2
    rw [h0] at hadj; exact False.elim (Bool.false_ne_true hadj)
  · have hEq := multisetSelectOne_mem_spec hpR
    have h0 := (hno p (hEq ▸ Multiset.mem_cons_self p R)).1
    rw [h0] at hadj; exact False.elim (Bool.false_ne_true hadj)
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have h0 := (hno p (hEq ▸ Multiset.mem_cons_self p (q ::ₘ R))).2
    rw [h0] at hadj1; exact False.elim (Bool.false_ne_true hadj1)

/-- Pruning Rule: forced-isolated component count bound (`M.card + 2 * fut_must_add ≤ maxTerm + (m - s)`). -/
theorem canReach_card_bound {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : SigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (noEarlierNbr : ℕ → Bool) (maxTermComps : ℕ)
    (hno : ∀ s (hs : s < m), noEarlierNbr s = true →
      ∀ u ∈ prefixSet order s, ¬ adj u (order ⟨s, hs⟩))
    (hterm : ∀ M, termValid M → M.card ≤ maxTermComps)
    {s : ℕ} {M : Multiset (α × α)}
    (himg : AllSigsInImage sched s M) (hreach : CanReach sched termValid s M) :
    M.card + 2 * remFlagCount noEarlierNbr m s ≤ maxTermComps + (m - s) := by
  induction hreach with
  | done M hval =>
    rw [remFlagCount_full, Nat.sub_self]
    have := hterm M hval
    omega
  | step s hs M M' hstep _ ih =>
    have himg' := allSigsInImage_step sched hs himg hstep
    have hih := ih himg'
    rw [remFlagCount_step noEarlierNbr hs]
    by_cases hflag : noEarlierNbr s = true
    · have hnoM : ∀ p ∈ M,
          (sched.stepInfo s p.1).1 = false ∧ (sched.stepInfo s p.2).1 = false := by
        intro p hp
        rcases himg p hp with ⟨⟨u, hu, huEq⟩, ⟨v, hv, hvEq⟩⟩
        constructor
        · rw [← huEq]
          cases hb : (sched.stepInfo s (sched.sig s u)).1 with
          | false => rfl
          | true => exact False.elim (hno s hs hflag u hu ((sched.adj_spec s hs u hu).mp hb))
        · rw [← hvEq]
          cases hb : (sched.stepInfo s (sched.sig s v)).1 with
          | false => rfl
          | true => exact False.elim (hno s hs hflag v hv ((sched.adj_spec s hs v hv).mp hb))
      have hcard := rawTransitions_card_forced_add hnoM hstep
      simp only [hflag, ↓reduceIte]
      omega
    · have hcard := rawTransitions_card_step hstep
      simp [hflag]
      omega

end DeadStatePruning

/-! ## Section 6: Computable Sorted-List Executable DP and Soundness Bridge -/

section ComputableListDP

/-- Executable list-level raw transitions matching `rawTransitions` up to multiset coercion. -/
noncomputable def rawTransitionsList {α : Type*} (info : α → Bool × α) (wft : α)
    (l : List (α × α)) : List (List (α × α)) :=
  let remap : α × α → α × α := fun p => ((info p.1).2, (info p.2).2)
  ((wft, wft) :: l.map remap) ::
  (((selectOne l).filter (fun p => (info p.1.2).1)).map
      (fun p => ((info p.1.1).2, wft) :: p.2.map remap) ++
   ((selectOne l).filter (fun p => (info p.1.1).1)).map
      (fun p => (wft, (info p.1.2).2) :: p.2.map remap) ++
   ((selectOrderedTwo l).filter (fun p => (info p.1.2).1 && (info p.2.1.1).1)).map
      (fun p => ((info p.1.1).2, (info p.2.1.2).2) :: p.2.2.map remap))

theorem rawTransitionsList_coe {α : Type*} (info : α → Bool × α) (wft : α)
    (l : List (α × α)) :
    Multiset.ofList ((rawTransitionsList info wft l).map Multiset.ofList) =
      rawTransitions info wft (Multiset.ofList l) := by
  unfold rawTransitionsList rawTransitions
  dsimp only
  rw [List.map_cons, ← Multiset.cons_coe, List.map_append, List.map_append,
    ← Multiset.coe_add, ← Multiset.coe_add]
  have h0 :
      (Multiset.ofList ((wft, wft) :: l.map (fun p => ((info p.1).2, (info p.2).2)))) ::ₘ
      (Multiset.ofList (List.map Multiset.ofList
          (List.map (fun p => ((info p.1.1).2, wft) :: p.2.map (fun p => ((info p.1).2, (info p.2).2)))
            (List.filter (fun p => (info p.1.2).1) (selectOne l)))) +
       Multiset.ofList (List.map Multiset.ofList
          (List.map (fun p => (wft, (info p.1.2).2) :: p.2.map (fun p => ((info p.1).2, (info p.2).2)))
            (List.filter (fun p => (info p.1.1).1) (selectOne l)))) +
       Multiset.ofList (List.map Multiset.ofList
          (List.map (fun p => ((info p.1.1).2, (info p.2.1.2).2) :: p.2.2.map (fun p => ((info p.1).2, (info p.2).2)))
            (List.filter (fun p => (info p.1.2).1 && (info p.2.1.1).1) (selectOrderedTwo l))))) =
      ({((wft, wft) ::ₘ (Multiset.ofList l).map (fun p => ((info p.1).2, (info p.2).2)))} :
        Multiset (Multiset (α × α))) +
      Multiset.ofList (List.map Multiset.ofList
          (List.map (fun p => ((info p.1.1).2, wft) :: p.2.map (fun p => ((info p.1).2, (info p.2).2)))
            (List.filter (fun p => (info p.1.2).1) (selectOne l)))) +
      Multiset.ofList (List.map Multiset.ofList
          (List.map (fun p => (wft, (info p.1.2).2) :: p.2.map (fun p => ((info p.1).2, (info p.2).2)))
            (List.filter (fun p => (info p.1.1).1) (selectOne l)))) +
      Multiset.ofList (List.map Multiset.ofList
          (List.map (fun p => ((info p.1.1).2, (info p.2.1.2).2) :: p.2.2.map (fun p => ((info p.1).2, (info p.2).2)))
            (List.filter (fun p => (info p.1.2).1 && (info p.2.1.1).1) (selectOrderedTwo l)))) := by
    rw [← Multiset.singleton_add, add_assoc, add_assoc]
    rfl
  rw [h0]
  congr 1
  · congr 1
    · congr 1
      rw [multisetSelectOne_coe, Multiset.filter_coe, Multiset.map_coe, List.filter_map,
        List.map_map, List.map_map]
      congr 1
    · rw [multisetSelectOne_coe, Multiset.filter_coe, Multiset.map_coe, List.filter_map,
        List.map_map, List.map_map]
      congr 1
  · rw [multisetSelectTwo_coe, Multiset.filter_coe, Multiset.map_coe, List.filter_map,
      List.map_map, List.map_map]
    congr 1

/-- Interpret an association list of `(stateList, weight)` pairs as a function on multisets. -/
noncomputable def evalDist {α : Type*} [DecidableEq α]
    (d : List (List (α × α) × ℕ)) (M : Multiset (α × α)) : ℕ :=
  (d.map (fun sw => if (sw.1 : Multiset (α × α)) = M then sw.2 else 0)).sum

@[simp]
theorem evalDist_nil {α : Type*} [DecidableEq α] (M : Multiset (α × α)) :
    evalDist ([] : List (List (α × α) × ℕ)) M = 0 := rfl

@[simp]
theorem evalDist_cons {α : Type*} [DecidableEq α]
    (sw : List (α × α) × ℕ) (rest : List (List (α × α) × ℕ)) (M : Multiset (α × α)) :
    evalDist (sw :: rest) M =
      (if (sw.1 : Multiset (α × α)) = M then sw.2 else 0) + evalDist rest M := rfl

theorem evalDist_append {α : Type*} [DecidableEq α]
    (d₁ d₂ : List (List (α × α) × ℕ)) (M : Multiset (α × α)) :
    evalDist (d₁ ++ d₂) M = evalDist d₁ M + evalDist d₂ M := by
  simp [evalDist, List.map_append, List.sum_append]

theorem evalDist_flatMap {α β : Type*} [DecidableEq α]
    (l : List β) (f : β → List (List (α × α) × ℕ)) (M : Multiset (α × α)) :
    evalDist (l.flatMap f) M = (l.map (fun x => evalDist (f x) M)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, evalDist_append, List.map_cons, List.sum_cons, ih]

theorem evalDist_perm {α : Type*} [DecidableEq α]
    {d₁ d₂ : List (List (α × α) × ℕ)} (h : d₁.Perm d₂) (M : Multiset (α × α)) :
    evalDist d₁ M = evalDist d₂ M :=
  (h.map _).sum_eq

/-- Structurally recursive adjacent-key merger (kernel-reducible under `decide +kernel`). -/
noncomputable def mergeAdjacentAux {K : Type*} [DecidableEq K] (k : K) (w : ℕ) :
    List (K × ℕ) → List (K × ℕ)
  | [] => [(k, w)]
  | (k', w') :: rest =>
      if k = k' then mergeAdjacentAux k (w + w') rest
      else (k, w) :: mergeAdjacentAux k' w' rest

noncomputable def mergeAdjacent {K : Type*} [DecidableEq K] : List (K × ℕ) → List (K × ℕ)
  | [] => []
  | (k, w) :: rest => mergeAdjacentAux k w rest

theorem evalDist_mergeAdjacentAux {α : Type*} [DecidableEq α]
    (rest : List (List (α × α) × ℕ)) (k : List (α × α)) (w : ℕ) (M : Multiset (α × α)) :
    evalDist (mergeAdjacentAux k w rest) M =
      (if (k : Multiset (α × α)) = M then w else 0) + evalDist rest M := by
  induction rest generalizing k w with
  | nil => simp [mergeAdjacentAux]
  | cons y tail ih =>
    rcases y with ⟨k', w'⟩
    unfold mergeAdjacentAux
    by_cases heq : k = k'
    · subst heq
      simp only [↓reduceIte, ih, evalDist_cons]
      split_ifs <;> omega
    · simp only [heq, ↓reduceIte, evalDist_cons, ih]

theorem evalDist_mergeAdjacent {α : Type*} [DecidableEq α]
    (d : List (List (α × α) × ℕ)) (M : Multiset (α × α)) :
    evalDist (mergeAdjacent d) M = evalDist d M := by
  cases d with
  | nil => rfl
  | cons x rest =>
    rcases x with ⟨k, w⟩
    exact evalDist_mergeAdjacentAux rest k w M

theorem evalDist_filter_ne_zero {α : Type*} [DecidableEq α]
    (d : List (List (α × α) × ℕ)) (M : Multiset (α × α)) :
    evalDist (d.filter (fun sw => sw.2 != 0)) M = evalDist d M := by
  induction d with
  | nil => rfl
  | cons sw rest ih =>
    rcases sw with ⟨st, w⟩
    by_cases hw : w = 0
    · subst hw
      simp [evalDist_cons, ih]
    · simp [hw, evalDist_cons, ih]

/-- Structurally recursive O(n log n) bottom-up merge sort (kernel-reducible under `decide +kernel`). -/
noncomputable def mergeSortedAux {β : Type*} (le : β → β → Bool) (x : β) (xs : List β)
    (recXs : List β → List β) : List β → List β
  | [] => x :: xs
  | y :: ys => if le x y then x :: recXs (y :: ys) else y :: mergeSortedAux le x xs recXs ys

noncomputable def mergeSorted {β : Type*} (le : β → β → Bool) : List β → List β → List β
  | [], ys => ys
  | x :: xs, ys => mergeSortedAux le x xs (mergeSorted le xs) ys

noncomputable def addRun {β : Type*} (le : β → β → Bool) (run : List β) : List (List β) → List (List β)
  | [] => [run]
  | [] :: stack => run :: stack
  | r :: stack => [] :: addRun le (mergeSorted le r run) stack

noncomputable def mergeAllRuns {β : Type*} (le : β → β → Bool) : List (List β) → List β
  | [] => []
  | r :: stack => mergeSorted le r (mergeAllRuns le stack)

noncomputable def structMergeSort {β : Type*} (le : β → β → Bool) (l : List β) : List β :=
  mergeAllRuns le (l.foldl (fun stack x => addRun le [x] stack) [])

theorem mergeSortedAux_perm {β : Type*} (le : β → β → Bool) (x : β) (xs : List β)
    (recXs : List β → List β) (hrec : ∀ zs, (recXs zs).Perm (xs ++ zs)) (ys : List β) :
    (mergeSortedAux le x xs recXs ys).Perm (x :: (xs ++ ys)) := by
  induction ys with
  | nil => simp [mergeSortedAux]
  | cons y ys ih =>
    unfold mergeSortedAux
    split_ifs
    · exact List.Perm.cons x (hrec (y :: ys))
    · exact (List.Perm.cons y ih).trans
        (by
          have h1 : (y :: x :: (xs ++ ys)).Perm (x :: y :: (xs ++ ys)) := List.Perm.swap x y _
          have h2 : (y :: (xs ++ ys)).Perm (xs ++ y :: ys) := List.perm_middle.symm
          exact h1.trans (List.Perm.cons x h2))

theorem mergeSorted_perm {β : Type*} (le : β → β → Bool) (xs ys : List β) :
    (mergeSorted le xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeSorted]
  | cons x xs ih =>
    exact mergeSortedAux_perm le x xs (mergeSorted le xs) ih ys

theorem addRun_perm {β : Type*} (le : β → β → Bool) (run : List β) (stack : List (List β)) :
    (addRun le run stack).flatten.Perm (run ++ stack.flatten) := by
  induction stack generalizing run with
  | nil => simp [addRun]
  | cons r rest ih =>
    cases r with
    | nil => simp [addRun]
    | cons a as =>
      simp only [addRun, List.flatten_cons, List.nil_append]
      have h1 := ih (mergeSorted le (a :: as) run)
      have h2 := mergeSorted_perm le (a :: as) run
      have h3 : (run ++ ((a :: as) ++ rest.flatten)).Perm (((a :: as) ++ run) ++ rest.flatten) := by
        rw [← List.append_assoc]
        exact List.Perm.append_right rest.flatten (List.perm_append_comm)
      exact h1.trans ((List.Perm.append_right rest.flatten h2).trans h3.symm)

theorem mergeAllRuns_perm {β : Type*} (le : β → β → Bool) (stack : List (List β)) :
    (mergeAllRuns le stack).Perm stack.flatten := by
  induction stack with
  | nil => simp [mergeAllRuns]
  | cons r rest ih =>
    simp only [mergeAllRuns, List.flatten_cons]
    exact (mergeSorted_perm le r (mergeAllRuns le rest)).trans (List.Perm.append_left r ih)

theorem foldl_addRun_perm {β : Type*} (le : β → β → Bool)
    (l : List β) (stack : List (List β)) :
    (l.foldl (fun st x => addRun le [x] st) stack).flatten.Perm (l ++ stack.flatten) := by
  induction l generalizing stack with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.cons_append]
    have h1 := ih (addRun le [x] stack)
    have h2 := addRun_perm le [x] stack
    exact h1.trans ((List.Perm.append_left xs h2).trans List.perm_middle)

theorem structMergeSort_perm {β : Type*} (le : β → β → Bool) (l : List β) :
    (structMergeSort le l).Perm l := by
  unfold structMergeSort
  have h := (mergeAllRuns_perm le _).trans (foldl_addRun_perm le l [])
  simpa using h

/-- Concrete lexicographic comparator on `ℕ × ℕ` pairs and `List (ℕ × ℕ)` states. -/
noncomputable def pairLeNat (p q : ℕ × ℕ) : Bool :=
  decide (p.1 < q.1) || (decide (p.1 = q.1) && decide (p.2 ≤ q.2))

noncomputable def stateLeNat : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, q :: qs =>
      if p = q then stateLeNat ps qs else pairLeNat p q

noncomputable def canonStateNat (st : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  structMergeSort pairLeNat st

theorem canonStateNat_perm (st : List (ℕ × ℕ)) : (canonStateNat st).Perm st :=
  structMergeSort_perm pairLeNat st

noncomputable def compactDistNat (d : List (List (ℕ × ℕ) × ℕ)) : List (List (ℕ × ℕ) × ℕ) :=
  (mergeAdjacent (structMergeSort (fun a b => stateLeNat a.1 b.1) d)).filter (fun sw => sw.2 != 0)

theorem evalDist_compactDistNat (d : List (List (ℕ × ℕ) × ℕ)) (M : Multiset (ℕ × ℕ)) :
    evalDist (compactDistNat d) M = evalDist d M := by
  unfold compactDistNat
  rw [evalDist_filter_ne_zero, evalDist_mergeAdjacent]
  exact evalDist_perm (structMergeSort_perm _ d) M

/-- One step of the computable list-based pruned DP. -/
noncomputable def stepDistList {α : Type*}
    (info : α → Bool × α) (wft : α)
    (keepList : List (α × α) → Bool)
    (canon : List (α × α) → List (α × α))
    (compact : List (List (α × α) × ℕ) → List (List (α × α) × ℕ))
    (d : List (List (α × α) × ℕ)) : List (List (α × α) × ℕ) :=
  compact <| d.flatMap fun sw =>
    ((rawTransitionsList info wft sw.1).filter keepList).map fun st' => (canon st', sw.2)

/-- Iterated computable list-based pruned DP from step `0` to `s`. -/
noncomputable def runDPList {α : Type*}
    (stepInfo : ℕ → α → Bool × α) (newSig : ℕ → α)
    (keepList : ℕ → List (α × α) → Bool)
    (canon : List (α × α) → List (α × α))
    (compact : List (List (α × α) × ℕ) → List (List (α × α) × ℕ)) :
    ℕ → List (List (α × α) × ℕ)
  | 0 => if keepList 0 [] then [([], 1)] else []
  | s + 1 => stepDistList (stepInfo s) (newSig s) (keepList (s + 1)) canon compact
      (runDPList stepInfo newSig keepList canon compact s)

theorem evalDist_weighted_sum_finset {α : Type*} [DecidableEq α]
    (d : List (List (α × α) × ℕ)) (g : Multiset (α × α) → ℕ)
    (S : Finset (Multiset (α × α)))
    (hS : ∀ sw ∈ d, (sw.1 : Multiset (α × α)) ∈ S) :
    (d.map (fun sw => sw.2 * g (sw.1 : Multiset (α × α)))).sum =
      ∑ M ∈ S, evalDist d M * g M := by
  induction d with
  | nil => simp
  | cons sw rest ih =>
    have hsw : (sw.1 : Multiset (α × α)) ∈ S := hS sw (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, (x.1 : Multiset (α × α)) ∈ S := fun x hx =>
      hS x (List.mem_cons_of_mem sw hx)
    simp only [List.map_cons, List.sum_cons, evalDist_cons, add_mul, Finset.sum_add_distrib]
    rw [ih hrest]
    congr 1
    have hite :
        (∑ M ∈ S, (if (sw.1 : Multiset (α × α)) = M then sw.2 else 0) * g M) =
        ∑ M ∈ S, if (sw.1 : Multiset (α × α)) = M then sw.2 * g M else 0 := by
      apply Finset.sum_congr rfl
      intro M _
      split_ifs <;> simp
    rw [hite, Finset.sum_ite_eq S (sw.1 : Multiset (α × α)) (fun M => sw.2 * g M)]
    simp [hsw]

theorem evalDist_weighted_sum {α : Type*} [DecidableEq α]
    (d : List (List (α × α) × ℕ)) (prev : Multiset (α × α) →₀ ℕ)
    (hprev : ∀ M, evalDist d M = prev M) (g : Multiset (α × α) → ℕ) :
    (d.map (fun sw => sw.2 * g (sw.1 : Multiset (α × α)))).sum =
      ∑ M ∈ prev.support, prev M * g M := by
  let S : Finset (Multiset (α × α)) :=
    prev.support ∪ (d.map (fun sw => (sw.1 : Multiset (α × α)))).toFinset
  have hS : ∀ sw ∈ d, (sw.1 : Multiset (α × α)) ∈ S := fun sw hsw =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨sw, hsw, rfl⟩))
  rw [evalDist_weighted_sum_finset d g S hS]
  have hcongr : ∑ M ∈ S, evalDist d M * g M = ∑ M ∈ S, prev M * g M :=
    Finset.sum_congr rfl (fun M _ => by rw [hprev M])
  rw [hcongr]
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro M _ hnot
  rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

theorem evalDist_map_const_weight {α : Type*} [DecidableEq α]
    (l : List (List (α × α))) (w : ℕ)
    (canon : List (α × α) → List (α × α)) (hcanon : ∀ st, (canon st).Perm st)
    (M : Multiset (α × α)) :
    evalDist (l.map (fun st => (canon st, w))) M =
      w * ((Multiset.ofList (l.map Multiset.ofList)).count M) := by
  induction l with
  | nil => simp
  | cons st rest ih =>
    simp only [List.map_cons, evalDist_cons, ih]
    have hcoe : (canon st : Multiset (α × α)) = Multiset.ofList st :=
      Multiset.coe_eq_coe.mpr (hcanon st)
    rw [hcoe]
    change (if Multiset.ofList st = M then w else 0) +
        w * (Multiset.ofList (rest.map Multiset.ofList)).count M =
      w * (Multiset.ofList st ::ₘ Multiset.ofList (rest.map Multiset.ofList)).count M
    rw [Multiset.count_cons]
    by_cases h : Multiset.ofList st = M
    · subst h
      simp [Nat.mul_add, Nat.add_comm]
    · simp [h, Ne.symm h]

theorem evalDist_stepDistList {α : Type*} [DecidableEq α]
    (info : α → Bool × α) (wft : α)
    (keepList : List (α × α) → Bool) (keep : Multiset (α × α) → Bool)
    (hkeep : ∀ l, keepList l = keep (l : Multiset (α × α)))
    (canon : List (α × α) → List (α × α)) (hcanon : ∀ l, (canon l).Perm l)
    (compact : List (List (α × α) × ℕ) → List (List (α × α) × ℕ))
    (hcompact : ∀ d M, evalDist (compact d) M = evalDist d M)
    (d : List (List (α × α) × ℕ)) (prev : Multiset (α × α) →₀ ℕ)
    (hprev : ∀ M, evalDist d M = prev M) (M' : Multiset (α × α)) :
    evalDist (stepDistList info wft keepList canon compact d) M' =
      filterDist keep (stepDist info wft prev) M' := by
  unfold stepDistList
  rw [hcompact, evalDist_flatMap, filterDist_apply, stepDist_apply]
  have hinner : ∀ sw : List (α × α) × ℕ,
      evalDist (((rawTransitionsList info wft sw.1).filter keepList).map
          (fun st' => (canon st', sw.2))) M' =
        if keep M' = true then
          sw.2 * (rawTransitions info wft (sw.1 : Multiset (α × α))).count M'
        else 0 := by
    intro sw
    rw [evalDist_map_const_weight _ _ canon hcanon M']
    have hfilt' :
        Multiset.ofList (((rawTransitionsList info wft sw.1).filter keepList).map Multiset.ofList) =
          (rawTransitions info wft (Multiset.ofList sw.1)).filter (fun M => keep M = true) := by
      rw [← rawTransitionsList_coe, Multiset.filter_coe]
      congr 1
      have hcomm : ∀ l : List (List (α × α)),
          (l.filter keepList).map Multiset.ofList =
            (l.map Multiset.ofList).filter (fun M => decide (keep M = true)) := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons, List.map_cons, hkeep x, Bool.decide_eq_true]
          cases keep (Multiset.ofList x) <;> simp [ih]
      exact hcomm (rawTransitionsList info wft sw.1)
    rw [hfilt', Multiset.count_filter]
    split_ifs <;> simp
  have hmap :
      (d.map (fun sw => evalDist (((rawTransitionsList info wft sw.1).filter keepList).map
          (fun st' => (canon st', sw.2))) M')) =
      d.map (fun sw => if keep M' = true then
          sw.2 * (rawTransitions info wft (sw.1 : Multiset (α × α))).count M' else 0) :=
    List.map_congr_left (fun sw _ => hinner sw)
  rw [hmap]
  split_ifs with hk
  · exact evalDist_weighted_sum d prev hprev (fun M => (rawTransitions info wft M).count M')
  · simp

/-- Exact equivalence between the executable list DP and `prunedDP`. -/
theorem evalDist_runDPList_eq_prunedDP {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α)
    (keepList : ℕ → List (α × α) → Bool) (keep : ℕ → Multiset (α × α) → Bool)
    (hkeep : ∀ s l, keepList s l = keep s (l : Multiset (α × α)))
    (canon : List (α × α) → List (α × α)) (hcanon : ∀ l, (canon l).Perm l)
    (compact : List (List (α × α) × ℕ) → List (List (α × α) × ℕ))
    (hcompact : ∀ d M, evalDist (compact d) M = evalDist d M) :
    ∀ s M,
      evalDist (runDPList sched.stepInfo sched.newSig keepList canon compact s) M =
        prunedDP sched keep s M := by
  intro s
  induction s with
  | zero =>
    intro M
    unfold runDPList prunedDP
    rw [filterDist_apply, hkeep 0 []]
    change evalDist (if keep 0 0 then [([], 1)] else []) M = _
    by_cases hM : M = 0
    · subst hM
      rw [Finsupp.single_eq_same]
      split_ifs <;> simp
    · rw [Finsupp.single_eq_of_ne hM]
      split_ifs <;> simp [Ne.symm hM]
  | succ s ih =>
    intro M'
    unfold runDPList prunedDP
    exact evalDist_stepDistList (sched.stepInfo s) (sched.newSig s)
      (keepList (s + 1)) (keep (s + 1)) (hkeep (s + 1))
      canon hcanon compact hcompact _ (prunedDP sched keep s) ih M'

theorem weighted_sum_runDPList {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : SigSchedule adj order α)
    (keepList : ℕ → List (α × α) → Bool) (keep : ℕ → Multiset (α × α) → Bool)
    (hkeep : ∀ s l, keepList s l = keep s (l : Multiset (α × α)))
    (canon : List (α × α) → List (α × α)) (hcanon : ∀ l, (canon l).Perm l)
    (compact : List (List (α × α) × ℕ) → List (List (α × α) × ℕ))
    (hcompact : ∀ d M, evalDist (compact d) M = evalDist d M)
    (s : ℕ) (f : List (α × α) → ℕ) (fM : Multiset (α × α) → ℕ)
    (hf : ∀ l, f l = fM (l : Multiset (α × α))) :
    ((runDPList sched.stepInfo sched.newSig keepList canon compact s).map
        (fun sw => sw.2 * f sw.1)).sum =
      ∑ M ∈ (prunedDP sched keep s).support, prunedDP sched keep s M * fM M := by
  have hcongr :
      (runDPList sched.stepInfo sched.newSig keepList canon compact s).map
        (fun sw => sw.2 * f sw.1) =
      (runDPList sched.stepInfo sched.newSig keepList canon compact s).map
        (fun sw => sw.2 * fM (sw.1 : Multiset (α × α))) :=
    List.map_congr_left (fun sw _ => by rw [hf sw.1])
  rw [hcongr]
  exact evalDist_weighted_sum _ (prunedDP sched keep s)
    (evalDist_runDPList_eq_prunedDP sched keepList keep hkeep canon hcanon compact hcompact s) fM

end ComputableListDP

/-! ## Section 7: Instantiation 1 — Full Hamilton Paths (`postTag := 0`) -/

section FullHamiltonPaths

/-- A single directed `adj`-path visiting every vertex of `Fin m`. -/
noncomputable def FullHamiltonPath {m : ℕ} (adj : Fin m → Fin m → Prop) :=
  {p : DirPath adj // ∀ v : Fin m, v ∈ p.verts}

/-- 1-component linear forests on `Finset.univ` are in bijection with full Hamilton paths. -/
noncomputable def singleCompForestEquivPath {m : ℕ} (adj : Fin m → Fin m → Prop) :
    {F : LinearForest adj Finset.univ // F.paths.card = 1} ≃ FullHamiltonPath adj where
  toFun F :=
    let p := Classical.choose (Finset.card_eq_one.mp F.property)
    have hp : F.val.paths = {p} := Classical.choose_spec (Finset.card_eq_one.mp F.property)
    ⟨p, fun v => by
      rcases F.val.cover v (Finset.mem_univ v) with ⟨q, hq, hvq⟩
      rw [hp, Finset.mem_singleton] at hq
      exact hq ▸ hvq⟩
  invFun p :=
    ⟨{ paths := {p.val}
       pairwise_disjoint := fun a ha b hb hne => by
         rw [Finset.mem_singleton] at ha hb
         exact False.elim (hne (ha.trans hb.symm))
       subset_verts := fun _ _ v _ => Finset.mem_univ v
       cover := fun v _ => ⟨p.val, Finset.mem_singleton_self p.val, p.property v⟩ },
     Finset.card_singleton p.val⟩
  left_inv F := by
    apply Subtype.ext
    apply LinearForest.ext
    exact (Classical.choose_spec (Finset.card_eq_one.mp F.property)).symm
  right_inv p := by
    apply Subtype.ext
    dsimp only
    have hspec : ({p.val} : Finset (DirPath adj)) =
        {Classical.choose (Finset.card_eq_one.mp (Finset.card_singleton p.val))} :=
      Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton p.val))
    have hmem : p.val ∈ ({Classical.choose (Finset.card_eq_one.mp (Finset.card_singleton p.val))} :
        Finset (DirPath adj)) := hspec ▸ Finset.mem_singleton_self p.val
    exact (Finset.mem_singleton.mp hmem).symm

/-- Full Hamilton paths on `A179967Paths.Edge n` are in bijection with `HamiltonOrdering n`. -/
noncomputable def fullPathEquivHamilton (n : ℕ) :
    FullHamiltonPath (A179967Paths.Edge n) ≃ A179967Paths.HamiltonOrdering n where
  toFun p :=
    have hfin : p.val.verts.toFinset = Finset.univ := by
      ext v
      simp [p.property v]
    have hlen : p.val.verts.length = 2 * n + 9 := by
      have h1 := List.toFinset_card_of_nodup p.val.nodup
      rw [hfin, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    let f : A179967Paths.Vertex n → A179967Paths.Vertex n :=
      fun i => p.val.verts[i.val]'(by omega)
    have hinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff p.val.nodup).mp hij
    have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
    have hadj : A179967Paths.AdjacentOrdering n f := by
      intro k
      have hk : k.val + 1 < p.val.verts.length := by omega
      have hch := List.isChain_iff_getElem.mp p.val.chain k.val hk
      exact (A179967Paths.edge_symm n _ _).mp hch
    ⟨f, hbij, hadj⟩
  invFun path :=
    ⟨{ verts := A179967Paths.vertices path
       ne_nil := by
         intro hnil
         have hlen := A179967Paths.vertices_length path
         rw [hnil] at hlen
         simp at hlen
       nodup := A179967Paths.vertices_nodup path
       chain := A179967Paths.vertices_isChain path },
     A179967Paths.vertices_complete path⟩
  left_inv p := by
    apply Subtype.ext
    apply DirPath.ext
    have hfin : p.val.verts.toFinset = Finset.univ := by
      ext v
      simp [p.property v]
    have hlen : p.val.verts.length = 2 * n + 9 := by
      have h1 := List.toFinset_card_of_nodup p.val.nodup
      rw [hfin, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    apply List.ext_getElem
    · simp only [A179967Paths.vertices, List.length_ofFn, hlen]
    · intro i hi1 hi2
      simp only [A179967Paths.vertices, List.getElem_ofFn]
  right_inv path := by
    apply Subtype.ext
    funext i
    simp only [A179967Paths.vertices, List.getElem_ofFn, Fin.eta]

/-- 1-component linear forests on `Fin (2*n+9)` with `Edge n` are in bijection with `HamiltonOrdering n`. -/
noncomputable def fullForestEquivHamilton (n : ℕ) :
    {F : LinearForest (A179967Paths.Edge n) Finset.univ // F.paths.card = 1} ≃
      A179967Paths.HamiltonOrdering n :=
  (singleCompForestEquivPath (A179967Paths.Edge n)).trans (fullPathEquivHamilton n)

theorem edge_iff_nat (n : ℕ) (u v : A179967Paths.Vertex n) :
    A179967Paths.Edge n u v ↔ u.val + n < v.val ∨ v.val + n < u.val := by
  unfold A179967Paths.Edge
  rw [lt_abs]
  omega

theorem edge_irrefl (n : ℕ) (v : A179967Paths.Vertex n) : ¬ A179967Paths.Edge n v v := by
  rw [edge_iff_nat]
  omega

instance instDecidableRelEdge (n : ℕ) : DecidableRel (A179967Paths.Edge n) := fun u v =>
  decidable_of_iff (u.val + n < v.val ∨ v.val + n < u.val) (edge_iff_nat n u v).symm

/-- Exact count of Hamilton paths equals the final `{(0, 0)}` forest count for any schedule with `postTag := 0`. -/
theorem hamiltonCard_eq_forestCount (n : ℕ)
    (order : Equiv.Perm (A179967Paths.Vertex n))
    (sched : SigSchedule (A179967Paths.Edge n) order ℕ)
    (hfinal : ∀ v, sched.sig (2 * n + 9) v = 0) :
    Fintype.card (A179967Paths.HamiltonOrdering n) =
      forestCount sched (2 * n + 9) {(0, 0)} := by
  rw [← Fintype.card_congr (fullForestEquivHamilton n)]
  unfold forestCount
  refine Fintype.card_congr ?_
  let eCast := LinearForest.cast (adj := A179967Paths.Edge n) (prefixSet_full order)
  exact
    { toFun := fun ⟨F, hcard⟩ =>
        ⟨eCast.symm F, by
          rcases Finset.card_eq_one.mp hcard with ⟨p, hp⟩
          unfold forestProj
          change (F.paths.val.map (fun q => (sched.sig (2 * n + 9) q.head, sched.sig (2 * n + 9) q.tail))) = {(0, 0)}
          rw [hp]
          simp [hfinal]⟩
      invFun := fun ⟨F, hproj⟩ =>
        ⟨eCast F, by
          have hcard := congrArg Multiset.card hproj
          unfold forestProj at hcard
          rw [Multiset.card_map, Multiset.card_singleton] at hcard
          exact hcard⟩
      left_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.apply_symm_apply F)
      right_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.symm_apply_apply F) }

/-- List/Multiset count bridge lemmas for pruning predicates. -/
theorem countP_head_eq {α : Type*} (P : α → Prop) [DecidablePred P] (l : List (α × α)) :
    l.countP (fun p => decide (P p.1)) = countPredHead P (Multiset.ofList l) := by
  induction l with
  | nil => simp [countPredHead]
  | cons p ps ih =>
    change (p :: ps).countP (fun p => decide (P p.1)) =
      countPredHead P (p ::ₘ Multiset.ofList ps)
    rw [List.countP_cons, countPredHead_cons, ih]
    by_cases h : P p.1 <;> simp [h, Nat.add_comm]

theorem countP_tail_eq {α : Type*} (P : α → Prop) [DecidablePred P] (l : List (α × α)) :
    l.countP (fun p => decide (P p.2)) = countPredTail P (Multiset.ofList l) := by
  induction l with
  | nil => simp [countPredTail]
  | cons p ps ih =>
    change (p :: ps).countP (fun p => decide (P p.2)) =
      countPredTail P (p ::ₘ Multiset.ofList ps)
    rw [List.countP_cons, countPredTail_cons, ih]
    by_cases h : P p.2 <;> simp [h, Nat.add_comm]

/-- Standard sound dead-state pruning predicate for full Hamilton paths (`postTag := 0`). -/
noncomputable def fullPathKeep (m : ℕ) (noEarlierNbr : ℕ → Bool) (s : ℕ) (M : Multiset (ℕ × ℕ)) : Bool :=
  decide (countHead 0 M ≤ 1) &&
  decide (countTail 0 M ≤ 1) &&
  (if s = m then decide ((0, 0) ∈ M → M.card = 1) else decide ((0, 0) ∉ M)) &&
  decide (M.card + 2 * remFlagCount noEarlierNbr m s ≤ 1 + (m - s))

noncomputable def fullPathKeepList (m : ℕ) (noEarlierNbr : ℕ → Bool) (s : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  decide (l.countP (fun p => decide (p.1 = 0)) ≤ 1) &&
  decide (l.countP (fun p => decide (p.2 = 0)) ≤ 1) &&
  (if s = m then decide ((0, 0) ∈ l → l.length = 1) else decide ((0, 0) ∉ l)) &&
  decide (l.length + 2 * remFlagCountNat noEarlierNbr m s ≤ 1 + (m - s))

theorem fullPathKeepList_eq (m : ℕ) (noEarlierNbr : ℕ → Bool) (s : ℕ) (l : List (ℕ × ℕ)) :
    fullPathKeepList m noEarlierNbr s l = fullPathKeep m noEarlierNbr s (Multiset.ofList l) := by
  unfold fullPathKeepList fullPathKeep countHead countTail
  rw [countP_head_eq (P := fun a => a = 0), countP_tail_eq (P := fun a => a = 0),
    remFlagCountNat_eq]
  simp only [Multiset.mem_coe, Multiset.coe_card]
  rfl

/-- Kernel-reducible automatic detector for vertices with no earlier neighbors in `order`. -/
noncomputable def autoNoEarlierNbrAux {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (order : Equiv.Perm (Fin m)) (w : Fin m) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      (if hk : k < m then !decide (adj (order ⟨k, hk⟩) w) else true) &&
        autoNoEarlierNbrAux adj order w k

noncomputable def autoNoEarlierNbr {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (order : Equiv.Perm (Fin m)) (s : ℕ) : Bool :=
  if hs : s < m then
    autoNoEarlierNbrAux adj order (order ⟨s, hs⟩) s
  else false

theorem autoNoEarlierNbrAux_spec {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (order : Equiv.Perm (Fin m)) (w : Fin m) :
    ∀ k, autoNoEarlierNbrAux adj order w k = true →
      ∀ (i : ℕ), i < k → ∀ (him : i < m), ¬ adj (order ⟨i, him⟩) w
  | 0, _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, hflag, i, hi, him => by
    unfold autoNoEarlierNbrAux at hflag
    rw [Bool.and_eq_true] at hflag
    by_cases hik : i = k
    · subst hik
      have h1 := hflag.1
      simp only [him, ↓reduceDIte, Bool.not_eq_true', decide_eq_false_iff_not] at h1
      exact h1
    · have hik' : i < k := by omega
      exact autoNoEarlierNbrAux_spec adj order w k hflag.2 i hik' him

theorem autoNoEarlierNbr_spec {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (order : Equiv.Perm (Fin m)) (s : ℕ) (hs : s < m)
    (hflag : autoNoEarlierNbr adj order s = true) :
    ∀ u ∈ prefixSet order s, ¬ adj u (order ⟨s, hs⟩) := by
  unfold autoNoEarlierNbr at hflag
  simp only [hs, ↓reduceDIte] at hflag
  intro u hu
  have hlt : (order.symm u).val < s := (mem_prefixSet order s u).mp hu
  have h1 := autoNoEarlierNbrAux_spec adj order (order ⟨s, hs⟩) s hflag
    (order.symm u).val hlt (order.symm u).isLt
  simpa using h1

/-- Instantiation 1 (General Schedule): pruned multiset and list DP counts equal
    `Fintype.card (HamiltonOrdering n)` and `OMA.S_oeis_a179967.a n`. -/
theorem fullPathPrunedDP_eq_hamiltonCard (n : ℕ)
    (order : Equiv.Perm (A179967Paths.Vertex n))
    (sched : SigSchedule (A179967Paths.Edge n) order ℕ)
    (noEarlierNbr : ℕ → Bool)
    (hdead : ∀ s < 2 * n + 9, sched.stepInfo s 0 = (false, 0))
    (hfinal : ∀ v, sched.sig (2 * n + 9) v = 0)
    (hno : ∀ s (hs : s < 2 * n + 9), noEarlierNbr s = true →
      ∀ u ∈ prefixSet order s, ¬ A179967Paths.Edge n u (order ⟨s, hs⟩)) :
    prunedDP sched (fullPathKeep (2 * n + 9) noEarlierNbr) (2 * n + 9) {(0, 0)} =
      Fintype.card (A179967Paths.HamiltonOrdering n) := by
  let termValid : Multiset (ℕ × ℕ) → Prop := fun M => M = {(0, 0)}
  have hkeep : ∀ s ≤ 2 * n + 9, ∀ M, AllSigsInImage sched s M →
      CanReach sched termValid s M → fullPathKeep (2 * n + 9) noEarlierNbr s M = true := by
    intro s _ M himg hreach
    have hht := canReach_dead_head_tail_le_one sched termValid 0 hdead
      (fun M' hM' => by
        subst hM'
        simp [countHead, countTail, countPredHead, countPredTail, Multiset.filter_singleton])
      himg hreach
    have h00 : ∀ hmem : (0, 0) ∈ M, s = 2 * n + 9 ∧ M.card = 1 := fun hmem =>
      canReach_dead_pair_only_final sched termValid 0 hdead
        (fun M' hM' _ => by subst hM'; simp) hreach hmem
    have hcard := canReach_card_bound sched termValid noEarlierNbr 1 hno
      (fun M' hM' => by subst hM'; simp) himg hreach
    unfold fullPathKeep
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hht.1, hht.2⟩, ?_⟩, hcard⟩
    split_ifs with hsm
    · simp only [decide_eq_true_eq]
      intro hmem
      exact (h00 hmem).2
    · simp only [decide_eq_true_eq]
      intro hmem
      exact hsm (h00 hmem).1
  rw [hamiltonCard_eq_forestCount n order sched hfinal]
  exact prunedDP_terminal_eq_forestCount (A179967Paths.edge_symm n) sched termValid
    (fullPathKeep (2 * n + 9) noEarlierNbr) hkeep {(0, 0)} rfl

theorem fullPathListDP_eq_hamiltonCard (n : ℕ)
    (order : Equiv.Perm (A179967Paths.Vertex n))
    (sched : SigSchedule (A179967Paths.Edge n) order ℕ)
    (noEarlierNbr : ℕ → Bool)
    (hdead : ∀ s < 2 * n + 9, sched.stepInfo s 0 = (false, 0))
    (hfinal : ∀ v, sched.sig (2 * n + 9) v = 0)
    (hno : ∀ s (hs : s < 2 * n + 9), noEarlierNbr s = true →
      ∀ u ∈ prefixSet order s, ¬ A179967Paths.Edge n u (order ⟨s, hs⟩)) :
    ((runDPList sched.stepInfo sched.newSig (fullPathKeepList (2 * n + 9) noEarlierNbr)
        canonStateNat compactDistNat (2 * n + 9)).map
        (fun sw => if sw.1.length = 1 then sw.2 else 0)).sum =
      Fintype.card (A179967Paths.HamiltonOrdering n) := by
  trans ((runDPList sched.stepInfo sched.newSig (fullPathKeepList (2 * n + 9) noEarlierNbr)
      canonStateNat compactDistNat (2 * n + 9)).map
      (fun sw => sw.2 * (if sw.1.length = 1 then 1 else 0))).sum
  · apply congrArg List.sum
    apply List.map_congr_left
    intro sw _
    split_ifs <;> simp
  rw [weighted_sum_runDPList sched (fullPathKeepList (2 * n + 9) noEarlierNbr)
    (fullPathKeep (2 * n + 9) noEarlierNbr) (fullPathKeepList_eq (2 * n + 9) noEarlierNbr)
    canonStateNat canonStateNat_perm compactDistNat evalDist_compactDistNat
    (2 * n + 9) (fun l => if l.length = 1 then 1 else 0) (fun M => if M.card = 1 then 1 else 0)
    (fun l => by simp only [Multiset.coe_card]; rfl)]
  have honly : ∀ M ∈ (prunedDP sched (fullPathKeep (2 * n + 9) noEarlierNbr) (2 * n + 9)).support,
      M.card = 1 → M = {(0, 0)} := by
    intro M hM hcard1
    have hne : prunedDP sched (fullPathKeep (2 * n + 9) noEarlierNbr) (2 * n + 9) M ≠ 0 :=
      Finsupp.mem_support_iff.mp hM
    have hu : unprunedDP sched (2 * n + 9) M ≠ 0 := by
      have hle := prunedDP_le_unprunedDP sched (fullPathKeep (2 * n + 9) noEarlierNbr) (2 * n + 9) M
      omega
    have himg := allSigsInImage_of_unprunedDP_ne_zero (A179967Paths.edge_symm n) sched le_rfl hu
    rcases Multiset.card_eq_one.mp hcard1 with ⟨p, rfl⟩
    have hp := himg p (Multiset.mem_singleton_self p)
    rcases hp with ⟨⟨u, _, huEq⟩, ⟨v, _, hvEq⟩⟩
    have hp0 : p = (0, 0) := Prod.ext (by rw [← huEq, hfinal u]) (by rw [← hvEq, hfinal v])
    rw [hp0]
  rw [← fullPathPrunedDP_eq_hamiltonCard n order sched noEarlierNbr hdead hfinal hno]
  by_cases hmem : ({(0, 0)} : Multiset (ℕ × ℕ)) ∈
      (prunedDP sched (fullPathKeep (2 * n + 9) noEarlierNbr) (2 * n + 9)).support
  · rw [Finset.sum_eq_single ({(0, 0)} : Multiset (ℕ × ℕ))]
    · simp
    · intro M hM hne
      have hnc : M.card ≠ 1 := fun h1 => hne (honly M hM h1)
      simp [hnc]
    · intro habs; exact False.elim (habs hmem)
  · have h0 : prunedDP sched (fullPathKeep (2 * n + 9) noEarlierNbr) (2 * n + 9) {(0, 0)} = 0 :=
      Finsupp.notMem_support_iff.mp hmem
    rw [h0]
    apply Finset.sum_eq_zero
    intro M hM
    have hnc : M.card ≠ 1 := fun h1 => hmem (honly M hM h1 ▸ hM)
    simp [hnc]

/-- Ready-to-execute bitmask DP for full Hamilton paths of `A179967Paths.Edge n`. -/
noncomputable def fullPathBitDP (n : ℕ) (order : Equiv.Perm (A179967Paths.Vertex n)) : ℕ :=
  let sched := bitSigSchedule (A179967Paths.Edge n) order (fun _ => 0)
  let noNbr := autoNoEarlierNbr (A179967Paths.Edge n) order
  ((runDPList sched.stepInfo sched.newSig (fullPathKeepList (2 * n + 9) noNbr)
      canonStateNat compactDistNat (2 * n + 9)).map
      (fun sw => if sw.1.length = 1 then sw.2 else 0)).sum

theorem fullPathBitDP_eq_hamiltonCard (n : ℕ) (order : Equiv.Perm (A179967Paths.Vertex n)) :
    fullPathBitDP n order = Fintype.card (A179967Paths.HamiltonOrdering n) :=
  fullPathListDP_eq_hamiltonCard n order
    (bitSigSchedule (A179967Paths.Edge n) order (fun _ => 0))
    (autoNoEarlierNbr (A179967Paths.Edge n) order)
    (fun _ _ => bitStepInfo_zero)
    (fun v => by simp [bitSigSchedule, bitSig_full])
    (fun s hs hflag => autoNoEarlierNbr_spec (A179967Paths.Edge n) order s hs hflag)

theorem fullPathBitDP_eq_a (n : ℕ) (order : Equiv.Perm (A179967Paths.Vertex n)) :
    fullPathBitDP n order = OMA.S_oeis_a179967.a n := by
  rw [fullPathBitDP_eq_hamiltonCard, A179967Paths.count_eq_hamiltonOrderings]

end FullHamiltonPaths

/-! ## Section 8: Instantiation 2 — `H_0` 21-Vertex Cap Subgraph (`n ≥ 6`) -/

section H0CapSubgraph

/-- Adjacency relation of the 21-vertex cap subgraph `H_0 = U_L[7] ⊔ C_7[7] ⊔ V_R[7]`
    with `U_L = {0..6}`, `C_7 = {7..13}`, `V_R = {14..20}` and `U_L - V_R` edges omitted. -/
noncomputable def h0Adj (u v : Fin 21) : Prop :=
  (u.val < 7 ∧ 7 ≤ v.val ∧ v.val < 14 ∧ u.val ≤ v.val - 7) ∨
  (7 ≤ u.val ∧ u.val < 14 ∧ v.val < 7 ∧ v.val ≤ u.val - 7) ∨
  (7 ≤ u.val ∧ u.val < 14 ∧ 14 ≤ v.val ∧ u.val - 7 ≤ v.val - 14) ∨
  (14 ≤ u.val ∧ 7 ≤ v.val ∧ v.val < 14 ∧ v.val - 7 ≤ u.val - 14)

instance instDecidableRelH0Adj : DecidableRel h0Adj := by
  intro u v
  unfold h0Adj
  infer_instance

theorem h0Adj_symm (u v : Fin 21) : h0Adj u v ↔ h0Adj v u := by
  unfold h0Adj
  omega

theorem h0Adj_irrefl (v : Fin 21) : ¬ h0Adj v v := by
  unfold h0Adj
  omega

/-- Canonical embedding of `H_0` into `Fin (2 * n + 9)` for `n ≥ 6`:
    `U_L ↦ {0..6}`, `C_7 ↦ {n+1..n+7}`, `V_R ↦ {2n+2..2n+8}`. -/
noncomputable def h0Embed (n : ℕ) (_hn : 6 ≤ n) (u : Fin 21) : A179967Paths.Vertex n :=
  if h1 : u.val < 7 then ⟨u.val, by omega⟩
  else if h2 : u.val < 14 then ⟨n + 1 + (u.val - 7), by omega⟩
  else ⟨2 * n + 2 + (u.val - 14), by omega⟩

theorem h0Embed_injective (n : ℕ) (hn : 6 ≤ n) : Function.Injective (h0Embed n hn) := by
  intro u v huv
  unfold h0Embed at huv
  apply Fin.ext
  split_ifs at huv <;> simp only [Fin.mk.injEq] at huv <;> omega

theorem h0Adj_iff_edge (n : ℕ) (hn : 6 ≤ n) (u v : Fin 21) :
    h0Adj u v ↔
      A179967Paths.Edge n (h0Embed n hn u) (h0Embed n hn v) ∧
        ((7 ≤ u.val ∧ u.val < 14) ∨ (7 ≤ v.val ∧ v.val < 14)) := by
  unfold h0Adj h0Embed A179967Paths.Edge
  split_ifs <;> simp only [lt_abs] <;> omega

/-- Interleaved ordering `U_0, C_0, V_0, U_1, C_1, V_1, ..., U_6, C_6, V_6` of `H_0`. -/
noncomputable def h0Order : Equiv.Perm (Fin 21) where
  toFun i := ⟨7 * (i.val % 3) + i.val / 3, by omega⟩
  invFun j := ⟨3 * (j.val % 7) + j.val / 7, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv j := Fin.ext (by dsimp; omega)

/-- Post-`H_0` endpoint tag: `U_L ↦ 1`, `C_7 ↦ 0 (DEAD)`, `V_R ↦ 2`. -/
noncomputable def h0PostTag (v : Fin 21) : Fin 3 :=
  if v.val < 7 then 1 else if v.val < 14 then 0 else 2

/-- Directed 8-tuple state `(uu, uv, vu, vv, su, ut, sv, vt)` at the end of `H_0`. -/
structure Tuple8 where
  uu : ℕ
  uv : ℕ
  vu : ℕ
  vv : ℕ
  su : ℕ
  ut : ℕ
  sv : ℕ
  vt : ℕ

theorem Tuple8.ext {a b : Tuple8}
    (h1 : a.uu = b.uu) (h2 : a.uv = b.uv) (h3 : a.vu = b.vu) (h4 : a.vv = b.vv)
    (h5 : a.su = b.su) (h6 : a.ut = b.ut) (h7 : a.sv = b.sv) (h8 : a.vt = b.vt) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8
  rfl

instance instDecidableEqTuple8 : DecidableEq Tuple8 := fun a b =>
  decidable_of_iff
    (a.uu = b.uu ∧ a.uv = b.uv ∧ a.vu = b.vu ∧ a.vv = b.vv ∧
     a.su = b.su ∧ a.ut = b.ut ∧ a.sv = b.sv ∧ a.vt = b.vt)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => Tuple8.ext h1 h2 h3 h4 h5 h6 h7 h8,
     fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

noncomputable def Tuple8.Valid (t : Tuple8) : Prop :=
  t.su + t.sv ≤ 1 ∧ t.ut + t.vt ≤ 1

noncomputable def toTuple8 (M : Multiset (ℕ × ℕ)) : Tuple8 where
  uu := M.count (1, 1)
  uv := M.count (1, 2)
  vu := M.count (2, 1)
  vv := M.count (2, 2)
  su := M.count (0, 1)
  ut := M.count (1, 0)
  sv := M.count (0, 2)
  vt := M.count (2, 0)

noncomputable def toTuple8List (l : List (ℕ × ℕ)) : Tuple8 where
  uu := l.count (1, 1)
  uv := l.count (1, 2)
  vu := l.count (2, 1)
  vv := l.count (2, 2)
  su := l.count (0, 1)
  ut := l.count (1, 0)
  sv := l.count (0, 2)
  vt := l.count (2, 0)

theorem toTuple8List_eq (l : List (ℕ × ℕ)) :
    toTuple8List l = toTuple8 (Multiset.ofList l) := by
  apply Tuple8.ext <;> exact (Multiset.coe_count _ l).symm

noncomputable def ofTuple8 (t : Tuple8) : Multiset (ℕ × ℕ) :=
  Multiset.replicate t.uu (1, 1) +
  Multiset.replicate t.uv (1, 2) +
  Multiset.replicate t.vu (2, 1) +
  Multiset.replicate t.vv (2, 2) +
  Multiset.replicate t.su (0, 1) +
  Multiset.replicate t.ut (1, 0) +
  Multiset.replicate t.sv (0, 2) +
  Multiset.replicate t.vt (2, 0)

theorem toTuple8_ofTuple8 (t : Tuple8) : toTuple8 (ofTuple8 t) = t := by
  apply Tuple8.ext <;> simp [toTuple8, ofTuple8, Multiset.count_replicate]

theorem zero_zero_not_mem_ofTuple8 (t : Tuple8) : (0, 0) ∉ ofTuple8 t := by
  simp [ofTuple8, Multiset.mem_replicate]

theorem card_filter_replicate {β : Type*} (P : β → Prop) [DecidablePred P]
    (k : ℕ) (x : β) :
    ((Multiset.replicate k x).filter P).card = if P x then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons]
    by_cases h : P x <;> simp [h, ih]

theorem countHead_ofTuple8 (t : Tuple8) : countHead 0 (ofTuple8 t) = t.su + t.sv := by
  unfold countHead countPredHead ofTuple8
  simp [Multiset.filter_add, card_filter_replicate]

theorem countTail_ofTuple8 (t : Tuple8) : countTail 0 (ofTuple8 t) = t.ut + t.vt := by
  unfold countTail countPredTail ofTuple8
  simp [Multiset.filter_add, card_filter_replicate]

theorem isValidTerminal_ofTuple8 (t : Tuple8) :
    IsValidTerminal 0 (ofTuple8 t) ↔ t.Valid := by
  unfold IsValidTerminal Tuple8.Valid
  rw [countHead_ofTuple8, countTail_ofTuple8]
  exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, h2, fun hmem => False.elim (zero_zero_not_mem_ofTuple8 t hmem)⟩⟩

theorem ofTuple8_toTuple8 {M : Multiset (ℕ × ℕ)}
    (hbound : ∀ p ∈ M, p.1 < 3 ∧ p.2 < 3) (hno00 : (0, 0) ∉ M) :
    ofTuple8 (toTuple8 M) = M := by
  rw [Multiset.ext]
  rintro ⟨a, b⟩
  by_cases hab : a < 3 ∧ b < 3
  · rcases hab with ⟨ha, hb⟩
    interval_cases a <;> interval_cases b
    · have h0 : M.count (0, 0) = 0 := Multiset.count_eq_zero.mpr hno00
      simp [ofTuple8, toTuple8, Multiset.count_replicate, h0]
    · simp [ofTuple8, toTuple8, Multiset.count_replicate]
    · simp [ofTuple8, toTuple8, Multiset.count_replicate]
    · simp [ofTuple8, toTuple8, Multiset.count_replicate]
    · simp [ofTuple8, toTuple8, Multiset.count_replicate]
    · simp [ofTuple8, toTuple8, Multiset.count_replicate]
    · simp [ofTuple8, toTuple8, Multiset.count_replicate]
    · simp [ofTuple8, toTuple8, Multiset.count_replicate]
    · simp [ofTuple8, toTuple8, Multiset.count_replicate]
  · have hnot : (a, b) ∉ M := fun hmem => hab (hbound (a, b) hmem)
    have h0 : M.count (a, b) = 0 := Multiset.count_eq_zero.mpr hnot
    rw [h0]
    unfold ofTuple8
    simp only [Multiset.count_add, Multiset.count_replicate]
    have hne : ∀ c d : ℕ, c < 3 → d < 3 → (c, d) ≠ (a, b) := by
      intro c d hc hd heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hab ⟨hc, hd⟩
    simp [hne 1 1 (by omega) (by omega), hne 1 2 (by omega) (by omega),
      hne 2 1 (by omega) (by omega), hne 2 2 (by omega) (by omega),
      hne 0 1 (by omega) (by omega), hne 1 0 (by omega) (by omega),
      hne 0 2 (by omega) (by omega), hne 2 0 (by omega) (by omega)]

/-- Bipartite path bound: in a chain where every edge from `¬P` goes to `P`, `#(¬P) ≤ #P + 1`. -/
theorem chain_bipartite_filter_le {α : Type*} {R : α → α → Prop}
    (P : α → Bool) (hbip : ∀ a b, R a b → P a = false → P b = true) :
    ∀ l : List α, l.IsChain R →
      (l.filter (fun x => !P x)).length ≤ (l.filter P).length + 1
  | [], _ => by simp
  | [x], _ => by cases h : P x <;> simp [h]
  | a :: b :: rest, hch => by
    rw [List.isChain_cons_cons] at hch
    rcases hch with ⟨hab, hrest⟩
    cases hPa : P a with
    | true =>
      have ih := chain_bipartite_filter_le P hbip (b :: rest) hrest
      have h1 : ((a :: b :: rest).filter (fun x => !P x)).length =
          ((b :: rest).filter (fun x => !P x)).length := by
        rw [List.filter_cons]; simp [hPa]
      have h2 : ((a :: b :: rest).filter P).length =
          ((b :: rest).filter P).length + 1 := by
        rw [List.filter_cons]; simp [hPa]
      omega
    | false =>
      have hPb : P b = true := hbip a b hab hPa
      have htail : rest.IsChain R := by
        cases rest with
        | nil => exact List.isChain_nil
        | cons c cs => exact (List.isChain_cons_cons.mp hrest).2
      have ih := chain_bipartite_filter_le P hbip rest htail
      rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons]
      simp only [hPa, hPb, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

/-- Because `H_0` is bipartite with parts `|C_7| = 7` and `|U_L ∪ V_R| = 14`,
    no 1-component linear forest can cover `H_0`. -/
theorem h0_no_single_component_forest (F : LinearForest h0Adj Finset.univ) :
    F.paths.card ≠ 1 := by
  intro hcard1
  rcases Finset.card_eq_one.mp hcard1 with ⟨p, hp⟩
  have hcov : ∀ v : Fin 21, v ∈ p.verts := by
    intro v
    rcases F.cover v (Finset.mem_univ v) with ⟨q, hq, hvq⟩
    rw [hp, Finset.mem_singleton] at hq
    exact hq ▸ hvq
  let isMid : Fin 21 → Bool := fun v => decide (7 ≤ v.val ∧ v.val < 14)
  have hbip : ∀ a b : Fin 21, h0Adj a b → isMid a = false → isMid b = true := by
    intro a b hab ha
    unfold h0Adj at hab
    simp only [isMid, decide_eq_false_iff_not, decide_eq_true_eq] at ha ⊢
    omega
  have hle := chain_bipartite_filter_le isMid hbip p.verts p.chain
  have hperm : p.verts.Perm (List.finRange 21) := by
    rw [List.perm_ext_iff_of_nodup p.nodup (List.nodup_finRange 21)]
    intro v
    simp [hcov v]
  have hlen1 : (p.verts.filter (fun x => !isMid x)).length = 14 := by
    rw [(hperm.filter _).length_eq]
    decide
  have hlen2 : (p.verts.filter isMid).length = 7 := by
    rw [(hperm.filter _).length_eq]
    decide
  omega

/-- Intrinsic post-`H_0` endpoint-tag multiset of a linear forest on `H_0`. -/
noncomputable def h0EndpointProj (F : LinearForest h0Adj Finset.univ) : Multiset (ℕ × ℕ) :=
  F.paths.val.map (fun p => ((h0PostTag p.head).val, (h0PostTag p.tail).val))

/-- Exact combinatorial count of valid directed linear forests on `H_0` with 8-tuple `t`. -/
noncomputable def h0ForestCount (t : Tuple8) : ℕ :=
  Fintype.card {F : LinearForest h0Adj Finset.univ //
    IsValidTerminal 0 (h0EndpointProj F) ∧ toTuple8 (h0EndpointProj F) = t}

theorem h0ForestCount_eq_zero_of_not_valid {t : Tuple8} (h : ¬ t.Valid) :
    h0ForestCount t = 0 := by
  unfold h0ForestCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨F, hval, ht⟩ => h ?_⟩
  have hbound : ∀ pair ∈ h0EndpointProj F, pair.1 < 3 ∧ pair.2 < 3 := by
    intro pair hpair
    unfold h0EndpointProj at hpair
    rw [Multiset.mem_map] at hpair
    rcases hpair with ⟨p, _, rfl⟩
    exact ⟨(h0PostTag p.head).isLt, (h0PostTag p.tail).isLt⟩
  have hno00 : (0, 0) ∉ h0EndpointProj F := by
    intro hmem
    have hcard1 := hval.2.2 hmem
    unfold h0EndpointProj at hcard1
    rw [Multiset.card_map] at hcard1
    exact h0_no_single_component_forest F hcard1
  have heq : ofTuple8 t = h0EndpointProj F := by
    rw [← ht]
    exact ofTuple8_toTuple8 hbound hno00
  rw [← isValidTerminal_ofTuple8, heq]
  exact hval

/-- Step flag indicating when `h0Order s` lies in `V_R` (`s % 3 = 2`), the only vertices
    capable of connecting to an earlier `C_7` vertex. -/
noncomputable def h0CanConsume (s : ℕ) : Bool :=
  decide (s < 21 ∧ s % 3 = 2)

theorem h0_c7_consumed_only_by_vr (s : ℕ) (hs : s < 21) (u : Fin 21)
    (hu : u ∈ prefixSet h0Order s) (htag : h0PostTag u = 0)
    (hadj : h0Adj u (h0Order ⟨s, hs⟩)) :
    h0CanConsume s = true := by
  have hord : (h0Order.symm u).val < s := (mem_prefixSet h0Order s u).mp hu
  have hmid : 7 ≤ u.val ∧ u.val < 14 := by
    unfold h0PostTag at htag
    split_ifs at htag
    · exact False.elim (by simp at htag)
    · omega
    · exact False.elim (by simp at htag)
  have hu_div : u.val / 7 = 1 := by omega
  have hu_mod : u.val % 7 = u.val - 7 := by omega
  unfold h0Order at hord hadj
  dsimp at hord hadj
  rw [hu_div, hu_mod] at hord
  unfold h0Adj at hadj
  simp only at hadj
  unfold h0CanConsume
  simp only [decide_eq_true_eq]
  omega

/-- Exact pruned state filter for `H_0` combining dead-end limits, no `(0,0)`,
    and the exact `#C_act` deadline bound (`gs + ch ≤ 1 + rem_V`, `ge + ct ≤ 1 + rem_V`). -/
noncomputable def h0KeepOfPred (isMidSig : ℕ → ℕ → Bool) (s : ℕ) (M : Multiset (ℕ × ℕ)) : Bool :=
  decide (countHead 0 M ≤ 1) &&
  decide (countTail 0 M ≤ 1) &&
  decide ((0, 0) ∉ M) &&
  decide (countPredHead (fun a => isMidSig s a = true) M ≤ 1 + remFlagCount h0CanConsume 21 s) &&
  decide (countPredTail (fun a => isMidSig s a = true) M ≤ 1 + remFlagCount h0CanConsume 21 s)

noncomputable def h0KeepListOfPred (isMidSig : ℕ → ℕ → Bool) (s : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  decide (l.countP (fun p => decide (p.1 = 0)) ≤ 1) &&
  decide (l.countP (fun p => decide (p.2 = 0)) ≤ 1) &&
  decide ((0, 0) ∉ l) &&
  decide (l.countP (fun p => decide (isMidSig s p.1 = true)) ≤ 1 + remFlagCountNat h0CanConsume 21 s) &&
  decide (l.countP (fun p => decide (isMidSig s p.2 = true)) ≤ 1 + remFlagCountNat h0CanConsume 21 s)

theorem h0KeepListOfPred_eq (isMidSig : ℕ → ℕ → Bool) (s : ℕ) (l : List (ℕ × ℕ)) :
    h0KeepListOfPred isMidSig s l = h0KeepOfPred isMidSig s (Multiset.ofList l) := by
  unfold h0KeepListOfPred h0KeepOfPred countHead countTail
  rw [countP_head_eq (P := fun a => a = 0), countP_tail_eq (P := fun a => a = 0),
    countP_head_eq (P := fun a => isMidSig s a = true),
    countP_tail_eq (P := fun a => isMidSig s a = true),
    remFlagCountNat_eq]
  simp only [Multiset.mem_coe]

/-- Instantiation 2 (General Schedule on `H_0`): pruned multiset DP at `s = 21` equals `h0ForestCount`. -/
theorem h0PrunedDP_eq_h0ForestCount_of_sched
    (sched : SigSchedule h0Adj h0Order ℕ)
    (isMidSig : ℕ → ℕ → Bool)
    (hfinal : ∀ v, sched.sig 21 v = (h0PostTag v).val)
    (hdead : ∀ s < 21, sched.stepInfo s 0 = (false, 0))
    (hmid_iff : ∀ s ≤ 21, ∀ u ∈ prefixSet h0Order s,
      isMidSig s (sched.sig s u) = true ↔ h0PostTag u = 0)
    (t : Tuple8) (ht : t.Valid) :
    prunedDP sched (h0KeepOfPred isMidSig) 21 (ofTuple8 t) = h0ForestCount t := by
  let termValid : Multiset (ℕ × ℕ) → Prop :=
    fun M => countHead 0 M ≤ 1 ∧ countTail 0 M ≤ 1 ∧ (0, 0) ∉ M
  have hkeep : ∀ s ≤ 21, ∀ M, AllSigsInImage sched s M →
      CanReach sched termValid s M → h0KeepOfPred isMidSig s M = true := by
    intro s _ M himg hreach
    have hht := canReach_dead_head_tail_le_one sched termValid 0 hdead
      (fun M' hM' => ⟨hM'.1, hM'.2.1⟩) himg hreach
    have hno00 := canReach_no_dead_pair sched termValid 0 hdead
      (fun M' hM' => hM'.2.2) hreach
    have hdl := canReach_deadline_bound sched termValid
      (fun k a => isMidSig k a = true) h0CanConsume 1
      (fun k hk u hu hP => by
        have htag : h0PostTag u = 0 := (hmid_iff k (Nat.le_of_lt hk) u hu).mp hP
        have hu' : u ∈ prefixSet h0Order (k + 1) := by
          rw [prefixSet_succ h0Order hk]
          exact Finset.mem_insert_of_mem hu
        exact (hmid_iff (k + 1) hk u hu').mpr htag)
      (fun k hk u hu hP hadj =>
        h0_c7_consumed_only_by_vr k hk u hu ((hmid_iff k (Nat.le_of_lt hk) u hu).mp hP) hadj)
      (fun M' himg' hval' => by
        have hEqP : ∀ pair ∈ M',
            (isMidSig 21 pair.1 = true ↔ pair.1 = 0) ∧
            (isMidSig 21 pair.2 = true ↔ pair.2 = 0) := by
          intro pair hpair
          rcases himg' pair hpair with ⟨⟨u, hu, huEq⟩, ⟨v, hv, hvEq⟩⟩
          constructor
          · rw [← huEq, hmid_iff 21 le_rfl u hu, hfinal u]
            exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
          · rw [← hvEq, hmid_iff 21 le_rfl v hv, hfinal v]
            exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
        have h1 : countPredHead (fun a => isMidSig 21 a = true) M' ≤ countHead 0 M' :=
          card_filter_le_of_imp (fun pair hpair h => (hEqP pair hpair).1.mp h)
        have h2 : countPredTail (fun a => isMidSig 21 a = true) M' ≤ countTail 0 M' :=
          card_filter_le_of_imp (fun pair hpair h => (hEqP pair hpair).2.mp h)
        exact ⟨le_trans h1 hval'.1, le_trans h2 hval'.2.1⟩)
      himg hreach
    unfold h0KeepOfPred
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hht.1, hht.2⟩, hno00⟩, hdl.1⟩, hdl.2⟩
  have ht_val : termValid (ofTuple8 t) := by
    refine ⟨?_, ?_, zero_zero_not_mem_ofTuple8 t⟩
    · rw [countHead_ofTuple8]; exact ht.1
    · rw [countTail_ofTuple8]; exact ht.2
  rw [prunedDP_terminal_eq_forestCount h0Adj_symm sched termValid (h0KeepOfPred isMidSig)
    hkeep (ofTuple8 t) ht_val]
  unfold forestCount h0ForestCount
  let eCast := LinearForest.cast (adj := h0Adj) (prefixSet_full h0Order)
  have hproj_eq : ∀ F : PrefixForest h0Adj h0Order 21,
      forestProj sched 21 F = h0EndpointProj (eCast F) := by
    intro F
    unfold forestProj h0EndpointProj
    apply Multiset.map_congr rfl
    intro p _
    exact Prod.ext (hfinal p.head) (hfinal p.tail)
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨F, hF⟩ =>
        ⟨eCast F, by
          rw [← hproj_eq F, hF]
          exact ⟨(isValidTerminal_ofTuple8 t).mpr ht, toTuple8_ofTuple8 t⟩⟩
      invFun := fun ⟨F, hval, htu⟩ =>
        ⟨eCast.symm F, by
          rw [hproj_eq, eCast.apply_symm_apply]
          have hbound : ∀ pair ∈ h0EndpointProj F, pair.1 < 3 ∧ pair.2 < 3 := by
            intro pair hpair
            unfold h0EndpointProj at hpair
            rw [Multiset.mem_map] at hpair
            rcases hpair with ⟨p, _, rfl⟩
            exact ⟨(h0PostTag p.head).isLt, (h0PostTag p.tail).isLt⟩
          have hno00 : (0, 0) ∉ h0EndpointProj F := by
            intro hmem
            have hcard1 := hval.2.2 hmem
            unfold h0EndpointProj at hcard1
            rw [Multiset.card_map] at hcard1
            exact h0_no_single_component_forest F hcard1
          rw [← htu]
          exact (ofTuple8_toTuple8 hbound hno00).symm⟩
      left_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.symm_apply_apply F)
      right_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.apply_symm_apply F) }

/-- Instantiation 2 (General Schedule, Computable List DP): grouping the final list by `toTuple8List`
    equals `h0ForestCount` on every 8-tuple `t`. -/
theorem h0ListDP_eq_h0ForestCount_of_sched
    (sched : SigSchedule h0Adj h0Order ℕ)
    (isMidSig : ℕ → ℕ → Bool)
    (hfinal : ∀ v, sched.sig 21 v = (h0PostTag v).val)
    (hdead : ∀ s < 21, sched.stepInfo s 0 = (false, 0))
    (hmid_iff : ∀ s ≤ 21, ∀ u ∈ prefixSet h0Order s,
      isMidSig s (sched.sig s u) = true ↔ h0PostTag u = 0)
    (t : Tuple8) :
    ((runDPList sched.stepInfo sched.newSig (h0KeepListOfPred isMidSig)
        canonStateNat compactDistNat 21).map
        (fun sw => if toTuple8List sw.1 = t then sw.2 else 0)).sum =
      h0ForestCount t := by
  trans ((runDPList sched.stepInfo sched.newSig (h0KeepListOfPred isMidSig)
      canonStateNat compactDistNat 21).map
      (fun sw => sw.2 * (if toTuple8List sw.1 = t then 1 else 0))).sum
  · apply congrArg List.sum
    apply List.map_congr_left
    intro sw _
    split_ifs <;> simp
  rw [weighted_sum_runDPList sched (h0KeepListOfPred isMidSig)
    (h0KeepOfPred isMidSig) (h0KeepListOfPred_eq isMidSig)
    canonStateNat canonStateNat_perm compactDistNat evalDist_compactDistNat
    21 (fun l => if toTuple8List l = t then 1 else 0) (fun M => if toTuple8 M = t then 1 else 0)
    (fun l => by rw [toTuple8List_eq])]
  have hsupp_props : ∀ M ∈ (prunedDP sched (h0KeepOfPred isMidSig) 21).support,
      (∀ p ∈ M, p.1 < 3 ∧ p.2 < 3) ∧ (0, 0) ∉ M ∧ countHead 0 M ≤ 1 ∧ countTail 0 M ≤ 1 := by
    intro M hM
    have hne := Finsupp.mem_support_iff.mp hM
    have hkeep_true : h0KeepOfPred isMidSig 21 M = true := by
      by_contra hfalse
      have hf : h0KeepOfPred isMidSig 21 M = false := Bool.eq_false_iff.mpr hfalse
      have h0 : prunedDP sched (h0KeepOfPred isMidSig) 21 M = 0 := by
        unfold prunedDP
        rw [filterDist_apply, hf]
        simp
      exact hne h0
    unfold h0KeepOfPred at hkeep_true
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hkeep_true
    have hu : unprunedDP sched 21 M ≠ 0 := by
      have hle := prunedDP_le_unprunedDP sched (h0KeepOfPred isMidSig) 21 M
      omega
    have himg := allSigsInImage_of_unprunedDP_ne_zero h0Adj_symm sched le_rfl hu
    refine ⟨?_, hkeep_true.1.1.2, hkeep_true.1.1.1.1, hkeep_true.1.1.1.2⟩
    intro p hp
    rcases himg p hp with ⟨⟨u, _, huEq⟩, ⟨v, _, hvEq⟩⟩
    exact ⟨by rw [← huEq, hfinal u]; exact (h0PostTag u).isLt,
      by rw [← hvEq, hfinal v]; exact (h0PostTag v).isLt⟩
  by_cases ht : t.Valid
  · rw [← h0PrunedDP_eq_h0ForestCount_of_sched sched isMidSig hfinal hdead hmid_iff t ht]
    by_cases hmem : ofTuple8 t ∈ (prunedDP sched (h0KeepOfPred isMidSig) 21).support
    · rw [Finset.sum_eq_single (ofTuple8 t)]
      · simp [toTuple8_ofTuple8]
      · intro M hM hne
        have hnt : toTuple8 M ≠ t := by
          intro heq
          have hp := hsupp_props M hM
          exact hne (by rw [← heq]; exact (ofTuple8_toTuple8 hp.1 hp.2.1).symm)
        simp [hnt]
      · intro habs; exact False.elim (habs hmem)
    · have h0 : prunedDP sched (h0KeepOfPred isMidSig) 21 (ofTuple8 t) = 0 :=
        Finsupp.notMem_support_iff.mp hmem
      rw [h0]
      apply Finset.sum_eq_zero
      intro M hM
      have hnt : toTuple8 M ≠ t := by
        intro heq
        have hp := hsupp_props M hM
        exact hmem (by rw [← heq, ofTuple8_toTuple8 hp.1 hp.2.1]; exact hM)
      simp [hnt]
  · rw [h0ForestCount_eq_zero_of_not_valid ht]
    apply Finset.sum_eq_zero
    intro M hM
    have hnt : toTuple8 M ≠ t := by
      intro heq
      have hp := hsupp_props M hM
      have hof := ofTuple8_toTuple8 hp.1 hp.2.1
      rw [heq] at hof
      have hval : IsValidTerminal 0 (ofTuple8 t) := by
        rw [hof]
        exact ⟨hp.2.2.1, hp.2.2.2, fun h00 => False.elim (hp.2.1 h00)⟩
      exact ht ((isValidTerminal_ofTuple8 t).mp hval)
    simp [hnt]

/-- Concrete universal bitmask `SigSchedule` for `H_0`. -/
noncomputable def h0Sched : SigSchedule h0Adj h0Order ℕ :=
  bitSigSchedule h0Adj h0Order h0PostTag

noncomputable def h0IsMidSig (_ : ℕ) (a : ℕ) : Bool :=
  decide (a % 4 = 0)

/-- Executable pruned DP distribution for `H_0` at `s = 21`. -/
noncomputable def h0FinalDistList : List (List (ℕ × ℕ) × ℕ) :=
  runDPList h0Sched.stepInfo h0Sched.newSig (h0KeepListOfPred h0IsMidSig)
    canonStateNat compactDistNat 21

theorem h0BitDP_eq_h0ForestCount (t : Tuple8) :
    (h0FinalDistList.map (fun sw => if toTuple8List sw.1 = t then sw.2 else 0)).sum =
      h0ForestCount t := by
  refine h0ListDP_eq_h0ForestCount_of_sched h0Sched h0IsMidSig
    (fun v => bitSig_full h0Adj h0Order h0PostTag v)
    (fun _ _ => bitStepInfo_zero)
    (fun s _ u _ => ?_) t
  unfold h0IsMidSig
  rw [decide_eq_true_eq]
  change (4 * futMask h0Adj h0Order s u + (h0PostTag u).val) % 4 = 0 ↔ h0PostTag u = 0
  have hlt : (h0PostTag u).val < 3 := (h0PostTag u).isLt
  constructor
  · intro hmod
    apply Fin.ext
    change (h0PostTag u).val = 0
    omega
  · intro h0
    rw [h0]
    change (4 * futMask h0Adj h0Order s u + 0) % 4 = 0
    omega

/-- Weighted sum over `h0FinalDistList` equals the exact sum over all valid `H_0` forests! -/
theorem h0BitDP_weighted_sum (g : Tuple8 → ℕ) :
    (h0FinalDistList.map (fun sw => sw.2 * g (toTuple8List sw.1))).sum =
      ∑ F : {F : LinearForest h0Adj Finset.univ // IsValidTerminal 0 (h0EndpointProj F)},
        g (toTuple8 (h0EndpointProj F.val)) := by
  let S : Finset Tuple8 :=
    (h0FinalDistList.map (fun sw => toTuple8List sw.1)).toFinset ∪
      Finset.univ.image (fun F : {F : LinearForest h0Adj Finset.univ //
        IsValidTerminal 0 (h0EndpointProj F)} => toTuple8 (h0EndpointProj F.val))
  have h1 :
      (h0FinalDistList.map (fun sw => sw.2 * g (toTuple8List sw.1))).sum =
        ∑ t ∈ S,
          ((h0FinalDistList.map (fun sw => if toTuple8List sw.1 = t then sw.2 else 0)).sum) * g t := by
    have haux : ∀ l : List (List (ℕ × ℕ) × ℕ),
        (∀ sw ∈ l, toTuple8List sw.1 ∈ S) →
        (l.map (fun sw => sw.2 * g (toTuple8List sw.1))).sum =
          ∑ t ∈ S, (l.map (fun sw => if toTuple8List sw.1 = t then sw.2 else 0)).sum * g t := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons sw rest ih =>
        intro hl
        have hsw := hl sw (List.mem_cons_self ..)
        have hrest : ∀ x ∈ rest, toTuple8List x.1 ∈ S := fun x hx =>
          hl x (List.mem_cons_of_mem sw hx)
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
        rw [ih hrest]
        congr 1
        have hite :
            (∑ t ∈ S, (if toTuple8List sw.1 = t then sw.2 else 0) * g t) =
            ∑ t ∈ S, if toTuple8List sw.1 = t then sw.2 * g t else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          split_ifs <;> simp
        rw [hite, Finset.sum_ite_eq S (toTuple8List sw.1) (fun t => sw.2 * g t)]
        simp [hsw]
    exact haux h0FinalDistList (fun sw hsw =>
      Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨sw, hsw, rfl⟩)))
  rw [h1]
  have h2 :
      (∑ t ∈ S,
        ((h0FinalDistList.map (fun sw => if toTuple8List sw.1 = t then sw.2 else 0)).sum) * g t) =
      ∑ t ∈ S, h0ForestCount t * g t := by
    apply Finset.sum_congr rfl
    intro t _
    rw [h0BitDP_eq_h0ForestCount t]
  rw [h2]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun F : {F : LinearForest h0Adj Finset.univ // IsValidTerminal 0 (h0EndpointProj F)} =>
      toTuple8 (h0EndpointProj F.val))
    (fun F _ => Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun F : {F : LinearForest h0Adj Finset.univ //
        IsValidTerminal 0 (h0EndpointProj F)} => toTuple8 (h0EndpointProj F.val)) (Finset.mem_univ F)))]
  apply Finset.sum_congr rfl
  intro t _
  have hcongr :
      ∑ F ∈ Finset.univ.filter (fun F : {F : LinearForest h0Adj Finset.univ //
          IsValidTerminal 0 (h0EndpointProj F)} => toTuple8 (h0EndpointProj F.val) = t),
        g (toTuple8 (h0EndpointProj F.val)) =
      ∑ _F ∈ Finset.univ.filter (fun F : {F : LinearForest h0Adj Finset.univ //
          IsValidTerminal 0 (h0EndpointProj F)} => toTuple8 (h0EndpointProj F.val) = t), g t := by
    apply Finset.sum_congr rfl
    intro F hF
    rw [(Finset.mem_filter.mp hF).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]
  apply congrArg (· * g t)
  unfold h0ForestCount
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨F, hval, ht⟩ =>
        ⟨⟨F, hval⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      invFun := fun ⟨⟨F, hval⟩, hmem⟩ =>
        ⟨F, hval, (Finset.mem_filter.mp hmem).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end H0CapSubgraph


end A179967PrefixDP
