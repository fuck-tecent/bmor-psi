import Conjectures.Vizing.ThirteenVertexFourAllPartners.Engine

open Finset

namespace Vizing13

def validC1s (m a c0 : ℕ) (auts : List (List ℕ)) : List ℕ :=
  let cs := choicesFast m a
  let degs := R8T.ofFn fun v => aDegF m a v
  let cols1 := colsAfterC0F m cs degs c0 auts
  let stab0 := auts.filter fun p => permBits p m c0 == c0
  cols1.filter fun c1 => stab0.all fun p => decide (permBits p m c1 ≤ c1)

private def foldC1 (m a c0 : ℕ) (degs : R8) (auts stab0 : List (List ℕ)) (cols1 c1s : List ℕ) (doFin : Bool) : StreamState :=
  c1s.foldl (fun acc c1 =>
    if !acc.ok then acc
    else
      let cols2 := colsAfterC1F m degs c0 c1 stab0 cols1
      pushRaw m a auts doFin acc (cdPrependCol c0 (cdPrependCol c1 (wordsDPFast cols2 (12 - m - 2))))) StreamState.init

def runC1Slice (m a : ℕ) (auts : List (List ℕ)) (useExtra : Bool) (c0 lo hi : ℕ) : GDeck × Bool :=
  if !auts.all (autValid m a) then (GDeck.empty, false)
  else
    let cs := choicesFast m a
    let degs := R8T.ofFn fun v => aDegF m a v
    let cols1 := colsAfterC0F m cs degs c0 auts
    let stab0 := auts.filter fun p => permBits p m c0 == c0
    let c1s := ((cols1.filter fun c1 => stab0.all fun p => decide (permBits p m c1 ≤ c1)).drop lo).take (hi - lo)
    flushAll m a auts useExtra (foldC1 m a c0 degs auts stab0 cols1 c1s true)

def collectMidC1Slice (m a : ℕ) (auts : List (List ℕ)) (c0 lo hi : ℕ) : GDeck × Bool :=
  if !auts.all (autValid m a) then (GDeck.empty, false)
  else
    let cs := choicesFast m a
    let degs := R8T.ofFn fun v => aDegF m a v
    let cols1 := colsAfterC0F m cs degs c0 auts
    let stab0 := auts.filter fun p => permBits p m c0 == c0
    let c1s := ((cols1.filter fun c1 => stab0.all fun p => decide (permBits p m c1 ≤ c1)).drop lo).take (hi - lo)
    flushAllMid m a auts (foldC1 m a c0 degs auts stab0 cols1 c1s false)

private theorem foldC1_noLeaves (m a c0 : ℕ) (degs : R8) (auts stab0 : List (List ℕ)) (cols1 : List ℕ) :
    ∀ (l : List ℕ) (acc : StreamState), acc.leaves = [] →
      (l.foldl (fun acc c1 =>
        if !acc.ok then acc
        else pushRaw m a auts false acc (cdPrependCol c0 (cdPrependCol c1 (wordsDPFast (colsAfterC1F m degs c0 c1 stab0 cols1) (12 - m - 2))))) acc).leaves = []
  | [], acc, h => h
  | c1 :: rest, acc, h => by
    simp only [List.foldl_cons]
    apply foldC1_noLeaves
    by_cases hok : (!acc.ok) = true
    · rw [ite_eq_left hok]; exact h
    · rw [ite_eq_right hok]; exact pushRaw_noLeaves m a auts acc _ h

private theorem foldC1_inv {G : SimpleGraph V} {m a c0 : ℕ} {auts : List (List ℕ)} {doFin : Bool}
    (hlo : 4 ≤ m) (hhi : m ≤ 8) (hg : Good G) (hs : StrongNormal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true)
    (f : ℕ → ℕ)
    (hmem : ∀ j < 12 - m, f j ∈ choices m a)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m)
    (hord : ∀ i j, i < j → j < 12 - m → f j ≤ f i)
    (hfc : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩)
    (hf0 : f 0 = c0)
    (c1s : List ℕ) (hc1 : f 1 ∈ c1s)
    (hok : (foldC1 m a c0 (R8T.ofFn fun v => aDegF m a v) auts
      (auts.filter fun p => permBits p m c0 == c0)
      (colsAfterC0F m (choicesFast m a) (R8T.ofFn fun v => aDegF m a v) c0 auts) c1s doFin).ok = true) :
    StreamInv G m (foldC1 m a c0 (R8T.ofFn fun v => aDegF m a v) auts
      (auts.filter fun p => permBits p m c0 == c0)
      (colsAfterC0F m (choicesFast m a) (R8T.ofFn fun v => aDegF m a v) c0 auts) c1s doFin) := by
  set degs := R8T.ofFn fun v => aDegF m a v
  set cols1 := colsAfterC0F m (choicesFast m a) degs c0 auts
  set stab0 := auts.filter fun p => permBits p m c0 == c0
  have hcols1_eq : cols1 = colsAfterC0 m a c0 auts := by
    unfold cols1 colsAfterC0F colsAfterC0; rw [choicesFast_eq hhi, forbMaskF_eq hhi]
  have hcols1_sort : cols1.Pairwise (· > ·) := hcols1_eq ▸ (choices_sorted m a).filter _
  have hstep_ok : ∀ (l : List ℕ) (s : StreamState),
      (l.foldl (fun acc c1 =>
        if !acc.ok then acc
        else pushRaw m a auts doFin acc (cdPrependCol c0 (cdPrependCol c1 (wordsDPFast (colsAfterC1F m degs c0 c1 stab0 cols1) (12 - m - 2))))) s).ok = true →
      s.ok = true := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons y ys ih =>
      intro s hs; simp only [List.foldl_cons] at hs
      have h1 := ih _ hs
      by_cases hsok : s.ok = true
      · exact hsok
      · have hsf : s.ok = false := Bool.eq_false_iff.mpr hsok
        simp [hsf] at h1
  have hfold : ∀ (l : List ℕ) (acc : StreamState),
      (StreamInv G m acc ∨ f 1 ∈ l) →
      (l.foldl (fun acc c1 =>
        if !acc.ok then acc
        else pushRaw m a auts doFin acc (cdPrependCol c0 (cdPrependCol c1 (wordsDPFast (colsAfterC1F m degs c0 c1 stab0 cols1) (12 - m - 2))))) acc).ok = true →
      StreamInv G m (l.foldl (fun acc c1 =>
        if !acc.ok then acc
        else pushRaw m a auts doFin acc (cdPrependCol c0 (cdPrependCol c1 (wordsDPFast (colsAfterC1F m degs c0 c1 stab0 cols1) (12 - m - 2))))) acc) := by
    intro l
    induction l with
    | nil => intro acc hor _; exact hor.resolve_right List.not_mem_nil
    | cons c1 rest ih =>
      intro acc hor hfok
      simp only [List.foldl_cons] at hfok ⊢
      have h1ok := hstep_ok rest _ hfok
      have haok : acc.ok = true := by
        by_cases h : acc.ok = true
        · exact h
        · have hf : acc.ok = false := Bool.eq_false_iff.mpr h
          simp [hf] at h1ok
      apply ih _ _ hfok
      simp only [haok, Bool.not_true, Bool.false_eq_true, ite_false] at h1ok ⊢
      rcases hor with hinv | hmem1
      · left; exact pushRaw_inv hlo hhi hg hs ha hauts (Or.inl hinv) h1ok
      · rcases List.mem_cons.mp hmem1 with rfl | hrest
        · left
          have hcols2_eq : colsAfterC1F m degs c0 (f 1) stab0 cols1 =
              colsAfterC1 m a (f 0) (f 1) (auts.filter fun p => permBits p m (f 0) == f 0) (colsAfterC0 m a (f 0) auts) := by
            subst hf0; rw [hcols1_eq]; unfold colsAfterC1F colsAfterC1; rw [forbMask2F_eq hhi]
          have hcm2 := cols_mem_afterC1 hhi hg hs.toNormal ha hauts hmem hflt hord hfc
          have hsort2 : (colsAfterC1F m degs c0 (f 1) stab0 cols1).Pairwise (· > ·) := hcols1_sort.filter _
          have hmem2 : ∀ j < 12 - m - 2, f (j + 2) ∈ colsAfterC1F m degs c0 (f 1) stab0 cols1 := by
            intro j hj; rw [hcols2_eq]; exact hcm2 (j + 2) (by omega) (by omega)
          have hne2 : colsAfterC1F m degs c0 (f 1) stab0 cols1 ≠ [] := fun h0 => by
            have hm2 := hmem2 0 (by omega); rw [h0] at hm2; exact List.not_mem_nil hm2
          have hcov2 : CoversDP m (12 - m - 2) (wordsDPFast (colsAfterC1F m degs c0 (f 1) stab0 cols1) (12 - m - 2)) (fun j => f (j + 2)) :=
            wordsDPFast_covers hhi (by omega) hsort2 hmem2
              (fun i j hij hj => hord (i + 2) (j + 2) (by omega) (by omega)) hne2
          have hcov1 : CoversDP m (12 - m - 1)
              (cdPrependCol (f 1) (wordsDPFast (colsAfterC1F m degs c0 (f 1) stab0 cols1) (12 - m - 2))) (fun j => f (j + 1)) :=
            CoversDP.prependCol hhi (by omega) rfl (by omega) hcov2
          have hcov0 : CoversDP m (12 - m)
              (cdPrependCol c0 (cdPrependCol (f 1) (wordsDPFast (colsAfterC1F m degs c0 (f 1) stab0 cols1) (12 - m - 2)))) f :=
            CoversDP.prependCol hhi (by omega) hf0 (by omega) hcov1
          exact pushRaw_inv hlo hhi hg hs ha hauts (Or.inr (coversDP_to_presentCols hhi hcov0 hfc)) h1ok
        · right; exact hrest
  exact hfold c1s StreamState.init (Or.inr hc1) hok

def C1SliceCovered (m a : ℕ) (auts : List (List ℕ)) (c0 lo hi : ℕ) : Prop :=
  ∀ G : SimpleGraph V, Good G → StrongNormal G m → KnownA G m a →
    ∀ f : ℕ → ℕ,
      (∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
        (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩) →
      (∀ j < 12 - m, f j < 2 ^ m) →
      f 0 = c0 →
      f 1 ∈ ((validC1s m a c0 auts).drop lo).take (hi - lo) → Transfer G

def checkC1Slice (m a : ℕ) (auts : List (List ℕ)) (useExtra : Bool) (c0 lo hi : ℕ)
    (maskReg maskGen maskSpec : ℕ) (regBits genBits : Array ℕ)
    (specs : List (ℕ × List ℕ)) : Bool :=
  let (D, ok) := runC1Slice m a auts useExtra c0 lo hi
  ok && verifyLeafDeck m D maskReg maskGen maskSpec regBits genBits specs

theorem checkC1Slice_sound {m a : ℕ} {auts : List (List ℕ)} {useExtra : Bool} {c0 lo hi : ℕ}
    {maskReg maskGen maskSpec : ℕ} {regBits genBits : Array ℕ} {specs : List (ℕ × List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hchk : checkC1Slice m a auts useExtra c0 lo hi maskReg maskGen maskSpec regBits genBits specs = true) :
    C1SliceCovered m a auts c0 lo hi := by
  unfold checkC1Slice at hchk
  rw [Bool.and_eq_true] at hchk
  intro G hg hs ha f hfc hflt hf0 hf1
  obtain ⟨g, hgmem, hglt, hgord, hgfc⟩ := graph_bCols hhi hg hs.toNormal ha
  have hfg : ∀ j < 12 - m, g j = f j := fun j hj => by
    apply Nat.eq_of_testBit_eq; intro u
    by_cases hum : u < m
    · exact Bool.eq_iff_iff.mpr ((hgfc u hum j hj).trans (hfc u hum j hj).symm)
    · rw [Nat.testBit_eq_false_of_lt ((hglt j hj).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum))),
          Nat.testBit_eq_false_of_lt ((hflt j hj).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum)))]
  have hg0 : g 0 = c0 := (hfg 0 (by omega)).trans hf0
  have hg1 : g 1 ∈ ((validC1s m a c0 auts).drop lo).take (hi - lo) := (hfg 1 (by omega)) ▸ hf1
  have hp : PresentG G 11 (runC1Slice m a auts useExtra c0 lo hi).1 := by
    have hok := hchk.1
    unfold runC1Slice at hok ⊢
    cases haut : auts.all (autValid m a)
    · simp [haut] at hok
    · simp only [haut, Bool.not_true, Bool.false_eq_true, ite_false] at hok ⊢
      have hst_ok : (foldC1 m a c0 (R8T.ofFn fun v => aDegF m a v) auts
          (auts.filter fun p => permBits p m c0 == c0)
          (colsAfterC0F m (choicesFast m a) (R8T.ofFn fun v => aDegF m a v) c0 auts)
          (((validC1s m a c0 auts).drop lo).take (hi - lo)) true).ok = true := by
        unfold flushAll at hok
        dsimp only at hok
        set s3 := flushF m (flushM m a auts true (flushQ m a auts true _))
        have hs3 : s3.ok = true := by
          cases h3 : s3.ok
          · simp [h3] at hok
          · rfl
        exact flushQ_ok_imp m a auts true _ (flushM_ok_imp m a auts true _ (flushF_ok_imp m _ hs3))
      exact flushAll_present hlo hhi hg hs ha haut
        (foldC1_inv hlo hhi hg hs ha haut g hgmem hglt hgord hgfc hg0 _ hg1 hst_ok) hok
  exact verifyLeafDeck_transfer hs.toNormal hp hchk.2

theorem C1SliceCovered.join {m a c0 : ℕ} {auts : List (List ℕ)} {lo mid hi : ℕ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (ha : C1SliceCovered m a auts c0 lo mid) (hb : C1SliceCovered m a auts c0 mid hi) :
    C1SliceCovered m a auts c0 lo hi := by
  intro G hg hs hka f hfc hflt hf0 hmem
  have hsplit : ((validC1s m a c0 auts).drop lo).take (hi - lo) =
      ((validC1s m a c0 auts).drop lo).take (mid - lo) ++ ((validC1s m a c0 auts).drop mid).take (hi - mid) := by
    have hlen : hi - lo = (mid - lo) + (hi - mid) := by omega
    rw [hlen, List.take_add, List.drop_drop, show lo + (mid - lo) = mid by omega]
  rw [hsplit, List.mem_append] at hmem
  rcases hmem with hL | hR
  · exact ha G hg hs hka f hfc hflt hf0 hL
  · exact hb G hg hs hka f hfc hflt hf0 hR

def checkMidC1Meta (m a : ℕ) (auts : List (List ℕ)) (c0 lo hi wMax : ℕ) : Bool :=
  let r := collectMidC1Slice m a auts c0 lo hi
  r.2 && decide (r.1.width ≤ wMax)

theorem c1SliceCovered_of_midMeta {m a c0 lo hi wMax : ℕ} {auts : List (List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hmeta : checkMidC1Meta m a auts c0 lo hi wMax = true)
    (hr : MidRangeCovered m (collectMidC1Slice m a auts c0 lo hi).1 0 wMax) :
    C1SliceCovered m a auts c0 lo hi := by
  unfold checkMidC1Meta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  intro G hg hs ha f hfc hflt hf0 hf1
  obtain ⟨g, hgmem, hglt, hgord, hgfc⟩ := graph_bCols hhi hg hs.toNormal ha
  have hfg : ∀ j < 12 - m, g j = f j := fun j hj => by
    apply Nat.eq_of_testBit_eq; intro u
    by_cases hum : u < m
    · exact Bool.eq_iff_iff.mpr ((hgfc u hum j hj).trans (hfc u hum j hj).symm)
    · rw [Nat.testBit_eq_false_of_lt ((hglt j hj).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum))),
          Nat.testBit_eq_false_of_lt ((hflt j hj).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum)))]
  have hg0 : g 0 = c0 := (hfg 0 (by omega)).trans hf0
  have hg1 : g 1 ∈ ((validC1s m a c0 auts).drop lo).take (hi - lo) := (hfg 1 (by omega)) ▸ hf1
  have hp : PresentG G m (collectMidC1Slice m a auts c0 lo hi).1 := by
    have hok := hmeta.1
    unfold collectMidC1Slice at hok ⊢
    cases haut : auts.all (autValid m a)
    · simp [haut] at hok
    · simp only [haut, Bool.not_true, Bool.false_eq_true, ite_false] at hok ⊢
      have hst_ok : (foldC1 m a c0 (R8T.ofFn fun v => aDegF m a v) auts
          (auts.filter fun p => permBits p m c0 == c0)
          (colsAfterC0F m (choicesFast m a) (R8T.ofFn fun v => aDegF m a v) c0 auts)
          (((validC1s m a c0 auts).drop lo).take (hi - lo)) false).ok = true := by
        unfold flushAllMid at hok; dsimp only at hok
        set s2 := flushM m a auts false (flushQ m a auts false _)
        have hs2 : s2.ok = true := by
          cases h2 : s2.ok
          · simp [h2] at hok
          · rfl
        exact flushQ_ok_imp m a auts false _ (flushM_ok_imp m a auts false _ hs2)
      exact flushAllMid_present hlo hhi hg hs ha haut
        (foldC1_inv hlo hhi hg hs ha haut g hgmem hglt hgord hgfc hg0 _ hg1 hst_ok)
        (foldC1_noLeaves _ _ _ _ _ _ _ _ StreamState.init rfl) hok
  obtain ⟨h, hh, hc⟩ := hp
  exact hr G hg hs h (Nat.zero_le h) (hh.trans_le hmeta.2) hh hc

def checkC0ToC1Meta (m a : ℕ) (auts : List (List ℕ)) (idx c0 nC1 : ℕ) : Bool :=
  auts.all (autValid m a) && (((validC0s m a auts).drop idx).take 1 == [c0]) && decide ((validC1s m a c0 auts).length ≤ nC1)

theorem c0SliceCovered_of_c1Full {m a idx c0 nC1 : ℕ} {auts : List (List ℕ)}
    (hlo : 4 ≤ m) (hhi : m ≤ 8)
    (hmeta : checkC0ToC1Meta m a auts idx c0 nC1 = true)
    (hc1 : C1SliceCovered m a auts c0 0 nC1) :
    C0SliceCovered m a auts idx (idx + 1) := by
  unfold checkC0ToC1Meta at hmeta
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmeta
  obtain ⟨⟨haut, hsing⟩, hlen⟩ := hmeta
  intro G hg hs ha f hfc hflt hf0mem
  have hsub : idx + 1 - idx = 1 := by omega
  rw [hsub, hsing, List.mem_singleton] at hf0mem
  obtain ⟨g, hgmem, hglt, hgord, hgfc⟩ := graph_bCols hhi hg hs.toNormal ha
  have hfg : ∀ j < 12 - m, g j = f j := fun j hj => by
    apply Nat.eq_of_testBit_eq; intro u
    by_cases hum : u < m
    · exact Bool.eq_iff_iff.mpr ((hgfc u hum j hj).trans (hfc u hum j hj).symm)
    · rw [Nat.testBit_eq_false_of_lt ((hglt j hj).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum))),
          Nat.testBit_eq_false_of_lt ((hflt j hj).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hum)))]
  have hg0 : g 0 = c0 := (hfg 0 (by omega)).trans hf0mem
  have hg1_in : g 1 ∈ validC1s m a c0 auts := by
    unfold validC1s
    rw [List.mem_filter]
    have hcols1_eq : colsAfterC0F m (choicesFast m a) (R8T.ofFn fun v => aDegF m a v) c0 auts =
        colsAfterC0 m a (g 0) auts := by
      rw [← hg0]; unfold colsAfterC0F colsAfterC0; rw [choicesFast_eq hhi, forbMaskF_eq hhi]
    refine ⟨hcols1_eq ▸ cols_mem_afterC0 hhi hg hs.toNormal ha haut hgmem hglt hgord hgfc 1 (by decide) (by omega), ?_⟩
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨hpA, hst0⟩ := List.mem_filter.mp hp
    rw [beq_iff_eq] at hst0
    exact decide_eq_true (stab_col_le hhi hs.toNormal ha (List.all_eq_true.mp haut p hpA) g hgfc hglt (hg0.symm ▸ hst0) 1 le_rfl (by omega))
  have hf1_in : f 1 ∈ ((validC1s m a c0 auts).drop 0).take (nC1 - 0) := by
    rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le hlen, ← hfg 1 (by omega)]
    exact hg1_in
  exact hc1 G hg hs ha f hfc hflt hf0mem hf1_in

end Vizing13
