import Mathlib
import Conjectures.ArxivProblems.OrderedTriples.Grid
-- Adapted from Aydin Heugh, 2026-12-06, lts/LohLTS.lean.
-- https://doi.org/10.5281/zenodo.24913374 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/)
-- Port to version 4.36.0, omit TWY corollaries and specialize to the finite list inequality.

-- ===== M4Stack =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- One interval: increments and the marked inverse density of the birth at its start. -/
structure Ival where
  dx : ℝ
  dy : ℝ
  df : ℝ
  ρ : ℝ

variable (iv : ℕ → Ival)

/-- A pool is an index range `[lo, hi)`. Its sums: -/
def segDx (P : ℕ × ℕ) : ℝ := ∑ k ∈ Ico P.1 P.2, (iv k).dx
def segDy (P : ℕ × ℕ) : ℝ := ∑ k ∈ Ico P.1 P.2, (iv k).dy
def segDf (P : ℕ × ℕ) : ℝ := ∑ k ∈ Ico P.1 P.2, (iv k).df
def marks (P : ℕ × ℕ) : ℝ := ∑ k ∈ Ico P.1 P.2, (iv k).ρ

/-- Geometric charge `Δx Δy / Δf` and the two means `Δf/Δx`, `Δf/Δy`. -/
def charge (P : ℕ × ℕ) : ℝ := segDx iv P * segDy iv P / segDf iv P
def meanX (P : ℕ × ℕ) : ℝ := segDf iv P / segDx iv P
def meanY (P : ℕ × ℕ) : ℝ := segDf iv P / segDy iv P

/-- Merge the top of the stack (head) into the pool below while either mean strictly exceeds the one
below (fuel = stack length). -/
def mergeStepN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, s => s
  | n + 1, t :: b :: rest =>
      if meanX iv b < meanX iv t ∨ meanY iv b < meanY iv t then mergeStepN n ((b.1, t.2) :: rest)
      else t :: b :: rest
  | _ + 1, s => s

def mergeStep (s : List (ℕ × ℕ)) : List (ℕ × ℕ) := mergeStepN iv s.length s

/-- Run the stack over the singletons `[k, k+1)`, `k < K`. The top of the stack is the head. -/
def runStack (K : ℕ) : List (ℕ × ℕ) :=
  (List.range K).foldl (fun st k => mergeStep iv ((k, k + 1) :: st)) []

/-- The consecutive blocks `[c₀,c₁), [c₁,c₂), …` cut out by a list of cut points. -/
def blocksOf (cuts : List ℕ) : List (ℕ × ℕ) := List.zip cuts cuts.tail

/-- **Geometric hypothesis** (proved in M4b). For an index range `[lo, b]` split by cuts
`lo = c₀ < c₁ < … < c_k = b` into old pools with nonincreasing means, such that the merged range `[lo, b+1)`
dominates every old pool on one common mean axis, the mark of interval `b` is at most the merged charge
minus the old pools' charges. With no old pools (`cuts = [b]`) this is the window bound. -/
def ChainHyp (K : ℕ) : Prop :=
  ∀ (cuts : List ℕ) (lo b : ℕ), b < K → cuts.head? = some lo → cuts.getLast? = some b →
    cuts.IsChain (· < ·) →
    (blocksOf cuts).IsChain (fun P Q => meanX iv Q ≤ meanX iv P ∧ meanY iv Q ≤ meanY iv P) →
    ((∀ P ∈ blocksOf cuts, meanX iv P ≤ meanX iv (lo, b + 1)) ∨
     (∀ P ∈ blocksOf cuts, meanY iv P ≤ meanY iv (lo, b + 1))) →
    (iv b).ρ ≤ charge iv (lo, b + 1) - ((blocksOf cuts).map (charge iv)).sum

/-- A stack (top first) of consecutive ranges `[a, c)` whose union is `[0, hi)`. -/
inductive Consec : List (ℕ × ℕ) → ℕ → Prop
  | nil : Consec [] 0
  | cons (a c : ℕ) (rest : List (ℕ × ℕ)) : a < c → Consec rest a → Consec ((a, c) :: rest) c

/-- Sums over the pools of a consecutive stack are sums over `[0, hi)`. -/
lemma sum_consec (f : ℕ → ℝ) (s : List (ℕ × ℕ)) (hi : ℕ) (h : Consec s hi) :
    (s.map (fun P => ∑ k ∈ Ico P.1 P.2, f k)).sum = ∑ k ∈ range hi, f k := by
  induction h with
  | nil => simp
  | cons a c rest hac _ ih =>
    rw [List.map_cons, List.sum_cons, ih, add_comm]
    exact Finset.sum_range_add_sum_Ico f hac.le

/-- Merging keeps a stack consecutive. -/
lemma mergeStepN_consec (n : ℕ) : ∀ (s : List (ℕ × ℕ)) (hi : ℕ), Consec s hi →
    Consec (mergeStepN iv n s) hi := by
  induction n with
  | zero => exact fun s hi h => h
  | succ n ih =>
    intro s hi h
    rcases h with _ | ⟨a, c, rest, hac, hrest⟩
    · exact Consec.nil
    · rcases hrest with _ | ⟨a', c', rest', hac', hrest'⟩
      · exact Consec.cons _ _ _ hac Consec.nil
      · simp only [mergeStepN]
        split_ifs
        · exact ih _ _ (Consec.cons _ _ _ (lt_trans hac' hac) hrest')
        · exact Consec.cons _ _ _ hac (Consec.cons _ _ _ hac' hrest')

lemma runStack_succ (K : ℕ) : runStack iv (K + 1) = mergeStep iv ((K, K + 1) :: runStack iv K) := by
  simp only [runStack, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma consec_runStack (K : ℕ) : Consec (runStack iv K) K := by
  induction K with
  | zero => exact Consec.nil
  | succ K ih =>
    rw [runStack_succ]
    exact mergeStepN_consec iv _ _ _ (Consec.cons _ _ _ (Nat.lt_succ_self K) ih)

/-- **Stack structure.** The pools of `runStack K` are consecutive ranges partitioning `[0, K)`.
Informal: induction on `K`. A push adds `[K, K+1)`, and a merge joins two adjacent ranges. -/
theorem runStack_partition (K : ℕ) :
    ∑ k ∈ range K, (iv k).ρ = ((runStack iv K).map (marks iv)).sum ∧
    ∑ k ∈ range K, (iv k).dx = ((runStack iv K).map (segDx iv)).sum ∧
    ∑ k ∈ range K, (iv k).dy = ((runStack iv K).map (segDy iv)).sum ∧
    ∑ k ∈ range K, (iv k).df = ((runStack iv K).map (segDf iv)).sum := by
  have h := consec_runStack iv K
  exact ⟨(sum_consec (fun k => (iv k).ρ) _ _ h).symm, (sum_consec (fun k => (iv k).dx) _ _ h).symm,
    (sum_consec (fun k => (iv k).dy) _ _ h).symm, (sum_consec (fun k => (iv k).df) _ _ h).symm⟩

/-- Every pool of a consecutive stack is a nonempty range inside `[0, hi)`. -/
lemma consec_mem (s : List (ℕ × ℕ)) (hi : ℕ) (h : Consec s hi) : ∀ P ∈ s, P.1 < P.2 ∧ P.2 ≤ hi := by
  induction h with
  | nil => intro P hP; simp at hP
  | cons a c rest hac _ ih =>
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hP'
    · exact ⟨hac, le_rfl⟩
    · have h2 := ih P hP'
      exact ⟨h2.1, h2.2.trans hac.le⟩

lemma consec_cons {P : ℕ × ℕ} {l : List (ℕ × ℕ)} {h : ℕ} (hc : Consec (P :: l) h) :
    h = P.2 ∧ P.1 < P.2 ∧ Consec l P.1 := by
  rcases hc with _ | ⟨a, c, rest, hac, hrest⟩
  exact ⟨rfl, hac, hrest⟩

lemma consec_suffix (l₁ : List (ℕ × ℕ)) : ∀ (l₂ : List (ℕ × ℕ)) (hi : ℕ), Consec (l₁ ++ l₂) hi →
    ∃ h', Consec l₂ h' := by
  induction l₁ with
  | nil => exact fun l₂ hi h => ⟨hi, h⟩
  | cons P l₁ ih =>
    intro l₂ hi h
    rw [List.cons_append] at h
    rcases h with _ | ⟨a, c, rest, _, hrest⟩
    exact ih l₂ _ hrest

/-- A pool over a nonempty range has positive sums. -/
lemma pool_pos {K : ℕ} (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df) {P : ℕ × ℕ}
    (hP : P.1 < P.2) (hK : P.2 ≤ K) : 0 < segDx iv P ∧ 0 < segDy iv P ∧ 0 < segDf iv P := by
  have hne : (Ico P.1 P.2).Nonempty := Finset.nonempty_Ico.mpr hP
  have hk : ∀ k ∈ Ico P.1 P.2, k < K := fun k hk => lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hK
  exact ⟨Finset.sum_pos (fun k h => (hpos k (hk k h)).1) hne,
    Finset.sum_pos (fun k h => (hpos k (hk k h)).2.1) hne,
    Finset.sum_pos (fun k h => (hpos k (hk k h)).2.2) hne⟩

/-- One merge pass leaves a chain if the part below the new top was a chain (enough fuel). -/
lemma mergeStepN_chain (n : ℕ) : ∀ (t : ℕ × ℕ) (rest : List (ℕ × ℕ)),
    rest.IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) → rest.length ≤ n → (mergeStepN iv n (t :: rest)).IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) := by
  induction n with
  | zero =>
    intro t rest _ hlen
    rcases rest with _ | ⟨b, rest'⟩
    · exact List.isChain_singleton _
    · simp at hlen
  | succ n ih =>
    intro t rest hch hlen
    rcases rest with _ | ⟨b, rest'⟩
    · exact List.isChain_singleton _
    · simp only [mergeStepN]
      split_ifs with h
      · exact ih _ _ hch.tail (by simpa using hlen)
      · rw [not_or, not_lt, not_lt] at h
        exact List.isChain_cons_cons.mpr ⟨⟨h.1, h.2⟩, hch⟩

/-- The head of a chain has the smallest means. -/
lemma chain_head_le (t : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (t :: l).IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) → ∀ Q ∈ t :: l, meanX iv t ≤ meanX iv Q ∧ meanY iv t ≤ meanY iv Q := by
  induction l generalizing t with
  | nil =>
    intro _ Q hQ
    rw [List.mem_singleton.mp hQ]
    exact ⟨le_rfl, le_rfl⟩
  | cons b l ih =>
    intro h Q hQ
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · exact ⟨le_rfl, le_rfl⟩
    · have h2 := ih b h.2 Q hQ'
      exact ⟨h.1.1.trans h2.1, h.1.2.trans h2.2⟩

lemma list_sum_sub (g h : ℕ × ℕ → ℝ) (l : List (ℕ × ℕ)) :
    (l.map (fun x => g x - h x)).sum = (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma list_sum_zero (f : ℕ × ℕ → ℝ) (l : List (ℕ × ℕ)) :
    (∀ x ∈ l, 0 ≤ f x) → (l.map f).sum = 0 → ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro _ _ x hx; simp at hx
  | cons a l ih =>
    intro h0 hs x hx
    rw [List.map_cons, List.sum_cons] at hs
    have ha := h0 a (by simp)
    have hl : 0 ≤ (l.map f).sum := List.sum_nonneg (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact h0 z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith
    · exact ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) (by linarith) x hx'

/-- **Stack means are nonincreasing** from bottom to top after every append.
Informal: `mergeStep` stops only when the top's means are both ≤ the next pool's, and a merge of two
pools has means between theirs (mediant inequality). -/
theorem runStack_means (K : ℕ) :
    (runStack iv K).IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) := by
  induction K with
  | zero => exact List.isChain_nil
  | succ K ih =>
    rw [runStack_succ]
    unfold mergeStep
    exact mergeStepN_chain iv _ _ _ ih (by simp)

/-- Every final pool has both means at most one (initial segment hypothesis plus the means chain). -/
lemma pool_means_le_one (K : ℕ) (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (hpre : ∀ k ≤ K, segDf iv (0, k) ≤ segDx iv (0, k) ∧ segDf iv (0, k) ≤ segDy iv (0, k)) :
    ∀ P ∈ runStack iv K, segDf iv P ≤ segDx iv P ∧ segDf iv P ≤ segDy iv P := by
  intro P hP
  have hmem := consec_mem _ _ (consec_runStack iv K) P hP
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hP
  have hc := consec_runStack iv K
  have hch := runStack_means iv K
  rw [hsplit] at hc hch
  obtain ⟨h', hc'⟩ := consec_suffix _ _ _ hc
  have hch' : (P :: l₂).IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) := hch.right_of_append
  obtain ⟨rfl, -, -⟩ := consec_cons hc'
  have hhead := chain_head_le iv P l₂ hch'
  have hmem' := consec_mem _ _ hc'
  have eX := sum_consec (fun k => (iv k).dx) _ _ hc'
  have eY := sum_consec (fun k => (iv k).dy) _ _ hc'
  have eF := sum_consec (fun k => (iv k).df) _ _ hc'
  have hpre' := hpre P.2 hmem.2
  have h0 : 0 < P.2 := lt_of_le_of_lt (Nat.zero_le _) hmem.1
  have hX0 : 0 < ∑ k ∈ range P.2, (iv k).dx :=
    Finset.sum_pos (fun k hk => (hpos k (lt_of_lt_of_le (Finset.mem_range.mp hk) hmem.2)).1)
      (Finset.nonempty_range_iff.mpr h0.ne')
  have hY0 : 0 < ∑ k ∈ range P.2, (iv k).dy :=
    Finset.sum_pos (fun k hk => (hpos k (lt_of_lt_of_le (Finset.mem_range.mp hk) hmem.2)).2.1)
      (Finset.nonempty_range_iff.mpr h0.ne')
  have r : ∀ f : ℕ → ℝ, ∑ k ∈ Ico (0 : ℕ) P.2, f k = ∑ k ∈ range P.2, f k := fun f => by
    rw [Finset.range_eq_Ico]
  have hpX : ∑ k ∈ range P.2, (iv k).df ≤ ∑ k ∈ range P.2, (iv k).dx := by
    have h := hpre'.1
    unfold segDf segDx at h
    simpa only [r] using h
  have hpY : ∑ k ∈ range P.2, (iv k).df ≤ ∑ k ∈ range P.2, (iv k).dy := by
    have h := hpre'.2
    unfold segDf segDy at h
    simpa only [r] using h
  have hPpos := pool_pos iv hpos hmem.1 hmem.2
  have keyX : meanX iv P * ∑ k ∈ range P.2, (iv k).dx ≤ ∑ k ∈ range P.2, (iv k).df := by
    rw [← eX, ← eF, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun Q hQ => ?_
    have hQpos := pool_pos iv hpos (hmem' Q hQ).1 ((hmem' Q hQ).2.trans hmem.2)
    have h2 : meanX iv P ≤ segDf iv Q / segDx iv Q := (hhead Q hQ).1
    exact (le_div_iff₀ hQpos.1).mp h2
  have keyY : meanY iv P * ∑ k ∈ range P.2, (iv k).dy ≤ ∑ k ∈ range P.2, (iv k).df := by
    rw [← eY, ← eF, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun Q hQ => ?_
    have hQpos := pool_pos iv hpos (hmem' Q hQ).1 ((hmem' Q hQ).2.trans hmem.2)
    have h2 : meanY iv P ≤ segDf iv Q / segDy iv Q := (hhead Q hQ).2
    exact (le_div_iff₀ hQpos.2.1).mp h2
  have mX : meanX iv P ≤ 1 := by nlinarith [keyX, hpX, hX0]
  have mY : meanY iv P ≤ 1 := by nlinarith [keyY, hpY, hY0]
  exact ⟨(div_le_one hPpos.1).mp mX, (div_le_one hPpos.2.1).mp mY⟩

/-- Mediant: adding a later pool with a larger mean does not lower the mean. -/
lemma mediant_le {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a / b < c / d) :
    a / b ≤ (a + c) / (b + d) := by
  rw [div_lt_div_iff₀ hb hd] at h
  rw [div_le_div_iff₀ hb (by linarith)]
  linarith

lemma exists_cons_of_head? {l : List ℕ} {x : ℕ} (h : l.head? = some x) : ∃ tl, l = x :: tl := by
  cases l with
  | nil => simp at h
  | cons y tl =>
    simp only [List.head?_cons, Option.some.injEq] at h
    exact ⟨tl, by rw [h]⟩

/-- Invariant of one merge pass at step `b`: `t = [a, b+1)` is the current top, `L` the pools already
merged into it (oldest first), `s` the rest of the old stack (top first). -/
def MergeInv (b : ℕ) (t : ℕ × ℕ) (s L : List (ℕ × ℕ)) : Prop :=
  t.2 = b + 1 ∧ t.1 ≤ b ∧
  (L.map Prod.fst ++ [b]).head? = some t.1 ∧
  (L.map Prod.fst ++ [b]).IsChain (· < ·) ∧
  blocksOf (L.map Prod.fst ++ [b]) = L ∧
  L.IsChain (fun P Q => meanX iv Q ≤ meanX iv P ∧ meanY iv Q ≤ meanY iv P) ∧
  ((∀ P ∈ L, meanX iv P ≤ meanX iv t) ∨ (∀ P ∈ L, meanY iv P ≤ meanY iv t)) ∧
  marks iv t = (L.map (marks iv)).sum + (iv b).ρ ∧
  (∀ P ∈ L, marks iv P ≤ charge iv P) ∧
  (∀ P ∈ s, marks iv P ≤ charge iv P) ∧
  (∀ P ∈ L, ∀ Q ∈ s, meanX iv P ≤ meanX iv Q ∧ meanY iv P ≤ meanY iv Q) ∧
  s.IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) ∧
  Consec s t.1

/-- One merge keeps the invariant. -/
lemma mergeInv_step (K b : ℕ) (hbK : b < K)
    (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (t B : ℕ × ℕ) (s L : List (ℕ × ℕ)) (hI : MergeInv iv b t (B :: s) L)
    (hcond : meanX iv B < meanX iv t ∨ meanY iv B < meanY iv t) :
    MergeInv iv b (B.1, t.2) s (B :: L) := by
  obtain ⟨ht2, htb, hhead, hcch, hblk, hLch, _, hmarks, hL, hs, hLs, hsch, hcons⟩ := hI
  obtain ⟨hBt, hB12, hcons'⟩ := consec_cons hcons
  obtain ⟨tl, htl⟩ := exists_cons_of_head? hhead
  have hc' : (B :: L).map Prod.fst ++ [b] = B.1 :: t.1 :: tl := by
    rw [List.map_cons, List.cons_append, htl]
  have hBpos := pool_pos iv hpos hB12 (by omega)
  have htpos := pool_pos iv hpos (P := t) (by omega) (by omega)
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ Ico B.1 t.2, f k =
      ∑ k ∈ Ico B.1 B.2, f k + ∑ k ∈ Ico t.1 t.2, f k := fun f => by
    rw [hBt]
    exact (Finset.sum_Ico_consecutive f hB12.le (by omega)).symm
  have eX : segDx iv (B.1, t.2) = segDx iv B + segDx iv t := by
    unfold segDx
    exact hsplit (fun k => (iv k).dx)
  have eY : segDy iv (B.1, t.2) = segDy iv B + segDy iv t := by
    unfold segDy
    exact hsplit (fun k => (iv k).dy)
  have eF : segDf iv (B.1, t.2) = segDf iv B + segDf iv t := by
    unfold segDf
    exact hsplit (fun k => (iv k).df)
  have eM : marks iv (B.1, t.2) = marks iv B + marks iv t := by
    unfold marks
    exact hsplit (fun k => (iv k).ρ)
  refine ⟨ht2, by omega, by rw [hc']; rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun P hP => hs P (by simp [hP]),
    ?_, hsch.tail, hcons'⟩
  · rw [hc']
    refine List.isChain_cons_cons.mpr ⟨by omega, ?_⟩
    rw [← htl]
    exact hcch
  · have e1 : blocksOf (t.1 :: tl) = L := by
      rw [← htl]
      exact hblk
    rw [hc']
    unfold blocksOf at e1 ⊢
    simp only [List.tail_cons] at e1 ⊢
    rw [List.zip_cons_cons, e1, hBt]
  · cases L with
    | nil => exact List.isChain_singleton _
    | cons P0 L0 =>
      exact List.isChain_cons_cons.mpr ⟨hLs P0 (by simp) B (by simp), hLch⟩
  · rcases hcond with hX | hY
    · have hmed : meanX iv B ≤ meanX iv (B.1, t.2) := by
        unfold meanX at hX ⊢
        rw [eF, eX]
        exact mediant_le hBpos.1 htpos.1 hX
      left
      intro P hP
      rcases List.mem_cons.mp hP with hPB | hP'
      · rw [hPB]
        exact hmed
      · exact (hLs P hP' B (by simp)).1.trans hmed
    · have hmed : meanY iv B ≤ meanY iv (B.1, t.2) := by
        unfold meanY at hY ⊢
        rw [eF, eY]
        exact mediant_le hBpos.2.1 htpos.2.1 hY
      right
      intro P hP
      rcases List.mem_cons.mp hP with hPB | hP'
      · rw [hPB]
        exact hmed
      · exact (hLs P hP' B (by simp)).2.trans hmed
  · rw [eM, hmarks, List.map_cons, List.sum_cons]
    ring
  · intro P hP
    rcases List.mem_cons.mp hP with hPB | hP'
    · rw [hPB]
      exact hs B (by simp)
    · exact hL P hP'
  · intro P hP Q hQ
    rcases List.mem_cons.mp hP with hPB | hP'
    · rw [hPB]
      exact chain_head_le iv B s hsch Q (by simp [hQ])
    · exact hLs P hP' Q (by simp [hQ])

/-- When the pass stops, the top satisfies the invariant (this is where `ChainHyp` is used). -/
lemma mergeInv_top (K b : ℕ) (hbK : b < K) (hchain : ChainHyp iv K) (t : ℕ × ℕ)
    (s L : List (ℕ × ℕ)) (hI : MergeInv iv b t s L) : marks iv t ≤ charge iv t := by
  obtain ⟨ht2, -, hhead, hcch, hblk, hLch, hdom, hmarks, hL, -, -, -, -⟩ := hI
  have hlast : (L.map Prod.fst ++ [b]).getLast? = some b := by simp
  have ht : t = (t.1, b + 1) := Prod.ext rfl ht2
  have h := hchain (L.map Prod.fst ++ [b]) t.1 b hbK hhead hlast hcch (by rw [hblk]; exact hLch)
    (by rw [hblk, ← ht]; exact hdom)
  rw [hblk, ← ht] at h
  have hsum : (L.map (marks iv)).sum ≤ (L.map (charge iv)).sum := List.sum_le_sum hL
  linarith

/-- A whole merge pass keeps every pool's marks below its charge. -/
lemma mergeInv_run (K b : ℕ) (hbK : b < K)
    (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df) (hchain : ChainHyp iv K) (n : ℕ) :
    ∀ (t : ℕ × ℕ) (s L : List (ℕ × ℕ)), MergeInv iv b t s L →
      ∀ P ∈ mergeStepN iv n (t :: s), marks iv P ≤ charge iv P := by
  have stop : ∀ (t : ℕ × ℕ) (s L : List (ℕ × ℕ)), MergeInv iv b t s L →
      ∀ P ∈ t :: s, marks iv P ≤ charge iv P := by
    intro t s L hI P hP
    have htop := mergeInv_top iv K b hbK hchain t s L hI
    obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := hI
    rcases List.mem_cons.mp hP with hPt | hP'
    · rw [hPt]
      exact htop
    · exact hs P hP'
  induction n with
  | zero =>
    intro t s L hI
    exact stop t s L hI
  | succ n ih =>
    intro t s L hI
    rcases s with _ | ⟨B, s'⟩
    · exact stop t [] L hI
    · simp only [mergeStepN]
      split_ifs with hc
      · exact ih _ _ _ (mergeInv_step iv K b hbK hpos t B s' L hI hc)
      · exact stop t (B :: s') L hI

/-- **Stack invariant** (§5.4): every pool's marks are at most its charge.
Informal: push: the singleton bound (`ChainHyp` with `cuts = [b]`). Merge: at the last pop the pre-merge
top's mean exceeds the left pool's mean on one axis. Averaging keeps this dominance, and the earliest
popped pool dominated all other popped pools in both means (old invariant). So the merged pool dominates
every popped pool on one common axis, and `ChainHyp` applies with the popped pools as blocks. Their marks
were ≤ their charges, so `marks(merged) ≤ Σ charges(old) + (charge(merged) − Σ charges(old))`. -/
theorem runStack_invariant (K : ℕ) (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (hchain : ChainHyp iv K) :
    ∀ P ∈ runStack iv K, marks iv P ≤ charge iv P := by
  have key : ∀ b, b ≤ K → ∀ P ∈ runStack iv b, marks iv P ≤ charge iv P := by
    intro b
    induction b with
    | zero =>
      intro _ P hP
      simp [runStack] at hP
    | succ b ih =>
      intro hb
      rw [runStack_succ]
      unfold mergeStep
      have hbK : b < K := by omega
      refine mergeInv_run iv K b hbK hpos hchain _ (b, b + 1) (runStack iv b) [] ?_
      refine ⟨rfl, le_refl _, rfl, List.isChain_singleton _, rfl, List.isChain_nil, Or.inl (by simp), ?_,
        by simp, ih (by omega), by simp, runStack_means iv b, consec_runStack iv b⟩
      simp [marks]
  exact key K (le_refl K)

/-- **Final pools have both means one** under uniform margins.
Informal: the first pool starts at 0 and the initial segment hypothesis (`F(x, y) ≤ min(x, y)`) gives both its
means ≤ 1. By `runStack_means` every pool then has both means ≤ 1, and since the totals agree
(`Σ df = Σ dx = Σ dy`) every mean is exactly 1, so each charge equals `Δx` and the charges sum to `m`. -/
theorem runStack_charges (K : ℕ) (m : ℝ) (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (hpre : ∀ k ≤ K, segDf iv (0, k) ≤ segDx iv (0, k) ∧ segDf iv (0, k) ≤ segDy iv (0, k))
    (htot : segDx iv (0, K) = m ∧ segDy iv (0, K) = m ∧ segDf iv (0, K) = m) :
    ((runStack iv K).map (charge iv)).sum = m := by
  have hle := pool_means_le_one iv K hpos hpre
  have hpart := runStack_partition iv K
  have tot : ∀ f : ℕ → ℝ, ∑ k ∈ range K, f k = ∑ k ∈ Ico 0 K, f k := fun f => by
    rw [Finset.range_eq_Ico]
  have sX : ((runStack iv K).map (segDx iv)).sum = m := by
    rw [← hpart.2.1, tot]
    exact htot.1
  have sY : ((runStack iv K).map (segDy iv)).sum = m := by
    rw [← hpart.2.2.1, tot]
    exact htot.2.1
  have sF : ((runStack iv K).map (segDf iv)).sum = m := by
    rw [← hpart.2.2.2, tot]
    exact htot.2.2
  have eqX := list_sum_zero (fun P => segDx iv P - segDf iv P) (runStack iv K)
    (fun P hP => sub_nonneg.mpr (hle P hP).1) (by rw [list_sum_sub, sX, sF, sub_self])
  have eqY := list_sum_zero (fun P => segDy iv P - segDf iv P) (runStack iv K)
    (fun P hP => sub_nonneg.mpr (hle P hP).2) (by rw [list_sum_sub, sY, sF, sub_self])
  have hcharge : ∀ P ∈ runStack iv K, charge iv P = segDx iv P := by
    intro P hP
    have hPpos := pool_pos iv hpos (consec_mem _ _ (consec_runStack iv K) P hP).1
      (consec_mem _ _ (consec_runStack iv K) P hP).2
    have e : segDy iv P - segDf iv P = 0 := eqY P hP
    have hy : segDy iv P = segDf iv P := by linarith
    have hdf := hPpos.2.2.ne'
    unfold charge
    rw [hy]
    field_simp
  rw [List.map_congr_left hcharge, sX]

/-- **Proposition 6, abstract form**: the marks sum to at most `m`. -/
theorem marks_le (K : ℕ) (m : ℝ) (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (hchain : ChainHyp iv K)
    (hpre : ∀ k ≤ K, segDf iv (0, k) ≤ segDx iv (0, k) ∧ segDf iv (0, k) ≤ segDy iv (0, k))
    (htot : segDx iv (0, K) = m ∧ segDy iv (0, K) = m ∧ segDf iv (0, K) = m) :
    ∑ k ∈ range K, (iv k).ρ ≤ m := by
  rw [(runStack_partition iv K).1, ← runStack_charges iv K m hpos hpre htot]
  exact List.sum_le_sum fun P hP => runStack_invariant iv K hpos hchain P hP

end LohBlueprint

-- ===== M4Windows =====



open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- The interval data of a grid between consecutive selected cutoffs. -/
def gridIval (G : Grid) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C) (k : ℕ) : Ival :=
  ⟨G.X (cut (k + 1)).1 - G.X (cut k).1, G.Y (cut (k + 1)).2 - G.Y (cut k).2,
   G.cum (cut (k + 1)).1 (cut (k + 1)).2 - G.cum (cut k).1 (cut k).2, G.invDensity (cell k)⟩

/-- Selected births in processing order, the first processed cell first, then the far corner. -/
structure Selected (G : Grid) (π : Processing G) (K : ℕ) (cut : ℕ → ℕ × ℕ)
    (cell : ℕ → Fin G.R × Fin G.C) : Prop where
  pos : 0 < K
  birth : ∀ k < K, π.IsBirth (cell k)
  cut_eq : ∀ k < K, cut k = ((cell k).1.val, (cell k).2.val)
  ordered : ∀ k, k + 1 < K → π.rank (cell k) < π.rank (cell (k + 1))
  first : ∀ c, G.Occ c → π.rank (cell 0) ≤ π.rank c
  last : cut K = (G.R, G.C)

/-- A later birth lies in a strictly later row: just before it is processed its row has no processed
mass, while the earlier birth's row has some, and processed row masses are nonincreasing (progress). -/
lemma birth_row_lt (G : Grid) (π : Processing G) (hM : π.Progress) (c c' : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) (hc' : π.IsBirth c') (hlt : π.rank c < π.rank c') : c.1.val < c'.1.val := by
  by_contra h
  push Not at h
  have hle : c'.1 ≤ c.1 := h
  rcases hle.eq_or_lt with heq | hlt'
  · have hocc : G.Occ (c'.1, c.2) := by
      rw [heq]
      exact hc.1
    have h5 := hc'.2.1 c.2 hocc
    rw [heq] at h5
    simp only [Prod.mk.eta] at h5
    omega
  · have h0 : π.rowDone (π.rank c') c'.1 = 0 := by
      unfold Processing.rowDone
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hr
      · by_contra hne
        have hocc : G.Occ (c'.1, j) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
        have h6 := hc'.2.1 j hocc
        omega
      · rfl
    have hpos : G.a c.1 c.2 ≤ π.rowDone (π.rank c') c.1 := by
      unfold Processing.rowDone
      have h7 := Finset.single_le_sum
        (f := fun j => if π.rank (c.1, j) < π.rank c' then G.a c.1 j else 0)
        (fun j _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ c.2)
      simp only [Prod.mk.eta, if_pos hlt] at h7
      exact h7
    have h8 := (hM (π.rank c')).1 c'.1 c.1 hlt'.le
    rw [h0, zero_div] at h8
    have h9 : 0 < π.rowDone (π.rank c') c.1 / G.dx c.1 :=
      div_pos (lt_of_lt_of_le hc.1 hpos) (G.dx_pos _)
    linarith

/-- The same for columns. -/
lemma birth_col_lt (G : Grid) (π : Processing G) (hM : π.Progress) (c c' : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) (hc' : π.IsBirth c') (hlt : π.rank c < π.rank c') : c.2.val < c'.2.val := by
  by_contra h
  push Not at h
  have hle : c'.2 ≤ c.2 := h
  rcases hle.eq_or_lt with heq | hlt'
  · have hocc : G.Occ (c.1, c'.2) := by
      rw [heq]
      exact hc.1
    have h5 := hc'.2.2 c.1 hocc
    rw [heq] at h5
    simp only [Prod.mk.eta] at h5
    omega
  · have h0 : π.colDone (π.rank c') c'.2 = 0 := by
      unfold Processing.colDone
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hr
      · by_contra hne
        have hocc : G.Occ (i, c'.2) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
        have h6 := hc'.2.2 i hocc
        omega
      · rfl
    have hpos : G.a c.1 c.2 ≤ π.colDone (π.rank c') c.2 := by
      unfold Processing.colDone
      have h7 := Finset.single_le_sum
        (f := fun i => if π.rank (i, c.2) < π.rank c' then G.a i c.2 else 0)
        (fun i _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ c.1)
      simp only [Prod.mk.eta, if_pos hlt] at h7
      exact h7
    have h8 := (hM (π.rank c')).2 c'.2 c.2 hlt'.le
    rw [h0, zero_div] at h8
    have h9 : 0 < π.colDone (π.rank c') c.2 / G.dy c.2 :=
      div_pos (lt_of_lt_of_le hc.1 hpos) (G.dy_pos _)
    linarith

/-- The first processed occupied cell is in row 0. -/
lemma first_row_zero (G : Grid) (π : Processing G) (hM : π.Progress) (c : Fin G.R × Fin G.C)
    (hc : G.Occ c) (hfirst : ∀ c', G.Occ c' → π.rank c ≤ π.rank c') : c.1.val = 0 := by
  by_contra h
  have hR : 0 < G.R := lt_of_le_of_lt (Nat.zero_le _) c.1.isLt
  have h0 : π.rowDone (π.rank c + 1) ⟨0, hR⟩ = 0 := by
    unfold Processing.rowDone
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hr
    · by_contra hne
      have hocc : G.Occ (⟨0, hR⟩, j) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
      have h6 := hfirst _ hocc
      have heq : π.rank (⟨0, hR⟩, j) = π.rank c := by omega
      have h7 := congrArg (fun x : Fin G.R × Fin G.C => x.1.val) (π.inj heq)
      simp only at h7
      exact h (h7.symm)
    · rfl
  have hpos : G.a c.1 c.2 ≤ π.rowDone (π.rank c + 1) c.1 := by
    unfold Processing.rowDone
    have h7 := Finset.single_le_sum
      (f := fun j => if π.rank (c.1, j) < π.rank c + 1 then G.a c.1 j else 0)
      (fun j _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ c.2)
    simp only [Prod.mk.eta, if_pos (Nat.lt_succ_self _)] at h7
    exact h7
  have h8 := (hM (π.rank c + 1)).1 ⟨0, hR⟩ c.1 (Fin.mk_le_of_le_val (Nat.zero_le _))
  rw [h0, zero_div] at h8
  have h9 : 0 < π.rowDone (π.rank c + 1) c.1 / G.dx c.1 :=
    div_pos (lt_of_lt_of_le hc hpos) (G.dx_pos _)
  linarith

/-- The first processed occupied cell is in column 0. -/
lemma first_col_zero (G : Grid) (π : Processing G) (hM : π.Progress) (c : Fin G.R × Fin G.C)
    (hc : G.Occ c) (hfirst : ∀ c', G.Occ c' → π.rank c ≤ π.rank c') : c.2.val = 0 := by
  by_contra h
  have hC : 0 < G.C := lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
  have h0 : π.colDone (π.rank c + 1) ⟨0, hC⟩ = 0 := by
    unfold Processing.colDone
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hr
    · by_contra hne
      have hocc : G.Occ (i, ⟨0, hC⟩) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
      have h6 := hfirst _ hocc
      have heq : π.rank (i, ⟨0, hC⟩) = π.rank c := by omega
      have h7 := congrArg (fun x : Fin G.R × Fin G.C => x.2.val) (π.inj heq)
      simp only at h7
      exact h (h7.symm)
    · rfl
  have hpos : G.a c.1 c.2 ≤ π.colDone (π.rank c + 1) c.2 := by
    unfold Processing.colDone
    have h7 := Finset.single_le_sum
      (f := fun i => if π.rank (i, c.2) < π.rank c + 1 then G.a i c.2 else 0)
      (fun i _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ c.1)
    simp only [Prod.mk.eta, if_pos (Nat.lt_succ_self _)] at h7
    exact h7
  have h8 := (hM (π.rank c + 1)).2 ⟨0, hC⟩ c.2 (Fin.mk_le_of_le_val (Nat.zero_le _))
  rw [h0, zero_div] at h8
  have h9 : 0 < π.colDone (π.rank c + 1) c.2 / G.dy c.2 :=
    div_pos (lt_of_lt_of_le hc hpos) (G.dy_pos _)
  linarith

/-- Crossing past row `r` raises the `x`-coordinate by at least its width. -/
lemma X_gap (G : Grid) (r : Fin G.R) (i' : ℕ) (h : r.val < i') : G.dx r ≤ G.X i' - G.X r.val := by
  unfold Grid.X
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun q : Fin G.R => (if q.val < i' then G.dx q else 0) - (if q.val < r.val then G.dx q else 0))
    (fun q _ => by
      have := G.dx_pos q
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ r)
  simp only [if_pos h, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

/-- Crossing past column `c` raises the `y`-coordinate by at least its width. -/
lemma Y_gap (G : Grid) (c : Fin G.C) (j' : ℕ) (h : c.val < j') : G.dy c ≤ G.Y j' - G.Y c.val := by
  unfold Grid.Y
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun q : Fin G.C => (if q.val < j' then G.dy q else 0) - (if q.val < c.val then G.dy q else 0))
    (fun q _ => by
      have := G.dy_pos q
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ c)
  simp only [if_pos h, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

/-- The cumulative mass grows by at least the mass of a cell that the larger corner passes. -/
lemma cum_gap (G : Grid) (c : Fin G.R × Fin G.C) (i' j' : ℕ) (h1 : c.1.val < i') (h2 : c.2.val < j') :
    G.a c.1 c.2 ≤ G.cum i' j' - G.cum c.1.val c.2.val := by
  unfold Grid.cum
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have hg : ∀ (r : Fin G.R) (q : Fin G.C), 0 ≤ (if r.val < i' ∧ q.val < j' then G.a r q else 0) -
      (if r.val < c.1.val ∧ q.val < c.2.val then G.a r q else 0) := fun r q => by
    have := G.a_nonneg r q
    split_ifs with ha hb <;> first | linarith | (exfalso; omega)
  have hrow := Finset.single_le_sum
    (f := fun q : Fin G.C => (if c.1.val < i' ∧ q.val < j' then G.a c.1 q else 0) -
      (if c.1.val < c.1.val ∧ q.val < c.2.val then G.a c.1 q else 0))
    (fun q _ => hg c.1 q) (Finset.mem_univ c.2)
  have hall := Finset.single_le_sum
    (f := fun r : Fin G.R => ∑ q : Fin G.C, ((if r.val < i' ∧ q.val < j' then G.a r q else 0) -
      (if r.val < c.1.val ∧ q.val < c.2.val then G.a r q else 0)))
    (fun r _ => Finset.sum_nonneg fun q _ => hg r q) (Finset.mem_univ c.1)
  simp only [h1, h2, true_and, lt_self_iff_false, false_and, if_true, if_false, sub_zero] at hrow hall
  exact le_trans hrow hall

/-- **Cutoffs increase strictly** (§5.1) and the first cutoff is the origin.
Informal: by monotone progress the first processed cell is in row 0 and column 0. A birth's row and
column are fresh, and earlier occupied lanes cannot lie beyond a fresh lane (precedence and progress), so
later birth cutoffs are strictly larger in both axes. The interval mass is positive because the starting
birth cell lies inside the window. -/
theorem cutoffs_increasing (G : Grid) (π : Processing G) (_hm : G.Margins1) (_hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) :
    cut 0 = (0, 0) ∧ ∀ k < K, 0 < (gridIval G cut cell k).dx ∧ 0 < (gridIval G cut cell k).dy ∧
      0 < (gridIval G cut cell k).df := by
  have hnext : ∀ k < K, (cell k).1.val < (cut (k + 1)).1 ∧ (cell k).2.val < (cut (k + 1)).2 := by
    intro k hk
    by_cases hk1 : k + 1 < K
    · rw [hS.cut_eq (k + 1) hk1]
      have hr := hS.ordered k hk1
      exact ⟨birth_row_lt G π hM _ _ (hS.birth k hk) (hS.birth (k + 1) hk1) hr,
        birth_col_lt G π hM _ _ (hS.birth k hk) (hS.birth (k + 1) hk1) hr⟩
    · have e : k + 1 = K := by omega
      rw [e, hS.last]
      exact ⟨(cell k).1.isLt, (cell k).2.isLt⟩
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hS.cut_eq 0 hS.pos]
    have hb := hS.birth 0 hS.pos
    rw [first_row_zero G π hM _ hb.1 hS.first, first_col_zero G π hM _ hb.1 hS.first]
  · obtain ⟨h1, h2⟩ := hnext k hk
    simp only [gridIval]
    rw [hS.cut_eq k hk]
    have hocc := (hS.birth k hk).1
    refine ⟨lt_of_lt_of_le (G.dx_pos _) (X_gap G _ _ h1), lt_of_lt_of_le (G.dy_pos _) (Y_gap G _ _ h2),
      lt_of_lt_of_le hocc (cum_gap G _ _ _ h1 h2)⟩

/-- Vertex spacing along rows, extended by `1` past the grid. -/
def Grid.hxs (G : Grid) (k : ℕ) : ℝ := if h : k < G.R then G.dx ⟨k, h⟩ else 1
/-- Vertex spacing along columns, extended by `1` past the grid. -/
def Grid.hys (G : Grid) (k : ℕ) : ℝ := if h : k < G.C then G.dy ⟨k, h⟩ else 1

lemma X_succ (G : Grid) (k : ℕ) (hk : k < G.R) : G.X (k + 1) - G.X k = G.dx ⟨k, hk⟩ := by
  unfold Grid.X
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro r _ hr
    have hr' : r.val ≠ k := fun h => hr (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Y_succ (G : Grid) (k : ℕ) (hk : k < G.C) : G.Y (k + 1) - G.Y k = G.dy ⟨k, hk⟩ := by
  unfold Grid.Y
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro r _ hr
    have hr' : r.val ≠ k := fun h => hr (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma cum_mono (G : Grid) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') : G.cum i j ≤ G.cum i' j' := by
  unfold Grid.cum
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
  have := G.a_nonneg r c
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

lemma birth_rowDone_zero (G : Grid) (π : Processing G) (c : Fin G.R × Fin G.C) (hc : π.IsBirth c) :
    π.rowDone (π.rank c) c.1 = 0 := by
  unfold Processing.rowDone
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hr
  · by_contra hne
    have hocc : G.Occ (c.1, j) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
    have h6 := hc.2.1 j hocc
    omega
  · rfl

lemma birth_colDone_zero (G : Grid) (π : Processing G) (c : Fin G.R × Fin G.C) (hc : π.IsBirth c) :
    π.colDone (π.rank c) c.2 = 0 := by
  unfold Processing.colDone
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hr
  · by_contra hne
    have hocc : G.Occ (i, c.2) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
    have h6 := hc.2.2 i hocc
    omega
  · rfl

/-- At the time of a birth `c'`, a column left of it has processed exactly its mass above `c'`. -/
lemma colDone_at_birth (G : Grid) (π : Processing G) (hP : π.Precedence) (hM : π.Progress)
    (c' : Fin G.R × Fin G.C) (hc' : π.IsBirth c') (j : Fin G.C) (hj : j.val < c'.2.val) :
    π.colDone (π.rank c') j = ∑ r : Fin G.R, if r.val < c'.1.val then G.a r j else 0 := by
  unfold Processing.colDone
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r.val < c'.1.val
  · rw [if_pos hr]
    by_cases ho : G.Occ (r, j)
    · have hne : (r, j) ≠ c' := by
        intro h
        apply absurd hj
        rw [← h]
        exact lt_irrefl _
      have hlt := hP (r, j) c' ho hc'.1 hne (Fin.le_iff_val_le_val.mpr hr.le)
        (Fin.le_iff_val_le_val.mpr hj.le)
      rw [if_pos hlt]
    · have ha : G.a r j = 0 := le_antisymm (not_lt.mp ho) (G.a_nonneg _ _)
      simp [ha]
  · rw [if_neg hr]
    by_contra hne
    split_ifs at hne with hlt
    · have hpos : 0 < G.a r j := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
      have h0 := birth_rowDone_zero G π c' hc'
      have hle : G.a r j ≤ π.rowDone (π.rank c') r := by
        unfold Processing.rowDone
        have h7 := Finset.single_le_sum
          (f := fun q => if π.rank (r, q) < π.rank c' then G.a r q else 0)
          (fun q _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ j)
        simp only [if_pos hlt] at h7
        exact h7
      have h8 := (hM (π.rank c')).1 c'.1 r (Fin.le_iff_val_le_val.mpr (not_lt.mp hr))
      rw [h0, zero_div] at h8
      have h9 : 0 < π.rowDone (π.rank c') r / G.dx r := div_pos (lt_of_lt_of_le hpos hle) (G.dx_pos _)
      linarith
    · exact hne rfl

/-- At the time of a birth `c'`, a row above it has processed exactly its mass left of `c'`. -/
lemma rowDone_at_birth (G : Grid) (π : Processing G) (hP : π.Precedence) (hM : π.Progress)
    (c' : Fin G.R × Fin G.C) (hc' : π.IsBirth c') (i : Fin G.R) (hi : i.val < c'.1.val) :
    π.rowDone (π.rank c') i = ∑ q : Fin G.C, if q.val < c'.2.val then G.a i q else 0 := by
  unfold Processing.rowDone
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.val < c'.2.val
  · rw [if_pos hq]
    by_cases ho : G.Occ (i, q)
    · have hne : (i, q) ≠ c' := by
        intro h
        apply absurd hi
        rw [← h]
        exact lt_irrefl _
      have hlt := hP (i, q) c' ho hc'.1 hne (Fin.le_iff_val_le_val.mpr hi.le)
        (Fin.le_iff_val_le_val.mpr hq.le)
      rw [if_pos hlt]
    · have ha : G.a i q = 0 := le_antisymm (not_lt.mp ho) (G.a_nonneg _ _)
      simp [ha]
  · rw [if_neg hq]
    by_contra hne
    split_ifs at hne with hlt
    · have hpos : 0 < G.a i q := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
      have h0 := birth_colDone_zero G π c' hc'
      have hle : G.a i q ≤ π.colDone (π.rank c') q := by
        unfold Processing.colDone
        have h7 := Finset.single_le_sum
          (f := fun r => if π.rank (r, q) < π.rank c' then G.a r q else 0)
          (fun r _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ i)
        simp only [if_pos hlt] at h7
        exact h7
      have h8 := (hM (π.rank c')).2 c'.2 q (Fin.le_iff_val_le_val.mpr (not_lt.mp hq))
      rw [h0, zero_div] at h8
      have h9 : 0 < π.colDone (π.rank c') q / G.dy q := div_pos (lt_of_lt_of_le hpos hle) (G.dy_pos _)
      linarith
    · exact hne rfl

/-- The next cutoff lies strictly beyond the birth cell and inside the grid. -/
lemma next_cut_bounds (G : Grid) (π : Processing G) (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ)
    (cell : ℕ → Fin G.R × Fin G.C) (hS : Selected G π K cut cell) (k : ℕ) (hk : k < K) :
    (cell k).1.val < (cut (k + 1)).1 ∧ (cell k).2.val < (cut (k + 1)).2 ∧
      (cut (k + 1)).1 ≤ G.R ∧ (cut (k + 1)).2 ≤ G.C := by
  have hb := hS.birth k hk
  by_cases hk1 : k + 1 < K
  · rw [hS.cut_eq (k + 1) hk1]
    have hr := hS.ordered k hk1
    exact ⟨birth_row_lt G π hM _ _ hb (hS.birth (k + 1) hk1) hr,
      birth_col_lt G π hM _ _ hb (hS.birth (k + 1) hk1) hr, (cell (k + 1)).1.isLt.le,
      (cell (k + 1)).2.isLt.le⟩
  · have e : k + 1 = K := by omega
    rw [e, hS.last]
    exact ⟨(cell k).1.isLt, (cell k).2.isLt, le_rfl, le_rfl⟩

/-- Far column edge of a window: the column slopes of `F(x_far, ·)` are nonincreasing. -/
lemma far_col_slope (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (k : ℕ) (hk : k < K) (j j' : Fin G.C) (hjj : j ≤ j')
    (hj' : j'.val < (cut (k + 1)).2) :
    (∑ r : Fin G.R, if r.val < (cut (k + 1)).1 then G.a r j' else 0) / G.dy j' ≤
    (∑ r : Fin G.R, if r.val < (cut (k + 1)).1 then G.a r j else 0) / G.dy j := by
  by_cases hk1 : k + 1 < K
  · have hb := hS.birth (k + 1) hk1
    have hc := hS.cut_eq (k + 1) hk1
    rw [hc] at hj' ⊢
    have hj : j.val < (cell (k + 1)).2.val := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hjj) hj'
    rw [← colDone_at_birth G π hP hM _ hb j hj, ← colDone_at_birth G π hP hM _ hb j' hj']
    exact (hM _).2 j j' hjj
  · have e : k + 1 = K := by omega
    rw [e, hS.last]
    have h1 : ∀ c : Fin G.C, (∑ r : Fin G.R, if r.val < G.R then G.a r c else 0) / G.dy c = 1 := by
      intro c
      have e2 : (∑ r : Fin G.R, if r.val < G.R then G.a r c else 0) = ∑ r : Fin G.R, G.a r c :=
        Finset.sum_congr rfl fun r _ => if_pos r.isLt
      rw [e2, hm.2 c]
      exact div_self (G.dy_pos c).ne'
    rw [h1, h1]

/-- Far row edge of a window: the row slopes of `F(·, y_far)` are nonincreasing. -/
lemma far_row_slope (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (k : ℕ) (hk : k < K) (i i' : Fin G.R) (hii : i ≤ i')
    (hi' : i'.val < (cut (k + 1)).1) :
    (∑ q : Fin G.C, if q.val < (cut (k + 1)).2 then G.a i' q else 0) / G.dx i' ≤
    (∑ q : Fin G.C, if q.val < (cut (k + 1)).2 then G.a i q else 0) / G.dx i := by
  by_cases hk1 : k + 1 < K
  · have hb := hS.birth (k + 1) hk1
    have hc := hS.cut_eq (k + 1) hk1
    rw [hc] at hi' ⊢
    have hi : i.val < (cell (k + 1)).1.val := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hii) hi'
    rw [← rowDone_at_birth G π hP hM _ hb i hi, ← rowDone_at_birth G π hP hM _ hb i' hi']
    exact (hM _).1 i i' hii
  · have e : k + 1 = K := by omega
    rw [e, hS.last]
    have h1 : ∀ r : Fin G.R, (∑ q : Fin G.C, if q.val < G.C then G.a r q else 0) / G.dx r = 1 := by
      intro r
      have e2 : (∑ q : Fin G.C, if q.val < G.C then G.a r q else 0) = ∑ q : Fin G.C, G.a r q :=
        Finset.sum_congr rfl fun q _ => if_pos q.isLt
      rw [e2, hm.1 r]
      exact div_self (G.dx_pos r).ne'
    rw [h1, h1]

/-- A sequence with nonincreasing slopes (with respect to increasing positions `Y`) lies above the chord
through its endpoints. -/
lemma chord_below (f Y : ℕ → ℝ) (n : ℕ) (hY : ∀ t < n, Y t < Y (t + 1))
    (hs : ∀ t, t + 1 < n → (f (t + 1 + 1) - f (t + 1)) / (Y (t + 1 + 1) - Y (t + 1)) ≤
      (f (t + 1) - f t) / (Y (t + 1) - Y t))
    (b : ℕ) (hb : b ≤ n) : (f n - f 0) * (Y b - Y 0) ≤ (f b - f 0) * (Y n - Y 0) := by
  have hanti : ∀ t t', t ≤ t' → t' < n →
      (f (t' + 1) - f t') / (Y (t' + 1) - Y t') ≤ (f (t + 1) - f t) / (Y (t + 1) - Y t) := by
    intro t t' htt'
    induction t', htt' using Nat.le_induction with
    | base => intro _; exact le_refl _
    | succ t' _ ih => intro h; exact le_trans (hs t' h) (ih (by omega))
  have hinc : ∀ t < n, f (t + 1) - f t =
      (f (t + 1) - f t) / (Y (t + 1) - Y t) * (Y (t + 1) - Y t) := by
    intro t ht
    rw [div_mul_cancel₀ _ (sub_pos.mpr (hY t ht)).ne']
  have hYmono : ∀ t, t ≤ n → Y 0 ≤ Y t := by
    intro t
    induction t with
    | zero => intro _; exact le_refl _
    | succ t ih => intro h; exact le_trans (ih (by omega)) (hY t (by omega)).le
  have hD : 0 ≤ Y n - Y 0 := sub_nonneg.mpr (hYmono n le_rfl)
  have hstep : ∀ t < n, ((f (t + 1) - f 0) * (Y n - Y 0) - (f n - f 0) * (Y (t + 1) - Y 0)) -
      ((f t - f 0) * (Y n - Y 0) - (f n - f 0) * (Y t - Y 0)) =
      (Y (t + 1) - Y t) * ((f (t + 1) - f t) / (Y (t + 1) - Y t) * (Y n - Y 0) - (f n - f 0)) := by
    intro t ht
    have h := hinc t ht
    linear_combination (Y n - Y 0) * h
  suffices h : 0 ≤ (f b - f 0) * (Y n - Y 0) - (f n - f 0) * (Y b - Y 0) by linarith
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · subst hb0
    simp
  by_cases hcase : f n - f 0 ≤ (f (b - 1 + 1) - f (b - 1)) / (Y (b - 1 + 1) - Y (b - 1)) * (Y n - Y 0)
  · have key : ∀ t, t ≤ b → 0 ≤ (f t - f 0) * (Y n - Y 0) - (f n - f 0) * (Y t - Y 0) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := hstep t (by omega)
        have h2 := hanti t (b - 1) (by omega) (by omega)
        have h2' := mul_le_mul_of_nonneg_right h2 hD
        have h3 : 0 ≤ (Y (t + 1) - Y t) *
            ((f (t + 1) - f t) / (Y (t + 1) - Y t) * (Y n - Y 0) - (f n - f 0)) :=
          mul_nonneg (sub_pos.mpr (hY t (by omega))).le (by linarith)
        linarith [ih (by omega)]
    exact key b le_rfl
  · push Not at hcase
    have key : ∀ j, b + j ≤ n → (f (b + j) - f 0) * (Y n - Y 0) - (f n - f 0) * (Y (b + j) - Y 0) ≤
        (f b - f 0) * (Y n - Y 0) - (f n - f 0) * (Y b - Y 0) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := hstep (b + j) (by omega)
        have h2 := hanti (b - 1) (b + j) (by omega) (by omega)
        have h2' := mul_le_mul_of_nonneg_right h2 hD
        have h3 : (Y (b + j + 1) - Y (b + j)) *
            ((f (b + j + 1) - f (b + j)) / (Y (b + j + 1) - Y (b + j)) * (Y n - Y 0) - (f n - f 0)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hY (b + j) (by omega))).le (by linarith)
        rw [show b + (j + 1) = b + j + 1 by omega]
        linarith [ih (by omega)]
    have h := key (n - b) (by omega)
    rw [show b + (n - b) = n by omega] at h
    have e : (f n - f 0) * (Y n - Y 0) - (f n - f 0) * (Y n - Y 0) = 0 := by ring
    linarith

/-- Shifting a vertex function and subtracting a constant does not change its second difference. -/
lemma d2_shift (F h : ℕ → ℝ) (C : ℝ) (i0 s : ℕ) (hs : 0 < s) :
    d2 (fun a => F (i0 + a) - C) (fun a => h (i0 + a)) s = d2 F h (i0 + s) := by
  unfold d2
  have e1 : i0 + (s - 1) = i0 + s - 1 := by omega
  have e2 : i0 + (s + 1) = i0 + s + 1 := by omega
  simp only [e1, e2]
  ring

/-- A function linear in the vertex `x`-coordinate has zero second difference. -/
lemma d2_X_lin (G : Grid) (g : ℕ → ℝ) (c C0 : ℝ) (i0 s : ℕ) (hg : ∀ k, g k = c * (G.X (i0 + k) - C0))
    (hs : 0 < s) (hR : i0 + s < G.R) : d2 g (fun a => G.hxs (i0 + a)) s = 0 := by
  have hR1 : i0 + s - 1 < G.R := by omega
  have h1 := X_succ G (i0 + s) hR
  have h2 := X_succ G (i0 + s - 1) hR1
  rw [show i0 + s - 1 + 1 = i0 + s by omega] at h2
  have e1 : i0 + (s - 1) = i0 + s - 1 := by omega
  have e2 : i0 + (s + 1) = i0 + s + 1 := by omega
  have e3 : s - 1 + 1 = s := by omega
  unfold d2
  rw [hg (s + 1), hg s, hg (s - 1)]
  simp only [Grid.hxs, e1, e2, dif_pos hR, dif_pos hR1]
  have n1 : c * (G.X (i0 + s + 1) - C0) - c * (G.X (i0 + s) - C0) = c * G.dx ⟨i0 + s, hR⟩ := by
    rw [← h1]; ring
  have n2 : c * (G.X (i0 + s) - C0) - c * (G.X (i0 + s - 1) - C0) = c * G.dx ⟨i0 + s - 1, hR1⟩ := by
    rw [← h2]; ring
  rw [n1, n2, mul_div_assoc, div_self (G.dx_pos _).ne', mul_div_assoc, div_self (G.dx_pos _).ne']
  ring

/-- A function linear in the vertex `y`-coordinate has zero second difference. -/
lemma d2_Y_lin (G : Grid) (g : ℕ → ℝ) (c C0 : ℝ) (j0 s : ℕ) (hg : ∀ k, g k = c * (G.Y (j0 + k) - C0))
    (hs : 0 < s) (hC : j0 + s < G.C) : d2 g (fun a => G.hys (j0 + a)) s = 0 := by
  have hC1 : j0 + s - 1 < G.C := by omega
  have h1 := Y_succ G (j0 + s) hC
  have h2 := Y_succ G (j0 + s - 1) hC1
  rw [show j0 + s - 1 + 1 = j0 + s by omega] at h2
  have e1 : j0 + (s - 1) = j0 + s - 1 := by omega
  have e2 : j0 + (s + 1) = j0 + s + 1 := by omega
  unfold d2
  rw [hg (s + 1), hg s, hg (s - 1)]
  simp only [Grid.hys, e1, e2, dif_pos hC, dif_pos hC1]
  have n1 : c * (G.Y (j0 + s + 1) - C0) - c * (G.Y (j0 + s) - C0) = c * G.dy ⟨j0 + s, hC⟩ := by
    rw [← h1]; ring
  have n2 : c * (G.Y (j0 + s) - C0) - c * (G.Y (j0 + s - 1) - C0) = c * G.dy ⟨j0 + s - 1, hC1⟩ := by
    rw [← h2]; ring
  rw [n1, n2, mul_div_assoc, div_self (G.dy_pos _).ne', mul_div_assoc, div_self (G.dy_pos _).ne']
  ring

/-- **Core of the window bound** (§5.1), in vertex coordinates: for a birth cell `c` and a far corner
`(i1, j1)` whose far edges have nonincreasing slopes, `T · Δx_c Δy_c ≤ a_c · P Q`. -/
lemma window_core (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (c : Fin G.R × Fin G.C) (hc : π.IsBirth c) (i1 j1 : ℕ)
    (hi : c.1.val < i1) (hj : c.2.val < j1) (hiR : i1 ≤ G.R) (hjC : j1 ≤ G.C)
    (hcol : ∀ j j' : Fin G.C, j ≤ j' → j'.val < j1 →
      (∑ r : Fin G.R, if r.val < i1 then G.a r j' else 0) / G.dy j' ≤
      (∑ r : Fin G.R, if r.val < i1 then G.a r j else 0) / G.dy j)
    (hrow : ∀ i i' : Fin G.R, i ≤ i' → i'.val < i1 →
      (∑ q : Fin G.C, if q.val < j1 then G.a i' q else 0) / G.dx i' ≤
      (∑ q : Fin G.C, if q.val < j1 then G.a i q else 0) / G.dx i) :
    (G.cum i1 j1 - G.cum c.1.val c.2.val) * (G.dx c.1 * G.dy c.2) ≤
      G.a c.1 c.2 * ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val)) := by
  have hPpos : 0 < G.X i1 - G.X c.1.val := lt_of_lt_of_le (G.dx_pos _) (X_gap G c.1 i1 hi)
  have hQpos : 0 < G.Y j1 - G.Y c.2.val := lt_of_lt_of_le (G.dy_pos _) (Y_gap G c.2 j1 hj)
  have hPQ : (G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val) ≠ 0 := (mul_pos hPpos hQpos).ne'
  obtain ⟨rr, hrr⟩ : ∃ rr : ℝ, rr = (G.cum i1 j1 - G.cum c.1.val c.2.val) /
      ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val)) := ⟨_, rfl⟩
  have hrrPQ : rr * ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val)) =
      G.cum i1 j1 - G.cum c.1.val c.2.val := by
    rw [hrr]
    exact div_mul_cancel₀ _ hPQ
  have hYmono : ∀ j j', j ≤ j' → G.Y j ≤ G.Y j' := by
    intro j j' hjj
    unfold Grid.Y
    refine Finset.sum_le_sum fun q _ => ?_
    have := (G.dy_pos q).le
    split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
  have hXmono : ∀ i i', i ≤ i' → G.X i ≤ G.X i' := by
    intro i i' hii
    unfold Grid.X
    refine Finset.sum_le_sum fun q _ => ?_
    have := (G.dx_pos q).le
    split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
  -- far column edge (vertex row `i1`)
  have hfarcol : ∀ t, t ≤ j1 - c.2.val →
      rr * (G.X i1 - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val) ≤
        G.cum i1 (c.2.val + t) - G.cum c.1.val c.2.val := by
    intro t ht
    have hslope : ∀ b (hb : c.2.val + b < G.C),
        (G.cum i1 (c.2.val + (b + 1)) - G.cum c.1.val c.2.val - (G.cum i1 (c.2.val + b) - G.cum c.1.val c.2.val)) /
          (G.Y (c.2.val + (b + 1)) - G.Y (c.2.val + b)) =
        (∑ r : Fin G.R, if r.val < i1 then G.a r ⟨c.2.val + b, hb⟩ else 0) / G.dy ⟨c.2.val + b, hb⟩ := by
      intro b hb
      have h1 := cum_col_diff G i1 ⟨c.2.val + b, hb⟩
      have h2 := Y_succ G (c.2.val + b) hb
      rw [show c.2.val + (b + 1) = c.2.val + b + 1 by omega, sub_sub_sub_cancel_right, h2]
      exact congrArg (· / G.dy ⟨c.2.val + b, hb⟩) h1
    have hY : ∀ b < j1 - c.2.val, G.Y (c.2.val + b) < G.Y (c.2.val + (b + 1)) := by
      intro b hb
      have h2 := Y_succ G (c.2.val + b) (by omega)
      have hd := G.dy_pos ⟨c.2.val + b, by omega⟩
      rw [show c.2.val + (b + 1) = c.2.val + b + 1 by omega]
      linarith
    have hch := chord_below (fun b => G.cum i1 (c.2.val + b) - G.cum c.1.val c.2.val)
      (fun b => G.Y (c.2.val + b)) (j1 - c.2.val) hY (fun b hb => by
        show (G.cum i1 (c.2.val + (b + 1 + 1)) - G.cum c.1.val c.2.val -
              (G.cum i1 (c.2.val + (b + 1)) - G.cum c.1.val c.2.val)) /
            (G.Y (c.2.val + (b + 1 + 1)) - G.Y (c.2.val + (b + 1))) ≤
          (G.cum i1 (c.2.val + (b + 1)) - G.cum c.1.val c.2.val -
              (G.cum i1 (c.2.val + b) - G.cum c.1.val c.2.val)) /
            (G.Y (c.2.val + (b + 1)) - G.Y (c.2.val + b))
        rw [hslope (b + 1) (by omega), hslope b (by omega)]
        exact hcol ⟨c.2.val + b, by omega⟩ ⟨c.2.val + (b + 1), by omega⟩
          (Fin.le_iff_val_le_val.mpr (show c.2.val + b ≤ c.2.val + (b + 1) by omega))
          (show c.2.val + (b + 1) < j1 by omega)) t ht
    have hch' : (G.cum i1 (c.2.val + (j1 - c.2.val)) - G.cum c.1.val c.2.val -
          (G.cum i1 (c.2.val + 0) - G.cum c.1.val c.2.val)) * (G.Y (c.2.val + t) - G.Y (c.2.val + 0)) ≤
        (G.cum i1 (c.2.val + t) - G.cum c.1.val c.2.val - (G.cum i1 (c.2.val + 0) - G.cum c.1.val c.2.val)) *
          (G.Y (c.2.val + (j1 - c.2.val)) - G.Y (c.2.val + 0)) := hch
    rw [Nat.add_zero, show c.2.val + (j1 - c.2.val) = j1 by omega] at hch'
    have hA : 0 ≤ G.cum i1 c.2.val - G.cum c.1.val c.2.val := sub_nonneg.mpr (cum_mono G hi.le le_rfl)
    have hy : 0 ≤ (G.Y j1 - G.Y c.2.val) - (G.Y (c.2.val + t) - G.Y c.2.val) := by
      have := hYmono (c.2.val + t) j1 (by omega)
      linarith
    have hAy := mul_nonneg hA hy
    have hTy : (G.cum i1 j1 - G.cum c.1.val c.2.val) * (G.Y (c.2.val + t) - G.Y c.2.val) ≤
        (G.cum i1 (c.2.val + t) - G.cum c.1.val c.2.val) * (G.Y j1 - G.Y c.2.val) := by
      nlinarith [hch', hAy]
    have hmul : rr * (G.X i1 - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val) * (G.Y j1 - G.Y c.2.val) ≤
        (G.cum i1 (c.2.val + t) - G.cum c.1.val c.2.val) * (G.Y j1 - G.Y c.2.val) := by
      have e : rr * (G.X i1 - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val) * (G.Y j1 - G.Y c.2.val) =
          (rr * ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val))) * (G.Y (c.2.val + t) - G.Y c.2.val) := by
        ring
      rw [e, hrrPQ]
      exact hTy
    exact le_of_mul_le_mul_right hmul hQpos
  -- far row edge (vertex column `j1`)
  have hfarrow : ∀ s, s ≤ i1 - c.1.val →
      rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y j1 - G.Y c.2.val) ≤
        G.cum (c.1.val + s) j1 - G.cum c.1.val c.2.val := by
    intro s hs
    have hslope : ∀ b (hb : c.1.val + b < G.R),
        (G.cum (c.1.val + (b + 1)) j1 - G.cum c.1.val c.2.val - (G.cum (c.1.val + b) j1 - G.cum c.1.val c.2.val)) /
          (G.X (c.1.val + (b + 1)) - G.X (c.1.val + b)) =
        (∑ q : Fin G.C, if q.val < j1 then G.a ⟨c.1.val + b, hb⟩ q else 0) / G.dx ⟨c.1.val + b, hb⟩ := by
      intro b hb
      have h1 := cum_row_diff G ⟨c.1.val + b, hb⟩ j1
      have h2 := X_succ G (c.1.val + b) hb
      rw [show c.1.val + (b + 1) = c.1.val + b + 1 by omega, sub_sub_sub_cancel_right, h2]
      exact congrArg (· / G.dx ⟨c.1.val + b, hb⟩) h1
    have hX : ∀ b < i1 - c.1.val, G.X (c.1.val + b) < G.X (c.1.val + (b + 1)) := by
      intro b hb
      have h2 := X_succ G (c.1.val + b) (by omega)
      have hd := G.dx_pos ⟨c.1.val + b, by omega⟩
      rw [show c.1.val + (b + 1) = c.1.val + b + 1 by omega]
      linarith
    have hch := chord_below (fun b => G.cum (c.1.val + b) j1 - G.cum c.1.val c.2.val)
      (fun b => G.X (c.1.val + b)) (i1 - c.1.val) hX (fun b hb => by
        show (G.cum (c.1.val + (b + 1 + 1)) j1 - G.cum c.1.val c.2.val -
              (G.cum (c.1.val + (b + 1)) j1 - G.cum c.1.val c.2.val)) /
            (G.X (c.1.val + (b + 1 + 1)) - G.X (c.1.val + (b + 1))) ≤
          (G.cum (c.1.val + (b + 1)) j1 - G.cum c.1.val c.2.val -
              (G.cum (c.1.val + b) j1 - G.cum c.1.val c.2.val)) /
            (G.X (c.1.val + (b + 1)) - G.X (c.1.val + b))
        rw [hslope (b + 1) (by omega), hslope b (by omega)]
        exact hrow ⟨c.1.val + b, by omega⟩ ⟨c.1.val + (b + 1), by omega⟩
          (Fin.le_iff_val_le_val.mpr (show c.1.val + b ≤ c.1.val + (b + 1) by omega))
          (show c.1.val + (b + 1) < i1 by omega)) s hs
    have hch' : (G.cum (c.1.val + (i1 - c.1.val)) j1 - G.cum c.1.val c.2.val -
          (G.cum (c.1.val + 0) j1 - G.cum c.1.val c.2.val)) * (G.X (c.1.val + s) - G.X (c.1.val + 0)) ≤
        (G.cum (c.1.val + s) j1 - G.cum c.1.val c.2.val - (G.cum (c.1.val + 0) j1 - G.cum c.1.val c.2.val)) *
          (G.X (c.1.val + (i1 - c.1.val)) - G.X (c.1.val + 0)) := hch
    rw [Nat.add_zero, show c.1.val + (i1 - c.1.val) = i1 by omega] at hch'
    have hA : 0 ≤ G.cum c.1.val j1 - G.cum c.1.val c.2.val := sub_nonneg.mpr (cum_mono G le_rfl hj.le)
    have hx : 0 ≤ (G.X i1 - G.X c.1.val) - (G.X (c.1.val + s) - G.X c.1.val) := by
      have := hXmono (c.1.val + s) i1 (by omega)
      linarith
    have hAx := mul_nonneg hA hx
    have hTx : (G.cum i1 j1 - G.cum c.1.val c.2.val) * (G.X (c.1.val + s) - G.X c.1.val) ≤
        (G.cum (c.1.val + s) j1 - G.cum c.1.val c.2.val) * (G.X i1 - G.X c.1.val) := by
      nlinarith [hch', hAx]
    have hmul : rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y j1 - G.Y c.2.val) * (G.X i1 - G.X c.1.val) ≤
        (G.cum (c.1.val + s) j1 - G.cum c.1.val c.2.val) * (G.X i1 - G.X c.1.val) := by
      have e : rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y j1 - G.Y c.2.val) * (G.X i1 - G.X c.1.val) =
          (rr * ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val))) * (G.X (c.1.val + s) - G.X c.1.val) := by
        ring
      rw [e, hrrPQ]
      exact hTx
    exact le_of_mul_le_mul_right hmul hPpos
  -- boundary
  have hbd : ∀ s t, s ≤ i1 - c.1.val → t ≤ j1 - c.2.val →
      (s = 0 ∨ s = i1 - c.1.val ∨ t = 0 ∨ t = j1 - c.2.val) →
      rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val) ≤
        G.cum (c.1.val + s) (c.2.val + t) - G.cum c.1.val c.2.val := by
    intro s t hs ht hcase
    rcases hcase with h | h | h | h
    · subst h
      rw [Nat.add_zero, sub_self, mul_zero, zero_mul]
      exact sub_nonneg.mpr (cum_mono G le_rfl (by omega))
    · subst h
      rw [show c.1.val + (i1 - c.1.val) = i1 by omega]
      exact hfarcol t ht
    · subst h
      rw [Nat.add_zero, sub_self, mul_zero]
      exact sub_nonneg.mpr (cum_mono G (by omega) le_rfl)
    · subst h
      rw [show c.2.val + (j1 - c.2.val) = j1 by omega]
      exact hfarrow s hs
  -- interior: one second difference of the window function is nonpositive
  have hG : ∀ s t, 0 < s → s < i1 - c.1.val → 0 < t → t < j1 - c.2.val →
      d2 (fun k => G.cum (c.1.val + k) (c.2.val + t) - G.cum c.1.val c.2.val)
        (fun a => G.hxs (c.1.val + a)) s ≤ 0 ∨
      d2 (fun k => G.cum (c.1.val + s) (c.2.val + k) - G.cum c.1.val c.2.val)
        (fun a => G.hys (c.2.val + a)) t ≤ 0 := by
    intro s t hs hsm ht htn
    have e1 : d2 (fun k => G.cum (c.1.val + k) (c.2.val + t) - G.cum c.1.val c.2.val)
        (fun a => G.hxs (c.1.val + a)) s = d2 (fun k => G.cum k (c.2.val + t)) G.hxs (c.1.val + s) :=
      d2_shift (fun k => G.cum k (c.2.val + t)) G.hxs _ c.1.val s hs
    have e2 : d2 (fun k => G.cum (c.1.val + s) (c.2.val + k) - G.cum c.1.val c.2.val)
        (fun a => G.hys (c.2.val + a)) t = d2 (fun k => G.cum (c.1.val + s) k) G.hys (c.2.val + t) :=
      d2_shift (fun k => G.cum (c.1.val + s) k) G.hys _ c.2.val t ht
    rw [e1, e2]
    exact cum_second_diff_sign G π hm hP hM (c.1.val + s) (c.2.val + t) (by omega) (by omega) (by omega)
      (by omega)
  -- the comparison function has zero second differences
  have hL : ∀ s t, 0 < s → s < i1 - c.1.val → 0 < t → t < j1 - c.2.val →
      0 ≤ d2 (fun k => rr * (G.X (c.1.val + k) - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val))
        (fun a => G.hxs (c.1.val + a)) s ∧
      0 ≤ d2 (fun k => rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y (c.2.val + k) - G.Y c.2.val))
        (fun a => G.hys (c.2.val + a)) t := by
    intro s t hs hsm ht htn
    refine ⟨(d2_X_lin G (fun k => rr * (G.X (c.1.val + k) - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val))
        (rr * (G.Y (c.2.val + t) - G.Y c.2.val)) (G.X c.1.val) c.1.val s
        (fun k => by ring) hs (by omega)).ge,
      (d2_Y_lin G (fun k => rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y (c.2.val + k) - G.Y c.2.val))
        (rr * (G.X (c.1.val + s) - G.X c.1.val)) (G.Y c.2.val) c.2.val t
        (fun k => by ring) ht (by omega)).ge⟩
  have hxpos : ∀ a, 0 < G.hxs (c.1.val + a) := fun a => by
    unfold Grid.hxs
    split_ifs
    · exact G.dx_pos _
    · exact one_pos
  have hypos : ∀ a, 0 < G.hys (c.2.val + a) := fun a => by
    unfold Grid.hys
    split_ifs
    · exact G.dy_pos _
    · exact one_pos
  have key := vertex_comparison (i1 - c.1.val) (j1 - c.2.val)
    (fun s t => G.cum (c.1.val + s) (c.2.val + t) - G.cum c.1.val c.2.val)
    (fun s t => rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val))
    (fun a => G.hxs (c.1.val + a)) (fun a => G.hys (c.2.val + a)) hxpos hypos hbd hG hL 1 1
    (by omega) (by omega)
  have key' : rr * (G.X (c.1.val + 1) - G.X c.1.val) * (G.Y (c.2.val + 1) - G.Y c.2.val) ≤
      G.cum (c.1.val + 1) (c.2.val + 1) - G.cum c.1.val c.2.val := key
  rw [X_succ G c.1.val c.1.isLt, Y_succ G c.2.val c.2.isLt] at key'
  -- the birth cell's near arms are empty
  have arm_row : ∀ q : Fin G.C, q.val < c.2.val → G.a c.1 q = 0 := by
    intro q hq
    by_contra hne
    have hocc : G.Occ (c.1, q) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
    have hne' : (c.1, q) ≠ c := by
      intro h
      apply absurd hq
      rw [← h]
      exact lt_irrefl _
    have h1 := hP (c.1, q) c hocc hc.1 hne' le_rfl (Fin.le_iff_val_le_val.mpr hq.le)
    have h2 := hc.2.1 q hocc
    omega
  have arm_col : ∀ r : Fin G.R, r.val < c.1.val → G.a r c.2 = 0 := by
    intro r hr
    by_contra hne
    have hocc : G.Occ (r, c.2) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
    have hne' : (r, c.2) ≠ c := by
      intro h
      apply absurd hr
      rw [← h]
      exact lt_irrefl _
    have h1 := hP (r, c.2) c hocc hc.1 hne' (Fin.le_iff_val_le_val.mpr hr.le) le_rfl
    have h2 := hc.2.2 r hocc
    omega
  have h1 := cum_row_diff G c.1 (c.2.val + 1)
  have h2 := cum_col_diff G c.1.val c.2
  have h3 : (∑ q : Fin G.C, if q.val < c.2.val + 1 then G.a c.1 q else 0) = G.a c.1 c.2 := by
    rw [Finset.sum_eq_single c.2]
    · rw [if_pos (Nat.lt_succ_self _)]
    · intro q _ hq
      split_ifs with hlt
      · exact arm_row q (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun h => hq (Fin.ext h)))
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h4 : (∑ r : Fin G.R, if r.val < c.1.val then G.a r c.2 else 0) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      split_ifs with h
      · exact arm_col r h
      · rfl
  have hcell : G.cum (c.1.val + 1) (c.2.val + 1) - G.cum c.1.val c.2.val = G.a c.1 c.2 := by
    linear_combination h1 + h2 + h3 + h4
  rw [hcell] at key'
  have key'' : rr * G.dx c.1 * G.dy c.2 ≤ G.a c.1 c.2 := key'
  have hm2 := mul_le_mul_of_nonneg_right key'' (mul_pos hPpos hQpos).le
  rw [← hrrPQ]
  nlinarith [hm2]

/-- **Window bound** (§5.1): `w ≥ T/(PQ)` for the birth at the start of each interval.
Informal: translate the window to the origin and subtract `F(cut k)`, giving `G` on `[0,P]×[0,Q]`.
* The near edges are ≥ 0.
* The far edges are concave, since their slopes are processed conditional masses, nonincreasing by
  progress; every job in the strict north-west initial segment is processed by precedence.
* So `G ≥ r x y` with `r = T/(PQ)` (M3 comparison, since `r x y` is separately convex, 0 on the near
  edges and below the far-edge chords).
* The two near arms of the birth cell are empty, so the cell's density is at least `r`. -/
theorem window_bound (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (k : ℕ) (hk : k < K) :
    (gridIval G cut cell k).ρ ≤ charge (gridIval G cut cell) (k, k + 1) := by
  obtain ⟨hnx, hny, hRx, hCy⟩ := next_cut_bounds G π hM K cut cell hS k hk
  have hb := hS.birth k hk
  have hcore := window_core G π hm hP hM (cell k) hb _ _ hnx hny hRx hCy
    (fun j j' hjj hj' => far_col_slope G π hm hP hM K cut cell hS k hk j j' hjj hj')
    (fun i i' hii hi' => far_row_slope G π hm hP hM K cut cell hS k hk i i' hii hi')
  obtain ⟨-, -, hTpos⟩ := (cutoffs_increasing G π hm hP hM K cut cell hS).2 k hk
  have ha : 0 < G.a (cell k).1 (cell k).2 := hb.1
  simp only [gridIval] at hTpos
  simp only [charge, segDx, segDy, segDf, Nat.Ico_succ_singleton, Finset.sum_singleton, gridIval,
    Grid.invDensity]
  rw [hS.cut_eq k hk] at hTpos ⊢
  dsimp only at hTpos ⊢
  rw [div_le_div_iff₀ ha hTpos]
  linarith [hcore]

/-- With conditional margins one, the cumulative mass is at most the `x`-coordinate. -/
lemma cum_le_X (G : Grid) (hm : G.Margins1) (i j : ℕ) : G.cum i j ≤ G.X i := by
  obtain ⟨hmr, -⟩ := hm
  unfold Grid.cum Grid.X
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hr : r.val < i
  · rw [if_pos hr, ← hmr r]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · exact le_refl _
      · exact G.a_nonneg r c
  · rw [if_neg hr]
    exact le_of_eq (Finset.sum_eq_zero fun c _ => by rw [if_neg (fun h => hr h.1)])

/-- With conditional margins one, the cumulative mass is at most the `y`-coordinate. -/
lemma cum_le_Y (G : Grid) (hm : G.Margins1) (i j : ℕ) : G.cum i j ≤ G.Y j := by
  obtain ⟨-, hmc⟩ := hm
  unfold Grid.cum Grid.Y
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hc : c.val < j
  · rw [if_pos hc, ← hmc c]
    exact Finset.sum_le_sum fun r _ => by
      split_ifs
      · exact le_refl _
      · exact G.a_nonneg r c
  · rw [if_neg hc]
    exact le_of_eq (Finset.sum_eq_zero fun r _ => by rw [if_neg (fun h => hc h.2)])

/-- **Uniform margins at the cutoffs**: `F(x, y) ≤ min(x, y)` along the selected cutoffs, and the totals
equal the side `m`. This is the `hpre`/`htot` input of `marks_le`.
Informal: with conditional margins one, the mass of `[0,x]×[0,y]` is at most the mass of `[0,x]×[0,m]`,
which is `x`, and likewise at most `y`. -/
theorem prefix_bounds (G : Grid) (π : Processing G) (hm : G.Margins1) (K : ℕ) (cut : ℕ → ℕ × ℕ)
    (cell : ℕ → Fin G.R × Fin G.C) (hS : Selected G π K cut cell) (hP : π.Precedence)
    (hM : π.Progress) :
    (∀ k ≤ K, segDf (gridIval G cut cell) (0, k) ≤ segDx (gridIval G cut cell) (0, k) ∧
              segDf (gridIval G cut cell) (0, k) ≤ segDy (gridIval G cut cell) (0, k)) ∧
    segDx (gridIval G cut cell) (0, K) = G.side ∧ segDy (gridIval G cut cell) (0, K) = G.side ∧
    segDf (gridIval G cut cell) (0, K) = G.side := by
  have h0 := (cutoffs_increasing G π hm hP hM K cut cell hS).1
  have hm' := hm
  obtain ⟨hmr, hmc⟩ := hm'
  have tX : ∀ k, segDx (gridIval G cut cell) (0, k) = G.X (cut k).1 := by
    intro k
    simp only [segDx, gridIval, ← Finset.range_eq_Ico]
    rw [Finset.sum_range_sub (fun j => G.X (cut j).1), h0]
    simp [Grid.X]
  have tY : ∀ k, segDy (gridIval G cut cell) (0, k) = G.Y (cut k).2 := by
    intro k
    simp only [segDy, gridIval, ← Finset.range_eq_Ico]
    rw [Finset.sum_range_sub (fun j => G.Y (cut j).2), h0]
    simp [Grid.Y]
  have tF : ∀ k, segDf (gridIval G cut cell) (0, k) = G.cum (cut k).1 (cut k).2 := by
    intro k
    simp only [segDf, gridIval, ← Finset.range_eq_Ico]
    rw [Finset.sum_range_sub (fun j => G.cum (cut j).1 (cut j).2), h0]
    simp [Grid.cum]
  refine ⟨fun k _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [tF, tX]
    exact cum_le_X G hm _ _
  · rw [tF, tY]
    exact cum_le_Y G hm _ _
  · rw [tX, hS.last]
    simp [Grid.X, Grid.side]
  · rw [tY, hS.last]
    have e1 : G.Y G.C = ∑ c, G.dy c := by simp [Grid.Y]
    rw [e1, Grid.side]
    calc ∑ c, G.dy c = ∑ c, ∑ r, G.a r c := Finset.sum_congr rfl fun c _ => (hmc c).symm
      _ = ∑ r, ∑ c, G.a r c := Finset.sum_comm
      _ = ∑ r, G.dx r := Finset.sum_congr rfl fun r _ => hmr r
  · rw [tF, hS.last]
    simp [Grid.cum, Grid.side, hmr]

end LohBlueprint
