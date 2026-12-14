import Conjectures.Vizing.ThirteenVertexFourAllPartners.FastCore

section

open Finset
open scoped Classical

namespace Vizing13

inductive ABST where
  | leaf : ABST
  | node : ℕ → ABST → ABST → ABST

def abstMem : ABST → ℕ → Bool
  | .leaf, _ => false
  | .node v l r, x =>
    if x == v then true
    else if x < v then abstMem l x
    else abstMem r x

def listToABSTGo : ℕ → List ℕ → ABST
  | 0, _ => .leaf
  | _, [] => .leaf
  | d + 1, xs =>
    let half := xs.length / 2
    match xs.drop half with
    | [] => .leaf
    | v :: r => .node v (listToABSTGo d (xs.take half)) (listToABSTGo d r)

theorem listToABSTGo_mem (d : ℕ) (xs : List ℕ) (x : ℕ)
    (h : abstMem (listToABSTGo d xs) x = true) : x ∈ xs := by
  induction d generalizing xs with
  | zero => simp [listToABSTGo, abstMem] at h
  | succ d ih =>
    cases xs with
    | nil => simp [listToABSTGo, abstMem] at h
    | cons a tl =>
      simp only [listToABSTGo] at h
      set half := (a :: tl).length / 2
      cases hdrop : (a :: tl).drop half with
      | nil => rw [hdrop] at h; simp [abstMem] at h
      | cons v r =>
        rw [hdrop] at h
        simp only [abstMem] at h
        by_cases h1 : (x == v) = true
        · have heq : x = v := beq_iff_eq.mp h1
          subst heq
          have hv : x ∈ (a :: tl).drop half := by rw [hdrop]; exact List.mem_cons_self
          exact List.mem_of_mem_drop hv
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · exact List.mem_of_mem_take (ih _ h)
          · have hr : x ∈ (a :: tl).drop half := by
              rw [hdrop]; exact List.mem_cons_of_mem _ (ih _ h)
            exact List.mem_of_mem_drop hr

def m8set (M : M8) (r c v : ℕ) : M8 := M.set r ((M.get r).set c v)

theorem m8get_set (M : M8) {r c i j : ℕ} (hr : r < 8) (hc : c < 8) (hi : i < 8) (hj : j < 8) (v : ℕ) :
    m8get (m8set M r c v) i j = if i = r ∧ j = c then v else m8get M i j := by
  unfold m8get m8set
  rw [R8T.get_set M hr hi]
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte, true_and]
    exact R8T.get_set (M.get i) hc hj v
  · simp [hir]

def CarriesA (G : SimpleGraph V) (k : ℕ) (cells : M8) (h : ℕ) : Prop :=
  ∀ i j : V, i.val < k → j.val < k → ((m8get cells i.val j.val).testBit h = true ↔ Cvr G i j)

def PresentA (G : SimpleGraph V) (k : ℕ) (D : CDeck) : Prop :=
  ∃ h < D.width, CarriesA G k D.cells h

theorem narrowA_present {G : SimpleGraph V} {k : ℕ} {D : CDeck} {active : ℕ}
    (hp : ∃ h < D.width, CarriesA G k D.cells h ∧ active.testBit h = true)
    (hok : (narrowCols (ones D.width) D.width active D.cells).2 = true) :
    PresentA G k (narrowCols (ones D.width) D.width active D.cells).1 := by
  obtain ⟨h, hw, hcar, hact⟩ := hp
  have hne : active ≠ 0 := by
    intro hz; rw [hz] at hact; simp at hact
  have hmv := narrowCols_moves hok hne
  obtain ⟨h', h1, hbits⟩ := hmv.reach h hact
  refine ⟨h', ones_bit.mp h1, ?_⟩
  intro i j hi hj
  dsimp only at hbits
  rw [hbits i.val j.val]
  exact hcar i j hi hj

def forkEdgeA (D : CDeck) (i k : ℕ) : CDeck :=
  let w := D.width
  let c0 := m8set (m8set D.cells i k 0) k i 0
  let c1 := m8set (m8set D.cells i k (ones w)) k i (ones w)
  cdJoin ⟨w, c0⟩ ⟨w, c1⟩

private theorem forkEdgeA_left (D : CDeck) (i k a b h : ℕ) (hw : h < D.width) :
    (m8get (forkEdgeA D i k).cells a b).testBit h =
      (m8get (m8set (m8set D.cells i k 0) k i 0) a b).testBit h := by
  let L : CDeck := ⟨D.width, m8set (m8set D.cells i k 0) k i 0⟩
  let R : CDeck := ⟨D.width, m8set (m8set D.cells i k (ones D.width)) k i (ones D.width)⟩
  exact cdJoin_left L R hw a b

private theorem forkEdgeA_right (D : CDeck) (i k a b h : ℕ) (hw : h < D.width) :
    (m8get (forkEdgeA D i k).cells a b).testBit (D.width + h) =
      (m8get (m8set (m8set D.cells i k (ones D.width)) k i (ones D.width)) a b).testBit h := by
  let L : CDeck := ⟨D.width, m8set (m8set D.cells i k 0) k i 0⟩
  let R : CDeck := ⟨D.width, m8set (m8set D.cells i k (ones D.width)) k i (ones D.width)⟩
  exact cdJoin_right L R hw a b

def forkPrefixA (D : CDeck) (k : ℕ) : ℕ → CDeck
  | 0 => D
  | i + 1 => forkEdgeA (forkPrefixA D k i) i k

def forkVertexA (D : CDeck) (k : ℕ) : CDeck :=
  let diag : CDeck := ⟨D.width, m8set D.cells k k (ones D.width)⟩
  forkPrefixA diag k k

private def CarriesAPrefix (G : SimpleGraph V) (k p : ℕ) (hk : k < 8) (cells : M8) (h : ℕ) : Prop :=
  CarriesA G k cells h ∧
  (m8get cells k k).testBit h = true ∧
  (∀ i : V, i.val < p →
    ((m8get cells i.val k).testBit h = true ↔ Cvr G i ⟨k, by omega⟩) ∧
    ((m8get cells k i.val).testBit h = true ↔ Cvr G ⟨k, by omega⟩ i))

private theorem m8get_set_sym (M : M8) {p k a b : ℕ} (hp : p < 8) (hk : k < 8) (ha : a < 8) (hb : b < 8) (v : ℕ) :
    m8get (m8set (m8set M p k v) k p v) a b =
      if (a = k ∧ b = p) ∨ (a = p ∧ b = k) then v else m8get M a b := by
  rw [m8get_set _ hk hp ha hb, m8get_set _ hp hk ha hb]
  by_cases h1 : a = k ∧ b = p
  · simp [h1]
  · by_cases h2 : a = p ∧ b = k
    · simp [h2]
    · simp [h1, h2]

private theorem forkEdgeA_preserves {G : SimpleGraph V} {k p : ℕ} {D : CDeck}
    (hk : k < 8) (hpk : p < k)
    (hpre : ∃ h < D.width, CarriesAPrefix G k p hk D.cells h) :
    ∃ h < (forkEdgeA D p k).width, CarriesAPrefix G k (p + 1) hk (forkEdgeA D p k).cells h := by
  obtain ⟨h, hw, hcar, hdiag, hpref⟩ := hpre
  let vk : V := ⟨k, by omega⟩
  let vp : V := ⟨p, by omega⟩
  have hp8 : p < 8 := by omega
  by_cases hcvr : Cvr G vp vk
  · refine ⟨D.width + h, ?_, ?_, ?_, ?_⟩
    · unfold forkEdgeA; dsimp only; rw [cdJoin_width]; dsimp only; omega
    · intro i j hi hj
      rw [forkEdgeA_right D p k _ _ h hw, m8get_set_sym _ hp8 hk (by omega) (by omega),
          ite_eq_right (by omega)]
      exact hcar i j hi hj
    · rw [forkEdgeA_right D p k _ _ h hw, m8get_set_sym _ hp8 hk hk hk, ite_eq_right (by omega)]
      exact hdiag
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · constructor
        · rw [forkEdgeA_right D p k _ _ h hw, m8get_set_sym _ hp8 hk (by omega) hk, ite_eq_right (by omega)]
          exact (hpref i hlt).1
        · rw [forkEdgeA_right D p k _ _ h hw, m8get_set_sym _ hp8 hk hk (by omega), ite_eq_right (by omega)]
          exact (hpref i hlt).2
      · have hiv : i = vp := Fin.ext heq
        subst hiv
        constructor
        · rw [forkEdgeA_right D p k _ _ h hw, m8get_set_sym _ hp8 hk (by omega) hk,
              ite_eq_left (Or.inr ⟨rfl, rfl⟩), ones_bit.mpr hw]
          exact ⟨fun _ => hcvr, fun _ => rfl⟩
        · rw [forkEdgeA_right D p k _ _ h hw, m8get_set_sym _ hp8 hk hk (by omega),
              ite_eq_left (Or.inl ⟨rfl, rfl⟩), ones_bit.mpr hw]
          exact ⟨fun _ => cvr_comm.mp hcvr, fun _ => rfl⟩
  · refine ⟨h, ?_, ?_, ?_, ?_⟩
    · unfold forkEdgeA; dsimp only; rw [cdJoin_width]; dsimp only; omega
    · intro i j hi hj
      rw [forkEdgeA_left D p k _ _ h hw, m8get_set_sym _ hp8 hk (by omega) (by omega),
          ite_eq_right (by omega)]
      exact hcar i j hi hj
    · rw [forkEdgeA_left D p k _ _ h hw, m8get_set_sym _ hp8 hk hk hk, ite_eq_right (by omega)]
      exact hdiag
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · constructor
        · rw [forkEdgeA_left D p k _ _ h hw, m8get_set_sym _ hp8 hk (by omega) hk, ite_eq_right (by omega)]
          exact (hpref i hlt).1
        · rw [forkEdgeA_left D p k _ _ h hw, m8get_set_sym _ hp8 hk hk (by omega), ite_eq_right (by omega)]
          exact (hpref i hlt).2
      · have hiv : i = vp := Fin.ext heq
        subst hiv
        constructor
        · rw [forkEdgeA_left D p k _ _ h hw, m8get_set_sym _ hp8 hk (by omega) hk,
              ite_eq_left (Or.inr ⟨rfl, rfl⟩), Nat.zero_testBit]
          exact ⟨fun hc => by contradiction, fun hc => (hcvr hc).elim⟩
        · rw [forkEdgeA_left D p k _ _ h hw, m8get_set_sym _ hp8 hk hk (by omega),
              ite_eq_left (Or.inl ⟨rfl, rfl⟩), Nat.zero_testBit]
          exact ⟨fun hc => by contradiction, fun hc => (hcvr (cvr_comm.mp hc)).elim⟩

theorem forkVertexA_present {G : SimpleGraph V} {k : ℕ} {D : CDeck} (hk : k < 8)
    (hp : PresentA G k D) : PresentA G (k + 1) (forkVertexA D k) := by
  obtain ⟨h, hw, hcar⟩ := hp
  let diag : CDeck := ⟨D.width, m8set D.cells k k (ones D.width)⟩
  have h0 : ∃ h < diag.width, CarriesAPrefix G k 0 hk diag.cells h := by
    refine ⟨h, hw, ?_, ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · intro i j hi hj
      change (m8get (m8set D.cells k k (ones D.width)) i.val j.val).testBit h = true ↔ Cvr G i j
      rw [m8get_set _ hk hk (by omega) (by omega)]
      have hne : ¬ (i.val = k ∧ j.val = k) := by omega
      simp only [hne, ↓reduceIte]
      exact hcar i j hi hj
    · change (m8get (m8set D.cells k k (ones D.width)) k k).testBit h = true
      rw [m8get_set _ hk hk hk hk]
      simp only [and_self, ↓reduceIte]
      exact ones_bit.mpr hw
  have hstep : ∀ p ≤ k, ∃ h < (forkPrefixA diag k p).width, CarriesAPrefix G k p hk (forkPrefixA diag k p).cells h := by
    intro p
    induction p with
    | zero => intro _; exact h0
    | succ p ih => intro hpk; exact forkEdgeA_preserves hk (by omega) (ih (by omega))
  obtain ⟨h', hw', hcar', hdiag', hpref'⟩ := hstep k le_rfl
  refine ⟨h', hw', ?_⟩
  intro i j hi hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · exact hcar' i j hilt hjlt
    · have hjv : j = ⟨k, by omega⟩ := Fin.ext hjeq
      rw [hjv]; exact (hpref' i hilt).1
  · have hiv : i = ⟨k, by omega⟩ := Fin.ext hieq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · rw [hiv]; exact (hpref' j hjlt).2
    · have hjv : j = ⟨k, by omega⟩ := Fin.ext hjeq
      rw [hiv, hjv]
      exact ⟨fun _ => Or.inl rfl, fun _ => hdiag'⟩

def degPassA (lim k : ℕ) (D : CDeck) : ℕ :=
  let full := ones D.width
  allB full (fun i => fsX full (atLeastBitsF full k (fun j => m8get D.cells i j) (lim + 1))) k

theorem degPassA_keeps {G : SimpleGraph V} {m k h : ℕ} {D : CDeck}
    (hk : k ≤ 8) (hm : m ≤ 8) (hw : h < D.width)
    (hcar : CarriesA G k D.cells h) (hn : Normal G m) :
    (degPassA (13 - m) k D).testBit h = true := by
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hw
  unfold degPassA
  rw [allB_bit hf]
  intro i hi
  rw [natNeg_bit hf]
  intro hge
  rw [atLeastBitsF_bit hf] at hge
  let x : V := ⟨i, by omega⟩
  let S : Finset (Fin k) := univ.filter (fun y => (m8get D.cells i y.val).testBit h = true)
  have hlen : ((List.range k).filter fun t => (m8get D.cells i t).testBit h).length = S.card := by
    have h1 : ((List.range k).filter fun t => (m8get D.cells i t).testBit h).length =
        ((Finset.range k).filter fun t => (m8get D.cells i t).testBit h = true).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      congr 1; ext t; simp
    rw [h1]
    apply Finset.card_bij (fun t ht => ⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩)
    · intro t ht; exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp ht).2⟩
    · intro a _ b _ hab; exact congrArg Fin.val hab
    · intro y hy; exact ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr y.isLt, (Finset.mem_filter.mp hy).2⟩, rfl⟩
  have hclos : S.card ≤ (insert x (univ.filter (G.Adj x))).card := by
    let f (y : Fin k) : V := ⟨y.val, by omega⟩
    apply card_le_card_of_injOn f
    · intro y hy
      have htb := (Finset.mem_filter.mp hy).2
      have hq := (hcar x ⟨y.val, by omega⟩ hi y.isLt).mp htb
      apply mem_insert.mpr
      exact hq.imp Eq.symm (fun ha => mem_filter.mpr ⟨mem_univ _, ha⟩)
    · exact fun a _ b _ hab => Fin.ext (congrArg (fun t : V => t.val) hab)
  have hm' := hclos.trans (card_insert_le x (univ.filter (G.Adj x)))
  have hd := hn.cap x
  change S.card ≤ degree G x + 1 at hm'
  omega

def localPairGo (full i j : ℕ) (cells : M8) : ℕ → ℕ × ℕ
  | 0 => (full, 0)
  | x + 1 =>
    let (und, bad) := localPairGo full i j cells x
    if x == i || x == j then (und, bad)
    else
      let bi := m8get cells i x
      let bj := m8get cells j x
      let diff := fsL (fsX bi bj) und
      let bad' := fsO bad (fsL diff (fsX full bi))
      (fsL und (fsX full diff), bad')

def localPassA (k : ℕ) (D : CDeck) : ℕ :=
  let full := ones D.width
  allB full (fun j => allB full (fun i => fsX full (localPairGo full i j D.cells k).2) j) k

theorem localPassA_keeps {G : SimpleGraph V} {m k h : ℕ} {D : CDeck}
    (hk : k ≤ m) (hm : m ≤ 8) (hw : h < D.width)
    (hcar : CarriesA G k D.cells h) (hn : Normal G m) :
    (localPassA k D).testBit h = true := by
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hw
  unfold localPassA
  rw [allB_bit hf]
  intro j hj
  rw [allB_bit hf]
  intro i hi
  rw [natNeg_bit hf]
  have hinv : ∀ n ≤ k,
      ((localPairGo (ones D.width) i j D.cells n).1.testBit h = true ↔
        ∀ t < n, t ≠ i → t ≠ j →
          ((m8get D.cells i t).testBit h = (m8get D.cells j t).testBit h)) ∧
      (localPairGo (ones D.width) i j D.cells n).2.testBit h = false := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [localPairGo, hf]
    | succ x ih =>
      intro hx
      obtain ⟨hund, hbad⟩ := ih (by omega)
      simp only [localPairGo]
      by_cases hskip : (x == i || x == j) = true
      · simp only [hskip, ↓reduceIte]
        refine ⟨?_, hbad⟩
        rw [hund]
        have hxij : x = i ∨ x = j := by simpa using hskip
        constructor
        · intro hall t ht hti htj
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hall t hlt hti htj
          · rcases hxij with rfl | rfl <;> contradiction
        · intro hall t ht hti htj
          exact hall t (Nat.lt_succ_of_lt ht) hti htj
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        have hxi : x ≠ i := by intro heq; subst heq; simp at hskip
        have hxj : x ≠ j := by intro heq; subst heq; simp at hskip
        constructor
        · rw [natLand_bit, natNeg_bit hf, hund]
          constructor
          · rintro ⟨hall, hndiff⟩ t ht hti htj
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
            · exact hall t hlt hti htj
            · by_contra hne
              apply hndiff
              rw [natLand_bit, natXor_tb, hund]
              refine ⟨?_, hall⟩
              cases h1 : (m8get D.cells i t).testBit h <;> cases h2 : (m8get D.cells j t).testBit h <;> simp_all
          · intro hall
            refine ⟨fun t ht hti htj => hall t (Nat.lt_succ_of_lt ht) hti htj, ?_⟩
            intro hdiff
            rw [natLand_bit, natXor_tb] at hdiff
            have heq := hall x (Nat.lt_succ_self x) hxi hxj
            rw [heq] at hdiff
            simp at hdiff
        · apply Bool.eq_false_iff.mpr
          intro hbad'
          rw [natLor_bit] at hbad'
          rcases hbad' with h1 | h2
          · exact Bool.false_ne_true (hbad.symm.trans h1)
          · rw [natLand_bit, natLand_bit, natXor_tb, natNeg_bit hf, hund] at h2
            obtain ⟨⟨hxor, hall⟩, hni⟩ := h2
            have hif : (m8get D.cells i x).testBit h = false := Bool.eq_false_iff.mpr hni
            have hjt : (m8get D.cells j x).testBit h = true := by
              rw [hif] at hxor; simpa using hxor
            let u : V := ⟨i, by omega⟩
            let v : V := ⟨j, by omega⟩
            let w : V := ⟨x, by omega⟩
            have hprior (t : V) (ht : t < w) (htu : t ≠ u) (htv : t ≠ v) : Cvr G u t ↔ Cvr G v t := by
              have heq := hall t.val ht (fun h => htu (Fin.ext h)) (fun h => htv (Fin.ext h))
              have huk : u.val < k := show i < k by omega
              have htk : t.val < k := by change t.val < x at ht; omega
              rw [← hcar u t huk htk, ← hcar v t hj htk, heq]
            have hu' := normal_first_neighbor hn (by omega) (u := u) (v := v) (z := w)
              hi (show j < m by omega) (show x < m by omega)
              (fun h => hxi (congrArg Fin.val h)) (fun h => hxj (congrArg Fin.val h)) hprior
              ((hcar v w hj (show x < k by omega)).mp hjt)
            exact hni ((hcar u w (show i < k by omega) (show x < k by omega)).mpr hu')
  have hbf := (hinv k le_rfl).2
  intro ht
  exact Bool.false_ne_true (hbf.symm.trans ht)

def pairPassA (m : ℕ) (D : CDeck) : ℕ :=
  let full := ones D.width
  allB full (fun i => allB full (fun j =>
    fsX full (allB full (fun x => fsO (m8get D.cells i x) (m8get D.cells j x)) m)) m) m

theorem pairPassA_keeps {G : SimpleGraph V} {m h : ℕ} {D : CDeck}
    (hm : m ≤ 8) (hw : h < D.width)
    (hcar : CarriesA G m D.cells h) (hn : Normal G m) (hg : Robust G) :
    (pairPassA m D).testBit h = true := by
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hw
  unfold pairPassA
  rw [allB_bit hf]
  intro i hi
  rw [allB_bit hf]
  intro j hj
  rw [natNeg_bit hf]
  intro hall
  rw [allB_bit hf] at hall
  let x : V := ⟨i, by omega⟩
  let y : V := ⟨j, by omega⟩
  obtain ⟨z, hxz, hyz, hr⟩ := hg x y 12
  have hz : z.val < m := lt_of_not_ge (fun hm' => hr ((hn.root z).mpr hm'))
  have hor := hall z.val hz
  rw [natLor_bit] at hor
  exact hor.elim (fun h1 => hxz ((hcar x z hi hz).mp h1)) (fun h2 => hyz ((hcar y z hj hz).mp h2))

def lexPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range m).filterMap fun j =>
    if i < j then some (i, j) else none

theorem mem_lexPairs {m i j : ℕ} : (i, j) ∈ lexPairs m ↔ i < j ∧ j < m := by
  simp only [lexPairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i', _, j', hj', h⟩
    split at h
    · cases h; exact ⟨by assumption, hj'⟩
    · cases h
  · rintro ⟨hij, hj⟩
    exact ⟨i, hij.trans hj, j, hj, by simp [hij]⟩

theorem lexPairs_pairwise (m : ℕ) (hm : m ≤ 8) :
    (lexPairs m).Pairwise (fun a b => a.1 * 13 + a.2 < b.1 * 13 + b.2) := by
  interval_cases m <;> decide

def validPerm (m : ℕ) (p : R8) : Bool :=
  (List.range m).all fun x =>
    decide (p.get x < m) && (List.range x).all fun y => p.get x != p.get y

def permGo (full : ℕ) (p : R8) (cells : M8) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, bad => bad
  | (i, j) :: rest, und, bad =>
    let a := m8get cells i j
    let b := m8get cells (p.get i) (p.get j)
    let diff := fsL (fsX a b) und
    permGo full p cells rest (fsL und (fsX full diff)) (fsO bad (fsL diff b))

private theorem permGo_spec {full h : ℕ} (hf : full.testBit h = true) (p : R8) (cells : M8)
    (qs : List (ℕ × ℕ)) (hpw : qs.Pairwise (fun a b => a.1 * 13 + a.2 < b.1 * 13 + b.2))
    (und bad : ℕ) (hbad0 : bad.testBit h = false)
    (hres : (permGo full p cells qs und bad).testBit h = true) :
    und.testBit h = true ∧
    ∃ i j, (i, j) ∈ qs ∧
      (m8get cells i j).testBit h = false ∧
      (m8get cells (p.get i) (p.get j)).testBit h = true ∧
      ∀ x y, (x, y) ∈ qs → x * 13 + y < i * 13 + j →
        (m8get cells x y).testBit h = (m8get cells (p.get x) (p.get y)).testBit h := by
  induction qs generalizing und bad with
  | nil =>
    simp [permGo] at hres
    exact (Bool.false_ne_true (hbad0.symm.trans hres)).elim
  | cons q rest ih =>
    rcases q with ⟨u, v⟩
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hrest⟩
    simp only [permGo] at hres
    set a := m8get cells u v
    set b := m8get cells (p.get u) (p.get v)
    set diff := fsL (fsX a b) und
    set und' := fsL und (fsX full diff)
    set bad' := fsO bad (fsL diff b)
    by_cases hbad1 : bad'.testBit h = true
    · rw [natLor_bit] at hbad1
      rcases hbad1 with hb0 | hdb
      · exact (Bool.false_ne_true (hbad0.symm.trans hb0)).elim
      · rw [natLand_bit, natLand_bit, natXor_tb] at hdb
        obtain ⟨⟨hxor, hu⟩, hbt⟩ := hdb
        have haf : a.testBit h = false := by
          rw [hbt] at hxor; cases h1 : a.testBit h <;> simp_all
        refine ⟨hu, u, v, List.mem_cons_self, haf, hbt, ?_⟩
        intro x y hxy hlt
        rcases List.mem_cons.mp hxy with hq | hmr
        · cases hq; exact (Nat.lt_irrefl _ hlt).elim
        · exact (Nat.lt_asymm hlt (hhead (x, y) hmr)).elim
    · have hbad1f : bad'.testBit h = false := Bool.eq_false_iff.mpr hbad1
      obtain ⟨hu', i, j, hmem, hf_ij, ht_ij, hprior⟩ := ih hrest und' bad' hbad1f hres
      rw [natLand_bit, natNeg_bit hf] at hu'
      obtain ⟨hu, hndiff⟩ := hu'
      have hab_eq : a.testBit h = b.testBit h := by
        by_contra hne
        apply hndiff
        dsimp only [diff]
        rw [natLand_bit, natXor_tb]
        refine ⟨?_, hu⟩
        cases h1 : a.testBit h <;> cases h2 : b.testBit h <;> simp_all
      refine ⟨hu, i, j, List.mem_cons_of_mem _ hmem, hf_ij, ht_ij, ?_⟩
      intro x y hxy hlt
      rcases List.mem_cons.mp hxy with hq | hmr
      · cases hq; exact hab_eq
      · exact hprior x y hmr hlt

theorem permGo_keeps {G : SimpleGraph V} {m h : ℕ} {D : CDeck} {p : R8}
    (hm : m ≤ 8) (hw : h < D.width) (hcar : CarriesA G m D.cells h) (hn : Normal G m)
    (hvalid : validPerm m p = true) :
    (fsX (ones D.width) (permGo (ones D.width) p D.cells (lexPairs m) (ones D.width) 0)).testBit h = true := by
  have hf : (ones D.width).testBit h = true := ones_bit.mpr hw
  rw [natNeg_bit hf]
  intro hres
  obtain ⟨_, i, j, hij_mem, hfalse, htrue, hprior⟩ :=
    permGo_spec hf p D.cells (lexPairs m) (lexPairs_pairwise m hm) (ones D.width) 0 (Nat.zero_testBit h) hres
  have hbounded (x : ℕ) (hx : x < m) : p.get x < m :=
    decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hvalid x (List.mem_range.mpr hx))).1
  have hne (x y : ℕ) (hx : x < m) (hy : y < x) : p.get x ≠ p.get y := by
    have hi := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hvalid x (List.mem_range.mpr hx))).2
    have hr := List.all_eq_true.mp hi y (List.mem_range.mpr hy)
    simpa using hr
  let efn (x : ℕ) : ℕ := if x < m then p.get x else x
  have hprop {x : ℕ} : efn x < m ↔ x < m := by
    constructor
    · intro hx
      by_contra hnot
      exact hnot (by simpa only [efn, ite_eq_right hnot] using hx)
    · intro hx
      simpa only [efn, ite_eq_left hx] using hbounded x hx
  let f (x : V) : V := ⟨efn x.val, by
    by_cases hx : x.val < m
    · simpa only [efn, ite_eq_left hx] using (hbounded _ hx).trans (by omega)
    · simpa only [efn, ite_eq_right hx] using x.isLt⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hxy' : efn x.val = efn y.val := congrArg Fin.val hxy
    by_cases hx : x.val < m
    · have hy : y.val < m := hprop.mp (hxy' ▸ hprop.mpr hx)
      simp only [efn, ite_eq_left hx, ite_eq_left hy] at hxy'
      rcases lt_trichotomy x.val y.val with hh | hh | hh
      · exact (hne _ _ hy hh hxy'.symm).elim
      · exact Fin.ext hh
      · exact (hne _ _ hx hh hxy').elim
    · have hy : ¬ y.val < m := fun hy => hx (hprop.mp (hxy'.symm ▸ hprop.mpr hy))
      apply Fin.ext
      simpa only [efn, ite_eq_right hx, ite_eq_right hy] using hxy'
  let e := Equiv.ofBijective f ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
  have he12 : e 12 = 12 := by
    apply Fin.ext
    change efn 12 = 12
    exact ite_eq_right (by omega)
  have heA (x : V) : (e x).val < m ↔ x.val < m := hprop
  have he_lt (x : V) (hx : x.val < m) : (e x).val = p.get x.val := by
    change efn x.val = p.get x.val
    exact ite_eq_left hx
  obtain ⟨hij, hjm⟩ := mem_lexPairs.mp hij_mem
  have him : i < m := hij.trans hjm
  let vi : V := ⟨i, by omega⟩
  let vj : V := ⟨j, by omega⟩
  have hnc : ¬ Cvr G vi vj := by
    intro hc
    have ht := (hcar vi vj him hjm).mpr hc
    exact Bool.false_ne_true (hfalse.symm.trans ht)
  have hc : Cvr G (e vi) (e vj) := by
    have h1 := (hcar (e vi) (e vj) ((heA vi).mpr him) ((heA vj).mpr hjm)).mp
    rw [he_lt vi him, he_lt vj hjm] at h1
    exact h1 htrue
  obtain ⟨a, b, hab, hwt, hca, hnca⟩ := hn.order e he12 heA vi vj (show vi < vj from hij) hnc hc
  have hbm : b.val < m := by
    change wt m i j ≤ wt m a.val b.val at hwt
    by_contra hnot
    simp only [wt, ite_eq_left hjm, ite_eq_right hnot] at hwt
    have ha := a.isLt
    have hb := b.isLt
    split at hwt <;> omega
  have ham : a.val < m := (show a.val < b.val from hab).trans hbm
  have hle : a.val * 13 + b.val ≤ i * 13 + j := by
    change wt m i j ≤ wt m a.val b.val at hwt
    simp only [wt, ite_eq_left hjm, ite_eq_left hbm] at hwt
    omega
  have hne_pair : a.val * 13 + b.val ≠ i * 13 + j := by
    intro heq
    have hva : a = vi := Fin.ext (show a.val = i by omega)
    have hvb : b = vj := Fin.ext (show b.val = j by omega)
    rw [hva, hvb] at hca
    exact hnc hca
  have hlt : a.val * 13 + b.val < i * 13 + j := Nat.lt_of_le_of_ne hle hne_pair
  have hbit := hprior a.val b.val (mem_lexPairs.mpr ⟨hab, hbm⟩) hlt
  have h1 : (m8get D.cells a.val b.val).testBit h = true := (hcar a b ham hbm).mpr hca
  have h2 : (m8get D.cells (p.get a.val) (p.get b.val)).testBit h = true := hbit.symm.trans h1
  have h3 := (hcar (e a) (e b) ((heA a).mpr ham) ((heA b).mpr hbm)).mp
  rw [he_lt a ham, he_lt b hbm] at h3
  exact hnca (h3 h2)

def aCodeDeckInner (cells : M8) (h j : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let acc' := if (m8get cells i j).testBit h then acc ||| (1 <<< edgePos i j) else acc
    aCodeDeckInner cells h j i acc'

def aCodeDeckOuter (cells : M8) (h : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => aCodeDeckOuter cells h j (aCodeDeckInner cells h j j acc)

def aCodeDeck (m : ℕ) (cells : M8) (h : ℕ) : ℕ := aCodeDeckOuter cells h m 0

private theorem aCodeDeckInner_testBit (cells : M8) (h j n acc b : ℕ) :
    (aCodeDeckInner cells h j n acc).testBit b = true ↔
      acc.testBit b = true ∨ ∃ i < n, edgePos i j = b ∧ (m8get cells i j).testBit h = true := by
  induction n generalizing acc with
  | zero => simp [aCodeDeckInner]
  | succ n ih =>
    simp only [aCodeDeckInner, ih]
    by_cases hb : (m8get cells n j).testBit h = true
    · simp only [hb, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro ((ha | hp) | ⟨i, hi, hp, ht⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨n, Nat.lt_succ_self n, hp, hb⟩
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hp, ht⟩
      · rintro (ha | ⟨i, hi, hp, ht⟩)
        · exact Or.inl (Or.inl ha)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Or.inr ⟨i, hlt, hp, ht⟩
          · exact Or.inl (Or.inr hp)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (ha | ⟨i, hi, hp, ht⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hp, ht⟩
      · rintro (ha | ⟨i, hi, hp, ht⟩)
        · exact Or.inl ha
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Or.inr ⟨i, hlt, hp, ht⟩
          · exact (hb ht).elim

private theorem aCodeDeckOuter_testBit (cells : M8) (h n acc b : ℕ) :
    (aCodeDeckOuter cells h n acc).testBit b = true ↔
      acc.testBit b = true ∨ ∃ i j, i < j ∧ j < n ∧ edgePos i j = b ∧ (m8get cells i j).testBit h = true := by
  induction n generalizing acc with
  | zero => simp [aCodeDeckOuter]
  | succ n ih =>
    simp only [aCodeDeckOuter, ih, aCodeDeckInner_testBit]
    constructor
    · rintro ((ha | ⟨i, hi, hp, ht⟩) | ⟨i, j, hij, hjn, hp, ht⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨i, n, hi, Nat.lt_succ_self n, hp, ht⟩
      · exact Or.inr ⟨i, j, hij, Nat.lt_succ_of_lt hjn, hp, ht⟩
    · rintro (ha | ⟨i, j, hij, hjn, hp, ht⟩)
      · exact Or.inl (Or.inl ha)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hlt | rfl
        · exact Or.inr ⟨i, j, hij, hlt, hp, ht⟩
        · exact Or.inl (Or.inr ⟨i, hij, hp, ht⟩)

private theorem edgePos_small_inj {i j a b : ℕ} (hi : i < j) (hj : j < 8)
    (ha : a < b) (hb : b < 8) (h : edgePos i j = edgePos a b) : i = a ∧ j = b := by
  interval_cases j <;> interval_cases b <;> simp only [edgePos] at h <;> omega

theorem CarriesA.knownA {G : SimpleGraph V} {m h : ℕ} {cells : M8}
    (hcar : CarriesA G m cells h) (hm : m ≤ 8) : KnownA G m (aCodeDeck m cells h) := by
  intro i j hij hj
  have hij' : i.val < j.val := hij
  rw [aCodeDeck, aCodeDeckOuter_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨a, b, hab, hb, hpos, ht⟩
    obtain ⟨ha', hb'⟩ := edgePos_small_inj hab (by omega) hij (by omega) hpos
    rw [ha', hb'] at ht
    exact (hcar i j (hij'.trans hj) hj).mp ht
  · intro hh
    exact ⟨i.val, j.val, hij, hj, rfl, (hcar i j (hij'.trans hj) hj).mpr hh⟩

def aTable : ℕ → List ℕ
  | 4 => [
    0, 1]
  | 5 => [
    0, 1, 3, 7, 19, 33, 51]
  | 6 => [
    0, 1, 3, 7, 11, 15, 19, 31, 33, 51, 63, 139, 143, 275,
    287, 395, 515, 519, 527, 655, 787, 799, 907, 4235, 4239, 16403, 16417, 16435]
  | 7 => [
    0, 1, 3, 7, 11, 15, 19, 31, 33, 51, 63, 75, 79, 95,
    127, 139, 143, 223, 255, 275, 287, 351, 395, 511, 515, 519, 527, 591,
    655, 787, 799, 863, 907, 1023, 2123, 2127, 2143, 2175, 2187, 2399, 2443, 2639,
    2911, 4191, 4235, 4239, 4319, 4351, 4751, 6219, 6223, 6495, 6539, 6735, 7007, 7051,
    8271, 8335, 8467, 8479, 8543, 8587, 8703, 8707, 8711, 8719, 8847, 10319, 10591, 10635,
    10831, 12383, 12511, 12543, 12943, 14411, 14415, 14927, 15199, 15243, 16395, 16399, 16403, 16415,
    16417, 16435, 16447, 16479, 16511, 16523, 16639, 16671, 16779, 16911, 17183, 18527, 18559, 18783,
    19295, 20575, 20619, 20735, 24655, 24719, 24851, 24863, 24927, 24971, 25087, 25095, 25103, 25231,
    26703, 26975, 28767, 28895, 28927, 29327, 30795, 30799, 31311, 31583, 133195, 133199, 133215, 133247,
    133259, 133515, 133711, 141391, 149599, 264271, 264543, 264587, 266335, 266379, 266383, 266463, 266495, 268363,
    268367, 268683, 282763, 395359, 411743, 528479, 528523, 530827, 532559, 532623, 532755, 532999, 533007, 533135,
    534607, 536671, 540691, 540723, 657547, 665679, 792651, 792971, 1048715, 1048719, 1048851, 1048863, 1048971, 1049091,
    1049095, 1049103, 1049231, 1049363, 1049375, 1049483, 1053327, 1057163, 1182091, 1313163, 1581331, 1581575]
  | 8 => [
    0, 1, 3, 7, 11, 15, 19, 31, 33, 51, 63, 75, 79, 95,
    127, 139, 143, 223, 255, 275, 287, 351, 395, 511, 515, 519, 527, 591,
    655, 787, 799, 863, 907, 1023, 2123, 2127, 2143, 2175, 2187, 2399, 2443, 2639,
    2911, 4191, 4235, 4239, 4319, 4351, 4751, 6219, 6223, 6495, 6539, 6735, 7007, 7051,
    8271, 8335, 8467, 8479, 8543, 8587, 8703, 8707, 8711, 8719, 8847, 10319, 10591, 10635,
    10831, 12383, 12511, 12543, 12943, 14411, 14415, 14927, 15199, 15243, 16395, 16399, 16403, 16415,
    16417, 16435, 16447, 16479, 16511, 16523, 16639, 16671, 16779, 16911, 17183, 18527, 18559, 18783,
    19295, 20575, 20619, 20735, 24655, 24719, 24851, 24863, 24927, 24971, 25087, 25095, 25103, 25231,
    26703, 26975, 28767, 28895, 28927, 29327, 30795, 30799, 31311, 31583, 67659, 67663, 68175, 71755,
    75855, 76367, 79947, 92751, 96331, 133195, 133199, 133215, 133247, 133259, 133471, 133515, 133711, 133983,
    135263, 135391, 141391, 141663, 141707, 141903, 143455, 143583, 149599, 149631, 151647, 157775, 158047, 159839,
    159967, 202827, 211019, 227403, 264271, 264543, 264587, 264783, 266335, 266379, 266383, 266463, 266495, 266895,
    268363, 268367, 268639, 268683, 268879, 269151, 269195, 270415, 270479, 270687, 272463, 276559, 280927, 282719,
    282763, 282879, 286799, 286863, 287071, 288847, 292943, 333899, 337999, 338511, 354383, 395359, 395403, 395615,
    396127, 403535, 403807, 403851, 405599, 405727, 411743, 411999, 412511, 419919, 420191, 421983, 422111, 473163,
    489547, 526431, 526463, 526687, 527199, 528479, 528523, 528639, 530827, 532559, 532623, 532755, 532767, 532831,
    532875, 532991, 532999, 533007, 533135, 534607, 534879, 536671, 536799, 536831, 537231, 538699, 538703, 539215,
    539487, 540683, 540687, 540691, 540703, 540723, 540735, 540767, 540799, 540811, 540927, 540959, 541199, 542815,
    542847, 543071, 544863, 544907, 545023, 549151, 551263, 553055, 553215, 600143, 600655, 604235, 657503, 657547,
    665679, 665951, 666191, 667743, 667871, 673887, 673919, 675935, 684127, 735307, 788559, 788831, 790671, 791183,
    792651, 792655, 792927, 792971, 793167, 793439, 796751, 800847, 805215, 807007, 807051, 807167, 811087, 811151,
    811359, 813135, 817231, 878671, 919647, 919691, 928095, 936031, 944207, 944479, 946271, 946399, 1013835, 1048651,
    1048655, 1048671, 1048703, 1048715, 1048719, 1048799, 1048831, 1048851, 1048863, 1048927, 1048971, 1049087, 1049091, 1049095,
    1049103, 1049167, 1049231, 1049363, 1049375, 1049439, 1049483, 1049599, 1050699, 1050703, 1050975, 1051215, 1051487, 1052767,
    1052895, 1052927, 1053327, 1054795, 1054799, 1055311, 1055583, 1056847, 1056911, 1057119, 1057163, 1057279, 1057423, 1058895,
    1059407, 1060959, 1061087, 1062987, 1062991, 1063503, 1065055, 1065087, 1065099, 1065215, 1065247, 1065487, 1065759, 1067359,
    1067871, 1069151, 1069311, 1073231, 1073295, 1073503, 1073663, 1075279, 1077343, 1077471, 1116235, 1116751, 1120331, 1124943,
    1181771, 1181775, 1182047, 1182091, 1182287, 1182559, 1183839, 1183967, 1189967, 1190239, 1190283, 1190479, 1192031, 1192159,
    1200223, 1206351, 1206623, 1208415, 1208543, 1251403, 1312847, 1313119, 1313163, 1313359, 1314911, 1315039, 1315071, 1315471,
    1316939, 1316943, 1317455, 1317727, 1317771, 1318991, 1319055, 1319263, 1321039, 1329503, 1331295, 1331455, 1335375, 1335439,
    1335647, 1337423, 1382475, 1387087, 1444191, 1444703, 1452111, 1454175, 1454303, 1460575, 1461087, 1468495, 1470559, 1470687,
    1575007, 1575039, 1575263, 1575775, 1577055, 1577099, 1577215, 1581135, 1581199, 1581331, 1581343, 1581407, 1581451, 1581567,
    1581575, 1581583, 1581711, 1583183, 1583455, 1585247, 1585375, 1585407, 1585807, 1587275, 1587279, 1587791, 1588063, 1589259,
    1589263, 1589279, 1589311, 1589343, 1589375, 1589503, 1589535, 1589775, 1591391, 1591423, 1591647, 1593439, 1593599, 1597727,
    1599839, 1601631, 1601791, 1649231, 1706079, 1714255, 1714527, 1714767, 1716319, 1716447, 1722463, 1722495, 1724511, 1732703,
    1837135, 1837407, 1839247, 1839759, 1841227, 1841231, 1841503, 1841743, 1842015, 1845327, 1853791, 1855583, 1855743, 1859663,
    1859935, 1968223, 1976671, 1984607, 1993055, 1994975, 8456267, 8456271, 8456783, 8460363, 8464463, 8464975, 8468555, 8481359,
    8484939, 8521823, 8521867, 8538207, 8722507, 8726607, 8742991, 8783967, 8800351, 8988751, 8989263, 8992843, 9046111, 9046155,
    9062495, 9267279, 9308255, 9324639, 9504843, 9505359, 9508939, 9513551, 9771083, 10037839, 10094687, 10111071, 16844879, 16848971,
    16853071, 16910411, 16910415, 16910431, 16910463, 16910475, 16910687, 16910731, 16910927, 16911199, 16912479, 16912607, 16918607, 16918923,
    16920671, 16920799, 16926815, 16926847, 16928863, 16934991, 16937055, 16937183, 16980043, 16988235, 17004619, 17041487, 17041759, 17041803,
    17043599, 17045583, 17045899, 17172831, 17377359, 17434719, 17434763, 17442895, 17451103, 17453151, 17565775, 17566047, 17567887, 17569871,
    17570187, 17897547, 17958987, 17958991, 17959263, 17959307, 17959503, 17961055, 17961183, 17967183, 17969247, 17969375, 17983567, 18028619,
    18090063, 18090335, 18090379, 18094159, 18221407, 18491471, 18614351, 18614623, 18616463, 18618447, 25233483, 25233487, 25241679, 25499723,
    25561183, 25577567, 25765967, 26085471, 26101855, 26282059, 26548299, 33630287, 33634379, 33687647, 33687679, 33687691, 33687947, 33689695,
    33695823, 33696095, 33696139, 33696335, 33697887, 33698015, 33704031, 33706079, 33712479, 33714271, 33765451, 33818703, 33818975, 33820767,
    33820811, 33820815, 33820895, 33820927, 33821327, 33822795, 33822799, 33823071, 33823115, 33823311, 33823583, 33824847, 33824911, 33826895,
    33830991, 33837151, 33837195, 33841231, 33841295, 33843279, 33847375, 33888331, 33892431, 33908815, 33949791, 33949835, 33950047, 33950559,
    33957967, 33960031, 33960159, 33966175, 33974351, 33976415, 34027595, 34082911, 34082955, 34087439, 34089039, 34091103, 34222175, 34351183,
    34738271, 34744399, 34744911, 34746463, 34754655, 34762847, 34867279, 34867551, 34869343, 34869471, 34869503, 34869903, 34871371, 34871375,
    34873423, 34873487, 34875471, 34885727, 34889807, 34889871, 34891855, 34936907, 34998623, 35006543, 35008607, 35022927, 35024991, 35131487,
    35131531, 35136015, 35137615, 35139679, 35270751, 35399759, 42018895, 42276939, 42281039, 42297423, 42338399, 42354783, 42600587, 43325515,
    50403403, 50464847, 50465119, 50465163, 50473039, 50473355, 50489423, 50534475, 50542667, 50559051, 50727263, 50997327, 51120207, 51122319,
    51124303, 51451979, 51513423, 51513695, 51513739, 51521615, 51521931, 51537999, 51583051, 51775839, 52045903, 52168783, 52170895, 52172879,
    67176523, 67177039, 67180619, 67185231, 67188811, 67242059, 67242063, 67242335, 67242379, 67242575, 67242847, 67244127, 67244255, 67250255,
    67250767, 67252319, 67252447, 67260511, 67311691, 67319883, 67373135, 67373407, 67373451, 67373647, 67375199, 67375327, 67375359, 67375759,
    67377227, 67377231, 67379279, 67379343, 67379551, 67381327, 67385423, 67389791, 67395663, 67395727, 67395935, 67397711, 67442763, 67446863,
    67447375, 67504479, 67504991, 67512399, 67514463, 67514591, 67520863, 67521375, 67582027, 67635295, 67635327, 67635551, 67637343, 67637387,
    67637503, 67639691, 67641423, 67641487, 67641619, 67641631, 67641695, 67641739, 67641863, 67641871, 67641999, 67643471, 67645535, 67646095,
    67649547, 67649551, 67649555, 67649567, 67649587, 67649599, 67649631, 67649663, 67649791, 67649823, 67650063, 67651679, 67651711, 67651935,
    67653727, 67653887, 67658015, 67661919, 67709519, 67766367, 67774543, 67775055, 67776607, 67782751, 67784799, 67897423, 67897695, 67899535,
    67900047, 67901515, 67901519, 67901791, 67901835, 67905615, 67914079, 67919951, 67920015, 67920223, 67921999, 68028511, 68028555, 68044895,
    68157579, 68157583, 68157715, 68157727, 68157835, 68157967, 68158095, 68158227, 68158239, 68158347, 68162191, 68166027, 68290955, 68424335,
    68690315, 68948623, 75565131, 75565647, 75573839, 75831371, 75835471, 76098127, 76154975, 76155019, 76171359, 76417119, 76433503, 83953743,
    83957835, 83961935, 84019279, 84019595, 84019791, 84021343, 84021471, 84027471, 84037727, 84088907, 84486223, 84543583, 84543627, 84551759,
    84559967, 84562015, 84674639, 84674911, 84676751, 84678735, 84679051, 85068171, 85199243, 92342347, 92342351, 92350543, 92874831, 93194335,
    93210719, 100743243, 100796511, 100798559, 100804687, 100806751, 100806879, 100812895, 100814943, 100874315, 100927839, 100929631, 100929675, 100933711,
    100933775, 100935759, 100939855, 100997195, 101001295, 101058655, 101058699, 101058911, 101059423, 101066831, 101068895, 101069023, 101075039, 101136459,
    101331039, 101460047, 101978767, 102244879, 109389903, 117512267, 117643339, 119279759, 134219851, 134219855, 134219871, 134219903, 134219915, 134220127,
    134220171, 134220367, 134220639, 134221919, 134221963, 134221967, 134222047, 134222079, 134222479, 134223947, 134223951, 134224223, 134224267, 134224463,
    134224735, 134224779, 134225999, 134226063, 134226195, 134226207, 134226271, 134226315, 134226431, 134226435, 134226439, 134226447, 134226575, 134228047,
    134228319, 134228363, 134228559, 134230111, 134230239, 134230271, 134230671, 134232139, 134232143, 134232655, 134232927, 134232971, 134234123, 134234127,
    134234131, 134234143, 134234145, 134234163, 134234175, 134234207, 134234239, 134234251, 134234367, 134234399, 134234507, 134234639, 134234911, 134236255,
    134236287, 134236511, 134237023, 134238303, 134238347, 134238463, 134242383, 134242447, 134242579, 134242591, 134242655, 134242699, 134242815, 134242823,
    134242831, 134242959, 134244431, 134244703, 134246495, 134246623, 134246655, 134247055, 134248523, 134248527, 134249039, 134249311, 134289483, 134294095,
    134297675, 134310479, 134314059, 134350943, 134350987, 134359119, 134359391, 134359435, 134359631, 134361183, 134361311, 134367327, 134367359, 134369375,
    134375503, 134375775, 134377567, 134377695, 134428747, 134445131, 134481999, 134482271, 134482315, 134484111, 134484623, 134486091, 134486095, 134486411,
    134486607, 134486923, 134490191, 134494287, 134498655, 134500447, 134500491, 134500607, 134504527, 134504591, 134504799, 134506575, 134510671, 134613087,
    134613343, 134613855, 134621535, 134629471, 134637647, 134637919, 134639711, 134746207, 134746251, 134750495, 134750603, 134750735, 134752335, 134754399,
    134754527, 134754959, 134756427, 134756431, 134756943, 134762591, 134766879, 134770783, 134821963, 134875275, 135271055, 135274639, 135274891, 135275151,
    135282827, 135282975, 135283215, 135283487, 135291023, 135408011, 135530891, 135535499, 142678091, 142682703, 142686283, 142699087, 142702667, 142739551,
    142755935, 142940235, 143001695, 143018079, 143210571, 151066699, 151070799, 151128159, 151128203, 151128415, 151128927, 151136335, 151136651, 151138399,
    151138527, 151144543, 151144575, 151146591, 151152719, 151154783, 151154911, 151205963, 151222347, 151259215, 151259487, 151261327, 151263311, 151390559,
    151595087, 151652491, 151660623, 159459407, 159778911, 159795295, 159983695, 167848015, 167852107, 167905419, 167913551, 167913867, 167914063, 167915615,
    167915743, 167923807, 167931999, 167983179, 168036431, 168038543, 168039055, 168040523, 168040527, 168040843, 168041039, 168044623, 168048719, 168054879,
    168054923, 168058959, 168059023, 168061007, 168065103, 168126543, 168192079, 168194143, 168300639, 168305167, 168306767, 168308831, 176236623, 176494667,
    176515151, 184621131, 184691083, 184760395, 184776779, 185739659, 201460107, 201591179, 201593487, 201597071, 201613455, 201855115, 201859215, 201859347,
    201859359, 201859467, 201859591, 201859599, 201859727, 201863823, 201867275, 201867279, 201867295, 201867315, 201867327, 201867551, 201867791, 201875743,
    202137743, 202375307, 202375311, 202375455, 202375563, 202375695, 202375823, 202375967, 202376075, 202379919, 218237323, 218761355]
  | _ => []

def permPool : ℕ → List R8
  | 6 => [
    ⟨1, 0, 3, 2, 4, 5, 6, 7⟩, ⟨2, 4, 1, 0, 3, 5, 6, 7⟩, ⟨1, 0, 2, 4, 3, 5, 6, 7⟩]
  | 7 => [
    ⟨1, 0, 4, 5, 2, 3, 6, 7⟩, ⟨2, 4, 0, 5, 1, 3, 6, 7⟩, ⟨0, 2, 1, 3, 5, 4, 6, 7⟩,
    ⟨1, 0, 3, 2, 5, 4, 6, 7⟩, ⟨1, 0, 2, 4, 3, 5, 6, 7⟩, ⟨0, 2, 1, 4, 3, 5, 6, 7⟩,
    ⟨1, 0, 2, 3, 5, 4, 6, 7⟩, ⟨0, 2, 1, 3, 4, 6, 5, 7⟩, ⟨0, 3, 4, 1, 2, 5, 6, 7⟩,
    ⟨3, 4, 5, 0, 1, 2, 6, 7⟩, ⟨4, 5, 6, 0, 1, 2, 3, 7⟩, ⟨0, 1, 3, 2, 4, 6, 5, 7⟩]
  | 8 => [
    ⟨1, 0, 4, 5, 2, 3, 7, 6⟩, ⟨2, 5, 0, 6, 3, 1, 4, 7⟩, ⟨3, 5, 4, 0, 6, 1, 2, 7⟩,
    ⟨0, 2, 1, 4, 3, 6, 5, 7⟩, ⟨1, 0, 2, 5, 6, 3, 4, 7⟩, ⟨1, 0, 2, 3, 5, 4, 6, 7⟩,
    ⟨1, 0, 2, 4, 3, 5, 7, 6⟩, ⟨0, 2, 1, 3, 4, 6, 5, 7⟩, ⟨0, 2, 1, 3, 5, 4, 6, 7⟩,
    ⟨2, 4, 0, 5, 1, 6, 3, 7⟩, ⟨0, 1, 3, 2, 4, 6, 5, 7⟩, ⟨1, 0, 3, 2, 5, 4, 6, 7⟩,
    ⟨0, 3, 4, 1, 2, 6, 5, 7⟩, ⟨4, 5, 6, 1, 7, 0, 2, 3⟩, ⟨0, 2, 1, 4, 3, 5, 7, 6⟩,
    ⟨0, 2, 1, 3, 6, 7, 4, 5⟩, ⟨0, 3, 1, 2, 5, 6, 4, 7⟩, ⟨0, 2, 1, 3, 4, 5, 7, 6⟩,
    ⟨0, 1, 3, 2, 4, 5, 7, 6⟩, ⟨0, 3, 4, 1, 2, 5, 7, 6⟩, ⟨4, 1, 2, 6, 0, 5, 3, 7⟩,
    ⟨5, 1, 2, 3, 6, 0, 4, 7⟩, ⟨1, 0, 2, 4, 3, 6, 5, 7⟩, ⟨5, 6, 7, 1, 0, 2, 3, 4⟩,
    ⟨0, 1, 2, 4, 3, 6, 5, 7⟩, ⟨3, 0, 6, 7, 1, 2, 4, 5⟩, ⟨5, 4, 6, 3, 1, 0, 2, 7⟩,
    ⟨1, 0, 4, 5, 2, 3, 6, 7⟩, ⟨4, 2, 3, 5, 0, 1, 6, 7⟩, ⟨0, 1, 2, 4, 3, 5, 7, 6⟩,
    ⟨0, 1, 3, 2, 5, 4, 7, 6⟩, ⟨0, 3, 4, 1, 2, 7, 5, 6⟩, ⟨2, 3, 0, 1, 5, 4, 6, 7⟩,
    ⟨4, 1, 2, 5, 0, 3, 6, 7⟩, ⟨4, 1, 6, 7, 0, 5, 2, 3⟩, ⟨5, 1, 2, 3, 7, 0, 6, 4⟩,
    ⟨6, 5, 2, 3, 4, 0, 1, 7⟩, ⟨1, 4, 5, 0, 2, 7, 3, 6⟩, ⟨4, 1, 5, 6, 0, 2, 3, 7⟩,
    ⟨4, 1, 5, 7, 0, 2, 3, 6⟩, ⟨4, 5, 6, 7, 0, 1, 2, 3⟩, ⟨5, 3, 6, 7, 0, 1, 2, 4⟩]
  | _ => []

def buildLevelA (m : ℕ) : ℕ → CDeck × Bool
  | 0 => (⟨1, M8.zero⟩, true)
  | k + 1 =>
    let (D, ok) := buildLevelA m k
    if !ok then (CDeck.empty, false)
    else
      let D' := forkVertexA D k
      let active := fsL (degPassA (13 - m) (k + 1) D') (localPassA (k + 1) D')
      narrowCols (ones D'.width) D'.width active D'.cells

theorem buildLevelA_present {G : SimpleGraph V} {m : ℕ} (hm : m ≤ 8) (hn : Normal G m) :
    ∀ k ≤ m, (buildLevelA m k).2 = true → PresentA G k (buildLevelA m k).1 := by
  intro k
  induction k with
  | zero =>
    intro _ _
    exact ⟨0, by simp [buildLevelA], fun i _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    intro hk hok
    simp only [buildLevelA] at hok ⊢
    have hprev : (buildLevelA m k).2 = true := by
      cases h : (buildLevelA m k).2
      · simp [h] at hok
      · rfl
    simp only [hprev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨h, hw, hcar⟩ := forkVertexA_present (by omega) (ih (by omega) hprev)
    have hdeg := degPassA_keeps (by omega) hm hw hcar hn
    have hloc := localPassA_keeps hk hm hw hcar hn
    have hact : (fsL (degPassA (13 - m) (k + 1) _) (localPassA (k + 1) _)).testBit h = true :=
      natLand_bit.mpr ⟨hdeg, hloc⟩
    exact narrowA_present ⟨h, hw, hcar, hact⟩ hok

def permFilterMask (m : ℕ) (D : CDeck) (ps : List R8) : ℕ :=
  let full := ones D.width
  let qs := lexPairs m
  ps.foldl (fun acc p => fsL acc (fsX full (permGo full p D.cells qs full 0))) full

theorem permFilterMask_keeps {G : SimpleGraph V} {m h : ℕ} {D : CDeck} {ps : List R8}
    (hm : m ≤ 8) (hw : h < D.width) (hcar : CarriesA G m D.cells h) (hn : Normal G m)
    (hvalid : ps.all (validPerm m) = true) :
    (permFilterMask m D ps).testBit h = true := by
  have hfold : ∀ (l : List R8) (acc : ℕ), acc.testBit h = true → l.all (validPerm m) = true →
      (l.foldl (fun a p => fsL a (fsX (ones D.width) (permGo (ones D.width) p D.cells (lexPairs m) (ones D.width) 0))) acc).testBit h = true := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons p rest ih =>
      intro acc ha hv
      simp only [List.all_cons, Bool.and_eq_true] at hv
      simp only [List.foldl_cons]
      apply ih _ _ hv.2
      exact natLand_bit.mpr ⟨ha, permGo_keeps hm hw hcar hn hv.1⟩
  exact hfold ps (ones D.width) (ones_bit.mpr hw) hvalid

def checkDeckInTable (m : ℕ) (t : ABST) (D : CDeck) : ℕ → Bool
  | 0 => true
  | h + 1 => abstMem t (aCodeDeck m D.cells h) && checkDeckInTable m t D h

theorem checkDeckInTable_sound {m : ℕ} {t : ABST} {D : CDeck} {n h : ℕ}
    (hh : h < n) (hc : checkDeckInTable m t D n = true) :
    abstMem t (aCodeDeck m D.cells h) = true := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hh).elim
  | succ n ih =>
    simp only [checkDeckInTable, Bool.and_eq_true] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
    · exact ih hlt hc.2
    · exact hc.1

def checkInitialM (m : ℕ) : Bool :=
  let (D1, ok1) := buildLevelA m m
  if !ok1 then false
  else
    let pAct := pairPassA m D1
    let (D2, ok2) := narrowCols (ones D1.width) D1.width pAct D1.cells
    if !ok2 then false
    else
      let permAct := permFilterMask m D2 (permPool m)
      let (D3, ok3) := narrowCols (ones D2.width) D2.width permAct D2.cells
      if !ok3 then false
      else checkDeckInTable m (listToABSTGo 12 (aTable m)) D3 D3.width

theorem validPermPool (m : ℕ) (hm : 4 ≤ m) (hx : m ≤ 8) :
    (permPool m).all (validPerm m) = true := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem checkInit4 : checkInitialM 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem checkInit5 : checkInitialM 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem checkInit6 : checkInitialM 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem checkInit7 : checkInitialM 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem checkInit8 : checkInitialM 8 = true := by decide +kernel

theorem checkInitialM_sound {G : SimpleGraph V} {m : ℕ} (hm : 4 ≤ m) (hx : m ≤ 8)
    (hg : Good G) (hn : Normal G m) (hc : checkInitialM m = true) :
    ∃ a ∈ aTable m, KnownA G m a := by
  unfold checkInitialM at hc
  dsimp only at hc
  set r1 := buildLevelA m m
  have hok1 : r1.2 = true := by cases h : r1.2 <;> simp_all
  simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨h1, hw1, hcar1⟩ := buildLevelA_present hx hn m le_rfl hok1
  have hp1 := pairPassA_keeps hx hw1 hcar1 hn hg.1
  set r2 := narrowCols (ones r1.1.width) r1.1.width (pairPassA m r1.1) r1.1.cells
  have hok2 : r2.2 = true := by cases h : r2.2 <;> simp_all
  simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨h2, hw2, hcar2⟩ := narrowA_present ⟨h1, hw1, hcar1, hp1⟩ hok2
  have hperm := permFilterMask_keeps hx hw2 hcar2 hn (validPermPool m hm hx)
  set r3 := narrowCols (ones r2.1.width) r2.1.width (permFilterMask m r2.1 (permPool m)) r2.1.cells
  have hok3 : r3.2 = true := by cases h : r3.2 <;> simp_all
  simp only [hok3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨h3, hw3, hcar3⟩ := narrowA_present ⟨h2, hw2, hcar2, hperm⟩ hok3
  have habst := checkDeckInTable_sound hw3 hc
  exact ⟨aCodeDeck m r3.1.cells h3, listToABSTGo_mem 12 (aTable m) _ habst, hcar3.knownA hx⟩

theorem initial (G : SimpleGraph V) (m : ℕ) (hm : 4 ≤ m) (hx : m ≤ 8)
    (hg : Good G) (hn : Normal G m) : ∃ a ∈ aTable m, KnownA G m a := by
  apply checkInitialM_sound hm hx hg hn
  interval_cases m
  · exact checkInit4
  · exact checkInit5
  · exact checkInit6
  · exact checkInit7
  · exact checkInit8

end Vizing13

end
