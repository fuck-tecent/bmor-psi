import Conjectures.ArxivProblems.BondyOffCycle.Part003

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/

section
namespace OMA.BondyK

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def VL (G : SimpleGraph V) (H : Finset V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain G.Adj ∧ ∀ z ∈ P, z ∈ H

section Helpers

theorem chain_glue {R : V → V → Prop} {A B : List V} {a : V} (hA : A.IsChain R)
    (hl : A.getLast? = some a) (hB : (a :: B).IsChain R) : (A ++ B).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hA, (List.isChain_cons.1 hB).2, ?_⟩
  intro x hx y hy
  rw [hl, Option.mem_def, Option.some.injEq] at hx
  subst hx
  exact (List.isChain_cons.1 hB).1 y hy

theorem getLast?_glue {A B : List V} {a : V} (hl : A.getLast? = some a) :
    (A ++ B).getLast? = (a :: B).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons, hl]
  cases B.getLast? <;> rfl

theorem chain_rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

theorem chain_join {A B : List V} {a b : V} (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (ha : A.getLast? = some a) (hb : B.getLast? = some b) (hab : G.Adj a b) :
    (A ++ B.reverse).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨hA, chain_rev hB, ?_⟩
  intro x hx y hy
  rw [ha, Option.mem_def, Option.some.injEq] at hx
  rw [List.head?_reverse, hb, Option.mem_def, Option.some.injEq] at hy
  subst hx hy; exact hab

theorem getElem?_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q[i]? = some (Q.getD i d) := by
  rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]

theorem getD_mem {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) : Q.getD i d ∈ Q := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem getD_inj {Q : List V} (hn : Q.Nodup) {d : V} {i j : ℕ} (hi : i < Q.length)
    (hj : j < Q.length) (h : Q.getD i d = Q.getD j d) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (hn.getElem_inj_iff).1 h

theorem take_succ_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q.take (i+1) = Q.take i ++ [Q.getD i d] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]; rfl

theorem drop_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    Q.drop i = Q.getD i d :: Q.drop (i+1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi]

theorem exists_getD {Q : List V} {d z : V} (hz : z ∈ Q) : ∃ i < Q.length, Q.getD i d = z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

theorem getLast?_take_getD {Q : List V} {d : V} {i : ℕ} (hi : i < Q.length) :
    (Q.take (i+1)).getLast? = some (Q.getD i d) := by
  rw [take_succ_getD (d := d) hi]; simp

structure Std (G : SimpleGraph V) (H : Finset V) (Q : List V) : Prop where
  vl : VL G H Q
  max : ∀ l, VL G H l → l.length ≤ Q.length

def CycB (G : SimpleGraph V) (H : Finset V) (L : ℕ) : Prop :=
  ∀ l, VL G H l → 3 ≤ l.length → (∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) → l.length ≤ L

def Off (H : Finset V) (Q M : List V) : Prop :=
  M.Nodup ∧ (∀ z ∈ M, z ∈ H) ∧ ∀ z ∈ M, z ∉ Q

variable {H : Finset V} {Q : List V}

theorem seg_le (hs : Std G H Q) (d : V) {s t : ℕ} (hst : s < t) (ht : t < Q.length)
    {M : List V} (hM : Off H Q M)
    (hch : (Q.getD s d :: (M ++ [Q.getD t d])).IsChain G.Adj) : s + 1 + M.length ≤ t := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hMn, hMH, hMQ⟩ := hM
  have hs' : s < Q.length := by omega
  have e1 : Q.drop t = Q.getD t d :: Q.drop (t+1) := drop_getD ht
  have c1 : (Q.take (s+1) ++ (M ++ [Q.getD t d])).IsChain G.Adj :=
    chain_glue (hQc.take _) (getLast?_take_getD hs') hch
  have hl2 : (Q.take (s+1) ++ (M ++ [Q.getD t d])).getLast? = some (Q.getD t d) := by simp
  have c3 : (Q.getD t d :: Q.drop (t+1)).IsChain G.Adj := by rw [← e1]; exact hQc.drop t
  have c2 := chain_glue c1 hl2 c3
  have hY : VL G H (Q.take (s+1) ++ (M ++ Q.drop t)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨hQn.sublist (List.take_sublist _ _),
        ⟨hMn, hQn.sublist (List.drop_sublist _ _), ?_⟩, ?_⟩
      · intro a ha b hb hab; subst hab; exact hMQ a ha (List.mem_of_mem_drop hb)
      · intro a ha b hb hab; subst hab
        rcases List.mem_append.1 hb with hb | hb
        · exact hMQ a hb (List.mem_of_mem_take ha)
        · exact List.disjoint_take_drop hQn (by omega) ha hb
    · rw [e1]; simpa using c2
    · intro z hz
      simp only [List.mem_append] at hz
      rcases hz with hz | hz | hz
      · exact hQH z (List.mem_of_mem_take hz)
      · exact hMH z hz
      · exact hQH z (List.mem_of_mem_drop hz)
  have := hs.max _ hY
  simp only [List.length_append, List.length_take, List.length_drop] at this
  omega

theorem ext_le (hs : Std G H Q) (d : V) {j : ℕ} (hj : j < Q.length) {M : List V}
    (hM : Off H Q M) (hch : (Q.getD j d :: M).IsChain G.Adj) :
    j + 1 + M.length ≤ Q.length := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hMn, hMH, hMQ⟩ := hM
  have hY : VL G H (Q.take (j+1) ++ M) := by
    refine ⟨?_, chain_glue (hQc.take _) (getLast?_take_getD hj) hch, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hQn.sublist (List.take_sublist _ _), hMn, ?_⟩
      intro a ha b hb hab; subst hab; exact hMQ a hb (List.mem_of_mem_take ha)
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hQH z (List.mem_of_mem_take hz)
      · exact hMH z hz
  have := hs.max _ hY
  simp only [List.length_append, List.length_take] at this
  omega

theorem ext_le' (hs : Std G H Q) (d : V) {j : ℕ} (hj : j < Q.length) {M : List V}
    (hM : Off H Q M) (hch : (M ++ [Q.getD j d]).IsChain G.Adj) : M.length ≤ j := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hMn, hMH, hMQ⟩ := hM
  have e1 : Q.drop j = Q.getD j d :: Q.drop (j+1) := drop_getD hj
  have c3 : (Q.getD j d :: Q.drop (j+1)).IsChain G.Adj := by rw [← e1]; exact hQc.drop j
  have c2 := chain_glue hch (by simp) c3
  have hY : VL G H (M ++ Q.drop j) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hMn, hQn.sublist (List.drop_sublist _ _), ?_⟩
      intro a ha b hb hab; subst hab; exact hMQ a ha (List.mem_of_mem_drop hb)
    · rw [e1]; simpa using c2
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hMH z hz
      · exact hQH z (List.mem_of_mem_drop hz)
  have := hs.max _ hY
  simp only [List.length_append, List.length_drop] at this
  omega

theorem cyc_le (hs : Std G H Q) {L : ℕ} (hc : CycB G H L) (d : V) {a b : ℕ} (hab : a ≤ b)
    (hb : b < Q.length) {M : List V} (hM : Off H Q M)
    (hch : (Q.getD b d :: (M ++ [Q.getD a d])).IsChain G.Adj)
    (h3 : 3 ≤ b + 1 - a + M.length) : b + 1 - a + M.length ≤ L := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hMn, hMH, hMQ⟩ := hM
  have hseg_len : ((Q.take (b+1)).drop a).length = b + 1 - a := by
    simp only [List.length_drop, List.length_take]; omega
  have hseg_head : ((Q.take (b+1)).drop a).head? = some (Q.getD a d) := by
    rw [List.head?_drop, List.getElem?_take_of_lt (by omega), getElem?_getD (by omega)]
  have hseg_last : ((Q.take (b+1)).drop a).getLast? = some (Q.getD b d) := by
    rw [List.getLast?_drop, if_neg (by simp only [List.length_take]; omega),
      getLast?_take_getD hb]
  have hseg_mem : ∀ z ∈ (Q.take (b+1)).drop a, z ∈ Q := fun z hz =>
    List.mem_of_mem_take (List.mem_of_mem_drop hz)
  have hch' : ((Q.getD b d :: M) ++ [Q.getD a d]).IsChain G.Adj := by simpa using hch
  obtain ⟨hbM, -, hclose⟩ := List.isChain_append.1 hch'
  have hY : VL G H ((Q.take (b+1)).drop a ++ M) := by
    refine ⟨?_, chain_glue ((hQc.take _).drop _) hseg_last hbM, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(hQn.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _), hMn, ?_⟩
      intro x hx y hy hxy; subst hxy; exact hMQ x hy (hseg_mem x hx)
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hQH z (hseg_mem z hz)
      · exact hMH z hz
  have := hc _ hY (by simp only [List.length_append, hseg_len]; omega) (by
    rw [getLast?_glue hseg_last, List.head?_append, hseg_head]
    intro x hx y hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hclose x hx _ (by simp))
  simpa only [List.length_append, hseg_len] using this

theorem slot_count (P : Finset (ℤ × ℕ)) (lo hi : ℤ)
    (h1 : ∀ x ∈ P, lo ≤ x.1 - x.2 ∧ x.1 + x.2 + 1 ≤ hi)
    (h2 : ∀ x ∈ P, ∀ y ∈ P, x.1 < y.1 → x.1 + x.2 + 1 < y.1 - y.2) :
    2 * P.card ≤ (hi + 1 - lo).toNat := by
  have hc : (P ×ˢ (Finset.univ : Finset Bool)).card = 2 * P.card := by
    simp [Finset.card_product, mul_comm]
  rw [← hc, ← Int.card_Icc]
  apply Finset.card_le_card_of_injOn
    (fun xb : (ℤ × ℕ) × Bool => if xb.2 then xb.1.1 + xb.1.2 + 1 else xb.1.1 - xb.1.2)
  · intro xb hxb
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hxb
    have := h1 _ hxb.1
    simp only [Finset.coe_Icc, Set.mem_Icc]
    split_ifs <;> omega
  · rintro ⟨⟨a, s⟩, b⟩ hxb ⟨⟨a', s'⟩, b'⟩ hyb hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_univ,
      Set.mem_univ, and_true] at hxb hyb
    have h12 := h2 _ hxb _ hyb
    have h21 := h2 _ hyb _ hxb
    simp only at h12 h21 hxy
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at hxy <;>
      simp only [Prod.mk.injEq, and_true, and_false, reduceCtorEq] <;> omega

def Sys (G : SimpleGraph V) (H : Finset V) (Q : List V) (d : V) (T : ℕ → List V) : Prop :=
  (∀ i < Q.length, Off H Q (T i)) ∧ (∀ i < Q.length, (Q.getD i d :: T i).IsChain G.Adj) ∧
  (∀ i < Q.length, ∀ j < Q.length, i ≠ j → ∀ z ∈ T i, z ∉ T j)

def wt (l : List V) : ℕ := l.length + if l = [] then 0 else 1

def mu (p : ℕ) (T : ℕ → List V) : ℕ := ∑ i ∈ Finset.range p, wt (T i)

def MaxSys (G : SimpleGraph V) (H : Finset V) (Q : List V) (d : V) (T : ℕ → List V) : Prop :=
  Sys G H Q d T ∧ ∀ T', Sys G H Q d T' → mu Q.length T' ≤ mu Q.length T

theorem wt_of_ne_nil {l : List V} (h : l ≠ []) : wt l = l.length + 1 := by simp [wt, h]

theorem wt_le (l : List V) : wt l ≤ l.length + 1 := by unfold wt; split_ifs <;> omega

theorem exists_maxSys (G : SimpleGraph V) (H : Finset V) (Q : List V) (d : V) :
    ∃ T, MaxSys G H Q d T := by
  classical
  have hb : ∀ T, Sys G H Q d T → mu Q.length T ≤ Q.length * (Fintype.card V + 1) := by
    intro T hT
    unfold mu
    calc _ ≤ ∑ i ∈ Finset.range Q.length, (Fintype.card V + 1) :=
          Finset.sum_le_sum fun i hi => by
            have := (hT.1 i (Finset.mem_range.1 hi)).1.length_le_card
            have := wt_le (T i)
            omega
      _ = _ := by simp
  let P : ℕ → Prop := fun n => ∃ T, Sys G H Q d T ∧ mu Q.length T = n
  have h0 : P 0 := ⟨fun _ => [], ⟨fun i _ => ⟨List.nodup_nil, by simp, by simp⟩,
    fun i _ => by simp, by simp⟩, by simp [mu, wt]⟩
  obtain ⟨T, hT, hTn⟩ := Nat.findGreatest_spec (P := P)
    (Nat.zero_le (Q.length * (Fintype.card V + 1))) h0
  refine ⟨T, hT, fun T' hT' => ?_⟩
  rw [hTn]
  exact Nat.le_findGreatest (hb T' hT') ⟨T', hT', rfl⟩

theorem mu_change1 {p i : ℕ} (hi : i < p) {T T' : ℕ → List V}
    (h : ∀ k < p, k ≠ i → T' k = T k) : mu p T' + wt (T i) = mu p T + wt (T' i) := by
  unfold mu
  have hm : i ∈ Finset.range p := Finset.mem_range.2 hi
  rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ (fun k => wt (T k)) hm]
  have : ∑ k ∈ (Finset.range p).erase i, wt (T' k) = ∑ k ∈ (Finset.range p).erase i, wt (T k) :=
    Finset.sum_congr rfl (fun k hk => by
      rw [h k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)])
  rw [this]; ring

theorem mu_change2 {p i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) {T T' : ℕ → List V}
    (h : ∀ k < p, k ≠ i → k ≠ j → T' k = T k) :
    mu p T' + wt (T i) + wt (T j) = mu p T + wt (T' i) + wt (T' j) := by
  have h1 := mu_change1 hi (T := T) (T' := Function.update T i (T' i))
    (fun k _ hk => by simp [Function.update_of_ne hk])
  have h2 := mu_change1 hj (T := Function.update T i (T' i)) (T' := T') (fun k hk hkj => by
    by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki, h k hk hki hkj])
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)] at h1 h2
  omega

variable {d : V} {T : ℕ → List V}

theorem max_ext (hm : MaxSys G H Q d T) {i : ℕ} (hi : i < Q.length) {w : V} (hwH : w ∈ H)
    (hwQ : w ∉ Q) (hwT : ∀ j < Q.length, w ∉ T j) {z : V}
    (hz : (Q.getD i d :: T i).getLast? = some z) (hzw : G.Adj z w) : False := by
  obtain ⟨⟨hoff, hch, hdis⟩, hmx⟩ := hm
  let T' := Function.update T i (T i ++ [w])
  have hT' : Sys G H Q d T' := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk l hl hkl y hy => ?_⟩
    · by_cases hki : k = i
      · subst hki; simp only [T', Function.update_self]
        obtain ⟨h1, h2, h3⟩ := hoff k hk
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨h1, List.nodup_singleton w, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb; subst hb; subst hab; exact hwT k hk ha
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h2 x hx
          · rw [List.mem_singleton] at hx; subst hx; exact hwH
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h3 x hx
          · rw [List.mem_singleton] at hx; subst hx; exact hwQ
      · simp only [T', Function.update_of_ne hki]; exact hoff k hk
    · by_cases hki : k = i
      · subst hki; simp only [T', Function.update_self]
        have : (Q.getD k d :: (T k ++ [w])) = (Q.getD k d :: T k) ++ [w] := rfl
        rw [this, List.isChain_append]
        refine ⟨hch k hk, List.isChain_singleton w, ?_⟩
        intro x hx y hy
        rw [hz, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy; exact hzw
      · simp only [T', Function.update_of_ne hki]; exact hch k hk
    · by_cases hki : k = i
      · subst hki
        have hli : l ≠ k := Ne.symm hkl
        simp only [T', Function.update_self, Function.update_of_ne hli] at hy ⊢
        rcases List.mem_append.1 hy with hy | hy
        · exact hdis k hk l hl hkl y hy
        · rw [List.mem_singleton] at hy; subst hy; exact hwT l hl
      · by_cases hli : l = i
        · subst hli
          simp only [T', Function.update_self, Function.update_of_ne hki] at hy ⊢
          intro hy'
          rcases List.mem_append.1 hy' with hy' | hy'
          · exact hdis k hk l hl hkl y hy hy'
          · rw [List.mem_singleton] at hy'; subst hy'; exact hwT k hk hy
        · simp only [T', Function.update_of_ne hki, Function.update_of_ne hli] at hy ⊢
          exact hdis k hk l hl hkl y hy
  have h1 := mu_change1 hi (T := T) (T' := T') (fun k _ hk => by
    simp [T', Function.update_of_ne hk])
  have h2 := hmx T' hT'
  have hw1 : wt (T' i) = (T i).length + 2 := by
    simp only [T', Function.update_self]
    rw [wt_of_ne_nil (by simp)]; simp
  have hw2 := wt_le (T i)
  omega

theorem max_cut (hm : MaxSys G H Q d T) {i j k : ℕ} (hi : i < Q.length) (hj : j < Q.length)
    (hTi : T i = []) (hk : 1 ≤ k) {y : V} (hy : (T j)[k]? = some y)
    (hiy : G.Adj (Q.getD i d) y) : False := by
  obtain ⟨⟨hoff, hch, hdis⟩, hmx⟩ := hm
  obtain ⟨hkl, hky⟩ := List.getElem?_eq_some_iff.1 hy
  have hij : i ≠ j := by rintro rfl; simp [hTi] at hkl
  obtain ⟨hjn, hjH, hjQ⟩ := hoff j hj
  have hdk : (T j).drop k = y :: (T j).drop (k+1) := by rw [List.drop_eq_getElem_cons hkl, hky]
  let T' := Function.update (Function.update T j ((T j).take k)) i ((T j).drop k)
  have eTi : T' i = (T j).drop k := by simp [T']
  have eTj : T' j = (T j).take k := by simp [T', Function.update_of_ne (Ne.symm hij)]
  have eTm : ∀ m, m ≠ i → m ≠ j → T' m = T m := fun m hmi hmj => by
    simp [T', Function.update_of_ne hmi, Function.update_of_ne hmj]
  have mem' : ∀ m z, z ∈ T' m → (m = i ∧ z ∈ (T j).drop k) ∨ (m = j ∧ z ∈ (T j).take k) ∨
      (m ≠ i ∧ m ≠ j ∧ z ∈ T m) := by
    intro m z hz
    by_cases hmi : m = i
    · subst hmi; rw [eTi] at hz; exact Or.inl ⟨rfl, hz⟩
    · by_cases hmj : m = j
      · subst hmj; rw [eTj] at hz; exact Or.inr (Or.inl ⟨rfl, hz⟩)
      · rw [eTm m hmi hmj] at hz; exact Or.inr (Or.inr ⟨hmi, hmj, hz⟩)
  have hT' : Sys G H Q d T' := by
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm l hl hml z hz hz' => ?_⟩
    · by_cases hmi : m = i
      · subst hmi; rw [eTi]
        exact ⟨hjn.sublist (List.drop_sublist _ _), fun z hz => hjH z (List.mem_of_mem_drop hz),
          fun z hz => hjQ z (List.mem_of_mem_drop hz)⟩
      · by_cases hmj : m = j
        · subst hmj; rw [eTj]
          exact ⟨hjn.sublist (List.take_sublist _ _),
            fun z hz => hjH z (List.mem_of_mem_take hz),
            fun z hz => hjQ z (List.mem_of_mem_take hz)⟩
        · rw [eTm m hmi hmj]; exact hoff m hm
    · by_cases hmi : m = i
      · subst hmi; rw [eTi, hdk, List.isChain_cons_cons]
        refine ⟨hiy, ?_⟩
        rw [← hdk]; exact (List.isChain_cons.1 (hch j hj)).2.drop k
      · by_cases hmj : m = j
        · subst hmj; rw [eTj]
          have := (hch m hj).take (k+1)
          simpa using this
        · rw [eTm m hmi hmj]; exact hch m hm
    · have hTk : ∀ a b, a ∈ (T j).take k → b ∈ (T j).drop k → a ≠ b := by
        intro a b ha hb hab; subst hab; exact List.disjoint_take_drop hjn le_rfl ha hb
      rcases mem' m z hz with ⟨hm1, h1⟩ | ⟨hm1, h1⟩ | ⟨hmi, hmj, h1⟩ <;>
        rcases mem' l z hz' with ⟨hl1, h2⟩ | ⟨hl1, h2⟩ | ⟨hli, hlj, h2⟩
      · exact hml (hm1.trans hl1.symm)
      · exact hTk z z h2 h1 rfl
      · exact hdis j hj l hl (Ne.symm hlj) z (List.mem_of_mem_drop h1) h2
      · exact hTk z z h1 h2 rfl
      · exact hml (hm1.trans hl1.symm)
      · exact hdis j hj l hl (Ne.symm hlj) z (List.mem_of_mem_take h1) h2
      · exact hdis m hm j hj hmj z h1 (List.mem_of_mem_drop h2)
      · exact hdis m hm j hj hmj z h1 (List.mem_of_mem_take h2)
      · exact hdis m hm l hl hml z h1 h2
  have h1 := mu_change2 hi hj hij (T := T) (T' := T') (fun m _ hmi hmj => eTm m hmi hmj)
  have h2 := hmx T' hT'
  have w0 : wt (T i) = 0 := by rw [hTi]; rfl
  have w1 : wt (T j) = (T j).length + 1 := wt_of_ne_nil (List.ne_nil_of_length_pos (by omega))
  have w2 : wt ((T j).drop k) = (T j).length - k + 1 := by
    rw [wt_of_ne_nil (by rw [hdk]; simp)]; simp
  have w3 : wt ((T j).take k) = k + 1 := by
    rw [wt_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega))]; simp; omega
  rw [eTi, eTj] at h1
  omega

theorem nbr_v (hm : MaxSys G H Q d T) {i : ℕ} (hi : i < Q.length) (hTi : T i = []) {w : V}
    (hwH : w ∈ H) (hw : G.Adj (Q.getD i d) w) :
    w ∈ Q ∨ ∃ j < Q.length, (T j).head? = some w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hwQ, hwh⟩ := hcon
  have hwT : ∀ j < Q.length, w ∉ T j := by
    intro j hj hwj
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hwj
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact hwh j hj (by rw [List.head?_eq_getElem?]; exact hk)
    · exact max_cut hm hi hj hTi hk1 hk hw
  exact max_ext hm hi hwH hwQ hwT (z := Q.getD i d) (by simp [hTi]) hw

theorem nbr_u (hm : MaxSys G H Q d T) {i : ℕ} (hi : i < Q.length) {w : V} (hwH : w ∈ H)
    {z : V} (hz : (Q.getD i d :: T i).getLast? = some z) (hw : G.Adj z w) :
    w ∈ Q ∨ ∃ j < Q.length, w ∈ T j := by
  by_contra hcon
  push Not at hcon
  exact max_ext hm hi hwH hcon.1 hcon.2 hz hw

theorem getLast?_cons_ne {a : V} {l : List V} (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  rw [List.getLast?_cons, List.getLast?_eq_some_getLast h]; rfl

theorem getLast?_append_ne {l l' : List V} (h : l' ≠ []) : (l ++ l').getLast? = l'.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]; rfl

theorem getLast_take_succ {a : V} {l : List V} {k : ℕ} {w : V} (hk : l[k]? = some w) :
    (a :: l.take (k+1)).getLast? = some w := by
  rw [List.getLast?_cons, List.getLast?_take]; simp [hk]

structure Pend (G : SimpleGraph V) (H : Finset V) (Q : List V) (d : V) (j : ℕ) (A : List V)
    (y : V) : Prop where
  off : Off H Q A
  ch : (Q.getD j d :: A).IsChain G.Adj
  last : (Q.getD j d :: A).getLast? = some y

theorem off_append {A B : List V} (hA : Off H Q A) (hB : Off H Q B) (hAB : ∀ z ∈ A, z ∉ B) :
    Off H Q (A ++ B) := by
  refine ⟨List.nodup_append.2 ⟨hA.1, hB.1, fun a ha b hb hab => hAB a ha (hab ▸ hb)⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · rcases List.mem_append.1 hz with hz | hz
    exacts [hA.2.1 z hz, hB.2.1 z hz]
  · rcases List.mem_append.1 hz with hz | hz
    exacts [hA.2.2 z hz, hB.2.2 z hz]

theorem off_reverse {A : List V} (hA : Off H Q A) : Off H Q A.reverse :=
  ⟨List.nodup_reverse.2 hA.1, fun z hz => hA.2.1 z (List.mem_reverse.1 hz),
    fun z hz => hA.2.2 z (List.mem_reverse.1 hz)⟩

theorem off_sub {A B : List V} (hA : Off H Q A) (h : B.Sublist A) : Off H Q B :=
  ⟨hA.1.sublist h, fun z hz => hA.2.1 z (h.subset hz), fun z hz => hA.2.2 z (h.subset hz)⟩

theorem pend_snoc {j : ℕ} {A : List V} {x u : V} (hP : Pend G H Q d j A x) (hxu : G.Adj x u)
    (huH : u ∈ H) (huQ : u ∉ Q) (huA : u ∉ A) : Pend G H Q d j (A ++ [u]) u := by
  refine ⟨off_append hP.off ⟨List.nodup_singleton u, by simpa using huH, by simpa using huQ⟩
    (fun z hz hz' => by rw [List.mem_singleton] at hz'; subst hz'; exact huA hz), ?_,
    by rw [getLast?_cons_ne (by simp)]; simp⟩
  have := chain_join hP.ch (List.isChain_singleton u) hP.last (by simp) hxu
  simpa using this

theorem pend_take {j : ℕ} {A : List V} (hA : Off H Q A) (hch : (Q.getD j d :: A).IsChain G.Adj)
    (t : ℕ) : Pend G H Q d j (A.take t)
      ((Q.getD j d :: A.take t).getLast (List.cons_ne_nil _ _)) :=
  ⟨off_sub hA (List.take_sublist _ _), by have := hch.take (t+1); simpa using this,
    List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩

theorem pend_hi (hs : Std G H Q) {j : ℕ} (hj : j < Q.length) {A : List V} {x : V}
    (hP : Pend G H Q d j A x) : j + 1 + A.length ≤ Q.length :=
  ext_le hs d hj hP.off hP.ch

theorem pend_lo (hs : Std G H Q) {j : ℕ} (hj : j < Q.length) {A : List V} {x : V}
    (hP : Pend G H Q d j A x) : A.length ≤ j := by
  have := ext_le' hs d hj (off_reverse hP.off) (by have := chain_rev hP.ch; simpa using this)
  simpa using this

theorem join_le (hs : Std G H Q) {a b : ℕ} (hab : a < b) (hb : b < Q.length) {A B : List V}
    {x y : V} (hA : Pend G H Q d a A x) (hB : Pend G H Q d b B y) (hxy : G.Adj x y)
    (hAB : ∀ z ∈ A, z ∉ B) : a + 1 + (A.length + B.length) ≤ b := by
  have := seg_le hs d hab hb (M := A ++ B.reverse)
    (off_append hA.off (off_reverse hB.off) (fun z hz hz' => hAB z hz (List.mem_reverse.1 hz')))
    (by have := chain_join hA.ch hB.ch hA.last hB.last hxy; simpa using this)
  simpa using this

theorem join_cyc (hs : Std G H Q) {L : ℕ} (hc : CycB G H L) {a b : ℕ} (hab : a < b)
    (hb : b < Q.length) {A B : List V} {x y : V} (hA : Pend G H Q d a A x)
    (hB : Pend G H Q d b B y) (hxy : G.Adj x y) (hAB : ∀ z ∈ A, z ∉ B)
    (h1 : 1 ≤ A.length + B.length) : b + 1 - a + (A.length + B.length) ≤ L := by
  have := cyc_le hs hc d hab.le hb (M := B ++ A.reverse)
    (off_append hB.off (off_reverse hA.off) (fun z hz hz' => hAB z (List.mem_reverse.1 hz') hz))
    (by have := chain_join hB.ch hA.ch hB.last hA.last hxy.symm; simpa using this)
    (by simp only [List.length_append, List.length_reverse]; omega)
  simp only [List.length_append, List.length_reverse] at this; omega

theorem chord_le (hs : Std G H Q) {L : ℕ} (hc : CycB G H L) {i : ℕ} (hi : i < Q.length)
    {A : List V} {u y : V} (hP : Pend G H Q d i A u) {t : ℕ} (ht : t + 2 ≤ A.length)
    (hy : (Q.getD i d :: A.take t).getLast? = some y) (huy : G.Adj u y) :
    A.length + 1 - t ≤ L := by
  obtain ⟨hQn, hQc, hQH⟩ := hs.vl
  obtain ⟨hAn, hAH, hAQ⟩ := hP.off
  have he : Q.getD i d :: A = (Q.getD i d :: A.take t) ++ A.drop t := by simp
  have hch := hP.ch
  rw [he, List.isChain_append] at hch
  obtain ⟨-, hc2, hlink⟩ := hch
  have hymem : y ∈ Q.getD i d :: A.take t := List.mem_of_getLast? hy
  have hdn : A.drop t ≠ [] := by
    intro h; rw [List.drop_eq_nil_iff] at h; omega
  have hnd : (Q.getD i d :: A).Nodup := List.nodup_cons.2 ⟨fun h => hAQ _ h (getD_mem hi), hAn⟩
  rw [he, List.nodup_append] at hnd
  have hyd : y ∉ A.drop t := fun h => hnd.2.2 y hymem y h rfl
  have hyH : y ∈ H := by
    rcases List.mem_cons.1 hymem with h | h
    · rw [h]; exact hQH _ (getD_mem hi)
    · exact hAH y (List.mem_of_mem_take h)
  have hC : VL G H (y :: A.drop t) := by
    refine ⟨List.nodup_cons.2 ⟨hyd, hAn.sublist (List.drop_sublist _ _)⟩, ?_, ?_⟩
    · rw [List.isChain_cons]; exact ⟨fun z hz => hlink y (Option.mem_def.2 hy) z hz, hc2⟩
    · intro z hz
      rcases List.mem_cons.1 hz with h | h
      · rw [h]; exact hyH
      · exact hAH z (List.mem_of_mem_drop h)
  have hlast : (y :: A.drop t).getLast? = some u := by
    rw [getLast?_cons_ne hdn, ← getLast?_append_ne hdn (l := Q.getD i d :: A.take t), ← he]
    exact hP.last
  have := hc _ hC (by simp only [List.length_cons, List.length_drop]; omega) (by
    rw [hlast]; intro x hx z hz
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hz
    subst hx hz; exact huy)
  simp only [List.length_cons, List.length_drop] at this; omega

variable [DecidableRel G.Adj]

def nQ (G : SimpleGraph V) [DecidableRel G.Adj] (Q : List V) (d : V) (z : V) : ℕ :=
  ((Finset.range Q.length).filter (fun t => G.Adj z (Q.getD t d))).card

theorem deg_q (hs : Std G H Q) {L : ℕ} (hL : 2 ≤ L) (hc : CycB G H L) (d : V) {l : ℕ}
    (hl : l < Q.length) :
    nQ G Q d (Q.getD l d) ≤ Q.length - 1 ∧ nQ G Q d (Q.getD l d) ≤ 2 * L - 2 := by
  have h0 : Off H Q ([] : List V) := ⟨List.nodup_nil, by simp, by simp⟩
  constructor
  · calc _ ≤ ((Finset.range Q.length).erase l).card := Finset.card_le_card (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_range] at ht
          refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_range.2 ht.1⟩
          subst h; exact G.irrefl ht.2)
      _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_range.2 hl), Finset.card_range]
  · calc _ ≤ ((Finset.Icc (l + 1 - L) (l + L - 1)).erase l).card :=
          Finset.card_le_card (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_range] at ht
          obtain ⟨ht1, ht2⟩ := ht
          have hne : t ≠ l := by rintro rfl; exact G.irrefl ht2
          refine Finset.mem_erase.2 ⟨hne, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
          · by_contra hlt
            have := cyc_le hs hc d (a := t) (b := l) (by omega) hl h0
              (by simpa [List.isChain_cons_cons] using ht2) (by simp only [List.length_nil]; omega)
            simp only [List.length_nil] at this; omega
          · by_contra hlt
            have := cyc_le hs hc d (a := l) (b := t) (by omega) ht1 h0
              (by simpa [List.isChain_cons_cons] using ht2.symm)
              (by simp only [List.length_nil]; omega)
            simp only [List.length_nil] at this; omega)
      _ ≤ _ := by
          rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Nat.card_Icc]
          omega

theorem deg_x (hs : Std G H Q) {L : ℕ} (hL : 2 ≤ L) (hc : CycB G H L) (d : V) {x : V}
    (hxH : x ∈ H) (hxQ : x ∉ Q) : 2 * nQ G Q d x ≤ Q.length - 1 ∧ nQ G Q d x ≤ L - 1 := by
  have hx : Off H Q [x] := ⟨List.nodup_singleton x, by simpa using hxH, by simpa using hxQ⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (Finset.range Q.length).filter (fun t => G.Adj x (Q.getD t d)) :=
    ⟨_, rfl⟩
  have hn : nQ G Q d x = S.card := by rw [hS]; rfl
  have hmem : ∀ s ∈ S, s < Q.length ∧ G.Adj x (Q.getD s d) := by
    intro s hsS; rw [hS] at hsS; simpa using hsS
  have hlo : ∀ s ∈ S, 1 ≤ s := by
    intro s hsS
    obtain ⟨hsp, hadj⟩ := hmem s hsS
    have := ext_le' hs d hsp hx (by simpa [List.isChain_cons_cons] using hadj)
    simpa using this
  have hhi : ∀ s ∈ S, s + 2 ≤ Q.length := by
    intro s hsS
    obtain ⟨hsp, hadj⟩ := hmem s hsS
    have := ext_le hs d hsp hx (by simpa [List.isChain_cons_cons] using hadj.symm)
    simp only [List.length_singleton] at this; omega
  have hgap : ∀ s ∈ S, ∀ s' ∈ S, s < s' → s + 2 ≤ s' := by
    intro s hsS s' hs'S hss'
    obtain ⟨hsp, hadj⟩ := hmem s hsS
    obtain ⟨hsp', hadj'⟩ := hmem s' hs'S
    have := seg_le hs d hss' hsp' hx (by simpa [List.isChain_cons_cons] using ⟨hadj.symm, hadj'⟩)
    simp only [List.length_singleton] at this; omega
  rw [hn]
  constructor
  · have hinj : Function.Injective (fun s : ℕ => ((s : ℤ), (0 : ℕ))) := by
      intro a b h; simp only [Prod.mk.injEq, Nat.cast_inj, and_true] at h; exact h
    have := slot_count (S.image (fun s : ℕ => ((s : ℤ), (0 : ℕ)))) 1 (Q.length - 1)
      (fun y hy => by
        obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.1 hy
        have := hlo s hsS; have := hhi s hsS
        simp only [Nat.cast_zero]; omega)
      (fun y hy z hz hyz => by
        obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨s', hs'S, rfl⟩ := Finset.mem_image.1 hz
        simp only [Nat.cast_zero] at hyz ⊢
        have := hgap s hsS s' hs'S (by omega)
        omega)
    rw [Finset.card_image_of_injective _ hinj] at this
    omega
  · rcases S.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · calc S.card ≤ (Finset.Icc (S.min' hne) (S.min' hne + L - 2)).card :=
            Finset.card_le_card (fun s hsS => by
              have h1 := Finset.min'_le S s hsS
              refine Finset.mem_Icc.2 ⟨h1, ?_⟩
              rcases Nat.eq_or_lt_of_le h1 with h | h
              · rw [← h]; omega
              · obtain ⟨hsp, hadj⟩ := hmem s hsS
                obtain ⟨hsp0, hadj0⟩ := hmem _ (S.min'_mem hne)
                have := cyc_le hs hc d (a := S.min' hne) (b := s) h1 hsp hx
                  (by simpa [List.isChain_cons_cons] using ⟨hadj.symm, hadj0⟩)
                  (by simp only [List.length_singleton]; omega)
                simp only [List.length_singleton] at this; omega)
        _ ≤ _ := by rw [Nat.card_Icc]; omega

theorem deg_u (hs : Std G H Q) {L : ℕ} (hL : 2 ≤ L) (hc : CycB G H L) (hm : MaxSys G H Q d T)
    {i : ℕ} (hi : i < Q.length) (hTi : T i ≠ []) {u : V}
    (hu : (Q.getD i d :: T i).getLast? = some u) :
    2 * (H.filter (G.Adj u)).card ≤ Q.length - 1 ∧ (H.filter (G.Adj u)).card ≤ L - 1 := by
  obtain ⟨hoff, hch, hdis⟩ := hm.1
  have hPi : Pend G H Q d i (T i) u := ⟨hoff i hi, hch i hi, hu⟩
  have huT : u ∈ T i := by
    have hu' := hu
    rw [getLast?_cons_ne hTi, List.getLast?_eq_some_getLast hTi, Option.some.injEq] at hu'
    rw [← hu']; exact List.getLast_mem hTi
  have huH : u ∈ H := (hoff i hi).2.1 u huT
  have huQ : u ∉ Q := (hoff i hi).2.2 u huT
  have hr : 1 ≤ (T i).length := List.length_pos_of_ne_nil hTi
  have hir := pend_hi hs hi hPi
  have hri := pend_lo hs hi hPi
  let g : ℕ → ℕ → V := fun j t => (Q.getD j d :: (T j).take t).getLast (List.cons_ne_nil _ _)
  have hPg : ∀ j < Q.length, ∀ t, Pend G H Q d j ((T j).take t) (g j t) :=
    fun j hj t => pend_take (hoff j hj) (hch j hj) t
  let P := ((Finset.range Q.length) ×ˢ (Finset.range (Fintype.card V + 1))).filter
    (fun jt => jt.2 ≤ (T jt.1).length ∧ G.Adj u (g jt.1 jt.2))
  have hPm : ∀ jt ∈ P, jt.1 < Q.length ∧ jt.2 ≤ (T jt.1).length ∧ G.Adj u (g jt.1 jt.2) := by
    intro jt hjt
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjt
    exact ⟨hjt.1.1, hjt.2⟩
  have hA : (H.filter (G.Adj u)).card ≤ P.card := by
    refine le_trans (Finset.card_le_card (t := P.image (fun jt => g jt.1 jt.2)) ?_)
      Finset.card_image_le
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_image]
    rcases nbr_u hm hi hw.1 hu hw.2 with hwQ | ⟨j, hj, hwj⟩
    · obtain ⟨j, hj, rfl⟩ := exists_getD (d := d) hwQ
      have hg0 : g j 0 = Q.getD j d := by simp [g]
      refine ⟨(j, 0), ?_, hg0⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hj, by omega⟩, Nat.zero_le _, by rw [hg0]; exact hw.2⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hwj
      have hkl : k < (T j).length := (List.getElem?_eq_some_iff.1 hk).1
      have hlen := (hoff j hj).1.length_le_card
      have hgw : g j (k+1) = w := by
        have h1 := getLast_take_succ (a := Q.getD j d) hk
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at h1
        exact h1
      refine ⟨(j, k+1), ?_, hgw⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hj, by omega⟩, by omega, by rw [hgw]; exact hw.2⟩
  let Pon := P.filter (fun jt => jt.1 = i)
  let Pup := P.filter (fun jt => i < jt.1)
  let Pdn := P.filter (fun jt => jt.1 < i)
  have hB : P.card ≤ Pon.card + Pup.card + Pdn.card := by
    calc P.card ≤ (Pon ∪ Pup ∪ Pdn).card := Finset.card_le_card (fun x hx => by
          simp only [Pon, Pup, Pdn, Finset.mem_union, Finset.mem_filter]
          rcases lt_trichotomy x.1 i with h | h | h
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩))
      _ ≤ _ := by
          have := Finset.card_union_le (Pon ∪ Pup) Pdn
          have := Finset.card_union_le Pon Pup
          omega
  have hon : Pon.card ≤ (T i).length ∧ Pon.card ≤ L - 1 := by
    have key : ∀ jt ∈ Pon, jt.1 = i ∧ jt.2 < (T i).length ∧ (T i).length + 1 ≤ jt.2 + L := by
      intro jt hjt
      simp only [Pon, Finset.mem_filter] at hjt
      obtain ⟨hjtP, hji⟩ := hjt
      obtain ⟨-, ht, hadj⟩ := hPm jt hjtP
      rw [hji] at ht hadj
      have hlt : jt.2 < (T i).length := by
        rcases Nat.lt_or_ge jt.2 (T i).length with h | h
        · exact h
        · exfalso
          have he : jt.2 = (T i).length := le_antisymm ht h
          have h1 := (hPg i hi jt.2).last
          rw [he, List.take_length, hu, Option.some.injEq] at h1
          rw [he, ← h1] at hadj
          exact G.irrefl hadj
      refine ⟨hji, hlt, ?_⟩
      by_cases h2 : jt.2 + 2 ≤ (T i).length
      · have := chord_le hs hc hi hPi h2 (hPg i hi jt.2).last hadj; omega
      · omega
    have inj : Set.InjOn Prod.snd (Pon : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      have := (key x hx).1; have := (key y hy).1
      exact Prod.ext (by omega) hxy
    constructor
    · calc Pon.card ≤ (Finset.range (T i).length).card :=
            Finset.card_le_card_of_injOn Prod.snd (fun x hx => Finset.mem_coe.2
              (Finset.mem_range.2 (key x (Finset.mem_coe.1 hx)).2.1)) inj
        _ = _ := Finset.card_range _
    · calc Pon.card ≤ (Finset.Ico ((T i).length + 1 - L) (T i).length).card :=
            Finset.card_le_card_of_injOn Prod.snd (fun x hx => by
              have := key x (Finset.mem_coe.1 hx)
              rw [Finset.mem_coe, Finset.mem_Ico]; omega) inj
        _ ≤ _ := by rw [Nat.card_Ico]; omega
  have hgam : ∀ x ∈ P, ∀ y ∈ P, x.1 ≠ i → y.1 ≠ i → x.1 < y.1 →
      x.1 + 1 + (x.2 + 1 + y.2) ≤ y.1 := by
    intro x hx y hy hxi hyi hxy
    obtain ⟨hxj, hxt, hxa⟩ := hPm x hx
    obtain ⟨hyj, hyt, hya⟩ := hPm y hy
    have hPx := hPg x.1 hxj x.2
    have hPy := hPg y.1 hyj y.2
    have hux : u ∉ (T x.1).take x.2 := fun h =>
      hdis i hi x.1 hxj (Ne.symm hxi) u huT (List.mem_of_mem_take h)
    have hPx' := pend_snoc hPx hxa.symm huH huQ hux
    have hdisj : ∀ z ∈ (T x.1).take x.2 ++ [u], z ∉ (T y.1).take y.2 := by
      intro z hz hz'
      rcases List.mem_append.1 hz with hz | hz
      · exact hdis x.1 hxj y.1 hyj (by omega) z (List.mem_of_mem_take hz)
          (List.mem_of_mem_take hz')
      · rw [List.mem_singleton] at hz; subst hz
        exact hdis i hi y.1 hyj (Ne.symm hyi) _ huT (List.mem_of_mem_take hz')
    have := join_le hs hxy hyj hPx' hPy hya hdisj
    simp only [List.length_append, List.length_singleton, List.length_take] at this
    omega
  have hupf : ∀ jt ∈ Pup, (i:ℤ) + (T i).length + 1 ≤ jt.1 - jt.2 ∧
      (jt.1:ℤ) + jt.2 + 1 ≤ Q.length - 1 ∧ (jt.1:ℤ) + jt.2 + 1 ≤ i + L - (T i).length := by
    intro jt hjt
    simp only [Pup, Finset.mem_filter] at hjt
    obtain ⟨hjtP, hij⟩ := hjt
    obtain ⟨hj, ht, hadj⟩ := hPm jt hjtP
    have hPj := hPg jt.1 hj jt.2
    have hlen : ((T jt.1).take jt.2).length = jt.2 := by simp; omega
    have hdisj : ∀ z ∈ T i, z ∉ (T jt.1).take jt.2 := fun z hz hz' =>
      hdis i hi jt.1 hj (by omega) z hz (List.mem_of_mem_take hz')
    have h1 := join_le hs hij hj hPi hPj hadj hdisj
    have huS : u ∉ (T jt.1).take jt.2 := hdisj u huT
    have h2 := pend_hi hs hj (pend_snoc hPj hadj.symm huH huQ huS)
    have h3 := join_cyc hs hc hij hj hPi hPj hadj hdisj (by omega)
    simp only [List.length_append, List.length_singleton, hlen] at h1 h2 h3
    omega
  have hdnf : ∀ jt ∈ Pdn, (jt.1:ℤ) + jt.2 + (T i).length + 1 ≤ i ∧ (jt.2:ℤ) + 1 ≤ jt.1 ∧
      (i:ℤ) - jt.1 + 1 + jt.2 + (T i).length ≤ L := by
    intro jt hjt
    simp only [Pdn, Finset.mem_filter] at hjt
    obtain ⟨hjtP, hji⟩ := hjt
    obtain ⟨hj, ht, hadj⟩ := hPm jt hjtP
    have hPj := hPg jt.1 hj jt.2
    have hlen : ((T jt.1).take jt.2).length = jt.2 := by simp; omega
    have hdisj : ∀ z ∈ (T jt.1).take jt.2, z ∉ T i := fun z hz hz' =>
      hdis jt.1 hj i hi (by omega) z (List.mem_of_mem_take hz) hz'
    have h1 := join_le hs hji hi hPj hPi hadj.symm hdisj
    have huS : u ∉ (T jt.1).take jt.2 := fun h => hdisj u h huT
    have h2 := pend_lo hs hj (pend_snoc hPj hadj.symm huH huQ huS)
    have h3 := join_cyc hs hc hji hi hPj hPi hadj.symm hdisj (by omega)
    simp only [List.length_append, List.length_singleton, hlen] at h1 h2 h3
    omega
  obtain ⟨Iu, hIu⟩ : ∃ s : Finset (ℤ × ℕ), s = Pup.image (fun jt => ((jt.1 : ℤ), jt.2)) :=
    ⟨_, rfl⟩
  have hIuc : Iu.card = Pup.card := by
    rw [hIu]
    exact Finset.card_image_of_injective _ (fun a b h => by
      simp only [Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2)
  have hIu2 : ∀ x ∈ Iu, ∀ y ∈ Iu, x.1 < y.1 → x.1 + x.2 + 1 < y.1 - y.2 := by
    intro x hx y hy hxy
    rw [hIu] at hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    simp only [Pup, Finset.mem_filter] at ha hb
    simp only at hxy ⊢
    have := hgam a ha.1 b hb.1 (by omega) (by omega) (by omega)
    omega
  have hupA := slot_count Iu (i + (T i).length + 1) (Q.length - 1) (fun x hx => by
      rw [hIu] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := hupf a ha; simp only; omega) hIu2
  have hupB := slot_count Iu (i + (T i).length + 1) (i + L - (T i).length) (fun x hx => by
      rw [hIu] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := hupf a ha; simp only; omega) hIu2
  obtain ⟨Id, hId⟩ : ∃ s : Finset (ℤ × ℕ), s = Pdn.image (fun jt => (-(jt.1 : ℤ), jt.2)) :=
    ⟨_, rfl⟩
  have hIdc : Id.card = Pdn.card := by
    rw [hId]
    exact Finset.card_image_of_injective _ (fun a b h => by
      simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h; exact Prod.ext h.1 h.2)
  have hId2 : ∀ x ∈ Id, ∀ y ∈ Id, x.1 < y.1 → x.1 + x.2 + 1 < y.1 - y.2 := by
    intro x hx y hy hxy
    rw [hId] at hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    simp only [Pdn, Finset.mem_filter] at ha hb
    simp only at hxy ⊢
    have := hgam b hb.1 a ha.1 (by omega) (by omega) (by omega)
    omega
  have hdnA := slot_count Id (-(i:ℤ) + (T i).length + 1) 0 (fun x hx => by
      rw [hId] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := hdnf a ha; simp only; omega) hId2
  have hdnB := slot_count Id (-(i:ℤ) + (T i).length + 1) (L - i - (T i).length) (fun x hx => by
      rw [hId] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := hdnf a ha; simp only; omega) hId2
  rw [hIuc] at hupA hupB
  rw [hIdc] at hdnA hdnB
  have hdeg := hA.trans hB
  omega

theorem headD_mem {l : List V} (h : l ≠ []) (d : V) : l.headD d ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp

theorem sum_bound (hm : MaxSys G H Q d T) (m : ℕ)
    (hA : ∀ i < Q.length, T i = [] → nQ G Q d (Q.getD i d) ≤ m)
    (hB : ∀ i < Q.length, T i ≠ [] → nQ G Q d ((T i).headD d) +
      (H.filter (G.Adj ((Q.getD i d :: T i).getLast (List.cons_ne_nil _ _)))).card ≤ m) :
    ∑ i ∈ Finset.range Q.length,
      (H.filter (G.Adj ((Q.getD i d :: T i).getLast (List.cons_ne_nil _ _)))).card ≤
      Q.length * m := by
  let Fu : ℕ → ℕ := fun i =>
    (H.filter (G.Adj ((Q.getD i d :: T i).getLast (List.cons_ne_nil _ _)))).card
  let c : ℕ → ℕ := fun i => ((Finset.range Q.length).filter
    (fun j => T j ≠ [] ∧ G.Adj (Q.getD i d) ((T j).headD d))).card
  let Cc : ℕ → ℕ := fun i => if T i = [] then c i else 0
  let D : ℕ → ℕ := fun i => if T i = [] then 0 else nQ G Q d ((T i).headD d)
  have step1 : ∀ i < Q.length, T i = [] → Fu i ≤ nQ G Q d (Q.getD i d) + c i := by
    intro i hi hTi
    have hu : (Q.getD i d :: T i).getLast (List.cons_ne_nil _ _) = Q.getD i d := by
      simp [hTi]
    simp only [Fu, hu]
    calc _ ≤ (((Finset.range Q.length).filter (fun t => G.Adj (Q.getD i d) (Q.getD t d))).image
              (fun t => Q.getD t d) ∪ ((Finset.range Q.length).filter
              (fun j => T j ≠ [] ∧ G.Adj (Q.getD i d) ((T j).headD d))).image
              (fun j => (T j).headD d)).card := Finset.card_le_card (fun w hw => by
            rw [Finset.mem_filter] at hw
            rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
            rcases nbr_v hm hi hTi hw.1 hw.2 with hwQ | ⟨j, hj, hwj⟩
            · obtain ⟨t, ht, rfl⟩ := exists_getD (d := d) hwQ
              exact Or.inl ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hw.2⟩, rfl⟩
            · have hne : T j ≠ [] := by intro h; rw [h] at hwj; simp at hwj
              have hx : (T j).headD d = w := by
                cases hT : T j with
                | nil => exact absurd hT hne
                | cons a l => rw [hT] at hwj; simpa using hwj
              refine Or.inr ⟨j, ?_, hx⟩
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨hj, hne, by rw [hx]; exact hw.2⟩)
      _ ≤ _ := (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le
              Finset.card_image_le)
  have step2 : ∑ i ∈ Finset.range Q.length, Cc i ≤ ∑ i ∈ Finset.range Q.length, D i := by
    calc ∑ i ∈ Finset.range Q.length, Cc i ≤ ∑ i ∈ Finset.range Q.length, c i :=
          Finset.sum_le_sum (fun i _ => by simp only [Cc]; split_ifs <;> omega)
      _ = ∑ i ∈ Finset.range Q.length, ∑ j ∈ Finset.range Q.length,
            if T j ≠ [] ∧ G.Adj (Q.getD i d) ((T j).headD d) then 1 else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [c, Finset.card_filter]
      _ = ∑ j ∈ Finset.range Q.length, ∑ i ∈ Finset.range Q.length,
            if T j ≠ [] ∧ G.Adj (Q.getD i d) ((T j).headD d) then 1 else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [D]
          by_cases hTj : T j = []
          · simp [hTj]
          · simp only [hTj, if_false, ne_eq, not_false_eq_true, true_and]
            rw [nQ, Finset.card_filter]
            exact Finset.sum_congr rfl (fun i _ => by
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd h1.symm h2
              · exact absurd h2.symm h1
              · rfl)
  have step3 : ∀ i ∈ Finset.range Q.length, Fu i + D i ≤ m + Cc i := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    simp only [D, Cc]
    by_cases hTi : T i = []
    · simp only [hTi, if_true]
      have := step1 i hi' hTi
      have := hA i hi' hTi
      omega
    · simp only [hTi, if_false]
      have := hB i hi' hTi
      simp only [Fu]; omega
  have h3 := Finset.sum_le_sum step3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul] at h3
  have : ∑ i ∈ Finset.range Q.length, Fu i ≤ Q.length * m := by omega
  exact this

end Helpers

theorem residual [DecidableRel G.Adj] (H : Finset V) (Q : List V) (hQ : VL G H Q) (hQ1 : Q ≠ [])
    (hmax : ∀ l, VL G H l → l.length ≤ Q.length) (L : ℕ) (hL : 2 ≤ L)
    (hcyc : ∀ l, VL G H l → 3 ≤ l.length → (∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) →
      l.length ≤ L) :
    ∃ (R : ℕ → List V) (u : ℕ → V),
      (∀ i < Q.length, VL G H (R i) ∧ (R i).head? = Q[i]? ∧ (R i).getLast? = some (u i) ∧
          ∀ x ∈ R i, x ∈ Q → Q[i]? = some x) ∧
      (∀ i < Q.length, ∀ j < Q.length, i ≠ j → ∀ x ∈ R i, x ∉ R j) ∧
      (∑ i ∈ Finset.range Q.length, (H.filter (G.Adj (u i))).card) ≤ Q.length * (Q.length - 1) ∧
      (∑ i ∈ Finset.range Q.length, (H.filter (G.Adj (u i))).card) ≤ Q.length * (2 * L - 2) := by
  have hs : Std G H Q := ⟨hQ, hmax⟩
  have hc : CycB G H L := hcyc
  obtain ⟨d⟩ : Nonempty V := ⟨Q.head hQ1⟩
  obtain ⟨T, hm⟩ := exists_maxSys G H Q d
  obtain ⟨hoff, hch, hdis⟩ := hm.1
  have hu : ∀ i, (Q.getD i d :: T i).getLast? =
      some ((Q.getD i d :: T i).getLast (List.cons_ne_nil _ _)) :=
    fun i => List.getLast?_eq_some_getLast _
  have hBx : ∀ i < Q.length, T i ≠ [] →
      2 * nQ G Q d ((T i).headD d) ≤ Q.length - 1 ∧ nQ G Q d ((T i).headD d) ≤ L - 1 :=
    fun i hi hTi => deg_x hs hL hc d ((hoff i hi).2.1 _ (headD_mem hTi d))
      ((hoff i hi).2.2 _ (headD_mem hTi d))
  refine ⟨fun i => Q.getD i d :: T i,
    fun i => (Q.getD i d :: T i).getLast (List.cons_ne_nil _ _), ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨List.nodup_cons.2 ⟨fun h => (hoff i hi).2.2 _ h (getD_mem hi), (hoff i hi).1⟩,
      hch i hi, fun z hz => ?_⟩, ?_, hu i, fun x hx hxQ => ?_⟩
    · rcases List.mem_cons.1 hz with h | h
      · rw [h]; exact hQ.2.2 _ (getD_mem hi)
      · exact (hoff i hi).2.1 z h
    · rw [List.head?_cons]; exact (getElem?_getD hi).symm
    · rcases List.mem_cons.1 hx with h | h
      · rw [h]; exact getElem?_getD hi
      · exact absurd hxQ ((hoff i hi).2.2 x h)
  · intro i hi j hj hij x hxi hxj
    simp only at hxi hxj
    rcases List.mem_cons.1 hxi with h1 | h1 <;> rcases List.mem_cons.1 hxj with h2 | h2
    · exact hij (getD_inj hQ.1 hi hj (h1.symm.trans h2))
    · exact (hoff j hj).2.2 x h2 (h1 ▸ getD_mem hi)
    · exact (hoff i hi).2.2 x h1 (h2 ▸ getD_mem hj)
    · exact hdis i hi j hj hij x h1 h2
  · refine sum_bound hm _ (fun i hi _ => (deg_q hs hL hc d hi).1) (fun i hi hTi => ?_)
    have h1 := hBx i hi hTi
    have h2 := deg_u hs hL hc hm hi hTi (hu i)
    omega
  · refine sum_bound hm _ (fun i hi _ => (deg_q hs hL hc d hi).2) (fun i hi hTi => ?_)
    have h1 := hBx i hi hTi
    have h2 := deg_u hs hL hc hm hi hTi (hu i)
    omega

def CL (G : SimpleGraph V) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y

lemma walk_of_chain : ∀ (l : List V) (x : V), (x :: l).IsChain G.Adj →
    ∃ y, ∃ p : G.Walk x y, p.support = x :: l ∧ (x :: l).getLast? = some y
  | [], x, _ => ⟨x, Walk.nil, rfl, rfl⟩
  | z :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨y, p, hp, hl⟩ := walk_of_chain l z h.2
    exact ⟨y, Walk.cons h.1 p, by simp [hp], by simpa using hl⟩

lemma start_edge {u v w : V} (p : G.Walk u v) (hp : p.IsPath) (h : s(u, w) ∈ p.edges) :
    w = p.getVert 1 := by
  cases p with
  | nil => simp at h
  | @cons _ x _ hadj q =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rw [Walk.cons_isPath_iff] at hp
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · simp [h2]
      · exact absurd h1 (G.ne_of_adj hadj)
    · exact absurd (q.fst_mem_support_of_mem_edges h) hp.2

lemma cycle_of_CL (l : List V) (hnd : l.Nodup) (hc : CL G l) (h3 : 3 ≤ l.length) :
    ∃ a, ∃ w : G.Walk a a, w.IsCycle ∧ w.length = l.length := by
  obtain _ | ⟨x, t⟩ := l
  · simp at h3
  obtain ⟨y, p, hp, hl⟩ := walk_of_chain t x hc.1
  have hyx : G.Adj y x := hc.2 y hl x rfl
  have hpath : p.IsPath := Walk.IsPath.mk' (by rw [hp]; exact hnd)
  have hlen : p.length + 1 = (x :: t).length := by
    rw [← hp, Walk.length_support]
  refine ⟨y, Walk.cons hyx p, ?_, by simp [hlen]⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hpath, fun he => ?_⟩
  rw [Sym2.eq_swap] at he
  have h1 := start_edge p hpath he
  have hy : p.getVert p.length = y := p.getVert_length
  have := hpath.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
    (show p.length ∈ {i | i ≤ p.length} by simp) (by rw [hy, ← h1])
  omega

lemma cycle_length_le {a : V} (w : G.Walk a a) (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have h1 := hw.support_nodup
  have h2 : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support]; simp
  rw [← h2]
  exact h1.length_le_card

lemma le_circumference [DecidableRel G.Adj] {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    w.length ≤ G.circumference := by
  apply le_csSup
  · exact ⟨Fintype.card V, by rintro m ⟨b, w', hw', rfl⟩; exact cycle_length_le w' hw'⟩
  · exact ⟨a, w, hw, rfl⟩

structure Cy (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) : Prop where
  three : 3 ≤ c
  per : ∀ t, f (t + c) = f t
  adj : ∀ t, G.Adj (f t) (f (t + 1))
  inj : ∀ i j, i < c → j < c → f i = f j → i = j
  long : ∀ l : List V, l.Nodup → CL G l → l.length ≤ c

variable {c : ℕ} {f : ℕ → V}

lemma Cy.mod (hD : Cy G c f) (t : ℕ) : f t = f (t % c) := by
  conv_lhs => rw [← Nat.mod_add_div t c]
  induction t / c with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hD.per, ih]

lemma Cy.per' (hD : Cy G c f) (t k : ℕ) : f (t + c * k) = f t := by
  rw [hD.mod, Nat.add_mul_mod_self_left, ← hD.mod]

lemma Cy.eq_iff (hD : Cy G c f) (i j : ℕ) : f i = f j ↔ i % c = j % c := by
  have hc : 0 < c := by have := hD.three; omega
  constructor
  · intro h
    rw [hD.mod i, hD.mod j] at h
    exact hD.inj _ _ (Nat.mod_lt _ hc) (Nat.mod_lt _ hc) h
  · intro h
    rw [hD.mod i, hD.mod j, h]

lemma Cy.ne_of_window (hD : Cy G c f) {b i j : ℕ} (hi1 : b ≤ i) (hi2 : i < b + c) (hj1 : b ≤ j)
    (hj2 : j < b + c) (hij : i ≠ j) : f i ≠ f j := by
  intro h
  rw [hD.eq_iff] at h
  have hc : 0 < c := by have := hD.three; omega
  rcases Nat.lt_or_ge i j with hl | hl
  · have : (j - i) % c = 0 := by
      have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
      exact this
    have h1 : 0 < j - i := by omega
    have h2 : j - i < c := by omega
    rw [Nat.mod_eq_of_lt h2] at this
    omega
  · have : (i - j) % c = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have h1 : 0 < i - j := by omega
    have h2 : i - j < c := by omega
    rw [Nat.mod_eq_of_lt h2] at this
    omega

def up (f : ℕ → V) (s k : ℕ) : List V := (List.range' s k).map f

def dn (f : ℕ → V) (s k : ℕ) : List V := ((List.range' s k).map f).reverse

lemma chain_up (hD : Cy G c f) (s k : ℕ) : (up f s k).IsChain G.Adj := by
  induction k generalizing s with
  | zero => simp [up]
  | succ k ih =>
    cases k with
    | zero => simp [up]
    | succ k =>
      have := ih (s + 1)
      simp only [up, List.range'_succ, List.map_cons] at this ⊢
      exact List.IsChain.cons_cons (hD.adj s) this

lemma chain_dn (hD : Cy G c f) (s k : ℕ) : (dn f s k).IsChain G.Adj := by
  unfold dn
  rw [List.isChain_reverse]
  exact (chain_up hD s k).imp (fun _ _ h => h.symm)

@[simp] lemma up_length (s k : ℕ) : (up f s k).length = k := by simp [up]
@[simp] lemma dn_length (s k : ℕ) : (dn f s k).length = k := by simp [dn]

lemma up_head (s k : ℕ) : (up f s (k + 1)).head? = some (f s) := by
  simp [up, List.range'_succ]
lemma up_last (s k : ℕ) : (up f s (k + 1)).getLast? = some (f (s + k)) := by
  simp [up, List.getLast?_map, List.getLast?_range']
lemma dn_head (s k : ℕ) : (dn f s (k + 1)).head? = some (f (s + k)) := by
  simp [dn, List.head?_reverse, List.getLast?_map, List.getLast?_range']
lemma dn_last (s k : ℕ) : (dn f s (k + 1)).getLast? = some (f s) := by
  simp [dn, List.getLast?_reverse, List.range'_succ]

lemma mem_up {s k : ℕ} {x : V} : x ∈ up f s k ↔ ∃ i, s ≤ i ∧ i < s + k ∧ f i = x := by
  simp only [up, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i, ⟨h1, h2⟩, rfl⟩

lemma mem_dn {s k : ℕ} {x : V} : x ∈ dn f s k ↔ ∃ i, s ≤ i ∧ i < s + k ∧ f i = x := by
  rw [dn, List.mem_reverse]; exact mem_up

lemma nodup_up (hD : Cy G c f) {s k : ℕ} (hk : k ≤ c) : (up f s k).Nodup := by
  unfold up
  rw [List.nodup_map_iff_inj_on List.nodup_range']
  intro i hi j hj hij
  simp only [List.mem_range'_1] at hi hj
  by_contra hne
  exact hD.ne_of_window (b := s) (by omega) (by omega) (by omega) (by omega) hne hij

lemma nodup_dn (hD : Cy G c f) {s k : ℕ} (hk : k ≤ c) : (dn f s k).Nodup := by
  rw [dn, List.nodup_reverse]; exact nodup_up hD hk

lemma nodup_map_window (hD : Cy G c f) (I : List ℕ) (b : ℕ) (hI : ∀ i ∈ I, b ≤ i ∧ i < b + c)
    (hnd : I.Nodup) : (I.map f).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd]
  intro i hi j hj hij
  by_contra hne
  exact hD.ne_of_window (hI i hi).1 (hI i hi).2 (hI j hj).1 (hI j hj).2 hne hij

lemma reroute (hD : Cy G c f) (l O : List V) (I : List ℕ) (b : ℕ) (hperm : l.Perm (O ++ I.map f))
    (hcl : CL G l) (hO : O.Nodup) (hOff : ∀ x ∈ O, ∀ t, f t ≠ x)
    (hI : ∀ i ∈ I, b ≤ i ∧ i < b + c) (hInd : I.Nodup) : O.length + I.length ≤ c := by
  have hnd : l.Nodup := by
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hO, nodup_map_window hD I b hI hInd, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact hOff x hx i hxy.symm
  have := hD.long l hnd hcl
  rw [hperm.length_eq, List.length_append, List.length_map] at this
  exact this

structure OffL (G : SimpleGraph V) (f : ℕ → V) (X : List V) : Prop where
  ne : X ≠ []
  nd : X.Nodup
  ch : X.IsChain G.Adj
  off : ∀ x ∈ X, ∀ t, f t ≠ x

lemma up_succ_eq (s k : ℕ) : up f s (k + 1) = up f s k ++ [f (s + k)] := by
  simp [up, List.range'_concat]

lemma R1 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j : ℕ} (hj : 1 ≤ j) (hjc : j ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j))) :
    X.length + 1 ≤ j := by
  obtain ⟨k, hk⟩ : ∃ k, c - j = k := ⟨_, rfl⟩
  have key := reroute hD (X ++ up f (b + j) (k + 1)) X (List.range' (b + j) (k + 1)) (b + 1)
    (by simp [up]) ?_ hX.nd hX.off ?_ List.nodup_range'
  · simp at key; omega
  · refine ⟨List.IsChain.append hX.ch (chain_up hD _ _) ?_, ?_⟩
    · intro x hx y hy
      rw [up_head] at hy; cases hy; exact h2 x hx
    · intro x hx y hy
      rw [List.getLast?_append, up_last] at hx
      simp at hx; subst hx
      have hb : f (b + j + k) = f b := by
        rw [show b + j + k = b + c by omega, hD.per]
      rw [hb]
      rw [List.head?_append] at hy
      obtain ⟨x0, l0, hx0⟩ := List.ne_nil_iff_exists_cons.mp hX.ne
      rw [hx0] at hy h1; simp at hy h1; subst hy; exact h1
  · intro i hi; simp at hi; omega

lemma OffL.head {X : List V} (hX : OffL G f X) : ∃ x0, X.head? = some x0 := by
  obtain ⟨x0, l0, rfl⟩ := List.ne_nil_iff_exists_cons.mp hX.ne
  exact ⟨x0, rfl⟩

lemma closing_aux {l : List V} {X : List V} (hX : OffL G f X) {v : V}
    (hl : l.getLast? = some v) (h1 : ∀ z ∈ X.head?, G.Adj v z) :
    ∀ x ∈ (X ++ l).getLast?, ∀ y ∈ (X ++ l).head?, G.Adj x y := by
  intro x hx y hy
  rw [List.getLast?_append, hl] at hx
  simp at hx; subst hx
  obtain ⟨x0, hx0⟩ := hX.head
  rw [List.head?_append, hx0] at hy
  simp at hy; subst hy
  exact h1 _ hx0

lemma R3 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j p q : ℕ} (hj : 1 ≤ j)
    (hjp : j + 1 ≤ p) (hpq : p < q) (hqc : q ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (h3 : G.Adj (f (b + 1)) (f (b + p))) (h4 : G.Adj (f (b + j + 1)) (f (b + q))) :
    X.length + p + 1 ≤ q := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, p - (j' + 1) = d + 1 := ⟨p - j' - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - q = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ (dn f (b + j' + 1 + 1) (d + 1) ++ up f (b + q) (k + 1)))) X
    ((List.range' (b + 1) (j' + 1)).reverse ++ ((List.range' (b + j' + 1 + 1) (d + 1)).reverse
      ++ List.range' (b + q) (k + 1))) (b + 1)
    (by simp [up, dn, List.map_reverse]) ?_ hX.nd hX.off ?_ ?_
  · simp at key; omega
  · have hbc : f (b + q + k) = f b := by rw [show b + q + k = b + c by omega, hD.per]
    refine ⟨?_, closing_aux hX (by simp [up_last, hbc]) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · refine List.IsChain.append (chain_dn hD _ _) ?_ ?_
      · refine List.IsChain.append (chain_dn hD _ _) (chain_up hD _ _) ?_
        intro x hx y hy
        rw [dn_last] at hx; rw [up_head] at hy; cases hx; cases hy
        exact h4
      · intro x hx y hy
        rw [dn_last] at hx; cases hx
        rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
        rw [show b + j' + 1 + 1 + d = b + p by omega]; exact h3
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1,
      List.mem_append]
    refine ⟨List.nodup_range', ⟨List.nodup_range', List.nodup_range', ?_⟩, ?_⟩
    · intro a ha b' hb'; omega
    · intro a ha b' hb'; omega

lemma R4 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j q : ℕ} (hj : 1 ≤ j)
    (hjq : j < q) (hqc : q ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (h3 : G.Adj (f (b + 1)) (f (b + q))) :
    X.length + j + 1 ≤ q := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - q = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ up f (b + q) (k + 1))) X
    ((List.range' (b + 1) (j' + 1)).reverse ++ List.range' (b + q) (k + 1)) (b + 1)
    (by simp [up, dn, List.map_reverse]) ?_ hX.nd hX.off ?_ ?_
  · simp at key; omega
  · have hbc : f (b + q + k) = f b := by rw [show b + q + k = b + c by omega, hD.per]
    refine ⟨?_, closing_aux hX (by simp [up_last, hbc]) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · refine List.IsChain.append (chain_dn hD _ _) (chain_up hD _ _) ?_
      intro x hx y hy
      rw [dn_last] at hx; rw [up_head] at hy; cases hx; cases hy
      exact h3
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1]
    refine ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b' hb'; omega

lemma R22 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {r : V} (hr : ∀ t, f t ≠ r)
    (hrX : r ∉ X) {b j : ℕ} (hj : 1 ≤ j) (hjc : j + 1 ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (h3 : G.Adj (f (b + 1)) r) (h4 : G.Adj r (f (b + j + 1))) : False := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - (j' + 1) - 1 = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ (r :: up f (b + j' + 1 + 1) (k + 1)))) (X ++ [r])
    ((List.range' (b + 1) (j' + 1)).reverse ++ List.range' (b + j' + 1 + 1) (k + 1)) (b + 1)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp at key; omega
  · simp only [up, dn, List.map_append, List.map_reverse, List.append_assoc]
    refine List.Perm.append_left X ?_
    simp only [List.singleton_append]
    exact List.perm_middle
  · have hbc : f (b + j' + 1 + 1 + k) = f b := by
      rw [show b + j' + 1 + 1 + k = b + c by omega, hD.per]
    have hl : (r :: up f (b + j' + 1 + 1) (k + 1)).getLast? = some (f b) := by
      rw [List.getLast?_cons, up_last]; simp [hbc]
    refine ⟨?_, closing_aux hX (by rw [List.getLast?_append, hl]; simp) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · refine List.IsChain.append (chain_dn hD _ _) ?_ ?_
      · rw [List.isChain_cons]
        refine ⟨?_, chain_up hD _ _⟩
        intro y hy; rw [up_head] at hy; cases hy; exact h4
      · intro x hx y hy
        rw [dn_last] at hx; cases hx; simp at hy; subst hy; exact h3
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · rw [List.nodup_append]
    refine ⟨hX.nd, List.nodup_singleton r, ?_⟩
    intro x hx y hy hxy; simp at hy; subst hy; subst hxy; exact hrX hx
  · intro x hx t; simp at hx; rcases hx with hx | rfl
    · exact hX.off x hx t
    · exact hr t
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1]
    refine ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b' hb'; omega

def PH (G : SimpleGraph V) (f : ℕ → V) (x y : V) (K : ℕ) : Prop :=
  ∃ X : List V, OffL G f X ∧ K ≤ X.length ∧ (∀ z ∈ X.head?, G.Adj x z) ∧
    (∀ z ∈ X.getLast?, G.Adj z y)

lemma PH.symm {x y : V} {K : ℕ} (h : PH G f x y K) : PH G f y x K := by
  obtain ⟨X, hX, hK, h1, h2⟩ := h
  refine ⟨X.reverse, ⟨by simpa using hX.ne, List.nodup_reverse.mpr hX.nd, ?_, ?_⟩, by simpa, ?_, ?_⟩
  · rw [List.isChain_reverse]; exact hX.ch.imp (fun _ _ h => h.symm)
  · intro x hx; exact hX.off x (List.mem_reverse.mp hx)
  · intro z hz; rw [List.head?_reverse] at hz; exact (h2 z hz).symm
  · intro z hz; rw [List.getLast?_reverse] at hz; exact (h1 z hz).symm

lemma PH.mono {x y : V} {K K' : ℕ} (h : PH G f x y K) (hK : K' ≤ K) : PH G f x y K' := by
  obtain ⟨X, hX, hk, h1, h2⟩ := h; exact ⟨X, hX, by omega, h1, h2⟩

lemma Cy.shift (hD : Cy G c f) {s t : ℕ} (h : s = t + c) : f s = f t := by
  rw [h, hD.per]

def HP (G : SimpleGraph V) (H : Finset V) (x y : V) (X : List V) : Prop :=
  X.Nodup ∧ X.IsChain G.Adj ∧ (∀ z ∈ X, z ∈ H) ∧ X.head? = some x ∧ X.getLast? = some y

structure Comp (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) : Prop where
  off : ∀ x ∈ H, ∀ t, f t ≠ x
  cl : ∀ x ∈ H, ∀ y, G.Adj x y → y ∈ H ∨ ∃ t, f t = y
  conn : ∀ x ∈ H, ∀ y ∈ H, ∃ X, HP G H x y X

end OMA.BondyK
end
