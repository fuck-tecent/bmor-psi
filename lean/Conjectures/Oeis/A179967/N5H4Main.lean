import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions
import Conjectures.Oeis.A179967.BSTCert
import Conjectures.Oeis.A179967.N5H4Chk

noncomputable section

namespace A179967N5H4

open A179967BSTCore
open A179967EulerClosure
open A179967CutList
open A179967DirPrefixDP
open A179967BSTCert


open A179967DirPrefixDP

noncomputable def Edge5 (u v : Fin 19) : Prop := (5 : ℤ) < |(u.val : ℤ) - (v.val : ℤ)|
instance (u v : Fin 19) : Decidable (Edge5 u v) := by unfold Edge5; infer_instance

theorem edge5_iff (u v : Fin 19) : Edge5 u v ↔ u.val + 5 < v.val ∨ v.val + 5 < u.val := by
  unfold Edge5; constructor
  · intro h; rcases le_total (u.val : ℤ) (v.val : ℤ) with huv | hvu
    · left; rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h; omega
    · right; rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at h; omega
  · rintro (h1 | h2)
    · rw [abs_of_nonpos (sub_nonpos.mpr (show (u.val : ℤ) ≤ v.val by omega))]; omega
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (v.val : ℤ) ≤ u.val by omega))]; omega

theorem edge5_symm (u v : Fin 19) : Edge5 u v ↔ Edge5 v u := by unfold Edge5; rw [abs_sub_comm]

noncomputable def IsKUV19 (u v : Fin 19) : Prop := (u.val < 6 ∧ 13 ≤ v.val) ∨ (13 ≤ u.val ∧ v.val < 6)
instance (u v : Fin 19) : Decidable (IsKUV19 u v) := by unfold IsKUV19; infer_instance

noncomputable def head19 (x : Fin 16) : Fin 19 :=
  if x.val < 5 then ⟨x.val + 1, by omega⟩
  else if x.val < 10 then ⟨x.val + 2, by omega⟩
  else if x.val < 15 then ⟨x.val + 3, by omega⟩
  else (0 : Fin 19)

noncomputable def tail19 (x : Fin 16) : Fin 19 :=
  if x.val < 5 then ⟨x.val + 1, by omega⟩
  else if x.val < 10 then ⟨x.val + 2, by omega⟩
  else if x.val < 15 then ⟨x.val + 3, by omega⟩
  else (18 : Fin 19)

noncomputable def expand16 (x : Fin 16) : List (Fin 19) :=
  if x.val < 5 then [⟨x.val + 1, by omega⟩]
  else if x.val < 10 then [⟨x.val + 2, by omega⟩]
  else if x.val < 15 then [⟨x.val + 3, by omega⟩]
  else [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19), (18 : Fin 19)]

noncomputable def unemb19 (v : Fin 19) : Option (Fin 16) :=
  if _ : v.val = 0 then some (15 : Fin 16)
  else if _ : v.val = 6 ∨ v.val = 12 ∨ v.val = 18 then none
  else if _ : v.val < 6 then some ⟨v.val - 1, by omega⟩
  else if _ : v.val < 12 then some ⟨v.val - 2, by omega⟩
  else some ⟨v.val - 3, by have := v.isLt; omega⟩

theorem expand16_ne_nil (x : Fin 16) : expand16 x ≠ [] := by fin_cases x <;> decide
theorem expand16_nodup (x : Fin 16) : (expand16 x).Nodup := by fin_cases x <;> decide
theorem expand16_chain (x : Fin 16) : (expand16 x).IsChain Edge5 := by fin_cases x <;> decide
theorem expand16_head (x : Fin 16) : (expand16 x).head (expand16_ne_nil x) = head19 x := by fin_cases x <;> decide
theorem expand16_getLast (x : Fin 16) : (expand16 x).getLast (expand16_ne_nil x) = tail19 x := by fin_cases x <;> decide
theorem expand16_filterMap (x : Fin 16) : (expand16 x).filterMap unemb19 = [x] := by fin_cases x <;> decide
theorem unemb19_head19 (x : Fin 16) : unemb19 (head19 x) = some x := by fin_cases x <;> decide

theorem expand16_disjoint_mem {x y : Fin 16} {v : Fin 19}
    (hx : v ∈ expand16 x) (hy : v ∈ expand16 y) : x = y :=
  (show ∀ a b : Fin 16, ∀ u : Fin 19, u ∈ expand16 a → u ∈ expand16 b → a = b by decide) x y v hx hy

theorem exists_expand16 (v : Fin 19) : ∃ x : Fin 16, v ∈ expand16 x :=
  (show ∀ u : Fin 19, ∃ x : Fin 16, u ∈ expand16 x by decide) v

theorem unemb19_regular {v : Fin 19}
    (h0 : v ≠ 0) (h6 : v ≠ 6) (h12 : v ≠ 12) (h18 : v ≠ 18) :
    ∃ x : Fin 16, unemb19 v = some x ∧ expand16 x = [v] :=
  (show ∀ u : Fin 19, u ≠ 0 → u ≠ 6 → u ≠ 12 → u ≠ 18 →
    ∃ x : Fin 16, unemb19 u = some x ∧ expand16 x = [u] by decide) v h0 h6 h12 h18

noncomputable def adjB3 (u v : Fin 16) : Prop := Edge5 (tail19 u) (head19 v) ∧ ¬ IsKUV19 (tail19 u) (head19 v)
instance (u v : Fin 16) : Decidable (adjB3 u v) := by unfold adjB3; infer_instance

noncomputable def sig19 (v : Fin 19) : Fin 3 := if v.val < 6 then 0 else if 13 ≤ v.val then 1 else 2
noncomputable def endType19 (v : Fin 19) : EndType := if v.val < 6 then .U else if 13 ≤ v.val then .V else .dead
noncomputable def headSig16 (x : Fin 16) : Fin 3 := sig19 (head19 x)
noncomputable def tailSig16 (x : Fin 16) : Fin 3 := sig19 (tail19 x)
noncomputable def endTypeOfFin3 : Fin 3 → EndType | ⟨0, _⟩ => .U | ⟨1, _⟩ => .V | ⟨2, _⟩ => .dead
noncomputable def fin3OfEndType : EndType → Fin 3 | .U => 0 | .V => 1 | .dead => 2

theorem endType19_eq (v : Fin 19) : endType19 v = endTypeOfFin3 (sig19 v) := by
  unfold endType19 sig19; split_ifs <;> rfl

theorem endTypeOfFin3_eq_iff (a : Fin 3) (e : EndType) : endTypeOfFin3 a = e ↔ fin3OfEndType e = a := by
  fin_cases a <;> cases e <;> decide

theorem isKUV19_iff_bipartiteStep (a b : Fin 19) :
    IsKUV19 a b ↔ BipartiteStep (endType19 a) (endType19 b) :=
  (show ∀ u v : Fin 19, IsKUV19 u v ↔ BipartiteStep (endType19 u) (endType19 v) by decide) a b

theorem isKUV19_imp_edge5 {a b : Fin 19} (h : IsKUV19 a b) : Edge5 a b :=
  (show ∀ u v : Fin 19, IsKUV19 u v → Edge5 u v by decide) a b h

noncomputable def orderB3Fn : Fin 16 → Fin 16
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 11
  | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 7 | ⟨8, _⟩ => 12
  | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 8 | ⟨11, _⟩ => 13
  | ⟨12, _⟩ => 4 | ⟨13, _⟩ => 9 | ⟨14, _⟩ => 14
  | ⟨_, _⟩ => 15

noncomputable def orderB3Inv : Fin 16 → Fin 16
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 9 | ⟨4, _⟩ => 12
  | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 7 | ⟨8, _⟩ => 10 | ⟨9, _⟩ => 13
  | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 5 | ⟨12, _⟩ => 8 | ⟨13, _⟩ => 11 | ⟨14, _⟩ => 14
  | ⟨_, _⟩ => 15

noncomputable def orderB3 : Equiv.Perm (Fin 16) := ⟨orderB3Fn, orderB3Inv, by decide, by decide⟩

noncomputable def stepInfoB3 : ℕ → Fin 3 → Bool × Fin 3
  | 0 | 3 | 6 | 9 | 12 => infoU
  | 1 | 4 | 7 | 10 | 13 => infoC
  | _ => infoV

noncomputable def newHeadB3 : ℕ → Fin 3
  | 0 | 3 | 6 | 9 | 12 | 15 => 0
  | 1 | 4 | 7 | 10 | 13 => 2
  | _ => 1

noncomputable def newTailB3 : ℕ → Fin 3
  | 0 | 3 | 6 | 9 | 12 => 0
  | 1 | 4 | 7 | 10 | 13 => 2
  | _ => 1

noncomputable def schedB3 : DirSigSchedule adjB3 orderB3 (Fin 3) where
  headSig _ := headSig16; tailSig _ := tailSig16
  stepHead := stepInfoB3; stepTail := stepInfoB3
  newHead := newHeadB3; newTail := newTailB3
  adjHead_spec s hs u hu := by
    rw [mem_prefixSet] at hu
    exact (show ∀ (s u : Fin 16), (orderB3.symm u).val < s.val →
      ((stepInfoB3 s.val (headSig16 u)).1 = true ↔ adjB3 (orderB3 s) u) by decide) ⟨s, hs⟩ u hu
  adjTail_spec s hs u hu := by
    rw [mem_prefixSet] at hu
    exact (show ∀ (s u : Fin 16), (orderB3.symm u).val < s.val →
      ((stepInfoB3 s.val (tailSig16 u)).1 = true ↔ adjB3 u (orderB3 s)) by decide) ⟨s, hs⟩ u hu
  nextHead_spec s hs u _ := (show ∀ (s : Fin 16) (a : Fin 3), (stepInfoB3 s.val a).2 = a by decide) ⟨s, hs⟩ (headSig16 u)
  nextTail_spec s hs u _ := (show ∀ (s : Fin 16) (a : Fin 3), (stepInfoB3 s.val a).2 = a by decide) ⟨s, hs⟩ (tailSig16 u)
  newHead_spec s hs := (show ∀ (s : Fin 16), headSig16 (orderB3 s) = newHeadB3 s.val by decide) ⟨s, hs⟩
  newTail_spec s hs := (show ∀ (s : Fin 16), tailSig16 (orderB3 s) = newTailB3 s.val by decide) ⟨s, hs⟩

noncomputable def canConsumeB3 : ℕ → Bool
  | 2 | 5 | 8 | 11 | 14 | 15 => true
  | _ => false

noncomputable def keepB3 (s : ℕ) (M : Multiset (Fin 3 × Fin 3)) : Bool :=
  if s < 16 then
    decide (countHead (2 : Fin 3) M ≤ 1 + remFlagCount canConsumeB3 16 s ∧
      countTail (2 : Fin 3) M ≤ 1 + remFlagCount canConsumeB3 16 s)
  else
    decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)

noncomputable def termValidB3 (M : Multiset (Fin 3 × Fin 3)) : Prop :=
  countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M

theorem keepB3_of_canReach :
    ∀ s ≤ 16, ∀ M, AllSigsInImage schedB3 s M → CanReach schedB3 termValidB3 s M → keepB3 s M = true := by
  intro s hs M himg hreach; unfold keepB3
  split_ifs with hlt
  · have hdl := canReach_deadline_bound schedB3 termValidB3 (fun _ a => a = 2) canConsumeB3 1
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun k hk u hu hP hadj => by
        rw [mem_prefixSet] at hu
        exact (show ∀ (k u : Fin 16), (orderB3.symm u).val < k.val → headSig16 u = 2 →
          adjB3 (orderB3 k) u → canConsumeB3 k.val = true by decide) ⟨k, hk⟩ u hu hP hadj)
      (fun k hk u hu hP hadj => by
        rw [mem_prefixSet] at hu
        exact (show ∀ (k u : Fin 16), (orderB3.symm u).val < k.val → tailSig16 u = 2 →
          adjB3 u (orderB3 k) → canConsumeB3 k.val = true by decide) ⟨k, hk⟩ u hu hP hadj)
      (fun _ _ hv => ⟨hv.1, hv.2.1⟩) himg hreach
    exact decide_eq_true (by simpa [countHead, countTail, beq_iff_eq] using hdl)
  · have hseq : s = 16 := by omega
    subst hseq; simpa [termValidB3] using canReach_final_termValid schedB3 termValidB3 hreach

noncomputable def HasEdge19 (a b : Fin 19) (L : List (Fin 19)) : Prop :=
  ∃ (j : ℕ) (hj : j + 1 < L.length), L[j] = a ∧ L[j + 1] = b

noncomputable def H4Perm :=
  { p : Equiv.Perm (Fin 19) //
    (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
    (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
    (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
    (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)) }

noncomputable instance : Fintype H4Perm := by classical unfold H4Perm; infer_instance

noncomputable def H4List :=
  { L : List (Fin 19) //
    L.Nodup ∧ (∀ v : Fin 19, v ∈ L) ∧ L.IsChain Edge5 ∧
    HasEdge19 6 12 L ∧ HasEdge19 0 6 L ∧ HasEdge19 12 18 L }

theorem h4List_length (L : H4List) : L.val.length = 19 := by
  have hfin : L.val.toFinset = Finset.univ := by ext v; simp [L.property.2.1 v]
  have hc := List.toFinset_card_of_nodup L.property.1
  rw [hfin, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm

noncomputable def h4PermEquivList : H4Perm ≃ H4List where
  toFun p :=
    let L := List.ofFn p.val
    have hlen : L.length = 19 := List.length_ofFn
    have hhe : ∀ a b : Fin 19, (∃ j : Fin 18, p.val j.castSucc = a ∧ p.val j.succ = b) ↔ HasEdge19 a b L := fun a b =>
      ⟨fun ⟨j, h1, h2⟩ => ⟨j.val, by omega, by dsimp only [L]; rw [List.getElem_ofFn]; exact h1, by dsimp only [L]; rw [List.getElem_ofFn]; exact h2⟩,
       fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, by omega⟩, by dsimp only [L] at h1; rw [List.getElem_ofFn] at h1; exact h1, by dsimp only [L] at h2; rw [List.getElem_ofFn] at h2; exact h2⟩⟩
    ⟨L, List.nodup_ofFn.mpr p.val.injective, fun v => List.mem_ofFn.mpr (p.val.surjective v),
      by rw [List.isChain_ofFn]; intro i hi; exact (edge5_symm _ _).mpr (p.property.1 ⟨i + 1, by omega⟩ ⟨i, by omega⟩ rfl),
      (hhe 6 12).mp p.property.2.1, (hhe 0 6).mp p.property.2.2.1, (hhe 12 18).mp p.property.2.2.2⟩
  invFun L :=
    let hlen := h4List_length L
    let f : Fin 19 → Fin 19 := fun i => L.val[i.val]'(by omega)
    let p : Equiv.Perm (Fin 19) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff L.property.1).mp hij))
    have hhe : ∀ a b : Fin 19, (∃ j : Fin 18, p j.castSucc = a ∧ p j.succ = b) ↔ HasEdge19 a b L.val := fun a b =>
      ⟨fun ⟨j, h1, h2⟩ => ⟨j.val, by omega, h1, h2⟩, fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, by omega⟩, h1, h2⟩⟩
    ⟨p, fun i j hij => by
        have hch := List.isChain_iff_getElem.mp L.property.2.2.1 j.val (by omega)
        have hi : i.val = j.val + 1 := hij.symm
        simpa [p, f, hi, Edge5, abs_sub_comm] using hch,
      (hhe 6 12).mpr L.property.2.2.2.1, (hhe 0 6).mpr L.property.2.2.2.2.1,
      (hhe 12 18).mpr L.property.2.2.2.2.2⟩
  left_inv p := by
    apply Subtype.ext; apply Equiv.ext; intro i; dsimp only
    simp only [Equiv.ofBijective_apply]; rw [List.getElem_ofFn]
  right_inv L := by
    apply Subtype.ext
    dsimp only
    apply List.ext_getElem (by simp [h4List_length L])
    intro i _ _
    rw [List.getElem_ofFn]; simp only [Equiv.ofBijective_apply]

noncomputable instance : Fintype H4List := Fintype.ofEquiv H4Perm h4PermEquivList

noncomputable def Edge16 (a b : Fin 16) : Prop := Edge5 (tail19 a) (head19 b)
instance (a b : Fin 16) : Decidable (Edge16 a b) := by unfold Edge16; infer_instance

noncomputable def H4List16 :=
  { L : List (Fin 16) // L.Nodup ∧ (∀ v : Fin 16, v ∈ L) ∧ L.IsChain Edge16 }

theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem flatMap_expand16_filterMap (q : List (Fin 16)) :
    (q.flatMap expand16).filterMap unemb19 = q := by
  induction q with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filterMap_append, expand16_filterMap, ih]; rfl

theorem flatMap_expand16_nodup {q : List (Fin 16)} (hq : q.Nodup) :
    (q.flatMap expand16).Nodup := by
  rw [flatMap_eq_flatten_map, List.nodup_flatten]
  refine ⟨fun l hl => by rcases List.mem_map.mp hl with ⟨x, _, rfl⟩; exact expand16_nodup x, ?_⟩
  rw [List.pairwise_map]
  exact hq.imp fun hne u hu hv => hne (expand16_disjoint_mem hu hv)

theorem nodup_of_flatMap_expand16 {q : List (Fin 16)} (h : (q.flatMap expand16).Nodup) :
    q.Nodup := by
  induction q with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, ih h.2.1⟩
    have hx_mem : head19 x ∈ expand16 x := by
      rw [← expand16_head x]; exact List.head_mem (expand16_ne_nil x)
    have hx_xs : head19 x ∈ xs.flatMap expand16 :=
      List.mem_flatMap.mpr ⟨x, hx, hx_mem⟩
    exact h.2.2 (head19 x) hx_mem (head19 x) hx_xs rfl

theorem flatMap_expand16_isChain_iff (q : List (Fin 16)) :
    (q.flatMap expand16).IsChain Edge5 ↔ q.IsChain Edge16 := by
  induction q with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp [expand16_chain]
    | cons y ys =>
      rw [List.isChain_cons_cons, List.flatMap_cons, List.flatMap_cons]
      have hne_x : expand16 x ≠ [] := expand16_ne_nil x
      have hne_y : expand16 y ≠ [] := expand16_ne_nil y
      have hne_rest : (expand16 y ++ ys.flatMap expand16) ≠ [] := List.append_ne_nil_of_left_ne_nil hne_y _
      constructor
      · intro hch
        have hsp := List.isChain_append.mp hch
        have hr := ih.mp hsp.2.1
        have hhd : (expand16 y ++ ys.flatMap expand16).head hne_rest = head19 y := by
          rw [List.head_append_of_ne_nil hne_y, expand16_head]
        have hrel := hsp.2.2 _ (List.getLast?_eq_some_getLast hne_x) _ (List.head?_eq_some_head hne_rest)
        rw [expand16_getLast, hhd] at hrel
        exact ⟨hrel, hr⟩
      · rintro ⟨hxy, htail⟩
        rw [List.isChain_append]
        refine ⟨expand16_chain x, ih.mpr htail, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast hne_x, Option.mem_some] at ha
        rw [List.head?_eq_some_head hne_rest, Option.mem_some] at hb
        have hhd : (expand16 y ++ ys.flatMap expand16).head hne_rest = head19 y := by
          rw [List.head_append_of_ne_nil hne_y, expand16_head]
        rw [← ha, ← hb, expand16_getLast, hhd]; exact hxy

theorem hasEdge19_of_mem_flatten {a b : Fin 19} {parts : List (List (Fin 19))}
    {p : List (Fin 19)} (hp : p ∈ parts) (h : HasEdge19 a b p) : HasEdge19 a b parts.flatten := by
  induction parts with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hqs
    · rcases h with ⟨j, hj, h1, h2⟩
      exact ⟨j, by simp only [List.flatten_cons, List.length_append]; omega,
        by simp only [List.flatten_cons]; rw [List.getElem_append_left (by omega)]; exact h1,
        by simp only [List.flatten_cons]; rw [List.getElem_append_left hj]; exact h2⟩
    · rcases ih hqs with ⟨j, hj, h1, h2⟩
      exact ⟨q.length + j, by simp only [List.flatten_cons, List.length_append]; omega,
        by simp only [List.flatten_cons]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa using h1,
        by simp only [List.flatten_cons]; rw [List.getElem_append_right (by omega)]; simpa [show q.length + j + 1 - q.length = j + 1 by omega] using h2⟩

theorem h4List_contract_roundtrip (L : H4List) :
    (L.val.filterMap unemb19).flatMap expand16 = L.val := by
  rcases L.property.2.2.2.2.1 with ⟨j0, hj0, h0, h6a⟩
  rcases L.property.2.2.2.1 with ⟨j1, hj1, h6b, h12a⟩
  rcases L.property.2.2.2.2.2 with ⟨j2, hj2, h12b, h18⟩
  have hj01 : j0 + 1 = j1 := (List.Nodup.getElem_inj_iff L.property.1).mp (h6a.trans h6b.symm)
  have hj12 : j1 + 1 = j2 := (List.Nodup.getElem_inj_iff L.property.1).mp (h12a.trans h12b.symm)
  have hj02 : j0 + 2 = j1 + 1 := by omega
  have hj03 : j0 + 3 = j2 + 1 := by omega
  have h12a' : L.val[j0 + 2]'(by omega) = 12 := by simp only [hj02]; exact h12a
  have h18' : L.val[j0 + 3]'(by omega) = 18 := by simp only [hj03]; exact h18
  let A := L.val.take j0
  let B := L.val.drop (j0 + 4)
  have hsplit : L.val = A ++ [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19), (18 : Fin 19)] ++ B := by
    have ht : L.val = A ++ L.val.drop j0 := (List.take_append_drop j0 L.val).symm
    have hd0 : L.val.drop j0 = 0 :: L.val.drop (j0 + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), h0]
    have hd1 : L.val.drop (j0 + 1) = 6 :: L.val.drop (j0 + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), h6a]
    have hd2 : L.val.drop (j0 + 2) = 12 :: L.val.drop (j0 + 3) := by
      rw [List.drop_eq_getElem_cons (by omega), h12a']
    have hd3 : L.val.drop (j0 + 3) = 18 :: B := by
      rw [List.drop_eq_getElem_cons (by omega), h18']
    rw [ht, hd0, hd1, hd2, hd3]; simp [B]
  have hnd : (A ++ [0, 6, 12, 18] ++ B).Nodup := hsplit ▸ L.property.1
  have hA_no : ∀ v ∈ A, v ≠ 0 ∧ v ≠ 6 ∧ v ≠ 12 ∧ v ≠ 18 := fun v hv => by
    have hd := (List.nodup_append.mp (by simpa [List.append_assoc] using hnd)).2.2
    refine ⟨fun h => hd v hv 0 (by simp) h, fun h => hd v hv 6 (by simp) h,
      fun h => hd v hv 12 (by simp) h, fun h => hd v hv 18 (by simp) h⟩
  have hB_no : ∀ v ∈ B, v ≠ 0 ∧ v ≠ 6 ∧ v ≠ 12 ∧ v ≠ 18 := fun v hv => by
    have hd := (List.nodup_append.mp hnd).2.2
    refine ⟨fun h => hd 0 (by simp) v hv h.symm, fun h => hd 6 (by simp) v hv h.symm,
      fun h => hd 12 (by simp) v hv h.symm, fun h => hd 18 (by simp) v hv h.symm⟩
  have hreg_flat : ∀ (l : List (Fin 19)), (∀ v ∈ l, v ≠ 0 ∧ v ≠ 6 ∧ v ≠ 12 ∧ v ≠ 18) →
      (l.filterMap unemb19).flatMap expand16 = l := fun l hl => by
    induction l with
    | nil => rfl
    | cons v vs ih =>
      rcases hl v List.mem_cons_self with ⟨h0', h6', h12', h18'⟩
      rcases unemb19_regular h0' h6' h12' h18' with ⟨x, hux, hex⟩
      rw [List.filterMap_cons, hux]; dsimp only
      rw [List.flatMap_cons, hex, ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))]; rfl
  have hmid : ([0, 6, 12, 18] : List (Fin 19)).filterMap unemb19 = [15] := by decide
  have hmid2 : ([15] : List (Fin 16)).flatMap expand16 = [0, 6, 12, 18] := by decide
  conv_lhs => rw [hsplit]
  rw [List.filterMap_append, List.filterMap_append, hmid, List.flatMap_append, List.flatMap_append,
      hreg_flat A hA_no, hmid2, hreg_flat B hB_no, ← hsplit]

noncomputable def h4ListEquivList16 : H4List ≃ H4List16 where
  toFun L :=
    let q := L.val.filterMap unemb19
    have hq_eq : q.flatMap expand16 = L.val := h4List_contract_roundtrip L
    ⟨q, nodup_of_flatMap_expand16 (hq_eq.symm ▸ L.property.1),
      fun x => List.mem_filterMap.mpr ⟨head19 x, L.property.2.1 _, unemb19_head19 x⟩,
      (flatMap_expand16_isChain_iff q).mp (hq_eq.symm ▸ L.property.2.2.1)⟩
  invFun q :=
    let L := q.val.flatMap expand16
    ⟨L, flatMap_expand16_nodup q.property.1,
      fun v => let ⟨x, hx⟩ := exists_expand16 v; List.mem_flatMap.mpr ⟨x, q.property.2.1 x, hx⟩,
      (flatMap_expand16_isChain_iff q.val).mpr q.property.2.2,
      by dsimp only [L]; rw [flatMap_eq_flatten_map]; exact hasEdge19_of_mem_flatten (List.mem_map.mpr ⟨15, q.property.2.1 15, rfl⟩) ⟨1, by decide, by decide, by decide⟩,
      by dsimp only [L]; rw [flatMap_eq_flatten_map]; exact hasEdge19_of_mem_flatten (List.mem_map.mpr ⟨15, q.property.2.1 15, rfl⟩) ⟨0, by decide, by decide, by decide⟩,
      by dsimp only [L]; rw [flatMap_eq_flatten_map]; exact hasEdge19_of_mem_flatten (List.mem_map.mpr ⟨15, q.property.2.1 15, rfl⟩) ⟨2, by decide, by decide, by decide⟩⟩
  left_inv L := Subtype.ext (h4List_contract_roundtrip L)
  right_inv q := Subtype.ext (flatMap_expand16_filterMap q.val)

noncomputable instance : Fintype H4List16 := Fintype.ofEquiv H4List h4ListEquivList16

noncomputable def cutB3 (u v : Fin 16) : Bool := decide (IsKUV19 (tail19 u) (head19 v))

noncomputable def ValidB3Forest :=
  { F : LinearForest adjB3 Finset.univ //
    termValidB3 (F.paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail))) }

noncomputable instance : Fintype ValidB3Forest := by classical unfold ValidB3Forest; infer_instance

noncomputable def headB3 (F : ValidB3Forest) (p : F.val.paths) : EndType := endType19 (head19 p.val.head)
noncomputable def tailB3 (F : ValidB3Forest) (p : F.val.paths) : EndType := endType19 (tail19 p.val.tail)

theorem adjB3_c5_either {a b : Fin 16} (h : adjB3 a b) :
    (5 ≤ a.val ∧ a.val < 10) ∨ (5 ≤ b.val ∧ b.val < 10) :=
  (show ∀ u v : Fin 16, adjB3 u v → (5 ≤ u.val ∧ u.val < 10) ∨ (5 ≤ v.val ∧ v.val < 10) by decide) a b h

theorem no_single_chain_adjB3 {p : List (Fin 16)}
    (hnd : p.Nodup) (hcov : ∀ v : Fin 16, v ∈ p) (hch : p.IsChain adjB3) : False := by
  have hfin : p.toFinset = Finset.univ := by ext v; simp [hcov v]
  have hlen : p.length = 16 := by
    have hc := List.toFinset_card_of_nodup hnd; rw [hfin, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm
  let isC5 : Fin 16 → Bool := fun x => decide (5 ≤ x.val ∧ x.val < 10)
  let nonC5 := (Finset.univ : Finset (Fin 16)).filter (fun i => !isC5 (p[i.val]'(by omega)))
  let c5Idx := (Finset.univ : Finset (Fin 16)).filter (fun i => isC5 (p[i.val]'(by omega)))
  have hbij : ∀ (P : Fin 16 → Bool),
      ((Finset.univ : Finset (Fin 16)).filter (fun i => P (p[i.val]'(by omega)))).card =
      ((Finset.univ : Finset (Fin 16)).filter (fun x => P x)).card := fun P => by
    refine Finset.card_bij (fun i _ => p[i.val]'(by omega)) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i _ j _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases List.getElem_of_mem (hcov x) with ⟨i, hi, heq⟩
      exact ⟨⟨i, by omega⟩, by simp [heq, hx], heq⟩
  have hcard_non : nonC5.card = 11 := by
    rw [hbij (fun x => !isC5 x)]; decide
  have hcard_c5 : c5Idx.card = 5 := by
    rw [hbij isC5]; decide
  let sub := nonC5.filter (fun i : Fin 16 => i.val < 15)
  have hsub_ge : 10 ≤ sub.card := by
    have hun : nonC5 ⊆ insert (15 : Fin 16) sub := fun i hi => by
      by_cases h15 : i.val < 15
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, h15⟩)
      · have : i = 15 := Fin.ext (by have := i.isLt; omega); subst this; exact Finset.mem_insert_self _ _
    have hle := Finset.card_le_card hun
    have hle2 := Finset.card_insert_le (15 : Fin 16) sub
    omega
  have hmap_le : sub.card ≤ c5Idx.card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin 16 => ⟨(i.val + 1) % 16, Nat.mod_lt _ (by decide)⟩) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, sub, Finset.mem_filter, nonC5, Finset.mem_univ, true_and, Bool.not_eq_true'] at hi
      simp only [Finset.mem_coe, c5Idx, Finset.mem_filter, Finset.mem_univ, true_and, isC5, decide_eq_true_eq]
      have hi15 : i.val < 15 := hi.2
      have hmod : (i.val + 1) % 16 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      have hadj := List.isChain_iff_getElem.mp hch i.val (by omega)
      rcases adjB3_c5_either hadj with h1 | h2
      · exfalso; have hf : isC5 (p[i.val]'(by omega)) = true := by simp [isC5, h1]
        rw [hi.1] at hf; cases hf
      · exact h2
    · intro i hi j hj heq
      simp only [Finset.mem_coe, sub, Finset.mem_filter, nonC5, Finset.mem_univ, true_and] at hi hj
      have hi15 : i.val < 15 := hi.2
      have hj15 : j.val < 15 := hj.2
      have hv := congrArg Fin.val heq
      simp only [Nat.mod_eq_of_lt (show i.val + 1 < 16 by omega),
        Nat.mod_eq_of_lt (show j.val + 1 < 16 by omega)] at hv
      exact Fin.ext (by omega)
  omega

noncomputable def liftB3Path (p : List (Fin 16)) (hne : p ≠ []) (hnd : p.Nodup)
    (hint : p.IsChain (fun a b => Edge16 a b ∧ cutB3 a b = false)) : DirPath adjB3 where
  verts := p
  ne_nil := hne
  nodup := hnd
  chain := List.isChain_iff_getElem.mpr fun i hi => by
    have hch := List.isChain_iff_getElem.mp hint i hi
    exact ⟨hch.1, fun hk => by have h1 := (by simp [cutB3, hk] : cutB3 _ _ = true).symm.trans hch.2; cases h1⟩

noncomputable def h4CutForest (L : H4List16) :
    { F : ValidB3Forest // ∀ p : DirPath adjB3, p ∈ F.val.paths ↔ p.verts ∈ cutList cutB3 L.val } := by
  classical
  let parts := cutList cutB3 L.val
  have hflat := cutList_flatten cutB3 L.val
  have hne := cutList_mem_ne_nil cutB3 L.val
  have hnd_all := List.nodup_flatten.mp (hflat ▸ L.property.1)
  have hint := cutList_isChain_internal cutB3 L.property.2.2
  have hbnd := cutList_isChain_boundary cutB3 L.val
  have hdisj : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → List.Disjoint p q := fun p hp q hq hne_pq => by
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩; rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact List.pairwise_iff_getElem.mp hnd_all.2 i j hi hj hlt
    · subst heq; exact absurd rfl hne_pq
    · exact (List.pairwise_iff_getElem.mp hnd_all.2 j i hj hi hgt).symm
  let Fraw : LinearForest adjB3 Finset.univ :=
    { paths := (parts.attach.map (fun x => liftB3Path x.val (hne x.val x.property) (hnd_all.1 x.val x.property) (hint x.val x.property))).toFinset
      pairwise_disjoint := fun p1 hp1 p2 hp2 hne12 x hx1 hx2 => by
        simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and] at hp1 hp2
        rcases hp1 with ⟨⟨q1, hq1⟩, rfl⟩; rcases hp2 with ⟨⟨q2, hq2⟩, rfl⟩
        have hqn : q1 ≠ q2 := fun heq => hne12 (DirPath.ext (by simp [liftB3Path, heq]))
        exact hdisj q1 hq1 q2 hq2 hqn hx1 hx2
      subset_verts := fun _ _ _ _ => Finset.mem_univ _
      cover := fun v _ => by
        rcases List.mem_flatten.mp (hflat ▸ L.property.2.1 v) with ⟨q, hq, hvq⟩
        exact ⟨liftB3Path q (hne q hq) (hnd_all.1 q hq) (hint q hq),
          by simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and]; exact ⟨⟨q, hq⟩, rfl⟩, hvq⟩ }
  have hFraw_iff : ∀ p : DirPath adjB3, p ∈ Fraw.paths ↔ p.verts ∈ parts := fun p => by
    simp only [Fraw, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
    exact ⟨fun ⟨⟨q, hq⟩, hpeq⟩ => by subst hpeq; exact hq,
      fun hm => ⟨⟨p.verts, hm⟩, by apply DirPath.ext; rfl⟩⟩
  have hstep_bip : ∀ i (hi : i + 1 < parts.length),
      ∃ (h1 : parts[i]'(by omega) ≠ []) (h2 : parts[i + 1]'hi ≠ []),
        IsKUV19 (tail19 ((parts[i]'(by omega)).getLast h1)) (head19 ((parts[i + 1]'hi).head h2)) := fun i hi => by
    rcases List.isChain_iff_getElem.mp hbnd i hi with ⟨h1, h2, hcut⟩
    exact ⟨h1, h2, by simpa [cutB3] using hcut⟩
  have hhd_nd : ∀ i (hi : i < parts.length), 0 < i → ∀ p : DirPath adjB3, p.verts = parts[i] → headSig16 p.head ≠ 2 := by
    intro i hi hpos p hp_eq; rcases hstep_bip (i - 1) (by omega) with ⟨_, h2, hk⟩
    have hidx : i - 1 + 1 = i := by omega
    have hhd_eq : (parts[i - 1 + 1]'(by omega)).head h2 = p.head := by
      have hm : p.verts.head p.ne_nil = p.head := rfl
      simpa [hidx, ← hp_eq] using hm
    rw [hhd_eq] at hk; unfold IsKUV19 at hk; unfold headSig16 sig19
    rcases hk with ⟨_, hR⟩ | ⟨_, hR⟩ <;> split_ifs <;> omega
  have htl_nd : ∀ i (hi : i + 1 < parts.length), ∀ p : DirPath adjB3, p.verts = parts[i]'(by omega) → tailSig16 p.tail ≠ 2 := by
    intro i hi p hp_eq; rcases hstep_bip i hi with ⟨h1, _, hk⟩
    have htl_eq : (parts[i]'(by omega)).getLast h1 = p.tail := by
      have hm : p.verts.getLast p.ne_nil = p.tail := rfl
      simpa [← hp_eq] using hm
    rw [htl_eq] at hk; unfold IsKUV19 at hk; unfold tailSig16 sig19
    rcases hk with ⟨hL, _⟩ | ⟨hL, _⟩ <;> split_ifs <;> omega
  have hlen2 : 2 ≤ parts.length := by
    by_contra hlt
    have hne0 : parts ≠ [] := fun h => by
      have hflat' : parts.flatten = L.val := hflat
      rw [h, List.flatten_nil] at hflat'
      have := L.property.2.1 0; simp [← hflat'] at this
    have hlen1 : parts.length = 1 := by have := List.length_pos_of_ne_nil hne0; omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨p0, hp0⟩
    have hp0_mem : p0 ∈ parts := by rw [hp0]; simp
    have hp0_eq : p0 = L.val := by
      have hflat' : parts.flatten = L.val := hflat
      rw [← hflat', hp0, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hch : p0.IsChain adjB3 := List.isChain_iff_getElem.mpr fun i hi => by
      have h1 := List.isChain_iff_getElem.mp (hint p0 hp0_mem) i hi
      exact ⟨h1.1, fun hk => by have h2 := (by simp [cutB3, hk] : cutB3 _ _ = true).symm.trans h1.2; cases h2⟩
    exact no_single_chain_adjB3 (hp0_eq ▸ L.property.1) (hp0_eq ▸ L.property.2.1) hch
  have hF_tv : termValidB3 (Fraw.paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail))) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold countHead countPredHead; rw [Multiset.filter_map, Multiset.card_map]
      change (Fraw.paths.filter (fun p => headSig16 p.head = 2)).card ≤ 1; rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2; simp only [Finset.mem_filter] at hp1 hp2
      rcases List.getElem_of_mem ((hFraw_iff p1).mp hp1.1) with ⟨i1, hi1, he1⟩
      rcases List.getElem_of_mem ((hFraw_iff p2).mp hp2.1) with ⟨i2, hi2, he2⟩
      have hi10 : i1 = 0 := by by_contra h; exact hhd_nd i1 hi1 (Nat.pos_of_ne_zero h) p1 he1.symm hp1.2
      have hi20 : i2 = 0 := by by_contra h; exact hhd_nd i2 hi2 (Nat.pos_of_ne_zero h) p2 he2.symm hp2.2
      subst hi10; subst hi20; exact DirPath.ext (he1.symm.trans he2)
    · unfold countTail countPredTail; rw [Multiset.filter_map, Multiset.card_map]
      change (Fraw.paths.filter (fun p => tailSig16 p.tail = 2)).card ≤ 1; rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2; simp only [Finset.mem_filter] at hp1 hp2
      rcases List.getElem_of_mem ((hFraw_iff p1).mp hp1.1) with ⟨i1, hi1, he1⟩
      rcases List.getElem_of_mem ((hFraw_iff p2).mp hp2.1) with ⟨i2, hi2, he2⟩
      have hi1l : i1 + 1 = parts.length := by by_contra h; exact htl_nd i1 (by omega) p1 he1.symm hp1.2
      have hi2l : i2 + 1 = parts.length := by by_contra h; exact htl_nd i2 (by omega) p2 he2.symm hp2.2
      have : i1 = i2 := by omega
      subst this
      exact DirPath.ext (he1.symm.trans he2)
    · intro hmem; rw [Multiset.mem_map] at hmem; rcases hmem with ⟨p, hp, hpeq⟩
      rcases Prod.mk.inj hpeq with ⟨hph, hpt⟩
      rcases List.getElem_of_mem ((hFraw_iff p).mp hp) with ⟨i, hi, hei⟩
      by_cases hi0 : 0 < i
      · exact hhd_nd i hi hi0 p hei.symm hph
      · exact htl_nd i (by omega) p hei.symm hpt
  exact ⟨⟨Fraw, hF_tv⟩, hFraw_iff⟩

noncomputable def h4ToSigmaSpec (L : H4List16) :
    { x : Σ F : ValidB3Forest, GluingList (headB3 F) (tailB3 F) //
      x.2.val.map (fun p => p.val.verts) = cutList cutB3 L.val ∧
      ∀ p : DirPath adjB3, p ∈ x.1.val.paths ↔ p.verts ∈ cutList cutB3 L.val } := by
  classical
  let Fspec := h4CutForest L
  let F : ValidB3Forest := Fspec.val
  have hF_iff : ∀ p : DirPath adjB3, p ∈ F.val.paths ↔ p.verts ∈ cutList cutB3 L.val := Fspec.property
  let parts := cutList cutB3 L.val
  have hflat := cutList_flatten cutB3 L.val
  have hne := cutList_mem_ne_nil cutB3 L.val
  have hnd_all := List.nodup_flatten.mp (hflat ▸ L.property.1)
  have hint := cutList_isChain_internal cutB3 L.property.2.2
  have hbnd := cutList_isChain_boundary cutB3 L.val
  let glList : List F.val.paths := parts.attach.map fun x =>
    ⟨liftB3Path x.val (hne x.val x.property) (hnd_all.1 x.val x.property) (hint x.val x.property),
     (hF_iff _).mpr x.property⟩
  have hgl_map : glList.map (fun p => p.val.verts) = parts := by
    simp only [glList, List.map_map]; exact (List.attach_map_val (l := parts) (f := id)).trans (List.map_id parts)
  have hgl_nd : glList.Nodup := List.Nodup.of_map (fun p : F.val.paths => p.val.verts) (by
    rw [hgl_map]
    exact hnd_all.2.imp_of_mem (fun {p q} hp _ hd heq => by
      subst heq; rcases List.exists_mem_of_ne_nil p (hne p hp) with ⟨x, hx⟩; exact hd hx hx))
  have hgl_cov : ∀ p : F.val.paths, p ∈ glList := fun p => by
    have hm : p.val.verts ∈ parts := (hF_iff p.val).mp p.property
    rw [← hgl_map, List.mem_map] at hm; rcases hm with ⟨p', hp', heq⟩
    have : p' = p := Subtype.ext (DirPath.ext heq); exact this ▸ hp'
  have hgl_ch : glList.IsChain (fun a b => BipartiteStep (tailB3 F a) (headB3 F b)) :=
    List.isChain_iff_getElem.mpr fun i hi => by
      have hlen : glList.length = parts.length := by simpa using congrArg List.length hgl_map
      have hi' : i + 1 < (cutList cutB3 L.val).length := show i + 1 < parts.length by omega
      rcases List.isChain_iff_getElem.mp hbnd i hi' with ⟨h1, h2, hcut⟩
      have hk : IsKUV19 (tail19 ((parts[i]'(by omega)).getLast h1)) (head19 ((parts[i + 1]'(by omega)).head h2)) := by
        simpa [cutB3] using hcut
      have hgi : (glList[i]'(by omega)).val.verts = parts[i]'(by omega) := by simp [glList, liftB3Path]
      have hgi1 : (glList[i + 1]'hi).val.verts = parts[i + 1]'(by omega) := by simp [glList, liftB3Path]
      have htl : (parts[i]'(by omega)).getLast h1 = (glList[i]'(by omega)).val.tail := by
        have hm : (glList[i]'(by omega)).val.verts.getLast (glList[i]'(by omega)).val.ne_nil = (glList[i]'(by omega)).val.tail := rfl
        simpa [← hgi] using hm
      have hhd : (parts[i + 1]'(by omega)).head h2 = (glList[i + 1]'hi).val.head := by
        have hm : (glList[i + 1]'hi).val.verts.head (glList[i + 1]'hi).val.ne_nil = (glList[i + 1]'hi).val.head := rfl
        simpa [← hgi1] using hm
      rw [htl, hhd] at hk; exact (isKUV19_iff_bipartiteStep _ _).mp hk
  exact ⟨⟨F, ⟨glList, hgl_nd, hgl_cov, hgl_ch⟩⟩, hgl_map, hF_iff⟩

noncomputable def h4ToSigma (L : H4List16) : Σ F : ValidB3Forest, GluingList (headB3 F) (tailB3 F) :=
  (h4ToSigmaSpec L).val

noncomputable def h4OfSigma : (Σ F : ValidB3Forest, GluingList (headB3 F) (tailB3 F)) → H4List16
  | ⟨F, g⟩ =>
    let parts := g.val.map (fun p => p.val.verts)
    have hflat_nd : parts.flatten.Nodup := List.nodup_flatten.mpr
      ⟨fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact p.val.nodup,
       List.pairwise_iff_getElem.mpr fun i j hi hj hlt => by
         have hnep : (g.val[i]'(by simpa [parts] using hi)).val ≠ (g.val[j]'(by simpa [parts] using hj)).val := fun h => by
           have := (List.Nodup.getElem_inj_iff g.property.1).mp (Subtype.ext h); omega
         simp only [parts, List.getElem_map]
         exact F.val.pairwise_disjoint _ (g.val[i]'(by simpa [parts] using hi)).property _ (g.val[j]'(by simpa [parts] using hj)).property hnep⟩
    have hflat_cov : ∀ v : Fin 16, v ∈ parts.flatten := fun v => by
      rcases F.val.cover v (Finset.mem_univ _) with ⟨p, hp, hvp⟩
      exact List.mem_flatten.mpr ⟨p.verts, List.mem_map.mpr ⟨⟨p, hp⟩, g.property.2.1 _, rfl⟩, hvp⟩
    have hflat_ch : parts.flatten.IsChain Edge16 := flatten_isChain parts
      (fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact p.val.ne_nil)
      (fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact List.isChain_iff_getElem.mpr fun i hi =>
        (List.isChain_iff_getElem.mp p.val.chain i hi).1)
      (List.isChain_iff_getElem.mpr fun i hi => by
        simp only [parts, List.length_map] at hi; simp only [parts, List.getElem_map]
        have hbip := List.isChain_iff_getElem.mp g.property.2.2 i hi
        have hk := (isKUV19_iff_bipartiteStep _ _).mpr hbip
        exact ⟨(g.val[i]'(by omega)).val.ne_nil, (g.val[i + 1]'hi).val.ne_nil, by
          have htl : (g.val[i]'(by omega)).val.verts.getLast (g.val[i]'(by omega)).val.ne_nil = (g.val[i]'(by omega)).val.tail := rfl
          have hhd : (g.val[i + 1]'hi).val.verts.head (g.val[i + 1]'hi).val.ne_nil = (g.val[i + 1]'hi).val.head := rfl
          rw [htl, hhd]; exact isKUV19_imp_edge5 hk⟩)
    ⟨parts.flatten, hflat_nd, hflat_cov, hflat_ch⟩

theorem h4_left_inv (L : H4List16) : h4OfSigma (h4ToSigma L) = L := by
  apply Subtype.ext; unfold h4ToSigma
  change ((h4ToSigmaSpec L).val.2.val.map (fun p => p.val.verts)).flatten = L.val
  rw [(h4ToSigmaSpec L).property.1, cutList_flatten]

theorem h4_right_inv (x : Σ F : ValidB3Forest, GluingList (headB3 F) (tailB3 F)) :
    h4ToSigma (h4OfSigma x) = x := by
  rcases x with ⟨F, g⟩
  let parts := g.val.map (fun p => p.val.verts)
  have hval : (h4OfSigma ⟨F, g⟩).val = parts.flatten := rfl
  have hcut : cutList cutB3 (h4OfSigma ⟨F, g⟩).val = parts := by
    rw [hval]
    refine cutList_flatten_eq cutB3 parts
      (fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact p.val.ne_nil)
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
        exact List.isChain_iff_getElem.mpr fun i hi => by
          simp only [cutB3, decide_eq_false_iff_not]
          exact (List.isChain_iff_getElem.mp p.val.chain i hi).2)
      (List.isChain_iff_getElem.mpr fun i hi => by
        simp only [parts, List.length_map] at hi; simp only [parts, List.getElem_map]
        have hb := List.isChain_iff_getElem.mp g.property.2.2 i hi
        refine ⟨(g.val[i]'(by omega)).val.ne_nil, (g.val[i + 1]'hi).val.ne_nil, ?_⟩
        have htl : (g.val[i]'(by omega)).val.verts.getLast (g.val[i]'(by omega)).val.ne_nil = (g.val[i]'(by omega)).val.tail := rfl
        have hhd : (g.val[i + 1]'hi).val.verts.head (g.val[i + 1]'hi).val.ne_nil = (g.val[i + 1]'hi).val.head := rfl
        rw [htl, hhd]; simp only [cutB3, decide_eq_true_eq]; exact (isKUV19_iff_bipartiteStep _ _).mpr hb)
  have hF_eq : (h4ToSigma (h4OfSigma ⟨F, g⟩)).1 = F := by
    apply Subtype.ext; apply LinearForest.ext; ext p
    unfold h4ToSigma
    rw [(h4ToSigmaSpec (h4OfSigma ⟨F, g⟩)).property.2 p, hcut]
    simp only [parts, List.mem_map]
    exact ⟨fun ⟨pb, _, hpeq⟩ => by have : p = pb.val := DirPath.ext hpeq.symm; exact this ▸ pb.property,
      fun hp => ⟨⟨p, hp⟩, g.property.2.1 _, rfl⟩⟩
  have hcast : ∀ (F1 F2 : ValidB3Forest) (hF : F1 = F2) (g1 : GluingList (headB3 F1) (tailB3 F1))
      (g2 : GluingList (headB3 F2) (tailB3 F2)),
      g1.val.map (fun p => p.val.verts) = g2.val.map (fun p => p.val.verts) → HEq g1 g2 := fun F1 F2 hF => by
    subst hF; intro g1 g2 hm
    exact heq_of_eq (Subtype.ext (List.map_injective_iff.mpr (fun a b h => Subtype.ext (DirPath.ext h)) hm))
  exact Sigma.ext hF_eq (hcast _ F hF_eq (h4ToSigma (h4OfSigma ⟨F, g⟩)).2 g
    ((h4ToSigmaSpec (h4OfSigma ⟨F, g⟩)).property.1.trans hcut))

noncomputable def h4List16EquivSigma : H4List16 ≃ Σ F : ValidB3Forest, GluingList (headB3 F) (tailB3 F) :=
  ⟨h4ToSigma, h4OfSigma, h4_left_inv, h4_right_inv⟩

theorem countHead2_eq_sum (M : Multiset (Fin 3 × Fin 3)) :
    countHead (2 : Fin 3) M = M.count (2, 0) + M.count (2, 1) + M.count (2, 2) := by
  induction M using Multiset.induction_on with
  | empty => simp [countHead, countPredHead]
  | cons a s ih =>
    unfold countHead countPredHead at ih ⊢
    rw [Multiset.filter_cons]
    rcases a with ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> simp [Multiset.count_cons, ih] <;> omega

theorem countTail2_eq_sum (M : Multiset (Fin 3 × Fin 3)) :
    countTail (2 : Fin 3) M = M.count (0, 2) + M.count (1, 2) + M.count (2, 2) := by
  induction M using Multiset.induction_on with
  | empty => simp [countTail, countPredTail]
  | cons a s ih =>
    unfold countTail countPredTail at ih ⊢
    rw [Multiset.filter_cons]
    rcases a with ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> simp [Multiset.count_cons, ih] <;> omega

theorem sigOf_headB3_tailB3 (F : ValidB3Forest) :
    sigOf (headB3 F) (tailB3 F) = multisetToState8 0 (F.val.paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail))) := by
  have hcp : ∀ h t : EndType,
      countPair (headB3 F) (tailB3 F) h t =
        (F.val.paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail))).count (fin3OfEndType h, fin3OfEndType t) := by
    intro h t; unfold countPair
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter (fun p : F.val.paths => headB3 F p = h ∧ tailB3 F p = t)).card =
      (F.val.paths.filter (fun p => (fin3OfEndType h, fin3OfEndType t) = (headSig16 p.head, tailSig16 p.tail))).card
    refine Finset.card_bij (fun p _ => p.val) ?_ (fun _ _ _ _ heq => Subtype.ext heq) ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, headB3, tailB3, endType19_eq] at hp ⊢
      exact ⟨p.property, Prod.ext ((endTypeOfFin3_eq_iff _ _).mp hp.1) ((endTypeOfFin3_eq_iff _ _).mp hp.2)⟩
    · intro p hp; simp only [Finset.mem_filter] at hp
      refine ⟨⟨p, hp.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, headB3, tailB3, endType19_eq]
      rcases Prod.mk.inj hp.2 with ⟨hh, ht⟩
      exact ⟨(endTypeOfFin3_eq_iff _ _).mpr hh, (endTypeOfFin3_eq_iff _ _).mpr ht⟩
  apply State8.ext <;> simp [sigOf, multisetToState8, hcp, fin3OfEndType]

theorem h4_card_eq_prunedDP :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
      (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
      (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
      (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card =
    ∑ M ∈ (prunedDP schedB3 keepB3 16).support,
      prunedDP schedB3 keepB3 16 M * closeKUV (multisetToState8 0 M) := by
  classical
  have h1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
      (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
      (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
      (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card = Fintype.card H4Perm := by
    unfold H4Perm; rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr h4PermEquivList, Fintype.card_congr h4ListEquivList16,
      Fintype.card_congr h4List16EquivSigma, Fintype.card_sigma]
  have hgl_card : ∀ F : ValidB3Forest,
      Fintype.card (GluingList (headB3 F) (tailB3 F)) =
        closeKUV (multisetToState8 0 (F.val.paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail)))) := fun F => by
    rw [← sigOf_headB3_tailB3 F]
    have hpos : 0 < Fintype.card F.val.paths := by
      rcases F.val.cover 0 (Finset.mem_univ _) with ⟨p, hp, _⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩
    refine card_gluingList_eq_closeKUV (headB3 F) (tailB3 F) hpos ?_ ?_ ?_
    · intro p ⟨hh, ht⟩
      apply F.property.2.2; rw [Multiset.mem_map]
      refine ⟨p.val, p.property, Prod.ext ?_ ?_⟩
      · unfold headB3 at hh; rw [endType19_eq] at hh; exact ((endTypeOfFin3_eq_iff _ .dead).mp hh).symm
      · unfold tailB3 at ht; rw [endType19_eq] at ht; exact ((endTypeOfFin3_eq_iff _ .dead).mp ht).symm
    · rw [sigOf_headB3_tailB3 F]
      have hch := countHead2_eq_sum (F.val.paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail)))
      have hfp := F.property.1
      dsimp only [multisetToState8]; omega
    · rw [sigOf_headB3_tailB3 F]
      have hct := countTail2_eq_sum (F.val.paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail)))
      have hfp := F.property.2.1
      dsimp only [multisetToState8]; omega
  simp_rw [hgl_card]
  let proj : ValidB3Forest → Multiset (Fin 3 × Fin 3) := fun F => F.val.paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail))
  let S_all : Finset (Multiset (Fin 3 × Fin 3)) := (prunedDP schedB3 keepB3 16).support ∪ Finset.univ.image proj
  have hfib : (∑ F : ValidB3Forest, closeKUV (multisetToState8 0 (proj F))) =
      ∑ M ∈ S_all, (Finset.univ.filter (fun F : ValidB3Forest => proj F = M)).card * closeKUV (multisetToState8 0 M) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun F _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ F)))]
    exact Finset.sum_congr rfl fun M _ => by
      rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]), Finset.sum_const, smul_eq_mul]
  rw [hfib]
  have hcnt : ∀ M ∈ S_all, (Finset.univ.filter (fun F : ValidB3Forest => proj F = M)).card = prunedDP schedB3 keepB3 16 M := fun M _ => by
    by_cases hval : termValidB3 M
    · rw [prunedDP_terminal_eq_forestCount schedB3 termValidB3 keepB3 keepB3_of_canReach M hval]
      unfold forestCount; rw [← Fintype.card_subtype]
      let eCast := LinearForest.cast (adj := adjB3) (prefixSet_full orderB3)
      exact Fintype.card_congr
        { toFun := fun ⟨F, hF⟩ => ⟨eCast.symm F.val, by simpa [forestProj, schedB3, proj, eCast, LinearForest.cast] using hF⟩
          invFun := fun ⟨F, hF⟩ =>
            have hproj : (eCast F).paths.val.map (fun p => (headSig16 p.head, tailSig16 p.tail)) = M := by
              simpa [forestProj, schedB3, eCast, LinearForest.cast] using hF
            ⟨⟨eCast F, hproj ▸ hval⟩, by simpa [forestProj, schedB3, proj, eCast, LinearForest.cast] using hF⟩
          left_inv := fun ⟨F, _⟩ => Subtype.ext (Subtype.ext (eCast.apply_symm_apply F.val))
          right_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.symm_apply_apply F) }
    · have h0 : prunedDP schedB3 keepB3 16 M = 0 := by
        unfold prunedDP; rw [filterDist_apply]; have hk : keepB3 16 M = false := by simp [keepB3, termValidB3] at hval ⊢; exact hval
        simp [hk]
      rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro F _ hF; exact hval (hF ▸ F.property)
  rw [Finset.sum_congr rfl fun M hM => by rw [hcnt M hM]]
  exact (Finset.sum_subset Finset.subset_union_left fun M _ hnot => by rw [Finsupp.notMem_support_iff.mp hnot, Nat.zero_mul]).symm

theorem u2_T2 : T2.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u2 : T2.checkAll (fun k _ => SafeUC9 k) = true := u2_T2

theorem u4_T4 : T4.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u4 : T4.checkAll (fun k _ => SafeUC9 k) = true := u4_T4

theorem u6_T6 : T6.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u6 : T6.checkAll (fun k _ => SafeUC9 k) = true := u6_T6

theorem u8_T8L : T8L.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u8_T8R : T8R.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem u8_T8 : T8.checkAll (fun k _ => SafeUC9 k) = true :=
  BST.checkAll_node (by decide +kernel) u8_T8L u8_T8R
theorem u8 : T8.checkAll (fun k _ => SafeUC9 k) = true := u8_T8

theorem h4_eval_T11L : T11L.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 805858224 := by decide +kernel
theorem h4_eval_T11R : T11R.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 541372080 := by decide +kernel
theorem h4_eval_T11 : T11.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 1347230304 :=
  BST.sumMap_node h4_eval_T11L h4_eval_T11R (by decide +kernel)
theorem h4_eval : T11.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 1347230304 := h4_eval_T11


theorem h4_inv_0 : Inv9 (prunedDP schedB3 keepB3 1) T0.keys T0.get := by
  have h0 : Inv9 (prunedDP schedB3 keepB3 0) ({0} : Finset ℕ) (fun k => if k = 0 then 1 else 0) := by
    refine ⟨fun k hk => by rw [Finset.mem_singleton] at hk; subst hk; decide,
      fun k hk => by simp only [Finset.mem_singleton] at hk; simp [hk], ?_, fun M ⟨_, hp⟩ => by
        unfold prunedDP; rw [filterDist_apply]; split_ifs
        · exact Finsupp.single_eq_of_ne (fun h => by subst h; simp at hp)
        · rfl⟩
    intro k hk; unfold prunedDP; rw [filterDist_apply]
    have hk0 : keepB3 0 0 = true := by decide
    by_cases hkeq : k = 0
    · subst hkeq; simp [ofKey9, hk0]
    · have hne : ofKey9 k ≠ 0 := fun h => hkeq (ofKey9_inj hk (by omega) (by simpa [ofKey9] using h))
      simp [hkeq, Finsupp.single_eq_of_ne hne]
  have h1 := inv9_stepU h0 (fun k hk => by rw [Finset.mem_singleton] at hk; subst hk; decide) (keepB3 1)
    (fun M hM => by
      have hM0 : M = 0 := by by_contra hne; apply hM; unfold prunedDP; rw [filterDist_apply]; simp [Finsupp.single_eq_of_ne hne]
      subst hM0; decide)
  have hstep : prunedDP schedB3 keepB3 1 = filterDist (keepB3 1) (stepDist infoU infoU 0 0 (prunedDP schedB3 keepB3 0)) := rfl
  rw [hstep]
  have hkeys : T0.keys = ({0} : Finset ℕ).image (· + 1) := by decide
  have hget : T0.get = (fun q => if q % 8 != 0 then (if q - 1 = 0 then 1 else 0) else 0) := by
    funext q; rw [BST.get_eq]; unfold T0; rw [BST.getAux_f]
    cases q with | zero => rfl | succ m => cases m with | zero => rfl | succ n => simp
  rw [hkeys, hget]; exact h1

theorem h4_keepU_pres {s : ℕ} (hs : s < 16) (hnotV : canConsumeB3 s = false)
    (d : Multiset (Fin 3 × Fin 3) →₀ ℕ) (hsupp : ∀ M, d M ≠ 0 → keepB3 s M = true) :
    ∀ M, d M ≠ 0 → keepB3 (s + 1) ((0, 0) ::ₘ M) = true := fun M hM => by
  have h1 := hsupp M hM
  have hs1 : s + 1 < 16 := by
    by_contra hge
    have : s = 15 := by omega
    subst this
    exact absurd hnotV (by decide)
  have hrem : remFlagCount canConsumeB3 16 s = remFlagCount canConsumeB3 16 (s + 1) := by rw [remFlagCount_step canConsumeB3 hs, hnotV]; simp
  have hch : countHead (2 : Fin 3) ((0, 0) ::ₘ M) = countHead (2 : Fin 3) M := by unfold countHead countPredHead; rw [Multiset.filter_cons]; simp
  have hct : countTail (2 : Fin 3) ((0, 0) ::ₘ M) = countTail (2 : Fin 3) M := by unfold countTail countPredTail; rw [Multiset.filter_cons]; simp
  unfold keepB3 at h1 ⊢; simp only [hs, hs1, ↓reduceIte, decide_eq_true_eq, hch, hct, ← hrem] at h1 ⊢; exact h1


theorem h4_inv_1 : Inv9 (prunedDP schedB3 keepB3 2) T1.keys T1.get := by
  have hrem : remFlagCount canConsumeB3 16 2 = 6 := by decide
  have hkeq : keepB3 2 = fun M => decide (countHead (2 : Fin 3) M ≤ 7 ∧ countTail (2 : Fin 3) M ≤ 7) := by
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 2 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 7 ∧ countTail (2 : Fin 3) M ≤ 7))
        (stepDist infoC infoC 2 2 (prunedDP schedB3 keepB3 1)) := by
    change filterDist (keepB3 2) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepC_sound h4_inv_0 7 T1 (by rw [s0]) s1 p0 m0


theorem h4_inv_2 : Inv9 (prunedDP schedB3 keepB3 3) T2.keys T2.get := by
  have hkeq : keepB3 3 = fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6) := by
    have hrem : remFlagCount canConsumeB3 16 3 = 5 := by decide
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 3 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6))
        (stepDist infoV infoV 1 1 (prunedDP schedB3 keepB3 2)) := by
    change filterDist (keepB3 3) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h4_inv_1 false 6 T2 (by rw [s1]) s2 p1 m1


theorem h4_inv_3 : Inv9 (prunedDP schedB3 keepB3 5) T3.keys T3.get := by
  have hrem : remFlagCount canConsumeB3 16 5 = 5 := by decide
  have hkeq : keepB3 5 = fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6) := by
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 5 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6))
        (stepDist infoC infoC 2 2 (filterDist (keepB3 4) (stepDist infoU infoU 0 0 (prunedDP schedB3 keepB3 3)))) := by
    change filterDist (keepB3 5) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h4_inv_2 u2 6 (keepB3 4)
    (h4_keepU_pres (s := 3) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold prunedDP; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T3 (by rw [s2]) s3 p2 m2


theorem h4_inv_4 : Inv9 (prunedDP schedB3 keepB3 6) T4.keys T4.get := by
  have hkeq : keepB3 6 = fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5) := by
    have hrem : remFlagCount canConsumeB3 16 6 = 4 := by decide
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 6 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5))
        (stepDist infoV infoV 1 1 (prunedDP schedB3 keepB3 5)) := by
    change filterDist (keepB3 6) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h4_inv_3 false 5 T4 (by rw [s3]) s4 p3 m3


theorem h4_inv_5 : Inv9 (prunedDP schedB3 keepB3 8) T5.keys T5.get := by
  have hrem : remFlagCount canConsumeB3 16 8 = 4 := by decide
  have hkeq : keepB3 8 = fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5) := by
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 8 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5))
        (stepDist infoC infoC 2 2 (filterDist (keepB3 7) (stepDist infoU infoU 0 0 (prunedDP schedB3 keepB3 6)))) := by
    change filterDist (keepB3 8) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h4_inv_4 u4 5 (keepB3 7)
    (h4_keepU_pres (s := 6) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold prunedDP; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T5 (by rw [s4]) s5 p4 m4


theorem h4_inv_6 : Inv9 (prunedDP schedB3 keepB3 9) T6.keys T6.get := by
  have hkeq : keepB3 9 = fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4) := by
    have hrem : remFlagCount canConsumeB3 16 9 = 3 := by decide
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 9 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4))
        (stepDist infoV infoV 1 1 (prunedDP schedB3 keepB3 8)) := by
    change filterDist (keepB3 9) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h4_inv_5 false 4 T6 (by rw [s5]) s6 p5 m5


theorem h4_inv_7 : Inv9 (prunedDP schedB3 keepB3 11) T7.keys T7.get := by
  have hrem : remFlagCount canConsumeB3 16 11 = 3 := by decide
  have hkeq : keepB3 11 = fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4) := by
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 11 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4))
        (stepDist infoC infoC 2 2 (filterDist (keepB3 10) (stepDist infoU infoU 0 0 (prunedDP schedB3 keepB3 9)))) := by
    change filterDist (keepB3 11) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h4_inv_6 u6 4 (keepB3 10)
    (h4_keepU_pres (s := 9) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold prunedDP; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T7 (by rw [s6]) s7 p6 m6


theorem h4_inv_8 : Inv9 (prunedDP schedB3 keepB3 12) T8.keys T8.get := by
  have hkeq : keepB3 12 = fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3) := by
    have hrem : remFlagCount canConsumeB3 16 12 = 2 := by decide
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 12 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3))
        (stepDist infoV infoV 1 1 (prunedDP schedB3 keepB3 11)) := by
    change filterDist (keepB3 12) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h4_inv_7 false 3 T8 (by rw [s7]) s8 p7 m7


theorem h4_inv_9 : Inv9 (prunedDP schedB3 keepB3 14) T9.keys T9.get := by
  have hrem : remFlagCount canConsumeB3 16 14 = 2 := by decide
  have hkeq : keepB3 14 = fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3) := by
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 14 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3))
        (stepDist infoC infoC 2 2 (filterDist (keepB3 13) (stepDist infoU infoU 0 0 (prunedDP schedB3 keepB3 12)))) := by
    change filterDist (keepB3 14) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h4_inv_8 u8 3 (keepB3 13)
    (h4_keepU_pres (s := 12) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold prunedDP; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T9 (by rw [s8]) s9 p8 m8


theorem h4_inv_10 : Inv9 (prunedDP schedB3 keepB3 15) T10.keys T10.get := by
  have hkeq : keepB3 15 = fun M => decide (countHead (2 : Fin 3) M ≤ 2 ∧ countTail (2 : Fin 3) M ≤ 2) := by
    have hrem : remFlagCount canConsumeB3 16 15 = 1 := by decide
    funext M; unfold keepB3; simp [hrem]
  have hstep : prunedDP schedB3 keepB3 15 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 2 ∧ countTail (2 : Fin 3) M ≤ 2))
        (stepDist infoV infoV 1 1 (prunedDP schedB3 keepB3 14)) := by
    change filterDist (keepB3 15) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h4_inv_9 false 2 T10 (by rw [s9]) s10 p9 m9


theorem h4_inv_11 : Inv9 (prunedDP schedB3 keepB3 16) T11.keys T11.get := by
  have hkeq : keepB3 16 = fun M => decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M) := by
    funext M; unfold keepB3; simp
  have hstep : prunedDP schedB3 keepB3 16 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M))
        (stepDist infoV infoV 0 1 (prunedDP schedB3 keepB3 15)) := by
    change filterDist (keepB3 16) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepX_sound h4_inv_10 T11 (by rw [s10]) s11 p10 m10


theorem h4_main : OMA.R_oeis_a179967_R1_H3_R1.H4 := by
  unfold OMA.R_oeis_a179967_R1_H3_R1.H4
  rw [h4_card_eq_prunedDP, inv9_weighted_sum_closeKUV h4_inv_11 (by rw [s11]) 0]
  exact h4_eval


end A179967N5H4

theorem A179967N5H4.h3_r1_h4 : OMA.R_oeis_a179967_R1_H3_R1.H4 :=
  A179967N5H4.h4_main
