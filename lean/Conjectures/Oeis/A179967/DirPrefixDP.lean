import Conjectures.Oeis.A179967.Core
import Mathlib.Data.Finsupp.Multiset

noncomputable section

namespace A179967DirPrefixDP

section ListSplit

noncomputable def splitAtMem {α : Type*} [DecidableEq α] :
    (l : List α) → (w : α) → w ∈ l → List α × List α
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | x :: xs, w, hw =>
      if hxw : x = w then ([], xs)
      else
        let res := splitAtMem xs w (by
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact False.elim (hxw rfl)
          · exact hmem)
        (x :: res.1, res.2)

theorem splitAtMem_spec {α : Type*} [DecidableEq α]
    (l : List α) (w : α) (hw : w ∈ l) :
    (splitAtMem l w hw).1 ++ w :: (splitAtMem l w hw).2 = l := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hw)
  | cons x xs ih =>
    unfold splitAtMem
    split_ifs with hxw
    · subst hxw
      rfl
    · simp only [List.cons_append]
      congr 1
      exact ih _

theorem splitAtMem_not_mem_left {α : Type*} [DecidableEq α]
    (l : List α) (w : α) (hw : w ∈ l) :
    w ∉ (splitAtMem l w hw).1 := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hw)
  | cons x xs ih =>
    unfold splitAtMem
    split_ifs with hxw
    · simp
    · simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hxw, ih _⟩

theorem splitAtMem_eq_of_append {α : Type*} [DecidableEq α]
    {a b : List α} {w : α} (hwa : w ∉ a) (hw : w ∈ a ++ w :: b) :
    splitAtMem (a ++ w :: b) w hw = (a, b) := by
  induction a with
  | nil =>
    simp [splitAtMem]
  | cons x xs ih =>
    have hxw : x ≠ w := fun h => hwa (by simp [h])
    have hwxs : w ∉ xs := fun h => hwa (List.mem_cons_of_mem x h)
    simp only [List.cons_append, splitAtMem]
    split_ifs
    · contradiction
    · simp [ih hwxs (by simp)]

theorem splitAtMem_nodup_props {α : Type*} [DecidableEq α]
    {l : List α} {w : α} (hnd : l.Nodup) (hw : w ∈ l) :
    (splitAtMem l w hw).1.Nodup ∧
    (splitAtMem l w hw).2.Nodup ∧
    w ∉ (splitAtMem l w hw).1 ∧
    w ∉ (splitAtMem l w hw).2 ∧
    List.Disjoint (splitAtMem l w hw).1 (splitAtMem l w hw).2 := by
  have hspec := splitAtMem_spec l w hw
  rw [← hspec] at hnd
  rw [List.nodup_append] at hnd
  rcases hnd with ⟨hnd1, hnd2, hdisj⟩
  rw [List.nodup_cons] at hnd2
  rcases hnd2 with ⟨hw2, hnd_after⟩
  refine ⟨hnd1, hnd_after, splitAtMem_not_mem_left l w hw, hw2, ?_⟩
  intro x hx1 hx2
  exact hdisj x hx1 x (List.mem_cons_of_mem w hx2) rfl

theorem isChain_append_singleton {α : Type*} {R : α → α → Prop}
    {p : List α} {w : α} (hp : p ≠ []) (hc : p.IsChain R) (hadj : R (p.getLast hp) w) :
    (p ++ [w]).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hc, List.isChain_singleton w, ?_⟩
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hp] at hx
  simp only [Option.mem_def, Option.some.injEq] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hx
  subst hy
  exact hadj

theorem isChain_cons_of_ne_nil {α : Type*} {R : α → α → Prop}
    {p : List α} {w : α} (hp : p ≠ []) (hc : p.IsChain R) (hadj : R w (p.head hp)) :
    (w :: p).IsChain R := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons x xs =>
    rw [List.isChain_cons_cons]
    exact ⟨hadj, hc⟩

theorem isChain_append_cons {α : Type*} {R : α → α → Prop}
    {p q : List α} {w : α} (hp : p ≠ []) (hq : q ≠ [])
    (hcp : p.IsChain R) (hcq : q.IsChain R)
    (hpw : R (p.getLast hp) w) (hwq : R w (q.head hq)) :
    (p ++ w :: q).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hcp, isChain_cons_of_ne_nil hq hcq hwq, ?_⟩
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hp] at hx
  simp only [Option.mem_def, Option.some.injEq] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hx
  subst hy
  exact hpw

theorem isChain_of_append_cons {α : Type*} {R : α → α → Prop}
    {a b : List α} {w : α} (hc : (a ++ w :: b).IsChain R) :
    a.IsChain R ∧ b.IsChain R ∧
    ((ha : a ≠ []) → R (a.getLast ha) w) ∧
    ((hb : b ≠ []) → R w (b.head hb)) := by
  rw [List.isChain_append] at hc
  rcases hc with ⟨hca, hcwb, hbridge⟩
  refine ⟨hca, ?_, ?_, ?_⟩
  · cases b with
    | nil => exact List.isChain_nil
    | cons y ys => exact (List.isChain_cons_cons.mp hcwb).2
  · intro ha
    exact hbridge (a.getLast ha) (by rw [List.getLast?_eq_some_getLast ha]; rfl) w rfl
  · intro hb
    cases b with
    | nil => exact False.elim (hb rfl)
    | cons y ys => exact (List.isChain_cons_cons.mp hcwb).1

end ListSplit

section DirPathDef

structure DirPath {m : ℕ} (adj : Fin m → Fin m → Prop) where
  verts : List (Fin m)
  ne_nil : verts ≠ []
  nodup : verts.Nodup
  chain : verts.IsChain adj

theorem DirPath.ext {m : ℕ} {adj : Fin m → Fin m → Prop} {p q : DirPath adj}
    (h : p.verts = q.verts) : p = q := by
  cases p
  cases q
  cases h
  rfl

instance {m : ℕ} {adj : Fin m → Fin m → Prop} : DecidableEq (DirPath adj) :=
  fun p q => decidable_of_iff (p.verts = q.verts) ⟨DirPath.ext, fun h => by rw [h]⟩

noncomputable instance {m : ℕ} {adj : Fin m → Fin m → Prop} : Fintype (DirPath adj) := by
  have hfin : Finite (DirPath adj) := by
    let encode : DirPath adj → (k : Fin (m + 1)) × (Fin k.val → Fin m) :=
      fun p =>
        ⟨⟨p.verts.length, Nat.lt_succ_of_le (by
            simpa [Fintype.card_fin] using p.nodup.length_le_card)⟩,
          fun i => p.verts[i.val]'i.isLt⟩
    apply Finite.of_injective encode
    intro p q hpq
    apply DirPath.ext
    have hlen : p.verts.length = q.verts.length := by
      have h1 := congrArg Sigma.fst hpq
      exact congrArg Fin.val h1
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hdep : ∀ (k₁ k₂ : Fin (m + 1)) (f₁ : Fin k₁.val → Fin m) (f₂ : Fin k₂.val → Fin m),
        (⟨k₁, f₁⟩ : (k : Fin (m + 1)) × (Fin k.val → Fin m)) = ⟨k₂, f₂⟩ →
        ∀ (j : ℕ) (hj1 : j < k₁.val) (hj2 : j < k₂.val), f₁ ⟨j, hj1⟩ = f₂ ⟨j, hj2⟩ := by
      intro k₁ k₂ f₁ f₂ heq
      cases heq
      intro j hj1 hj2
      rfl
    exact hdep _ _ _ _ hpq i hi1 hi2
  exact Fintype.ofFinite (DirPath adj)

noncomputable def DirPath.head {m : ℕ} {adj : Fin m → Fin m → Prop} (p : DirPath adj) : Fin m :=
  p.verts.head p.ne_nil

noncomputable def DirPath.tail {m : ℕ} {adj : Fin m → Fin m → Prop} (p : DirPath adj) : Fin m :=
  p.verts.getLast p.ne_nil

theorem DirPath.head_mem {m : ℕ} {adj : Fin m → Fin m → Prop} (p : DirPath adj) :
    p.head ∈ p.verts :=
  List.head_mem p.ne_nil

theorem DirPath.tail_mem {m : ℕ} {adj : Fin m → Fin m → Prop} (p : DirPath adj) :
    p.tail ∈ p.verts :=
  List.getLast_mem p.ne_nil

noncomputable def DirPath.singleton {m : ℕ} (adj : Fin m → Fin m → Prop) (w : Fin m) : DirPath adj where
  verts := [w]
  ne_nil := List.cons_ne_nil w []
  nodup := List.nodup_singleton w
  chain := List.isChain_singleton w

@[simp]
theorem DirPath.singleton_head {m : ℕ} (adj : Fin m → Fin m → Prop) (w : Fin m) :
    (DirPath.singleton adj w).head = w := rfl

@[simp]
theorem DirPath.singleton_tail {m : ℕ} (adj : Fin m → Fin m → Prop) (w : Fin m) :
    (DirPath.singleton adj w).tail = w := rfl

noncomputable def DirPath.appendVertex {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p : DirPath adj) (w : Fin m) (hw : w ∉ p.verts) (hadj : adj p.tail w) :
    DirPath adj where
  verts := p.verts ++ [w]
  ne_nil := List.append_ne_nil_of_right_ne_nil p.verts (List.cons_ne_nil w [])
  nodup := by
    rw [List.nodup_append]
    refine ⟨p.nodup, List.nodup_singleton w, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact hw hx
  chain := isChain_append_singleton p.ne_nil p.chain hadj

@[simp]
theorem DirPath.appendVertex_head {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p : DirPath adj) (w : Fin m) (hw : w ∉ p.verts) (hadj : adj p.tail w) :
    (p.appendVertex w hw hadj).head = p.head := by
  simp [DirPath.head, DirPath.appendVertex, List.head_append_of_ne_nil p.ne_nil]

@[simp]
theorem DirPath.appendVertex_tail {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p : DirPath adj) (w : Fin m) (hw : w ∉ p.verts) (hadj : adj p.tail w) :
    (p.appendVertex w hw hadj).tail = w := by
  simp [DirPath.tail, DirPath.appendVertex]

noncomputable def DirPath.prependVertex {m : ℕ} {adj : Fin m → Fin m → Prop}
    (w : Fin m) (p : DirPath adj) (hw : w ∉ p.verts) (hadj : adj w p.head) :
    DirPath adj where
  verts := w :: p.verts
  ne_nil := List.cons_ne_nil w p.verts
  nodup := List.nodup_cons.mpr ⟨hw, p.nodup⟩
  chain := isChain_cons_of_ne_nil p.ne_nil p.chain hadj

@[simp]
theorem DirPath.prependVertex_head {m : ℕ} {adj : Fin m → Fin m → Prop}
    (w : Fin m) (p : DirPath adj) (hw : w ∉ p.verts) (hadj : adj w p.head) :
    (DirPath.prependVertex w p hw hadj).head = w := rfl

@[simp]
theorem DirPath.prependVertex_tail {m : ℕ} {adj : Fin m → Fin m → Prop}
    (w : Fin m) (p : DirPath adj) (hw : w ∉ p.verts) (hadj : adj w p.head) :
    (DirPath.prependVertex w p hw hadj).tail = p.tail := by
  simp [DirPath.tail, DirPath.prependVertex, List.getLast_cons p.ne_nil]

noncomputable def DirPath.mergeThrough {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p q : DirPath adj) (w : Fin m)
    (hdisj : List.Disjoint p.verts q.verts) (hwp : w ∉ p.verts) (hwq : w ∉ q.verts)
    (hpw : adj p.tail w) (hwq_adj : adj w q.head) :
    DirPath adj where
  verts := p.verts ++ w :: q.verts
  ne_nil := List.append_ne_nil_of_right_ne_nil p.verts (List.cons_ne_nil w q.verts)
  nodup := by
    rw [List.nodup_append]
    refine ⟨p.nodup, List.nodup_cons.mpr ⟨hwq, q.nodup⟩, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_cons.mp hy with rfl | hxq
    · exact hwp hx
    · exact hdisj hx hxq
  chain := isChain_append_cons p.ne_nil q.ne_nil p.chain q.chain hpw hwq_adj

@[simp]
theorem DirPath.mergeThrough_head {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p q : DirPath adj) (w : Fin m)
    (hdisj : List.Disjoint p.verts q.verts) (hwp : w ∉ p.verts) (hwq : w ∉ q.verts)
    (hpw : adj p.tail w) (hwq_adj : adj w q.head) :
    (p.mergeThrough q w hdisj hwp hwq hpw hwq_adj).head = p.head := by
  simp [DirPath.head, DirPath.mergeThrough, List.head_append_of_ne_nil p.ne_nil]

@[simp]
theorem DirPath.mergeThrough_tail {m : ℕ} {adj : Fin m → Fin m → Prop}
    (p q : DirPath adj) (w : Fin m)
    (hdisj : List.Disjoint p.verts q.verts) (hwp : w ∉ p.verts) (hwq : w ∉ q.verts)
    (hpw : adj p.tail w) (hwq_adj : adj w q.head) :
    (p.mergeThrough q w hdisj hwp hwq hpw hwq_adj).tail = q.tail := by
  simp [DirPath.tail, DirPath.mergeThrough, List.getLast_append_of_ne_nil,
    List.getLast_cons q.ne_nil]

end DirPathDef

section LinearForestDef

structure LinearForest {m : ℕ} (adj : Fin m → Fin m → Prop) (S : Finset (Fin m)) where
  paths : Finset (DirPath adj)
  pairwise_disjoint : ∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → List.Disjoint p.verts q.verts
  subset_verts : ∀ p ∈ paths, ∀ v ∈ p.verts, v ∈ S
  cover : ∀ v ∈ S, ∃ p ∈ paths, v ∈ p.verts

theorem LinearForest.ext {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {F₁ F₂ : LinearForest adj S} (h : F₁.paths = F₂.paths) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases h
  rfl

instance {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)} :
    DecidableEq (LinearForest adj S) :=
  fun F₁ F₂ => decidable_of_iff (F₁.paths = F₂.paths) ⟨LinearForest.ext, fun h => by rw [h]⟩

noncomputable instance {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)} :
    Fintype (LinearForest adj S) := by
  haveI : Finite (LinearForest adj S) :=
    Finite.of_injective LinearForest.paths (fun _ _ h => LinearForest.ext h)
  exact Fintype.ofFinite (LinearForest adj S)

noncomputable def LinearForest.cast {m : ℕ} {adj : Fin m → Fin m → Prop} {S₁ S₂ : Finset (Fin m)}
    (hS : S₁ = S₂) : LinearForest adj S₁ ≃ LinearForest adj S₂ where
  toFun F :=
    { paths := F.paths
      pairwise_disjoint := F.pairwise_disjoint
      subset_verts := fun p hp v hv => hS ▸ F.subset_verts p hp v hv
      cover := fun v hv => F.cover v (hS.symm ▸ hv) }
  invFun F :=
    { paths := F.paths
      pairwise_disjoint := F.pairwise_disjoint
      subset_verts := fun p hp v hv => hS.symm ▸ F.subset_verts p hp v hv
      cover := fun v hv => F.cover v (hS ▸ hv) }
  left_inv _ := LinearForest.ext rfl
  right_inv _ := LinearForest.ext rfl

noncomputable def LinearForest.empty {m : ℕ} (adj : Fin m → Fin m → Prop) : LinearForest adj ∅ where
  paths := ∅
  pairwise_disjoint := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  subset_verts := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  cover := fun _ hv => False.elim (Finset.notMem_empty _ hv)

theorem LinearForest.eq_empty {m : ℕ} {adj : Fin m → Fin m → Prop}
    (F : LinearForest adj ∅) : F = LinearForest.empty adj := by
  apply LinearForest.ext
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hmem := F.subset_verts p hp p.head p.head_mem
  exact Finset.notMem_empty _ hmem

theorem LinearForest.mem_unique {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    (F : LinearForest adj S) {p q : DirPath adj} {v : Fin m}
    (hp : p ∈ F.paths) (hq : q ∈ F.paths) (hvp : v ∈ p.verts) (hvq : v ∈ q.verts) :
    p = q := by
  by_contra hne
  exact F.pairwise_disjoint p hp q hq hne hvp hvq

theorem LinearForest.not_mem_of_not_mem_set {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) {w : Fin m} (hw : w ∉ S)
    {p : DirPath adj} (hp : p ∈ F.paths) : w ∉ p.verts :=
  fun h => hw (F.subset_verts p hp w h)

noncomputable def LinearForest.pathOfVertex {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) (v : Fin m) (hv : v ∈ S) : DirPath adj :=
  Classical.choose (F.cover v hv)

theorem LinearForest.pathOfVertex_mem {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) (v : Fin m) (hv : v ∈ S) :
    F.pathOfVertex v hv ∈ F.paths :=
  (Classical.choose_spec (F.cover v hv)).1

theorem LinearForest.mem_pathOfVertex {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) (v : Fin m) (hv : v ∈ S) :
    v ∈ (F.pathOfVertex v hv).verts :=
  (Classical.choose_spec (F.cover v hv)).2

theorem LinearForest.pathOfVertex_eq {m : ℕ} {adj : Fin m → Fin m → Prop}
    {S : Finset (Fin m)} (F : LinearForest adj S) {v : Fin m} (hv : v ∈ S)
    {r : DirPath adj} (hr : r ∈ F.paths) (hvr : v ∈ r.verts) :
    F.pathOfVertex v hv = r :=
  F.mem_unique (F.pathOfVertex_mem v hv) hr (F.mem_pathOfVertex v hv) hvr

noncomputable def prefixSet {m : ℕ} (order : Equiv.Perm (Fin m)) (s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun v => (order.symm v).val < s)

theorem mem_prefixSet {m : ℕ} (order : Equiv.Perm (Fin m)) (s : ℕ) (v : Fin m) :
    v ∈ prefixSet order s ↔ (order.symm v).val < s := by
  simp [prefixSet]

theorem prefixSet_zero {m : ℕ} (order : Equiv.Perm (Fin m)) :
    prefixSet order 0 = ∅ := by
  ext v
  simp [prefixSet]

theorem prefixSet_full {m : ℕ} (order : Equiv.Perm (Fin m)) :
    prefixSet order m = Finset.univ := by
  ext v
  simp [prefixSet]

theorem order_not_mem_prefixSet {m : ℕ} (order : Equiv.Perm (Fin m)) {s : ℕ} (hs : s < m) :
    order ⟨s, hs⟩ ∉ prefixSet order s := by
  simp [prefixSet]

theorem prefixSet_succ {m : ℕ} (order : Equiv.Perm (Fin m)) {s : ℕ} (hs : s < m) :
    prefixSet order (s + 1) = insert (order ⟨s, hs⟩) (prefixSet order s) := by
  ext v
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases heq : (order.symm v).val = s
    · left
      have hfin : order.symm v = ⟨s, hs⟩ := Fin.ext heq
      exact order.symm_apply_eq.mp hfin
    · right
      omega
  · rintro (rfl | h)
    · simp
    · omega

abbrev PrefixForest {m : ℕ} (adj : Fin m → Fin m → Prop)
    (order : Equiv.Perm (Fin m)) (s : ℕ) :=
  LinearForest adj (prefixSet order s)

inductive ForestExtension {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    (w : Fin m) (F : LinearForest adj S) where
  | isolated : ForestExtension w F
  | append (p : DirPath adj) (hp : p ∈ F.paths) (hadj : adj p.tail w) : ForestExtension w F
  | prepend (p : DirPath adj) (hp : p ∈ F.paths) (hadj : adj w p.head) : ForestExtension w F
  | merge (p q : DirPath adj) (hp : p ∈ F.paths) (hq : q ∈ F.paths) (hne : p ≠ q)
      (hpw : adj p.tail w) (hwq : adj w q.head) : ForestExtension w F

noncomputable def forestExtensionEquivSum {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    (w : Fin m) (F : LinearForest adj S) :
    ForestExtension w F ≃
      Unit ⊕
      {p : DirPath adj // p ∈ F.paths ∧ adj p.tail w} ⊕
      {p : DirPath adj // p ∈ F.paths ∧ adj w p.head} ⊕
      {pq : DirPath adj × DirPath adj //
        pq.1 ∈ F.paths ∧ pq.2 ∈ F.paths ∧ pq.1 ≠ pq.2 ∧
        adj pq.1.tail w ∧ adj w pq.2.head} where
  toFun
    | .isolated => Sum.inl ()
    | .append p hp hadj => Sum.inr (Sum.inl ⟨p, hp, hadj⟩)
    | .prepend p hp hadj => Sum.inr (Sum.inr (Sum.inl ⟨p, hp, hadj⟩))
    | .merge p q hp hq hne hpw hwq => Sum.inr (Sum.inr (Sum.inr ⟨(p, q), hp, hq, hne, hpw, hwq⟩))
  invFun
    | Sum.inl () => .isolated
    | Sum.inr (Sum.inl ⟨p, hp, hadj⟩) => .append p hp hadj
    | Sum.inr (Sum.inr (Sum.inl ⟨p, hp, hadj⟩)) => .prepend p hp hadj
    | Sum.inr (Sum.inr (Sum.inr ⟨(p, q), hp, hq, hne, hpw, hwq⟩)) =>
        .merge p q hp hq hne hpw hwq
  left_inv ext := by cases ext <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨p, hp, hadj⟩ | ⟨p, hp, hadj⟩ | ⟨⟨p, q⟩, hp, hq, hne, hpw, hwq⟩ <;> rfl

noncomputable instance {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    (w : Fin m) (F : LinearForest adj S) : Fintype (ForestExtension w F) := by
  classical
  exact Fintype.ofEquiv _ (forestExtensionEquivSum w F).symm

noncomputable def applyExtension {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) :
    (F : LinearForest adj S) × ForestExtension w F → LinearForest adj (insert w S)
  | ⟨F, .isolated⟩ =>
    { paths := insert (DirPath.singleton adj w) F.paths
      pairwise_disjoint := by
        intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hne rfl)
        · intro x hxa hxb
          simp only [DirPath.singleton, List.mem_singleton] at hxa
          subst hxa
          exact F.not_mem_of_not_mem_set hw hb' hxb
        · intro x hxa hxb
          simp only [DirPath.singleton, List.mem_singleton] at hxb
          subst hxb
          exact F.not_mem_of_not_mem_set hw ha' hxa
        · exact F.pairwise_disjoint a ha' b hb' hne
      subset_verts := by
        intro a ha v hv
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp only [DirPath.singleton, List.mem_singleton] at hv
          rw [hv]
          exact Finset.mem_insert_self w S
        · exact Finset.mem_insert_of_mem (F.subset_verts a ha' v hv)
      cover := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvw | hv'
        · rw [hvw]
          exact ⟨DirPath.singleton adj w, Finset.mem_insert_self _ _, by simp [DirPath.singleton]⟩
        · rcases F.cover v hv' with ⟨p, hp, hvp⟩
          exact ⟨p, Finset.mem_insert_of_mem hp, hvp⟩ }
  | ⟨F, .append p hp hadj⟩ =>
    let p' := p.appendVertex w (F.not_mem_of_not_mem_set hw hp) hadj
    { paths := insert p' (F.paths.erase p)
      pairwise_disjoint := by
        intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hne rfl)
        · rcases Finset.mem_erase.mp hb' with ⟨hbne, hbF⟩
          intro x hxa hxb
          simp only [p', DirPath.appendVertex, List.mem_append, List.mem_singleton] at hxa
          rcases hxa with hxp | hxw
          · exact F.pairwise_disjoint p hp b hbF hbne.symm hxp hxb
          · rw [hxw] at hxb; exact F.not_mem_of_not_mem_set hw hbF hxb
        · rcases Finset.mem_erase.mp ha' with ⟨hane, haF⟩
          intro x hxa hxb
          simp only [p', DirPath.appendVertex, List.mem_append, List.mem_singleton] at hxb
          rcases hxb with hxp | hxw
          · exact F.pairwise_disjoint a haF p hp hane hxa hxp
          · rw [hxw] at hxa; exact F.not_mem_of_not_mem_set hw haF hxa
        · exact F.pairwise_disjoint a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hne
      subset_verts := by
        intro a ha v hv
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp only [p', DirPath.appendVertex, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvp | hvw
          · exact Finset.mem_insert_of_mem (F.subset_verts p hp v hvp)
          · rw [hvw]; exact Finset.mem_insert_self w S
        · exact Finset.mem_insert_of_mem (F.subset_verts a (Finset.mem_of_mem_erase ha') v hv)
      cover := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvw | hv'
        · rw [hvw]
          exact ⟨p', Finset.mem_insert_self _ _, by simp [p', DirPath.appendVertex]⟩
        · rcases F.cover v hv' with ⟨r, hr, hvr⟩
          by_cases hrp : r = p
          · subst hrp
            exact ⟨p', Finset.mem_insert_self _ _, by simp [p', DirPath.appendVertex, hvr]⟩
          · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrp, hr⟩), hvr⟩ }
  | ⟨F, .prepend p hp hadj⟩ =>
    let p' := DirPath.prependVertex w p (F.not_mem_of_not_mem_set hw hp) hadj
    { paths := insert p' (F.paths.erase p)
      pairwise_disjoint := by
        intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hne rfl)
        · rcases Finset.mem_erase.mp hb' with ⟨hbne, hbF⟩
          intro x hxa hxb
          simp only [p', DirPath.prependVertex, List.mem_cons] at hxa
          rcases hxa with hxw | hxp
          · rw [hxw] at hxb; exact F.not_mem_of_not_mem_set hw hbF hxb
          · exact F.pairwise_disjoint p hp b hbF hbne.symm hxp hxb
        · rcases Finset.mem_erase.mp ha' with ⟨hane, haF⟩
          intro x hxa hxb
          simp only [p', DirPath.prependVertex, List.mem_cons] at hxb
          rcases hxb with hxw | hxp
          · rw [hxw] at hxa; exact F.not_mem_of_not_mem_set hw haF hxa
          · exact F.pairwise_disjoint a haF p hp hane hxa hxp
        · exact F.pairwise_disjoint a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hne
      subset_verts := by
        intro a ha v hv
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp only [p', DirPath.prependVertex, List.mem_cons] at hv
          rcases hv with hvw | hvp
          · rw [hvw]; exact Finset.mem_insert_self w S
          · exact Finset.mem_insert_of_mem (F.subset_verts p hp v hvp)
        · exact Finset.mem_insert_of_mem (F.subset_verts a (Finset.mem_of_mem_erase ha') v hv)
      cover := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvw | hv'
        · rw [hvw]
          exact ⟨p', Finset.mem_insert_self _ _, by simp [p', DirPath.prependVertex]⟩
        · rcases F.cover v hv' with ⟨r, hr, hvr⟩
          by_cases hrp : r = p
          · subst hrp
            exact ⟨p', Finset.mem_insert_self _ _, by simp [p', DirPath.prependVertex, hvr]⟩
          · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrp, hr⟩), hvr⟩ }
  | ⟨F, .merge p q hp hq hne hpw hwq⟩ =>
    let pq' := p.mergeThrough q w (F.pairwise_disjoint p hp q hq hne)
      (F.not_mem_of_not_mem_set hw hp) (F.not_mem_of_not_mem_set hw hq) hpw hwq
    { paths := insert pq' ((F.paths.erase p).erase q)
      pairwise_disjoint := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hab rfl)
        · rcases Finset.mem_erase.mp hb' with ⟨hbq, hb'⟩
          rcases Finset.mem_erase.mp hb' with ⟨hbp, hbF⟩
          intro x hxa hxb
          simp only [pq', DirPath.mergeThrough, List.mem_append, List.mem_cons] at hxa
          rcases hxa with hxp | hxw | hxq
          · exact F.pairwise_disjoint p hp b hbF hbp.symm hxp hxb
          · rw [hxw] at hxb; exact F.not_mem_of_not_mem_set hw hbF hxb
          · exact F.pairwise_disjoint q hq b hbF hbq.symm hxq hxb
        · rcases Finset.mem_erase.mp ha' with ⟨haq, ha'⟩
          rcases Finset.mem_erase.mp ha' with ⟨hap, haF⟩
          intro x hxa hxb
          simp only [pq', DirPath.mergeThrough, List.mem_append, List.mem_cons] at hxb
          rcases hxb with hxp | hxw | hxq
          · exact F.pairwise_disjoint a haF p hp hap hxa hxp
          · rw [hxw] at hxa; exact F.not_mem_of_not_mem_set hw haF hxa
          · exact F.pairwise_disjoint a haF q hq haq hxa hxq
        · exact F.pairwise_disjoint a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha'))
            b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb')) hab
      subset_verts := by
        intro a ha v hv
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp only [pq', DirPath.mergeThrough, List.mem_append, List.mem_cons] at hv
          rcases hv with hvp | hvw | hvq
          · exact Finset.mem_insert_of_mem (F.subset_verts p hp v hvp)
          · rw [hvw]; exact Finset.mem_insert_self w S
          · exact Finset.mem_insert_of_mem (F.subset_verts q hq v hvq)
        · exact Finset.mem_insert_of_mem
            (F.subset_verts a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha')) v hv)
      cover := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvw | hv'
        · rw [hvw]
          exact ⟨pq', Finset.mem_insert_self _ _, by simp [pq', DirPath.mergeThrough]⟩
        · rcases F.cover v hv' with ⟨r, hr, hvr⟩
          by_cases hrp : r = p
          · subst hrp
            exact ⟨pq', Finset.mem_insert_self _ _, by simp [pq', DirPath.mergeThrough, hvr]⟩
          · by_cases hrq : r = q
            · subst hrq
              exact ⟨pq', Finset.mem_insert_self _ _, by simp [pq', DirPath.mergeThrough, hvr]⟩
            · exact ⟨r, Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hrp, hr⟩⟩), hvr⟩ }

noncomputable def splitAtVertex {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) (F' : LinearForest adj (insert w S)) :
    (F : LinearForest adj S) × ForestExtension w F :=
  let r := F'.pathOfVertex w (Finset.mem_insert_self w S)
  let hr : r ∈ F'.paths := F'.pathOfVertex_mem w (Finset.mem_insert_self w S)
  let hwr : w ∈ r.verts := F'.mem_pathOfVertex w (Finset.mem_insert_self w S)
  let ba := splitAtMem r.verts w hwr
  have hspec : ba.1 ++ w :: ba.2 = r.verts := splitAtMem_spec r.verts w hwr
  have hnd := splitAtMem_nodup_props r.nodup hwr
  have hch := isChain_of_append_cons (hspec.symm ▸ r.chain)
  have hsub_other : ∀ a ∈ F'.paths.erase r, ∀ v ∈ a.verts, v ∈ S := by
    intro a ha v hv
    rcases Finset.mem_erase.mp ha with ⟨har, haF⟩
    rcases Finset.mem_insert.mp (F'.subset_verts a haF v hv) with rfl | hvS
    · exact False.elim (har (F'.mem_unique haF hr hv hwr))
    · exact hvS
  have hsub_left : ∀ v ∈ ba.1, v ∈ S := by
    intro v hv
    have hvr : v ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hv
    rcases Finset.mem_insert.mp (F'.subset_verts r hr v hvr) with rfl | hvS
    · exact False.elim (hnd.2.2.1 hv)
    · exact hvS
  have hsub_right : ∀ v ∈ ba.2, v ∈ S := by
    intro v hv
    have hvr : v ∈ r.verts := by
      rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hv)
    rcases Finset.mem_insert.mp (F'.subset_verts r hr v hvr) with rfl | hvS
    · exact False.elim (hnd.2.2.2.1 hv)
    · exact hvS
  if hb : ba.1 = [] then
    if ha : ba.2 = [] then
      let F : LinearForest adj S :=
        { paths := F'.paths.erase r
          pairwise_disjoint := fun a ha' b hb' hne =>
            F'.pairwise_disjoint a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hne
          subset_verts := hsub_other
          cover := by
            intro v hvS
            rcases F'.cover v (Finset.mem_insert_of_mem hvS) with ⟨a, haF, hva⟩
            have har : a ≠ r := by
              rintro rfl
              rw [← hspec, hb, ha] at hva
              simp only [List.nil_append, List.mem_singleton] at hva
              exact hw (hva ▸ hvS)
            exact ⟨a, Finset.mem_erase.mpr ⟨har, haF⟩, hva⟩ }
      ⟨F, .isolated⟩
    else
      let q : DirPath adj := ⟨ba.2, ha, hnd.2.1, hch.2.1⟩
      let F : LinearForest adj S :=
        { paths := insert q (F'.paths.erase r)
          pairwise_disjoint := by
            intro a ha' b hb' hne
            rcases Finset.mem_insert.mp ha' with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb' with rfl | hb1
            · exact False.elim (hne rfl)
            · rcases Finset.mem_erase.mp hb1 with ⟨hbr, hbF⟩
              intro x hxa hxb
              have hxr : x ∈ r.verts := by
                rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hxa)
              exact F'.pairwise_disjoint r hr b hbF hbr.symm hxr hxb
            · rcases Finset.mem_erase.mp ha1 with ⟨har, haF⟩
              intro x hxa hxb
              have hxr : x ∈ r.verts := by
                rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hxb)
              exact F'.pairwise_disjoint a haF r hr har hxa hxr
            · exact F'.pairwise_disjoint a (Finset.mem_of_mem_erase ha1)
                b (Finset.mem_of_mem_erase hb1) hne
          subset_verts := by
            intro a ha' v hv
            rcases Finset.mem_insert.mp ha' with rfl | ha1
            · exact hsub_right v hv
            · exact hsub_other a ha1 v hv
          cover := by
            intro v hvS
            rcases F'.cover v (Finset.mem_insert_of_mem hvS) with ⟨a, haF, hva⟩
            by_cases har : a = r
            · subst har
              rw [← hspec, hb] at hva
              simp only [List.nil_append, List.mem_cons] at hva
              rcases hva with rfl | hvq
              · exact False.elim (hw hvS)
              · exact ⟨q, Finset.mem_insert_self _ _, hvq⟩
            · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨har, haF⟩), hva⟩ }
      ⟨F, .prepend q (Finset.mem_insert_self _ _) (hch.2.2.2 ha)⟩
  else
    if ha : ba.2 = [] then
      let p : DirPath adj := ⟨ba.1, hb, hnd.1, hch.1⟩
      let F : LinearForest adj S :=
        { paths := insert p (F'.paths.erase r)
          pairwise_disjoint := by
            intro a ha' b hb' hne
            rcases Finset.mem_insert.mp ha' with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb' with rfl | hb1
            · exact False.elim (hne rfl)
            · rcases Finset.mem_erase.mp hb1 with ⟨hbr, hbF⟩
              intro x hxa hxb
              have hxr : x ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hxa
              exact F'.pairwise_disjoint r hr b hbF hbr.symm hxr hxb
            · rcases Finset.mem_erase.mp ha1 with ⟨har, haF⟩
              intro x hxa hxb
              have hxr : x ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hxb
              exact F'.pairwise_disjoint a haF r hr har hxa hxr
            · exact F'.pairwise_disjoint a (Finset.mem_of_mem_erase ha1)
                b (Finset.mem_of_mem_erase hb1) hne
          subset_verts := by
            intro a ha' v hv
            rcases Finset.mem_insert.mp ha' with rfl | ha1
            · exact hsub_left v hv
            · exact hsub_other a ha1 v hv
          cover := by
            intro v hvS
            rcases F'.cover v (Finset.mem_insert_of_mem hvS) with ⟨a, haF, hva⟩
            by_cases har : a = r
            · subst har
              rw [← hspec, ha] at hva
              simp only [List.mem_append, List.mem_singleton] at hva
              rcases hva with hvp | rfl
              · exact ⟨p, Finset.mem_insert_self _ _, hvp⟩
              · exact False.elim (hw hvS)
            · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨har, haF⟩), hva⟩ }
      ⟨F, .append p (Finset.mem_insert_self _ _) (hch.2.2.1 hb)⟩
    else
      let p : DirPath adj := ⟨ba.1, hb, hnd.1, hch.1⟩
      let q : DirPath adj := ⟨ba.2, ha, hnd.2.1, hch.2.1⟩
      have hpq : p ≠ q := by
        intro heq
        have hv : p.head ∈ q.verts := heq ▸ p.head_mem
        exact hnd.2.2.2.2 p.head_mem hv
      let F : LinearForest adj S :=
        { paths := insert p (insert q (F'.paths.erase r))
          pairwise_disjoint := by
            intro a ha' b hb' hne
            rcases Finset.mem_insert.mp ha' with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb' with rfl | hb1
            · exact False.elim (hne rfl)
            · rcases Finset.mem_insert.mp hb1 with rfl | hb2
              · exact hnd.2.2.2.2
              · rcases Finset.mem_erase.mp hb2 with ⟨hbr, hbF⟩
                intro x hxa hxb
                have hxr : x ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hxa
                exact F'.pairwise_disjoint r hr b hbF hbr.symm hxr hxb
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2
              · exact hnd.2.2.2.2.symm
              · rcases Finset.mem_erase.mp ha2 with ⟨har, haF⟩
                intro x hxa hxb
                have hxr : x ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ hxb
                exact F'.pairwise_disjoint a haF r hr har hxa hxr
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
              rcases Finset.mem_insert.mp hb1 with rfl | hb2
              · exact False.elim (hne rfl)
              · rcases Finset.mem_erase.mp hb2 with ⟨hbr, hbF⟩
                intro x hxa hxb
                have hxr : x ∈ r.verts := by
                  rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hxa)
                exact F'.pairwise_disjoint r hr b hbF hbr.symm hxr hxb
              · rcases Finset.mem_erase.mp ha2 with ⟨har, haF⟩
                intro x hxa hxb
                have hxr : x ∈ r.verts := by
                  rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w hxb)
                exact F'.pairwise_disjoint a haF r hr har hxa hxr
              · exact F'.pairwise_disjoint a (Finset.mem_of_mem_erase ha2)
                  b (Finset.mem_of_mem_erase hb2) hne
          subset_verts := by
            intro a ha' v hv
            rcases Finset.mem_insert.mp ha' with rfl | ha1
            · exact hsub_left v hv
            · rcases Finset.mem_insert.mp ha1 with rfl | ha2
              · exact hsub_right v hv
              · exact hsub_other a ha2 v hv
          cover := by
            intro v hvS
            rcases F'.cover v (Finset.mem_insert_of_mem hvS) with ⟨a, haF, hva⟩
            by_cases har : a = r
            · subst har
              rw [← hspec] at hva
              simp only [List.mem_append, List.mem_cons] at hva
              rcases hva with hvp | rfl | hvq
              · exact ⟨p, Finset.mem_insert_self _ _, hvp⟩
              · exact False.elim (hw hvS)
              · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hvq⟩
            · exact ⟨a, Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨har, haF⟩)), hva⟩ }
      ⟨F, .merge p q (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hpq
        (hch.2.2.1 hb) (hch.2.2.2 ha)⟩

theorem sigma_isolated_eq {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} {F₁ F₂ : LinearForest adj S} (hF : F₁ = F₂) :
    (⟨F₁, .isolated⟩ : (F : LinearForest adj S) × ForestExtension w F) = ⟨F₂, .isolated⟩ := by
  subst hF; rfl

theorem sigma_append_eq {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} {F₁ F₂ : LinearForest adj S} {p₁ p₂ : DirPath adj}
    {hp₁ : p₁ ∈ F₁.paths} {hp₂ : p₂ ∈ F₂.paths}
    {h₁ : adj p₁.tail w} {h₂ : adj p₂.tail w}
    (hF : F₁ = F₂) (hp : p₁ = p₂) :
    (⟨F₁, .append p₁ hp₁ h₁⟩ : (F : LinearForest adj S) × ForestExtension w F) =
      ⟨F₂, .append p₂ hp₂ h₂⟩ := by
  subst hF; subst hp; rfl

theorem sigma_prepend_eq {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} {F₁ F₂ : LinearForest adj S} {p₁ p₂ : DirPath adj}
    {hp₁ : p₁ ∈ F₁.paths} {hp₂ : p₂ ∈ F₂.paths}
    {h₁ : adj w p₁.head} {h₂ : adj w p₂.head}
    (hF : F₁ = F₂) (hp : p₁ = p₂) :
    (⟨F₁, .prepend p₁ hp₁ h₁⟩ : (F : LinearForest adj S) × ForestExtension w F) =
      ⟨F₂, .prepend p₂ hp₂ h₂⟩ := by
  subst hF; subst hp; rfl

theorem sigma_merge_eq {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} {F₁ F₂ : LinearForest adj S} {p₁ p₂ q₁ q₂ : DirPath adj}
    {hp₁ : p₁ ∈ F₁.paths} {hp₂ : p₂ ∈ F₂.paths}
    {hq₁ : q₁ ∈ F₁.paths} {hq₂ : q₂ ∈ F₂.paths}
    {hne₁ : p₁ ≠ q₁} {hne₂ : p₂ ≠ q₂}
    {hpw₁ : adj p₁.tail w} {hpw₂ : adj p₂.tail w}
    {hwq₁ : adj w q₁.head} {hwq₂ : adj w q₂.head}
    (hF : F₁ = F₂) (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (⟨F₁, .merge p₁ q₁ hp₁ hq₁ hne₁ hpw₁ hwq₁⟩ : (F : LinearForest adj S) × ForestExtension w F) =
      ⟨F₂, .merge p₂ q₂ hp₂ hq₂ hne₂ hpw₂ hwq₂⟩ := by
  subst hF; subst hp; subst hq; rfl

theorem splitAtMem_eq_of_verts {α : Type*} [DecidableEq α]
    {l a b : List α} {w : α} (hl : l = a ++ w :: b) (hwa : w ∉ a) (hw : w ∈ l) :
    splitAtMem l w hw = (a, b) := by
  subst hl
  exact splitAtMem_eq_of_append hwa hw

theorem splitAtVertex_applyExtension {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) (x : (F : LinearForest adj S) × ForestExtension w F) :
    splitAtVertex hw (applyExtension hw x) = x := by
  rcases x with ⟨F, ext⟩
  cases ext with
  | isolated =>
    set F' := applyExtension hw ⟨F, .isolated⟩
    have hpath : F'.pathOfVertex w (Finset.mem_insert_self w S) = DirPath.singleton adj w :=
      F'.pathOfVertex_eq _ (Finset.mem_insert_self _ _) (by simp [DirPath.singleton])
    have hnotmem : DirPath.singleton adj w ∉ F.paths := fun h =>
      F.not_mem_of_not_mem_set hw h (by simp [DirPath.singleton])
    have hF_eq : F'.paths.erase (DirPath.singleton adj w) = F.paths := by
      change (insert (DirPath.singleton adj w) F.paths).erase (DirPath.singleton adj w) = F.paths
      exact Finset.erase_insert hnotmem
    unfold splitAtVertex
    dsimp only
    have hba : splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S)) = ([], []) :=
      splitAtMem_eq_of_verts (by rw [hpath]; rfl) (by simp) _
    have hba1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 = [] := congrArg Prod.fst hba
    have hba2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = [] := congrArg Prod.snd hba
    split_ifs <;> try contradiction
    exact sigma_isolated_eq (LinearForest.ext (by simpa [hpath] using hF_eq))
  | append p hp hadj =>
    set F' := applyExtension hw ⟨F, .append p hp hadj⟩
    set p' := p.appendVertex w (F.not_mem_of_not_mem_set hw hp) hadj
    have hpath : F'.pathOfVertex w (Finset.mem_insert_self w S) = p' :=
      F'.pathOfVertex_eq _ (Finset.mem_insert_self _ _) (by simp [p', DirPath.appendVertex])
    have hnotmem : p' ∉ F.paths.erase p := fun h =>
      F.not_mem_of_not_mem_set hw (Finset.mem_of_mem_erase h) (by simp [p', DirPath.appendVertex])
    have hF_eq : insert p (F'.paths.erase p') = F.paths := by
      change insert p ((insert p' (F.paths.erase p)).erase p') = F.paths
      rw [Finset.erase_insert hnotmem, Finset.insert_erase hp]
    unfold splitAtVertex
    dsimp only
    have hba : splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S)) = (p.verts, []) :=
      splitAtMem_eq_of_verts (by rw [hpath]; rfl) (F.not_mem_of_not_mem_set hw hp) _
    have hba1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 = p.verts := congrArg Prod.fst hba
    have hba2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = [] := congrArg Prod.snd hba
    have hne1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 ≠ [] := by
      rw [hba1]; exact p.ne_nil
    split_ifs <;> try contradiction
    refine sigma_append_eq (LinearForest.ext ?_) (DirPath.ext hba1)
    change insert _ (F'.paths.erase (F'.pathOfVertex w (Finset.mem_insert_self w S))) = F.paths
    rw [← hF_eq]
    congr 1
    · exact DirPath.ext hba1
    · rw [hpath]
  | prepend p hp hadj =>
    set F' := applyExtension hw ⟨F, .prepend p hp hadj⟩
    set p' := DirPath.prependVertex w p (F.not_mem_of_not_mem_set hw hp) hadj
    have hpath : F'.pathOfVertex w (Finset.mem_insert_self w S) = p' :=
      F'.pathOfVertex_eq _ (Finset.mem_insert_self _ _) (by simp [p', DirPath.prependVertex])
    have hnotmem : p' ∉ F.paths.erase p := fun h =>
      F.not_mem_of_not_mem_set hw (Finset.mem_of_mem_erase h) (by simp [p', DirPath.prependVertex])
    have hF_eq : insert p (F'.paths.erase p') = F.paths := by
      change insert p ((insert p' (F.paths.erase p)).erase p') = F.paths
      rw [Finset.erase_insert hnotmem, Finset.insert_erase hp]
    unfold splitAtVertex
    dsimp only
    have hba : splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S)) = ([], p.verts) :=
      splitAtMem_eq_of_verts (by rw [hpath]; rfl) (by simp) _
    have hba1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 = [] := congrArg Prod.fst hba
    have hba2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = p.verts := congrArg Prod.snd hba
    have hne2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 ≠ [] := by
      rw [hba2]; exact p.ne_nil
    split_ifs <;> try contradiction
    refine sigma_prepend_eq (LinearForest.ext ?_) (DirPath.ext hba2)
    change insert _ (F'.paths.erase (F'.pathOfVertex w (Finset.mem_insert_self w S))) = F.paths
    rw [← hF_eq]
    congr 1
    · exact DirPath.ext hba2
    · rw [hpath]
  | merge p q hp hq hne hpw hwq =>
    set F' := applyExtension hw ⟨F, .merge p q hp hq hne hpw hwq⟩
    set pq' := p.mergeThrough q w (F.pairwise_disjoint p hp q hq hne)
      (F.not_mem_of_not_mem_set hw hp) (F.not_mem_of_not_mem_set hw hq) hpw hwq
    have hpath : F'.pathOfVertex w (Finset.mem_insert_self w S) = pq' :=
      F'.pathOfVertex_eq _ (Finset.mem_insert_self _ _) (by simp [pq', DirPath.mergeThrough])
    have hnotmem : pq' ∉ (F.paths.erase p).erase q := fun h =>
      F.not_mem_of_not_mem_set hw
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        (by simp [pq', DirPath.mergeThrough])
    have hq_er : q ∈ F.paths.erase p := Finset.mem_erase.mpr ⟨hne.symm, hq⟩
    have hF_eq : insert p (insert q (F'.paths.erase pq')) = F.paths := by
      change insert p (insert q ((insert pq' ((F.paths.erase p).erase q)).erase pq')) = F.paths
      rw [Finset.erase_insert hnotmem, Finset.insert_erase hq_er, Finset.insert_erase hp]
    unfold splitAtVertex
    dsimp only
    have hba : splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S)) = (p.verts, q.verts) :=
      splitAtMem_eq_of_verts (by rw [hpath]; rfl) (F.not_mem_of_not_mem_set hw hp) _
    have hba1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 = p.verts := congrArg Prod.fst hba
    have hba2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = q.verts := congrArg Prod.snd hba
    have hne1 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 ≠ [] := by
      rw [hba1]; exact p.ne_nil
    have hne2 : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
        (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 ≠ [] := by
      rw [hba2]; exact q.ne_nil
    split_ifs <;> try contradiction
    refine sigma_merge_eq (LinearForest.ext ?_) (DirPath.ext hba1) (DirPath.ext hba2)
    change insert _ (insert _ (F'.paths.erase (F'.pathOfVertex w (Finset.mem_insert_self w S)))) =
      F.paths
    rw [← hF_eq]
    congr 1
    · exact DirPath.ext hba1
    · congr 1
      · exact DirPath.ext hba2
      · rw [hpath]

theorem applyExtension_splitAtVertex {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) (F' : LinearForest adj (insert w S)) :
    applyExtension hw (splitAtVertex hw F') = F' := by
  unfold splitAtVertex
  dsimp only
  set r := F'.pathOfVertex w (Finset.mem_insert_self w S)
  have hr : r ∈ F'.paths := F'.pathOfVertex_mem w (Finset.mem_insert_self w S)
  have hwr : w ∈ r.verts := F'.mem_pathOfVertex w (Finset.mem_insert_self w S)
  set ba := splitAtMem r.verts w hwr
  have hspec : ba.1 ++ w :: ba.2 = r.verts := splitAtMem_spec r.verts w hwr
  have hnd := splitAtMem_nodup_props r.nodup hwr
  split_ifs with hb ha ha
  · apply LinearForest.ext
    dsimp [applyExtension]
    refine Eq.trans ?_ (Finset.insert_erase hr)
    congr 1
    apply DirPath.ext
    rw [← hspec, hb, ha]
    rfl
  · apply LinearForest.ext
    dsimp [applyExtension]
    set q : DirPath adj := ⟨ba.2, ha, _, _⟩
    have hq_not_er : q ∉ F'.paths.erase r := by
      intro hmem
      rcases Finset.mem_erase.mp hmem with ⟨hqr, hqF⟩
      have hv : q.head ∈ r.verts := by
        rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w q.head_mem)
      exact F'.pairwise_disjoint q hqF r hr hqr q.head_mem hv
    refine Eq.trans ?_ (Finset.insert_erase hr)
    congr 1
    · apply DirPath.ext
      dsimp [DirPath.prependVertex]
      have hspec' : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
          (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 ++
          w :: (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
          (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = r.verts := hspec
      simpa [hb] using hspec'
    · exact Finset.erase_insert hq_not_er
  · apply LinearForest.ext
    dsimp [applyExtension]
    set p : DirPath adj := ⟨ba.1, hb, _, _⟩
    have hp_not_er : p ∉ F'.paths.erase r := by
      intro hmem
      rcases Finset.mem_erase.mp hmem with ⟨hpr, hpF⟩
      have hv : p.head ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ p.head_mem
      exact F'.pairwise_disjoint p hpF r hr hpr p.head_mem hv
    refine Eq.trans ?_ (Finset.insert_erase hr)
    congr 1
    · apply DirPath.ext
      dsimp [DirPath.appendVertex]
      have hspec' : (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
          (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).1 ++
          w :: (splitAtMem (F'.pathOfVertex w (Finset.mem_insert_self w S)).verts w
          (F'.mem_pathOfVertex w (Finset.mem_insert_self w S))).2 = r.verts := hspec
      simpa [ha] using hspec'
    · exact Finset.erase_insert hp_not_er
  · apply LinearForest.ext
    dsimp [applyExtension]
    set p : DirPath adj := ⟨ba.1, hb, _, _⟩
    set q : DirPath adj := ⟨ba.2, ha, _, _⟩
    have hpq : p ≠ q := by
      intro heq
      have hv : p.head ∈ q.verts := heq ▸ p.head_mem
      exact hnd.2.2.2.2 p.head_mem hv
    have hp_not_er : p ∉ insert q (F'.paths.erase r) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with hpeq | hmem'
      · exact hpq hpeq
      · rcases Finset.mem_erase.mp hmem' with ⟨hpr, hpF⟩
        have hv : p.head ∈ r.verts := by rw [← hspec]; exact List.mem_append_left _ p.head_mem
        exact F'.pairwise_disjoint p hpF r hr hpr p.head_mem hv
    have hq_not_er : q ∉ F'.paths.erase r := by
      intro hmem
      rcases Finset.mem_erase.mp hmem with ⟨hqr, hqF⟩
      have hv : q.head ∈ r.verts := by
        rw [← hspec]; exact List.mem_append_right _ (List.mem_cons_of_mem w q.head_mem)
      exact F'.pairwise_disjoint q hqF r hr hqr q.head_mem hv
    refine Eq.trans ?_ (Finset.insert_erase hr)
    congr 1
    · apply DirPath.ext
      exact hspec
    · rw [Finset.erase_insert hp_not_er, Finset.erase_insert hq_not_er]

noncomputable def forestInsertEquiv {m : ℕ} {adj : Fin m → Fin m → Prop} {S : Finset (Fin m)}
    {w : Fin m} (hw : w ∉ S) :
    LinearForest adj (insert w S) ≃ (F : LinearForest adj S) × ForestExtension w F where
  toFun := splitAtVertex hw
  invFun := applyExtension hw
  left_inv := applyExtension_splitAtVertex hw
  right_inv := splitAtVertex_applyExtension hw

noncomputable def prefixStepEquiv {m : ℕ} {adj : Fin m → Fin m → Prop}
    (order : Equiv.Perm (Fin m)) {s : ℕ} (hs : s < m) :
    PrefixForest adj order (s + 1) ≃
      (F : PrefixForest adj order s) × ForestExtension (order ⟨s, hs⟩) F :=
  (LinearForest.cast (prefixSet_succ order hs)).trans
    (forestInsertEquiv (order_not_mem_prefixSet order hs))

end LinearForestDef

section MultisetTransitions

noncomputable def selectOne {β : Type*} : List β → List (β × List β)
  | [] => []
  | x :: xs => (x, xs) :: (selectOne xs).map (fun p => (p.1, x :: p.2))

noncomputable def selectOrderedTwo {β : Type*} (l : List β) : List (β × β × List β) :=
  (selectOne l).flatMap fun p =>
    (selectOne p.2).map fun q => (p.1, q.1, q.2)

theorem selectOne_map {β γ : Type*} (f : β → γ) (l : List β) :
    selectOne (l.map f) = (selectOne l).map (fun p => (f p.1, p.2.map f)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, selectOne, ih, List.map_map]
    congr 1

theorem selectOne_perm {β : Type*} {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    (((selectOne l₁).map (fun p => (p.1, (p.2 : Multiset β)))) : Multiset (β × Multiset β)) =
      ↑((selectOne l₂).map (fun p => (p.1, (p.2 : Multiset β)))) := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ h ih =>
    simp only [selectOne, List.map_cons, ← Multiset.cons_coe]
    rw [Multiset.coe_eq_coe.mpr h]
    congr 1
    have htail := congrArg (Multiset.map (fun p : β × Multiset β => (p.1, x ::ₘ p.2))) ih
    simp only [Multiset.map_coe, List.map_map, Function.comp_def] at htail ⊢
    exact htail
  | swap x y l =>
    simp only [selectOne, List.map_cons, ← Multiset.cons_coe]
    rw [Multiset.cons_swap]
    congr 2
    apply Multiset.coe_eq_coe.mpr
    apply List.Perm.of_eq
    simp only [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    congr 1
    exact Multiset.cons_swap y x (p.2 : Multiset β)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def multisetSelectOne {β : Type*} : Multiset β → Multiset (β × Multiset β) :=
  Quot.lift (fun l => ↑((selectOne l).map (fun p => (p.1, (p.2 : Multiset β)))))
    (fun _ _ h => selectOne_perm h)

noncomputable def multisetSelectTwo {β : Type*} (M : Multiset β) : Multiset (β × β × Multiset β) :=
  (multisetSelectOne M).bind fun p =>
    (multisetSelectOne p.2).map fun q => (p.1, q.1, q.2)

theorem multisetSelectOne_coe {β : Type*} (l : List β) :
    multisetSelectOne (l : Multiset β) =
      ↑((selectOne l).map (fun p => (p.1, (p.2 : Multiset β)))) := rfl

theorem multisetSelectTwo_coe {β : Type*} (l : List β) :
    multisetSelectTwo (l : Multiset β) =
      ↑((selectOrderedTwo l).map (fun p => (p.1, p.2.1, (p.2.2 : Multiset β)))) := by
  unfold multisetSelectTwo selectOrderedTwo
  rw [multisetSelectOne_coe, ← Multiset.map_coe, Multiset.bind_map]
  have hfn : (fun p : β × List β =>
      Multiset.map (fun q => (p.1, q.1, q.2)) (multisetSelectOne (p.2 : Multiset β))) =
      fun p : β × List β =>
        (((selectOne p.2).map (fun q => (p.1, q.1, (q.2 : Multiset β)))) :
          Multiset (β × β × Multiset β)) := by
    funext p
    rw [multisetSelectOne_coe, Multiset.map_coe, List.map_map]
    rfl
  rw [hfn, Multiset.coe_bind, List.map_flatMap]
  congr 1
  simp only [List.map_map, Function.comp_def]

theorem multisetSelectOne_map {β γ : Type*} (f : β → γ) (M : Multiset β) :
    multisetSelectOne (M.map f) =
      (multisetSelectOne M).map (fun p => (f p.1, p.2.map f)) := by
  refine Quotient.inductionOn M fun l => ?_
  change multisetSelectOne ((l.map f : List γ) : Multiset γ) =
    (multisetSelectOne (l : Multiset β)).map (fun p => (f p.1, p.2.map f))
  rw [multisetSelectOne_coe, selectOne_map, multisetSelectOne_coe, Multiset.map_coe,
    List.map_map, List.map_map]
  rfl

theorem multisetSelectTwo_map {β γ : Type*} (f : β → γ) (M : Multiset β) :
    multisetSelectTwo (M.map f) =
      (multisetSelectTwo M).map (fun p => (f p.1, f p.2.1, p.2.2.map f)) := by
  unfold multisetSelectTwo
  rw [multisetSelectOne_map, Multiset.map_bind, Multiset.bind_map]
  congr 1
  funext p
  rw [multisetSelectOne_map, Multiset.map_map, Multiset.map_map]
  rfl

theorem selectOne_mem_spec_list {β : Type*} (l : List β) {x : β} {R : Multiset β}
    (hl : (x, R) ∈ multisetSelectOne (l : Multiset β)) : x ::ₘ R = (l : Multiset β) := by
  induction l generalizing x R with
  | nil =>
    rw [multisetSelectOne_coe] at hl
    simp [selectOne] at hl
  | cons a as ih =>
    rw [multisetSelectOne_coe] at hl
    simp only [selectOne, List.map_cons, List.map_map,
      Multiset.mem_coe, List.mem_cons, List.mem_map] at hl
    rcases hl with heq | ⟨p, hp, heq⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rfl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hsub : p.1 ::ₘ (p.2 : Multiset β) = (as : Multiset β) :=
        ih (by rw [multisetSelectOne_coe]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      change p.1 ::ₘ (a ::ₘ (p.2 : Multiset β)) = a ::ₘ (as : Multiset β)
      rw [Multiset.cons_swap, hsub]

theorem multisetSelectOne_mem_spec {β : Type*} {M : Multiset β} {x : β} {R : Multiset β}
    (h : (x, R) ∈ multisetSelectOne M) : x ::ₘ R = M :=
  Quotient.inductionOn M (fun l hl => selectOne_mem_spec_list l hl) h

theorem multisetSelectTwo_mem_spec {β : Type*} {M : Multiset β} {x y : β} {R : Multiset β}
    (h : (x, y, R) ∈ multisetSelectTwo M) : x ::ₘ y ::ₘ R = M := by
  unfold multisetSelectTwo at h
  rw [Multiset.mem_bind] at h
  rcases h with ⟨p, hp, hq⟩
  rw [Multiset.mem_map] at hq
  rcases hq with ⟨q, hq_mem, hq_eq⟩
  rcases Prod.mk.inj hq_eq with ⟨rfl, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
  have h1 := multisetSelectOne_mem_spec hp
  have h2 := multisetSelectOne_mem_spec hq_mem
  rw [h2, h1]

theorem multisetSelectOne_nodup_list {β : Type*} [DecidableEq β]
    (l : List β) (hl : (l : Multiset β).Nodup) :
    multisetSelectOne (l : Multiset β) =
      (l : Multiset β).map (fun x => (x, (l : Multiset β).erase x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [Multiset.coe_nodup, List.nodup_cons] at hl
    rcases hl with ⟨hx, hxs⟩
    have ih' := ih (Multiset.coe_nodup.mpr hxs)
    have hmap_xs :
        (((selectOne xs).map (fun p => (p.1, (x :: p.2 : Multiset β)))) :
          Multiset (β × Multiset β)) =
        (multisetSelectOne (xs : Multiset β)).map (fun p => (p.1, x ::ₘ p.2)) := by
      rw [multisetSelectOne_coe, Multiset.map_coe, List.map_map]
      rfl
    rw [multisetSelectOne_coe]
    simp only [selectOne, List.map_cons, List.map_map, ← Multiset.cons_coe, Multiset.map_cons]
    dsimp only [Function.comp_def]
    rw [hmap_xs, ih', Multiset.erase_cons_head, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    have hyx : y ≠ x := fun heq => hx (heq ▸ Multiset.mem_coe.mp hy)
    dsimp only [Function.comp_def]
    congr 1
    exact (Multiset.erase_cons_tail _ hyx.symm).symm

theorem multisetSelectOne_nodup {β : Type*} [DecidableEq β] {M : Multiset β} (hnd : M.Nodup) :
    multisetSelectOne M = M.map (fun x => (x, M.erase x)) :=
  Quotient.inductionOn M (fun l hl => multisetSelectOne_nodup_list l hl) hnd

theorem multisetSelectOne_finset {β : Type*} [DecidableEq β] (S : Finset β) :
    multisetSelectOne S.val = S.val.map (fun x => (x, (S.erase x).val)) := by
  simpa [Finset.erase_val] using multisetSelectOne_nodup S.nodup

theorem multisetSelectTwo_finset {β : Type*} [DecidableEq β] (S : Finset β) :
    multisetSelectTwo S.val =
      S.val.bind (fun x => (S.erase x).val.map (fun y => (x, y, ((S.erase x).erase y).val))) := by
  unfold multisetSelectTwo
  rw [multisetSelectOne_finset, Multiset.bind_map]
  congr 1
  funext x
  rw [multisetSelectOne_finset, Multiset.map_map]
  rfl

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


theorem selectOne_coe_eq_map {β : Type*} [DecidableEq β] (l : List β) :
    Multiset.ofList ((selectOne l).map (fun p => (p.1, Multiset.ofList p.2))) =
      (Multiset.ofList l).map (fun x => (x, (Multiset.ofList l).erase x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hmap_xs :
        (((selectOne xs).map (fun p => (p.1, (x :: p.2 : Multiset β)))) :
          Multiset (β × Multiset β)) =
        (Multiset.ofList ((selectOne xs).map (fun p => (p.1, Multiset.ofList p.2)))).map
          (fun p => (p.1, x ::ₘ p.2)) := by
      rw [Multiset.map_coe, List.map_map]; rfl
    simp only [selectOne, List.map_cons, List.map_map, ← Multiset.cons_coe, Multiset.map_cons]
    dsimp only [Function.comp_def]
    rw [hmap_xs, ih, Multiset.erase_cons_head, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    dsimp only [Function.comp_def]
    congr 1
    by_cases hyx : y = x
    · subst hyx; rw [Multiset.erase_cons_head, Multiset.cons_erase hy]
    · exact (Multiset.erase_cons_tail _ (Ne.symm hyx)).symm

theorem multisetSelectOne_eq_map {β : Type*} [DecidableEq β] (M : Multiset β) :
    multisetSelectOne M = M.map (fun x => (x, M.erase x)) :=
  Quotient.inductionOn M selectOne_coe_eq_map

theorem multisetSelectTwo_eq_bind {β : Type*} [DecidableEq β] (M : Multiset β) :
    multisetSelectTwo M =
      M.bind (fun x => (M.erase x).map (fun y => (x, y, (M.erase x).erase y))) := by
  unfold multisetSelectTwo
  rw [multisetSelectOne_eq_map, Multiset.bind_map]
  congr 1; funext x; rw [multisetSelectOne_eq_map, Multiset.map_map]; rfl

noncomputable def rawTransitions {α : Type*} (hInfo tInfo : α → Bool × α) (wH wT : α)
    (M : Multiset (α × α)) : Multiset (Multiset (α × α)) :=
  let remap : α × α → α × α := fun p => ((hInfo p.1).2, (tInfo p.2).2)
  {(wH, wT) ::ₘ M.map remap} +
  ((multisetSelectOne M).filter (fun p => (tInfo p.1.2).1 = true)).map
    (fun p => ((hInfo p.1.1).2, wT) ::ₘ p.2.map remap) +
  ((multisetSelectOne M).filter (fun p => (hInfo p.1.1).1 = true)).map
    (fun p => (wH, (tInfo p.1.2).2) ::ₘ p.2.map remap) +
  ((multisetSelectTwo M).filter
      (fun p => (tInfo p.1.2).1 = true ∧ (hInfo p.2.1.1).1 = true)).map
    (fun p => ((hInfo p.1.1).2, (tInfo p.2.1.2).2) ::ₘ p.2.2.map remap)

theorem mem_rawTransitions {α : Type*} {hInfo tInfo : α → Bool × α} {wH wT : α}
    {M M' : Multiset (α × α)} :
    M' ∈ rawTransitions hInfo tInfo wH wT M ↔
      let remap : α × α → α × α := fun p => ((hInfo p.1).2, (tInfo p.2).2)
      M' = (wH, wT) ::ₘ M.map remap ∨
      (∃ p R, (p, R) ∈ multisetSelectOne M ∧ (tInfo p.2).1 = true ∧
        M' = ((hInfo p.1).2, wT) ::ₘ R.map remap) ∨
      (∃ p R, (p, R) ∈ multisetSelectOne M ∧ (hInfo p.1).1 = true ∧
        M' = (wH, (tInfo p.2).2) ::ₘ R.map remap) ∨
      (∃ p q R, (p, q, R) ∈ multisetSelectTwo M ∧
        (tInfo p.2).1 = true ∧ (hInfo q.1).1 = true ∧
        M' = ((hInfo p.1).2, (tInfo q.2).2) ::ₘ R.map remap) := by
  unfold rawTransitions
  simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, Multiset.mem_filter]
  constructor
  · rintro (((h1 | ⟨⟨p, R⟩, ⟨hpR, hadj⟩, hM'⟩) | ⟨⟨p, R⟩, ⟨hpR, hadj⟩, hM'⟩) |
        ⟨⟨p, q, R⟩, ⟨hpqR, hadj1, hadj2⟩, hM'⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨p, R, hpR, hadj, hM'.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, R, hpR, hadj, hM'.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, q, R, hpqR, hadj1, hadj2, hM'.symm⟩))
  · rintro (h1 | ⟨p, R, hpR, hadj, hM'⟩ | ⟨p, R, hpR, hadj, hM'⟩ |
        ⟨p, q, R, hpqR, hadj1, hadj2, hM'⟩)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr ⟨(p, R), ⟨hpR, hadj⟩, hM'.symm⟩))
    · exact Or.inl (Or.inr ⟨(p, R), ⟨hpR, hadj⟩, hM'.symm⟩)
    · exact Or.inr ⟨(p, q, R), ⟨hpqR, hadj1, hadj2⟩, hM'.symm⟩

end MultisetTransitions

section DirectedSignatureQuotient

structure DirSigSchedule {m : ℕ} (adj : Fin m → Fin m → Prop)
    (order : Equiv.Perm (Fin m)) (α : Type*) where
  headSig : ℕ → Fin m → α
  tailSig : ℕ → Fin m → α
  stepHead : ℕ → α → Bool × α
  stepTail : ℕ → α → Bool × α
  newHead : ℕ → α
  newTail : ℕ → α
  adjHead_spec : ∀ s (hs : s < m), ∀ u ∈ prefixSet order s,
    (stepHead s (headSig s u)).1 = true ↔ adj (order ⟨s, hs⟩) u
  adjTail_spec : ∀ s (hs : s < m), ∀ u ∈ prefixSet order s,
    (stepTail s (tailSig s u)).1 = true ↔ adj u (order ⟨s, hs⟩)
  nextHead_spec : ∀ s (_ : s < m), ∀ u ∈ prefixSet order s,
    (stepHead s (headSig s u)).2 = headSig (s + 1) u
  nextTail_spec : ∀ s (_ : s < m), ∀ u ∈ prefixSet order s,
    (stepTail s (tailSig s u)).2 = tailSig (s + 1) u
  newHead_spec : ∀ s (hs : s < m), headSig (s + 1) (order ⟨s, hs⟩) = newHead s
  newTail_spec : ∀ s (hs : s < m), tailSig (s + 1) (order ⟨s, hs⟩) = newTail s

noncomputable def forestProj {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : DirSigSchedule adj order α) (s : ℕ) (F : PrefixForest adj order s) :
    Multiset (α × α) :=
  F.paths.val.map (fun p => (sched.headSig s p.head, sched.tailSig s p.tail))

noncomputable def forestCount {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} [DecidableEq α]
    (sched : DirSigSchedule adj order α) (s : ℕ) (M : Multiset (α × α)) : ℕ :=
  Fintype.card {F : PrefixForest adj order s // forestProj sched s F = M}

theorem count_map_filter_finset {β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (P : β → Prop) [DecidablePred P] (g : β → γ) (c : γ) :
    ((S.val.filter P).map g).count c =
      Fintype.card {x : β // x ∈ S ∧ P x ∧ g x = c} := by
  classical
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map, Multiset.filter_filter]
  dsimp only [Function.comp_def]
  have h1 : (S.val.filter (fun x => c = g x ∧ P x)).card =
      (S.filter (fun x => c = g x ∧ P x)).card := rfl
  rw [h1, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ =>
        ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.2, (Finset.mem_filter.mp hx).2.1.symm⟩
      invFun := fun ⟨x, hx1, hx2, hx3⟩ => ⟨x, Finset.mem_filter.mpr ⟨hx1, hx3.symm, hx2⟩⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

theorem bind_erase_eq_offDiag {β : Type*} [DecidableEq β] (S : Finset β) :
    S.val.bind (fun x => (S.erase x).val.map (fun y => (x, y))) = S.offDiag.val := by
  apply (Multiset.Nodup.ext ?_ S.offDiag.nodup).mpr
  · intro xy
    simp only [Multiset.mem_bind, Multiset.mem_map, Finset.mem_val, Finset.mem_erase, Finset.mem_offDiag]
    exact ⟨fun ⟨x, hx, y, ⟨hyx, hy⟩, heq⟩ => by subst heq; exact ⟨hx, hy, hyx.symm⟩,
      fun ⟨hx, hy, hxy⟩ => ⟨xy.1, hx, xy.2, ⟨hxy.symm, hy⟩, rfl⟩⟩
  · rw [Multiset.nodup_bind]
    refine ⟨fun x _ => (S.erase x).nodup.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    rcases Multiset.nodup_iff_pairwise.mp S.nodup with ⟨l, hl, hpl⟩
    refine ⟨l, hl, hpl.imp fun hne => ?_⟩
    dsimp only [Function.onFun]; rw [Multiset.disjoint_left]
    intro xy h1 h2; rw [Multiset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm

theorem fiber_card_eq_rawTransitions_count {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : DirSigSchedule adj order α) {s : ℕ} (hs : s < m)
    (F : PrefixForest adj order s) (M' : Multiset (α × α)) :
    Fintype.card {ext : ForestExtension (order ⟨s, hs⟩) F //
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, ext⟩) = M'} =
      (rawTransitions (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s)
        (forestProj sched s F)).count M' := by
  classical
  set w := order ⟨s, hs⟩
  let hw := order_not_mem_prefixSet order hs
  let hInfo := sched.stepHead s; let tInfo := sched.stepTail s
  let wH := sched.newHead s; let wT := sched.newTail s
  let remap : α × α → α × α := fun p => ((hInfo p.1).2, (tInfo p.2).2)
  let sigPairS : DirPath adj → α × α := fun p => (sched.headSig s p.head, sched.tailSig s p.tail)
  let sigPairNext : DirPath adj → α × α :=
    fun p => (sched.headSig (s + 1) p.head, sched.tailSig (s + 1) p.tail)
  have hmap_sub : ∀ T : Finset (DirPath adj), T ⊆ F.paths →
      T.val.map sigPairNext = (T.val.map sigPairS).map remap := by
    intro T hT; rw [Multiset.map_map]; apply Multiset.map_congr rfl; intro r hr
    exact Prod.ext (sched.nextHead_spec s hs r.head (F.subset_verts r (hT hr) r.head r.head_mem)).symm
      (sched.nextTail_spec s hs r.tail (F.subset_verts r (hT hr) r.tail r.tail_mem)).symm
  have hproj_iso :
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, .isolated⟩) =
        (wH, wT) ::ₘ (forestProj sched s F).map remap := by
    unfold forestProj prefixStepEquiv; dsimp [LinearForest.cast, forestInsertEquiv, applyExtension]
    have hnm : DirPath.singleton adj w ∉ F.paths.val := fun h =>
      F.not_mem_of_not_mem_set hw h (by simp [DirPath.singleton, w])
    rw [Multiset.ndinsert_of_notMem hnm, Multiset.map_cons]
    exact congrArg₂ (· ::ₘ ·) (Prod.ext (sched.newHead_spec s hs) (sched.newTail_spec s hs))
      (hmap_sub F.paths Finset.Subset.rfl)
  have hproj_app : ∀ (p : DirPath adj) (hp : p ∈ F.paths) (hadj : adj p.tail w),
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, .append p hp hadj⟩) =
        ((hInfo (sched.headSig s p.head)).2, wT) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) := by
    intro p hp hadj; unfold forestProj prefixStepEquiv; dsimp [LinearForest.cast, forestInsertEquiv, applyExtension]
    set p' := p.appendVertex w (F.not_mem_of_not_mem_set hw hp) hadj
    have hnm : p' ∉ F.paths.val.erase p := fun h =>
      F.not_mem_of_not_mem_set hw (Multiset.mem_of_mem_erase h) (by simp [p', DirPath.appendVertex, w])
    rw [Multiset.ndinsert_of_notMem hnm, Multiset.map_cons]
    exact congrArg₂ (· ::ₘ ·) (Prod.ext (by simp [p', hInfo, (sched.nextHead_spec s hs p.head (F.subset_verts p hp p.head p.head_mem)).symm])
      (by simp [p', wT, w, sched.newTail_spec s hs])) (hmap_sub _ (Finset.erase_subset p F.paths))
  have hproj_pre : ∀ (p : DirPath adj) (hp : p ∈ F.paths) (hadj : adj w p.head),
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, .prepend p hp hadj⟩) =
        (wH, (tInfo (sched.tailSig s p.tail)).2) ::ₘ
          (((F.paths.erase p).val.map sigPairS).map remap) := by
    intro p hp hadj; unfold forestProj prefixStepEquiv; dsimp [LinearForest.cast, forestInsertEquiv, applyExtension]
    set p' := DirPath.prependVertex w p (F.not_mem_of_not_mem_set hw hp) hadj
    have hnm : p' ∉ F.paths.val.erase p := fun h =>
      F.not_mem_of_not_mem_set hw (Multiset.mem_of_mem_erase h) (by simp [p', DirPath.prependVertex, w])
    rw [Multiset.ndinsert_of_notMem hnm, Multiset.map_cons]
    exact congrArg₂ (· ::ₘ ·) (Prod.ext (by simp [p', wH, w, sched.newHead_spec s hs])
      (by simp [p', tInfo, (sched.nextTail_spec s hs p.tail (F.subset_verts p hp p.tail p.tail_mem)).symm]))
      (hmap_sub _ (Finset.erase_subset p F.paths))
  have hproj_mrg : ∀ (p q : DirPath adj) (hp : p ∈ F.paths) (hq : q ∈ F.paths) (hne : p ≠ q)
      (hpw : adj p.tail w) (hwq : adj w q.head),
      forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, .merge p q hp hq hne hpw hwq⟩) =
        ((hInfo (sched.headSig s p.head)).2, (tInfo (sched.tailSig s q.tail)).2) ::ₘ
          ((((F.paths.erase p).erase q).val.map sigPairS).map remap) := by
    intro p q hp hq hne hpw hwq; unfold forestProj prefixStepEquiv; dsimp [LinearForest.cast, forestInsertEquiv, applyExtension]
    set pq' := p.mergeThrough q w (F.pairwise_disjoint p hp q hq hne)
      (F.not_mem_of_not_mem_set hw hp) (F.not_mem_of_not_mem_set hw hq) hpw hwq
    have hnm : pq' ∉ (F.paths.val.erase p).erase q := fun h =>
      F.not_mem_of_not_mem_set hw (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h)) (by simp [pq', DirPath.mergeThrough, w])
    rw [Multiset.ndinsert_of_notMem hnm, Multiset.map_cons]
    exact congrArg₂ (· ::ₘ ·)
      (Prod.ext (by simp [pq', hInfo, (sched.nextHead_spec s hs p.head (F.subset_verts p hp p.head p.head_mem)).symm])
        (by simp [pq', tInfo, (sched.nextTail_spec s hs q.tail (F.subset_verts q hq q.tail q.tail_mem)).symm]))
      (hmap_sub _ (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)))
  have hlhs :
      Fintype.card {ext : ForestExtension w F //
        forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, ext⟩) = M'} =
      Fintype.card {u : Unit // (wH, wT) ::ₘ (forestProj sched s F).map remap = M'} +
      Fintype.card {p : DirPath adj // p ∈ F.paths ∧ adj p.tail w ∧
        ((hInfo (sched.headSig s p.head)).2, wT) ::ₘ (((F.paths.erase p).val.map sigPairS).map remap) = M'} +
      Fintype.card {p : DirPath adj // p ∈ F.paths ∧ adj w p.head ∧
        (wH, (tInfo (sched.tailSig s p.tail)).2) ::ₘ (((F.paths.erase p).val.map sigPairS).map remap) = M'} +
      Fintype.card {pq : DirPath adj × DirPath adj //
        pq.1 ∈ F.paths ∧ pq.2 ∈ F.paths ∧ pq.1 ≠ pq.2 ∧ adj pq.1.tail w ∧ adj w pq.2.head ∧
        ((hInfo (sched.headSig s pq.1.head)).2, (tInfo (sched.tailSig s pq.2.tail)).2) ::ₘ
          ((((F.paths.erase pq.1).erase pq.2).val.map sigPairS).map remap) = M'} := by
    let eSub : {ext : ForestExtension w F //
        forestProj sched (s + 1) ((prefixStepEquiv order hs).symm ⟨F, ext⟩) = M'} ≃
        ({u : Unit // (wH, wT) ::ₘ (forestProj sched s F).map remap = M'} ⊕
         ({p : DirPath adj // p ∈ F.paths ∧ adj p.tail w ∧
           ((hInfo (sched.headSig s p.head)).2, wT) ::ₘ (((F.paths.erase p).val.map sigPairS).map remap) = M'} ⊕
          ({p : DirPath adj // p ∈ F.paths ∧ adj w p.head ∧
            (wH, (tInfo (sched.tailSig s p.tail)).2) ::ₘ (((F.paths.erase p).val.map sigPairS).map remap) = M'} ⊕
           {pq : DirPath adj × DirPath adj //
             pq.1 ∈ F.paths ∧ pq.2 ∈ F.paths ∧ pq.1 ≠ pq.2 ∧ adj pq.1.tail w ∧ adj w pq.2.head ∧
             ((hInfo (sched.headSig s pq.1.head)).2, (tInfo (sched.tailSig s pq.2.tail)).2) ::ₘ
               ((((F.paths.erase pq.1).erase pq.2).val.map sigPairS).map remap) = M'}))) :=
      { toFun := fun ⟨ext, hext⟩ => match ext with
          | .isolated => Sum.inl ⟨(), hproj_iso.symm.trans hext⟩
          | .append p hp hadj => Sum.inr (Sum.inl ⟨p, hp, hadj, (hproj_app p hp hadj).symm.trans hext⟩)
          | .prepend p hp hadj => Sum.inr (Sum.inr (Sum.inl ⟨p, hp, hadj, (hproj_pre p hp hadj).symm.trans hext⟩))
          | .merge p q hp hq hne hpw hwq =>
              Sum.inr (Sum.inr (Sum.inr ⟨(p, q), hp, hq, hne, hpw, hwq, (hproj_mrg p q hp hq hne hpw hwq).symm.trans hext⟩))
        invFun := fun
          | Sum.inl ⟨(), h⟩ => ⟨.isolated, hproj_iso.trans h⟩
          | Sum.inr (Sum.inl ⟨p, hp, hadj, h⟩) => ⟨.append p hp hadj, (hproj_app p hp hadj).trans h⟩
          | Sum.inr (Sum.inr (Sum.inl ⟨p, hp, hadj, h⟩)) => ⟨.prepend p hp hadj, (hproj_pre p hp hadj).trans h⟩
          | Sum.inr (Sum.inr (Sum.inr ⟨(p, q), hp, hq, hne, hpw, hwq, h⟩)) =>
              ⟨.merge p q hp hq hne hpw hwq, (hproj_mrg p q hp hq hne hpw hwq).trans h⟩
        left_inv := fun ⟨ext, _⟩ => by cases ext <;> rfl
        right_inv := fun x => by rcases x with ⟨⟨⟩, _⟩ | ⟨p, _, _, _⟩ | ⟨p, _, _, _⟩ | ⟨⟨p, q⟩, _, _, _, _, _, _⟩ <;> rfl }
    rw [Fintype.card_congr eSub, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; omega
  rw [hlhs]; unfold rawTransitions; simp only [Multiset.count_add]
  have h1 : Fintype.card {u : Unit // (wH, wT) ::ₘ (forestProj sched s F).map remap = M'} =
      ({(wH, wT) ::ₘ (forestProj sched s F).map remap} : Multiset (Multiset (α × α))).count M' := by
    by_cases h : (wH, wT) ::ₘ (forestProj sched s F).map remap = M'
    · subst h; simp
    · rw [Multiset.count_singleton, ite_eq_right_iff.mpr (fun h' => False.elim (h h'.symm))]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, heq⟩ => h heq⟩
  have h2 : Fintype.card {p : DirPath adj // p ∈ F.paths ∧ adj p.tail w ∧
      ((hInfo (sched.headSig s p.head)).2, wT) ::ₘ (((F.paths.erase p).val.map sigPairS).map remap) = M'} =
      (((multisetSelectOne (forestProj sched s F)).filter (fun p => (tInfo p.1.2).1 = true)).map
        (fun p => ((hInfo p.1.1).2, wT) ::ₘ p.2.map remap)).count M' := by
    rw [forestProj, multisetSelectOne_map, multisetSelectOne_finset, Multiset.map_map, Multiset.filter_map, Multiset.map_map]
    dsimp only [Function.comp_def]
    rw [count_map_filter_finset F.paths (fun p => (tInfo (sched.tailSig s p.tail)).1 = true)
      (fun p => ((hInfo (sched.headSig s p.head)).2, wT) ::ₘ (((F.paths.erase p).val.map sigPairS).map remap)) M']
    exact Fintype.card_congr
      { toFun := fun ⟨p, hp, hadj, heq⟩ => ⟨p, hp, (sched.adjTail_spec s hs p.tail (F.subset_verts p hp p.tail p.tail_mem)).mpr hadj, heq⟩
        invFun := fun ⟨p, hp, hadj, heq⟩ => ⟨p, hp, (sched.adjTail_spec s hs p.tail (F.subset_verts p hp p.tail p.tail_mem)).mp hadj, heq⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h3 : Fintype.card {p : DirPath adj // p ∈ F.paths ∧ adj w p.head ∧
      (wH, (tInfo (sched.tailSig s p.tail)).2) ::ₘ (((F.paths.erase p).val.map sigPairS).map remap) = M'} =
      (((multisetSelectOne (forestProj sched s F)).filter (fun p => (hInfo p.1.1).1 = true)).map
        (fun p => (wH, (tInfo p.1.2).2) ::ₘ p.2.map remap)).count M' := by
    rw [forestProj, multisetSelectOne_map, multisetSelectOne_finset, Multiset.map_map, Multiset.filter_map, Multiset.map_map]
    dsimp only [Function.comp_def]
    rw [count_map_filter_finset F.paths (fun p => (hInfo (sched.headSig s p.head)).1 = true)
      (fun p => (wH, (tInfo (sched.tailSig s p.tail)).2) ::ₘ (((F.paths.erase p).val.map sigPairS).map remap)) M']
    exact Fintype.card_congr
      { toFun := fun ⟨p, hp, hadj, heq⟩ => ⟨p, hp, (sched.adjHead_spec s hs p.head (F.subset_verts p hp p.head p.head_mem)).mpr hadj, heq⟩
        invFun := fun ⟨p, hp, hadj, heq⟩ => ⟨p, hp, (sched.adjHead_spec s hs p.head (F.subset_verts p hp p.head p.head_mem)).mp hadj, heq⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h4 : Fintype.card {pq : DirPath adj × DirPath adj //
      pq.1 ∈ F.paths ∧ pq.2 ∈ F.paths ∧ pq.1 ≠ pq.2 ∧ adj pq.1.tail w ∧ adj w pq.2.head ∧
      ((hInfo (sched.headSig s pq.1.head)).2, (tInfo (sched.tailSig s pq.2.tail)).2) ::ₘ
        ((((F.paths.erase pq.1).erase pq.2).val.map sigPairS).map remap) = M'} =
      (((multisetSelectTwo (forestProj sched s F)).filter
          (fun p => (tInfo p.1.2).1 = true ∧ (hInfo p.2.1.1).1 = true)).map
        (fun p => ((hInfo p.1.1).2, (tInfo p.2.1.2).2) ::ₘ p.2.2.map remap)).count M' := by
    have hsel2 : multisetSelectTwo (forestProj sched s F) =
        F.paths.offDiag.val.map (fun pq => (sigPairS pq.1, sigPairS pq.2, ((F.paths.erase pq.1).erase pq.2).val.map sigPairS)) := by
      rw [forestProj, multisetSelectTwo_map, multisetSelectTwo_finset, ← bind_erase_eq_offDiag,
        Multiset.map_bind, Multiset.map_bind]
      congr 1; funext p; rw [Multiset.map_map, Multiset.map_map]; rfl
    rw [hsel2, Multiset.filter_map, Multiset.map_map]; dsimp only [Function.comp_def]
    rw [count_map_filter_finset F.paths.offDiag
      (fun pq => (tInfo (sched.tailSig s pq.1.tail)).1 = true ∧ (hInfo (sched.headSig s pq.2.head)).1 = true)
      (fun pq => ((hInfo (sched.headSig s pq.1.head)).2, (tInfo (sched.tailSig s pq.2.tail)).2) ::ₘ
        ((((F.paths.erase pq.1).erase pq.2).val.map sigPairS).map remap)) M']
    exact Fintype.card_congr
      { toFun := fun ⟨pq, hp, hq, hne, hpw, hwq, heq⟩ =>
          ⟨pq, Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩,
            ⟨(sched.adjTail_spec s hs pq.1.tail (F.subset_verts pq.1 hp pq.1.tail pq.1.tail_mem)).mpr hpw,
             (sched.adjHead_spec s hs pq.2.head (F.subset_verts pq.2 hq pq.2.head pq.2.head_mem)).mpr hwq⟩, heq⟩
        invFun := fun ⟨pq, hmem, ⟨hpw, hwq⟩, heq⟩ =>
          let ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hmem
          ⟨pq, hp, hq, hne,
            (sched.adjTail_spec s hs pq.1.tail (F.subset_verts pq.1 hp pq.1.tail pq.1.tail_mem)).mp hpw,
            (sched.adjHead_spec s hs pq.2.head (F.subset_verts pq.2 hq pq.2.head pq.2.head_mem)).mp hwq, heq⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [h1, h2, h3, h4]

noncomputable def stepDist {α : Type*} [DecidableEq α]
    (hInfo tInfo : α → Bool × α) (wH wT : α)
    (dist : Multiset (α × α) →₀ ℕ) : Multiset (α × α) →₀ ℕ :=
  dist.sum fun M c => c • (rawTransitions hInfo tInfo wH wT M).toFinsupp

theorem stepDist_apply {α : Type*} [DecidableEq α]
    (hInfo tInfo : α → Bool × α) (wH wT : α)
    (dist : Multiset (α × α) →₀ ℕ) (M' : Multiset (α × α)) :
    stepDist hInfo tInfo wH wT dist M' =
      ∑ M ∈ dist.support, dist M * (rawTransitions hInfo tInfo wH wT M).count M' := by
  unfold stepDist; rw [Finsupp.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => by simp [Multiset.toFinsupp_apply])

noncomputable def unprunedDP {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} [DecidableEq α] (sched : DirSigSchedule adj order α) : ℕ → (Multiset (α × α) →₀ ℕ)
  | 0 => Finsupp.single 0 1
  | s + 1 => stepDist (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) (unprunedDP sched s)

theorem sigma_subtype_eq {A : Type*} {B : A → Type*} {P : (a : A) → B a → Prop}
    {q p : (a : A) × B a} (hq : q = p) (h1 : P q.1 q.2) (h2 : P p.1 p.2) :
    (⟨q.1, ⟨q.2, h1⟩⟩ : (a : A) × {b : B a // P a b}) = ⟨p.1, ⟨p.2, h2⟩⟩ := by subst hq; rfl

theorem unprunedDP_eq_forestCount {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α] (sched : DirSigSchedule adj order α) :
    ∀ s ≤ m, ∀ M : Multiset (α × α), unprunedDP sched s M = forestCount sched s M := by
  intro s hs
  induction s with
  | zero =>
    intro M; unfold unprunedDP forestCount
    have hproj0 : ∀ F : PrefixForest adj order 0, forestProj sched 0 F = 0 := fun F => by
      have hp : F.paths = ∅ := congrArg LinearForest.paths (LinearForest.eq_empty (LinearForest.cast (prefixSet_zero order) F))
      simp [forestProj, hp]
    have huniv0 : ∀ F : PrefixForest adj order 0,
        F = (LinearForest.cast (prefixSet_zero order)).symm (LinearForest.empty adj) := fun F =>
      (LinearForest.cast (prefixSet_zero order)).injective (by simp [LinearForest.eq_empty])
    by_cases hM : M = 0
    · subst hM; rw [Finsupp.single_eq_same]
      let huniq : Unique {F : PrefixForest adj order 0 // forestProj sched 0 F = 0} :=
        ⟨⟨(LinearForest.cast (prefixSet_zero order)).symm (LinearForest.empty adj), hproj0 _⟩, fun ⟨F, _⟩ => Subtype.ext (huniv0 F)⟩
      exact (@Fintype.card_unique _ huniq _).symm
    · rw [Finsupp.single_eq_of_ne hM]; symm
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨F, hF⟩ => hM (hF.symm.trans (hproj0 F))⟩
  | succ s ih =>
    have hs_lt : s < m := Nat.lt_of_succ_le hs; have ih' := ih (Nat.le_of_lt hs_lt)
    intro M'; unfold unprunedDP; rw [stepDist_apply]
    have hcard_next : forestCount sched (s + 1) M' = ∑ F : PrefixForest adj order s,
        (rawTransitions (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) (forestProj sched s F)).count M' := by
      unfold forestCount
      let eSig : {F' : PrefixForest adj order (s + 1) // forestProj sched (s + 1) F' = M'} ≃
          Σ F : PrefixForest adj order s,
            {ext : ForestExtension (order ⟨s, hs_lt⟩) F //
              forestProj sched (s + 1) ((prefixStepEquiv order hs_lt).symm ⟨F, ext⟩) = M'} :=
        { toFun := fun ⟨F', hF'⟩ => let p := prefixStepEquiv order hs_lt F'; ⟨p.1, ⟨p.2, by simpa [p] using hF'⟩⟩
          invFun := fun ⟨F, ext, hext⟩ => ⟨(prefixStepEquiv order hs_lt).symm ⟨F, ext⟩, hext⟩
          left_inv := fun ⟨F', _⟩ => Subtype.ext (Equiv.symm_apply_apply _ F')
          right_inv := fun ⟨F, ext, hext⟩ => by
            dsimp only
            exact sigma_subtype_eq (P := fun F ext => forestProj sched (s + 1) ((prefixStepEquiv order hs_lt).symm ⟨F, ext⟩) = M')
              (Equiv.apply_symm_apply (prefixStepEquiv order hs_lt) ⟨F, ext⟩) _ hext }
      rw [Fintype.card_congr eSig, Fintype.card_sigma]
      exact Finset.sum_congr rfl (fun F _ => fiber_card_eq_rawTransitions_count sched hs_lt F M')
    rw [hcard_next]
    let img : Finset (Multiset (α × α)) := Finset.univ.image (forestProj sched s)
    have hfib : (∑ F : PrefixForest adj order s,
        (rawTransitions (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) (forestProj sched s F)).count M') =
        ∑ M ∈ img, forestCount sched s M *
          (rawTransitions (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) M).count M' := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := forestProj sched s) (fun F _ => Finset.mem_image_of_mem _ (Finset.mem_univ F))]
      apply Finset.sum_congr rfl; intro M _
      rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]), Finset.sum_const, smul_eq_mul]
      congr 1; unfold forestCount; rw [Fintype.card_subtype]
    rw [hfib]
    have hsupp_sub : (unprunedDP sched s).support ⊆ img := by
      intro M hM; have hne := Finsupp.mem_support_iff.mp hM; rw [ih' M] at hne
      rcases Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne) with ⟨⟨F, hF⟩⟩
      exact Finset.mem_image.mpr ⟨F, Finset.mem_univ F, hF⟩
    rw [Finset.sum_congr rfl (fun M _ => by rw [ih' M])]
    exact Finset.sum_subset hsupp_sub (fun M _ hnot => by rw [← ih' M, Finsupp.notMem_support_iff.mp hnot, zero_mul])

end DirectedSignatureQuotient

section DirectedDeadStatePruning

noncomputable def AllSigsInImage {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : DirSigSchedule adj order α) (s : ℕ) (M : Multiset (α × α)) : Prop :=
  ∀ p ∈ M, (∃ u ∈ prefixSet order s, sched.headSig s u = p.1) ∧ (∃ v ∈ prefixSet order s, sched.tailSig s v = p.2)

theorem allSigsInImage_forestProj {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} (sched : DirSigSchedule adj order α) (s : ℕ)
    (F : PrefixForest adj order s) : AllSigsInImage sched s (forestProj sched s F) := by
  intro pair hpair; unfold forestProj at hpair; rw [Multiset.mem_map] at hpair
  rcases hpair with ⟨p, hp, rfl⟩
  exact ⟨⟨p.head, F.subset_verts p hp p.head p.head_mem, rfl⟩, ⟨p.tail, F.subset_verts p hp p.tail p.tail_mem, rfl⟩⟩

theorem allSigsInImage_of_unprunedDP_ne_zero {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : DirSigSchedule adj order α) {s : ℕ} (hs : s ≤ m) {M : Multiset (α × α)}
    (hne : unprunedDP sched s M ≠ 0) : AllSigsInImage sched s M := by
  rw [unprunedDP_eq_forestCount sched s hs M] at hne
  rcases Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne) with ⟨⟨F, hF⟩⟩
  exact hF ▸ allSigsInImage_forestProj sched s F

theorem allSigsInImage_step {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} (sched : DirSigSchedule adj order α) {s : ℕ} (hs : s < m)
    {M M' : Multiset (α × α)} (himg : AllSigsInImage sched s M)
    (hstep : M' ∈ rawTransitions (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) M) :
    AllSigsInImage sched (s + 1) M' := by
  have hsh : ∀ {a}, (∃ u ∈ prefixSet order s, sched.headSig s u = a) →
      ∃ u ∈ prefixSet order (s + 1), sched.headSig (s + 1) u = (sched.stepHead s a).2 := by
    rintro a ⟨u, hu, rfl⟩; exact ⟨u, by rw [prefixSet_succ order hs]; exact Finset.mem_insert_of_mem hu, (sched.nextHead_spec s hs u hu).symm⟩
  have hst : ∀ {a}, (∃ u ∈ prefixSet order s, sched.tailSig s u = a) →
      ∃ u ∈ prefixSet order (s + 1), sched.tailSig (s + 1) u = (sched.stepTail s a).2 := by
    rintro a ⟨u, hu, rfl⟩; exact ⟨u, by rw [prefixSet_succ order hs]; exact Finset.mem_insert_of_mem hu, (sched.nextTail_spec s hs u hu).symm⟩
  have hnh : ∃ u ∈ prefixSet order (s + 1), sched.headSig (s + 1) u = sched.newHead s :=
    ⟨order ⟨s, hs⟩, by rw [prefixSet_succ order hs]; exact Finset.mem_insert_self _ _, sched.newHead_spec s hs⟩
  have hnt : ∃ u ∈ prefixSet order (s + 1), sched.tailSig (s + 1) u = sched.newTail s :=
    ⟨order ⟨s, hs⟩, by rw [prefixSet_succ order hs]; exact Finset.mem_insert_self _ _, sched.newTail_spec s hs⟩
  have hrem : ∀ R : Multiset (α × α), (∀ p ∈ R, p ∈ M) →
      ∀ pair ∈ R.map (fun p => ((sched.stepHead s p.1).2, (sched.stepTail s p.2).2)),
        (∃ u ∈ prefixSet order (s + 1), sched.headSig (s + 1) u = pair.1) ∧
        (∃ v ∈ prefixSet order (s + 1), sched.tailSig (s + 1) v = pair.2) := by
    intro R hR pair hpair; rw [Multiset.mem_map] at hpair; rcases hpair with ⟨p, hpR, rfl⟩
    exact ⟨hsh (himg p (hR p hpR)).1, hst (himg p (hR p hpR)).2⟩
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, _, rfl⟩ | ⟨p, R, hpR, _, rfl⟩ | ⟨p, q, R, hpqR, _, _, rfl⟩
  · intro pair hpair; rcases Multiset.mem_cons.mp hpair with rfl | hr
    · exact ⟨hnh, hnt⟩
    · exact hrem M (fun _ h => h) pair hr
  · have hEq := multisetSelectOne_mem_spec hpR
    intro pair hpair; rcases Multiset.mem_cons.mp hpair with rfl | hr
    · exact ⟨hsh (himg p (hEq ▸ Multiset.mem_cons_self p R)).1, hnt⟩
    · exact hrem R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx) pair hr
  · have hEq := multisetSelectOne_mem_spec hpR
    intro pair hpair; rcases Multiset.mem_cons.mp hpair with rfl | hr
    · exact ⟨hnh, hst (himg p (hEq ▸ Multiset.mem_cons_self p R)).2⟩
    · exact hrem R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx) pair hr
  · have hEq := multisetSelectTwo_mem_spec hpqR
    intro pair hpair; rcases Multiset.mem_cons.mp hpair with rfl | hr
    · exact ⟨hsh (himg p (hEq ▸ Multiset.mem_cons_self p _)).1,
        hst (himg q (hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self q R))).2⟩
    · exact hrem R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)) pair hr

inductive CanReach {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : DirSigSchedule adj order α) (termValid : Multiset (α × α) → Prop) : ℕ → Multiset (α × α) → Prop where
  | done (M : Multiset (α × α)) : termValid M → CanReach sched termValid m M
  | step (s : ℕ) (hs : s < m) (M M' : Multiset (α × α)) :
      M' ∈ rawTransitions (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) M →
      CanReach sched termValid (s + 1) M' → CanReach sched termValid s M

noncomputable def filterDist {α : Type*} [DecidableEq α]
    (keep : Multiset (α × α) → Bool) (d : Multiset (α × α) →₀ ℕ) : Multiset (α × α) →₀ ℕ :=
  d.filter (fun M => keep M = true)

theorem filterDist_apply {α : Type*} [DecidableEq α]
    (keep : Multiset (α × α) → Bool) (d : Multiset (α × α) →₀ ℕ) (M : Multiset (α × α)) :
    filterDist keep d M = if keep M = true then d M else 0 := Finsupp.filter_apply _ d M

noncomputable def prunedDP {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)}
    {α : Type*} [DecidableEq α] (sched : DirSigSchedule adj order α)
    (keep : ℕ → Multiset (α × α) → Bool) : ℕ → (Multiset (α × α) →₀ ℕ)
  | 0 => filterDist (keep 0) (Finsupp.single 0 1)
  | s + 1 => filterDist (keep (s + 1))
      (stepDist (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) (prunedDP sched keep s))

theorem stepDist_mono {α : Type*} [DecidableEq α] (hInfo tInfo : α → Bool × α) (wH wT : α)
    {d₁ d₂ : Multiset (α × α) →₀ ℕ} (hle : ∀ M, d₁ M ≤ d₂ M) (M' : Multiset (α × α)) :
    stepDist hInfo tInfo wH wT d₁ M' ≤ stepDist hInfo tInfo wH wT d₂ M' := by
  rw [stepDist_apply, stepDist_apply]
  have hsub : d₁.support ⊆ d₂.support := fun M hM =>
    Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hM; have := hle M; omega)
  exact le_trans (Finset.sum_le_sum fun M _ => Nat.mul_le_mul_right _ (hle M)) (Finset.sum_le_sum_of_subset hsub)

theorem prunedDP_le_unprunedDP {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : DirSigSchedule adj order α) (keep : ℕ → Multiset (α × α) → Bool) :
    ∀ s M, prunedDP sched keep s M ≤ unprunedDP sched s M := by
  intro s; induction s with
  | zero => intro M; unfold prunedDP unprunedDP; rw [filterDist_apply]; split_ifs <;> omega
  | succ s ih =>
    intro M'; unfold prunedDP unprunedDP; rw [filterDist_apply]
    split_ifs
    · exact stepDist_mono _ _ _ _ ih M'
    · exact Nat.zero_le _

theorem prunedDP_eq_unprunedDP_of_canReach {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : DirSigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (keep : ℕ → Multiset (α × α) → Bool)
    (hkeep : ∀ s ≤ m, ∀ M, AllSigsInImage sched s M → CanReach sched termValid s M → keep s M = true) :
    ∀ s ≤ m, ∀ M, AllSigsInImage sched s M → CanReach sched termValid s M →
      prunedDP sched keep s M = unprunedDP sched s M := by
  intro s hs; induction s with
  | zero => intro M himg hr; unfold prunedDP unprunedDP; rw [filterDist_apply]; simp [hkeep 0 hs M himg hr]
  | succ s ih =>
    have hs_lt : s < m := Nat.lt_of_succ_le hs; have ih' := ih (Nat.le_of_lt hs_lt)
    intro M' himg' hr'; unfold prunedDP unprunedDP; rw [filterDist_apply]
    simp only [hkeep (s + 1) hs M' himg' hr', ↓reduceIte]; rw [stepDist_apply, stepDist_apply]
    have hsub : (prunedDP sched keep s).support ⊆ (unprunedDP sched s).support := fun M hM =>
      Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hM; have := prunedDP_le_unprunedDP sched keep s M; omega)
    rw [Finset.sum_subset hsub (fun M _ hnot => by rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
    apply Finset.sum_congr rfl; intro M hM
    by_cases hc : (rawTransitions (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) M).count M' = 0
    · simp [hc]
    · rw [ih' M (allSigsInImage_of_unprunedDP_ne_zero sched (Nat.le_of_lt hs_lt) (Finsupp.mem_support_iff.mp hM))
        (CanReach.step s hs_lt M M' (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)) hr')]

theorem prunedDP_terminal_eq_forestCount {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} [DecidableEq α]
    (sched : DirSigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (keep : ℕ → Multiset (α × α) → Bool)
    (hkeep : ∀ s ≤ m, ∀ M, AllSigsInImage sched s M → CanReach sched termValid s M → keep s M = true)
    (M : Multiset (α × α)) (hM : termValid M) : prunedDP sched keep m M = forestCount sched m M := by
  rw [← unprunedDP_eq_forestCount sched m le_rfl M]
  by_cases h0 : unprunedDP sched m M = 0
  · have := prunedDP_le_unprunedDP sched keep m M; omega
  · exact prunedDP_eq_unprunedDP_of_canReach sched termValid keep hkeep m le_rfl M
      (allSigsInImage_of_unprunedDP_ne_zero sched le_rfl h0) (CanReach.done M hM)

noncomputable def countPredHead {α : Type*} (P : α → Prop) [DecidablePred P] (M : Multiset (α × α)) : ℕ :=
  (M.filter (fun p => P p.1)).card
noncomputable def countPredTail {α : Type*} (P : α → Prop) [DecidablePred P] (M : Multiset (α × α)) : ℕ :=
  (M.filter (fun p => P p.2)).card
noncomputable def countHead {α : Type*} [DecidableEq α] (dead : α) (M : Multiset (α × α)) : ℕ :=
  countPredHead (fun a => a = dead) M
noncomputable def countTail {α : Type*} [DecidableEq α] (dead : α) (M : Multiset (α × α)) : ℕ :=
  countPredTail (fun a => a = dead) M
noncomputable def remFlagCount (flag : ℕ → Bool) (m s : ℕ) : ℕ :=
  ((Finset.Ico s m).filter (fun t => flag t = true)).card

theorem remFlagCount_full (flag : ℕ → Bool) (m : ℕ) : remFlagCount flag m m = 0 := by simp [remFlagCount]

theorem remFlagCount_step (flag : ℕ → Bool) {m s : ℕ} (hs : s < m) :
    remFlagCount flag m s = remFlagCount flag m (s + 1) + (if flag s = true then 1 else 0) := by
  unfold remFlagCount
  have hico : Finset.Ico s m = insert s (Finset.Ico (s + 1) m) := by ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico, Finset.filter_insert]
  split_ifs with hf
  · rw [Finset.card_insert_of_notMem (fun h => by have := (Finset.mem_filter.mp h).1; simp at this)]
  · omega

theorem countPredHead_cons {α : Type*} (P : α → Prop) [DecidablePred P] (p : α × α) (R : Multiset (α × α)) :
    countPredHead P (p ::ₘ R) = (if P p.1 then 1 else 0) + countPredHead P R := by
  unfold countPredHead; rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]

theorem countPredTail_cons {α : Type*} (P : α → Prop) [DecidablePred P] (p : α × α) (R : Multiset (α × α)) :
    countPredTail P (p ::ₘ R) = (if P p.2 then 1 else 0) + countPredTail P R := by
  unfold countPredTail; rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]

theorem card_filter_le_of_imp {β : Type*} {P Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    {R : Multiset β} (himp : ∀ x ∈ R, P x → Q x) : (R.filter P).card ≤ (R.filter Q).card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun x hx => himp x (Multiset.mem_cons_of_mem hx))
    have ha := himp a (Multiset.mem_cons_self a s)
    rw [Multiset.filter_cons, Multiset.filter_cons]
    split_ifs with h1 h2 h2 <;> first | (simp; omega) | exact False.elim (h2 (ha h1))

theorem countPred_step_le {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : DirSigSchedule adj order α) {s : ℕ} (hs : s < m)
    (P : ℕ → α → Prop) [∀ t, DecidablePred (P t)] (canConsume : ℕ → Bool)
    (hpresH : ∀ u ∈ prefixSet order s, P s (sched.headSig s u) → P (s + 1) (sched.headSig (s + 1) u))
    (hpresT : ∀ u ∈ prefixSet order s, P s (sched.tailSig s u) → P (s + 1) (sched.tailSig (s + 1) u))
    (hconsH : ∀ u ∈ prefixSet order s, P s (sched.headSig s u) → adj (order ⟨s, hs⟩) u → canConsume s = true)
    (hconsT : ∀ u ∈ prefixSet order s, P s (sched.tailSig s u) → adj u (order ⟨s, hs⟩) → canConsume s = true)
    {M M' : Multiset (α × α)} (himg : AllSigsInImage sched s M)
    (hstep : M' ∈ rawTransitions (sched.stepHead s) (sched.stepTail s) (sched.newHead s) (sched.newTail s) M) :
    countPredHead (P s) M ≤ countPredHead (P (s + 1)) M' + (if canConsume s = true then 1 else 0) ∧
    countPredTail (P s) M ≤ countPredTail (P (s + 1)) M' + (if canConsume s = true then 1 else 0) := by
  have hph : ∀ a, (∃ u ∈ prefixSet order s, sched.headSig s u = a) → P s a → P (s + 1) (sched.stepHead s a).2 := by
    rintro a ⟨u, hu, rfl⟩ hPa; rw [sched.nextHead_spec s hs u hu]; exact hpresH u hu hPa
  have hpt : ∀ a, (∃ u ∈ prefixSet order s, sched.tailSig s u = a) → P s a → P (s + 1) (sched.stepTail s a).2 := by
    rintro a ⟨u, hu, rfl⟩ hPa; rw [sched.nextTail_spec s hs u hu]; exact hpresT u hu hPa
  have hch : ∀ a, (∃ u ∈ prefixSet order s, sched.headSig s u = a) → P s a → (sched.stepHead s a).1 = true → canConsume s = true := by
    rintro a ⟨u, hu, rfl⟩ hPa hadj; exact hconsH u hu hPa ((sched.adjHead_spec s hs u hu).mp hadj)
  have hct : ∀ a, (∃ u ∈ prefixSet order s, sched.tailSig s u = a) → P s a → (sched.stepTail s a).1 = true → canConsume s = true := by
    rintro a ⟨u, hu, rfl⟩ hPa hadj; exact hconsT u hu hPa ((sched.adjTail_spec s hs u hu).mp hadj)
  have hmapH : ∀ R : Multiset (α × α), (∀ x ∈ R, x ∈ M) →
      countPredHead (P s) R ≤ countPredHead (P (s + 1)) (R.map fun p => ((sched.stepHead s p.1).2, (sched.stepTail s p.2).2)) := fun R hR => by
    unfold countPredHead; rw [Multiset.filter_map, Multiset.card_map]
    exact card_filter_le_of_imp (fun x hx => hph x.1 (himg x (hR x hx)).1)
  have hmapT : ∀ R : Multiset (α × α), (∀ x ∈ R, x ∈ M) →
      countPredTail (P s) R ≤ countPredTail (P (s + 1)) (R.map fun p => ((sched.stepHead s p.1).2, (sched.stepTail s p.2).2)) := fun R hR => by
    unfold countPredTail; rw [Multiset.filter_map, Multiset.card_map]
    exact card_filter_le_of_imp (fun x hx => hpt x.2 (himg x (hR x hx)).2)
  rw [mem_rawTransitions] at hstep
  rcases hstep with rfl | ⟨p, R, hpR, hadj, rfl⟩ | ⟨p, R, hpR, hadj, rfl⟩ | ⟨p, q, R, hpqR, hadj1, hadj2, rfl⟩
  · have := hmapH M (fun _ h => h); have := hmapT M (fun _ h => h)
    rw [countPredHead_cons, countPredTail_cons]; constructor <;> omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hH := hmapH R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx)
    have hT := hmapT R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx)
    have hpH := hph p.1 (himg p (hEq ▸ Multiset.mem_cons_self p R)).1
    have hpT : P s p.2 → canConsume s = true := fun h => hct p.2 (himg p (hEq ▸ Multiset.mem_cons_self p R)).2 h hadj
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1 <;> [simp only [h1, hpH h1, ↓reduceIte]; simp only [h1, ↓reduceIte]] <;> split_ifs <;> omega
    · by_cases h2 : P s p.2 <;> [simp only [h2, hpT h2, ↓reduceIte]; simp only [h2, ↓reduceIte]] <;> split_ifs <;> omega
  · have hEq := multisetSelectOne_mem_spec hpR
    have hH := hmapH R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx)
    have hT := hmapT R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem hx)
    have hpH : P s p.1 → canConsume s = true := fun h => hch p.1 (himg p (hEq ▸ Multiset.mem_cons_self p R)).1 h hadj
    have hpT := hpt p.2 (himg p (hEq ▸ Multiset.mem_cons_self p R)).2
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1 <;> [simp only [h1, hpH h1, ↓reduceIte]; simp only [h1, ↓reduceIte]] <;> split_ifs <;> omega
    · by_cases h2 : P s p.2 <;> [simp only [h2, hpT h2, ↓reduceIte]; simp only [h2, ↓reduceIte]] <;> split_ifs <;> omega
  · have hEq := multisetSelectTwo_mem_spec hpqR
    have hH := hmapH R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
    have hT := hmapT R (fun x hx => hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
    have hpH := hph p.1 (himg p (hEq ▸ Multiset.mem_cons_self p _)).1
    have hqH : P s q.1 → canConsume s = true := fun h => hch q.1 (himg q (hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self q R))).1 h hadj2
    have hpT : P s p.2 → canConsume s = true := fun h => hct p.2 (himg p (hEq ▸ Multiset.mem_cons_self p _)).2 h hadj1
    have hqT := hpt q.2 (himg q (hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self q R))).2
    rw [← hEq, countPredHead_cons, countPredHead_cons, countPredHead_cons, countPredTail_cons, countPredTail_cons, countPredTail_cons]
    constructor
    · by_cases h1 : P s p.1 <;> by_cases h2 : P s q.1
      · simp only [h1, h2, hpH h1, hqH h2, ↓reduceIte]; omega
      · simp only [h1, h2, hpH h1, ↓reduceIte]; omega
      · simp only [h1, h2, hqH h2, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
    · by_cases h1 : P s p.2 <;> by_cases h2 : P s q.2
      · simp only [h1, h2, hqT h2, hpT h1, ↓reduceIte]; omega
      · simp only [h1, h2, hpT h1, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, h2, hqT h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega

theorem canReach_deadline_bound {m : ℕ} {adj : Fin m → Fin m → Prop} {order : Equiv.Perm (Fin m)} {α : Type*}
    (sched : DirSigSchedule adj order α) (termValid : Multiset (α × α) → Prop)
    (P : ℕ → α → Prop) [∀ t, DecidablePred (P t)] (canConsume : ℕ → Bool) (B : ℕ)
    (hpresH : ∀ s < m, ∀ u ∈ prefixSet order s, P s (sched.headSig s u) → P (s + 1) (sched.headSig (s + 1) u))
    (hpresT : ∀ s < m, ∀ u ∈ prefixSet order s, P s (sched.tailSig s u) → P (s + 1) (sched.tailSig (s + 1) u))
    (hconsH : ∀ s (hs : s < m), ∀ u ∈ prefixSet order s, P s (sched.headSig s u) → adj (order ⟨s, hs⟩) u → canConsume s = true)
    (hconsT : ∀ s (hs : s < m), ∀ u ∈ prefixSet order s, P s (sched.tailSig s u) → adj u (order ⟨s, hs⟩) → canConsume s = true)
    (hterm : ∀ M, AllSigsInImage sched m M → termValid M → countPredHead (P m) M ≤ B ∧ countPredTail (P m) M ≤ B)
    {s : ℕ} {M : Multiset (α × α)} (himg : AllSigsInImage sched s M) (hreach : CanReach sched termValid s M) :
    countPredHead (P s) M ≤ B + remFlagCount canConsume m s ∧ countPredTail (P s) M ≤ B + remFlagCount canConsume m s := by
  induction hreach with
  | done M hval => rw [remFlagCount_full, Nat.add_zero]; exact hterm M himg hval
  | step s hs M M' hstep _ ih =>
    have hih := ih (allSigsInImage_step sched hs himg hstep)
    have h1 := countPred_step_le sched hs P canConsume (hpresH s hs) (hpresT s hs) (hconsH s hs) (hconsT s hs) himg hstep
    rw [remFlagCount_step canConsume hs]; constructor <;> omega

theorem canReach_final_termValid {m : ℕ} {adj : Fin m → Fin m → Prop}
    {order : Equiv.Perm (Fin m)} {α : Type*} (sched : DirSigSchedule adj order α)
    (termValid : Multiset (α × α) → Prop) {M : Multiset (α × α)} (h : CanReach sched termValid m M) : termValid M := by
  cases h with
  | done _ hv => exact hv
  | step _ hs _ _ _ _ => omega

end DirectedDeadStatePruning


end A179967DirPrefixDP
