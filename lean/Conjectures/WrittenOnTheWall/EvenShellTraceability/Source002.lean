import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source001

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
namespace OMA.BondyK
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma chain_sub {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <:+: l) :
    l₁.IsChain R := by
  obtain ⟨s, t, rfl⟩ := hs
  exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1
lemma chain_pre {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <+: l) :
    l₁.IsChain R := by
  obtain ⟨t, rfl⟩ := hs
  exact (List.isChain_append.mp h).1
def ABP (G : SimpleGraph V) (A B : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ (∃ a ∈ A, l.head? = some a) ∧ (∃ b ∈ B, l.getLast? = some b)
def Sep (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S
lemma getLast?_app_cons (p q : List V) (y : V) :
    (p ++ y :: q).getLast? = (y :: q).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons]; rfl
lemma erase_loops {R : V → V → Prop} : ∀ l : List V, l.IsChain R →
    ∃ l' : List V, l'.Nodup ∧ l'.IsChain R ∧ l'.head? = l.head? ∧
      l'.getLast? = l.getLast? ∧ ∀ z ∈ l', z ∈ l
  | [], _ => ⟨[], List.nodup_nil, List.isChain_nil, rfl, rfl, fun _ h => h⟩
  | z :: t, h => by
    obtain ⟨t', hnd, hch, hhd, hlast, hsub⟩ := erase_loops t (List.isChain_cons.mp h).2
    by_cases hz : z ∈ t'
    · obtain ⟨u, w, rfl⟩ := List.append_of_mem hz
      have ht : t ≠ [] := by
        rintro rfl; exact absurd (hsub z (by simp)) (by simp)
      obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
        cases h' : t.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h') ht
        | some c => exact ⟨c, rfl⟩
      refine ⟨z :: w, hnd.sublist (List.sublist_append_right u _), hch.right_of_append, rfl,
        ?_, ?_⟩
      · rw [getLast?_app_cons] at hlast
        rw [hlast, hc, List.getLast?_cons, hc]; rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a (by simp [ha]))
    · refine ⟨z :: t', List.nodup_cons.mpr ⟨hz, hnd⟩,
        hch.cons (fun y hy => (List.isChain_cons.mp h).1 y (by rw [← hhd]; exact hy)), rfl,
        by rw [List.getLast?_cons, List.getLast?_cons, hlast], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub a ha)
lemma sep_chain {A B S : Finset V} (hS : Sep G A B S) {l : List V}
    (hch : l.IsChain G.Adj) (hA : ∃ a ∈ A, l.head? = some a)
    (hB : ∃ b ∈ B, l.getLast? = some b) : ∃ z ∈ l, z ∈ S := by
  obtain ⟨l', hnd, hch', hhd, hlast, hsub⟩ := erase_loops l hch
  obtain ⟨z, hz, hzS⟩ := hS l' ⟨hnd, hch', by rw [hhd]; exact hA, by rw [hlast]; exact hB⟩
  exact ⟨z, hsub z hz, hzS⟩
lemma abp_mono {H : SimpleGraph V} (hle : H ≤ G) {A B : Finset V} {l : List V}
    (h : ABP H A B l) : ABP G A B l :=
  ⟨h.1, h.2.1.imp (fun _ _ h => hle h), h.2.2⟩
lemma abp_reverse {A B : Finset V} {l : List V} (h : ABP G A B l) : ABP G B A l.reverse := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := h
  exact ⟨List.nodup_reverse.mpr hnd, List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm),
    ⟨b, hb, by simpa using hlb⟩, ⟨a, ha, by simpa using hha⟩⟩
lemma sep_reverse {A B S : Finset V} (h : Sep G A B S) : Sep G B A S := fun l hl => by
  obtain ⟨z, hz, hzS⟩ := h l.reverse (abp_reverse hl)
  exact ⟨z, List.mem_reverse.mp hz, hzS⟩
lemma exists_bad {R R' : V → V → Prop} : ∀ l : List V, l.IsChain R → ¬ l.IsChain R' →
    ∃ p u v q, l = p ++ u :: v :: q ∧ R u v ∧ ¬ R' u v
  | [], _, h' => absurd List.isChain_nil h'
  | [a], _, h' => absurd (List.isChain_singleton a) h'
  | a :: b :: t, h, h' => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : R' a b
    · have : ¬ (b :: t).IsChain R' := fun hc => h' (List.isChain_cons_cons.mpr ⟨hab, hc⟩)
      obtain ⟨p, u, v, q, hl, h1, h2⟩ := exists_bad (b :: t) h.2 this
      exact ⟨a :: p, u, v, q, by rw [hl]; rfl, h1, h2⟩
    · exact ⟨[], a, b, t, rfl, h.1, hab⟩
lemma chain_del {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {l : List V} (hl : l.IsChain G.Adj) (hy : y ∉ l ∨ x ∉ l) : l.IsChain H.Adj :=
  hl.imp_of_mem_imp fun u v hu hv huv => (hH u v).mpr ⟨huv, fun he => by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> tauto⟩
lemma nodup_aux {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : b ∉ p ++ [a] := by
  intro hb
  rw [List.nodup_append] at h
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.2 b hb b (by simp) rfl
  · have := List.nodup_cons.mp h.2.1
    simp at hb; subst hb; exact this.1 (by simp)
lemma nodup_aux2 {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : a ∉ b :: q :=
  (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
lemma abp_of_prefix {A B : Finset V} {m l : List V} (hp : m <+: l) (hnd : l.Nodup)
    (hA : ∃ a ∈ A, l.head? = some a) (hch : m.IsChain G.Adj)
    (hB : ∃ b ∈ B, m.getLast? = some b) : ABP G A B m := by
  refine ⟨hnd.sublist hp.sublist, hch, ?_, hB⟩
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨b, -, hb⟩ := hB
  obtain ⟨a, ha, hha⟩ := hA
  cases m with
  | nil => simp at hb
  | cons c m => exact ⟨a, ha, by simpa using hha⟩
lemma sep_last {A X : Finset V} : Sep G A X X := fun l hl => by
  obtain ⟨b, hb, hlb⟩ := hl.2.2.2
  exact ⟨b, List.mem_of_getLast? hlb, hb⟩
lemma sep_of_pre {H : SimpleGraph V} {A B X T : Finset V}
    (hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A X m) (hT : Sep H A X T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hpre l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩
lemma sep_of_suf {H : SimpleGraph V} {A B Y T : Finset V}
    (hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H Y B m) (hT : Sep H Y B T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hsuf l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩
lemma exists_first (P : V → Prop) : ∀ l : List V, (∃ z ∈ l, P z) →
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l1, ¬ P w
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨z, hz, hPz⟩ := h
      have : ∃ z ∈ t, P z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hPz ha
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l1, z', l2, rfl, h1, h2⟩ := exists_first P t this
      exact ⟨a :: l1, z', l2, rfl, h1, by simp [ha]; exact h2⟩
lemma exists_last (P : V → Prop) (l : List V) (h : ∃ z ∈ l, P z) :
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l2, ¬ P w := by
  obtain ⟨l1, z, l2, hl, h1, h2⟩ := exists_first P l.reverse (by simpa using h)
  refine ⟨l2.reverse, z, l1.reverse, ?_, h1, by simpa using h2⟩
  rw [← List.reverse_reverse l, hl]; simp
lemma trim {A B : Finset V} {l : List V} (hl : ABP G A B l) :
    ∃ l', ABP G A B l' ∧ (∀ x ∈ l'.tail, x ∉ A) ∧ (∀ x ∈ l'.dropLast, x ∉ B) ∧
      ∀ x ∈ l', x ∈ l := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
  obtain ⟨l1, b', l2, rfl, hb', hl1⟩ :=
    exists_first (· ∈ B) l ⟨b, List.mem_of_getLast? hlb, hb⟩
  have hmA : ∃ z ∈ l1 ++ [b'], z ∈ A := by
    refine ⟨a, ?_, ha⟩
    rcases l1 with _ | ⟨c, l1'⟩
    · simp at hha; simp [hha]
    · simp at hha; simp [hha]
  obtain ⟨m1, a', m2, hm, ha', hm2⟩ := exists_last (· ∈ A) (l1 ++ [b']) hmA
  have hL : l1 ++ b' :: l2 = m1 ++ (a' :: m2) ++ l2 := by
    rw [← hm]; simp
  have hinf : a' :: m2 <:+: l1 ++ b' :: l2 := ⟨m1, l2, hL.symm⟩
  refine ⟨a' :: m2, ⟨hnd.sublist hinf.sublist, chain_sub hch hinf, ⟨a', ha', rfl⟩,
    ⟨b', hb', ?_⟩⟩, hm2, ?_, fun z hz => hinf.subset hz⟩
  · rw [← getLast?_app_cons m1, ← hm]; simp
  · have : l1 = m1 ++ (a' :: m2).dropLast := by
      rw [← List.dropLast_append_cons, ← hm, List.dropLast_concat]
    intro z hz
    exact hl1 z (by rw [this]; exact List.mem_append_right _ hz)
lemma trim_family {A B : Finset V} {k : ℕ} {P : Fin k → List V} (hP : ∀ i, ABP G A B (P i))
    (hd : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ P' : Fin k → List V, (∀ i, ABP G A B (P' i) ∧ (∀ x ∈ (P' i).tail, x ∉ A) ∧
        (∀ x ∈ (P' i).dropLast, x ∉ B)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P' i, x ∉ P' j := by
  choose P' h1 h2 h3 h4 using fun i => trim (hP i)
  exact ⟨P', fun i => ⟨h1 i, h2 i, h3 i⟩,
    fun i j hij x hx hx' => hd i j hij x (h4 i x hx) (h4 j x hx')⟩
lemma base {A B : Finset V} {k : ℕ} (hE : ∀ u v, ¬ G.Adj u v)
    (hsep : ∀ S, Sep G A B S → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  have hk : k ≤ (A ∩ B).card := hsep _ (fun l hl => by
    obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hha
    cases t with
    | nil =>
      simp at hlb
      exact ⟨a, by simp, Finset.mem_inter.mpr ⟨ha, by rw [hlb]; exact hb⟩⟩
    | cons c t => exact absurd (List.isChain_cons_cons.mp hch).1 (hE a c))
  let e := (A ∩ B).equivFin.symm
  refine ⟨fun i => [(e (Fin.castLE hk i)).1], fun i => ⟨List.nodup_singleton _,
    List.isChain_singleton _, ⟨_, (Finset.mem_inter.mp (e _).2).1, rfl⟩,
    ⟨_, (Finset.mem_inter.mp (e _).2).2, rfl⟩⟩, ?_⟩
  intro i j hij x hx hx'
  simp only [List.mem_singleton] at hx hx'
  exact hij (Fin.castLE_injective hk (e.injective (Subtype.ext (hx.symm.trans hx'))))
lemma pre {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {q : List V} (hq : (y :: q).IsChain H.Adj)
    (hqB : ∃ b ∈ B, (y :: q).getLast? = some b) (hqS : ∀ z ∈ y :: q, z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl
  have key : ∀ l1, l1 <+: l → l1.IsChain H.Adj → (∃ z ∈ l1, z ∈ S) →
      ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
    rintro l1 hp hc ⟨z, hz, hzS⟩
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
    have hp' : s ++ [z] <+: s ++ z :: t := ⟨t, by simp⟩
    exact ⟨s ++ [z], hp'.trans hp, abp_of_prefix (hp'.trans hp) hnd hA (chain_pre hc hp')
      ⟨z, Finset.mem_insert_of_mem hzS, by simp⟩⟩
  by_cases hl : l.IsChain H.Adj
  · exact key l (List.prefix_refl l) hl (sep_chain hSH hl hA hB)
  · obtain ⟨p, u, v, q', rfl, huv, hnuv⟩ := exists_bad l hch hl
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    have hp : p ++ [u] <+: p ++ u :: v :: q' := ⟨v :: q', by simp⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨p ++ [u], hp, abp_of_prefix hp hnd hA
        (chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd)))
        ⟨u, Finset.mem_insert_self _ _, by simp⟩⟩
    · subst h1 h2
      have hc : (p ++ [u]).IsChain H.Adj :=
        chain_del hH (chain_pre hch hp) (Or.inr (nodup_aux hnd))
      by_cases hm : ∃ z ∈ p ++ [u], z ∈ S
      · exact key _ hp hc hm
      · exfalso
        push_neg at hm
        obtain ⟨z, hz, hzS⟩ := sep_chain hSH (l := p ++ u :: q)
          (List.isChain_split.mpr ⟨hc, hq⟩) (by simpa using hA)
          (by rw [getLast?_app_cons]; exact hqB)
        rcases List.mem_append.mp hz with hz | hz
        · exact hm z (List.mem_append_left _ hz) hzS
        · exact hqS z hz hzS
lemma suf {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {p : List V} (hp : (p ++ [x]).IsChain H.Adj)
    (hpA : ∃ a ∈ A, (p ++ [x]).head? = some a) (hpS : ∀ z ∈ p ++ [x], z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <:+ l ∧ ABP H (insert y S) B m := by
  have hH' : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(y, x) := by
    intro u v; rw [Sym2.eq_swap (a := y)]; exact hH u v
  have e : x :: p.reverse = (p ++ [x]).reverse := by simp
  obtain ⟨m, hm, hmA⟩ := pre (x := y) (y := x) (q := p.reverse) hH' (sep_reverse hSH)
    (by rw [e]; exact List.isChain_reverse.mpr (hp.imp fun _ _ h => h.symm))
    (by rw [e, List.getLast?_reverse]; exact hpA)
    (fun z hz => hpS z (by rw [e] at hz; simp at hz ⊢; tauto)) (abp_reverse hl)
  exact ⟨m.reverse, List.reverse_prefix.mp (by simpa using hm), by simpa using abp_reverse hmA⟩
lemma mem_tail_of {c d : List V} {v z : V} (hz : z ∈ d) : z ∈ (c ++ v :: d).tail := by
  cases c <;> simp [hz]
lemma glue {H : SimpleGraph V} (hle : H ≤ G) {x y : V} (hxy : G.Adj x y) {A B S : Finset V}
    (hx : x ∉ S) (hy : y ∉ S) (hSH : Sep H A B S) {k : ℕ} (hk : S.card + 1 = k)
    {P Q : Fin k → List V}
    (hP : ∀ i, ABP H A (insert x S) (P i) ∧ ∀ z ∈ (P i).dropLast, z ∉ insert x S)
    (hPd : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (hQ : ∀ j, ABP H (insert y S) B (Q j) ∧ ∀ z ∈ (Q j).tail, z ∉ insert y S)
    (hQd : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j) :
    ∃ R : Fin k → List V, (∀ i, ABP G A B (R i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ R i, z ∉ R j := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  choose lt hltX hlt using fun i => (hP i).1.2.2.2
  choose hd hhdY hhd using fun j => (hQ j).1.2.2.1
  have hPdec : ∀ i, ∃ a, P i = a ++ [lt i] := fun i => List.getLast?_eq_some_iff.mp (hlt i)
  have hQdec : ∀ j, ∃ d, Q j = hd j :: d := fun j => List.head?_eq_some_iff.mp (hhd j)
  have hltmem : ∀ i, lt i ∈ P i := fun i => List.mem_of_getLast? (hlt i)
  have hhdmem : ∀ j, hd j ∈ Q j := fun j => List.mem_of_head? (hhd j)
  have hPS : ∀ i, ∀ z ∈ P i, z ∈ S → z = lt i := by
    intro i z hz hzS
    obtain ⟨a, ha⟩ := hPdec i
    rw [ha] at hz
    rcases List.mem_append.mp hz with h | h
    · exact absurd (Finset.mem_insert_of_mem hzS)
        ((hP i).2 z (by rw [ha, List.dropLast_concat]; exact h))
    · simpa using h
  have hQS : ∀ j, ∀ z ∈ Q j, z ∈ S → z = hd j := by
    intro j z hz hzS
    obtain ⟨d, hd'⟩ := hQdec j
    rw [hd'] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact h
    · exact absurd (Finset.mem_insert_of_mem hzS) ((hQ j).2 z (by rw [hd']; exact h))
  have meet : ∀ i j, ∀ v ∈ P i, v ∈ Q j → v ∈ S := by
    intro i j v hvP hvQ
    by_contra hvS
    obtain ⟨a, b, hab⟩ := List.append_of_mem hvP
    obtain ⟨c, d, hcd⟩ := List.append_of_mem hvQ
    have h1 : (a ++ [v]).IsChain H.Adj := chain_pre (hP i).1.2.1 ⟨b, by rw [hab]; simp⟩
    have h2 : (v :: d).IsChain H.Adj := (hQ j).1.2.1.suffix ⟨c, hcd.symm⟩
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ j).1.2.2.2
    obtain ⟨z, hz, hzS⟩ := sep_chain hSH (List.isChain_split.mpr ⟨h1, h2⟩)
      ⟨a0, ha0, by rw [hab] at hha0; simpa using hha0⟩
      ⟨b0, hb0, by rw [hcd, getLast?_app_cons] at hlb0; rw [getLast?_app_cons]; exact hlb0⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact (hP i).2 z (by rw [hab, List.dropLast_append_cons]; exact List.mem_append_left _ hz)
        (Finset.mem_insert_of_mem hzS)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hvS hzS
      · exact (hQ j).2 z (by rw [hcd]; exact mem_tail_of hz) (Finset.mem_insert_of_mem hzS)
  have hdinj : Function.Injective hd := by
    intro j j' h
    by_contra hne
    exact hQd j j' hne (hd j) (hhdmem j) (h ▸ hhdmem j')
  have hY : (insert y S).card = k := by rw [Finset.card_insert_of_notMem hy, hk]
  have hsurj : ∀ w ∈ insert y S, ∃ j, hd j = w := by
    have himg : Finset.univ.image hd = insert y S := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact hhdY j
      · rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin, hY]
    intro w hw
    rw [← himg] at hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw
    exact ⟨j, hj⟩
  obtain ⟨f, hf⟩ : ∃ f : V → V, f = fun v => if v = x then y else v := ⟨_, rfl⟩
  have hfx : f x = y := by simp [hf]
  have hfS : ∀ v, v ≠ x → f v = v := by intro v hv; simp [hf, hv]
  have hltS : ∀ i, lt i ≠ x → lt i ∈ S := fun i h =>
    (Finset.mem_insert.mp (hltX i)).resolve_left h
  have hfY : ∀ i, f (lt i) ∈ insert y S := by
    intro i
    by_cases h : lt i = x
    · rw [h, hfx]; exact Finset.mem_insert_self _ _
    · rw [hfS _ h]; exact Finset.mem_insert_of_mem (hltS i h)
  choose σ hσ using fun i => hsurj _ (hfY i)
  have hσinj : Function.Injective σ := by
    intro i i' h
    have h1 : f (lt i) = f (lt i') := by rw [← hσ i, ← hσ i', h]
    have h2 : lt i = lt i' := by
      by_cases ha : lt i = x <;> by_cases hb : lt i' = x
      · rw [ha, hb]
      · rw [ha, hfx, hfS _ hb] at h1; exact absurd (h1 ▸ hltS i' hb) hy
      · rw [hb, hfx, hfS _ ha] at h1; exact absurd (h1.symm ▸ hltS i ha) hy
      · rwa [hfS _ ha, hfS _ hb] at h1
    by_contra hne
    exact hPd i i' hne _ (hltmem i) (h2 ▸ hltmem i')
  obtain ⟨R, hR⟩ : ∃ R : Fin k → List V, R = fun i =>
      if lt i = x then P i ++ Q (σ i) else P i ++ (Q (σ i)).tail := ⟨_, rfl⟩
  have memR : ∀ i z, z ∈ R i → z ∈ P i ∨ z ∈ Q (σ i) := by
    intro i z hz
    rw [hR] at hz
    simp only at hz
    split_ifs at hz
    · exact List.mem_append.mp hz
    · rcases List.mem_append.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_tail h)
  have hRabp : ∀ i, ABP G A B (R i) := by
    intro i
    obtain ⟨a, ha⟩ := hPdec i
    obtain ⟨d, hd'⟩ := hQdec (σ i)
    have hPch : (P i).IsChain G.Adj := (hP i).1.2.1.imp fun _ _ h => hle h
    have hQch : (Q (σ i)).IsChain G.Adj := (hQ (σ i)).1.2.1.imp fun _ _ h => hle h
    have hPnd := (hP i).1.1
    have hQnd := (hQ (σ i)).1.1
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ (σ i)).1.2.2.2
    rw [ha] at hPch hPnd hha0
    rw [hd'] at hQch hQnd hlb0
    by_cases hx' : lt i = x
    · have hdy : hd (σ i) = y := by rw [hσ i, hx', hfx]
      have hRi : R i = a ++ [lt i] ++ hd (σ i) :: d := by
        rw [hR]; simp only [if_pos hx']; rw [ha, hd']
      rw [hRi]
      refine ⟨?_, ?_, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      · rw [List.nodup_append]
        refine ⟨hPnd, hQnd, ?_⟩
        rintro z hz z' hz' rfl
        have hzS := meet i (σ i) z (by rw [ha]; exact hz) (by rw [hd']; exact hz')
        have := hPS i z (by rw [ha]; exact hz) hzS
        exact hx (by rw [← hx', ← this]; exact hzS)
      · refine hPch.append hQch ?_
        intro u hu w hw
        simp at hu hw
        rw [← hu, ← hw, hx', hdy]; exact hxy
    · have hdl : hd (σ i) = lt i := by rw [hσ i, hfS _ hx']
      have hRi : R i = a ++ lt i :: d := by
        rw [hR]; simp only [if_neg hx']; rw [ha, hd', hdl]; simp
      rw [hdl] at hQch hQnd hlb0
      rw [hRi]
      refine ⟨?_, List.isChain_split.mpr ⟨hPch, hQch⟩, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      have e : a ++ lt i :: d = (a ++ [lt i]) ++ d := by simp
      rw [e, List.nodup_append]
      refine ⟨hPnd, (List.nodup_cons.mp hQnd).2, ?_⟩
      rintro z hz z' hz' rfl
      have hzQ : z ∈ Q (σ i) := by rw [hd', hdl]; exact List.mem_cons_of_mem _ hz'
      have hzS := meet i (σ i) z (by rw [ha]; exact hz) hzQ
      have := hQS (σ i) z hzQ hzS
      rw [hdl] at this
      exact (List.nodup_cons.mp hQnd).1 (this ▸ hz')
  refine ⟨R, hRabp, ?_⟩
  have cross : ∀ i i', i ≠ i' → ∀ z ∈ P i, z ∉ Q (σ i') := by
    intro i i' hii' z h1 h2
    have hzS := meet i (σ i') z h1 h2
    have e1 := hPS i z h1 hzS
    have e2 := hQS (σ i') z h2 hzS
    have hne : lt i ≠ x := fun h => hx (by rw [← h, ← e1]; exact hzS)
    have : hd (σ i) = hd (σ i') := by rw [hσ i, hfS _ hne, ← e1, e2]
    exact hii' (hσinj (hdinj this))
  intro i i' hii' z hz hz'
  rcases memR i z hz with h1 | h1 <;> rcases memR i' z hz' with h2 | h2
  · exact hPd i i' hii' z h1 h2
  · exact cross i i' hii' z h1 h2
  · exact cross i' i (Ne.symm hii') z h2 h1
  · exact hQd (σ i) (σ i') (fun h => hii' (hσinj h)) z h1 h2
lemma step {H : SimpleGraph V} {x y : V} (hle : H ≤ G) (hxy : G.Adj x y)
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    (ih : ∀ (A B : Finset V) (k : ℕ), (∀ S, Sep H A B S → k ≤ S.card) →
      ∃ P : Fin k → List V, (∀ i, ABP H A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    {A B : Finset V} {k : ℕ} (hsep : ∀ S, Sep G A B S → k ≤ S.card)
    {S : Finset V} (hSH : Sep H A B S) (hSk : S.card < k)
    {p q : List V} (hl0 : ABP G A B (p ++ x :: y :: q)) (hav : ∀ z ∈ p ++ x :: y :: q, z ∉ S) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl0
  have hx : x ∉ S := hav x (by simp)
  have hy : y ∉ S := hav y (by simp)
  have hp : p ++ [x] <+: p ++ x :: y :: q := ⟨y :: q, by simp⟩
  have hs : y :: q <:+ p ++ x :: y :: q := ⟨p ++ [x], by simp⟩
  have hpch : (p ++ [x]).IsChain H.Adj :=
    chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd))
  have hqch : (y :: q).IsChain H.Adj :=
    chain_del hH (hch.suffix hs) (Or.inr (nodup_aux2 hnd))
  have hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A (insert x S) m := fun l hl =>
    pre hH hSH hqch (by rw [← getLast?_app_cons p]; simpa using hB)
      (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H (insert y S) B m := fun l hl =>
    suf hH hSH hpch (by simpa using hA) (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hXk : k ≤ (insert x S).card := hsep _ (sep_of_pre hpre sep_last)
  have hk : S.card + 1 = k := by rw [Finset.card_insert_of_notMem hx] at hXk; omega
  obtain ⟨P, hP, hPd⟩ := ih A (insert x S) k (fun T hT => hsep T (sep_of_pre hpre hT))
  obtain ⟨Q, hQ, hQd⟩ := ih (insert y S) B k (fun T hT => hsep T (sep_of_suf hsuf hT))
  obtain ⟨P', hP', hP'd⟩ := trim_family hP hPd
  obtain ⟨Q', hQ', hQ'd⟩ := trim_family hQ hQd
  exact glue hle hxy hx hy hSH hk (fun i => ⟨(hP' i).1, (hP' i).2.2⟩) hP'd
    (fun j => ⟨(hQ' j).1, (hQ' j).2.1⟩) hQ'd
theorem menger_aux (G : SimpleGraph V) : ∀ (A B : Finset V) (k : ℕ),
    (∀ S, Sep G A B S → k ≤ S.card) →
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  intro A B k hsep
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · push_neg at hE; exact base hE hsep
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨H, hHdef⟩ : ∃ H, H = G.deleteEdges {s(x, y)} := ⟨_, rfl⟩
  have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
    intro u v; rw [hHdef, deleteEdges_adj]; simp
  have hle : H ≤ G := hHdef ▸ deleteEdges_le _
  have hlt : H < G := lt_of_le_of_ne hle (fun h => ((hH x y).mp (by rw [h]; exact hxy)).2 rfl)
  by_cases hc : ∀ S, Sep H A B S → k ≤ S.card
  · obtain ⟨P, hP, hPd⟩ := ih H hlt A B k hc
    exact ⟨P, fun i => abp_mono hle (hP i), hPd⟩
  · push_neg at hc
    obtain ⟨S, hSH, hSk⟩ := hc
    have hnG : ¬ Sep G A B S := fun h => absurd (hsep S h) (by omega)
    simp only [Sep, not_forall, not_exists, not_and] at hnG
    obtain ⟨l0, hl0, hav⟩ := hnG
    have hnH : ¬ l0.IsChain H.Adj := fun hc => by
      obtain ⟨z, hz, hzS⟩ := hSH l0 ⟨hl0.1, hc, hl0.2.2⟩; exact hav z hz hzS
    obtain ⟨p, u, v, q, rfl, huv, hnuv⟩ := exists_bad l0 hl0.2.1 hnH
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hl0 hav
    · exact step hle hxy hH (ih H hlt) hsep hSH hSk hl0 hav
    · exact step hle hxy.symm (fun a b => by rw [hH a b, Sym2.eq_swap (a := x) (b := y)])
        (ih H hlt) hsep hSH hSk hl0 hav
theorem menger [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  exact menger_aux G A B k hsep
theorem menger_trim [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i) ∧ (∀ x ∈ (P i).tail, x ∉ A) ∧
        (∀ x ∈ (P i).dropLast, x ∉ B)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  obtain ⟨P, hP, hPd⟩ := menger A B k hsep
  exact trim_family hP hPd
def VL (G : SimpleGraph V) (H : Finset V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain G.Adj ∧ ∀ z ∈ P, z ∈ H
section Helpers
theorem chain_rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)
variable {H : Finset V} {Q : List V}
variable {d : V} {T : ℕ → List V}
variable [DecidableRel G.Adj]
end Helpers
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
lemma nodup_up (hD : Cy G c f) {s k : ℕ} (hk : k ≤ c) : (up f s k).Nodup := by
  unfold up
  rw [List.nodup_map_iff_inj_on List.nodup_range']
  intro i hi j hj hij
  simp only [List.mem_range'_1] at hi hj
  by_contra hne
  exact hD.ne_of_window (b := s) (by omega) (by omega) (by omega) (by omega) hne hij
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
variable {H : Finset V}
lemma HP.offL (hC : Comp G f H) {x y : V} {X : List V} (h : HP G H x y X) : OffL G f X :=
  ⟨by rintro rfl; simp [HP] at h, h.1, h.2.1, fun z hz => hC.off z (h.2.2.1 z hz)⟩
lemma ph_of (hC : Comp G f H) {a b z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (ha : G.Adj a z)
    (hb : G.Adj b z') : PH G f a b 1 := by
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact ⟨X, hX.offL hC, by have := (hX.offL hC).ne; exact List.length_pos_iff.mpr this,
    by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact ha,
    by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hb.symm⟩
def Att (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (s : ℕ) : Prop := ∃ z ∈ H, G.Adj (f s) z
lemma G1 (hD : Cy G c f) (hC : Comp G f H) {s : ℕ} (hs : Att G f H s) :
    ∀ z ∈ H, ¬ G.Adj (f (s + 1)) z := by
  intro z hz hadj
  obtain ⟨z0, hz0, ha⟩ := hs
  obtain ⟨X, hX, hK, h1, h2⟩ := ph_of hC hz0 hz ha hadj
  have := R1 hD hX (b := s) (j := 1) le_rfl (by have := hD.three; omega) h1 h2
  omega
lemma G3 (hD : Cy G c f) (hC : Comp G f H) {s j : ℕ} (hs : Att G f H s)
    (hsj : Att G f H (s + j)) (hj : 1 ≤ j) (hjc : j < c) {r : V} (hrH : r ∉ H)
    (hrC : ∀ t, f t ≠ r) (h3 : G.Adj (f (s + 1)) r) (h4 : G.Adj r (f (s + j + 1))) : False := by
  obtain ⟨z, hz, hsz⟩ := hs
  obtain ⟨z', hz', hsz'⟩ := hsj
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact R22 hD (hX.offL hC) hrC (fun h => hrH (hX.2.2.1 r h)) (b := s) (j := j) hj (by omega)
    (by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact hsz)
    (by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hsz'.symm) h3 h4
lemma split_Ioc (P : ℕ → Prop) [DecidablePred P] {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    ((Finset.Ioc a d).filter P).card =
      ((Finset.Ioc a b).filter P).card + ((Finset.Ioc b d).filter P).card := by
  simp only [Finset.card_filter]
  exact (Finset.sum_Ioc_consecutive _ hab hbd).symm
lemma Cy.exists_window (hD : Cy G c f) (b t : ℕ) : ∃ t', b < t' ∧ t' ≤ b + c ∧ f t' = f t := by
  have hc : 0 < c := by have := hD.three; omega
  set m := t + c * (b + 1) - (b + 1)
  have hm : b + 1 ≤ t + c * (b + 1) := by nlinarith
  refine ⟨b + 1 + m % c, by omega, by have := Nat.mod_lt m hc; omega, ?_⟩
  have e1 : f (b + 1 + m % c + c * (m / c)) = f (b + 1 + m % c) := hD.per' _ _
  have e2 : b + 1 + m % c + c * (m / c) = t + c * (b + 1) := by
    have := Nat.mod_add_div m c; omega
  rw [← e1, e2, hD.per']
lemma Cy.mem_cset (hD : Cy G c f) (t : ℕ) : f t ∈ (Finset.range c).image f := by
  obtain ⟨t', h1, h2, h3⟩ := hD.exists_window 0 t
  rw [Finset.mem_image]
  refine ⟨t' % c, Finset.mem_range.mpr (Nat.mod_lt _ (by have := hD.three; omega)), ?_⟩
  rw [← hD.mod, h3]
lemma card_on_cycle [DecidableRel G.Adj] (hD : Cy G c f) (b : ℕ) (x : V) :
    ((Finset.Ioc b (b + c)).filter (fun t => G.Adj x (f t))).card =
      ((G.neighborFinset x).filter (· ∈ (Finset.range c).image f)).card := by
  have hinj : Set.InjOn f ((Finset.Ioc b (b + c)).filter (fun t => G.Adj x (f t))) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hi hj
    by_contra hne
    exact hD.ne_of_window (b := b + 1) (by omega) (by omega) (by omega) (by omega) hne hij
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc, mem_neighborFinset]
  constructor
  · rintro ⟨t, ⟨-, h⟩, rfl⟩; exact ⟨h, Finset.mem_image.mp (hD.mem_cset t)⟩
  · rintro ⟨h, hy⟩
    obtain ⟨t, -, rfl⟩ := hy
    obtain ⟨t', h1, h2, h3⟩ := hD.exists_window b t
    exact ⟨t', ⟨⟨h1, h2⟩, by rw [h3]; exact h⟩, h3⟩
lemma card_cset (hD : Cy G c f) : ((Finset.range c).image f).card = c := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact hD.inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
section count
variable [DecidableRel G.Adj]
def cn (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (x : V) (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter (fun t => G.Adj x (f t))
lemma cn_split (x : V) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (cn G f x a d).card = (cn G f x a b).card + (cn G f x b d).card :=
  split_Ioc (fun t => G.Adj x (f t)) hab hbd
def sh (q m i : ℕ) : ℕ := if i ≤ m then m - i else m + q - i
lemma sh_le {q m i : ℕ} (hm : m < q) (hi : i < q) : sh q m i ≤ q - 1 := by
  unfold sh; split_ifs <;> omega
lemma sh_eq_zero {q m i : ℕ} (hi : i < q) (h : sh q m i = 0) : i = m ∨ m < i ∧ False := by
  unfold sh at h; split_ifs at h with h1
  · left; omega
  · omega
lemma sh_inj {q m i j : ℕ} (hm : m < q) (hi : i < q) (hj : j < q) (h : sh q m i = sh q m j) :
    i = j := by
  unfold sh at h; split_ifs at h <;> omega
def bp (c : ℕ) (s : ℕ → ℕ) (m i : ℕ) : ℕ := if i ≤ m then s i + c else s i
lemma arc_bound (hD : Cy G c f) (hC : Comp G f H) {q m : ℕ} (hm : m < q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card) + s m + 2 ≤
      s (m + 1) + q := by
  have hs0 : ∀ i, i ≤ q → s 0 ≤ s i := by
    intro i hi; rcases Nat.eq_zero_or_pos i with rfl | h
    · exact le_rfl
    · exact (hs 0 i h hi).le
  have hsq : ∀ i, i < q → s i < s 0 + c := by intro i hi; rw [← hq]; exact hs i q hi le_rfl
  have hmm : s m < s (m + 1) := hs m (m + 1) (by omega) (by omega)
  set img : ℕ → Finset ℕ := fun i => (cn G f (f (s i + 1)) (s m) (s (m + 1))).image
    (· + sh q m i) with himg
  have hcard : ∀ i, (img i).card = (cn G f (f (s i + 1)) (s m) (s (m + 1))).card := by
    intro i; exact Finset.card_image_of_injective _ (add_left_injective _)
  have hsub : ∀ i ∈ Finset.range q, img i ⊆ Finset.Ioc (s m + 1) (s (m + 1) + q - 1) := by
    intro i hi y hy
    rw [Finset.mem_range] at hi
    simp only [himg, Finset.mem_image, cn, Finset.mem_filter, Finset.mem_Ioc] at hy
    obtain ⟨t, ⟨⟨ht1, ht2⟩, hadj⟩, rfl⟩ := hy
    have hle := sh_le hm hi
    rw [Finset.mem_Ioc]
    refine ⟨?_, by omega⟩
    by_cases h0 : sh q m i = 0
    · rcases sh_eq_zero hi h0 with rfl | ⟨-, hf⟩
      · rw [h0, Nat.add_zero]
        rcases Nat.lt_or_ge (s i + 1) t with h | h
        · exact h
        · exfalso; have : t = s i + 1 := by omega
          subst this; exact G.irrefl hadj
      · exact hf.elim
    · omega
  have hdisj : ∀ i ∈ (Finset.range q : Set ℕ), ∀ j ∈ (Finset.range q : Set ℕ), i ≠ j →
      Disjoint (img i) (img j) := by
    have key : ∀ i j, i < q → j < q → sh q m i < sh q m j → ∀ t t', s m < t → t ≤ s (m + 1) →
        s m < t' → t' ≤ s (m + 1) → G.Adj (f (s i + 1)) (f t) → G.Adj (f (s j + 1)) (f t') →
        t + sh q m i = t' + sh q m j → False := by
      intro i j hi hj hlt t t' ht1 ht2 ht1' ht2' ha ha' heq
      have hlei := sh_le hm hi
      have hlej := sh_le hm hj
      set bi := bp c s m i with hbi
      set bj := bp c s m j with hbj
      have fbi : f bi = f (s i) := by
        simp only [hbi, bp]; split_ifs
        · exact hD.shift rfl
        · rfl
      have fbj : f bj = f (s j) := by
        simp only [hbj, bp]; split_ifs
        · exact hD.shift rfl
        · rfl
      have fbi1 : f (bi + 1) = f (s i + 1) := by
        simp only [hbi, bp]; split_ifs
        · exact hD.shift (by omega)
        · rfl
      have fbj1 : f (bj + 1) = f (s j + 1) := by
        simp only [hbj, bp]; split_ifs
        · exact hD.shift (by omega)
        · rfl
      have hord : bj < bi := by
        have hsij : ∀ a b, a < b → b < q → s a < s b := fun a b h hb => hs a b h (by omega)
        simp only [hbi, hbj, bp]
        unfold sh at hlt
        by_cases hi' : i ≤ m <;> by_cases hj' : j ≤ m <;>
          simp only [hi', hj', if_true, if_false] at hlt ⊢
        · have := hsij j i (by omega) hi; omega
        · have := hsq j hj; have := hs0 i (by omega); omega
        · omega
        · have := hsij j i (by omega) hi; omega
      have hbi_le : bi ≤ s m + c := by
        simp only [hbi, bp]; split_ifs with h
        · rcases Nat.lt_or_ge i m with h' | h'
          · have := hs i m h' (by omega); omega
          · have : i = m := by omega
            subst this; omega
        · have := hsq i hi; have := hs0 m (by omega); omega
      have ht_le : t ≤ bj := by
        simp only [hbj, bp]; split_ifs with h
        · have := hs0 j (by omega)
          have : s (m + 1) ≤ s q := by
            rcases Nat.lt_or_ge (m + 1) q with h' | h'
            · exact (hs _ _ h' le_rfl).le
            · rw [show m + 1 = q by omega]
          omega
        · have : s (m + 1) ≤ s j := by
            rcases Nat.lt_or_ge (m + 1) j with h' | h'
            · exact (hs _ _ h' (by omega)).le
            · rw [show m + 1 = j by omega]
          omega
      have hX : PH G f (f bj) (f bi) (q - 1) := by
        rw [fbi, fbj]
        rcases Nat.lt_or_ge i j with h | h
        · exact (hph i hi j hj h).symm
        · have hne : i ≠ j := fun h' => by subst h'; omega
          exact hph j hj i hi (by omega)
      obtain ⟨X, hXo, hXl, h1, h2⟩ := hX
      have := R3 hD hXo (b := bj) (j := bi - bj) (p := t' + c - bj) (q := t + c - bj)
        (by omega) (by omega) (by omega) (by omega) h1
        (by rw [show bj + (bi - bj) = bi by omega]; exact h2)
        (by rw [fbj1, show bj + (t' + c - bj) = t' + c by omega, hD.shift rfl]; exact ha')
        (by rw [show bj + (bi - bj) + 1 = bi + 1 by omega, fbi1,
              show bj + (t + c - bj) = t + c by omega, hD.shift rfl]; exact ha)
      omega
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [himg, Finset.mem_image, cn, Finset.mem_filter, Finset.mem_Ioc] at hy hy'
    obtain ⟨t, ⟨⟨ht1, ht2⟩, ha⟩, rfl⟩ := hy
    obtain ⟨t', ⟨⟨ht1', ht2'⟩, ha'⟩, heq⟩ := hy'
    rcases Nat.lt_trichotomy (sh q m i) (sh q m j) with h | h | h
    · exact key i j hi hj h t t' ht1 ht2 ht1' ht2' ha ha' heq.symm
    · exact hij (sh_inj hm hi hj h)
    · exact key j i hj hi h t' t ht1' ht2' ht1 ht2 ha' ha heq
  have hU := Finset.card_biUnion (s := Finset.range q) (t := img) hdisj
  have hU2 := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
  rw [Nat.card_Ioc] at hU2
  simp only [hcard] at hU
  omega
lemma succ_count (hD : Cy G c f) (hC : Comp G f H) {q : ℕ} (hq1 : 1 ≤ q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card) + 2 * q ≤ c + q * q := by
  have hmono : ∀ m, m ≤ q → s 0 ≤ s m := by
    intro m hm; rcases Nat.eq_zero_or_pos m with rfl | h
    · exact le_rfl
    · exact (hs 0 m h hm).le
  have hsplit : ∀ x M, M ≤ q → (cn G f x (s 0) (s M)).card =
      ∑ m ∈ Finset.range M, (cn G f x (s m) (s (m + 1))).card := by
    intro x M
    induction M with
    | zero => intro _; simp [cn]
    | succ M ih =>
      intro hM
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact cn_split x (hmono M (by omega)) (hs M (M + 1) (by omega) hM).le
  have h1 : ∀ i, (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card =
      ∑ m ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card := by
    intro i; rw [← hq]; exact hsplit _ q le_rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have harc : ∀ m ∈ Finset.range q,
      (∑ i ∈ Finset.range q, (cn G f (f (s i + 1)) (s m) (s (m + 1))).card) + s m + 2 ≤
        s (m + 1) + q := fun m hm =>
    arc_bound hD hC (Finset.mem_range.mp hm) hs hq hatt hph
  have hsum := Finset.sum_le_sum harc
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have htel : ∑ m ∈ Finset.range q, s (m + 1) = (∑ m ∈ Finset.range q, s m) + s q - s 0 := by
    have e1 := Finset.sum_range_succ' (fun m => s m) q
    have e2 := Finset.sum_range_succ (fun m => s m) q
    omega
  have h0 : s 0 ≤ (∑ m ∈ Finset.range q, s m) := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ']; omega
  rw [htel, hq] at hsum
  have : (∑ m ∈ Finset.range q, s m) + (s 0 + c) - s 0 = (∑ m ∈ Finset.range q, s m) + c := by
    omega
  rw [this] at hsum
  nlinarith
end count
section degsum
variable [DecidableRel G.Adj]
def Rest (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ (Finset.range c).image f ∧ y ∉ H)
lemma offCs (hC : Comp G f H) : ∀ y ∈ H, y ∉ (Finset.range c).image f := by
  intro y hy hyC
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hyC
  exact hC.off y hy t ht
lemma deg_split (hC : Comp G f H) (x : V) : G.degree x =
    ((G.neighborFinset x).filter (· ∈ (Finset.range c).image f)).card +
      ((G.neighborFinset x).filter (· ∈ H)).card +
      ((G.neighborFinset x).filter (· ∈ Rest c f H)).card := by
  set Cs := (Finset.range c).image f with hCs
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset x) (· ∈ Cs)]
  have : ((G.neighborFinset x).filter (fun a => ¬ a ∈ Cs)) =
      ((G.neighborFinset x).filter (· ∈ H)) ∪ ((G.neighborFinset x).filter (· ∈ Rest c f H)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_union, Rest, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hy : y ∈ H
      · exact Or.inl ⟨h1, hy⟩
      · exact Or.inr ⟨h1, h2, hy⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, offCs hC y h2⟩
      · exact ⟨h1, h2⟩
  rw [this, Finset.card_union_of_disjoint, Nat.add_assoc]
  rw [Finset.disjoint_left]
  intro y h1 h2
  simp only [Finset.mem_filter, Rest, Finset.mem_univ, true_and] at h1 h2
  exact h2.2.2 h1.2
lemma n_split (hD : Cy G c f) (hC : Comp G f H) :
    Fintype.card V = c + H.card + (Rest c f H).card := by
  set Cs := (Finset.range c).image f with hCs
  have hcs : Cs.card = c := card_cset hD
  have : (Finset.univ : Finset V) = Cs ∪ H ∪ Rest c f H := by
    ext y; simp only [Finset.mem_univ, Finset.mem_union, Rest, Finset.mem_filter, true_iff]
    tauto
  have hu : Fintype.card V = (Cs ∪ H ∪ Rest c f H).card := by rw [← this, Finset.card_univ]
  rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hcs]
  · rw [Finset.disjoint_left]; intro y h1 h2; exact offCs hC y h2 h1
  · rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Rest, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases Finset.mem_union.mp h1 with h | h
    · exact h2.1 h
    · exact h2.2 h
lemma succ_deg (hD : Cy G c f) (hC : Comp G f H) {q : ℕ} (hq1 : 1 ≤ q) {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (hq : s q = s 0 + c)
    (hatt : ∀ i < q, Att G f H (s i))
    (hph : ∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) (q - 1)) :
    (∑ i ∈ Finset.range q, G.degree (f (s i + 1))) + 2 * q + H.card ≤
      Fintype.card V + q * q := by
  have hSC := succ_count hD hC hq1 hs hq hatt hph
  have hsq : ∀ i, i < q → s i < s 0 + c := by intro i hi; rw [← hq]; exact hs i q hi le_rfl
  have hs0 : ∀ i, i ≤ q → s 0 ≤ s i := by
    intro i hi; rcases Nat.eq_zero_or_pos i with rfl | h
    · exact le_rfl
    · exact (hs 0 i h hi).le
  have hCpart : ∀ i, ((G.neighborFinset (f (s i + 1))).filter
      (· ∈ (Finset.range c).image f)).card = (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card := by
    intro i; rw [← card_on_cycle hD (s 0)]; rfl
  have sH : ∀ i < q, ((G.neighborFinset (f (s i + 1))).filter (· ∈ H)).card = 0 := by
    intro i hi
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyH
    exact G1 hD hC (hatt i hi) y hyH ((mem_neighborFinset _ _ _).mp hy)
  have hdisj : ∀ i ∈ (Finset.range q : Set ℕ), ∀ j ∈ (Finset.range q : Set ℕ), i ≠ j →
      Disjoint ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))
        ((G.neighborFinset (f (s j + 1))).filter (· ∈ Rest c f H)) := by
    have key : ∀ i j, i < j → j < q → Disjoint
        ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))
        ((G.neighborFinset (f (s j + 1))).filter (· ∈ Rest c f H)) := by
      intro i j hij hj
      have hlt := hs i j hij (by omega)
      have hjc := hsq j hj
      have hi0 := hs0 i (by omega)
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [Finset.mem_filter, mem_neighborFinset, Rest, Finset.mem_univ, true_and] at h1 h2
      have hatj : Att G f H (s i + (s j - s i)) := by
        rw [show s i + (s j - s i) = s j by omega]; exact hatt j hj
      refine G3 hD hC (hatt i (by omega)) hatj (by omega) (by omega) h1.2.2
        (fun t ht => h1.2.1 (ht ▸ hD.mem_cset t)) h1.1 ?_
      rw [show s i + (s j - s i) + 1 = s j + 1 by omega]; exact h2.1.symm
    intro i hi j hj hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h (by simpa using hj)
    · exact (key j i h (by simpa using hi)).symm
  have hR := Finset.card_biUnion (s := Finset.range q)
    (t := fun i => (G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H)) hdisj
  have hR2 : ((Finset.range q).biUnion
      (fun i => (G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H))).card ≤
      (Rest c f H).card := by
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hy
    obtain ⟨_, _, _, h⟩ := hy; exact h
  have hdeg : ∀ i ∈ Finset.range q, G.degree (f (s i + 1)) =
      (cn G f (f (s i + 1)) (s 0) (s 0 + c)).card +
        ((G.neighborFinset (f (s i + 1))).filter (· ∈ Rest c f H)).card := by
    intro i hi
    rw [deg_split hC, hCpart, sH i (Finset.mem_range.mp hi), Nat.add_zero]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib]
  have hn := n_split hD hC
  omega
lemma vert_deg (hD : Cy G c f) (hC : Comp G f H) {v : V} (hv : v ∈ H) {q : ℕ} {s : ℕ → ℕ}
    (hN : ∀ t, G.Adj v (f t) → ∃ i < q, f t = f (s i)) :
    G.degree v + 1 ≤ H.card + q := by
  have hvR : ((G.neighborFinset v).filter (· ∈ Rest c f H)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyR
    simp only [Rest, Finset.mem_filter, Finset.mem_univ, true_and] at hyR
    rcases hC.cl v hv y ((mem_neighborFinset _ _ _).mp hy) with h | ⟨t, rfl⟩
    · exact hyR.2 h
    · exact hyR.1 (hD.mem_cset t)
  have hvH : ((G.neighborFinset v).filter (· ∈ H)).card + 1 ≤ H.card := by
    have : (G.neighborFinset v).filter (· ∈ H) ⊆ H.erase v := by
      intro y hy
      simp only [Finset.mem_filter, mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.1).symm, hy.2⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hv] at this
    have : 1 ≤ H.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hvC : ((G.neighborFinset v).filter (· ∈ (Finset.range c).image f)).card ≤ q := by
    have : (G.neighborFinset v).filter (· ∈ (Finset.range c).image f) ⊆
        (Finset.range q).image (fun i => f (s i)) := by
      intro y hy
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_image, Finset.mem_range] at hy
      obtain ⟨hadj, t, -, rfl⟩ := hy
      obtain ⟨i, hi, he⟩ := hN t hadj
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he.symm⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  rw [deg_split hC, hvR]
  omega
end degsum
section link
variable [DecidableRel G.Adj]
structure Link (G : SimpleGraph V) (H : Finset V) (Q : List V) (R : ℕ → List V) (u : ℕ → V) :
    Prop where
  vl : VL G H Q
  r : ∀ i < Q.length, VL G H (R i) ∧ (R i).head? = Q[i]? ∧ (R i).getLast? = some (u i) ∧
    ∀ x ∈ R i, x ∈ Q → Q[i]? = some x
  disj : ∀ i < Q.length, ∀ j < Q.length, i ≠ j → ∀ x ∈ R i, x ∉ R j
lemma decomp (Q : List V) {a b : ℕ} (hab : a < b) (hb : b < Q.length) :
    ∃ Q1 M Q2, Q = Q1 ++ Q[a] :: (M ++ Q[b] :: Q2) ∧ M.length = b - a - 1 := by
  refine ⟨Q.take a, (Q.drop (a + 1)).take (b - a - 1), Q.drop (b + 1), ?_, ?_⟩
  · have e1 : Q.drop a = Q[a] :: Q.drop (a + 1) := List.drop_eq_getElem_cons (by omega)
    have e2 : (Q.drop (a + 1)).drop (b - a - 1) = Q[b] :: Q.drop (b + 1) := by
      rw [List.drop_drop, show a + 1 + (b - a - 1) = b by omega]
      exact List.drop_eq_getElem_cons hb
    calc Q = Q.take a ++ Q.drop a := (List.take_append_drop a Q).symm
      _ = Q.take a ++ Q[a] :: ((Q.drop (a + 1)).take (b - a - 1) ++
          (Q.drop (a + 1)).drop (b - a - 1)) := by rw [e1, List.take_append_drop]
      _ = _ := by rw [e2]
  · simp only [List.length_take, List.length_drop]; omega
lemma getLast?_cons_of {a x : V} {M : List V} (h : M.getLast? = some x) :
    (a :: M).getLast? = some x := by
  cases M with
  | nil => simp at h
  | cons m M' => rw [List.getLast?_cons_cons]; exact h
lemma ph_link (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) {a b : ℕ} (hab : a < b) (hb : b < Q.length) {x y : V}
    (hx : G.Adj (u a) x) (hy : G.Adj (u b) y) : PH G f x y (b - a + 1) := by
  obtain ⟨Q1, M, Q2, hQ, hM⟩ := decomp Q hab hb
  obtain ⟨qa, hqa⟩ : ∃ qa, qa = Q[a] := ⟨_, rfl⟩
  obtain ⟨qb, hqb⟩ : ∃ qb, qb = Q[b] := ⟨_, rfl⟩
  rw [← hqa, ← hqb] at hQ
  have gqa : Q[a]? = some qa := by rw [hqa]; exact List.getElem?_eq_getElem _
  have gqb : Q[b]? = some qb := by rw [hqb]; exact List.getElem?_eq_getElem _
  obtain ⟨hRa, hRah, hRal, hRaQ⟩ := hL.r a (by omega)
  obtain ⟨hRb, hRbh, hRbl, hRbQ⟩ := hL.r b hb
  rw [gqa] at hRah hRaQ
  rw [gqb] at hRbh hRbQ
  have hdis := hL.disj a (by omega) b hb (by omega)
  obtain ⟨hQn, hQc, hQH⟩ := hL.vl
  rw [hQ] at hQn hQc hQH
  have hinf : (qa :: (M ++ [qb])) <:+: Q1 ++ qa :: (M ++ qb :: Q2) :=
    ⟨Q1, Q2, by simp⟩
  have hch : (qa :: (M ++ [qb])).IsChain G.Adj := chain_sub hQc hinf
  have hnd : (qa :: (M ++ [qb])).Nodup := hQn.sublist hinf.sublist
  have hMQ : ∀ z ∈ M, z ∈ Q := by
    intro z hz; rw [hQ]; simp [hz]
  have hMH : ∀ z ∈ M, z ∈ H := fun z hz => hQH z (by simp [hz])
  have hqaM : qa ∉ M := by
    intro h; exact (List.nodup_cons.mp hnd).1 (List.mem_append_left _ h)
  have hqbM : qb ∉ M := by
    intro h
    have := (List.nodup_cons.mp hnd).2
    rw [List.nodup_append] at this
    exact this.2.2 qb h qb (by simp) rfl
  have hMnd : M.Nodup := ((List.nodup_cons.mp hnd).2).sublist (List.sublist_append_left _ _)
  have hRane : R a ≠ [] := by intro h; rw [h] at hRah; simp at hRah
  refine ⟨(R a).reverse ++ (M ++ R b), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hRane]
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hRa.1, ⟨hMnd, hRb.1, ?_⟩, ?_⟩
    · intro z hz w hw hzw; subst hzw
      have := hRbQ z hw (hMQ z hz)
      exact hqbM (by cases this; exact hz)
    · intro z hz w hw hzw; subst hzw
      rw [List.mem_reverse] at hz
      rcases List.mem_append.mp hw with hw | hw
      · have := hRaQ z hz (hMQ z hw); cases this; exact hqaM hw
      · exact hdis z hz hw
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨List.isChain_reverse.mpr (hRa.2.1.imp (fun _ _ h => h.symm)), ⟨?_, hRb.2.1, ?_⟩, ?_⟩
    · exact chain_sub hch ⟨[qa], [qb], by simp⟩
    · intro z hz w hw
      rw [hRbh] at hw; cases hw
      have h2 : ((qa :: M) ++ [qb]).IsChain G.Adj := by simpa using hch
      rw [List.isChain_append] at h2
      exact h2.2.2 z (getLast?_cons_of hz) qb (by simp)
    · intro z hz w hw
      rw [List.getLast?_reverse, hRah] at hz; cases hz
      have h1 := (List.isChain_cons.mp hch).1
      apply h1
      cases M with
      | nil => simp at hw ⊢; rw [hRbh] at hw; simpa using hw
      | cons m M' => simpa using hw
  · intro z hz t ht
    rcases List.mem_append.mp hz with hz | hz
    · exact hC.off z (hRa.2.2 z (List.mem_reverse.mp hz)) t ht
    · rcases List.mem_append.mp hz with hz | hz
      · exact hC.off z (hMH z hz) t ht
      · exact hC.off z (hRb.2.2 z hz) t ht
  · have h1 : 1 ≤ (R a).length := List.length_pos_iff.mpr hRane
    have h2 : 1 ≤ (R b).length := List.length_pos_iff.mpr (by intro h; rw [h] at hRbh; simp at hRbh)
    simp only [List.length_append, List.length_reverse]; omega
  · intro z hz
    have : ((R a).reverse ++ (M ++ R b)).head? = some (u a) := by
      rw [List.head?_append, List.head?_reverse, hRal]; rfl
    rw [this] at hz; cases hz; exact hx.symm
  · intro z hz
    have : ((R a).reverse ++ (M ++ R b)).getLast? = some (u b) := by
      rw [List.getLast?_append, List.getLast?_append, hRbl]; rfl
    rw [this] at hz; cases hz; exact hy
def Sx (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (u : ℕ → V) (p t : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun i => G.Adj (u i) (f t))
lemma gap (hD : Cy G c f) (hC : Comp G f H) {Q : List V} {R : ℕ → List V} {u : ℕ → V}
    (hL : Link G H Q R u) {x y : ℕ} (hxy : x < y) (hyc : y ≤ x + c)
    (hA : (Sx G f u Q.length x).Nonempty) (hB : (Sx G f u Q.length y).Nonempty) :
    (Sx G f u Q.length x).card + (Sx G f u Q.length y).card + 2 ≤ 2 * (y - x) := by
  set A := Sx G f u Q.length x with hAdef
  set B := Sx G f u Q.length y with hBdef
  have memA : ∀ i ∈ A, i < Q.length ∧ G.Adj (u i) (f x) := by
    intro i hi; simpa [hAdef, Sx] using hi
  have memB : ∀ i ∈ B, i < Q.length ∧ G.Adj (u i) (f y) := by
    intro i hi; simpa [hBdef, Sx] using hi
  have useR : ∀ K, PH G f (f x) (f y) K → K + 1 ≤ y - x := by
    intro K ⟨X, hX, hK, h1, h2⟩
    have := R1 hD hX (b := x) (j := y - x) (by omega) (by omega) h1
      (by rw [show x + (y - x) = y by omega]; exact h2)
    omega
  have pair : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → (a < b → b - a + 2 ≤ y - x) ∧ (b < a → a - b + 2 ≤ y - x) := by
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := memA a ha
    obtain ⟨hb1, hb2⟩ := memB b hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := useR _ (ph_link hC hL h hb1 ha2 hb2); omega
    · have := useR _ (ph_link hC hL h ha1 hb2 ha2).symm; omega
  set a1 := A.min' hA
  set a2 := A.max' hA
  set b1 := B.min' hB
  set b2 := B.max' hB
  have ha1 : a1 ∈ A := A.min'_mem hA
  have ha2 : a2 ∈ A := A.max'_mem hA
  have hb1 : b1 ∈ B := B.min'_mem hB
  have hb2 : b2 ∈ B := B.max'_mem hB
  have hcA : A.card ≤ a2 + 1 - a1 := by
    have : A ⊆ Finset.Icc a1 a2 := fun i hi =>
      Finset.mem_Icc.mpr ⟨A.min'_le i hi, A.le_max' i hi⟩
    have := Finset.card_le_card this; rwa [Nat.card_Icc] at this
  have hcB : B.card ≤ b2 + 1 - b1 := by
    have : B ⊆ Finset.Icc b1 b2 := fun i hi =>
      Finset.mem_Icc.mpr ⟨B.min'_le i hi, B.le_max' i hi⟩
    have := Finset.card_le_card this; rwa [Nat.card_Icc] at this
  have o1 : a1 ≤ a2 := A.min'_le a2 ha2
  have o2 : b1 ≤ b2 := B.min'_le b2 hb2
  by_cases e1 : a1 = b2
  · by_cases e2 : a2 = b1
    ·
      have hA1 : A.card ≤ 1 := by omega
      have hB1 : B.card ≤ 1 := by omega
      obtain ⟨hi1, hi2⟩ := memA a1 ha1
      obtain ⟨-, hi3⟩ := memB b2 hb2
      rw [← e1] at hi3
      have : 2 ≤ y - x := by
        have := useR 1 ⟨[u a1], ⟨by simp, by simp, by simp, fun z hz t ht => ?_⟩, by simp,
          by intro z hz; simp at hz; subst hz; exact hi2.symm,
          by intro z hz; simp at hz; subst hz; exact hi3⟩
        · omega
        · simp at hz; subst hz
          obtain ⟨hR, hRh, hRl, -⟩ := hL.r a1 hi1
          exact hC.off _ (hR.2.2 _ (List.mem_of_getLast? hRl)) t ht
      omega
    · have := pair a2 ha2 b1 hb1 e2; omega
  · by_cases e2 : a2 = b1
    · have := pair a1 ha1 b2 hb2 e1; omega
    · have := pair a1 ha1 b2 hb2 e1; have := pair a2 ha2 b1 hb1 e2; omega
end link
section linked
variable [DecidableRel G.Adj]
def KSep (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card + 1 ≤ k → ∀ X : Finset V, (∀ a ∈ X, a ∉ S) →
    (∀ a ∈ X, ∀ b, G.Adj a b → b ∉ S → b ∈ X) → X.Nonempty → ∀ y, y ∉ S → y ∉ X → False
lemma mem_cset_iff (hD : Cy G c f) (y : V) : y ∈ (Finset.range c).image f ↔ ∃ t, f t = y := by
  constructor
  · intro h; obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h; exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩; exact hD.mem_cset t
lemma k_le_c (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) (hH : H.Nonempty) :
    k ≤ c := by
  set A := ((Finset.range c).image f).filter (fun y => ∃ z ∈ H, G.Adj y z) with hA
  by_contra hlt
  push_neg at hlt
  have hAc : A.card ≤ c := (Finset.card_filter_le _ _).trans (card_cset hD).le
  have hclos : ∀ a ∈ H, ∀ b, G.Adj a b → b ∉ A → b ∈ H := by
    intro a ha b hab hbA
    rcases hC.cl a ha b hab with h | ⟨t, rfl⟩
    · exact h
    · exact absurd (Finset.mem_filter.mpr ⟨hD.mem_cset t, a, ha, hab.symm⟩) hbA
  have hHA : ∀ a ∈ H, a ∉ A := by
    intro a ha haA
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (Finset.mem_filter.mp haA).1
    exact hC.off a ha t ht
  by_cases hne : A.Nonempty
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨hyC, z, hz, hyz⟩ := Finset.mem_filter.mp hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hyC
    refine hK A (by omega) H hHA hclos hH (f (t + 1)) ?_ ?_
    · intro h
      obtain ⟨-, z', hz', h'⟩ := Finset.mem_filter.mp h
      exact G1 hD hC ⟨z, hz, hyz⟩ z' hz' h'
    · intro h; exact hC.off _ h (t + 1) rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine hK A (by rw [hne]; simp; omega) H hHA hclos hH (f 0) ?_ ?_
    · rw [hne]; simp
    · intro h; exact hC.off _ h 0 rfl
lemma chain_in_H (hC : Comp G f H) : ∀ l : List V, l.IsChain G.Adj → (∀ x ∈ l.head?, x ∈ H) →
    (∀ x ∈ l, ∀ t, f t ≠ x) → ∀ x ∈ l, x ∈ H
  | [], _, _, _ => by simp
  | [a], _, h1, _ => by simpa using h1
  | a :: b :: l, hch, h1, hoff => by
    have ha : a ∈ H := h1 a rfl
    rw [List.isChain_cons_cons] at hch
    have hb : b ∈ H := by
      rcases hC.cl a ha b hch.1 with h | ⟨t, ht⟩
      · exact h
      · exact absurd ht (hoff b (by simp) t)
    have := chain_in_H hC (b :: l) hch.2 (by simpa using hb)
      (fun x hx => hoff x (List.mem_cons_of_mem a hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact this x hx
lemma sep_ge (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) {D : Finset V}
    (hDH : D ⊆ H) (hDk : k + 1 ≤ D.card) (S : Finset V)
    (hS : ∀ l, ABP G D ((Finset.range c).image f) l → ∃ x ∈ l, x ∈ S) : k ≤ S.card := by
  by_contra hlt
  push_neg at hlt
  have hH : H.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega); exact ⟨x, hDH hx⟩
  have hkc := k_le_c hD hC hK hH
  obtain ⟨d0, hd0D, hd0S⟩ : ∃ d ∈ D, d ∉ S := by
    by_contra h; push_neg at h
    have := Finset.card_le_card (show D ⊆ S from h); omega
  obtain ⟨y, hyC, hyS⟩ : ∃ y ∈ (Finset.range c).image f, y ∉ S := by
    by_contra h; push_neg at h
    have := Finset.card_le_card (show (Finset.range c).image f ⊆ S from h)
    rw [card_cset hD] at this; omega
  classical
  set X : Finset V := Finset.univ.filter (fun z => ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
    (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩) with hX
  have memX : ∀ z, z ∈ X ↔ ∃ hz : z ∉ S, ∃ d, ∃ hd : d ∉ S, d ∈ D ∧
      (G.induce ((S : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨z, hz⟩ := by
    intro z; simp [hX]
  refine hK S (by omega) X (fun a ha => ((memX a).mp ha).1) ?_ ⟨d0, (memX d0).mpr
    ⟨hd0S, d0, hd0S, hd0D, Reachable.refl _⟩⟩ y hyS ?_
  · intro a ha b hab hbS
    obtain ⟨haS, d, hdS, hdD, hr⟩ := (memX a).mp ha
    exact (memX b).mpr ⟨hbS, d, hdS, hdD, hr.trans (Adj.reachable (G := G.induce ((S : Set V)ᶜ))
      (u := ⟨a, haS⟩) (v := ⟨b, hbS⟩) hab)⟩
  · intro hy
    obtain ⟨hyS', d, hdS, hdD, hr⟩ := (memX y).mp hy
    obtain ⟨w⟩ := hr
    obtain ⟨p, hp⟩ := w.toPath
    obtain ⟨x, hx, hxS⟩ := hS (p.support.map Subtype.val) ⟨hp.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr p.isChain_adj_support,
      ⟨d, hdD, by rw [← Walk.cons_tail_support p, List.map_cons, List.head?_cons]⟩,
      ⟨y, hyC, by rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
        Walk.getLast_support]; rfl⟩⟩
    obtain ⟨x', -, rfl⟩ := List.mem_map.mp hx
    exact x'.2 hxS
lemma path_parts (hD : Cy G c f) (hC : Comp G f H) {D : Finset V} (hDH : D ⊆ H) {l : List V}
    (hl : ABP G D ((Finset.range c).image f) l ∧ (∀ x ∈ l.tail, x ∉ D) ∧
      (∀ x ∈ l.dropLast, x ∉ (Finset.range c).image f)) :
    ∃ d a w M, l = M ++ [a] ∧ M.head? = some d ∧ M.getLast? = some w ∧ d ∈ D ∧
      (∃ t, f t = a) ∧ G.Adj w a ∧ (∀ x ∈ M, x ∈ H) ∧ (∀ x ∈ M.tail, x ∉ D) ∧ M.Nodup ∧
      M.IsChain G.Adj := by
  obtain ⟨⟨hnd, hch, ⟨d, hd, hdh⟩, ⟨a, ha, hal⟩⟩, htl, hdl⟩ := hl
  have hne : l ≠ [] := by intro h; rw [h] at hdh; simp at hdh
  have hsplit : l = l.dropLast ++ [a] := by
    have h := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hal
    rw [← hal]; exact h.symm
  set M := l.dropLast with hM
  have hMne : M ≠ [] := by
    intro h
    rw [h] at hsplit; rw [hsplit] at hdh; simp at hdh; subst hdh
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp ha
    exact hC.off _ (hDH hd) t ht
  have hMh : M.head? = some d := by
    rw [hsplit, List.head?_append] at hdh
    obtain ⟨m, M', hm⟩ := List.ne_nil_iff_exists_cons.mp hMne
    rw [hm] at hdh ⊢; simpa using hdh
  obtain ⟨w, hw⟩ : ∃ w, M.getLast? = some w := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hMne); exact ⟨w, hw⟩
  rw [hsplit] at hnd hch
  have hMch : M.IsChain G.Adj := (List.isChain_append.mp hch).1
  have hwa : G.Adj w a := (List.isChain_append.mp hch).2.2 w hw a rfl
  have hMoff : ∀ x ∈ M, ∀ t, f t ≠ x := by
    intro x hx t ht; exact hdl x hx (by rw [← ht]; exact hD.mem_cset t)
  refine ⟨d, a, w, M, hsplit, hMh, hw, hd, (mem_cset_iff hD a).mp ha, hwa,
    chain_in_H hC M hMch (by rw [hMh]; intro x hx; cases hx; exact hDH hd) hMoff, ?_,
    (List.nodup_append.mp hnd).1, hMch⟩
  intro x hx
  apply htl
  rw [hsplit]
  obtain ⟨m, M', hm⟩ := List.ne_nil_iff_exists_cons.mp hMne
  rw [hm] at hx ⊢; simp only [List.tail_cons] at hx; simp [hx]
lemma getLast?_tail_append {X M : List V} {d : V} (hX : X.tail ≠ []) (hXl : X.getLast? = some d)
    (hMh : M.head? = some d) : (X.tail ++ M.tail).getLast? = M.getLast? := by
  obtain ⟨m, M', rfl⟩ : ∃ m M', M = m :: M' := by
    cases M with
    | nil => simp at hMh
    | cons m M' => exact ⟨m, M', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hMh; subst hMh
  cases M' with
  | nil =>
    simp only [List.tail_cons, List.append_nil, List.getLast?_singleton]
    obtain ⟨x, X', rfl⟩ : ∃ x X', X = x :: X' := by
      cases X with
      | nil => simp at hX
      | cons x X' => exact ⟨x, X', rfl⟩
    simp only [List.tail_cons] at hX ⊢
    rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hX] at hXl
    rw [List.getLast?_eq_getLast_of_ne_nil hX]; simpa using hXl
  | cons m' M'' =>
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.tail_cons, List.getLast?_cons_cons]
lemma ends_linked (hC : Comp G f H) {D : Finset V} (hDH : D ⊆ H) {k : ℕ}
    {di dj wi wj ai aj : V} {Mi Mj X : List V}
    (hMih : Mi.head? = some di) (hMil : Mi.getLast? = some wi) (hMjh : Mj.head? = some dj)
    (hMjl : Mj.getLast? = some wj) (hwi : G.Adj wi ai) (hwj : G.Adj wj aj)
    (hMiH : ∀ x ∈ Mi, x ∈ H) (hMjH : ∀ x ∈ Mj, x ∈ H) (hMiD : ∀ x ∈ Mi.tail, x ∉ D)
    (hMjD : ∀ x ∈ Mj.tail, x ∉ D) (hMin : Mi.Nodup) (hMjn : Mj.Nodup) (hMic : Mi.IsChain G.Adj)
    (hMjc : Mj.IsChain G.Adj) (hdisj : ∀ x ∈ Mi, x ∉ Mj)
    (hX : HP G D di dj X) (hXk : k ≤ X.length) (hdd : di ≠ dj) :
    PH G f ai aj k := by
  obtain ⟨hXn, hXc, hXD, hXh, hXl⟩ := hX
  obtain ⟨x0, X', rfl⟩ : ∃ x0 X', X = x0 :: X' := by
    cases X with
    | nil => simp at hXh
    | cons x X' => exact ⟨x, X', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hXh; subst hXh
  have hX'ne : X' ≠ [] := by
    intro h; subst h; simp at hXl; exact hdd hXl
  obtain ⟨m0, Mj', rfl⟩ : ∃ m0 Mj', Mj = m0 :: Mj' := by
    cases Mj with
    | nil => simp at hMjh
    | cons m Mj' => exact ⟨m, Mj', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hMjh; subst hMjh
  have hdiMi : ∀ x ∈ Mi, x ∈ D → x = x0 := by
    intro x hx hxD
    obtain ⟨m, Mi', rfl⟩ : ∃ m Mi', Mi = m :: Mi' := by
      cases Mi with
      | nil => simp at hx
      | cons m Mi' => exact ⟨m, Mi', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hMih; subst hMih
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact absurd hxD (hMiD x hx)
  refine ⟨Mi.reverse ++ (X' ++ Mj'), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hX'ne]
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hMin, ⟨(List.nodup_cons.mp hXn).2, (List.nodup_cons.mp hMjn).2,
      ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy; exact hMjD x hy (hXD x (by simp [hx]))
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_reverse] at hx
      rcases List.mem_append.mp hy with hy | hy
      · have := hdiMi x hx (hXD x (by simp [hy])); subst this
        exact (List.nodup_cons.mp hXn).1 hy
      · exact hdisj x hx (List.mem_cons_of_mem _ hy)
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨List.isChain_reverse.mpr (hMic.imp (fun _ _ h => h.symm)),
      ⟨(List.isChain_cons.mp hXc).2, (List.isChain_cons.mp hMjc).2, ?_⟩, ?_⟩
    · intro x hx y hy
      have : x = m0 := by
        rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hX'ne] at hXl
        rw [List.getLast?_eq_getLast_of_ne_nil hX'ne] at hx; simp at hXl hx; rw [← hx, hXl]
      subst this
      exact (List.isChain_cons.mp hMjc).1 y hy
    · intro x hx y hy
      rw [List.getLast?_reverse, hMih] at hx; cases hx
      rw [List.head?_append] at hy
      obtain ⟨x1, X'', rfl⟩ := List.ne_nil_iff_exists_cons.mp hX'ne
      simp at hy; subst hy
      exact (List.isChain_cons.mp hXc).1 _ rfl
  · intro x hx t ht
    rcases List.mem_append.mp hx with hx | hx
    · exact hC.off x (hMiH x (List.mem_reverse.mp hx)) t ht
    · rcases List.mem_append.mp hx with hx | hx
      · exact hC.off x (hDH (hXD x (by simp [hx]))) t ht
      · exact hC.off x (hMjH x (by simp [hx])) t ht
  · simp only [List.length_append, List.length_reverse, List.length_cons] at hXk ⊢
    have : 1 ≤ Mi.length := List.length_pos_iff.mpr (by intro h; rw [h] at hMih; simp at hMih)
    omega
  · intro z hz
    rw [List.head?_append, List.head?_reverse, hMil] at hz; cases hz; exact hwi.symm
  · intro z hz
    have e := getLast?_tail_append (X := x0 :: X') (M := m0 :: Mj') (d := m0)
      (by simpa using hX'ne) hXl rfl
    simp only [List.tail_cons] at e
    rw [List.getLast?_append_of_ne_nil _ (by simp [hX'ne]), e, hMjl] at hz
    cases hz; exact hwj
lemma sort_pos {q c : ℕ} (hq : 1 ≤ q) (t : Fin q → ℕ) (ht : Function.Injective t)
    (htc : ∀ i, t i < c) :
    ∃ s : ℕ → ℕ, (∀ i j, i < j → j ≤ q → s i < s j) ∧ s q = s 0 + c ∧
      (∀ j < q, ∃ i, s j = t i) ∧ ∀ i, ∃ j < q, s j = t i := by
  set T := Finset.univ.image t with hT
  have hTc : T.card = q := by rw [hT, Finset.card_image_of_injective _ ht]; simp
  set τ := T.orderEmbOfFin hTc
  refine ⟨fun j => if h : j < q then τ ⟨j, h⟩ else τ ⟨0, hq⟩ + c, ?_,
    by simp only []; rw [dif_neg (lt_irrefl q), dif_pos (show 0 < q by omega)], ?_, ?_⟩
  · intro i j hij hj
    have hi : i < q := by omega
    simp only [dif_pos hi]
    by_cases hjq : j < q
    · simp only [dif_pos hjq]; exact τ.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
    · simp only [dif_neg hjq]
      have hm : τ ⟨i, hi⟩ ∈ T := T.orderEmbOfFin_mem hTc ⟨i, hi⟩
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
      have := htc a; rw [ha] at this; omega
  · intro j hj
    simp only [dif_pos hj]
    have hm : τ ⟨j, hj⟩ ∈ T := T.orderEmbOfFin_mem hTc ⟨j, hj⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
    exact ⟨a, ha.symm⟩
  · intro i
    have : t i ∈ Set.range τ := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))
    obtain ⟨⟨j, hj⟩, hji⟩ := this
    exact ⟨j, hj, by simp only [dif_pos hj]; exact hji⟩
lemma ends_sorted (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} {D : Finset V} (hDH : D ⊆ H)
    (hDl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ X, HP G D x y X ∧ k ≤ X.length) {q : ℕ} (hq : 1 ≤ q)
    (P : Fin q → List V)
    (hP : ∀ i, ABP G D ((Finset.range c).image f) (P i) ∧ (∀ x ∈ (P i).tail, x ∉ D) ∧
      (∀ x ∈ (P i).dropLast, x ∉ (Finset.range c).image f))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ s : ℕ → ℕ, (∀ i j, i < j → j ≤ q → s i < s j) ∧ s q = s 0 + c ∧
      (∀ j < q, Att G f H (s j)) ∧ (∀ i < q, ∀ j < q, i < j → PH G f (f (s i)) (f (s j)) k) ∧
      (∀ i, ∃ j < q, (P i).getLast? = some (f (s j))) := by
  have hc : 0 < c := by have := hD.three; omega
  choose d a w M hPM hMh hMl hdD hat hwa hMH hMD hMn hMc using
    fun i => path_parts hD hC hDH (hP i)
  choose tt htt using hat
  set t' : Fin q → ℕ := fun i => tt i % c with ht'
  have ft' : ∀ i, f (t' i) = a i := by intro i; simp only [ht']; rw [← hD.mod, htt]
  have aP : ∀ i, a i ∈ P i := by intro i; rw [hPM i]; simp
  have dP : ∀ i, d i ∈ P i := by
    intro i; rw [hPM i]; exact List.mem_append_left _ (List.mem_of_head? (hMh i))
  have wM : ∀ i, w i ∈ M i := fun i => List.mem_of_getLast? (hMl i)
  have tinj : Function.Injective t' := by
    intro i j hij
    by_contra hne
    have : a i = a j := by rw [← ft', ← ft', hij]
    exact hdisj i j hne _ (aP i) (this ▸ aP j)
  obtain ⟨s, hs, hsq, hs1, hs2⟩ := sort_pos hq t' tinj (fun i => Nat.mod_lt _ hc)
  refine ⟨s, hs, hsq, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi⟩ := hs1 j hj
    exact ⟨w i, hMH i _ (wM i), by rw [hi, ft']; exact (hwa i).symm⟩
  · intro i hi j hj hij
    obtain ⟨α, hα⟩ := hs1 i hi
    obtain ⟨β, hβ⟩ := hs1 j hj
    have hne : α ≠ β := by
      intro h; subst h; have := hs i j hij (by omega); omega
    have hdd : d α ≠ d β := fun h => hdisj α β hne _ (dP α) (h ▸ dP β)
    obtain ⟨X, hX, hXk⟩ := hDl _ (hdD α) _ (hdD β) hdd
    have hdM : ∀ x ∈ M α, x ∉ M β := by
      intro x hx hx'
      exact hdisj α β hne x (by rw [hPM α]; exact List.mem_append_left _ hx)
        (by rw [hPM β]; exact List.mem_append_left _ hx')
    rw [hα, hβ, ft', ft']
    exact ends_linked hC hDH (hMh α) (hMl α) (hMh β) (hMl β) (hwa α) (hwa β) (hMH α) (hMH β)
      (hMD α) (hMD β) (hMn α) (hMn β) (hMc α) (hMc β) hdM hX hXk hdd
  · intro i
    obtain ⟨j, hj, hji⟩ := hs2 i
    exact ⟨j, hj, by rw [hPM i, List.getLast?_concat, hji, ft']⟩
lemma linked_contra (hD : Cy G c f) (hC : Comp G f H) {δ k : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hk : 1 ≤ k) (hkn : Fintype.card V + k * (k - 1) ≤ (k + 1) * δ) (hK : KSep G k)
    {D : Finset V} (hDH : D ⊆ H) (hDk : k + 1 ≤ D.card)
    (hDl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ X, HP G D x y X ∧ k ≤ X.length) : False := by
  set Cs := (Finset.range c).image f with hCs
  have hsepk := sep_ge hD hC hK hDH hDk
  have hHD : D.card ≤ H.card := Finset.card_le_card hDH
  have hk1 : k * (k - 1) + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp; ring
  by_cases h : ∀ S : Finset V, (∀ l, ABP G D Cs l → ∃ x ∈ l, x ∈ S) → k + 1 ≤ S.card
  · obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs (k + 1) h
    obtain ⟨s, hs, hsq, hatt, hph, -⟩ := ends_sorted hD hC hDH hDl (by omega) P hP hdisj
    have := succ_deg hD hC (q := k + 1) (by omega) hs hsq hatt
      (fun i hi j hj hij => by simpa using hph i hi j hj hij)
    have hsum : (k + 1) * δ ≤ ∑ i ∈ Finset.range (k + 1), G.degree (f (s i + 1)) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (k + 1)) => hδ (f (s i + 1)))
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    omega
  · push_neg at h
    obtain ⟨S, hS, hSk⟩ := h
    have hSc : S.card = k := le_antisymm (by omega) (hsepk S hS)
    obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs k (fun S' hS' => hsepk S' hS')
    obtain ⟨s, hs, hsq, hatt, hph, hend⟩ := ends_sorted hD hC hDH hDl hk P hP hdisj
    have hmeet : ∀ i, ∃ x ∈ P i, x ∈ S := fun i => hS _ (hP i).1
    choose σ hσP hσS using hmeet
    have σinj : Function.Injective σ := by
      intro i j hij; by_contra hne; exact hdisj i j hne _ (hσP i) (hij ▸ hσP j)
    have himg : Finset.univ.image σ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hσS i
      · rw [Finset.card_image_of_injective _ σinj, hSc]; simp
    have onP : ∀ x ∈ S, ∃ i, x ∈ P i := by
      intro x hx; rw [← himg] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, hσP i⟩
    obtain ⟨v, hvD, hvS⟩ : ∃ v ∈ D, v ∉ S := by
      by_contra h'; push_neg at h'
      have := Finset.card_le_card (show D ⊆ S from h'); omega
    have hvH := hDH hvD
    have hN : ∀ t, G.Adj v (f t) → ∃ j < k, f t = f (s j) := by
      intro t hvt
      have hl : ABP G D Cs [v, f t] := ⟨by simp; intro h; exact hC.off v hvH t h.symm,
        by simp [hvt], ⟨v, hvD, rfl⟩, ⟨f t, hD.mem_cset t, rfl⟩⟩
      obtain ⟨x, hx, hxS⟩ := hS _ hl
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd hxS hvS
      · obtain ⟨i, hi⟩ := onP _ hxS
        obtain ⟨j, hj, hjl⟩ := hend i
        refine ⟨j, hj, ?_⟩
        have hne : P i ≠ [] := by intro h; rw [h] at hi; simp at hi
        have hsplit := List.dropLast_append_getLast hne
        rw [← hsplit] at hi
        rcases List.mem_append.mp hi with h1 | h1
        · exact absurd (hD.mem_cset t) ((hP i).2.2 _ h1)
        · simp at h1
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hjl
          simp at hjl; rw [h1, hjl]
    have hv := vert_deg hD hC hvH hN
    have hsd := succ_deg hD hC (q := k) hk hs hsq hatt
      (fun i hi j hj hij => (hph i hi j hj hij).mono (by omega))
    have hsum : k * δ ≤ ∑ i ∈ Finset.range k, G.degree (f (s i + 1)) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range k) => hδ (f (s i + 1)))
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
    have hvd := hδ v
    have e : (k + 1) * δ = k * δ + δ := by ring
    omega
end linked
section cyc
lemma HP.reverse' {D : Finset V} {x y : V} {X : List V} (h : HP G D x y X) : HP G D y x X.reverse :=
  ⟨List.nodup_reverse.mpr h.1, List.isChain_reverse.mpr (h.2.1.imp (fun _ _ h => h.symm)),
    fun z hz => h.2.2.1 z (List.mem_reverse.mp hz), by rw [List.head?_reverse]; exact h.2.2.2.2,
    by rw [List.getLast?_reverse]; exact h.2.2.2.1⟩
lemma arcs {l : List V} (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hcl : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    HP G l.toFinset l[i] l[j] ((l.drop i).take (j - i + 1)) ∧
      HP G l.toFinset l[j] l[i] (l.drop j ++ l.take (i + 1)) := by
  have hi : i < l.length := by omega
  constructor
  · refine ⟨(hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _),
      chain_sub (chain_sub hch (List.drop_suffix _ _).isInfix) (List.take_prefix _ _).isInfix,
      fun z hz => List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hz)), ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]; rfl
    · rw [List.getLast?_eq_getElem?]
      simp only [List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop]
      rw [show min (j - i + 1) (l.length - i) = j - i + 1 by omega]
      rw [if_pos (by omega), show i + (j - i + 1 - 1) = j by omega]
      exact List.getElem?_eq_getElem hj
  · have hdj : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd.sublist (List.drop_sublist _ _), hnd.sublist (List.take_sublist _ _), ?_⟩
      intro a ha b hb hab; subst hab
      have := List.disjoint_take_drop hnd (show i + 1 ≤ j by omega)
      exact this hb ha
    · rw [List.isChain_append]
      refine ⟨chain_sub hch (List.drop_suffix _ _).isInfix, chain_sub hch (List.take_prefix _ _).isInfix, ?_⟩
      intro a ha b hb
      have hne : l ≠ [] := by intro h; rw [h] at hj; simp at hj
      rw [List.getLast?_drop, if_neg (by omega)] at ha
      rw [List.head?_take, if_neg (by omega)] at hb
      exact hcl a ha b hb
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_toFinset.mpr (List.mem_of_mem_drop hz)
      · exact List.mem_toFinset.mpr (List.mem_of_mem_take hz)
    · rw [List.head?_append, hdj]; simp
    · rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega)),
        List.getLast?_eq_getElem?]
      simp only [List.length_take, List.getElem?_take]
      rw [show min (i + 1) l.length = i + 1 by omega, if_pos (by omega),
        show i + 1 - 1 = i by omega]
      exact List.getElem?_eq_getElem hi
lemma cyc_linked {H : Finset V} {k : ℕ} {l : List V} (hl : VL G H l)
    (hcl : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) (hL : 2 * k ≤ l.length + 2) :
    ∀ x ∈ l.toFinset, ∀ y ∈ l.toFinset, x ≠ y → ∃ X, HP G l.toFinset x y X ∧ k ≤ X.length := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
  have hij : i ≠ j := by intro h; subst h; exact hxy rfl
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨h1, h2⟩ := arcs hl.1 hl.2.1 hcl h hj
    by_cases hlen : k ≤ j - i + 1
    · refine ⟨_, h1, ?_⟩
      simp only [List.length_take, List.length_drop]; omega
    · refine ⟨_, h2.reverse', ?_⟩
      simp only [List.length_reverse, List.length_append, List.length_drop, List.length_take]
      omega
  · obtain ⟨h1, h2⟩ := arcs hl.1 hl.2.1 hcl h hi
    by_cases hlen : k ≤ i - j + 1
    · refine ⟨_, h1.reverse', ?_⟩
      simp only [List.length_reverse, List.length_take, List.length_drop]; omega
    · refine ⟨_, h2, ?_⟩
      simp only [List.length_append, List.length_drop, List.length_take]; omega
end cyc
section glue
variable [DecidableRel G.Adj]
def cyc {a : V} (C : G.Walk a a) : ℕ → V := fun t => C.getVert (t % C.length)
lemma cy_of {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference) :
    Cy G C.length (cyc C) := by
  have hc := hC.three_le_length
  refine ⟨hc, fun t => by simp [cyc], fun t => ?_, fun i j hi hj h => ?_, fun l hnd hcl => ?_⟩
  · simp only [cyc]
    have hlt : t % C.length < C.length := Nat.mod_lt _ (by omega)
    have hm : (t + 1) % C.length = (t % C.length + 1) % C.length := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < C.length by omega)]
    rw [hm]
    by_cases h : t % C.length + 1 < C.length
    · rw [Nat.mod_eq_of_lt h]; exact C.adj_getVert_succ hlt
    · have h' : t % C.length + 1 = C.length := by omega
      rw [h', Nat.mod_self, Walk.getVert_zero]
      have := C.adj_getVert_succ hlt
      rwa [h', Walk.getVert_length] at this
  · simp only [cyc, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact hC.getVert_injOn' (by simp; omega) (by simp; omega) h
  · by_cases h3 : l.length < 3
    · omega
    · obtain ⟨b, w, hw, hwl⟩ := cycle_of_CL l hnd hcl (by omega)
      rw [← hwl, hlong]; exact le_circumference w hw
lemma mem_support_cyc {a : V} (C : G.Walk a a) (hC : C.IsCycle) (y : V) :
    y ∈ C.support ↔ ∃ t, cyc C t = y := by
  have hc := hC.three_le_length
  constructor
  · intro hy
    obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    rcases Nat.lt_or_ge n C.length with h | h
    · exact ⟨n, by simp [cyc, Nat.mod_eq_of_lt h, hn]⟩
    · refine ⟨0, ?_⟩
      have : n = C.length := by omega
      subst this
      simp [cyc, ← hn, Walk.getVert_length]
  · rintro ⟨t, rfl⟩; exact Walk.getVert_mem_support _ _
lemma reach_mem {s : Set V} {x y : s} (w : (G.induce s).Walk x y) {z : s} (hz : z ∈ w.support) :
    (G.induce s).Reachable x z := ⟨w.takeUntil z hz⟩
def offWalk {a b : V} (w : G.Walk a b) : Set V := {v | v ∉ w.support}
end glue
end OMA.BondyK
end

section
namespace Graph189RootedPath
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {z u : V}
theorem bound_list {v : V} (P : G.Walk z v)
    (longest : ∀ {b} (Q : G.Walk z b), Q.IsPath → Q.length ≤ P.length)
    (L : List V) (h : L.head? = some z) (hc : L.IsChain G.Adj) (hn : L.Nodup) :
    L.length ≤ P.support.length := by
  have ne : L ≠ [] := by rintro rfl; simp at h
  have he : L.head ne = z := by simpa [List.head?_eq_some_head ne] using h
  subst z
  let Q := Walk.ofSupport L ne hc
  have qs : Q.support = L := Walk.support_ofSupport _ _
  have qp : Q.IsPath := Walk.IsPath.mk' (qs.symm ▸ hn)
  have le := longest Q qp
  have ql := Q.length_support
  rw [qs] at ql
  have pl := P.length_support
  omega
def pos (L : List V) (i : ℕ) (d : V) : V := L[i]?.getD d
theorem pos_eq (L : List V) (i : ℕ) (hi : i < L.length) (d : V) : pos L i d = L[i] := by
  simp [pos,List.getElem?_eq_getElem hi]
theorem take_last (L : List V) (i : ℕ) (hi : i < L.length) (d : V) :
    (L.take (i+1)).getLast? = some (pos L i d) := by
  rw [List.getLast?_take, pos_eq _ _ hi _]
  simp [List.getElem?_eq_getElem hi]
theorem drop_head (L : List V) (i : ℕ) (hi : i < L.length) (d : V) :
    (L.drop i).head? = some (pos L i d) := by
  rw [List.head?_drop, pos_eq _ _ hi _, List.getElem?_eq_getElem hi]
theorem bridge {A B : List V} {a b : V} (ca : A.IsChain G.Adj) (cb : B.IsChain G.Adj)
    (ha : A.getLast? = some a) (hb : B.head? = some b) (e : G.Adj a b) :
    (A ++ B).IsChain G.Adj := by
  apply ca.append cb
  simpa [ha,hb] using e
theorem insert_chain {L : List V} (hL : L.IsChain G.Adj) (i : ℕ) (hi : i < L.length)
    (X : List V) (x y : V) (hX : X.IsChain G.Adj) (hx : X.head? = some x)
    (hy : X.getLast? = some y) (d : V) (left : G.Adj (pos L i d) x)
    (right : i+1 < L.length → G.Adj y (pos L (i+1) d)) :
    ((L.take (i+1) ++ X) ++ L.drop (i+1)).IsChain G.Adj := by
  have pre := bridge (hL.take _) hX (take_last L i hi d) hx left
  apply pre.append (hL.drop _)
  intro a ha b hb
  have last : (L.take (i+1) ++ X).getLast? = some y := by simp [List.getLast?_append,hy]
  rw [last] at ha
  have eq : a = y := by simpa using ha.symm
  subst a
  by_cases hs : i+1 < L.length
  · rw [drop_head L _ hs d] at hb
    have eq : b = pos L (i+1) d := by simpa using hb.symm
    exact eq ▸ right hs
  · have emp : L.drop (i+1) = [] := by simp [List.drop_eq_nil_iff.mpr (by omega : L.length ≤ i+1)]
    simp [emp] at hb
theorem forbid_insert {L : List V} (head : L.head? = some z) (chain : L.IsChain G.Adj)
    (nodup : L.Nodup) (maximal : ∀ K : List V, K.head? = some z → K.IsChain G.Adj → K.Nodup → K.length ≤ L.length)
    (i : ℕ) (hi : i < L.length) (X : List V) (x y : V) (hX : X.IsChain G.Adj)
    (hx : X.head? = some x) (hy : X.getLast? = some y) (hn : X.Nodup) (dis : X.Disjoint L)
    (left : G.Adj (pos L i z) x) (right : i+1 < L.length → G.Adj y (pos L (i+1) z)) : False := by
  let A := L.take (i+1)
  let B := L.drop (i+1)
  have split : A ++ B = L := List.take_append_drop _ _
  have perm : ((A ++ X) ++ B).Perm (X ++ L) := by
    rw [← split, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have n := perm.nodup_iff.mpr (List.nodup_append'.mpr ⟨hn,nodup,dis⟩)
  have hd : ((A ++ X) ++ B).head? = some z := by simp [A,List.head?_append,List.head?_take,head]
  have le := maximal _ hd (insert_chain chain i hi X x y hX hx hy z left right) n
  have equal := perm.length_eq
  have nx : 0 < X.length := by cases X <;> simp_all
  rw [equal] at le
  simp only [List.length_append] at le
  omega
theorem forbid_cross {L : List V} (head : L.head? = some z) (chain : L.IsChain G.Adj)
    (nodup : L.Nodup) (maximal : ∀ K : List V, K.head? = some z → K.IsChain G.Adj → K.Nodup → K.length ≤ L.length)
    (outside : u ∉ L) (i j : ℕ) (hij : i < j) (hj : j+1 < L.length)
    (left : G.Adj (pos L i z) u) (mid : G.Adj u (pos L j z))
    (chord : G.Adj (pos L (i+1) z) (pos L (j+1) z)) : False := by
  let A := L.take (i+1)
  let B := (L.take (j+1)).drop (i+1)
  let C := L.drop (j+1)
  have ab : A ++ B = L.take (j+1) := by
    have h := List.take_append_drop (i+1) (L.take (j+1))
    simpa [A,B,List.take_take,Nat.min_eq_left (by omega : i+1 ≤ j+1)] using h
  have split : (A ++ B) ++ C = L := by rw [ab]; exact List.take_append_drop _ _
  have blen : (L.take (j+1)).length = j+1 := by simp [Nat.min_eq_left (by omega : j+1 ≤ L.length)]
  have bst : B.head? = some (pos L (i+1) z) := by
    simp [B,List.head?_drop,show i+1 < j+1 by omega,
      List.getElem?_eq_getElem (by omega : i+1 < L.length),pos_eq _ _ (by omega : i+1 < L.length) _]
  have ben : B.getLast? = some (pos L j z) := by
    dsimp only [B]
    rw [List.getLast?_drop,if_neg (by rw [blen]; omega)]
    exact take_last L _ (by omega) _
  have br := List.isChain_reverse.mpr (((chain.take (j+1)).drop (i+1)).imp fun _ _ h => h.symm)
  have c1 := bridge (chain.take (i+1)) (List.isChain_singleton u) (take_last L i (by omega) z) (by simp) left
  have c2 : ((A ++ [u]) ++ B.reverse).IsChain G.Adj := by
    apply bridge c1 br (a := u) (b := pos L j z) (by simp) (by simpa using ben) mid
  have c3 : (((A ++ [u]) ++ B.reverse) ++ C).IsChain G.Adj := by
    apply bridge c2 (chain.drop _) (a := pos L (i+1) z) (b := pos L (j+1) z) _ (drop_head L _ hj z) chord
    rw [List.getLast?_append,List.getLast?_reverse,bst]
    rfl
  have p1 : ((A ++ [u]) ++ B.reverse).Perm ([u] ++ (A ++ B)) := by
    exact (List.perm_append_comm.append_right B.reverse).trans
      ((B.reverse_perm.append_left ([u] ++ A)).trans (by simp))
  have perm : (((A ++ [u]) ++ B.reverse) ++ C).Perm (u :: L) := by
    rw [← split]; simpa [List.append_assoc] using p1.append_right C
  have n := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨outside,nodup⟩)
  have hd : (((A ++ [u]) ++ B.reverse) ++ C).head? = some z := by simp [A,List.head?_append,List.head?_take,head]
  have le := maximal _ hd c3 n
  have equal := perm.length_eq
  rw [equal] at le
  simp only [List.length_cons] at le
  omega
theorem successors_of_rooted_longest {v : V} (P : G.Walk z v) (hp : P.IsPath)
    (longest : ∀ {b} (Q : G.Walk z b), Q.IsPath → Q.length ≤ P.length)
    (outside : u ∉ P.support) (touches : ∃ w ∈ P.support, G.Adj u w) :
    ∃ (W : Finset V) (succ : V → V), W.Nonempty ∧ Set.InjOn succ (↑W : Set V) ∧
      (∀ w ∈ W, G.Adj u w) ∧ (∀ w ∈ W, succ w ≠ u ∧ ¬G.Adj u (succ w)) ∧
      (∀ a ∈ W, ∀ b ∈ W, ¬G.Adj (succ a) (succ b)) ∧
      (∀ w ∈ W, ∀ y, G.Adj u y → G.Adj (succ w) y → y ∈ W) ∧
      (∀ w ∈ W, G.Adj w (succ w) ∧ succ w ≠ z) ∧ u ≠ z := by
  classical
  let L := P.support
  have head : L.head? = some z := by cases P <;> rfl
  have chain : L.IsChain G.Adj := P.isChain_adj_support
  have nodup : L.Nodup := hp.support_nodup
  have maximal := bound_list P longest
  let W := L.toFinset.filter (G.Adj u)
  have memW (w : V) : w ∈ W ↔ w ∈ L ∧ G.Adj u w := by simp [W]
  let idx (w : V) := L.idxOf w
  have at_idx (w : V) (hw : w ∈ L) : ∃ h : idx w < L.length, L[idx w] = w := by
    have hi := List.idxOf_lt_length_iff.mpr hw
    exact ⟨hi,List.getElem_idxOf hi⟩
  have at_w (w : V) (hw : w ∈ W) : pos L (idx w) z = w := by
    obtain ⟨hi,eq⟩ := at_idx w ((memW w).mp hw).1
    exact (pos_eq _ _ hi _).trans eq
  have next_lt (w : V) (hw : w ∈ W) : idx w + 1 < L.length := by
    by_contra hn
    obtain ⟨hi,_⟩ := at_idx w ((memW w).mp hw).1
    exact forbid_insert head chain nodup maximal (idx w) hi [u] u u (by simp) (by simp) (by simp)
      (by simp) (by simpa using outside) (by rw [at_w w hw]; exact ((memW w).mp hw).2.symm) (fun h => (hn h).elim)
  let succ (w : V) := pos L (idx w+1) z
  have succmem (w : V) (hw : w ∈ W) : succ w ∈ L := by
    change pos L (idx w+1) z ∈ L
    rw [pos_eq _ _ (next_lt w hw) _]; exact List.getElem_mem _
  have noedge (w : V) (hw : w ∈ W) : ¬G.Adj u (succ w) := by
    intro e
    have hi := next_lt w hw
    exact forbid_insert head chain nodup maximal (idx w) (by omega) [u] u u (by simp) (by simp)
      (by simp) (by simp) (by simpa using outside)
      (by rw [at_w w hw]; exact ((memW w).mp hw).2.symm) (fun _ => e)
  have same (a b : V) (ha : a ∈ W) (hb : b ∈ W) (h : idx a = idx b) : a = b :=
    (at_w a ha).symm.trans ((congrArg (fun i => pos L i z) h).trans (at_w b hb))
  have no_cross (a b : V) (ha : a ∈ W) (hb : b ∈ W) (h : idx a < idx b) : ¬G.Adj (succ a) (succ b) := by
    intro e
    apply forbid_cross head chain nodup maximal outside (idx a) (idx b) h (next_lt b hb) _ _ e
    · rw [at_w a ha]; exact ((memW a).mp ha).2.symm
    · rw [at_w b hb]; exact ((memW b).mp hb).2
  obtain ⟨w₀,hw₀,e₀⟩ := touches
  refine ⟨W,succ,⟨w₀,(memW _).mpr ⟨hw₀,e₀⟩⟩,?_,fun w hw => ((memW w).mp hw).2,
    fun w hw => ⟨fun he => outside (he ▸ succmem w hw),noedge w hw⟩,?_,?_,?_,?_⟩
  · intro a ha b hb he
    change pos L (idx a+1) z = pos L (idx b+1) z at he
    rw [pos_eq _ _ (next_lt a ha) _,pos_eq _ _ (next_lt b hb) _] at he
    have h := nodup.getElem_inj_iff.mp he
    exact same a b ha hb (by omega)
  · intro a ha b hb e
    rcases lt_trichotomy (idx a) (idx b) with h | h | h
    · exact no_cross a b ha hb h e
    · have eq := same a b ha hb h
      subst b
      exact e.ne rfl
    · exact no_cross b a hb ha h e.symm
  · intro w hw y uy sy
    apply (memW _).mpr
    refine ⟨?_,uy⟩
    by_contra hy
    have hi := next_lt w hw
    apply forbid_insert head chain nodup maximal (idx w) (by omega) [u,y] u y
      (by simpa using uy) (by simp) (by simp) (by simp [uy.ne]) _ _ (fun _ => sy.symm)
    · simpa [List.disjoint_cons_left,hy] using (show u ∉ L from outside)
    · rw [at_w w hw]; exact ((memW w).mp hw).2.symm
  · intro w hw
    have hn := next_lt w hw
    have hi : idx w < L.length := by omega
    have gadj : G.Adj (pos L (idx w) z) (pos L (idx w+1) z) := by
      rw [pos_eq _ _ hi _,pos_eq _ _ hn _]
      exact chain.getElem _ hn
    refine ⟨?_,?_⟩
    · rw [at_w w hw] at gadj
      exact gadj
    · intro he
      have h0 : 0 < L.length := by omega
      have hz : pos L 0 z = z := by
        have eq := drop_head L 0 h0 z
        simpa [head] using eq.symm
      change pos L (idx w+1) z = z at he
      rw [← hz,pos_eq _ _ hn _,pos_eq _ _ h0 _] at he
      have eq := nodup.getElem_inj_iff.mp he
      omega
  · intro h
    apply outside
    rw [h]
    exact P.start_mem_support
theorem exists_rooted_longest [Fintype V] (G : SimpleGraph V) (z : V) :
    ∃ (v : V) (P : G.Walk z v), P.IsPath ∧
      ∀ {b} (Q : G.Walk z b), Q.IsPath → Q.length ≤ P.length := by
  classical
  let Good (m : ℕ) := ∃ (v : V) (P : G.Walk z v), P.IsPath ∧ P.length = m
  have base : Good 0 := ⟨z,.nil,by simp,rfl⟩
  obtain ⟨v,P,hp,hlen⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  refine ⟨v,P,hp,?_⟩
  intro b Q hQ
  rw [hlen]
  have card := hQ.support_nodup.length_le_card
  have size := Q.length_support
  exact Nat.le_findGreatest (by omega) (show Good Q.length from ⟨b,Q,hQ,rfl⟩)
theorem exists_exterior_contact {v : V} (P : G.Walk z v) (connected : G.Connected)
    (missing : ∃ x, x ∉ P.support) : ∃ u ∉ P.support, ∃ w ∈ P.support, G.Adj u w := by
  obtain ⟨x,hx⟩ := missing
  obtain ⟨R⟩ := connected z x
  obtain ⟨d,_,hin,hout⟩ := R.exists_boundary_dart {y | y ∈ P.support} P.start_mem_support hx
  exact ⟨d.snd,hout,d.fst,hin,d.adj.symm⟩
end Graph189RootedPath
end

section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
theorem cycle_of_degree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (z : V) {d : ℕ} (two : 2 ≤ d) (degree : ∀ v, d ≤ G.degree v) :
    ∃ y, ∃ Q : G.Walk y y, Q.IsCycle ∧ d+1 ≤ Q.length := by
  obtain ⟨x,P,hp,maximal⟩ := Graph189RootedPath.exists_rooted_longest G z
  let R := P.reverse
  have all (v : V) (adj : G.Adj x v) : v ∈ R.support := by
    by_contra outside
    have absent : v ∉ P.support := by simpa [R] using outside
    have extended := maximal (P.concat adj) (hp.concat absent adj)
    simp at extended
  let U := (R.support.take d).toFinset
  have first : x ∈ U := by
    apply List.mem_toFinset.mpr
    apply (List.mem_take_iff_idxOf_lt R.start_mem_support).mpr
    have idx := R.length_takeUntil R.start_mem_support
    simp at idx
    omega
  have small : (U.erase x).card < d := by
    have one := card_erase_add_one first
    have le := List.toFinset_card_le (R.support.take d)
    have len := List.length_take_le d R.support
    change U.card ≤ _ at le
    omega
  have outside : ∃ v ∈ G.neighborFinset x, v ∉ U := by
    by_contra! h
    have sub : G.neighborFinset x ⊆ U.erase x :=
      fun v hv => mem_erase.mpr ⟨((G.mem_neighborFinset x v).mp hv).ne.symm,h v hv⟩
    have bound := card_le_card sub
    rw [G.card_neighborFinset_eq_degree] at bound
    have := degree x
    omega
  obtain ⟨y,adj,far⟩ := outside
  have edge := (G.mem_neighborFinset x y).mp adj
  have hy := all y edge
  let T := R.takeUntil y hy
  have farIndex : d ≤ R.support.idxOf y := by
    by_contra! h
    exact far (List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt hy).mpr h))
  have long : d ≤ T.length := by rwa [R.length_takeUntil hy]
  refine ⟨y,T.cons edge.symm,?_,by simp only [Walk.length_cons]; omega⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_,by simp only [Walk.length_cons]; omega⟩
  rw [Walk.tail_cons]
  exact (Walk.isPath_copy _ _ _).mpr (hp.reverse.takeUntil hy)
theorem original_dist_two {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : S} (two : (G.induce S).dist x y = 2) : G.dist x.val y.val = 2 := by
  have hr : (G.induce S).Reachable x y := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨P,len⟩ := hr.exists_walk_length_eq_dist
  let f := (Embedding.induce (G:=G) S).toHom
  let W := P.map f
  have le := G.dist_le W
  rw [Walk.length_map,len,two] at le
  have ne : x.val ≠ y.val := by
    intro eq
    rw [Subtype.ext eq,SimpleGraph.dist_self] at two
    omega
  have na : ¬G.Adj x.val y.val := by
    intro h
    have ha : (G.induce S).Adj x y := h
    rw [dist_eq_one_iff_adj.mpr ha] at two
    omega
  have gt := W.reachable.one_lt_dist_of_ne_of_not_adj ne na
  change 1 < G.dist x.val y.val at gt
  exact Nat.le_antisymm le (by omega)
noncomputable def exactTwo {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist x v = 2)
theorem induced_second_layer {V : Type*} [Fintype V] {G : SimpleGraph V} (S : Set V)
    [Fintype S] (x : S) {k : ℕ} (cap : G.distEven x.val ≤ k+1) :
    (exactTwo (G.induce S) x).card ≤ k := by
  classical
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let T := (exactTwo (G.induce S) x).map f
  have two : ∀ v ∈ T, G.dist x.val v = 2 := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    exact original_dist_two (Finset.mem_filter.mp hu).2
  have missing : x.val ∉ T := by
    intro hx
    have h := two _ hx
    simp at h
  have sub : insert x.val T ⊆ univ.filter (fun y => Even (G.dist x.val y)) := by
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl|h
    · simp
    · rw [two v h]
      decide
  have cmp := card_le_card sub
  rw [card_insert_of_notMem missing] at cmp
  have ct : T.card = (exactTwo (G.induce S) x).card := card_map _
  change T.card + 1 ≤ G.distEven x.val at cmp
  omega
end Graph189ExteriorDegreeCycle
end

section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem degree_induce_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidablePred (· ∈ S)] (x : S) :
    (G.induce S).degree x = ((G.neighborFinset x.val).filter (fun v => v ∈ S)).card := by
  classical
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have same : ((G.induce S).neighborFinset x).map f =
      (G.neighborFinset x.val).filter (fun y => y ∈ S) := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((G.induce S).mem_neighborFinset _ _).mp hu),u.property⟩
    · intro hy
      obtain ⟨he,hs⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y,hs⟩,((G.induce S).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp he),rfl⟩
  have card := congrArg Finset.card same
  rwa [card_map,(G.induce S).card_neighborFinset_eq_degree] at card
theorem degree_le_deletion_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V) (x : {u : V | u ≠ w}) :
    G.degree x.val ≤ (G.induce {u : V | u ≠ w}).degree x + 1 := by
  rw [degree_induce_filter,←G.card_neighborFinset_eq_degree]
  have eq : (G.neighborFinset x.val).filter (fun v => v ∈ {u : V | u ≠ w}) =
      (G.neighborFinset x.val).erase w := by ext u; simp [and_comm]
  rw [eq]
  have := pred_card_le_card_erase (a:=w) (s:=G.neighborFinset x.val)
  omega
theorem cycle_of_nonisolated_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (two : 2 ≤ d)
    (edge : ∃ x y, G.Adj x y)
    (degree : ∀ x y, G.Adj x y → d ≤ G.degree x) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsCycle ∧ d+1 ≤ Q.length := by
  classical
  let S : Set V := {v | ∃ y, G.Adj v y}
  obtain ⟨x,y,hxy⟩ := edge
  have sd (v : S) : d ≤ (G.induce S).degree v := by
    rw [degree_induce_filter]
    have eq : (G.neighborFinset v.val).filter (fun u => u ∈ S) = G.neighborFinset v.val := by
      apply filter_eq_self.mpr
      exact fun u hu => ⟨v.val,((G.mem_neighborFinset _ _).mp hu).symm⟩
    rw [eq,G.card_neighborFinset_eq_degree]
    obtain ⟨b,hb⟩ := v.property
    exact degree v.val b hb
  obtain ⟨v,Q,hQ,len⟩ := cycle_of_degree (G:=G.induce S) ⟨x,y,hxy⟩ two sd
  let f := (Embedding.induce (G:=G) S).toHom
  exact ⟨f v,Q.map f,hQ.map Subtype.val_injective,len.trans_eq (Walk.length_map f Q).symm⟩
end Graph189ExteriorDegreeCycle
end
