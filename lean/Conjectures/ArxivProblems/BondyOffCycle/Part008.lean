import Conjectures.ArxivProblems.BondyOffCycle.Part007

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/


section
namespace OMA.Dirac

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b

lemma rot {c : List V} (hc : Cyc G c) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl

lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)

lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    c.length ∈ G.cycleLengths := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hW : W.support = c := Walk.support_ofSupport hne hc.1
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    refine (?_ : G.Adj (c.getLast hne) (c.head hne)).symm
    apply hc.2
    · exact List.getLast?_eq_getLast hne
    · exact List.head?_eq_some_head hne
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega

lemma cycle_length_le {a : V} (w : G.Walk a a) (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have h1 := hw.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at h1
  omega

lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]

theorem dirac (h3 : 3 ≤ Fintype.card V) (hconn : ∀ a b : V, G.Reachable a b)
    [DecidableRel G.Adj] (hdeg : ∀ v, Fintype.card V ≤ 2 * G.degree v) :
    ∃ c : List V, c.Nodup ∧ Cyc G c ∧ c.length = Fintype.card V := by
  classical
  set n := Fintype.card V with hn
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let PP : ℕ → Prop := fun k => ∃ l : List V, (l.Nodup ∧ l.IsChain G.Adj) ∧ l.length = k
  have h1 : PP 1 := ⟨[v0], ⟨by simp, List.isChain_singleton _⟩, rfl⟩
  set M := Nat.findGreatest PP n
  obtain ⟨l, ⟨hlnd, hlch⟩, hlM⟩ : PP M := Nat.findGreatest_spec (by omega) h1
  have hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ M :=
    fun l' h1 h2 => Nat.le_findGreatest h1.length_le_card ⟨l', ⟨h1, h2⟩, rfl⟩
  have hM1 : 1 ≤ M := Nat.le_findGreatest (by omega) h1
  have hl_ne : l ≠ [] := by
    rintro rfl
    simp at hlM
    omega
  set q0 := l.head hl_ne
  set z := l.getLast hl_ne
  have hmn : l.length ≤ n := hlnd.length_le_card
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hl_ne hlch ((hy).symm))
    simp at this
    omega
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_getLast hl_ne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch
    simp at this
    omega
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  have hdq := hdeg q0
  have hdz := hdeg z
  obtain ⟨j, hjS, hjT⟩ : ∃ j, j ∈ S ∧ j ∈ T := by
    by_contra hcon
    push Not at hcon
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr hcon
    have hsub : S ∪ T ⊆ Finset.range (m - 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at this
    omega
  rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
  obtain ⟨hjm, hA⟩ := hjS
  obtain ⟨-, hB⟩ := hjT
  
  set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
  have hperm : c.Perm l := by
    have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
    rw [List.take_append_drop] at this
    exact this
  have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
  have hj1 : j < m := by omega
  have hj2 : j + 1 < m := by omega
  have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
    rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
    simp [List.getElem?_eq_getElem hj1]
  have e2 : (l.drop (j + 1)).reverse.head? = some z := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_getLast hl_ne]
  have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
    rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
      List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
    rfl
  have e4 : c.head? = some q0 := by
    rw [hcdef, List.head?_append, List.head?_take]
    simp [List.head?_eq_some_head hl_ne, q0]
  have hcyc : Cyc G c := by
    refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact (hlch.drop _).imp (fun a b h => h.symm)
    · intro x hx y hy
      rw [e1] at hx
      rw [e2] at hy
      simp at hx hy
      subst hx hy
      exact hB
    · intro a ha b hb
      rw [e3] at ha
      rw [e4] at hb
      simp at ha hb
      subst ha hb
      exact (hA).symm
  
  have hall : ∀ w, w ∈ l := by
    intro w
    by_contra hw
    obtain ⟨p⟩ := hconn q0 w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
    have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
    obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
    have hnd' : (d.snd :: c').Nodup := by
      refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
      intro hmem
      exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
    have hch' : (d.snd :: c').IsChain G.Adj := by
      refine List.isChain_cons.2 ⟨?_, hc'ch⟩
      intro y hy
      rw [hc'h] at hy
      simp at hy
      subst hy
      exact (d.adj).symm
    have := hmax _ hnd' hch'
    rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
    omega
  have hmn' : m = n := by
    have h1 : l.toFinset = Finset.univ := by
      ext w
      simp [hall w]
    have h2 := List.toFinset_card_of_nodup hlnd
    rw [h1, Finset.card_univ] at h2
    omega
  exact ⟨c, hcnd, hcyc, by rw [hperm.length_eq]; exact hmn'⟩

end OMA.Dirac

open SimpleGraph OMA.Dirac in
theorem OMA.BondySmall.one : OMA.BondyCase1 := by
  intro V _ _ G _ hG hd a C hC hlong u v P hP
  exfalso
  classical
  set n := Fintype.card V
  have hu : u.1 ∉ C.support := u.2
  have hCle : C.length + 1 ≤ n := by
    have hnd := hC.support_nodup
    have hsub : C.support.tail.toFinset ⊆ Finset.univ.erase u.1 := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact hu (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, List.length_tail, Walk.length_support] at this
    have h3 := hC.three_le_length
    omega
  have h3 := hC.three_le_length
  have hdeg : ∀ w, n ≤ 2 * G.degree w := by
    intro w
    have h1 : (G.minDegree : ℝ) ≤ G.degree w := by exact_mod_cast G.minDegree_le_degree w
    have h2 : (n : ℝ) ≤ 2 * G.degree w := by linarith
    exact_mod_cast h2
  have hconn : ∀ x y : V, G.Reachable x y := by
    intro x y
    have hc := hG.2 ∅ (by simp)
    have hr := hc.preconnected ⟨x, by simp⟩ ⟨y, by simp⟩
    exact hr.map (Embedding.induce _).toHom
  obtain ⟨c, hcnd, hcyc, hclen⟩ := dirac (by omega) hconn hdeg
  have hmem := cycle_of_list c hcnd hcyc (by omega)
  have hbdd : BddAbove G.cycleLengths := by
    refine ⟨n, ?_⟩
    rintro k ⟨b, w, hw, rfl⟩
    exact cycle_length_le w hw
  have := le_csSup hbdd hmem
  rw [hclen] at this
  have hcirc : G.circumference = C.length := hlong.symm
  unfold circumference at hcirc
  omega

namespace OMA.Bondy2

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b

lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)

lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    c.length ∈ G.cycleLengths := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hW : W.support = c := Walk.support_ofSupport hne hc.1
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    refine (?_ : G.Adj (c.getLast hne) (c.head hne)).symm
    apply hc.2
    · exact List.getLast?_eq_some_getLast hne
    · exact List.head?_eq_some_head hne
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega

lemma cycle_length_le {a : V} (w : G.Walk a a) (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have h1 := hw.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at h1
  omega

structure CycData (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) : Prop where
  three : 3 ≤ c
  adj : ∀ t, G.Adj (f t) (f (t + 1))
  per : ∀ t, f (t + c) = f t
  inj : ∀ s t, s < c → t < c → f s = f t → s = t
  max : ∀ M : List V, M.Nodup → Cyc G M → 3 ≤ M.length → M.length ≤ c

structure QP (G : SimpleGraph V) (f : ℕ → V) (Q : List V) (j : ℕ) : Prop where
  nd : Q.Nodup
  ne : Q ≠ []
  ch : Q.IsChain G.Adj
  off : ∀ z ∈ Q, ∀ t, f t ≠ z
  hd : ∀ q ∈ Q.head?, G.Adj (f 0) q
  tl : ∀ q ∈ Q.getLast?, G.Adj q (f j)

lemma chain_join {α : Type*} {R : α → α → Prop} {l1 l2 : List α} {x y : α}
    (h1 : l1.IsChain R) (h2 : l2.IsChain R) (hx : l1.getLast? = some x)
    (hy : l2.head? = some y) (hxy : R x y) : (l1 ++ l2).IsChain R := by
  refine List.isChain_append.2 ⟨h1, h2, ?_⟩
  intro a ha b hb
  rw [hx] at ha
  rw [hy] at hb
  simp only [Option.mem_def, Option.some.injEq] at ha hb
  subst ha hb
  exact hxy

lemma last_join {α : Type*} {l1 l2 : List α} {z : α} (h : l2.getLast? = some z) :
    (l1 ++ l2).getLast? = some z := by
  rw [List.getLast?_append, h]
  rfl

lemma head_join {α : Type*} {l1 l2 : List α} {z : α} (h : l1.head? = some z) :
    (l1 ++ l2).head? = some z := by
  rw [List.head?_append, h]
  rfl

lemma head_up (s k : ℕ) : (List.range' s (k + 1)).head? = some s := by
  simp [List.range'_succ]

lemma last_up (s k : ℕ) : (List.range' s (k + 1)).getLast? = some (s + k) := by
  simp [List.range'_concat]

lemma head_dn (s k : ℕ) : (List.range' s (k + 1)).reverse.head? = some (s + k) := by
  rw [List.head?_reverse, last_up]

lemma last_dn (s k : ℕ) : (List.range' s (k + 1)).reverse.getLast? = some s := by
  rw [List.getLast?_reverse, head_up]

namespace CycData

variable {c : ℕ} {f : ℕ → V}

lemma per_mul (hD : CycData G c f) (t k : ℕ) : f (t + c * k) = f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hD.per, ih]

lemma mod_eq (hD : CycData G c f) (t : ℕ) : f t = f (t % c) := by
  conv_lhs => rw [← Nat.mod_add_div t c]
  exact hD.per_mul _ _

lemma fc (hD : CycData G c f) : f c = f 0 := by
  simpa using hD.per 0

lemma win (hD : CycData G c f) {s p q : ℕ} (hp1 : s ≤ p) (hp2 : p < s + c) (hq1 : s ≤ q)
    (hq2 : q < s + c) (h : f p = f q) : p = q := by
  have hc : 0 < c := by have := hD.three; omega
  rw [hD.mod_eq p, hD.mod_eq q] at h
  have h1 := hD.inj _ _ (Nat.mod_lt _ hc) (Nat.mod_lt _ hc) h
  rcases le_total p q with hpq | hpq
  · have hd : c ∣ q - p := (Nat.modEq_iff_dvd' hpq).1 h1
    have : q - p < c := by omega
    have := Nat.eq_zero_of_dvd_of_lt hd this
    omega
  · have hd : c ∣ p - q := (Nat.modEq_iff_dvd' hpq).1 h1.symm
    have : p - q < c := by omega
    have := Nat.eq_zero_of_dvd_of_lt hd this
    omega

lemma rot (hD : CycData G c f) (p : ℕ) : CycData G c (fun t => f (t + p)) where
  three := hD.three
  adj t := by
    have := hD.adj (t + p)
    rwa [show t + p + 1 = t + 1 + p by omega] at this
  per t := by
    show f (t + c + p) = f (t + p)
    rw [show t + c + p = t + p + c by omega, hD.per]
  inj s t hs ht h := by
    have := hD.win (s := p) (p := s + p) (q := t + p) (by omega) (by omega) (by omega)
      (by omega) h
    omega
  max := hD.max

lemma range_rot (hD : CycData G c f) (p : ℕ) (z : V) :
    (∃ t, f (t + p) = z) ↔ ∃ t, f t = z := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, ht⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t + c * p - p, ?_⟩
    have hc : 1 ≤ c := by have := hD.three; omega
    have : p ≤ c * p := Nat.le_mul_of_pos_left p (by omega)
    rw [show t + c * p - p + p = t + c * p by omega, hD.per_mul]

lemma chain_up (hD : CycData G c f) (s k : ℕ) :
    (List.range' s k).IsChain (fun p q => G.Adj (f p) (f q)) :=
  (List.isChain_range' s k 1).imp (fun p q h => by subst h; exact hD.adj p)

lemma chain_dn (hD : CycData G c f) (s k : ℕ) :
    (List.range' s k).reverse.IsChain (fun p q => G.Adj (f p) (f q)) := by
  rw [List.isChain_reverse]
  exact (List.isChain_range' s k 1).imp (fun p q h => by subst h; exact (hD.adj p).symm)

lemma reroute (hD : CycData G c f) (Q X : List V) (j : ℕ) (hQ : QP G f Q j)
    (hXnd : X.Nodup) (hXc : X.IsChain G.Adj) (hX0 : X.head? = some (f j))
    (hX1 : X.getLast? = some (f c)) (hdisj : ∀ z ∈ Q, z ∉ X)
    (hlen : c < Q.length + X.length) : False := by
  have hnd : (Q ++ X).Nodup :=
    List.nodup_append.2 ⟨hQ.nd, hXnd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hcyc : Cyc G (Q ++ X) := by
    refine ⟨chain_join hQ.ch hXc (List.getLast?_eq_some_getLast hQ.ne) hX0
      (hQ.tl _ (List.getLast?_eq_some_getLast hQ.ne)), ?_⟩
    intro x hx y hy
    rw [last_join hX1] at hx
    rw [head_join (List.head?_eq_some_head hQ.ne)] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    rw [hD.fc]
    exact hQ.hd _ (List.head?_eq_some_head hQ.ne)
  have := hD.max _ hnd hcyc (by rw [List.length_append]; have := hD.three; omega)
  rw [List.length_append] at this
  omega

lemma reroute_idx (hD : CycData G c f) (Q : List V) (I : List ℕ) (j : ℕ) (hQ : QP G f Q j)
    (hInd : I.Nodup) (hIr : ∀ t ∈ I, 1 ≤ t ∧ t ≤ c)
    (hIc : I.IsChain (fun p q => G.Adj (f p) (f q)))
    (hI0 : I.head? = some j) (hI1 : I.getLast? = some c) (hlen : c < Q.length + I.length) :
    False := by
  refine hD.reroute Q (I.map f) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · refine List.Nodup.map_on ?_ hInd
    intro x hx y hy hxy
    have := hIr x hx
    have := hIr y hy
    exact hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) hxy
  · exact (List.isChain_map f).2 hIc
  · simp [hI0]
  · simp [hI1]
  · intro z hz hzX
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hzX
    exact hQ.off _ hz t rfl
  · simpa using hlen

lemma alpha (hD : CycData G c f) {Q : List V} (hQ : QP G f Q 1) : False := by
  have h3 := hD.three
  obtain ⟨k, hk⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  refine hD.reroute_idx Q (List.range' 1 c) 1 hQ List.nodup_range' ?_ (hD.chain_up 1 c)
    ?_ ?_ ?_
  · intro t ht
    rw [List.mem_range'_1] at ht
    omega
  · rw [hk, head_up]
  · rw [hk, last_up]
    congr 1
    omega
  · have : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne
    simp
    omega

lemma F1 (hD : CycData G c f) {Q : List V} {j : ℕ} (hQ : QP G f Q j) (hjc : j < c) {t : ℕ}
    (ht1 : 1 ≤ t) (htj : t < j) (h1 : G.Adj (f t) (f (j + 1))) (h2 : G.Adj (f (t + 1)) (f 1)) :
    False := by
  obtain ⟨k1, hk1⟩ : ∃ k, j - t = k + 1 := ⟨j - t - 1, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, c - j = k + 1 := ⟨c - j - 1, by omega⟩
  refine hD.reroute_idx Q ((List.range' (t + 1) (k1 + 1)).reverse ++ List.range' 1 (k2 + 1) ++
    List.range' (j + 1) (k3 + 1)) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_append,
      List.mem_range'_1]
    refine ⟨⟨List.nodup_range', List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
    · intro a ha b hb
      omega
    · intro a ha b hb
      rcases ha with ha | ha <;> omega
  · intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_range'_1] at hx
    omega
  · refine chain_join (chain_join (hD.chain_dn _ _) (hD.chain_up _ _) (last_dn _ _)
      (head_up _ _) ?_) (hD.chain_up _ _) (last_join (last_up _ _)) (head_up _ _) ?_
    · exact h2
    · rw [show 1 + k2 = t by omega]
      exact h1
  · rw [head_join (head_join (head_dn _ _))]
    congr 1
    omega
  · rw [last_join (last_up _ _)]
    congr 1
    omega
  · have : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne
    simp only [List.length_append, List.length_reverse, List.length_range']
    omega

lemma F2 (hD : CycData G c f) {Q : List V} {j : ℕ} (hQ : QP G f Q j) (hj1 : 1 ≤ j) {t : ℕ}
    (hjt : j < t) (htc : t < c) (h1 : G.Adj (f t) (f 1)) (h2 : G.Adj (f (t + 1)) (f (j + 1))) :
    False := by
  obtain ⟨k1, hk1⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k, t - j = k + 1 := ⟨t - j - 1, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, c - t = k + 1 := ⟨c - t - 1, by omega⟩
  refine hD.reroute_idx Q ((List.range' 1 (k1 + 1)).reverse ++
    (List.range' (j + 1) (k2 + 1)).reverse ++ List.range' (t + 1) (k3 + 1)) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_append,
      List.mem_range'_1]
    refine ⟨⟨List.nodup_range', List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
    · intro a ha b hb
      omega
    · intro a ha b hb
      rcases ha with ha | ha <;> omega
  · intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_range'_1] at hx
    omega
  · refine chain_join (chain_join (hD.chain_dn _ _) (hD.chain_dn _ _) (last_dn _ _)
      (head_dn _ _) ?_) (hD.chain_up _ _) (last_join (last_dn _ _)) (head_up _ _) ?_
    · rw [show j + 1 + k2 = t by omega]
      exact h1.symm
    · exact h2.symm
  · rw [head_join (head_join (head_dn _ _))]
    congr 1
    omega
  · rw [last_join (last_up _ _)]
    congr 1
    omega
  · have : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne
    simp only [List.length_append, List.length_reverse, List.length_range']
    omega

lemma F3 (hD : CycData G c f) {Q : List V} {j : ℕ} (hQ : QP G f Q j) (hQ2 : 2 ≤ Q.length)
    (hj1 : 1 ≤ j) {t : ℕ} (hjt : j < t) (htc : t + 1 < c) (h1 : G.Adj (f t) (f 1))
    (h2 : G.Adj (f (t + 2)) (f (j + 1))) : False := by
  obtain ⟨k1, hk1⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k, t - j = k + 1 := ⟨t - j - 1, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, c - t - 1 = k + 1 := ⟨c - t - 2, by omega⟩
  refine hD.reroute_idx Q ((List.range' 1 (k1 + 1)).reverse ++
    (List.range' (j + 1) (k2 + 1)).reverse ++ List.range' (t + 2) (k3 + 1)) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_append,
      List.mem_range'_1]
    refine ⟨⟨List.nodup_range', List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
    · intro a ha b hb
      omega
    · intro a ha b hb
      rcases ha with ha | ha <;> omega
  · intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_range'_1] at hx
    omega
  · refine chain_join (chain_join (hD.chain_dn _ _) (hD.chain_dn _ _) (last_dn _ _)
      (head_dn _ _) ?_) (hD.chain_up _ _) (last_join (last_dn _ _)) (head_up _ _) ?_
    · rw [show j + 1 + k2 = t by omega]
      exact h1.symm
    · exact h2.symm
  · rw [head_join (head_join (head_dn _ _))]
    congr 1
    omega
  · rw [last_join (last_up _ _)]
    congr 1
    omega
  · simp only [List.length_append, List.length_reverse, List.length_range']
    omega

lemma F6 (hD : CycData G c f) {Q : List V} {j : ℕ} (hQ : QP G f Q j) (hj1 : 1 ≤ j)
    (hjc : j < c) {r : V} (hr : ∀ t, f t ≠ r) (hrQ : r ∉ Q) (h1 : G.Adj r (f 1))
    (h2 : G.Adj r (f (j + 1))) : False := by
  obtain ⟨k1, hk1⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, c - j = k + 1 := ⟨c - j - 1, by omega⟩
  refine hD.reroute Q (((List.range' 1 (k1 + 1)).reverse.map f ++ [r]) ++
    (List.range' (j + 1) (k3 + 1)).map f) j hQ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, List.nodup_singleton _, ?_⟩, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ (List.nodup_reverse.2 List.nodup_range')
      intro x hx y hy hxy
      simp only [List.mem_reverse, List.mem_range'_1] at hx hy
      exact hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) hxy
    · intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb hab
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
      exact hr t rfl
    · refine List.Nodup.map_on ?_ List.nodup_range'
      intro x hx y hy hxy
      simp only [List.mem_range'_1] at hx hy
      exact hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) hxy
    · intro a ha b hb hab
      subst hab
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hb
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · obtain ⟨t, ht, he⟩ := List.mem_map.1 ha
        simp only [List.mem_reverse, List.mem_range'_1] at ht ht'
        have := hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) he
        omega
      · exact hr t' ha
  · have hA1 : ((List.range' 1 (k1 + 1)).reverse.map f).getLast? = some (f 1) := by
      rw [List.getLast?_map, last_dn]
      rfl
    have hB0 : ((List.range' (j + 1) (k3 + 1)).map f).head? = some (f (j + 1)) := by
      rw [List.head?_map, head_up]
      rfl
    exact chain_join (chain_join ((List.isChain_map f).2 (hD.chain_dn _ _))
      (List.isChain_singleton _) hA1 rfl h1.symm) ((List.isChain_map f).2 (hD.chain_up _ _))
      (last_join rfl) hB0 h2
  · have hA0 : ((List.range' 1 (k1 + 1)).reverse.map f).head? = some (f j) := by
      rw [List.head?_map, head_dn, show 1 + k1 = j by omega]
      rfl
    exact head_join (head_join hA0)
  · have hB1 : ((List.range' (j + 1) (k3 + 1)).map f).getLast? = some (f c) := by
      rw [List.getLast?_map, last_up, show j + 1 + k3 = c by omega]
      rfl
    exact last_join hB1
  · intro z hz hzX
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hzX
    rcases hzX with (⟨t, -, rfl⟩ | rfl) | ⟨t, -, rfl⟩
    · exact hQ.off _ hz t rfl
    · exact hrQ hz
    · exact hQ.off _ hz t rfl
  · have : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_range',
      List.length_singleton]
    omega

end CycData

structure HH (G : SimpleGraph V) (f : ℕ → V) (H : Set V) : Prop where
  off : ∀ z ∈ H, ∀ t, f t ≠ z
  adj : ∀ z ∈ H, ∀ w, (∀ t, f t ≠ w) → G.Adj z w → w ∈ H
  path : ∀ z ∈ H, ∀ z' ∈ H, ∃ Q : List V, Q.Nodup ∧ Q.IsChain G.Adj ∧ Q.head? = some z ∧
    Q.getLast? = some z' ∧ (∀ w ∈ Q, w ∈ H) ∧ (z ≠ z' → 2 ≤ Q.length)

namespace CycData

variable {c : ℕ} {f : ℕ → V} {H : Set V}

lemma HH_rot (hD : CycData G c f) (hH : HH G f H) (p : ℕ) : HH G (fun t => f (t + p)) H where
  off z hz t := hH.off z hz (t + p)
  adj z hz w hw h := by
    refine hH.adj z hz w ?_ h
    intro t ht
    obtain ⟨s, hs⟩ := (hD.range_rot p w).2 ⟨t, ht⟩
    exact hw s hs
  path := hH.path

lemma qpath (hH : HH G f H) {z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) {j : ℕ}
    (h0 : G.Adj (f 0) z) (hj : G.Adj z' (f j)) :
    ∃ Q, QP G f Q j ∧ (∀ w ∈ Q, w ∈ H) ∧ (z ≠ z' → 2 ≤ Q.length) := by
  obtain ⟨Q, hnd, hch, hh, hl, hQH, hlen⟩ := hH.path z hz z' hz'
  refine ⟨Q, ⟨hnd, ?_, hch, fun w hw => hH.off w (hQH w hw), ?_, ?_⟩, hQH, hlen⟩
  · rintro rfl
    simp at hh
  · intro q hq
    rw [hh] at hq
    simp only [Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact h0
  · intro q hq
    rw [hl] at hq
    simp only [Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact hj

lemma no_adj_succ (hD : CycData G c f) (hH : HH G f H) {t : ℕ} {z z' : V} (hz : z ∈ H)
    (hz' : z' ∈ H) (h0 : G.Adj (f t) z) (h1 : G.Adj (f (t + 1)) z') : False := by
  obtain ⟨Q, hQ, -, -⟩ := qpath (f := fun s => f (s + t)) (hD.HH_rot hH t) hz hz' (j := 1)
    (by simpa using h0) (by show G.Adj z' (f (1 + t)); rw [Nat.add_comm]; exact h1.symm)
  exact (hD.rot t).alpha hQ

lemma beta_gen (hD : CycData G c f) (hH : HH G f H) {t : ℕ} (ht1 : 1 ≤ t) (htc : t + 1 < c)
    {z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (h0 : G.Adj (f 0) z) (h1 : G.Adj (f t) z')
    (h : G.Adj (f (t + 1)) (f 1)) : False := by
  obtain ⟨Q, hQ, -, -⟩ := qpath hH hz hz' h0 h1.symm
  exact hD.F2 hQ ht1 (t := t + 1) (by omega) htc h (hD.adj (t + 1)).symm

lemma split_card (P : ℕ → Prop) [DecidablePred P] (a b d : ℕ) (hab : a ≤ b + 1) (hbd : b ≤ d) :
    ((Finset.Icc a d).filter P).card =
      ((Finset.Icc a b).filter P).card + ((Finset.Icc (b + 1) d).filter P).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases htb : t ≤ b
      · exact Or.inl ⟨⟨h1, htb⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  · rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ht'
    omega

theorem core [DecidableRel G.Adj] (hD : CycData G c f) (hH : HH G f H) {x : V} (hx : x ∈ H)
    {j : ℕ} {h1 h2 : V} (hh1 : h1 ∈ H) (hh2 : h2 ∈ H) (hne : h1 ≠ h2)
    (ha : G.Adj (f 0) h1) (hb : G.Adj (f j) h2) (hj0 : 0 < j) (hjc : j < c)
    (hmin : ∀ e, 0 < e → e < j → ∀ h ∈ H, ¬ G.Adj (f e) h)
    (hdeg : ∀ w, Fintype.card V + 2 ≤ 3 * G.degree w) : False := by
  classical
  have hc3 := hD.three
  have hα : ∀ t, (∃ h ∈ H, G.Adj (f t) h) → (∃ h ∈ H, G.Adj (f (t + 1)) h) → False := by
    rintro t ⟨z, hz, hz1⟩ ⟨z', hz', hz2⟩
    exact hD.no_adj_succ hH hz hz' hz1 hz2
  have hA0 : ∃ h ∈ H, G.Adj (f 0) h := ⟨h1, hh1, ha⟩
  have hAj : ∃ h ∈ H, G.Adj (f j) h := ⟨h2, hh2, hb⟩
  have hj2 : 2 ≤ j := by
    by_contra hcon
    have : j = 1 := by omega
    subst this
    exact hα 0 hA0 hAj
  have hAc1 : ¬ ∃ h ∈ H, G.Adj (f (c - 1)) h := by
    intro h
    apply hα (c - 1) h
    rw [show c - 1 + 1 = c by omega, hD.fc]
    exact hA0
  have hjc2 : j + 2 ≤ c := by
    by_contra hcon
    have : j = c - 1 := by omega
    rw [this] at hAj
    exact hAc1 hAj
  have hAu : ¬ ∃ h ∈ H, G.Adj (f 1) h := fun h => hα 0 hA0 h
  have hAv : ¬ ∃ h ∈ H, G.Adj (f (j + 1)) h := fun h => hα j hAj h
  obtain ⟨Q0, hQ0, hQ0H, hQ0l⟩ := qpath hH hh1 hh2 ha hb.symm
  have hQ02 := hQ0l hne
  have cF1 : ∀ t, 1 ≤ t → t < j → G.Adj (f (j + 1)) (f t) → G.Adj (f 1) (f (t + 1)) → False :=
    fun t ht1 htj h1' h2' => hD.F1 hQ0 hjc ht1 htj h1'.symm h2'.symm
  have cF2 : ∀ t, j < t → t < c → G.Adj (f 1) (f t) → G.Adj (f (j + 1)) (f (t + 1)) → False :=
    fun t hjt htc h1' h2' => hD.F2 hQ0 (by omega) hjt htc h1'.symm h2'.symm
  have cF3 : ∀ t, j < t → t + 1 < c → G.Adj (f 1) (f t) → G.Adj (f (j + 1)) (f (t + 2)) →
      False :=
    fun t hjt htc h1' h2' => hD.F3 hQ0 hQ02 (by omega) hjt htc h1'.symm h2'.symm
  have cF6 : ∀ r, (∀ t, f t ≠ r) → r ∉ H → G.Adj (f 1) r → G.Adj (f (j + 1)) r → False :=
    fun r hr hrH h1' h2' =>
      hD.F6 hQ0 (by omega) hjc hr (fun hm => hrH (hQ0H r hm)) h1'.symm h2'.symm
  have cF4u : ∀ t, 2 ≤ t → t + 1 < c → (∃ h ∈ H, G.Adj (f t) h) →
      G.Adj (f 1) (f (t + 1)) → False := by
    rintro t ht2 htc ⟨z', hz', hz'1⟩ h
    exact hD.beta_gen hH (by omega) htc hh1 hz' ha hz'1 h.symm
  have cF4v : ∀ t, j + 2 ≤ t → t + 1 < c → (∃ h ∈ H, G.Adj (f t) h) →
      G.Adj (f (j + 1)) (f (t + 1)) → False := by
    rintro t ht2 htc ⟨z', hz', hz'1⟩ h
    have := (hD.rot j).beta_gen (hD.HH_rot hH j) (t := t - j) (by omega) (by omega) hh2 hz'
      (by simpa using hb)
      (by show G.Adj (f (t - j + j)) z'; rw [show t - j + j = t by omega]; exact hz'1)
    apply this
    show G.Adj (f (t - j + 1 + j)) (f (1 + j))
    rw [show t - j + 1 + j = t + 1 by omega, Nat.add_comm 1 j]
    exact h.symm
  
  have claim1 : ((Finset.Icc 1 j).filter (fun t => G.Adj (f 1) (f t))).card +
      ((Finset.Icc 1 j).filter (fun t => G.Adj (f (j + 1)) (f t))).card ≤ j := by
    have e1 : ((Finset.Icc 1 j).filter (fun t => G.Adj (f (j + 1)) (f t))).card ≤
        ((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).card + 1 := by
      rw [split_card _ 1 (j - 1) j (by omega) (by omega)]
      have : ((Finset.Icc (j - 1 + 1) j).filter (fun t => G.Adj (f (j + 1)) (f t))).card ≤ 1 := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        omega
      omega
    have hY : (((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).image
        (· + 1)).card = ((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).card :=
      Finset.card_image_of_injective _ (add_left_injective 1)
    have hsub : (Finset.Icc 1 j).filter (fun t => G.Adj (f 1) (f t)) ∪
        ((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· + 1) ⊆
        Finset.Icc 2 j := by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at ht ⊢
      rcases ht with ⟨⟨h1', h2'⟩, h3⟩ | ⟨s, ⟨⟨hs1, hs2⟩, -⟩, rfl⟩
      · refine ⟨?_, h2'⟩
        by_contra hcon
        have : t = 1 := by omega
        subst this
        exact (G.ne_of_adj h3) rfl
      · omega
    have hdisj : Disjoint ((Finset.Icc 1 j).filter (fun t => G.Adj (f 1) (f t)))
        (((Finset.Icc 1 (j - 1)).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at ht ht'
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, rfl⟩ := ht'
      exact cF1 s hs1 (by omega) hs3 ht.2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hY, Nat.card_Icc] at this
    omega
  have claim2 : ((Finset.Icc (j + 1) c).filter (fun t => G.Adj (f 1) (f t))).card +
      ((Finset.Icc (j + 1) c).filter (fun t => G.Adj (f (j + 1)) (f t))).card +
      ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card ≤ c - j := by
    have e1 : ((Finset.Icc (j + 1) c).filter (fun t => G.Adj (f 1) (f t))).card ≤
        ((Finset.Icc (j + 1) (c - 1)).filter (fun t => G.Adj (f 1) (f t))).card + 1 := by
      rw [split_card _ (j + 1) (c - 1) c (by omega) (by omega)]
      have : ((Finset.Icc (c - 1 + 1) c).filter (fun t => G.Adj (f 1) (f t))).card ≤ 1 := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        omega
      omega
    have e2 : ((Finset.Icc (j + 1) c).filter (fun t => G.Adj (f (j + 1)) (f t))).card ≤
        ((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).card := by
      apply Finset.card_le_card
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      refine ⟨⟨?_, ht.1.2⟩, ht.2⟩
      by_contra hcon
      have : t = j + 1 := by omega
      subst this
      exact (G.ne_of_adj ht.2) rfl
    have hY2 : (((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).image
        (· - 1)).card = ((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp hq
      simp only at hpq
      omega
    have hZ : (((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).image
        (fun t => if G.Adj (f 1) (f t) then t + 1 else t)).card =
        ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp hq
      simp only at hpq
      split_ifs at hpq with h1' h2' h2'
      · omega
      · exfalso
        subst hpq
        exact hα p hp.2 hq.2
      · exfalso
        subst hpq
        exact hα q hq.2 hp.2
      · exact hpq
    have hsub : (Finset.Icc (j + 1) (c - 1)).filter (fun t => G.Adj (f 1) (f t)) ∪
        ((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· - 1) ∪
        ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).image
          (fun t => if G.Adj (f 1) (f t) then t + 1 else t) ⊆ Finset.Icc (j + 1) (c - 1) := by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_Icc]
      rcases ht with (⟨h1', -⟩ | ⟨s, ⟨⟨hs1, hs2⟩, -⟩, rfl⟩) | ⟨s, ⟨⟨hs1, hs2⟩, hsA⟩, rfl⟩
      · exact h1'
      · omega
      · have : s ≠ c - 1 := by
          rintro rfl
          exact hAc1 hsA
        split_ifs <;> omega
    have hd1 : Disjoint ((Finset.Icc (j + 1) (c - 1)).filter (fun t => G.Adj (f 1) (f t)))
        (((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· - 1)) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ht ht'
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, rfl⟩ := ht'
      have hs : s - 1 + 1 = s := by omega
      exact cF2 (s - 1) (by omega) (by omega) ht.2 (by rw [hs]; exact hs3)
    have hd2 : Disjoint ((Finset.Icc (j + 1) (c - 1)).filter (fun t => G.Adj (f 1) (f t)) ∪
        ((Finset.Icc (j + 2) c).filter (fun t => G.Adj (f (j + 1)) (f t))).image (· - 1))
        (((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).image
          (fun t => if G.Adj (f 1) (f t) then t + 1 else t)) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ht ht'
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hsA⟩, rfl⟩ := ht'
      have hs3 : s ≠ j + 1 := by
        rintro rfl
        exact hAv hsA
      have hs4 : s ≠ c - 1 := by
        rintro rfl
        exact hAc1 hsA
      by_cases hPs : G.Adj (f 1) (f s)
      · rw [if_pos hPs] at ht
        rcases ht with ⟨-, hP⟩ | ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr⟩
        · exact cF4u s (by omega) (by omega) hsA hP
        · have : r = s + 2 := by omega
          subst this
          exact cF3 s (by omega) (by omega) hPs hr3
      · rw [if_neg hPs] at ht
        rcases ht with ⟨-, hP⟩ | ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr⟩
        · exact hPs hP
        · have : r = s + 1 := by omega
          subst this
          exact cF4v s (by omega) (by omega) hsA hr3
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hY2, hZ,
      Nat.card_Icc] at this
    omega
  have claim3 : ((Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card ≤
      ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card + 2 := by
    have hsub : (Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h) ⊆ insert j (insert c
        ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h))) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      by_cases h1' : t = j
      · exact Or.inl h1'
      by_cases h2' : t = c
      · exact Or.inr (Or.inl h2')
      refine Or.inr (Or.inr ⟨⟨?_, by omega⟩, ht.2⟩)
      by_contra hcon
      obtain ⟨z, hz, hz'⟩ := ht.2
      exact hmin t (by omega) (by omega) z hz hz'
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le c
      ((Finset.Icc (j + 1) (c - 1)).filter (fun t => ∃ h ∈ H, G.Adj (f t) h))
    omega
  have hNu := split_card (fun t => G.Adj (f 1) (f t)) 1 j c (by omega) (by omega)
  have hNv := split_card (fun t => G.Adj (f (j + 1)) (f t)) 1 j c (by omega) (by omega)
  
  have hmemC : ∀ z, z ∈ (Finset.Icc 1 c).image f ↔ ∃ t, f t = z := by
    intro z
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨t, -, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      rw [hD.mod_eq t]
      by_cases h0 : t % c = 0
      · exact ⟨c, ⟨by omega, le_rfl⟩, by rw [h0, hD.fc]⟩
      · exact ⟨t % c, ⟨by omega, (Nat.mod_lt _ (by omega)).le⟩, rfl⟩
  have hCcard : ((Finset.Icc 1 c).image f).card = c := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    intro p hp q hq hpq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hp hq
    exact hD.win (s := 1) (by omega) (by omega) (by omega) (by omega) hpq
  have hn : Fintype.card V = ((Finset.Icc 1 c).image f).card +
      (Finset.univ.filter (fun z => z ∈ H)).card +
      (Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).card := by
    have hdisj1 : Disjoint ((Finset.Icc 1 c).image f) (Finset.univ.filter (fun z => z ∈ H)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      obtain ⟨t, rfl⟩ := (hmemC z).1 hz
      exact hH.off _ hz' t rfl
    have hdisj2 : Disjoint ((Finset.Icc 1 c).image f ∪ Finset.univ.filter (fun z => z ∈ H))
        (Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
      tauto
    have huniv : (Finset.Icc 1 c).image f ∪ Finset.univ.filter (fun z => z ∈ H) ∪
        Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H) = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      tauto
    have := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ] at this
    omega
  
  have hdeg_uv : ∀ i, (i = 1 ∨ i = j + 1) → G.degree (f i) ≤
      ((Finset.Icc 1 c).filter (fun t => G.Adj (f i) (f t))).card +
      ((Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).filter
        (G.Adj (f i))).card := by
    intro i hi
    have hAi : ¬ ∃ h ∈ H, G.Adj (f i) h := by
      rcases hi with rfl | rfl
      · exact hAu
      · exact hAv
    rw [← card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset (f i) ⊆
        ((Finset.Icc 1 c).filter (fun t => G.Adj (f i) (f t))).image f ∪
        (Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).filter
          (G.Adj (f i)) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      rw [Finset.mem_union]
      by_cases hzC : z ∈ (Finset.Icc 1 c).image f
      · left
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hzC
        exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, hz⟩, rfl⟩
      · right
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hzC, fun hzH => hAi ⟨z, hzH, hz⟩⟩, hz⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have := Finset.card_image_le (s := (Finset.Icc 1 c).filter (fun t => G.Adj (f i) (f t)))
      (f := f)
    omega
  have hdu := hdeg_uv 1 (Or.inl rfl)
  have hdv := hdeg_uv (j + 1) (Or.inr rfl)
  have hR : ((Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).filter
        (G.Adj (f 1))).card +
      ((Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).filter
        (G.Adj (f (j + 1)))).card ≤
      (Finset.univ.filter (fun z => z ∉ (Finset.Icc 1 c).image f ∧ z ∉ H)).card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_left]
      intro r hr hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
      exact cF6 r (fun t ht => hr.1.1 ((hmemC r).2 ⟨t, ht⟩)) hr.1.2 hr.2 hr'.2
  have hdx : G.degree x ≤ ((Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).card +
      ((Finset.univ.filter (fun z => z ∈ H)).card - 1) := by
    rw [← card_neighborFinset_eq_degree]
    have hxs : x ∈ Finset.univ.filter (fun z => z ∈ H) := by simp [hx]
    have hsub : G.neighborFinset x ⊆
        ((Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)).image f ∪
        (Finset.univ.filter (fun z => z ∈ H)).erase x := by
      intro z hz
      rw [mem_neighborFinset] at hz
      rw [Finset.mem_union]
      by_cases hzC : z ∈ (Finset.Icc 1 c).image f
      · left
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hzC
        exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, x, hx, hz.symm⟩, rfl⟩
      · right
        have hzoff : ∀ t, f t ≠ z := fun t ht => hzC ((hmemC z).2 ⟨t, ht⟩)
        have hzH : z ∈ H := hH.adj x hx z hzoff hz
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(G.ne_of_adj hz).symm, hzH⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_erase_of_mem hxs]
    have := Finset.card_image_le
      (s := (Finset.Icc 1 c).filter (fun t => ∃ h ∈ H, G.Adj (f t) h)) (f := f)
    omega
  have hx1 : 1 ≤ (Finset.univ.filter (fun z => z ∈ H)).card :=
    Finset.card_pos.2 ⟨x, by simp [hx]⟩
  have d1 := hdeg (f 1)
  have d2 := hdeg (f (j + 1))
  have d3 := hdeg x
  omega

end CycData

theorem main2 [DecidableRel G.Adj] (hG : IsKConnected G 2)
    (hdeg : ∀ w, Fintype.card V + 2 ≤ 3 * G.degree w) {a : V} (C : G.Walk a a)
    (hC : C.IsCycle) (hlong : C.length = G.circumference) {x y : V} (hx : x ∉ C.support)
    (hy : y ∉ C.support) (hxy : G.Adj x y) : False := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, C.length = c := ⟨_, rfl⟩
  have hc3 : 3 ≤ c := hc ▸ hC.three_le_length
  obtain ⟨f, hf⟩ : ∃ f : ℕ → V, ∀ t, f t = C.getVert (t % c) := ⟨_, fun _ => rfl⟩
  have hD : CycData G c f := by
    refine ⟨hc3, ?_, ?_, ?_, ?_⟩
    · intro t
      have hr : t % c < c := Nat.mod_lt _ (by omega)
      have e : (t + 1) % c = (t % c + 1) % c := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c by omega)]
      have hr' : t % c < C.length := by rw [hc]; exact hr
      have hadj := C.adj_getVert_succ hr'
      rw [hf, hf, e]
      by_cases h : t % c + 1 < c
      · rwa [Nat.mod_eq_of_lt h]
      · have h' : t % c + 1 = c := by omega
        rw [h', Nat.mod_self, Walk.getVert_zero]
        have hca : C.getVert c = a := by rw [← hc]; exact C.getVert_length
        rw [h', hca] at hadj
        exact hadj
    · intro t
      rw [hf, hf, Nat.add_mod_right]
    · intro s t hs ht h
      rw [hf, hf, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h
      exact hC.getVert_injOn' (show s ≤ C.length - 1 by omega) (show t ≤ C.length - 1 by omega) h
    · intro M hM hMc hM3
      have hmem := cycle_of_list M hM hMc hM3
      have hbdd : BddAbove G.cycleLengths := by
        refine ⟨Fintype.card V, ?_⟩
        rintro k ⟨b, w, hw, rfl⟩
        exact cycle_length_le w hw
      have := le_csSup hbdd hmem
      have hcirc : G.circumference = c := hlong.symm.trans hc
      unfold circumference at hcirc
      omega
  have hO : ∀ z, z ∉ C.support ↔ ∀ t, f t ≠ z := by
    intro z
    constructor
    · intro hz t ht
      rw [hf] at ht
      exact hz (ht ▸ C.getVert_mem_support _)
    · intro h hz
      obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.1 hz
      by_cases hnc : n < c
      · exact h n (by rw [hf, Nat.mod_eq_of_lt hnc]; exact hn)
      · have : n = C.length := by omega
        rw [this, Walk.getVert_length] at hn
        apply h 0
        rw [hf, Nat.zero_mod, Walk.getVert_zero]
        exact hn
  have toIdx : ∀ z ∈ C.support, ∃ t, t < c ∧ f t = z := by
    intro z hz
    by_contra hne
    exact (hO z).2 (fun t ht => hne ⟨t % c, Nat.mod_lt _ (by omega), by rw [← hD.mod_eq]; exact ht⟩) hz
  
  let O : Set V := {w | w ∉ C.support}
  have hxO : x ∈ O := hx
  have hyO : y ∈ O := hy
  let H : Set V := {z | ∃ hz : z ∈ O, (G.induce O).Reachable ⟨x, hxO⟩ ⟨z, hz⟩}
  have hxH : x ∈ H := ⟨hxO, Reachable.refl _⟩
  have hHO : ∀ z ∈ H, z ∉ C.support := fun z hz => hz.1
  have hH : HH G f H := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact (hO z).1 (hHO z hz)
    · rintro z ⟨hz, hr⟩ w hw hzw
      have hwO : w ∈ O := (hO w).2 hw
      exact ⟨hwO, hr.trans (Adj.reachable (show (G.induce O).Adj ⟨z, hz⟩ ⟨w, hwO⟩ from hzw))⟩
    · rintro z ⟨hz, hr⟩ z' ⟨hz', hr'⟩
      obtain ⟨p⟩ := hr.symm.trans hr'
      let q := p.toPath
      refine ⟨q.1.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact q.2.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map _).2 (q.1.isChain_adj_support.imp (fun a b h => h))
      · rw [← Walk.cons_tail_support]
        rfl
      · rw [List.getLast?_map, List.getLast?_eq_some_getLast q.1.support_ne_nil,
          Walk.getLast_support]
        rfl
      · intro w hw
        obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
        exact ⟨w'.2, hr.trans ⟨q.1.takeUntil w' hw'⟩⟩
      · intro hne
        rw [List.length_map, Walk.length_support]
        have : q.1.length ≠ 0 := by
          intro h0
          apply hne
          exact congrArg Subtype.val (Walk.eq_of_length_eq_zero h0)
        omega
  have hyH : y ∈ H := hH.adj x hxH y ((hO y).1 hy) hxy
  
  have escape : ∀ e z w0, z ∈ H → z ≠ e → w0 ∈ C.support → w0 ≠ e →
      ∃ h ∈ H, h ≠ e ∧ ∃ b ∈ C.support, b ≠ e ∧ G.Adj h b := by
    intro e z w0 hzH hze hw0 hw0e
    have hconn := hG.2 {e} (by simp)
    have hzc : z ∈ ((({e} : Finset V) : Set V)ᶜ) := by simpa using hze
    have hw0c : w0 ∈ ((({e} : Finset V) : Set V)ᶜ) := by simpa using hw0e
    obtain ⟨p'⟩ := hconn.preconnected ⟨z, hzc⟩ ⟨w0, hw0c⟩
    let p := p'.map (Embedding.induce _).toHom
    have hp : ∀ w ∈ p.support, w ≠ e := by
      intro w hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨w', -, rfl⟩ := hw
      have := w'.2
      simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at this
      exact this
    have hw0H : w0 ∉ H := fun h => hHO w0 h hw0
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart H hzH hw0H
    refine ⟨d.fst, hd1, hp _ (p.dart_fst_mem_support_of_mem_darts hd), d.snd, ?_,
      hp _ (p.dart_snd_mem_support_of_mem_darts hd), d.adj⟩
    by_contra hns
    exact hd2 (hH.adj _ hd1 _ ((hO _).1 hns) d.adj)
  have haC : a ∈ C.support := C.start_mem_support
  have two : ∃ b ∈ C.support, ∃ b' ∈ C.support, b ≠ b' ∧ ∃ h ∈ H, ∃ h' ∈ H, h ≠ h' ∧
      G.Adj b h ∧ G.Adj b' h' := by
    obtain ⟨h2, hh2, hh2x, b, hb, -, hb2⟩ :=
      escape x y a hyH (G.ne_of_adj hxy).symm haC (fun h => hx (h ▸ haC))
    obtain ⟨h1, hh1, hh12, b1, hb1, -, hb1'⟩ :=
      escape h2 x a hxH (Ne.symm hh2x) haC (fun h => hHO h2 hh2 (h ▸ haC))
    by_cases hbb : b1 = b
    · rw [hbb] at hb1'
      have hf01 : f 0 ≠ f 1 := fun h => by have := hD.inj 0 1 (by omega) (by omega) h; omega
      have hfC : ∀ t, f t ∈ C.support := fun t => by
        by_contra hn
        exact (hO (f t)).1 hn t rfl
      obtain ⟨w0, hw0, hw0b⟩ : ∃ w0 ∈ C.support, w0 ≠ b := by
        by_cases h0 : f 0 = b
        · exact ⟨f 1, hfC 1, fun h => hf01 (h0.trans h.symm)⟩
        · exact ⟨f 0, hfC 0, h0⟩
      obtain ⟨h3, hh3, -, b3, hb3, hb3b, hb3'⟩ :=
        escape b h1 w0 hh1 (fun h => hHO h1 hh1 (h ▸ hb)) hw0 hw0b
      by_cases h31 : h3 = h1
      · rw [h31] at hb3'
        exact ⟨b3, hb3, b, hb, hb3b, h1, hh1, h2, hh2, hh12, hb3'.symm, hb2.symm⟩
      · exact ⟨b3, hb3, b, hb, hb3b, h3, hh3, h1, hh1, h31, hb3'.symm, hb1'.symm⟩
    · exact ⟨b1, hb1, b, hb, hbb, h1, hh1, h2, hh2, hh12, hb1'.symm, hb2.symm⟩
  obtain ⟨b, hb, b', hb', hbb', h, hh, h', hh', hhh', hbh, hbh'⟩ := two
  obtain ⟨p, hp, rfl⟩ := toIdx b hb
  obtain ⟨q, hq, rfl⟩ := toIdx b' hb'
  
  let D : ℕ → Prop := fun d => 0 < d ∧ ∃ p h h', h ∈ H ∧ h' ∈ H ∧ h ≠ h' ∧ G.Adj (f p) h ∧
    G.Adj (f (p + d)) h'
  have hDex : ∃ d, d < c ∧ D d := by
    have hpq : p ≠ q := by
      rintro rfl
      exact hbb' rfl
    rcases lt_or_gt_of_ne hpq with hpq | hpq
    · refine ⟨q - p, by omega, by omega, p, h, h', hh, hh', hhh', hbh, ?_⟩
      rw [show p + (q - p) = q by omega]
      exact hbh'
    · refine ⟨q + c - p, by omega, by omega, p, h, h', hh, hh', hhh', hbh, ?_⟩
      rw [show p + (q + c - p) = q + c by omega, hD.per]
      exact hbh'
  obtain ⟨d1, hd1c, hd1⟩ := hDex
  have hex : ∃ d, D d := ⟨d1, hd1⟩
  obtain ⟨hd0pos, p0, h1, h2, hh1, hh2, hne, ha, hb0⟩ := Nat.find_spec hex
  have hd0c : Nat.find hex < c := lt_of_le_of_lt (Nat.find_min' hex hd1) hd1c
  have hmin : ∀ e, 0 < e → e < Nat.find hex → ∀ h ∈ H, ¬ G.Adj (f (e + p0)) h := by
    intro e he hed h3 hh3 hadj
    have n1 := Nat.find_min hex hed
    have n2 := Nat.find_min hex (show Nat.find hex - e < Nat.find hex by omega)
    have e1 : h1 = h3 := by
      by_contra hc'
      exact n1 ⟨he, p0, h1, h3, hh1, hh3, hc', ha, by rw [Nat.add_comm]; exact hadj⟩
    have e2 : h3 = h2 := by
      by_contra hc'
      refine n2 ⟨by omega, p0 + e, h3, h2, hh3, hh2, hc', by rw [Nat.add_comm]; exact hadj, ?_⟩
      rw [show p0 + e + (Nat.find hex - e) = p0 + Nat.find hex by omega]
      exact hb0
    exact hne (e1.trans e2)
  exact CycData.core (hD.rot p0) (hD.HH_rot hH p0) hxH (j := Nat.find hex) hh1 hh2 hne
    (by simpa using ha) (by show G.Adj (f (Nat.find hex + p0)) h2; rw [Nat.add_comm]; exact hb0)
    hd0pos hd0c hmin hdeg

end OMA.Bondy2

open SimpleGraph in
theorem OMA.BondySmall.two : OMA.BondyCase2 := by
  intro V _ _ G _ hG hd a C hC hlong u v P hP
  have hdeg : ∀ w, Fintype.card V + 2 ≤ 3 * G.degree w := by
    intro w
    have h1 : (G.minDegree : ℝ) ≤ G.degree w := by exact_mod_cast G.minDegree_le_degree w
    have h2 : ((Fintype.card V : ℝ) + 2) ≤ 3 * G.degree w := by linarith
    exact_mod_cast h2
  by_contra hcon
  cases P with
  | nil => simp at hcon
  | @cons _ w _ h P' => exact OMA.Bondy2.main2 hG hdeg C hC hlong u.2 w.2 h

namespace OMA.Bondy3

open OMA.BondyK

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

variable {c : ℕ} {f : ℕ → V}

lemma arc_count [DecidableRel G.Adj] (hD : Cy G c f) {v : V} (hv : ∀ t, f t ≠ v) {i ℓ e : ℕ} (hℓ : 1 ≤ ℓ)
    (he : 1 ≤ e) (hlc : ℓ + e < c)
    (hA1 : ¬ G.Adj v (f (i + 1)))
    (hB1 : ¬ G.Adj (f (i + ℓ + 1)) (f (i + 1))) (hG1 : ¬ G.Adj (f (i + ℓ + e + 1)) (f (i + 1)))
    (pγα : PH G f (f (i + ℓ + e)) (f i) 1) (pβγ : PH G f (f (i + ℓ)) (f (i + ℓ + e)) 1)
    (pβα : PH G f (f (i + ℓ)) (f i) 2)
    (p0 : ∀ t, i + 2 ≤ t → t + 1 ≤ i + ℓ → G.Adj v (f t) →
      PH G f (f (i + ℓ)) (f t) 1 ∧ PH G f (f (i + ℓ + e)) (f t) 3 ∧ PH G f (f i) (f t) 3) :
    ((Finset.Icc (i + 1) (i + ℓ)).filter (fun t => G.Adj v (f t))).card +
    ((Finset.Icc (i + 1) (i + ℓ)).filter (fun t => G.Adj (f (i + 1)) (f t))).card +
    ((Finset.Icc (i + 1) (i + ℓ)).filter (fun t => G.Adj (f (i + ℓ + e + 1)) (f t))).card +
    ((Finset.Icc (i + 1) (i + ℓ)).filter (fun t => G.Adj (f (i + ℓ + 1)) (f t))).card
      ≤ ℓ + 2 := by
  classical
  set I := Finset.Icc (i + 1) (i + ℓ)
  set S0 := I.filter (fun t => G.Adj v (f t))
  set Sa := I.filter (fun t => G.Adj (f (i + 1)) (f t))
  set Sg := I.filter (fun t => G.Adj (f (i + ℓ + e + 1)) (f t))
  set Sb := I.filter (fun t => G.Adj (f (i + ℓ + 1)) (f t))
  
  have m0 : ∀ t ∈ S0, i + 2 ≤ t ∧ t ≤ i + ℓ := by
    intro t ht; simp only [S0, I, Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨?_, ht.1.2⟩
    by_contra h; have : t = i + 1 := by omega
    subst this; exact hA1 ht.2
  have ma : ∀ t ∈ Sa, i + 2 ≤ t ∧ t ≤ i + ℓ := by
    intro t ht; simp only [Sa, I, Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨?_, ht.1.2⟩
    by_contra h; have : t = i + 1 := by omega
    subst this; exact G.irrefl ht.2
  have mg : ∀ t ∈ Sg, i + 2 ≤ t ∧ t ≤ i + ℓ := by
    intro t ht; simp only [Sg, I, Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨?_, ht.1.2⟩
    by_contra h; have : t = i + 1 := by omega
    subst this; exact hG1 ht.2
  have mb : ∀ t ∈ Sb, i + 2 ≤ t ∧ t ≤ i + ℓ := by
    intro t ht; simp only [Sb, I, Finset.mem_filter, Finset.mem_Icc] at ht
    refine ⟨?_, ht.1.2⟩
    by_contra h; have : t = i + 1 := by omega
    subst this; exact hB1 ht.2
  have adj0 : ∀ t ∈ S0, G.Adj v (f t) := fun t ht => (Finset.mem_filter.mp ht).2
  have adja : ∀ t ∈ Sa, G.Adj (f (i + 1)) (f t) := fun t ht => (Finset.mem_filter.mp ht).2
  have adjg : ∀ t ∈ Sg, G.Adj (f (i + ℓ + e + 1)) (f t) := fun t ht => (Finset.mem_filter.mp ht).2
  have adjb : ∀ t ∈ Sb, G.Adj (f (i + ℓ + 1)) (f t) := fun t ht => (Finset.mem_filter.mp ht).2

  have x1 : ∀ t ∈ Sg, t + 1 ∉ Sa := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := mg t ht; obtain ⟨h1', h2'⟩ := ma _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := pγα
    have := R3 hD hX (b := i + ℓ + e) (j := c - ℓ - e) (p := c - ℓ - e + (t - i))
      (q := c - ℓ - e + (t - i) + 1) (by omega) (by omega) (by omega) (by omega) hh
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e) = i + c by omega)]; exact hl)
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e + (t - i)) = t + c by omega)]; exact adjg t ht)
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e) + 1 = (i + 1) + c by omega),
              hD.shift (show i + ℓ + e + (c - ℓ - e + (t - i) + 1) = (t + 1) + c by omega)]
          exact adja _ ht')
    omega
  
  have x2 : ∀ t ∈ Sb, t + 1 ∉ Sg := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := mb t ht; obtain ⟨h1', h2'⟩ := mg _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := pβγ
    have := R3 hD hX (b := i + ℓ) (j := e) (p := c - ℓ + (t - i))
      (q := c - ℓ + (t - i) + 1) (by omega) (by omega) (by omega) (by omega) hh hl
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i)) = t + c by omega)]; exact adjb t ht)
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i) + 1) = (t + 1) + c by omega)]
          exact adjg _ ht')
    omega
  
  have x3 : ∀ t ∈ Sb, t + 2 ∉ Sa := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := mb t ht; obtain ⟨h1', h2'⟩ := ma _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := pβα
    have := R3 hD hX (b := i + ℓ) (j := c - ℓ) (p := c - ℓ + (t - i))
      (q := c - ℓ + (t - i) + 2) (by omega) (by omega) (by omega) (by omega) hh
      (by rw [hD.shift (show i + ℓ + (c - ℓ) = i + c by omega)]; exact hl)
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i)) = t + c by omega)]; exact adjb t ht)
      (by rw [hD.shift (show i + ℓ + (c - ℓ) + 1 = (i + 1) + c by omega),
              hD.shift (show i + ℓ + (c - ℓ + (t - i) + 2) = (t + 2) + c by omega)]
          exact adja _ ht')
    omega
  
  have x4 : ∀ t ∈ S0, t + 1 ∉ Sb := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := m0 t ht; obtain ⟨h1', h2'⟩ := mb _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := (p0 t h1 (by omega) (adj0 t ht)).1
    have := R4 hD hX (b := i + ℓ) (j := c - ℓ + (t - i)) (q := c - ℓ + (t - i) + 1)
      (by omega) (by omega) (by omega) hh
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i)) = t + c by omega)]; exact hl)
      (by rw [hD.shift (show i + ℓ + (c - ℓ + (t - i) + 1) = (t + 1) + c by omega)]
          exact adjb _ ht')
    omega
  
  have x5 : ∀ t ∈ S0, t + 2 ∉ Sg := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := m0 t ht; obtain ⟨h1', h2'⟩ := mg _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := (p0 t h1 (by omega) (adj0 t ht)).2.1
    have := R4 hD hX (b := i + ℓ + e) (j := c - ℓ - e + (t - i)) (q := c - ℓ - e + (t - i) + 2)
      (by omega) (by omega) (by omega) hh
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e + (t - i)) = t + c by omega)]; exact hl)
      (by rw [hD.shift (show i + ℓ + e + (c - ℓ - e + (t - i) + 2) = (t + 2) + c by omega)]
          exact adjg _ ht')
    omega
  
  have x6 : ∀ t ∈ S0, t + 3 ∉ Sa := by
    intro t ht ht'
    obtain ⟨h1, h2⟩ := m0 t ht; obtain ⟨h1', h2'⟩ := ma _ ht'
    obtain ⟨X, hX, hK, hh, hl⟩ := (p0 t h1 (by omega) (adj0 t ht)).2.2
    have := R4 hD hX (b := i) (j := t - i) (q := t - i + 3)
      (by omega) (by omega) (by omega) hh
      (by rw [show i + (t - i) = t by omega]; exact hl)
      (by rw [show i + (t - i + 3) = t + 3 by omega]; exact adja _ ht')
    omega
  
  set T1 := Sg.image (· + 1)
  set T2 := Sb.image (· + 2)
  set T3 := S0.image (· + 3)
  have c1 : T1.card = Sg.card := Finset.card_image_of_injective _ (add_left_injective 1)
  have c2 : T2.card = Sb.card := Finset.card_image_of_injective _ (add_left_injective 2)
  have c3 : T3.card = S0.card := Finset.card_image_of_injective _ (add_left_injective 3)
  have d1 : Disjoint Sa T1 := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'; exact x1 t ht hx
  have d2 : Disjoint (Sa ∪ T1) T2 := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    rcases Finset.mem_union.mp hx with hx | hx
    · exact x3 t ht hx
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
      have : s = t + 1 := by omega
      subst this; exact x2 t ht hs
  have d3 : Disjoint (Sa ∪ T1 ∪ T2) T3 := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact x6 t ht hx
      · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
        have : s = t + 2 := by omega
        subst this; exact x5 t ht hs
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
      have : s = t + 1 := by omega
      subst this; exact x4 t ht hs
  have sub : Sa ∪ T1 ∪ T2 ∪ T3 ⊆ Finset.Icc (i + 2) (i + ℓ + 3) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, T1, T2, T3] at hx
    rw [Finset.mem_Icc]
    rcases hx with ((hx | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · have := ma x hx; omega
    · have := mg t ht; omega
    · have := mb t ht; omega
    · have := m0 t ht; omega
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1, c1, c2, c3, Nat.card_Icc] at this
  omega

variable {H : Finset V}

lemma master_C [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) {v : V} (hv : v ∈ H)
    {p1 p2 p3 : ℕ} (h12 : p1 < p2) (h23 : p2 < p3) (h31 : p3 < p1 + c)
    (a1 : Att G f H p1) (a2 : Att G f H p2) (a3 : Att G f H p3)
    (c12 : PH G f (f p1) (f p2) 2) (c23 : PH G f (f p2) (f p3) 2) (c13 : PH G f (f p1) (f p3) 2)
    (c2 : ∀ t, G.Adj v (f t) → f t ≠ f p1 → f t ≠ f p2 → f t ≠ f p3 →
      PH G f (f p1) (f t) 3 ∧ PH G f (f p2) (f t) 3 ∧ PH G f (f p3) (f t) 3) :
    ((Finset.Ioc p1 (p1 + c)).filter (fun t => G.Adj v (f t))).card +
    ((Finset.Ioc p1 (p1 + c)).filter (fun t => G.Adj (f (p1 + 1)) (f t))).card +
    ((Finset.Ioc p1 (p1 + c)).filter (fun t => G.Adj (f (p2 + 1)) (f t))).card +
    ((Finset.Ioc p1 (p1 + c)).filter (fun t => G.Adj (f (p3 + 1)) (f t))).card ≤ c + 6 := by
  have hvC := hC.off v hv
  have e1 : f (p1 + c) = f p1 := hD.per p1
  have e1s : f (p1 + c + 1) = f (p1 + 1) := hD.shift (by omega)
  have e2s : f (p2 + c + 1) = f (p2 + 1) := hD.shift (by omega)
  have a1c : Att G f H (p1 + c) := att_shift hD rfl a1
  
  have attv : ∀ t, G.Adj v (f t) → Att G f H t := fun t h => ⟨v, hv, h.symm⟩
  have pv1 : ∀ s t, Att G f H s → G.Adj v (f t) → PH G f (f s) (f t) 1 := by
    intro s t hs ht; obtain ⟨z, hz, h⟩ := hs; exact ph_of hC hz hv h ht.symm
  have nA : ∀ s, Att G f H s → ¬ G.Adj v (f (s + 1)) :=
    fun s hs h => G1 hD hC hs v hv h.symm
  
  have win : ∀ t, p1 ≤ t → t < p1 + c → ∀ p, p1 ≤ p → p < p1 + c → t ≠ p → f t ≠ f p :=
    fun t h1 h2 p h3 h4 h5 => hD.ne_of_window h1 h2 h3 h4 h5
  
  have hA := arc_count hD hvC (i := p1) (ℓ := p2 - p1) (e := p3 - p2) (by omega) (by omega)
    (by omega) (nA p1 a1)
    (fun h => G2 hD hC (j := p2 - p1) a1 (by rw [show p1 + (p2 - p1) = p2 by omega]; exact a2)
      (by omega) (by omega) h.symm)
    (fun h => G2 hD hC (j := p2 - p1 + (p3 - p2)) a1
      (by rw [show p1 + (p2 - p1 + (p3 - p2)) = p3 by omega]; exact a3) (by omega) (by omega)
      (by rw [show p1 + (p2 - p1 + (p3 - p2)) + 1 = p1 + (p2 - p1) + (p3 - p2) + 1 by omega]
          exact h.symm))
    (by rw [show p1 + (p2 - p1) + (p3 - p2) = p3 by omega]; exact (c13.mono (by omega)).symm)
    (by rw [show p1 + (p2 - p1) + (p3 - p2) = p3 by omega, show p1 + (p2 - p1) = p2 by omega]
        exact c23.mono (by omega))
    (by rw [show p1 + (p2 - p1) = p2 by omega]; exact c12.symm)
    (by
      intro t ht1 ht2 hvt
      have n1 := win t (by omega) (by omega) p1 le_rfl (by omega) (by omega)
      have n2 := win t (by omega) (by omega) p2 (by omega) (by omega) (by omega)
      have n3 := win t (by omega) (by omega) p3 (by omega) (by omega) (by omega)
      obtain ⟨q1, q2, q3⟩ := c2 t hvt n1 n2 n3
      refine ⟨?_, ?_, q1⟩
      · rw [show p1 + (p2 - p1) = p2 by omega]; exact pv1 p2 t a2 hvt
      · rw [show p1 + (p2 - p1) + (p3 - p2) = p3 by omega]; exact q3)
  rw [show p1 + (p2 - p1) = p2 by omega, show p2 + (p3 - p2) + 1 = p3 + 1 by omega] at hA
  
  have hB := arc_count hD hvC (i := p2) (ℓ := p3 - p2) (e := c + p1 - p3) (by omega) (by omega)
    (by omega) (nA p2 a2)
    (fun h => G2 hD hC (j := p3 - p2) a2 (by rw [show p2 + (p3 - p2) = p3 by omega]; exact a3)
      (by omega) (by omega) h.symm)
    (fun h => G2 hD hC (j := p3 - p2 + (c + p1 - p3)) a2
      (by rw [show p2 + (p3 - p2 + (c + p1 - p3)) = p1 + c by omega]; exact a1c) (by omega)
      (by omega)
      (by rw [show p2 + (p3 - p2 + (c + p1 - p3)) + 1 = p2 + (p3 - p2) + (c + p1 - p3) + 1 by omega]
          exact h.symm))
    (by rw [show p2 + (p3 - p2) + (c + p1 - p3) = p1 + c by omega, e1]; exact c12.mono (by omega))
    (by rw [show p2 + (p3 - p2) + (c + p1 - p3) = p1 + c by omega, e1,
          show p2 + (p3 - p2) = p3 by omega]
        exact (c13.mono (by omega)).symm)
    (by rw [show p2 + (p3 - p2) = p3 by omega]; exact c23.symm)
    (by
      intro t ht1 ht2 hvt
      have n1 := win t (by omega) (by omega) p1 le_rfl (by omega) (by omega)
      have n2 := win t (by omega) (by omega) p2 (by omega) (by omega) (by omega)
      have n3 := win t (by omega) (by omega) p3 (by omega) (by omega) (by omega)
      obtain ⟨q1, q2, q3⟩ := c2 t hvt n1 n2 n3
      refine ⟨?_, ?_, q2⟩
      · rw [show p2 + (p3 - p2) = p3 by omega]; exact pv1 p3 t a3 hvt
      · rw [show p2 + (p3 - p2) + (c + p1 - p3) = p1 + c by omega, e1]; exact q1)
  rw [show p2 + (p3 - p2) = p3 by omega,
    show p3 + (c + p1 - p3) + 1 = p1 + c + 1 by omega, e1s] at hB
  
  have hCc := arc_count hD hvC (i := p3) (ℓ := c + p1 - p3) (e := p2 - p1) (by omega) (by omega)
    (by omega) (nA p3 a3)
    (fun h => G2 hD hC (j := c + p1 - p3) a3
      (by rw [show p3 + (c + p1 - p3) = p1 + c by omega]; exact a1c) (by omega) (by omega) h.symm)
    (fun h => G2 hD hC (j := c + p1 - p3 + (p2 - p1)) a3
      (by rw [show p3 + (c + p1 - p3 + (p2 - p1)) = p2 + c by omega]; exact att_shift hD rfl a2)
      (by omega) (by omega)
      (by rw [show p3 + (c + p1 - p3 + (p2 - p1)) + 1 = p3 + (c + p1 - p3) + (p2 - p1) + 1 by omega]
          exact h.symm))
    (by rw [show p3 + (c + p1 - p3) + (p2 - p1) = p2 + c by omega, hD.per]
        exact (c23.mono (by omega)))
    (by rw [show p3 + (c + p1 - p3) + (p2 - p1) = p2 + c by omega, hD.per,
          show p3 + (c + p1 - p3) = p1 + c by omega, e1]
        exact c12.mono (by omega))
    (by rw [show p3 + (c + p1 - p3) = p1 + c by omega, e1]; exact c13)
    (by
      intro t ht1 ht2 hvt
      have n1 := win t (by omega) (by omega) p1 le_rfl (by omega) (by omega)
      have n2 := win t (by omega) (by omega) p2 (by omega) (by omega) (by omega)
      have n3 := win t (by omega) (by omega) p3 (by omega) (by omega) (by omega)
      obtain ⟨q1, q2, q3⟩ := c2 t hvt n1 n2 n3
      refine ⟨?_, ?_, q3⟩
      · rw [show p3 + (c + p1 - p3) = p1 + c by omega, e1]; exact pv1 p1 t a1 hvt
      · rw [show p3 + (c + p1 - p3) + (p2 - p1) = p2 + c by omega, hD.per]; exact q2)
  rw [show p3 + (c + p1 - p3) = p1 + c by omega, e1s,
    show p1 + c + (p2 - p1) + 1 = p2 + c + 1 by omega, e2s] at hCc
  simp only [Finset.Icc_add_one_left_eq_Ioc] at hA hB hCc
  rw [split_Ioc _ (show p1 ≤ p2 by omega) (show p2 ≤ p1 + c by omega),
    split_Ioc _ (show p2 ≤ p3 by omega) (show p3 ≤ p1 + c by omega)]
  rw [split_Ioc _ (show p1 ≤ p2 by omega) (show p2 ≤ p1 + c by omega),
    split_Ioc _ (show p2 ≤ p3 by omega) (show p3 ≤ p1 + c by omega)]
  rw [split_Ioc _ (show p1 ≤ p2 by omega) (show p2 ≤ p1 + c by omega),
    split_Ioc _ (show p2 ≤ p3 by omega) (show p3 ≤ p1 + c by omega)]
  rw [split_Ioc _ (show p1 ≤ p2 by omega) (show p2 ≤ p1 + c by omega),
    split_Ioc _ (show p2 ≤ p3 by omega) (show p3 ≤ p1 + c by omega)]
  omega

lemma four_count [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) {v : V} (hv : v ∈ H)
    {p1 p2 p3 : ℕ} (h12 : p1 < p2) (h23 : p2 < p3) (h31 : p3 < p1 + c)
    (a1 : Att G f H p1) (a2 : Att G f H p2) (a3 : Att G f H p3)
    (c12 : PH G f (f p1) (f p2) 2) (c23 : PH G f (f p2) (f p3) 2) (c13 : PH G f (f p1) (f p3) 2)
    (c2 : ∀ t, G.Adj v (f t) → f t ≠ f p1 → f t ≠ f p2 → f t ≠ f p3 →
      PH G f (f p1) (f t) 3 ∧ PH G f (f p2) (f t) 3 ∧ PH G f (f p3) (f t) 3) :
    G.degree v + G.degree (f (p1 + 1)) + G.degree (f (p2 + 1)) + G.degree (f (p3 + 1)) ≤
      Fintype.card V + 5 := by
  have hM := master_C hD hC hv h12 h23 h31 a1 a2 a3 c12 c23 c13 c2
  simp only [card_on_cycle hD p1] at hM
  set Cs := (Finset.range c).image f with hCs
  set R : Finset V := (Finset.univ.filter (fun y => y ∉ Cs ∧ y ∉ H)) with hR
  have offCs : ∀ y ∈ H, y ∉ Cs := by
    intro y hy hyC
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hyC
    exact hC.off y hy t ht
  have split : ∀ x, G.degree x = ((G.neighborFinset x).filter (· ∈ Cs)).card +
      ((G.neighborFinset x).filter (· ∈ H)).card +
      ((G.neighborFinset x).filter (· ∈ R)).card := by
    intro x
    rw [← card_neighborFinset_eq_degree,
      ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset x) (· ∈ Cs)]
    have : ((G.neighborFinset x).filter (fun a => ¬ a ∈ Cs)) =
        ((G.neighborFinset x).filter (· ∈ H)) ∪ ((G.neighborFinset x).filter (· ∈ R)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_union, hR, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hy : y ∈ H
        · exact Or.inl ⟨h1, hy⟩
        · exact Or.inr ⟨h1, h2, hy⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
        · exact ⟨h1, offCs y h2⟩
        · exact ⟨h1, h2⟩
    rw [this, Finset.card_union_of_disjoint, Nat.add_assoc]
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_filter, hR, Finset.mem_univ, true_and] at h1 h2
    exact h2.2.2 h1.2
  
  have hn : Fintype.card V = c + H.card + R.card := by
    rw [← card_cset hD, ← Finset.card_univ]
    have : (Finset.univ : Finset V) = Cs ∪ H ∪ R := by
      ext y; simp only [Finset.mem_univ, Finset.mem_union, hR, Finset.mem_filter, true_iff]
      tauto
    rw [this, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_left]; intro y h1 h2; exact offCs y h2 h1
    · rw [Finset.disjoint_left]; intro y h1 h2
      simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact h2.1 h
      · exact h2.2 h
  
  have hvR : ((G.neighborFinset v).filter (· ∈ R)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyR
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hyR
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
  
  have sH : ∀ s, Att G f H s → ((G.neighborFinset (f (s + 1))).filter (· ∈ H)).card = 0 := by
    intro s hs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hyH
    exact G1 hD hC hs y hyH ((mem_neighborFinset _ _ _).mp hy)
  have disj : ∀ s j, Att G f H s → Att G f H (s + j) → 1 ≤ j → j < c →
      Disjoint ((G.neighborFinset (f (s + 1))).filter (· ∈ R))
        ((G.neighborFinset (f (s + j + 1))).filter (· ∈ R)) := by
    intro s j hs hsj hj hjc
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_filter, mem_neighborFinset, hR, Finset.mem_univ, true_and] at h1 h2
    exact G3 hD hC hs hsj hj hjc h1.2.2 (fun t ht => h1.2.1 (ht ▸ hD.mem_cset t)) h1.1 h2.1.symm
  have d12 := disj p1 (p2 - p1) a1 (by rw [show p1 + (p2 - p1) = p2 by omega]; exact a2)
    (by omega) (by omega)
  have d13 := disj p1 (p3 - p1) a1 (by rw [show p1 + (p3 - p1) = p3 by omega]; exact a3)
    (by omega) (by omega)
  have d23 := disj p2 (p3 - p2) a2 (by rw [show p2 + (p3 - p2) = p3 by omega]; exact a3)
    (by omega) (by omega)
  rw [show p1 + (p2 - p1) = p2 by omega] at d12
  rw [show p1 + (p3 - p1) = p3 by omega] at d13
  rw [show p2 + (p3 - p2) = p3 by omega] at d23
  have hRsum : ((G.neighborFinset (f (p1 + 1))).filter (· ∈ R)).card +
      ((G.neighborFinset (f (p2 + 1))).filter (· ∈ R)).card +
      ((G.neighborFinset (f (p3 + 1))).filter (· ∈ R)).card ≤ R.card := by
    rw [← Finset.card_union_of_disjoint d12, ← Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨d13, d23⟩)]
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_union, Finset.mem_filter] at hy
    rcases hy with (h | h) | h <;> exact h.2
  rw [split v, split (f (p1 + 1)), split (f (p2 + 1)), split (f (p3 + 1)), sH p1 a1, sH p2 a2,
    sH p3 a3, hvR, hn]
  omega

def Aset (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  ((Finset.range c).image f).filter (fun y => ∃ z ∈ H, G.Adj y z)

def Mset (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  (Aset G c f H).filter (fun y => 2 ≤ (H.filter (G.Adj y)).card)

lemma two_nbrs {H : Finset V} [DecidableRel G.Adj] {y : V} (h : 2 ≤ (H.filter (G.Adj y)).card)
    (z' : V) : ∃ z ∈ H, G.Adj y z ∧ z ≠ z' := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (G.Adj y)).card)
  simp only [Finset.mem_filter] at ha hb
  by_cases h' : a = z'
  · exact ⟨b, hb.1, hb.2, fun e => hab (h'.trans e.symm)⟩
  · exact ⟨a, ha.1, ha.2, h'⟩

lemma gap_bound [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) :
    2 * (Aset G c f H).card + (Mset G c f H).card ≤ c := by
  have hc : 0 < c := by have := hD.three; omega
  set Ai := (Finset.range c).filter (fun t => ∃ z ∈ H, G.Adj (f t) z)
  set Mi := Ai.filter (fun t => 2 ≤ (H.filter (G.Adj (f t))).card)
  have injr : Set.InjOn f (Finset.range c : Set ℕ) := by
    intro i hi j hj h; exact hD.inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have hA : (Aset G c f H).card = Ai.card := by
    rw [← Finset.card_image_of_injOn (injr.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    congr 1; ext y
    simp only [Aset, Ai, Att, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩; exact ⟨t, ⟨ht, h⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, h⟩
  have hM : (Mset G c f H).card = Mi.card := by
    rw [← Finset.card_image_of_injOn (injr.mono (Finset.coe_subset.mpr
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))]
    congr 1; ext y
    simp only [Mset, Aset, Mi, Ai, Att, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨t, ht, rfl⟩, h⟩, h2⟩; exact ⟨t, ⟨⟨ht, h⟩, h2⟩, rfl⟩
    · rintro ⟨t, ⟨⟨ht, h⟩, h2⟩, rfl⟩; exact ⟨⟨⟨t, ht, rfl⟩, h⟩, h2⟩
  have attmod : ∀ s, Att G f H (s % c) → Att G f H s := by
    intro s ⟨z, hz, h⟩; exact ⟨z, hz, by rw [hD.mod]; exact h⟩
  set B1 := Ai.image (fun t => (t + 1) % c)
  set B2 := Mi.image (fun t => (t + 2) % c)
  have i1 : B1.card = Ai.card := by
    apply Finset.card_image_of_injOn
    intro s hs t ht hst
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Ai] at hs ht
    have : (s + 1) % c = (t + 1) % c := hst
    have h2 := Nat.ModEq.add_right_cancel' 1 this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt ht.1] at h2
  have i2 : B2.card = Mi.card := by
    apply Finset.card_image_of_injOn
    intro s hs t ht hst
    have hs' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_coe.mp hs)).1).1
    have ht' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_coe.mp ht)).1).1
    have : (s + 2) % c = (t + 2) % c := hst
    have h2 := Nat.ModEq.add_right_cancel' 2 this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs', Nat.mod_eq_of_lt ht'] at h2
  have d1 : Disjoint Ai B1 := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    simp only [Ai, Finset.mem_filter] at hx ht
    obtain ⟨z, hz, h⟩ := attmod _ hx.2
    exact G1 hD hC ht.2 z hz h
  have d2 : Disjoint (Ai ∪ B1) B2 := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    simp only [Mi, Ai, Finset.mem_filter] at ht
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [Ai, Finset.mem_filter] at hx
      obtain ⟨z', hz', h'⟩ := attmod _ hx.2
      obtain ⟨z, hz, hzt, hzz⟩ := two_nbrs ht.2 z'
      obtain ⟨X, hX, hK, h1, h2⟩ := ph_two hC hz hz' hzz hzt h'
      have := R1 hD hX (b := t) (j := 2) (by omega) (by have := hD.three; omega) h1 h2
      omega
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
      simp only [Ai, Finset.mem_filter] at hs
      have h2 : s % c = (t + 1) % c := Nat.ModEq.add_right_cancel' 1
        (show (s + 1) % c = (t + 1 + 1) % c from hst)
      have : f s = f (t + 1) := by rw [hD.eq_iff]; exact h2
      obtain ⟨z, hz, h⟩ := hs.2
      exact G1 hD hC ht.1.2 z hz (this ▸ h)
  have sub : Ai ∪ B1 ∪ B2 ⊆ Finset.range c := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, B1, B2] at hx
    rcases hx with (hx | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩
    · exact (Finset.mem_filter.mp hx).1
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hc)
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hc)
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, Finset.card_range,
    i1, i2] at this
  omega

lemma mem_Aset [DecidableRel G.Adj] {y : V} :
    y ∈ Aset G c f H ↔ (∃ t < c, f t = y) ∧ ∃ z ∈ H, G.Adj y z := by
  simp [Aset]

lemma four_sorted [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) {δ : ℕ}
    (hδ : ∀ x, δ ≤ G.degree x) (hn : Fintype.card V + 6 ≤ 4 * δ) {v : V} (hv : v ∈ H)
    (S : Finset V) (hSA : S ⊆ Aset G c f H)
    (hP : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → PH G f y y' 2)
    (hc2 : ∀ t, G.Adj v (f t) → f t ∉ S → ∀ y ∈ S, PH G f y (f t) 3)
    {p1 p2 p3 : ℕ} (h12 : p1 < p2) (h23 : p2 < p3) (h31 : p3 < p1 + c)
    (m1 : f p1 ∈ S) (m2 : f p2 ∈ S) (m3 : f p3 ∈ S)
    (hS : ∀ y ∈ S, y = f p1 ∨ y = f p2 ∨ y = f p3) : False := by
  have att : ∀ p, f p ∈ S → Att G f H p := fun p hp => (mem_Aset.mp (hSA hp)).2
  have n12 : f p1 ≠ f p2 := hD.ne_of_window (b := p1) le_rfl (by omega) (by omega) (by omega)
    (by omega)
  have n23 : f p2 ≠ f p3 := hD.ne_of_window (b := p1) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have n13 : f p1 ≠ f p3 := hD.ne_of_window (b := p1) le_rfl (by omega) (by omega) (by omega)
    (by omega)
  have h := four_count hD hC hv h12 h23 h31 (att p1 m1) (att p2 m2) (att p3 m3)
    (hP _ m1 _ m2 n12) (hP _ m2 _ m3 n23) (hP _ m1 _ m3 n13)
    (by
      intro t ht e1 e2 e3
      have hn : f t ∉ S := by
        intro hm; rcases hS _ hm with h | h | h
        · exact e1 h
        · exact e2 h
        · exact e3 h
      exact ⟨hc2 t ht hn _ m1, hc2 t ht hn _ m2, hc2 t ht hn _ m3⟩)
  have := hδ v; have := hδ (f (p1 + 1)); have := hδ (f (p2 + 1)); have := hδ (f (p3 + 1))
  omega

lemma four_ok [DecidableRel G.Adj] (hD : Cy G c f) (hC : Comp G f H) {δ : ℕ}
    (hδ : ∀ x, δ ≤ G.degree x) (hn : Fintype.card V + 6 ≤ 4 * δ) {v : V} (hv : v ∈ H)
    (S : Finset V) (hS3 : S.card = 3) (hSA : S ⊆ Aset G c f H)
    (hP : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → PH G f y y' 2)
    (hc2 : ∀ t, G.Adj v (f t) → f t ∉ S → ∀ y ∈ S, PH G f y (f t) 3) : False := by
  obtain ⟨x1, x2, x3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hS3
  obtain ⟨⟨t1, t1c, rfl⟩, -⟩ := mem_Aset.mp (hSA (show x1 ∈ ({x1, x2, x3} : Finset V) by simp))
  obtain ⟨⟨t2, t2c, rfl⟩, -⟩ := mem_Aset.mp (hSA (show x2 ∈ ({f t1, x2, x3} : Finset V) by simp))
  obtain ⟨⟨t3, t3c, rfl⟩, -⟩ := mem_Aset.mp (hSA (show x3 ∈ ({f t1, f t2, x3} : Finset V) by simp))
  have ne : ∀ i j, f i ≠ f j → i ≠ j := fun i j h e => h (e ▸ rfl)
  have a12 := ne _ _ h12; have a13 := ne _ _ h13; have a23 := ne _ _ h23
  have fs := fun p1 p2 p3 => @four_sorted _ _ _ G c f H _ hD hC δ hδ hn v hv _ hSA hP hc2 p1 p2 p3
  rcases Nat.lt_or_gt_of_ne a12 with b12 | b12 <;> rcases Nat.lt_or_gt_of_ne a13 with b13 | b13 <;>
    rcases Nat.lt_or_gt_of_ne a23 with b23 | b23
  · exact fs t1 t2 t3 b12 b23 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · exact fs t1 t3 t2 b13 b23 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · omega
  · exact fs t3 t1 t2 b13 b12 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · exact fs t2 t1 t3 b12 b13 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · omega
  · exact fs t2 t3 t1 b23 b13 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)
  · exact fs t3 t2 t1 b23 b12 (by omega) (by simp) (by simp) (by simp)
      (by intro y hy; simp at hy; tauto)

lemma endpoint (hC : Comp G f H) {x : V} (hx : x ∈ H) :
    ∃ v ∈ H, (∀ u ∈ H, G.Adj v u → u ∈ H → True) ∧
      ∀ u ∈ H, u ≠ v → (∃ w w', w ∈ H ∧ w' ∈ H ∧ w ≠ w' ∧ G.Adj v w ∧ G.Adj v w') →
        ∃ X, HP G H u v X ∧ 3 ≤ X.length := by
  obtain ⟨v, Q, hP, hmax⟩ := exists_headmax (G := G) hx
  have hvH : v ∈ H := hP.2.2 v (by simp)
  refine ⟨v, hvH, fun _ _ _ _ => trivial, ?_⟩
  intro u hu huv ⟨w, w', hw, hw', hww, hvw, hvw'⟩
  by_cases hadj : G.Adj u v
  · 
    have huP : u ∈ Q := by
      rcases List.mem_cons.mp (hmax u hu hadj.symm) with h | h
      · exact absurd h huv
      · exact h
    obtain ⟨Q1, Q2, rfl⟩ := List.append_of_mem huP
    have hnd := hP.1
    have hch := hP.2.2
    have hc := hP.2.1
    rcases Q1 with _ | ⟨q, Q1⟩
    · 
      obtain ⟨w0, hw0, hvw0, hw0u⟩ : ∃ w0 ∈ H, G.Adj v w0 ∧ w0 ≠ u := by
        by_cases h : w = u
        · exact ⟨w', hw', hvw', fun e => hww (h.trans e.symm)⟩
        · exact ⟨w, hw, hvw, h⟩
      have hw0Q : w0 ∈ Q2 := by
        have := hmax w0 hw0 hvw0
        simp at this
        rcases this with h | h | h
        · exact absurd h (G.ne_of_adj hvw0).symm
        · exact absurd h hw0u
        · exact h
      obtain ⟨R1, R2, rfl⟩ := List.append_of_mem hw0Q
      have hpre : List.Sublist (v :: (u :: R1 ++ [w0])) (v :: ([] ++ u :: (R1 ++ w0 :: R2))) := by
        simp only [List.nil_append]
        refine List.Sublist.cons₂ v ?_
        have : u :: (R1 ++ w0 :: R2) = (u :: R1 ++ [w0]) ++ R2 := by simp
        rw [this]; exact List.sublist_append_left _ _
      have hl : (u :: R1 ++ [w0]).getLast? = some w0 := List.getLast?_concat
      refine ⟨(u :: R1 ++ [w0]) ++ [v], ⟨?_, ?_, ?_, by simp, List.getLast?_concat⟩, by simp⟩
      · exact (List.perm_append_singleton v _).nodup_iff.mpr (hnd.sublist hpre)
      · have hc2 : (v :: (u :: R1 ++ [w0])).IsChain G.Adj := by
          have : (v :: (u :: R1 ++ [w0]) ++ R2).IsChain G.Adj := by simpa using hc
          exact (List.isChain_append.mp this).1
        have hc3 : (u :: R1 ++ [w0]).IsChain G.Adj := (List.isChain_cons.mp hc2).2
        refine hc3.append (List.isChain_singleton v) ?_
        intro a ha b hb
        rw [hl] at ha
        obtain rfl : w0 = a := by simpa using ha
        obtain rfl : v = b := by simpa using hb
        exact hvw0.symm
      · intro z hz
        exact hch z (hpre.subset ((List.perm_append_singleton v _).mem_iff.mp hz))
    · 
      refine ⟨(v :: q :: Q1 ++ [u]).reverse, ⟨?_, ?_, ?_, by simp, by rw [List.getLast?_reverse]; rfl⟩, by simp⟩
      · rw [List.nodup_reverse]
        have : (v :: q :: Q1 ++ [u] ++ Q2).Nodup := by simpa using hnd
        exact (List.nodup_append.mp this).1
      · rw [List.isChain_reverse]
        have : (v :: q :: Q1 ++ [u] ++ Q2).IsChain G.Adj := by simpa using hc
        exact (List.isChain_append.mp this).1.imp (fun _ _ h => h.symm)
      · intro z hz; exact hch z (by simp at hz ⊢; tauto)
  · obtain ⟨X, hX⟩ := hC.conn u hu v hvH
    exact ⟨X, hX, hX.three_le hadj huv⟩

section types

variable [DecidableRel G.Adj]

def NC (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (x : V) : Finset V :=
  (G.neighborFinset x).filter (· ∈ (Finset.range c).image f)

def X1 (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) : Finset V :=
  H.filter (fun x => ∃ a ∈ Aset G c f H, H.filter (G.Adj a) = {x})

def Ty (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) :
    Finset (V ⊕ V) :=
  (Mset G c f H).disjSum (X1 G c f H)

open Classical in

noncomputable def rep (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (f : ℕ → V) (H : Finset V) :
    V ⊕ V → V
  | Sum.inl a => a
  | Sum.inr x => if h : ∃ a ∈ Aset G c f H, H.filter (G.Adj a) = {x} then h.choose else x

lemma mem_Mset {y : V} : y ∈ Mset G c f H ↔ y ∈ Aset G c f H ∧ 2 ≤ (H.filter (G.Adj y)).card := by
  simp [Mset]

lemma Aset_dich {a : V} (ha : a ∈ Aset G c f H) :
    a ∈ Mset G c f H ∨ ∃ x ∈ H, H.filter (G.Adj a) = {x} := by
  by_cases h2 : 2 ≤ (H.filter (G.Adj a)).card
  · exact Or.inl (mem_Mset.mpr ⟨ha, h2⟩)
  · right
    obtain ⟨-, z, hz, hza⟩ := mem_Aset.mp ha
    have h1 : (H.filter (G.Adj a)).card = 1 := by
      have : 0 < (H.filter (G.Adj a)).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hza⟩⟩
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have : x ∈ H.filter (G.Adj a) := by rw [hx]; simp
    exact ⟨x, (Finset.mem_filter.mp this).1, hx⟩

lemma rep_inl (a : V) : rep G c f H (Sum.inl a) = a := rfl

lemma rep_inr {x : V} (hx : x ∈ X1 G c f H) :
    rep G c f H (Sum.inr x) ∈ Aset G c f H ∧
      H.filter (G.Adj (rep G c f H (Sum.inr x))) = {x} := by
  have h : ∃ a ∈ Aset G c f H, H.filter (G.Adj a) = {x} := (Finset.mem_filter.mp hx).2
  simp only [rep, dif_pos h]
  exact h.choose_spec

lemma rep_mem {s : V ⊕ V} (hs : s ∈ Ty G c f H) : rep G c f H s ∈ Aset G c f H := by
  rcases s with a | x
  · simp only [Ty, Finset.inl_mem_disjSum] at hs; exact (mem_Mset.mp hs).1
  · simp only [Ty, Finset.inr_mem_disjSum] at hs; exact (rep_inr hs).1

lemma single_ne_multi {a b : V} {x : V} (ha : H.filter (G.Adj a) = {x})
    (hb : 2 ≤ (H.filter (G.Adj b)).card) : a ≠ b := by
  rintro rfl; rw [ha] at hb; simp at hb

lemma rep_pair (hC : Comp G f H) {s s' : V ⊕ V} (hs : s ∈ Ty G c f H) (hs' : s' ∈ Ty G c f H)
    (hne : s ≠ s') :
    rep G c f H s ≠ rep G c f H s' ∧ PH G f (rep G c f H s) (rep G c f H s') 2 := by
  rcases s with a | x <;> rcases s' with b | y <;>
    simp only [Ty, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hs hs'
  · have hab : a ≠ b := fun h => hne (h ▸ rfl)
    refine ⟨hab, ?_⟩
    obtain ⟨-, z', hz', hbz'⟩ := mem_Aset.mp (mem_Mset.mp hs').1
    obtain ⟨z, hz, haz, hzz⟩ := two_nbrs (mem_Mset.mp hs).2 z'
    exact ph_two hC hz hz' hzz haz hbz'
  · obtain ⟨-, hy⟩ := rep_inr hs'
    have hyH : y ∈ H := (Finset.mem_filter.mp hs').1
    refine ⟨(single_ne_multi hy (mem_Mset.mp hs).2).symm, ?_⟩
    obtain ⟨z, hz, haz, hzz⟩ := two_nbrs (mem_Mset.mp hs).2 y
    have : G.Adj (rep G c f H (Sum.inr y)) y := by
      have : y ∈ H.filter (G.Adj (rep G c f H (Sum.inr y))) := by rw [hy]; simp
      exact (Finset.mem_filter.mp this).2
    exact ph_two hC hz hyH hzz haz this
  · obtain ⟨-, hx⟩ := rep_inr hs
    have hxH : x ∈ H := (Finset.mem_filter.mp hs).1
    refine ⟨single_ne_multi hx (mem_Mset.mp hs').2, ?_⟩
    obtain ⟨z, hz, hbz, hzz⟩ := two_nbrs (mem_Mset.mp hs').2 x
    have : G.Adj (rep G c f H (Sum.inr x)) x := by
      have : x ∈ H.filter (G.Adj (rep G c f H (Sum.inr x))) := by rw [hx]; simp
      exact (Finset.mem_filter.mp this).2
    exact ph_two hC hxH hz (Ne.symm hzz) this hbz
  · have hxy : x ≠ y := fun h => hne (h ▸ rfl)
    obtain ⟨-, hx⟩ := rep_inr hs
    obtain ⟨-, hy⟩ := rep_inr hs'
    refine ⟨fun h => hxy (by rw [h] at hx; rw [hx] at hy; simpa using hy), ?_⟩
    have ax : G.Adj (rep G c f H (Sum.inr x)) x := by
      have : x ∈ H.filter (G.Adj (rep G c f H (Sum.inr x))) := by rw [hx]; simp
      exact (Finset.mem_filter.mp this).2
    have ay : G.Adj (rep G c f H (Sum.inr y)) y := by
      have : y ∈ H.filter (G.Adj (rep G c f H (Sum.inr y))) := by rw [hy]; simp
      exact (Finset.mem_filter.mp this).2
    exact ph_two hC (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs').1 hxy ax ay

lemma pick (hC : Comp G f H) {U : Finset (V ⊕ V)} (hU : U ⊆ Ty G c f H) (h3 : U.card = 3) :
    (U.image (rep G c f H)).card = 3 ∧ U.image (rep G c f H) ⊆ Aset G c f H ∧
      ∀ y ∈ U.image (rep G c f H), ∀ y' ∈ U.image (rep G c f H), y ≠ y' → PH G f y y' 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, h3]
    intro s hs s' hs' h
    by_contra hne
    exact (rep_pair hC (hU hs) (hU hs') hne).1 h
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact rep_mem (hU hs)
  · intro y hy y' hy' hne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hy'
    exact (rep_pair hC (hU hs) (hU hs') (fun h => hne (h ▸ rfl))).2

lemma NC_sub (hD : Cy G c f) {x : V} (hx : x ∈ H) : NC G c f x ⊆ Aset G c f H := by
  intro y hy
  simp only [NC, Finset.mem_filter, mem_neighborFinset] at hy
  rw [Aset, Finset.mem_filter]
  exact ⟨hy.2, x, hx, hy.1.symm⟩

lemma degH (hD : Cy G c f) (hC : Comp G f H) {x : V} (hx : x ∈ H) :
    G.degree x = (NC G c f x).card + (H.filter (G.Adj x)).card := by
  rw [← card_neighborFinset_eq_degree, NC,
    ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
      (· ∈ (Finset.range c).image f)]
  congr 1
  apply Finset.card_bij (fun y _ => y)
  · intro y hy
    simp only [Finset.mem_filter, mem_neighborFinset] at hy ⊢
    rcases hC.cl x hx y hy.1 with h | ⟨t, rfl⟩
    · exact ⟨h, hy.1⟩
    · exact absurd (hD.mem_cset t) hy.2
  · intro a _ b _ h; exact h
  · intro y hy
    simp only [Finset.mem_filter, mem_neighborFinset] at hy
    refine ⟨y, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_neighborFinset]
    refine ⟨hy.2, fun hm => ?_⟩
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hm
    exact hC.off _ hy.1 t rfl

lemma card_CH (hD : Cy G c f) (hC : Comp G f H) : c + H.card ≤ Fintype.card V := by
  rw [← card_cset hD, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_left]
    intro y hy hyH
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
    exact hC.off _ hyH t rfl

end types

section core

variable [DecidableRel G.Adj]

lemma ph3_of (hC : Comp G f H) {u v y w : V} {X : List V} (hX : HP G H u v X) (h3 : 3 ≤ X.length)
    (hyu : G.Adj y u) (hvw : G.Adj v w) : PH G f y w 3 :=
  ⟨X, hX.offL hC, h3, by intro z hz; rw [hX.2.2.2.1] at hz; cases hz; exact hyu,
    by intro z hz; rw [hX.2.2.2.2] at hz; cases hz; exact hvw⟩

lemma exists_nbr (hC : Comp G f H) (h2 : 2 ≤ H.card) {v : V} (hv : v ∈ H) :
    ∃ w ∈ H, G.Adj v w := by
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < H.card) v
  obtain ⟨X, hnd, hch, hsub, h1, h2⟩ := hC.conn v hv u hu
  match X, hch, hsub, h1, h2 with
  | [a], _, _, h1, h2 => simp at h1 h2; exact absurd (h2.symm.trans h1) huv
  | a :: b :: l, hch, hsub, h1, _ =>
    simp at h1; subst h1
    exact ⟨b, hsub b (by simp), (List.isChain_cons_cons.mp hch).1⟩

lemma Aset_nbr {a x : V} (ha : a ∈ Aset G c f H) (hx : x ∈ H) (hax : G.Adj a x)
    (hs : ∀ y, H.filter (G.Adj a) = {y} → False) : a ∈ Mset G c f H := by
  rcases Aset_dich ha with h | ⟨y, -, hy⟩
  · exact h
  · exact (hs y hy).elim

lemma mem_single {a x y : V} (h : H.filter (G.Adj a) = {y}) (hx : x ∈ H) (hax : G.Adj a x) :
    x = y := by
  have : x ∈ H.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hx, hax⟩
  rw [h] at this; simpa using this

lemma core (hD : Cy G c f) (hC : Comp G f H) {δ : ℕ} (hδ : ∀ x, δ ≤ G.degree x)
    (hn : Fintype.card V + 6 ≤ 4 * δ) (h3 : 3 ≤ H.card)
    (hK : ∀ S : Finset V, S.card ≤ 2 → ∀ X : Finset V, (∀ a ∈ X, a ∉ S) →
      (∀ a ∈ X, ∀ b, G.Adj a b → b ∉ S → b ∈ X) → X.Nonempty → ∀ y, y ∉ S → y ∉ X → False) :
    False := by
  have hcn := card_CH hD hC
  have hgap := gap_bound hD hC
  have hc3 := hD.three
  have hdeg : ∀ x ∈ H, δ ≤ (NC G c f x).card + (H.filter (G.Adj x)).card := by
    intro x hx; rw [← degH hD hC hx]; exact hδ x
  have hNHle : ∀ x ∈ H, (H.filter (G.Adj x)).card + 1 ≤ H.card := by
    intro x hx
    have : H.filter (G.Adj x) ⊆ H.erase x := by
      intro y hy; simp only [Finset.mem_filter] at hy
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.2).symm, hy.1⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hx] at this; omega
  have offA : ∀ y ∈ H, y ∉ Aset G c f H := by
    intro y hy hA
    obtain ⟨⟨t, -, rfl⟩, -⟩ := mem_Aset.mp hA
    exact hC.off _ hy t rfl
  have nbrA : ∀ x ∈ H, ∀ t, G.Adj x (f t) → f t ∈ Aset G c f H := by
    intro x hx t h
    rw [Aset, Finset.mem_filter]; exact ⟨hD.mem_cset t, x, hx, h.symm⟩
  have hTy : (Ty G c f H).card = (Mset G c f H).card + (X1 G c f H).card := by
    simp [Ty, Finset.card_disjSum]
  have hX1H : X1 G c f H ⊆ H := Finset.filter_subset _ _
  
  have holder : ∀ x ∈ H, ∀ a ∈ Aset G c f H, H.filter (G.Adj a) = {x} → x ∈ X1 G c f H := by
    intro x hx a ha h; exact Finset.mem_filter.mpr ⟨hx, a, ha, h⟩
  
  have nonholder : ∀ x ∈ H, x ∉ X1 G c f H → ∀ t, G.Adj x (f t) → f t ∈ Mset G c f H := by
    intro x hx hx1 t h
    exact Aset_nbr (nbrA x hx t h) hx h.symm
      (fun y hy => hx1 (mem_single hy hx h.symm ▸ holder y (by
        have := mem_single hy hx h.symm; rw [← this]; exact hx) _ (nbrA x hx t h) hy))

  have hT3 : 3 ≤ (Ty G c f H).card := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨S, hSd⟩ : ∃ S, S = Mset G c f H ∪ X1 G c f H := ⟨_, rfl⟩
    have hS : S.card ≤ 2 := by
      have := Finset.card_union_le (Mset G c f H) (X1 G c f H); rw [← hSd] at this; omega
    have hX1c : (X1 G c f H).card ≤ 2 := by omega
    have hXne : (H \ X1 G c f H).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hX1H]; omega
    
    obtain ⟨y, hyC, hyA⟩ : ∃ t, f t ∉ Aset G c f H ∧ True := by
      by_cases h0 : f 0 ∈ Aset G c f H
      · refine ⟨1, fun h1 => ?_, trivial⟩
        obtain ⟨-, z, hz, hza⟩ := mem_Aset.mp h1
        exact G1 hD hC (s := 0) (mem_Aset.mp h0).2 z hz (by simpa using hza)
      · exact ⟨0, h0, trivial⟩
    refine hK S hS (H \ X1 G c f H) ?_ ?_ hXne (f y) ?_ ?_
    · intro a ha haS
      rw [Finset.mem_sdiff] at ha
      rw [hSd] at haS
      rcases Finset.mem_union.mp haS with h | h
      · exact offA a ha.1 (mem_Mset.mp h).1
      · exact ha.2 h
    · intro a ha b hab hbS
      rw [Finset.mem_sdiff] at ha
      rcases hC.cl a ha.1 b hab with hb | ⟨t, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hb, fun h => hbS (hSd ▸ Finset.mem_union_right _ h)⟩
      · exfalso
        exact hbS (hSd ▸ Finset.mem_union_left _ (nonholder a ha.1 ha.2 t hab))
    · intro h
      rw [hSd] at h
      rcases Finset.mem_union.mp h with h | h
      · exact hyC (mem_Mset.mp h).1
      · exact hC.off _ (hX1H h) y rfl
    · intro h; exact hC.off _ (Finset.mem_sdiff.mp h).1 y rfl
  
  have adj_single : ∀ a x, H.filter (G.Adj a) = {x} → G.Adj a x := by
    intro a x h
    have : x ∈ H.filter (G.Adj a) := by rw [h]; simp
    exact (Finset.mem_filter.mp this).2
  
  have run : ∀ (U : Finset (V ⊕ V)), U ⊆ Ty G c f H → U.card = 3 → ∀ v ∈ H,
      (∀ t, G.Adj v (f t) → f t ∉ U.image (rep G c f H) →
        ∀ y ∈ U.image (rep G c f H), PH G f y (f t) 3) → False := by
    intro U hU hU3 v hv hc2
    obtain ⟨h1, h2, h3⟩ := pick hC hU hU3
    exact four_ok hD hC hδ hn hv _ h1 h2 h3 hc2
  
  have inS : ∀ (U : Finset (V ⊕ V)) (a : V), Sum.inl a ∈ U → a ∈ U.image (rep G c f H) :=
    fun U a h => Finset.mem_image.mpr ⟨_, h, rfl⟩
  rcases Nat.lt_or_ge 3 (Ty G c f H).card with hT4 | hT3'
  swap
  · 
    
    have hTeq : (Ty G c f H).card = 3 := by omega
    by_cases hex : ∃ v ∈ H, v ∉ X1 G c f H
    · obtain ⟨v, hv, hv1⟩ := hex
      refine run _ subset_rfl hTeq v hv ?_
      intro t ht hS
      exfalso
      have hM := nonholder v hv hv1 t ht
      exact hS (inS _ _ (by simp [Ty, hM]))
    · push_neg at hex
      have hXeq : X1 G c f H = H := Finset.Subset.antisymm hX1H hex
      have hX1c := Finset.card_le_card hX1H
      have hM0 : (Mset G c f H).card = 0 := by rw [hXeq] at hTy; omega
      have hH3 : H.card = 3 := by rw [hXeq] at hTy; omega
      have single : ∀ a ∈ Aset G c f H, ∃ x ∈ H, H.filter (G.Adj a) = {x} := by
        intro a ha
        rcases Aset_dich ha with h | h
        · rw [Finset.card_eq_zero] at hM0; rw [hM0] at h; simp at h
        · exact h
      have hdisj : (H : Set V).PairwiseDisjoint (NC G c f) := by
        intro x hx x' hx' hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha ha'
        have haA := NC_sub hD hx ha
        simp only [NC, Finset.mem_filter, mem_neighborFinset] at ha ha'
        obtain ⟨y, -, hy⟩ := single a haA
        exact hne ((mem_single hy hx ha.1.symm).trans (mem_single hy hx' ha'.1.symm).symm)
      have hsub : H.biUnion (NC G c f) ⊆ Aset G c f H := by
        intro a ha
        obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
        exact NC_sub hD hx hax
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj] at hcard
      have hsum : H.card • (δ - 2) ≤ ∑ x ∈ H, (NC G c f x).card := by
        apply Finset.card_nsmul_le_sum
        intro x hx; have := hdeg x hx; have := hNHle x hx; omega
      rw [smul_eq_mul, hH3] at hsum
      omega

  obtain ⟨x0, hx0⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv, -, hend⟩ := endpoint hC hx0
  obtain ⟨z, hz, hvz⟩ := exists_nbr hC (by omega) hv
  by_cases h2 : 2 ≤ (H.filter (G.Adj v)).card
  · 
    obtain ⟨w, hw, w', hw', hww⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (G.Adj v)).card)
    simp only [Finset.mem_filter] at hw hw'
    have hU0 : 3 ≤ ((Ty G c f H).erase (Sum.inr v)).card := by
      have := Finset.pred_card_le_card_erase (s := Ty G c f H) (a := Sum.inr v); omega
    obtain ⟨U, hUs, hU3⟩ := Finset.exists_subset_card_eq hU0
    refine run U (hUs.trans (Finset.erase_subset _ _)) hU3 v hv ?_
    intro t ht _ y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    have hsT := Finset.mem_of_mem_erase (hUs hs)
    have hsv := Finset.ne_of_mem_erase (hUs hs)
    obtain ⟨u, hu, huv, hyu⟩ : ∃ u ∈ H, u ≠ v ∧ G.Adj (rep G c f H s) u := by
      rcases s with a | x
      · have ha : a ∈ Mset G c f H := by simpa [Ty] using hsT
        obtain ⟨u, hu, hau, huv⟩ := two_nbrs (mem_Mset.mp ha).2 v
        exact ⟨u, hu, huv, hau⟩
      · have hx : x ∈ X1 G c f H := by simpa [Ty] using hsT
        exact ⟨x, hX1H hx, fun h => hsv (h ▸ rfl), adj_single _ _ (rep_inr hx).2⟩
    obtain ⟨X, hX, hX3⟩ := hend u hu huv ⟨w, w', hw.1, hw'.1, hww, hw.2, hw'.2⟩
    exact ph3_of hC hX hX3 hyu ht
  · 
    have hNv : H.filter (G.Adj v) = {z} := by
      have h1 : (H.filter (G.Adj v)).card = 1 := by
        have : 0 < (H.filter (G.Adj v)).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hvz⟩⟩
        omega
      obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp h1
      have : z ∈ H.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hz, hvz⟩
      rw [hz'] at this ⊢; simp at this; rw [this]
    have hzv : z ≠ v := (G.ne_of_adj hvz).symm
    set L := (H.erase v).erase z with hLdef
    have hLH : L ⊆ H := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hLc : L.card + 2 = H.card := by
      rw [hLdef, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzv, hz⟩),
        Finset.card_erase_of_mem hv]
      omega
    have memL : ∀ u, u ∈ L ↔ u ∈ H ∧ u ≠ v ∧ u ≠ z := by
      intro u; rw [hLdef]; simp only [Finset.mem_erase]; tauto
    have Lnadj : ∀ u ∈ L, ¬ G.Adj u v := by
      intro u hu h
      have := mem_single hNv ((memL u).mp hu).1 h.symm
      exact ((memL u).mp hu).2.2 this
    have Lpath : ∀ u ∈ L, ∃ X, HP G H u v X ∧ 3 ≤ X.length := by
      intro u hu
      obtain ⟨X, hX⟩ := hC.conn u ((memL u).mp hu).1 v hv
      exact ⟨X, hX, hX.three_le (Lnadj u hu) ((memL u).mp hu).2.1⟩
    set ML := (Mset G c f H).filter (fun a => ∃ u ∈ L, G.Adj a u) with hML
    set XL := (X1 G c f H).filter (· ∈ L) with hXL
    have hTyL : ML.disjSum XL ⊆ Ty G c f H := by
      intro s hs
      rcases s with a | x
      · simp only [Finset.inl_mem_disjSum, hML, Finset.mem_filter] at hs
        simp [Ty, hs.1]
      · simp only [Finset.inr_mem_disjSum, hXL, Finset.mem_filter] at hs
        simp [Ty, hs.1]
    by_cases hA : 3 ≤ (ML.disjSum XL).card
    · 
      obtain ⟨U, hUs, hU3⟩ := Finset.exists_subset_card_eq hA
      refine run U (hUs.trans hTyL) hU3 v hv ?_
      intro t ht _ y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨u, hu, hyu⟩ : ∃ u ∈ L, G.Adj (rep G c f H s) u := by
        have := hUs hs
        rcases s with a | x
        · simp only [Finset.inl_mem_disjSum, hML, Finset.mem_filter] at this
          exact this.2
        · simp only [Finset.inr_mem_disjSum, hXL, Finset.mem_filter] at this
          exact ⟨x, this.2, adj_single _ _ (rep_inr this.1).2⟩
      obtain ⟨X, hX, hX3⟩ := Lpath u hu
      exact ph3_of hC hX hX3 hyu ht
    push_neg at hA
    have hTyLc : (ML.disjSum XL).card = ML.card + XL.card := Finset.card_disjSum _ _
    by_cases hB : ∃ y ∈ L, y ∉ X1 G c f H
    · 
      obtain ⟨y, hyL, hy1⟩ := hB
      have hyH := hLH hyL
      have hW : ML.disjSum ∅ ⊆ Ty G c f H := by
        intro s hs; apply hTyL
        rcases s with a | x
        · simpa using hs
        · simp at hs
      obtain ⟨U, hWU, hUT, hU3⟩ := Finset.exists_subsuperset_card_eq (n := 3) hW
        (by rw [Finset.card_disjSum, Finset.card_empty]; omega) (by omega)
      refine run U hUT hU3 y hyH ?_
      intro t ht hS
      exfalso
      have hM := nonholder y hyH hy1 t ht
      have : Sum.inl (f t) ∈ U := hWU (by
        simp only [Finset.inl_mem_disjSum, hML, Finset.mem_filter]
        exact ⟨hM, y, hyL, ht.symm⟩)
      exact hS (inS _ _ this)
    · 
      push_neg at hB
      have hXLeq : XL = L := by
        ext u; simp only [hXL, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hB u h, h⟩⟩
      have hcount : ML.card + XL.card ≤ 2 := by omega
      rw [hXLeq] at hcount
      have hLpos : 1 ≤ L.card := by omega
      
      have Lsingle : ∀ u ∈ L, ∀ a ∈ NC G c f u, a ∉ Mset G c f H →
          H.filter (G.Adj a) = {u} := by
        intro u hu a ha haM
        have hua : G.Adj u a := by simp only [NC, Finset.mem_filter, mem_neighborFinset] at ha; exact ha.1
        rcases Aset_dich (NC_sub hD (hLH hu) ha) with h | ⟨x, -, hx⟩
        · exact absurd h haM
        · rw [hx, mem_single hx (hLH hu) hua.symm]
      have NCadj : ∀ x a, a ∈ NC G c f x → G.Adj a x := by
        intro x a ha; simp only [NC, Finset.mem_filter, mem_neighborFinset] at ha; exact ha.1.symm
      have Ltouch : ∀ u ∈ L, ∀ a ∈ NC G c f u, a ∈ Mset G c f H → a ∈ ML := by
        intro u hu a ha haM
        simp only [hML, Finset.mem_filter]; exact ⟨haM, u, hu, NCadj u a ha⟩
      rcases Nat.lt_or_ge L.card 2 with hL1 | hL2
      · 
        obtain ⟨y, hLy⟩ := Finset.card_eq_one.mp (by omega : L.card = 1)
        have hyL : y ∈ L := by rw [hLy]; simp
        obtain ⟨hyH, hyv, hyz⟩ := (memL y).mp hyL
        have hH3 : H.card = 3 := by omega
        have hMLc : ML.card ≤ 1 := by omega
        
        have hNy : (H.filter (G.Adj y)).card ≤ 1 := by
          have : H.filter (G.Adj y) ⊆ (H.erase y).erase v := by
            intro u hu; simp only [Finset.mem_filter] at hu
            refine Finset.mem_erase.mpr ⟨fun h => Lnadj y hyL (h ▸ hu.2), ?_⟩
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
          have := Finset.card_le_card this
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyv.symm, hv⟩),
            Finset.card_erase_of_mem hyH] at this
          omega
        have dy := hdeg y hyH
        have dv := hdeg v hv
        have dz := hdeg z hz
        have nz := hNHle z hz
        rw [hNv] at dv; simp at dv
        set Ay := (NC G c f y).filter (· ∉ Mset G c f H) with hAy
        have hAyc : (NC G c f y).card ≤ Ay.card + ML.card := by
          rw [← Finset.card_filter_add_card_filter_not (s := NC G c f y) (· ∈ Mset G c f H)]
          have : (NC G c f y).filter (· ∈ Mset G c f H) ⊆ ML :=
            fun a ha => Ltouch y hyL a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          have := Finset.card_le_card this
          have e : ((NC G c f y).filter (fun a => ¬ a ∈ Mset G c f H)).card = Ay.card := by
            simp [hAy]
          omega
        have hAyA : Ay ⊆ Aset G c f H :=
          fun a ha => NC_sub hD hyH (Finset.mem_filter.mp ha).1
        set B := Aset G c f H \ Ay with hBdef
        have hBc : B.card + Ay.card = (Aset G c f H).card := by
          rw [hBdef, Finset.card_sdiff_of_subset hAyA]
          have := Finset.card_le_card hAyA; omega
        have notAy : ∀ x ∈ H, x ≠ y → ∀ a ∈ NC G c f x, a ∈ B := by
          intro x hx hxy a ha
          refine Finset.mem_sdiff.mpr ⟨NC_sub hD hx ha, fun haY => ?_⟩
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp haY
          have := Lsingle y hyL a ha1 ha2
          exact hxy (mem_single this hx (NCadj x a ha))
        have hMB : Mset G c f H ⊆ B := by
          intro a ha
          exact Finset.mem_sdiff.mpr ⟨(mem_Mset.mp ha).1, fun h => (Finset.mem_filter.mp h).2 ha⟩
        have hvz' : NC G c f v ∩ NC G c f z ⊆ Mset G c f H := by
          intro a ha
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
          refine mem_Mset.mpr ⟨NC_sub hD hv h1, ?_⟩
          apply Finset.one_lt_card.mpr
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, NCadj v a h1⟩, z,
            Finset.mem_filter.mpr ⟨hz, NCadj z a h2⟩, hzv.symm⟩
        have hvzB : NC G c f v ∪ NC G c f z ⊆ B := by
          intro a ha
          rcases Finset.mem_union.mp ha with h | h
          · exact notAy v hv hyv.symm a h
          · exact notAy z hz hyz.symm a h
        have hu := Finset.card_union_add_card_inter (NC G c f v) (NC G c f z)
        have c1 := Finset.card_le_card hvzB
        have c2 := Finset.card_le_card hvz'
        have c3 := Finset.card_le_card hMB
        omega
      · 
        have hML0 : ML.card = 0 := by omega
        have hL2' : L.card = 2 := by omega
        obtain ⟨y1, y2, hy12, hLy⟩ := Finset.card_eq_two.mp hL2'
        have hy1L : y1 ∈ L := by rw [hLy]; simp
        have hy2L : y2 ∈ L := by rw [hLy]; simp
        have hH4 : H.card = 4 := by omega
        have noM : ∀ u ∈ L, ∀ a ∈ NC G c f u, a ∉ Mset G c f H := by
          intro u hu a ha haM
          have := Ltouch u hu a ha haM
          rw [Finset.card_eq_zero] at hML0; rw [hML0] at this; simp at this
        have priv : ∀ u ∈ L, ∀ a ∈ NC G c f u, ∀ x ∈ H, G.Adj a x → x = u := by
          intro u hu a ha x hx hax
          exact mem_single (Lsingle u hu a ha (noM u hu a ha)) hx hax
        have hNyi : ∀ u ∈ L, (H.filter (G.Adj u)).card ≤ 2 := by
          intro u hu
          obtain ⟨huH, huv, -⟩ := (memL u).mp hu
          have : H.filter (G.Adj u) ⊆ (H.erase u).erase v := by
            intro w hw; simp only [Finset.mem_filter] at hw
            refine Finset.mem_erase.mpr ⟨fun h => Lnadj u hu (h ▸ hw.2), ?_⟩
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
          have := Finset.card_le_card this
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
            Finset.card_erase_of_mem huH] at this
          omega
        have d1 := hdeg y1 (hLH hy1L)
        have d2 := hdeg y2 (hLH hy2L)
        have dv := hdeg v hv
        have n1 := hNyi y1 hy1L
        have n2 := hNyi y2 hy2L
        rw [hNv] at dv; simp at dv
        have e1 : Disjoint (NC G c f y1) (NC G c f y2) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          exact hy12 ((priv y1 hy1L a h1 y2 (hLH hy2L) (NCadj y2 a h2)).symm)
        have e2 : Disjoint (NC G c f y1 ∪ NC G c f y2) (NC G c f v) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rcases Finset.mem_union.mp h1 with h | h
          · exact ((memL y1).mp hy1L).2.1 (priv y1 hy1L a h v hv (NCadj v a h2)).symm
          · exact ((memL y2).mp hy2L).2.1 (priv y2 hy2L a h v hv (NCadj v a h2)).symm
        have hsub : NC G c f y1 ∪ NC G c f y2 ∪ NC G c f v ⊆ Aset G c f H := by
          intro a ha
          simp only [Finset.mem_union] at ha
          rcases ha with (h | h) | h
          · exact NC_sub hD (hLH hy1L) h
          · exact NC_sub hD (hLH hy2L) h
          · exact NC_sub hD hv h
        have := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint e2, Finset.card_union_of_disjoint e1] at this
        omega

end core

section glue

variable [DecidableRel G.Adj]

open OMA.BondyContext in
theorem main3 (hG : IsKConnected G 3)
    (hd : ((Fintype.card V : ℝ) + 6) / 4 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v)
    (hP : P.IsPath) : P.support.length + 1 ≤ 3 := by
  by_contra hlt
  push_neg at hlt
  have hD := cy_of C hC hlong
  have hsupp := mem_support_cyc C hC
  have mem_s : ∀ y, y ∈ offWalk C ↔ y ∉ C.support := fun y => Iff.rfl
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = Finset.univ.filter
      (fun y => ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩) := ⟨_, rfl⟩
  have memH : ∀ y, y ∈ H ↔ ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩ := by
    intro y; simp [hH]
  have hComp : Comp G (cyc C) H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hxs, -⟩ := (memH x).mp hx
      exact (mem_s x).mp hxs ((hsupp x).mpr ⟨t, ht⟩)
    · intro x hx y hxy
      obtain ⟨hxs, hr⟩ := (memH x).mp hx
      by_cases hy : y ∈ C.support
      · exact Or.inr ((hsupp y).mp hy)
      · left
        have hys : y ∈ offWalk C := (mem_s y).mpr hy
        exact (memH y).mpr ⟨hys, hr.trans (Adj.reachable (G := G.induce (offWalk C))
          (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) hxy)⟩
    · intro x hx y hy
      obtain ⟨hxs, hrx⟩ := (memH x).mp hx
      obtain ⟨hys, hry⟩ := (memH y).mp hy
      obtain ⟨w⟩ := hrx.symm.trans hry
      obtain ⟨p, hp⟩ := w.toPath
      refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
      · exact hp.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map Subtype.val).mpr p.isChain_adj_support
      · intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact (memH z').mpr ⟨z'.2, hrx.trans (reach_mem p hz')⟩
      · rw [← Walk.cons_tail_support, List.map_cons, List.head?_cons]
      · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
          Walk.getLast_support]; rfl
  have h3 : 3 ≤ H.card := by
    have hnd := hP.support_nodup.map Subtype.val_injective
    have hsub : (P.support.map Subtype.val).toFinset ⊆ H := by
      intro z hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      exact (memH z').mpr ⟨z'.2, reach_mem P hz'⟩
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
    omega
  have hKs : ∀ S : Finset V, S.card ≤ 2 → ∀ X : Finset V, (∀ a ∈ X, a ∉ S) →
      (∀ a ∈ X, ∀ b, G.Adj a b → b ∉ S → b ∈ X) → X.Nonempty → ∀ y, y ∉ S → y ∉ X → False := by
    intro S hS X hXS hXcl hXne y hyS hyX
    obtain ⟨x, hx⟩ := hXne
    have hconn := hG.2 S (by omega)
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
    have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
        p.1 ∈ X → q.1 ∈ X := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p0 p1 q h w ih =>
        intro hp
        exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
    exact hyX (key _ _ w hx)
  have hn : Fintype.card V + 6 ≤ 4 * G.minDegree := by
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hd
    have h' : ((Fintype.card V + 6 : ℕ) : ℝ) ≤ ((4 * G.minDegree : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  exact core hD hComp (fun x => G.minDegree_le_degree x) hn h3 hKs

end glue

end OMA.Bondy3

theorem OMA.BondySmall.three : OMA.BondyCase3 := by
  intro V _ _ G _ hG hd a C hC hlong u v P hP
  exact OMA.Bondy3.main3 hG hd C hC hlong u v P hP

end
