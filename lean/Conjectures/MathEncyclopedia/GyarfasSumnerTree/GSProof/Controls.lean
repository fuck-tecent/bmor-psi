import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Clean

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace Records
open SimpleGraph Positions
open scoped Classical
noncomputable section

variable {g : Graph} {r d h σ K n b H a D c : ℕ} {p : Blocks g r}
  {U Y : Set g.V} {C : Finset g.V} {A : Type} {i : Fin r}
  {J : p.B → Finset A} {L : g.V → Finset A}

def touchedAt (p : Blocks g r) (i : Fin r) (S : Finset g.V) :=
  {b | ∃ z ∈ S, b ∈ p.slice i z}

def reached (p : Blocks g r) (i : Fin r) (Y : Set g.V) (M : Set p.B) :=
  {y | y ∈ Y ∧ ∃ u ∈ M, u ∈ p.slice i y}

 

structure Marks (p : Blocks g r) (H a : ℕ) where
  A : Type
  J : p.B → Finset A
  names : ∀ u, (J u).Nonempty
  width : ∀ u, (J u).card ≤ a
  tr : ∀ z, p.κ {u | z ∈ J u} p.X ≤ a
  drain : ∀ (i : Fin r) (S : Finset g.V), ↑S ⊆ p.X →
    (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
    ∀ Y ⊆ p.X, (∀ y ∈ Y, y ∉ S ∧ ∀ z ∈ S, ¬ g.G.Adj y z) →
    ∀ M : Set p.B, (∀ z ∈ S, ∃ B, Eligible J (M ∩ p.slice i z) B ∧ B.card = H) →
    p.κ (touchedAt p i S) (Y \ reached p i Y M) ≤ a

def served (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (L : g.V → Finset A) (R : Finset p.B) :=
  C.filter fun z => ∃ u ∈ R, u ∈ p.slice i z ∧ Disjoint (J u) (L z)

def Maximises (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (L : g.V → Finset A) (D : ℕ) (R : Finset p.B) :=
  ∀ M, (served p C J i L M).card + D*R.card ≤ (served p C J i L R).card + D*M.card

theorem maximise (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (L : g.V → Finset A) (D : ℕ) :
    ∃ R, Maximises p C J i L D R := by
  let := p.fin
  let := Fintype.ofFinite p.B
  let N := Fintype.card p.B
  let f := fun R : Finset p.B => (served p C J i L R).card + D*(N - R.card)
  obtain ⟨R,_,mx⟩ := Finset.univ.exists_max_image f (Finset.univ_nonempty)
  refine ⟨R,?_⟩
  intro M
  have h := mx M (Finset.mem_univ _)
  dsimp only [f] at h
  have l (V : Finset p.B) : D*(N - V.card) + D*V.card = D*N := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (Finset.card_le_univ _)]
  have := l R
  have := l M
  omega

theorem addition {R : Finset p.B} (mx : Maximises p C J i L D R) (u : p.B) :
    (C.filter fun z => z ∉ served p C J i L R ∧ u ∈ p.slice i z ∧
      Disjoint (J u) (L z)).card ≤ D := by
  let B := C.filter fun z => z ∉ served p C J i L R ∧ u ∈ p.slice i z ∧ Disjoint (J u) (L z)
  have dis : Disjoint (served p C J i L R) B :=
    Finset.disjoint_left.mpr fun _ hs hb => (Finset.mem_filter.mp hb).2.1 hs
  have inc : served p C J i L R ∪ B ⊆ served p C J i L (insert u R) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hs|hb
    · obtain ⟨hc,v,hv,e⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hc,v,Finset.mem_insert_of_mem hv,e⟩
    · obtain ⟨hc,_,e⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hc,u,Finset.mem_insert_self _ _,e⟩
  have le := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis] at le
  have up := Nat.mul_le_mul_left D (Finset.card_insert_le u R)
  rw [Nat.mul_succ] at up
  have := mx (insert u R)
  change B.card ≤ _
  omega

 

theorem deletion {R : Finset p.B} (mx : Maximises p C J i L D R) (u : p.B) (hu : u ∈ R) :
    D ≤ (served p C J i L R \ served p C J i L (R.erase u)).card := by
  have low := mx (R.erase u)
  have eq : D*R.card = D*(R.erase u).card + D := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Finset.card_erase_add_one hu]
  have le := Finset.le_card_sdiff (served p C J i L (R.erase u)) (served p C J i L R)
  omega

def Hold (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (Y : Set g.V) (H a D c : ℕ) :=
  ∀ L : g.V → Finset A, (∀ z, (L z).card ≤ H*a) →
    ∀ R, Maximises p C J i L D R → χ g.G (reached p i Y ↑R) ≤ c

structure Stack (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (Y : Set g.V) (a D c t : ℕ) where
  M : Set p.B
  S : Finset g.V
  L : g.V → Finset A
  sub : S ⊆ C
  cost : χ g.G (reached p i Y M) ≤ t*c
  width : ∀ z, (L z).card ≤ t*a
  matchings : ∀ z ∈ S, ∃ B, Eligible J (M ∩ p.slice i z) B ∧ B.card = t ∧
    ∀ u ∈ B, J u ⊆ L z
  missed : ∀ u, (C.filter fun z => z ∉ S ∧ u ∈ p.slice i z ∧
    Disjoint (J u) (L z)).card ≤ t*D

theorem buildStack (names : ∀ u, (J u).Nonempty) (width : ∀ u, (J u).card ≤ a)
    (small : Hold p C J i Y H a D c) (t : ℕ) (ht : t ≤ H) :
    Nonempty (Stack p C J i Y a D c t) := by
  induction t with
  | zero =>
    exact ⟨⟨∅,C,fun _ => ∅,Finset.Subset.refl _,by simp [reached,chi_zero],
      by simp,fun _ _ => ⟨∅,by simp [Eligible,Separated],rfl,by simp⟩,by simp; grind⟩⟩
  | succ t ih =>
    obtain ⟨q⟩ := ih (by omega)
    obtain ⟨R,mx⟩ := maximise p C J i q.L D
    let T := served p C J i q.L R
    have chooseRow (z : g.V) : ∃ P : Finset A, P.card ≤ a ∧
        (z ∈ T → ∃ u ∈ R, u ∈ p.slice i z ∧ Disjoint (J u) (q.L z) ∧ P = J u) := by
      by_cases hz : z ∈ T
      · obtain ⟨_,u,hu,he,dis⟩ := Finset.mem_filter.mp hz
        exact ⟨J u,width u,fun _ => ⟨u,hu,he,dis,rfl⟩⟩
      · exact ⟨∅,by simp,fun h => (hz h).elim⟩
    choose P wp pick using chooseRow
    refine ⟨⟨q.M ∪ ↑R,q.S ∩ T,fun z => q.L z ∪ P z,Finset.Subset.trans
      Finset.inter_subset_left q.sub,?_,?_,?_,?_⟩⟩
    · have lt := small q.L (fun z => (q.width z).trans (Nat.mul_le_mul_right _ (by omega))) R mx
      rw [Nat.succ_mul]
      refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add q.cost lt))
      rintro y ⟨hy,u,hu,e⟩
      exact hu.imp (fun h => ⟨hy,u,h,e⟩) (fun h => ⟨hy,u,h,e⟩)
    · intro z
      rw [Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (q.width z) (wp z))
    · intro z hz
      obtain ⟨hs,hT⟩ := Finset.mem_inter.mp hz
      obtain ⟨B,good,sz,sub⟩ := q.matchings z hs
      obtain ⟨u,hu,he,dis,eq⟩ := pick z hT
      have no : u ∉ B := by
        intro h
        obtain ⟨x,hx⟩ := names u
        exact Finset.disjoint_left.mp dis hx (sub u h hx)
      refine ⟨insert u B,⟨?_,?_⟩,by rw [Finset.card_insert_of_notMem no,sz],?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact ⟨Or.inr hu,he⟩
        · exact ⟨Or.inl (good.1 hv).1,(good.1 hv).2⟩
      · intro v hv v' hv' ne
        rcases Finset.mem_insert.mp hv with rfl|hvB
        · exact dis.mono_right (sub _ ((Finset.mem_insert.mp hv').resolve_left ne.symm))
        rcases Finset.mem_insert.mp hv' with rfl|hv'
        · exact (dis.mono_right (sub _ hvB)).symm
        · exact good.2 v hvB v' hv' ne
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · rw [eq]
          exact Finset.subset_union_right
        · exact (sub _ hv).trans Finset.subset_union_left
    · intro u
      rw [Nat.succ_mul]
      refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (q.missed u) (addition mx u)))
      intro z hz
      obtain ⟨hc,no,he,dis⟩ := Finset.mem_filter.mp hz
      have dis' := dis.mono_right Finset.subset_union_left
      by_cases hs : z ∈ q.S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hc,fun h => no (Finset.mem_inter.mpr ⟨hs,h⟩),he,dis'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc,hs,he,dis'⟩)

theorem kappaSum {I : Type} (p : Blocks g r) (M : I → Set p.B) (Y : Set g.V)
    (D : Finset I) (b : ℕ) (low : ∀ i ∈ D, p.κ (M i) Y ≤ b) :
    p.κ {u | ∃ i ∈ D, u ∈ M i} Y ≤ D.card*b := by
  induction D using Finset.induction_on with
  | empty => exact (p.kappa_rows _ _).trans (by simp [chi_zero])
  | @insert i D hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      ((p.kappa_subadd _ _ _).trans (Nat.add_le_add
        (ih fun j hj => low _ (Finset.mem_insert_of_mem hj)) (low i (Finset.mem_insert_self _ _))))
    rintro u ⟨j,hj,e⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inr e
    · exact Or.inl ⟨j,hj,e⟩

def outsideRows (g : Graph) (h : ℕ) (U : Set g.V) (C : Finset g.V) :=
  survivors g h U C \ ↑C

theorem drainStack (m : Marks p H a)
    (sub : U ⊆ p.X) (adm : Admissible p (h+2) n K U C)
    (q : Stack p C m.J i (outsideRows g (h+2) U C) a D c H) :
    p.κ (touchedAt p i q.S) (survivors g (h+2) U C) ≤ a + H*c + 1 := by
  let Y := outsideRows g (h+2) U C
  have low : p.κ (touchedAt p i q.S) (Y \ reached p i Y q.M) ≤ a := by
    refine m.drain i q.S (fun z hz => sub (adm.sub (q.sub hz))) ?_ Y
      (fun _ h => sub h.1.1) ?_ q.M ?_
    · exact fun _ hx _ hy => adm.ind (by omega) _ (q.sub hx) _ (q.sub hy)
    · exact fun _ hy => ⟨fun h => hy.2 (q.sub h),
        fun z hz e => hy.1.2 ⟨by omega,z,q.sub hz,e⟩⟩
    · intro z hz
      obtain ⟨B,hB,eq,_⟩ := q.matchings z hz
      exact ⟨B,hB,eq⟩
  have cost : p.κ (touchedAt p i q.S) (reached p i Y q.M) ≤ H*c :=
    (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans q.cost)
  have ind : χ g.G ↑C ≤ 1 := by
    apply (chi_le _ _ _).mpr
    exact ⟨fun _ => 0,by simp,fun x hx y hy e => (adm.ind (by omega) _ hx _ hy e).elim⟩
  have one : p.κ (touchedAt p i q.S) ↑C ≤ 1 :=
    (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans ind)
  refine (p.kappa_mono (Set.Subset.refl _) ?_).trans
    ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add low cost)) one))
  intro y hy
  by_cases hc : y ∈ C
  · exact Or.inr hc
  exact Or.inl ((em (y ∈ reached p i Y q.M)).symm.imp_left fun h => ⟨⟨hy,hc⟩,h⟩)

def listBound (r H a D : ℕ) := a + r*(H*a) + r*(H*D)

theorem makeControls (m : Marks p H a)
    (sub : U ⊆ p.X) (adm : Admissible p (h+2) n K U C)
    (small : ∀ i, Hold p C m.J i (outsideRows g (h+2) U C) H a D c)
    (enough : listBound r H a D ≤ b) :
    Nonempty (Controls p C (survivors g (h+2) U C) b (r*(a + H*c + 1))) := by
  let q := fun i => Classical.choice (buildStack m.names m.width (small i) H le_rfl)
  let M := fun i => touchedAt p i (q i).S
  let B₀ := {u | ∃ i ∈ (Finset.univ : Finset (Fin r)), u ∈ M i}
  let L := fun z => Finset.univ.biUnion fun i => (q i).L z
  unfold listBound at enough
  refine ⟨⟨m.A,m.J,L,fun u => (m.width u).trans (by omega),?_,
    fun z => (m.tr z).trans (by omega),B₀,?_,?_⟩⟩
  · intro z
    refine (Finset.card_biUnion_le_card_mul Finset.univ (fun i => (q i).L z) (H*a)
      (fun i _ => (q i).width z)).trans ?_
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  · have low := kappaSum p M _ Finset.univ _ (fun i _ => drainStack m sub adm (q i))
    simpa only [Finset.card_univ,Fintype.card_fin] using low
  · intro u hu
    let X := fun i => C.filter fun z => z ∉ (q i).S ∧ u ∈ p.slice i z ∧
      Disjoint (m.J u) ((q i).L z)
    have low := Finset.card_biUnion_le_card_mul Finset.univ X _ (fun i _ => (q i).missed u)
    rw [Finset.card_univ,Fintype.card_fin] at low
    refine (Finset.card_le_card ?_).trans (low.trans (by omega))
    intro z hz
    obtain ⟨hc,⟨i,e⟩,dis⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨hc,fun h => hu ⟨i,Finset.mem_univ _,z,h,e⟩,e,dis.mono_right
        (Finset.subset_biUnion_of_mem (fun i => (q i).L z) (Finset.mem_univ i))⟩⟩

 

structure Witnesses (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (R : Finset p.B) (D v : ℕ) where
  pool : p.B → Finset g.V
  sub : ∀ u ∈ R, pool u ⊆ C
  size : ∀ u ∈ R, (pool u).card = D
  sep : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → Disjoint (pool u) (pool u')
  contact : ∀ u ∈ R, ∀ z ∈ pool u, u ∈ p.slice i z
  T : p.B → Finset A
  width : ∀ u ∈ R, (T u).card ≤ D*v
  safe : ∀ u ∈ R, Disjoint (J u) (T u)
  meet : ∀ u ∈ R, ∀ v ∈ R, u ≠ v →
    v ∈ touchedAt p i (pool u) → ¬ Disjoint (J v) (T u)

theorem witnessPools {R : Finset p.B} {v : ℕ}
    (mx : Maximises p C J i L D R) (wl : ∀ z, (L z).card ≤ v) :
    Nonempty (Witnesses p C J i R D v) := by
  have aux : ∀ u, ∃ P : Finset g.V, u ∈ R →
      P.card = D ∧ ∀ z ∈ P, z ∈ C ∧ u ∈ p.slice i z ∧ Disjoint (J u) (L z) ∧
        ∀ v ∈ R, u ≠ v → v ∈ p.slice i z → ¬ Disjoint (J v) (L z) := by
    intro u
    by_cases hu : u ∈ R
    · obtain ⟨P,hP,sz⟩ := Finset.exists_subset_card_eq (deletion mx u hu)
      refine ⟨P,fun _ => ⟨sz,?_⟩⟩
      intro z hz
      obtain ⟨hs,no⟩ := Finset.mem_sdiff.mp (hP hz)
      obtain ⟨hc,v,hv,e,dis⟩ := Finset.mem_filter.mp hs
      have only (w) (hw : w ∈ R) (ne : u ≠ w) (edge : w ∈ p.slice i z)
          (ok : Disjoint (J w) (L z)) : False :=
        no (Finset.mem_filter.mpr ⟨hc,w,Finset.mem_erase.mpr ⟨ne.symm,hw⟩,edge,ok⟩)
      have eq : u = v := Classical.byContradiction fun h => only _ hv h e dis
      subst v
      exact ⟨hc,e,dis,only⟩
    · exact ⟨∅,fun h => (hu h).elim⟩
  choose P hp using aux
  refine ⟨⟨P,fun u hu _ hz => ((hp u hu).2 _ hz).1,fun u hu => (hp u hu).1,
    ?_,fun u hu _ hz => ((hp u hu).2 _ hz).2.1,fun u => (P u).biUnion L,?_,?_,?_⟩⟩
  · intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_,e,dis,_⟩ := (hp v hv).2 z hz'
    exact ((hp u hu).2 z hz).2.2.2 v hv ne e dis
  · intro u hu
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => wl z)).trans
      (by rw [(hp u hu).1])
  · intro u hu
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨z,hz,hx'⟩ := Finset.mem_biUnion.mp hx'
    exact Finset.disjoint_left.mp ((hp u hu).2 _ hz).2.2.1 hx hx'
  · rintro u hu v hv ne ⟨z,hz,e⟩ dis
    exact ((hp u hu).2 _ hz).2.2.2 v hv ne e
      (dis.mono_right (Finset.subset_biUnion_of_mem L hz))

variable {F : Graph → Prop} {w : ℕ → ℕ} {k : ℕ} {β : ℕ → ℕ}
    {Z : Type} {T : SimpleGraph Z}

 

def PoolsBound (F : Graph → Prop) : Prop :=
  ∀ h d, 2 ≤ d → ∀ r, 0 < r → ∀ σ K w, ∀ s : FailedC F d (h+2) r σ K w,
    Vertex F h → Cover F h → ∀ n, places d (h+1) ≤ n → ∀ a H, ∃ D c,
    ∀ j, ∀ U ⊆ (s.p j).X, ∀ C, Admissible (s.p j) (h+2) n K U C →
    ∀ (A : Type) (J : (s.p j).B → Finset A), (∀ u, (J u).card ≤ a) →
    ∀ (i : Fin r) (R : Finset (s.p j).B), Nonempty (Witnesses (s.p j) C J i R D (H*a)) →
    χ (s.g j).G (reached (s.p j) i (outsideRows (s.g j) (h+2) U C) ↑R) ≤ c

 
def MarkedSequence (F : Graph → Prop) : Prop :=
  ∀ h d, 2 ≤ d → ∀ r, 0 < r → ∀ σ K w, FailedC F d (h+2) r σ K w →
    ∃ H a, ∃ s : FailedC F d (h+2) r σ K w, ∀ i, Nonempty (Marks (s.p i) H a)

theorem Admissible.relax {K' : ℕ} (adm : Admissible p h n K' U C) (le : K ≤ K') :
    Admissible p h n K U C := by
  refine ⟨adm.sub,adm.ind,?_⟩
  intro A sub size
  refine (Finset.card_le_card ?_).trans (adm.test A sub size)
  intro z hz
  obtain ⟨hc,lo⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hc,lo.trans le⟩

 

def Initial (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n : ℕ) :=
  ∃ e B E, (∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ j < (s.p i).κ W U ∧
    Clean (s.p i) h n K U e) ∧
    ∀ K' ≥ K, Production s L t n K' B E (fun i U => Clean (s.p i) h n K U e)

theorem initial (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.RecordSystem T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (pools : PoolsBound F)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 ≤ d) (hr : 0 < r)
    (ver : Vertex F h) (cov : Cover F (h+1)) (cov' : Cover F h)
    (hn : places d (h+1) ≤ n) (marks : ∀ i, Nonempty (Marks (s.p i) H a))
    {L : Finset (Fin r)} {t : ℕ} (good : GoodSet s L t) (rep : Lemma10 s L t) :
    Initial s L t n := by
  let P := fun j W U => TwoLists (s.p j) W U (lost (s.p j) L) t
  obtain ⟨e,large⟩ := claim12 norm lemma6 s hd hr cov hn P
    (fun _ _ _ ls _ sv => Positions.restrictLists ls (Set.Subset.refl _) sv) good.rich
  obtain ⟨D,c,low⟩ := pools h d hd r hr σ K w s ver cov' n hn a H
  let b := e + listBound r H a D
  let E := r * (a + H*c + 1)
  refine ⟨e,1+σ+b+b,E,large,?_⟩
  intro K' le v
  obtain ⟨N,prod⟩ := highProduction rep good.escape n K' b E v
  refine ⟨N,?_⟩
  intro j W U sub ls clean gt
  apply prod j W U sub ls _ gt
  constructor
  · intro Z hZ C adm
    exact (clean Z hZ C (adm.relax le)).trans (Nat.le_add_right _ _)
  · intro Z hZ C adm
    obtain ⟨m⟩ := marks j
    refine makeControls (D := D) (c := c) m (hZ.trans sub) adm ?_ (Nat.le_add_left _ _)
    intro i Lz wl R mx
    exact low j Z (hZ.trans sub) C (adm.relax le) m.A m.J m.width i R (witnessPools mx wl)

 

structure AfterInitial (F : Graph → Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      Rich s Finset.univ 0 → GoodEscape s Finset.univ 0 →
      (∀ n, (k+d).choose k ≤ n → ∀ K' ≥ K,
        Production s Finset.univ 0 n K' (1+σ+r*((k+d).choose k*n)) 0 (fun _ _ => True)) →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∀ L t, GoodSet s L t →
      (∀ n, places d (h+1) ≤ n → Initial s L t n) →
      ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b)

theorem stopMarked (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.RecordSystem T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (lists : ∀ a, BipartiteLists T a) (pools : PoolsBound F) (later : AfterInitial F k)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 ≤ d) (hr : 0 < r)
    (ver : Vertex F (h+2)) (ver' : Vertex F h) (cov : Cover F (h+1)) (cov' : Cover F h)
    (marks : ∀ i, Nonempty (Marks (s.p i) H a)) : False := by
  have bd := boundedDescriptions s norm.hereditary ver hd hr
  obtain ⟨L,t,good⟩ := chooseGood s bd
  have rep := lemma10 s norm lemma6 (boundedSlots s norm lists bd L t)
  obtain ⟨M,req⟩ := later.high h d hd r hr σ K w s (s.escape norm.hereditary ver hd hr)
    ver ver' cov cov' L t good
    (fun n hn => initial norm lemma6 pools s hd hr ver' cov cov' hn marks good rep)
  obtain ⟨n,ready⟩ := commonPools hd cov' σ M
  obtain ⟨v,rest⟩ := req n
  obtain ⟨b,hb⟩ := good.bound v n
  obtain ⟨pending⟩ := rest b
  obtain ⟨a⟩ := prepareHigh hd hb pending
  let := (s.p a.j).fin
  obtain ⟨W',hw,Y,hy,z,D,hD,flat,⟨top⟩⟩ := ready _ (s.member a.j) r _ w
    (s.reg a.j) a.U a.sub a.W a.J _ _ _ a.label hr a.rounds a.large a.good
  obtain ⟨u,m,R,_,_,kind,⟨template⟩,del⟩ := a.assemble W' hw Y hy z D hD flat top
  exact s.fails a.j (R.higher template kind del)

theorem roundsOfInitial (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.RecordSystem T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (lists : ∀ a, BipartiteLists T a) (marked : MarkedSequence F)
    (pools : PoolsBound F) (later : AfterInitial F k) : ExtractRounds F k := by
  apply roundsOfProduction norm lemma6 lists
  refine ⟨later.low,?_⟩
  intro h d hd r hr σ K w s _ ver ver' cov cov' _ _ _ _
  obtain ⟨H,a,s',marks⟩ := marked h d hd r hr σ K w s
  exact (stopMarked norm lemma6 lists pools later s' hd hr ver ver' cov cov' marks).elim
end
end Records
end GS

namespace GS.Records
noncomputable section
variable {g : Graph} {r : ℕ}

structure On (p : Blocks g r) (I : Finset (Fin r)) (H a : ℕ) where
  W : Set p.B
  Y : Set g.V
  sy : Y ⊆ p.X
  A : Type
  J : p.B → Finset A
  names : ∀ u, (J u).Nonempty
  width : ∀ u, (J u).card ≤ a
  tr : ∀ z, p.κ {u | u ∈ W ∧ z ∈ J u} Y ≤ a
  drain : ∀ i ∈ I, ∀ S : Finset g.V, ↑S ⊆ Y →
    (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
    ∀ U ⊆ Y, (∀ y ∈ U, y ∉ S ∧ ∀ z ∈ S, ¬ g.G.Adj y z) →
    ∀ M : Set p.B, M ⊆ W → (∀ z ∈ S, ∃ B, Eligible J (M ∩ p.slice i z) B ∧ B.card = H) →
    p.κ (W ∩ touchedAt p i S) (U \ reached p i U M) ≤ a

def RestrictionMark (F : Graph → Prop) : Prop :=
  ∀ h d, 2 ≤ d → ∀ r, 0 < r → ∀ σ K w, ∀ s : FailedC F d (h+2) r σ K w,
    ∃ H a, ∀ n, ∃ i, ∃ b : On (s.p i) Finset.univ H a, n < (s.p i).κ b.W b.Y
end
end GS.Records
