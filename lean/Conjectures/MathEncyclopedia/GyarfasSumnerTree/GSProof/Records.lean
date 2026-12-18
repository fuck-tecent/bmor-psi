import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Representative

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace Records
open SimpleGraph Positions
open scoped Classical
noncomputable section

variable {g : Graph} {r d h σ K n b : ℕ} {p : Blocks g r}
  {W : Set p.B} {L : Finset (Fin r)} {U : Set g.V} {C : Finset g.V}

def seen (p : Blocks g r) (A : Finset g.V) :=
  {u | ∃ x ∈ A, u ∈ p.support x}

def touched (p : Blocks g r) (L : Finset (Fin r)) (C : Finset g.V) :=
  {u | ∃ z ∈ C, u ∈ good p L z}

def near (h : ℕ) (g : Graph) (C : Finset g.V) :=
  {x | 2 ≤ h ∧ ∃ z ∈ C, g.G.Adj x z}

def apart (h : ℕ) (g : Graph) (C : Finset g.V) : Prop :=
  2 ≤ h → ∀ z ∈ C, ∀ z' ∈ C, ¬ g.G.Adj z z'

 
structure Admissible (p : Blocks g r) (h n K : ℕ) (U : Set g.V)
    (C : Finset g.V) : Prop where
  sub : ↑C ⊆ U
  ind : apart h g C
  test : ∀ A : Finset g.V, ↑A ⊆ U → A.card ≤ n →
    (C.filter fun z => p.ρ (p.support z \ seen p A) ≤ K).card ≤ n

def level (K n b j : ℕ) := K + (n-j)*b

def failsTest (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (n K b : ℕ) (A : Finset g.V) (z : g.V) :=
  p.ρ ((W ∩ good p L z) \ seen p A) ≤ level K n b A.card

 
structure Strong (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) (C : Finset g.V) : Prop where
  sub : ↑C ⊆ U
  ind : apart h g C
  test : ∀ A : Finset g.V, ↑A ⊆ U → A.card ≤ n →
    (C.filter (failsTest p L W n K b A)).card ≤ A.card

theorem Strong.admissible (a : Strong p L W h n K b U C) : Admissible p h n K U C := by
  refine ⟨a.sub,a.ind,?_⟩
  intro A sub size
  refine le_trans (Finset.card_le_card ?_) ((a.test A sub size).trans size)
  intro z hz
  obtain ⟨hc,low⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hc,?_⟩
  apply le_trans _ (le_trans low (Nat.le_add_right _ _))
  apply p.mono
  rintro u ⟨⟨_,i,_,he⟩,ne⟩
  exact ⟨⟨i,he⟩,ne⟩

theorem maximal (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) :
    ∃ C, Strong p L W h n K b U C ∧
      ∀ x ∉ C, ¬ Strong p L W h n K b U (insert x C) := by
  let := Fintype.ofFinite g.V
  let D := Finset.univ.filter (Strong p L W h n K b U)
  have empty : ∅ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp,by simp [apart],by simp⟩
  obtain ⟨C,hc,hi⟩ := D.exists_max_image Finset.card ⟨_,empty⟩
  refine ⟨C,(Finset.mem_filter.mp hc).2,?_⟩
  intro x hx hs
  have le := hi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
  rw [Finset.card_insert_of_notMem hx] at le
  omega

theorem blocked (a : Strong p L W h n K b U C)
    {x : g.V} (hx : x ∈ U) (free : x ∉ near h g C)
    (no : ¬ Strong p L W h n K b U (insert x C)) :
    ∃ A : Finset g.V, ↑A ⊆ U ∧ A.card ≤ n ∧
      (C.filter (failsTest p L W n K b A)).card = A.card ∧ failsTest p L W n K b A x := by
  by_contra absent
  apply no
  constructor
  · rw [Finset.coe_insert]
    exact Set.insert_subset hx a.sub
  · intro hh z hz y hy
    rcases Finset.mem_insert.mp hz with rfl|hc <;> rcases Finset.mem_insert.mp hy with rfl|hc'
    · exact fun e => e.ne rfl
    · exact fun e => free ⟨hh,y,hc',e⟩
    · exact fun e => free ⟨hh,z,hc,e.symm⟩
    · exact a.ind hh z hc y hc'
  intro A sub size
  have le := a.test A sub size
  rw [Finset.filter_insert]
  split
  next hits =>
    have ne := fun eq => absent ⟨A,sub,size,eq,hits⟩
    exact (Finset.card_insert_le _ _).trans (lt_of_le_of_ne le ne)
  · exact le

def heavy (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B) (b : ℕ)
    (U : Set g.V) (C : Finset g.V) : Set g.V :=
  {y | y ∈ U ∧ b < p.ρ ((W ∩ touched p L C) ∩ p.support y)}

 
theorem onlyHeavy (a : Strong p L W h n K b U C)
    {A : Finset g.V} (sub : ↑A ⊆ U) (size : A.card ≤ n)
    (sat : (C.filter (failsTest p L W n K b A)).card = A.card) :
    ↑A ⊆ heavy p L W b U C := by
  intro y hy
  refine ⟨sub hy,?_⟩
  by_contra! low
  have small : (A.erase y).card < A.card := Finset.card_erase_lt_of_mem hy
  have le := a.test (A.erase y) (fun _ h => sub (Finset.mem_of_mem_erase h))
    (small.le.trans size)
  have add : level K n b (A.erase y).card = level K n b A.card + b := by
    have eq := Finset.card_erase_add_one hy
    unfold level
    rw [show n - (A.erase y).card = n - A.card + 1 by omega,Nat.succ_mul,Nat.add_assoc]
  refine small.not_ge (le_trans (le_trans sat.ge (Finset.card_le_card ?_)) le)
  intro z hz
  obtain ⟨hc,fz⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hc,?_⟩
  unfold failsTest
  rw [add]
  refine (p.mono ?_).trans ((p.subadd _ _).trans (Nat.add_le_add fz low))
  rintro u ⟨⟨hw,hg⟩,no⟩
  apply or_iff_not_imp_right.mpr
  refine fun hn => ⟨⟨hw,hg⟩,?_⟩
  rintro ⟨x,hx,e⟩
  by_cases eq : x = y
  · subst x
    exact hn ⟨⟨hw,z,hc,hg⟩,e⟩
  exact no ⟨x,Finset.mem_erase.mpr ⟨eq,hx⟩,e⟩

 

def Clean (p : Blocks g r) (h n K : ℕ) (U : Set g.V) (a : ℕ) :=
  ∀ Y ⊆ U, ∀ C, Admissible p h n K Y C → χ g.G (Y ∩ near h g C) ≤ a

theorem cleanOne (p : Blocks g r) (n K : ℕ) (U : Set g.V) : Clean p 1 n K U 0 := by
  intro Y _ C _
  simp [near,chi_zero]

def Scarce (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) :=
  ∀ Y ⊆ U, ∀ C, Admissible p h n K Y C → p.κ (W ∩ touched p L C) Y ≤ b

theorem representatives {a : ℕ} (clean : Clean p h n K U a)
    (poor : Scarce p L W h n K b U)
    (many : ∀ x ∈ U, b < p.ρ (W ∩ good p L x)) :
    ∃ V ⊆ U, χ g.G (U \ V) ≤ b+a ∧
    ∃ A : g.V → Set g.V, (∀ x ∈ V, A x ⊆ U ∧ (A x).ncard ≤ n) ∧
      χ g.G {y | ∃ x ∈ V, y ∈ A x} ≤ b ∧
      (∀ x ∈ V, p.ρ {u | u ∈ W ∩ good p L x ∧ ∀ y ∈ A x, u ∉ p.support y} ≤ level K n b 0) := by
  obtain ⟨C,st,mx⟩ := maximal p L W h n K b U
  let H := heavy p L W b U C
  have small : χ g.G H ≤ b :=
    (p.kappa_le _ _ _).mp (poor U (Set.Subset.refl _) C st.admissible)
  have inc : ↑C ⊆ H := by
    intro x hx
    have hu := st.sub hx
    refine ⟨hu,(many x hu).trans_le (p.mono ?_)⟩
    rintro u ⟨hw,j,hj,e⟩
    exact ⟨⟨hw,x,hx,j,hj,e⟩,j,e⟩
  let V := U \ (H ∪ near h g C)
  have aux (x : g.V) : ∃ A : Finset g.V, x ∈ V →
      ↑A ⊆ H ∧ A.card ≤ n ∧ failsTest p L W n K b A x := by
    by_cases hx : x ∈ V
    · have no : x ∉ C := fun he => hx.2 (Or.inl (inc he))
      obtain ⟨A,sub,size,sat,f⟩ := blocked st hx.1 (fun he => hx.2 (Or.inr he)) (mx x no)
      exact ⟨A,fun _ => ⟨onlyHeavy st sub size sat,size,f⟩⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose A ha using aux
  refine ⟨V,Set.sdiff_subset,?_,fun x => ↑(A x),?_,?_,?_⟩
  · refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add small (clean U (Set.Subset.refl _) C st.admissible)))
    rintro x ⟨hx,no⟩
    exact or_iff_not_imp_left.mpr fun hn => ⟨hx,Classical.byContradiction fun hn' =>
      no ⟨hx,fun h => h.elim hn hn'⟩⟩
  · intro x hx
    exact ⟨fun y hy => ((ha x hx).1 hy).1,by simpa using (ha x hx).2.1⟩
  · refine (chi_mono _ ?_).trans small
    rintro y ⟨x,hx,hy⟩
    exact (ha x hx).1 hy
  · intro x hx
    have he := (ha x hx).2.2
    unfold failsTest at he
    refine (p.mono ?_).trans (he.trans ?_)
    · rintro u ⟨hu,ne⟩
      exact ⟨hu,fun ⟨y,hy,e⟩ => ne y hy e⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

variable {F : Graph → Prop} {w : ℕ → ℕ} {t : ℕ} {s : FailedC F d h r σ K w}

 

theorem claim13 (rep : Lemma10 s L t) (escape : GoodEscape s L t)
    (n K' b a : ℕ) :
    ∃ N, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
      TwoLists (s.p i) W U (lost (s.p i) L) t →
      Clean (s.p i) h n K' U a → N < (s.p i).κ W U →
      ∃ Y ⊆ U, ∃ C, Admissible (s.p i) h n K' Y C ∧
        b < (s.p i).κ (W ∩ touched (s.p i) L C) Y := by
  let P := fun i (W : Set (s.p i).B) U =>
    Clean (s.p i) h n K' U a ∧ Scarce (s.p i) L W h n K' b U
  have closed : ∀ i W U, P i W U → ∀ D ⊆ W, ∀ Y ⊆ U, P i D Y := by
    intro i W U hp D hD Y hY
    exact ⟨fun Z hZ => hp.1 Z (hZ.trans hY),fun Z hZ C adm =>
      ((s.p i).kappa_mono (Set.inter_subset_inter hD (Set.Subset.refl _)) (Set.Subset.refl _)).trans
        (hp.2 Z (hZ.trans hY) C adm)⟩
  by_contra! bad
  have large : ∀ n, ∃ i W U, P i W U ∧ U ⊆ (s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t ∧ n < (s.p i).κ W U := by
    intro N
    obtain ⟨i,W,U,sub,ls,cl,big,hpoor⟩ := bad N
    exact ⟨i,W,U,⟨cl,hpoor⟩,sub,ls,big⟩
  obtain ⟨c,pick⟩ := rep n b (level K' n b 0) P closed large
  obtain ⟨e,esc⟩ := escape 0 b
  obtain ⟨i,W,U,hp,sub,ls,big,bound⟩ := pick (c+(b+a)+e)
  obtain ⟨Z,hZ,hχ,hρ⟩ := ((s.p i).kappa_large W U _).mp big
  let Y := {x | x ∈ Z ∧ b < (s.p i).ρ (W ∩ good (s.p i) L x)}
  have sy : Y ⊆ U := fun _ hy => hZ hy.1
  have loss : χ (s.g i).G (Z \ Y) ≤ e := by
    have aux := esc i W Z (hZ.trans sub) (Positions.restrictLists ls (Set.Subset.refl _) hZ)
      (fun x hx => lt_of_le_of_lt (Nat.le_add_left _ _) (hρ x hx))
      (fun _ => (∅ : Finset Empty)) (by simp) (by simp)
    refine (chi_mono _ ?_).trans aux
    rintro x ⟨hx,no⟩
    refine ⟨hx,∅,by simp,?_⟩
    have le : (s.p i).ρ (W ∩ good (s.p i) L x) ≤ b := le_of_not_gt fun h => no ⟨hx,h⟩
    refine ((s.p i).mono ?_).trans le
    exact fun _ hb => hb.1
  have py := closed i W U hp W (Set.Subset.refl _) Y sy
  obtain ⟨V,hV,del,A,ha,small,err⟩ := representatives py.1 py.2 (fun x hx => hx.2)
  have lo := bound W (Set.Subset.refl _) Y sy W (Set.Subset.refl _) V hV A ha small err
  have gt : c < χ (s.g i).G V := by
    by_contra! lt
    refine hχ.not_ge ((chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add ((chi_union _ _ _).trans (Nat.add_le_add lt del)) loss)))
    intro x hx
    by_cases hy : x ∈ Y
    · exact Or.inl ((em (x ∈ V)).imp_right fun h => ⟨hy,h⟩)
    · exact Or.inr ⟨hx,hy⟩
  exact lo.not_gt (((s.p i).kappa_large _ _ _).mpr
    ⟨V,Set.Subset.refl _,gt,fun x hx =>
      lt_of_le_of_lt (by omega) (hρ _ (hV hx).1)⟩)

 

theorem sample {I : Type} [Fintype I] (P : I → Type) [DecidableEq I] [∀ i, Fintype (P i)]
    (bad : ∀ i, (∀ j, P j) → Finset (P i))
    (stable : ∀ i f v, bad i (Function.update f i v) = bad i f)
    (few : ∀ i f, (bad i f).card ≤ n)
    (big : ∀ i, Fintype.card I * n < Fintype.card (P i)) :
    ∃ f : ∀ j, P j, ∀ i, f i ∉ bad i f := by
  let X := ∀ j, P j
  have pt : ∀ i, Nonempty (P i) := fun i => Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (big i))
  let nx : Nonempty X := ⟨fun i => Classical.choice (pt i)⟩
  let D := fun i => Finset.univ.filter fun f : X => f i ∈ bad i f
  have count (i : I) : (D i).card * Fintype.card (P i) ≤ Fintype.card X * n := by
    let sw := fun y : X × P i => (Function.update y.1 i y.2,y.1 i)
    have inv : Function.Involutive sw := by
      intro y
      simp [sw,Function.update_idem]
    let B := fun f : X => ({f} : Finset X) ×ˢ bad i f
    rw [← Finset.card_univ,← Finset.card_product]
    refine (Finset.card_le_card_of_injOn (t := Finset.univ.biUnion B) sw ?_
      inv.injective.injOn).trans ?_
    · rintro ⟨f,v⟩ h
      obtain ⟨hf,_⟩ := Finset.mem_product.mp h
      refine Finset.mem_biUnion.mpr ⟨Function.update f i v,Finset.mem_univ _,?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        by rw [stable]; exact (Finset.mem_filter.mp hf).2⟩
    · rw [← Finset.card_univ]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun f _ => by simpa [B] using few i f
  by_contra! no
  have nonempty : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨i,_⟩ := no (Classical.choice nx)
    exact ⟨i,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => (D i).card) nonempty
  have all : (Finset.univ : Finset X) ⊆ Finset.univ.biUnion D := by
    intro f _
    obtain ⟨j,hj⟩ := no f
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have le : Fintype.card X ≤ Fintype.card I * (D i).card := by
    simpa only [Finset.card_univ] using ((Finset.card_le_card all).trans
      (Finset.card_biUnion_le_card_mul _ _ _ hi))
  have pos : 0 < (D i).card :=
    Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := X)).trans_le le)
  have lt := Nat.mul_lt_mul_of_pos_left (big i) pos
  have eq : (D i).card * (Fintype.card I * n) = Fintype.card I * (D i).card * n := by
    rw [← Nat.mul_assoc,Nat.mul_comm (D i).card]
  rw [eq] at lt
  exact lt.not_ge ((count i).trans (Nat.mul_le_mul_right _ le))

 
theorem Admissible.samplePrivate {m : ℕ} (a : Admissible p h n K U C)
    (P : Fin m → Finset g.V) (inside : ∀ i, P i ⊆ C)
    (A : Finset g.V) (sub : ↑A ⊆ U) (size : A.card + m ≤ n)
    (big : ∀ i, m*n < (P i).card) :
    ∃ f : Fin m → g.V, (∀ i, f i ∈ P i) ∧ Function.Injective f ∧
      ∀ i, K < p.ρ (p.support (f i) \ seen p (A ∪ (Finset.univ.erase i).image f)) := by
  let X := ∀ i, ↥(P i)
  let val := fun (f : X) i => (f i).val
  let test := fun (i : Fin m) f => A ∪ (Finset.univ.erase i).image (val f)
  let bad := fun (i : Fin m) (f : X) =>
    Finset.univ.filter fun z : P i => p.ρ (p.support z.val \ seen p (test i f)) ≤ K
  have aux (i : Fin m) (f : X) (v : P i) : bad i (Function.update f i v) = bad i f := by
    have eq : test i (Function.update f i v) = test i f := by
      unfold test
      apply congrArg (fun D => A ∪ D)
      apply Finset.image_congr
      intro j hj
      simp only [val,Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [bad,eq]
  have few (i : Fin m) (f : X) : (bad i f).card ≤ n := by
    have st : ↑(test i f) ⊆ U := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact sub hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact a.sub (inside j (f j).property)
    have sz : (test i f).card ≤ n :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add_left
        (Finset.card_image_le.trans (by simp)) _).trans size)
    refine (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
      (a.test _ st sz)
    intro z hz
    exact Finset.mem_filter.mpr ⟨inside _ z.property,(Finset.mem_filter.mp hz).2⟩
  obtain ⟨f,hf⟩ := sample (fun i => ↥(P i)) bad aux few (fun i => by simpa using big i)
  have gt (i : Fin m) : K < p.ρ (p.support (val f i) \ seen p (test i f)) :=
    lt_of_not_ge fun le => hf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩)
  refine ⟨val f,fun i => (f i).property,?_,gt⟩
  intro i j e
  by_contra ne
  have no : p.support (val f i) \ seen p (test i f) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro u ⟨hu,hn⟩
    exact hn ⟨val f i,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩,e.symm⟩),hu⟩
  exact (gt i).not_ge ((p.card _).trans (by rw [no,Set.ncard_empty]; omega))

variable {k : ℕ}

theorem inducedStar (u : p.B) (l : Fin r) (f : Fin d → g.V)
    (inj : Function.Injective f) (sub : ∀ i, f i ∈ p.X)
    (edge : ∀ i, g.G.Adj (f i) (p.pos (u,l)))
    (ind : ∀ i j, ¬ g.G.Adj (f i) (f j))
    (priv : ∀ i, K < p.ρ (p.kept (Set.range f) (f i))) :
    p.Result d 1 K := by
  let Y : Addr d 1 → g.V := fun a => a.val.head?.elim (p.pos (u,l)) f
  have fi : Function.Injective Y := by
    intro a b e
    rcases heightOneCases a with rfl|⟨i,rfl⟩ <;> rcases heightOneCases b with rfl|⟨j,rfl⟩
    · rfl
    · exact ((edge j).ne e.symm).elim
    · exact ((edge i).ne e).elim
    · exact congrArg tip (inj e)
  have fa : ∀ {a b}, g.G.Adj (Y a) (Y b) ↔ (Full d 1).Adj a b := by
    intro a b
    rcases heightOneCases a with rfl|⟨i,rfl⟩ <;> rcases heightOneCases b with rfl|⟨j,rfl⟩
    · simp
    · exact iff_of_true (edge j).symm (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (edge i) (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (ind i j) (by simp [Full,tip])
  refine ⟨l,⟨⟨Y,fi⟩,fa⟩,?_,?_⟩
  · intro x
    rcases heightOneCases x with rfl|⟨i,rfl⟩
    · exact Or.inr ⟨u,rfl⟩
    · exact Or.inl (sub i)
  intro x hx
  rcases heightOneCases x with rfl|⟨i,rfl⟩
  · simp [root] at hx
  refine ⟨sub i,(priv i).trans_le (p.mono ?_)⟩
  rintro b ⟨hb,no⟩
  refine ⟨hb,?_⟩
  rintro y ⟨⟨z,rfl⟩,hz⟩ ne
  rcases heightOneCases z with rfl|⟨j,rfl⟩
  · exact (p.outside _ hz).elim
  · exact no (f j) ⟨j,rfl⟩ ne

 

theorem fewAt (clique : g.G.cliqueNum ≤ k) (fail : ¬ p.Result (d+1) 1 K)
    (adm : Admissible p 1 n K U C) (sub : U ⊆ p.X) (enough : (k+d).choose k ≤ n)
    (u : p.B) (l : Fin r) :
    (C.filter fun z => g.G.Adj z (p.pos (u,l))).card ≤ (k+d).choose k * n := by
  by_contra! gt
  let m := (k+d).choose k
  let P := C.filter fun z => g.G.Adj z (p.pos (u,l))
  obtain ⟨f,hf,inj,priv⟩ := adm.samplePrivate (m := m) (fun _ => P)
    (fun _ => Finset.filter_subset _ _) ∅ (by simp) (by simpa using enough) (fun _ => gt)
  let S := Finset.univ.image f
  have size : S.card = m := by simp [S,Finset.card_image_of_injective _ inj]
  rcases ramsey g.G S k d (by rw [size]) with ⟨A,_,hc⟩|⟨A,hA,hc,ind⟩
  · exact ((clique_iff _ _).mp clique) A hc
  let e : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using hc)
  have all (i : Fin (d+1)) : ∃ j, f j = (e.symm i).val := by
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (hA (e.symm i).property)
    exact ⟨j,eq⟩
  choose row eq using all
  apply fail
  apply inducedStar u l (fun i => f (row i))
  · intro i j he
    dsimp only at he
    rw [eq,eq] at he
    exact e.symm.injective (Subtype.ext he)
  · intro i
    exact sub (adm.sub (Finset.mem_filter.mp (hf _)).1)
  · intro i
    exact (Finset.mem_filter.mp (hf _)).2
  · intro i j adj
    rw [eq,eq] at adj
    exact g.G.isIndepSet_iff.mp ind (e.symm i).property (e.symm j).property adj.ne adj
  intro i
  refine (priv (row i)).trans_le (p.mono ?_)
  rintro b ⟨hb,hn⟩
  refine ⟨hb,?_⟩
  rintro _ ⟨j,rfl⟩ ne seen'
  have dif : row j ≠ row i := fun he => ne (congrArg f he)
  exact hn ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨_,Finset.mem_erase.mpr ⟨dif,Finset.mem_univ _⟩,rfl⟩),seen'⟩

def names (p : Blocks g r) (C : Finset g.V) (u : p.B) :=
  C.filter fun z => u ∈ p.support z

theorem width (clique : g.G.cliqueNum ≤ k) (fail : ¬ p.Result (d+1) 1 K)
    (adm : Admissible p 1 n K U C) (sub : U ⊆ p.X) (enough : (k+d).choose k ≤ n)
    (u : p.B) : (names p C u).card ≤ r*((k+d).choose k*n) := by
  let J := fun l : Fin r => C.filter fun z => g.G.Adj z (p.pos (u,l))
  have bound := Finset.card_biUnion_le_card_mul Finset.univ J _
    (fun l _ => fewAt clique fail adm sub enough u l)
  rw [Finset.card_univ,Fintype.card_fin] at bound
  refine (Finset.card_le_card ?_).trans bound
  intro z hz
  obtain ⟨hc,l,he⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,he⟩⟩

theorem trace (reg : p.Regular σ w) (adm : Admissible p h n K U C)
    (sub : U ⊆ p.X) (z : g.V) :
    p.κ {u | z ∈ names p C u} p.X ≤ σ := by
  by_cases hz : z ∈ C
  · refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.1 _ (sub (adm.sub hz))))
    rintro x ⟨hx,u,hu,hs⟩
    exact ⟨hx,u,(Finset.mem_filter.mp hu).2,hs⟩
  · exact (p.kappa_rows _ _).trans (by simp [names,hz,chi_zero])

 

structure Record (p : Blocks g r) (h n K B E : ℕ) (U : Set g.V) where
  domain : Set g.V
  sub : domain ⊆ U
  C : Finset g.V
  adm : Admissible p h n K domain C
  Y : Set g.V
  rows : Y ⊆ domain
  anti : 2 ≤ h → ∀ x ∈ Y, ∀ z ∈ C, ¬ g.G.Adj x z
  A : Type
  I : p.B → Finset A
  R : g.V → Finset A
  permanent : g.V ↪ A
  owns : ∀ z y, permanent y ∈ R z ↔ y = z
  lengths : (∀ z, (R z).card ≤ B) ∧ (∀ u, (I u).card ≤ B)
  traces : ∀ a, p.κ {u | a ∈ I u} p.X ≤ B
  exceptional : Set p.B
  error : ∀ y ∈ Y, p.ρ (exceptional ∩ p.support y) ≤ E
  meet : ∀ z ∈ C, ∀ u ∈ p.support z, u ∉ exceptional → ¬ Disjoint (I u) (R z)

 

def Production (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n K' B E : ℕ)
    (H : ∀ i, Set (s.g i).V → Prop) : Prop :=
  ∀ b, ∃ N, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    H i U → N < (s.p i).κ W U →
    ∃ recd : Record (s.p i) h n K' B E U, b < (s.p i).κ (W ∩ touched (s.p i) L recd.C) recd.Y

theorem starProduction {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k)
    (rep : Lemma10 s L t) (esc : GoodEscape s L t)
    (enough : (k+d).choose k ≤ n) (K' : ℕ) (le : K ≤ K') :
    Production s L t n K' (1+σ+r*((k+d).choose k*n)) 0 (fun _ _ => True) := by
  intro b
  obtain ⟨N,hn⟩ := claim13 rep esc n K' b 0
  refine ⟨N,?_⟩
  intro i W U sub ls _ big
  obtain ⟨Y,hY,C,adm,gt⟩ := hn i W U sub ls (cleanOne _ _ _ _) big
  let p := s.p i
  have relax : Admissible p 1 n K Y C := by
    refine ⟨adm.sub,adm.ind,?_⟩
    intro A sa sz
    refine (Finset.card_le_card ?_).trans (adm.test A sa sz)
    intro z hz
    obtain ⟨hc,lo⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hc,lo.trans le⟩
  have wi := width (clique i) (s.fails i) relax (hY.trans sub) enough
  have tr := trace (s.reg i) adm (hY.trans sub)
  refine ⟨⟨Y,hY,C,adm,Y,Set.Subset.refl _,by omega,(s.g i).V,names p C,fun x => {x},
    Function.Embedding.refl _,by simp,⟨?_,?_⟩,?_,∅,?_,?_⟩,gt⟩
  · intro z
    rw [Finset.card_singleton]
    omega
  · intro u
    exact (wi u).trans (Nat.le_add_left _ _)
  · intro z
    exact (tr z).trans (by omega)
  · intro y _
    exact (p.card _).trans (by simp)
  · intro z hz u hu _
    exact Finset.not_disjoint_iff.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hu⟩,by simp⟩

 


structure Controls (p : Blocks g r) (C : Finset g.V) (Y : Set g.V) (a E : ℕ) where
  A : Type
  J : p.B → Finset A
  Lz : g.V → Finset A
  wj : ∀ u, (J u).card ≤ a
  wl : ∀ z, (Lz z).card ≤ a
  tr : ∀ z, p.κ {u | z ∈ J u} p.X ≤ a
  B₀ : Set p.B
  bound : p.κ B₀ Y ≤ E
  missed : ∀ u ∉ B₀, (C.filter fun z =>
    u ∈ p.support z ∧ Disjoint (J u) (Lz z)).card ≤ a

def survivors (g : Graph) (h : ℕ) (U : Set g.V) (C : Finset g.V) :=
  U \ near h g C

def Controlled (p : Blocks g r) (h n K a E : ℕ) (U : Set g.V) : Prop :=
  Clean p h n K U a ∧
  ∀ Z ⊆ U, ∀ C, Admissible p h n K Z C →
    Nonempty (Controls p C (survivors g h Z C) a E)

theorem highRecord {a E : ℕ} {Z : Set g.V}
    (reg : p.Regular σ w) (sub : U ⊆ p.X) (ok : Controlled p h n K a E U)
    (hz : Z ⊆ U) (adm : Admissible p h n K Z C) :
    ∃ recd : Record p h n K (1+σ+a+a) E U, recd.C = C ∧ χ g.G (Z \ recd.Y) ≤ a+E := by
  obtain ⟨c⟩ := ok.2 Z hz C adm
  let D := survivors g h Z C
  let F₀ := {y | y ∈ D ∧ E < p.ρ (c.B₀ ∩ p.support y)}
  have loss : χ g.G F₀ ≤ E := (p.kappa_le _ _ _).mp c.bound
  let Y := D \ F₀
  let missed := fun u => if u ∈ c.B₀ then (∅ : Finset g.V) else
    C.filter fun z => u ∈ p.support z ∧ Disjoint (c.J u) (c.Lz z)
  let I := fun u => (c.J u).map (Function.Embedding.inl : c.A ↪ c.A ⊕ g.V) ∪
    (missed u).map Function.Embedding.inr
  let R := fun z => (c.Lz z).map (Function.Embedding.inl : c.A ↪ c.A ⊕ g.V) ∪ {Sum.inr z}
  refine ⟨⟨Z,hz,C,adm,Y,fun _ hy => hy.1.1,?_,c.A ⊕ g.V,I,R,
    Function.Embedding.inr,?_,⟨?_,?_⟩,?_,c.B₀,?_,?_⟩,rfl,?_⟩
  · intro hh x hx z hc e
    exact hx.1.2 ⟨hh,z,hc,e⟩
  · simp [R]
  · intro z
    apply le_trans (Finset.card_union_le _ _)
    rw [Finset.card_map,Finset.card_singleton]
    have := c.wl z
    omega
  · intro u
    apply le_trans (Finset.card_union_le _ _)
    rw [Finset.card_map,Finset.card_map]
    have : (missed u).card ≤ a := by
      by_cases he : u ∈ c.B₀
      · simp [missed,he]
      · simpa only [missed,ite_eq_right he] using c.missed u he
    have := c.wj u
    omega
  · rintro (x|x)
    · apply le_trans (b := a) _ (by omega)
      simpa [I,GS.inlValue,GS.inrValue] using c.tr x
    · refine le_trans ((p.kappa_mono ?_ (Set.Subset.refl _)).trans
        (trace reg adm (hz.trans sub) x)) (by omega)
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu
      have hmem : x ∈ missed u := by
        simpa [I,GS.inlValue,GS.inrValue] using hu
      by_cases he : u ∈ c.B₀
      · simp [missed,he] at hmem
      simp only [missed,ite_eq_right he] at hmem
      obtain ⟨hx,hu,_⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨hx,hu⟩
  · intro y hy
    exact le_of_not_gt fun gt => hy.2 ⟨hy.1,gt⟩
  · intro z hc u hu ok'
    by_cases dis : Disjoint (c.J u) (c.Lz z)
    · have hm : z ∈ missed u := by
        simp only [missed,ite_eq_right ok']
        exact Finset.mem_filter.mpr ⟨hc,hu,dis⟩
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inr z,by simp [I,hm],
        by simp [R]⟩
    · obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp dis
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inl x,by simp [I,hx],
        by simp [R,hy]⟩
  · refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add (ok.1 Z hz C adm) loss))
    rintro x ⟨hx,hn⟩
    by_cases ne : x ∈ near h g C
    · exact Or.inl ⟨hx,ne⟩
    exact Or.inr (Classical.byContradiction fun no => hn ⟨⟨hx,ne⟩,no⟩)

theorem highProduction (rep : Lemma10 s L t) (esc : GoodEscape s L t)
    (n K' a E : ℕ) :
    Production s L t n K' (1+σ+a+a) E
      (fun i => Controlled (s.p i) h n K' a E) := by
  intro b
  obtain ⟨N,hn⟩ := claim13 rep esc n K' (b+(a+E)) a
  refine ⟨N,?_⟩
  intro i W U sub ls ok big
  obtain ⟨Z,hZ,C,adm,gt⟩ := hn i W U sub ls ok.1 big
  obtain ⟨recd,eq,loss⟩ := highRecord (s.reg i) sub ok hZ adm
  refine ⟨recd,?_⟩
  rw [eq]
  by_contra! le
  apply gt.not_ge
  refine ((s.p i).kappa_mono (Set.Subset.refl _)
    (show Z ⊆ recd.Y ∪ (Z \ recd.Y) from fun x hx =>
      (em (x ∈ recd.Y)).imp_right fun h => ⟨hx,h⟩)).trans
        (((s.p i).kappa_subadd_rows _ _ _).trans (Nat.add_le_add le ?_))
  refine ((s.p i).kappa_rows _ _).trans ((chi_mono _ ?_).trans loss)
  exact fun _ hx => hx.1

 


structure AfterProduction (F : Graph → Prop) (k : ℕ) : Prop where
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
      (∀ n K' a E, Production s L t n K' (1+σ+a+a) E
        (fun i => Controlled (s.p i) (h+2) n K' a E)) →
      ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b)

variable {Z : Type} {T : SimpleGraph Z} {β : ℕ → ℕ}

theorem beforeOfProduction (norm : Normal T k F β)
    (rep : ∀ {d h r σ K w} (s : FailedC F d h r σ K w) L t, BoundedSlots s L t → Lemma10 s L t)
    (later : AfterProduction F k) : BeforeSelection F k := by
  constructor
  · intro d hd r hr σ K w s esc ver c rich ge bd
    exact later.low d hd r hr σ K w s esc ver c rich ge
      (fun _ enough => starProduction (fun i => norm.clique _ (s.member i)) (rep s _ _ bd) ge enough)
  · intro h d hd r hr σ K w s esc ver ver' c c' L t good bd
    exact later.high h d hd r hr σ K w s esc ver ver' c c' L t good
      (highProduction (rep s L t bd) good.escape)

theorem roundsOfProduction (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.RecordSystem T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (lists : ∀ a, BipartiteLists T a)
    (later : AfterProduction F k) : ExtractRounds F k :=
  extractFromRecords (recordsFromSelection norm lists (beforeOfProduction norm
      (fun s _ _ bd => lemma10 s norm lemma6 bd) later))
end
end Records
end GS
