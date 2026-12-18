import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Controls

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Records
open SimpleGraph Positions
open scoped Classical
noncomputable section

variable {r h n K B E σ : ℕ} {w : ℕ → ℕ}
    {g : Graph} {p : Blocks g r} {U : Set g.V}

def culled (R : Record p h n K B E U) (S : Set g.V) :=
  R.C.filter fun z => z ∈ S

theorem mem_culled {R : Record p h n K B E U} {S : Set g.V} {z : g.V} :
    z ∈ culled R S ↔ z ∈ R.C ∧ z ∈ S := Finset.mem_filter

def nonpermanent (R : Record p h n K B E U) (z : g.V) :=
  (R.R z).filter fun x => x ∉ Set.range R.permanent

def removed (R : Record p h n K B E U) (D : Finset R.A) :=
  {u | ∃ x ∈ D, x ∈ R.I u}

def remain (R : Record p h n K B E U) (D : Finset R.A) :=
  {y | y ∈ R.Y ∧ p.ρ (removed R D ∩ p.support y) ≤ B*B}

theorem eraseCost (R : Record p h n K B E U) (sub : U ⊆ p.X)
    (D : Finset R.A) (size : D.card ≤ B) :
    χ g.G (R.Y \ remain R D) ≤ B*B := by
  have le : p.κ (removed R D) R.Y ≤ B*B :=
    (p.kappa_mono (Set.Subset.refl _) (R.rows.trans (R.sub.trans sub))).trans
      ((kappaSum p (fun x => {u | x ∈ R.I u}) _ D B (fun x _ => R.traces x)).trans
        (Nat.mul_le_mul_right _ size))
  refine (chi_mono _ ?_).trans ((p.kappa_le _ _ _).mp le)
  exact fun _ h => ⟨h.1,lt_of_not_ge fun hn => h.2 ⟨h.1,hn⟩⟩

def eraseRecord (R : Record p h n K B E U) (S : Set g.V) (D : Finset R.A)
    (safe : ∀ x ∈ D, x ∉ Set.range R.permanent) :
    Record p h n K B (E+B*B) U where
  domain := R.domain
  sub := R.sub
  C := culled R S
  adm := by
    have inc : culled R S ⊆ R.C := Finset.filter_subset _ _
    refine ⟨fun _ hz => R.adm.sub (inc hz),fun hh _ hz _ hy => R.adm.ind hh _ (inc hz) _ (inc hy),?_⟩
    intro A sub size
    exact (Finset.card_le_card (Finset.filter_subset_filter _ inc)).trans (R.adm.test A sub size)
  Y := remain R D
  rows := fun _ h => R.rows h.1
  anti := fun hh _ h z hz => R.anti hh _ h.1 _ (Finset.mem_filter.mp hz).1
  A := R.A
  I := R.I
  R := fun z => R.R z \ D
  permanent := R.permanent
  owns := by
    intro z y
    have hn : R.permanent y ∉ D := fun h => safe _ h ⟨y,rfl⟩
    rw [Finset.mem_sdiff,R.owns,and_iff_left hn]
  lengths := ⟨fun z => (Finset.card_le_card Finset.sdiff_subset).trans (R.lengths.1 z),R.lengths.2⟩
  traces := R.traces
  exceptional := R.exceptional ∪ removed R D
  error := by
    intro y hy
    rw [Set.union_inter_distrib_right]
    exact (p.subadd _ _).trans (Nat.add_le_add (R.error y hy.1) hy.2)
  meet := by
    intro z hz u hu no
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp
      (R.meet z (Finset.mem_filter.mp hz).1 u hu (fun h => no (Or.inl h)))
    exact Finset.not_disjoint_iff.mpr ⟨x,hx,Finset.mem_sdiff.mpr
      ⟨hy,fun he => no (Or.inr ⟨x,he,hx⟩)⟩⟩

def charge (R : Record p h n K B E U) (W : Set p.B) (L : Finset (Fin r))
    (S : Set g.V) := p.κ (W ∩ touched p L (culled R S)) R.Y

theorem chargeZero (R : Record p h n K B E U) (W : Set p.B) (L : Finset (Fin r)) :
    charge R W L ∅ = 0 := by
  exact Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [culled,touched,chi_zero]))

theorem eraseOne (R : Record p h n K B E U) (sub : U ⊆ p.X)
    (reg : p.Regular σ w) (W : Set p.B) (L : Finset (Fin r))
    (S : Set g.V) (D : Finset R.A) (b T : ℕ)
    (big : b+B*B < charge R W L S) (common : ∀ z ∈ S, D ⊆ nonpermanent R z)
    (low : ∀ a ∉ D, charge R W L {z | z ∈ S ∧ a ∈ nonpermanent R z} ≤ T) :
    ∃ Q : Record p h n K B (E+B*B) U,
      b < p.κ (W ∩ touched p L Q.C) Q.Y ∧
      ∀ a, p.κ {u | u ∈ W ∧ ∃ z ∈ Q.C, u ∈ good p L z ∧ a ∈ Q.R z} Q.Y ≤ max σ T := by
  have ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by
    rw [h,chargeZero] at big
    omega
  obtain ⟨z,hz⟩ := ne
  have size := ((Finset.card_le_card (common _ hz)).trans
    (Finset.card_le_card (Finset.filter_subset _ _))).trans (R.lengths.1 z)
  have safe : ∀ x ∈ D, x ∉ Set.range R.permanent :=
    fun _ hx => (Finset.mem_filter.mp (common _ hz hx)).2
  let Q := eraseRecord R S D safe
  have rows : Q.Y ⊆ R.Y := fun _ h => h.1
  refine ⟨Q,?_,?_⟩
  · by_contra! le
    apply big.not_ge
    refine (p.kappa_mono (Set.Subset.refl _)
      (show R.Y ⊆ Q.Y ∪ (R.Y \ Q.Y) from fun _ h =>
        (em _).imp_right (fun hn => ⟨h,hn⟩))).trans
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le ?_))
    exact (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans (eraseCost R sub D size))
  intro a
  by_cases per : a ∈ Set.range R.permanent
  · obtain ⟨y,rfl⟩ := per
    have sy := rows.trans (R.rows.trans (R.sub.trans sub))
    refine (p.kappa_mono ?_ sy).trans ((trace reg R.adm (R.sub.trans sub) y).trans
      (le_max_left _ _))
    rintro u ⟨_,z,hc,⟨i,_,he⟩,hz⟩
    have eq := (R.owns z y).mp (Finset.mem_sdiff.mp hz).1
    subst y
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,i,he⟩
  by_cases ha : a ∈ D
  · refine le_trans (p.kappa_rows _ _) ?_
    refine (chi_mono _ (U := ∅) ?_).trans (by simp [chi_zero])
    rintro y ⟨_,u,⟨_,z,_,_,hz⟩,_⟩
    exact ((Finset.mem_sdiff.mp hz).2 ha).elim
  · refine (p.kappa_mono ?_ rows).trans ((low a ha).trans (le_max_right _ _))
    rintro u ⟨hw,z,hc,he,hz⟩
    obtain ⟨hc,hs⟩ := Finset.mem_filter.mp hc
    exact ⟨hw,z,mem_culled.mpr ⟨hc,hs,Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hz).1,per⟩⟩,he⟩

theorem eraseSequence (g : ℕ → Graph) (p : ∀ i, Blocks (g i) r)
    (W : ∀ i, Set (p i).B) (U : ∀ i, Set (g i).V) (L : Finset (Fin r))
    (reg : ∀ i, (p i).Regular σ w) (sub : ∀ i, U i ⊆ (p i).X)
    (recd : ∀ i, Record (p i) h n K B E (U i))
    (large : ∀ i, i < (p i).κ (W i ∩ touched (p i) L (recd i).C) (recd i).Y) :
    ∃ T, ∀ b, ∃ i > b, ∃ R : Record (p i) h n K B (E+B*B) (U i),
      b < (p i).κ (W i ∩ touched (p i) L R.C) R.Y ∧
      ∀ a, (p i).κ {u | u ∈ W i ∧ ∃ z ∈ R.C, u ∈ good (p i) L z ∧ a ∈ R.R z} R.Y ≤ T := by
  have big : ∀ j, ∃ i, j < charge (recd i) (W i) L Set.univ := by
    intro j
    exact ⟨j,by simpa [charge,culled] using large j⟩
  obtain ⟨T,choose⟩ := eraseCommon (fun i => nonpermanent (recd i))
    (fun i => charge (recd i) (W i) L) (fun i => chargeZero _ _ _) B
    (fun i x => (Finset.card_le_card (Finset.filter_subset _ _)).trans ((recd i).lengths.1 x)) big
  refine ⟨max σ T,?_⟩
  intro b
  let f := fun i => (p i).κ (W i) (recd i).Y
  obtain ⟨i,S,D,gt,hD,low⟩ := choose (max (b+B*B) ((Finset.range (b+1)).sup f))
  have late : b < i := by
    by_contra! le
    apply gt.not_ge
    exact ((p i).kappa_mono Set.inter_subset_left (Set.Subset.refl _)).trans
      ((Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))).trans
        (le_max_right _ _))
  exact ⟨i,late,eraseOne (recd i) (sub i) (reg i) (W i) L S D b T
    (lt_of_le_of_lt (le_max_left _ _) gt) hD low⟩
end
end GS.Records
