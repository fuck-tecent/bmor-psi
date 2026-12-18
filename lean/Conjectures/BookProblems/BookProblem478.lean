import Mathlib

/-!
Use the product of initial segments of successively larger regular cardinals.
Allow a coordinate to reach its upper endpoint at only finitely many places.
A set of distinct real tags is assigned so as to meet all compact sets
with uncountable tag projection; the projection onto the ordinal sequences
remains onto. Decreasing tails of a small increasing cover then contradict
compactness on a single closed box and second countability of the tag space.
-/

section
open Set Cardinal Ordinal Order Topology Filter
noncomputable section
namespace LL478

abbrev A := (Cardinal.aleph Ordinal.omega0 : Cardinal.{0}).ord.ToType
local instance ta : TopologicalSpace A := Preorder.topology A
local instance ao : OrderTopology A := ⟨rfl⟩

abbrev wCard : Cardinal.{0} := aleph omega0
def cut (n : ℕ) : Cardinal.{0} := Order.succ (aleph n)

lemma cut_lt (n : ℕ) : cut n < wCard := by
  rw [cut,succ_aleph,aleph_lt_aleph]
  simpa only [Nat.cast_add,Nat.cast_one] using natCast_lt_omega0 (n+1)

lemma cut_reg (n : ℕ) : (cut n).IsRegular := isRegular_succ (aleph0_le_aleph _)

lemma cut_unc (n : ℕ) : aleph0 < cut n :=
  (aleph0_le_aleph _).trans_lt (Order.lt_succ _)

lemma cut_large {k : Cardinal.{0}} (hk : k < wCard) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → k < cut n := by
  unfold wCard at hk
  rw [aleph_limit isSuccLimit_omega0] at hk
  have hb : BddAbove (Set.range (fun i : Set.Iio omega0.{0} => aleph (i:Ordinal))) := by
    refine ⟨wCard,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (aleph_lt_aleph.mpr i.prop).le
  have : Nonempty (Set.Iio omega0.{0}) := ⟨⟨((0:ℕ) : Ordinal.{0}),natCast_lt_omega0 0⟩⟩
  obtain ⟨i, hi⟩ := (lt_ciSup_iff hb).mp hk
  obtain ⟨m,hm⟩ := lt_omega0.mp i.prop
  rw [hm] at hi
  refine ⟨m,?_⟩
  intro n hn
  exact (hi.trans_le (aleph_le_aleph.mpr (by exact_mod_cast hn))).trans (Order.lt_succ _)

def p (n : ℕ) : A := Ordinal.ToType.mk ⟨(cut n).ord,ord_lt_ord.mpr (cut_lt n)⟩

lemma p_bound (n : ℕ) (s : Set A) (hs : Cardinal.mk s < cut n) (hl : s ⊆ Iio (p n)) :
    ∃ y < p n, ∀ x ∈ s, x < y := by
  let f : s → Ordinal.{0} := fun i => (Ordinal.ToType.mk.symm i.val).val
  have hf (i : s) : f i < (cut n).ord := by
    have q : i.val < p n := hl i.prop
    have t := Ordinal.ToType.mk.symm.strictMono q
    rw [p,OrderIso.symm_apply_apply] at t
    exact t
  have hb := Ordinal.iSup_add_one_lt_of_lt_cof
    (a:=(cut n).ord) (by rwa [(cut_reg n).cof_ord]) hf
  let y : Set.Iio wCard.ord := ⟨_,hb.trans (ord_lt_ord.mpr (cut_lt n))⟩
  refine ⟨Ordinal.ToType.mk y,Ordinal.ToType.mk.lt_iff_lt.mpr hb,?_⟩
  intro x hx
  rw [← OrderIso.symm_apply_lt]
  exact Ordinal.lt_iSup_add_one f ⟨x,hx⟩

lemma ic_compact (y : A) : IsCompact (Iic y) := by
  let : Bot A := ⟨Ordinal.ToType.mk ⟨0,ord_pos.mpr (by
    exact lt_of_lt_of_le aleph0_pos (aleph0_le_aleph _))⟩⟩
  let : OrderBot A := ⟨fun x => by
      refine Ordinal.ToType.mk.symm.le_iff_le.mp ?_
      change Ordinal.ToType.mk.symm (Ordinal.ToType.mk _) ≤ _
      rw [OrderIso.symm_apply_apply]
      exact (bot_le : (0:Ordinal.{0}) ≤ (Ordinal.ToType.mk.symm x).val)⟩
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot A
  simpa using (isCompact_Icc (a:=(⊥:A)) (b:=y))

def arena : Set (ℕ → A) :=
  {x | (∀ n, x n ≤ p n) ∧ ∃ m : ℕ, ∀ n, m ≤ n → x n < p n}

lemma reaches {J : Type} [LinearOrder J]
    (hJ : ∀ s : Set J, s.Countable → ∃ j : J, ∀ i ∈ s, i < j)
    (m : J → ℕ) : ∃ v : ℕ, ∀ j : J, ∃ i, j ≤ i ∧ m i = v := by
  by_contra! h
  choose j hj using h
  obtain ⟨w,hw⟩ := hJ (range j) (countable_range _)
  exact hj (m w) w (hw (j (m w)) (mem_range_self _)).le rfl

lemma compact_tails (X : Set ((ℕ → A) × unitInterval)) (hp : X ⊆ arena ×ˢ Set.univ)
    {J : Type} [LinearOrder J] (hs : Cardinal.mk J < aleph omega0)
    (hJ : ∀ s : Set J, s.Countable → ∃ j : J, ∀ i ∈ s, i < j)
    (f : J → X) : ∃ L : Set (ℕ → A), IsCompact L ∧ L ⊆ arena ∧
      ∀ j, ∃ i, j ≤ i ∧ (f i).val.1 ∈ L := by
  let g : J → ℕ → A := fun i => (f i).val.1
  have hg (i : J) : g i ∈ arena := (hp (f i).prop).1
  choose m hm using fun i => (hg i).2
  obtain ⟨v,hv⟩ := reaches hJ m
  obtain ⟨u,hu⟩ := cut_large hs
  let w := max u v
  have hseg (n : ℕ) : ∃ y : A, y ≤ p n ∧ (w ≤ n → y < p n) ∧
      ∀ i : J, m i = v → g i n ≤ y := by
    by_cases hn : w ≤ n
    · let s : Set A := range (fun i => g i n) ∩ Iio (p n)
      have hsn : Cardinal.mk s < cut n :=
        ((Cardinal.mk_le_mk_of_subset (show s ⊆ range (fun i => g i n) from inter_subset_left)).trans Cardinal.mk_range_le).trans_lt
          (hu n ((le_max_left _ _).trans hn))
      obtain ⟨y,hy,h⟩ := p_bound n s hsn inter_subset_right
      refine ⟨y,hy.le,fun _ => hy,fun i hi => (h _ ⟨mem_range_self i,hm i n ?_⟩).le⟩
      rw [hi]; exact (le_max_right _ _).trans hn
    · exact ⟨p n,le_rfl,fun h => (hn h).elim,fun i _ => (hg i).1 n⟩
  choose y hy hb h using hseg
  refine ⟨Set.univ.pi (fun n => Set.Iic (y n)),isCompact_univ_pi (fun n => ic_compact _),?_,?_⟩
  · intro x hx
    exact ⟨fun n => (hx n trivial).trans (hy n),w,fun n hn => (hx n trivial).trans_lt (hb n hn)⟩
  · intro j
    obtain ⟨i,hij,hi⟩ := hv j
    exact ⟨i,hij,fun n _ => h n i hi⟩

end LL478
end
end

section
open Set TopologicalSpace Cardinal

namespace LL478

theorem perfect_projection {K : Type} [TopologicalSpace K] [T2Space K]
    (C : Set (K × unitInterval)) (hC : IsCompact C) (hs : ¬ (Prod.snd '' C).Countable) :
    ∃ E : Set (K × unitInterval), E.Countable ∧ closure E ⊆ C ∧
      Cardinal.mk (Prod.snd '' closure E) = Cardinal.continuum := by
  obtain ⟨t, htc, ht, hcl⟩ := exists_countable_dense_subset (Prod.snd '' C)
  have hx : ∀ y : t, ∃ x ∈ C, x.2 = y.val := fun y => ht y.property
  choose x hx hxy using hx
  let : Countable t := htc
  have hEC : closure (range x) ⊆ C := by
    apply closure_minimal _ hC.isClosed
    rintro _ ⟨y, rfl⟩
    exact hx y
  refine ⟨range x, countable_range x, hEC, le_antisymm ?_ ?_⟩
  · exact (mk_set_le _).trans_eq mk_unitInterval
  have hcp : IsClosed (Prod.snd '' closure (range x)) :=
    ((hC.of_isClosed_subset isClosed_closure hEC).image continuous_snd).isClosed
  have hcov : Prod.snd '' C ⊆ Prod.snd '' closure (range x) := by
    apply hcl.trans
    apply closure_minimal _ hcp
    intro y hy
    exact ⟨x ⟨y, hy⟩, subset_closure (mem_range_self _), hxy ⟨y, hy⟩⟩
  obtain ⟨f, hf, _, hfi⟩ := (hC.image continuous_snd).isClosed.exists_nat_bool_injection_of_not_countable hs
  let g : (ℕ → Bool) → ↥(Prod.snd '' closure (range x)) :=
    fun a => ⟨f a, hcov (hf (mem_range_self a))⟩
  have hi : Function.Injective g := fun _ _ he => hfi (congrArg Subtype.val he)
  have h := mk_le_of_injective hi
  rw [← power_def, mk_bool, mk_nat, two_power_aleph0] at h
  exact h

theorem fiber_uncount {K : Type} (y : K) :
    ¬ (Prod.snd '' (({y} : Set K) ×ˢ (Set.univ : Set unitInterval))).Countable := by
  rw [Set.snd_image_prod (singleton_nonempty y), ← Cardinal.le_aleph0_iff_set_countable,
    mk_univ, mk_unitInterval]
  exact not_le_of_gt aleph0_lt_continuum

end LL478
end

section
noncomputable section
namespace LL478
open Set
open scoped Cardinal

theorem labeled_choice {ι A B : Type} (c : Cardinal) (hi : #ι ≤ c) (S : ι → Set A)
    (f : A → B) (hS : ∀ i : ι, c ≤ #(f '' S i)) :
    ∃ d : ι → A, (∀ i, d i ∈ S i) ∧ Function.Injective (f ∘ d) := by
  classical
  let o := (Cardinal.mk ι).ord
  let J := o.ToType
  have hJ : #J = #ι := Cardinal.mk_ord_toType _
  let e : J ≃ ι := Cardinal.eq.mp hJ |>.some
  have hinitial (j : J) : #(Iio j) < c := by
    have hh : (Cardinal.mk J).ord = Ordinal.type (fun x y : J => x < y) := by
      rw [hJ]
      exact (Ordinal.type_toType o).symm
    exact (Cardinal.mk_Iio_lt j hh).trans_le (hJ ▸ hi)
  have fresh (j : J) (p : ∀ i : J, i < j → A) :
      ∃ a : A, a ∈ S (e j) ∧ ∀ i : J, ∀ h : i < j, f a ≠ f (p i h) := by
    let used := Set.range (fun i : Iio j => f (p i.val i.property))
    have hs : Cardinal.mk used < c := Cardinal.mk_range_le.trans_lt (hinitial j)
    have hns : ¬(f '' S (e j) ⊆ used) := fun hh =>
      (not_le_of_gt hs) ((hS (e j)).trans (Cardinal.mk_le_mk_of_subset hh))
    obtain ⟨a',ha',hnot⟩ := not_subset.mp hns
    obtain ⟨a,ha,rfl⟩ := ha'
    exact ⟨a,ha,fun i h hi => hnot ⟨⟨i,h⟩,hi.symm⟩⟩
  let step := fun (j : J) (p : ∀ i : J, i < j → A) => (fresh j p).choose
  let g : J → A := wellFounded_lt.fix step
  have equ (j : J) : g j = step j (fun i _ => g i) := wellFounded_lt.fix_eq step j
  have hg (j : J) : g j ∈ S (e j) ∧ ∀ i : J, i<j → f (g j) ≠ f (g i) := by
    rw [equ j]
    exact (fresh j (fun i _ => g i)).choose_spec
  let d := g ∘ e.symm
  refine ⟨d,fun i => ?_,?_⟩
  · simpa only [d,Function.comp_apply, Equiv.apply_symm_apply] using (hg (e.symm i)).1
  intro i j h
  apply e.symm.injective
  rcases lt_trichotomy (e.symm i) (e.symm j) with hij | hij | hij
  · exact ((hg (e.symm j)).2 _ hij h.symm).elim
  · exact hij
  · exact ((hg (e.symm i)).2 _ hij h).elim

end LL478
end
end

section
noncomputable section
namespace LL478
open Set
open scoped Cardinal

theorem bern {K : Type} [TopologicalSpace K] [T2Space K] (Y : Set K)
    (hk : Cardinal.mk K ≤ Cardinal.continuum) :
    ∃ X : Set (K × unitInterval), X ⊆ Y ×ˢ Set.univ ∧ Set.InjOn Prod.snd X ∧
      (∀ y ∈ Y, ∃ i : unitInterval, (y,i) ∈ X) ∧
      (∀ C : Set (K×unitInterval), IsCompact C → C ⊆ Y ×ˢ Set.univ →
        ¬ (Prod.snd '' C).Countable → (X ∩ C).Nonempty) := by
  classical
  let Z := K × unitInterval
  have hZ : #Z ≤ Cardinal.continuum := by
    dsimp [Z]
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_unitInterval]
    calc
      _ ≤ Cardinal.continuum * Cardinal.continuum := by gcongr
      _ = _ := Cardinal.continuum_mul_self
  let T := {s : ℕ → Z // closure (range s) ⊆ Y ×ˢ univ ∧
    #(Prod.snd '' closure (range s)) = Cardinal.continuum}
  have hSeq : #(ℕ → Z) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat, ← Cardinal.continuum_power_aleph0]
    exact Cardinal.power_le_power_right hZ
  have hT : #T ≤ Cardinal.continuum := (Cardinal.mk_subtype_le _).trans hSeq
  let S := fun s : T => closure (range s.val)
  have hS (s : T) : Cardinal.continuum ≤ #(Prod.snd '' S s) := le_of_eq s.property.2.symm
  obtain ⟨d,hd,hdi⟩ := labeled_choice Cardinal.continuum hT S Prod.snd hS
  let X := range d
  have hmeet (C : Set Z) (hC : IsCompact C) (hCY : C ⊆ Y ×ˢ univ)
      (hCu : ¬(Prod.snd '' C).Countable) : (X ∩ C).Nonempty := by
    obtain ⟨E,he,hEC,hI⟩ := perfect_projection C hC hCu
    have hnE : E.Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh, closure_empty, image_empty] at hI
      simp at hI
      exact Cardinal.continuum_ne_zero hI.symm
    obtain ⟨s,heq⟩ := he.exists_eq_range hnE
    let j : T := ⟨s,by rw [← heq]; exact ⟨hEC.trans hCY,hI⟩⟩
    exact ⟨d j,mem_range_self j,hEC (by simpa only [S,j,← heq] using hd j)⟩
  refine ⟨X,?_,?_,?_,hmeet⟩
  · rintro x ⟨j,rfl⟩
    exact j.property.1 (hd j)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
    exact congrArg d (hdi he)
  · intro y hy
    let C : Set Z := ({y} : Set K) ×ˢ (univ : Set unitInterval)
    have hc : IsCompact C := isCompact_singleton.prod isCompact_univ
    have hcy : C ⊆ Y ×ˢ univ := prod_mono (singleton_subset_iff.mpr hy) Subset.rfl
    obtain ⟨⟨z,i⟩,hxi,hci⟩ := hmeet C hc hcy (fiber_uncount y)
    have hyz : z=y := hci.1
    exact ⟨i, hyz ▸ hxi⟩

end LL478
end
end

section
namespace LL478
open Set

theorem tag_gdelta {K : Type} [TopologicalSpace K] (X : Set (K × unitInterval))
    (hi : Set.InjOn Prod.snd X) : ∀ x : X, IsGδ ({x} : Set X) := by
  intro x
  let f : X → unitInterval := fun z => z.val.2
  have hcont : Continuous f := continuous_snd.comp continuous_subtype_val
  have hfi : Function.Injective f := fun z w h => Subtype.ext (hi z.property w.property h)
  have he : f ⁻¹' ({f x} : Set unitInterval) = {x} := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,hfi.eq_iff]
  rw [← he]
  exact (Set.finite_singleton (f x)).isGδ.preimage hcont

end LL478
end

section
open Set

namespace LL478

theorem notL {A : Type} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
    (p : ℕ → A)
    (hp : ∀ n (s : Set A), s.Countable → s ⊆ Set.Iio (p n) → ∃ y < p n, ∀ x ∈ s, x < y)
    (X : Set ((ℕ → A) × unitInterval))
    (hx : ∀ q ∈ X, ∃ n, q.1 n < p n)
    (hs : ∀ y : ℕ → A, (∀ n, y n < p n) → ∃ r, (y,r) ∈ X) : ¬ LindelofSpace X := by
  intro hL
  let I := {w : ℕ × A // w.2 < p w.1}
  let U : I → Set X := fun i => {q | q.val.1 i.val.1 < i.val.2}
  have ho : ∀ i, IsOpen (U i) := by
    intro i
    exact isOpen_lt ((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))
      continuous_const
  have hc : (univ : Set X) ⊆ ⋃ i, U i := by
    intro q _
    obtain ⟨n, hn⟩ := hx _ q.property
    obtain ⟨z, hz, hz'⟩ := hp n {q.val.1 n} (countable_singleton _)
      (singleton_subset_iff.mpr hn)
    exact mem_iUnion.mpr ⟨⟨(n,z),hz⟩, hz' _ rfl⟩
  obtain ⟨c, hcc, hcov⟩ := isLindelof_univ.elim_countable_subcover U ho hc
  have h₀ : ∀ n, ∃ y < p n, ∀ i ∈ c, i.val.1 = n → i.val.2 < y := by
    intro n
    let s := (fun i : I => i.val.2) '' {i ∈ c | i.val.1 = n}
    have hs₀ : s.Countable := (hcc.mono (sep_subset _ _)).image _
    have hs₁ : s ⊆ Iio (p n) := by
      rintro _ ⟨i, ⟨_, rfl⟩, rfl⟩
      exact i.property
    obtain ⟨y, hy, hy'⟩ := hp n s hs₀ hs₁
    exact ⟨y,hy,fun i hi hin => hy' _ ⟨i, ⟨hi,hin⟩, rfl⟩⟩
  choose y hy hupper using h₀
  obtain ⟨r, hr⟩ := hs y hy
  obtain ⟨i, hic, hi⟩ := mem_iUnion₂.mp (hcov (mem_univ (⟨(y,r),hr⟩ : X)))
  exact (not_lt_of_ge (hupper _ i hic rfl).le) hi

end LL478
end

section
open Set TopologicalSpace

namespace LL478

theorem cluster {K J : Type} [TopologicalSpace K] [T2Space K] [LinearOrder J]
    (hJ : ∀ s : Set J, s.Countable → ∃ j : J, ∀ i ∈ s, i < j)
    (L : Set K) (hL : IsCompact L) (f : J → K × unitInterval)
    (hf : ∀ j, (f j).1 ∈ L)
    (hs : ∀ r : unitInterval, ∃ j : J, ∀ i, j ≤ i → (f i).2 ≠ r) :
    ∃ C : Set (K × unitInterval), IsCompact C ∧ C ⊆ L ×ˢ Set.univ ∧
      ¬ (Prod.snd '' C).Countable ∧ ∀ j : J, C ⊆ closure (f '' Set.Ici j) := by
  obtain ⟨j₀, _⟩ := hJ ∅ countable_empty
  have : Nonempty J := ⟨j₀⟩
  let D : J → Set (K × unitInterval) := fun j => closure (f '' Set.Ici j)
  have hDc : ∀ j, IsClosed (D j) := fun _ => isClosed_closure
  have hD : ∀ j, D j ⊆ L ×ˢ Set.univ := by
    intro j
    apply closure_minimal _ (hL.isClosed.prod isClosed_univ)
    rintro _ ⟨i, _, rfl⟩
    exact ⟨hf i, mem_univ _⟩
  have hDK : ∀ j, IsCompact (D j) := fun j =>
    (hL.prod isCompact_univ).of_isClosed_subset (hDc j) (hD j)
  have hanti : Antitone D := fun _ _ h => closure_mono (image_mono (Ici_subset_Ici.mpr h))
  let C := ⋂ j, D j
  have hC : C ⊆ L ×ˢ Set.univ := (iInter_subset D j₀).trans (hD j₀)
  refine ⟨C, (hL.prod isCompact_univ).of_isClosed_subset (isClosed_iInter hDc) hC,
    hC, ?_, fun j => iInter_subset D j⟩
  intro hct
  let T : J → Set unitInterval := fun j => Prod.snd '' D j
  have hTc : ∀ j, IsClosed (T j) := fun j => ((hDK j).image continuous_snd).isClosed
  have hlim : (⋂ j, T j) ⊆ Prod.snd '' C := by
    intro y hy
    let V := {p : K × unitInterval | p.2 = y}
    have hV : IsClosed V := isClosed_eq continuous_snd continuous_const
    have hne : ∀ j, (D j ∩ V).Nonempty := by
      intro j
      obtain ⟨p, hp, hp'⟩ := mem_iInter.mp hy j
      exact ⟨p, hp, hp'⟩
    have hdir : Directed (· ⊇ ·) (fun j => D j ∩ V) := by
      intro i j
      refine ⟨max i j, ?_, ?_⟩
      · exact fun _ hh => ⟨hanti (le_max_left i j) hh.1, hh.2⟩
      · exact fun _ hh => ⟨hanti (le_max_right i j) hh.1, hh.2⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ hdir hne (fun j => (hDK j).inter_right hV) (fun j => (hDc j).inter hV)
    exact ⟨p, mem_iInter.mpr (fun j => (mem_iInter.mp hp j).1), (mem_iInter.mp hp j₀).2⟩
  obtain ⟨s, hsc, heq⟩ := isOpen_iUnion_countable (fun j => (T j)ᶜ)
    (fun j => (hTc j).isOpen_compl)
  choose g hg using hs
  obtain ⟨i, hi⟩ := hJ (s ∪ g '' (Prod.snd '' C)) (hsc.union (hct.image g))
  have hpi : (f i).2 ∈ Prod.snd '' C := by
    apply hlim
    refine mem_iInter.mpr fun j => ?_
    by_contra hc
    have hout : (f i).2 ∈ ⋃ k, (T k)ᶜ := mem_iUnion.mpr ⟨j, hc⟩
    rw [← heq] at hout
    obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.mp hout
    exact hk' ⟨f i, subset_closure ⟨i, (hi k (Or.inl hk)).le, rfl⟩, rfl⟩
  exact hg _ i (hi _ (Or.inr (mem_image_of_mem g hpi))).le rfl

end LL478
end

section
namespace LL478
open Cardinal TopologicalSpace
private lemma basisBound {Y : Type} [t : TopologicalSpace Y] {S : Set (Set Y)}
    (he : t = generateFrom S) (hc : #S ≤ aleph Ordinal.omega0) :
    ∃ B : Set (Set Y), IsTopologicalBasis B ∧ #B ≤ aleph Ordinal.omega0 := by
  classical
  have hf : #(Finset S) ≤ aleph Ordinal.omega0 := by
    rcases finite_or_infinite S with h|h
    · exact (mk_le_aleph0_iff.mpr (by infer_instance)).trans (aleph0_le_aleph _)
    · rw [mk_finset_of_infinite]
      exact hc
  let D := {f : Set (Set Y) | f.Finite ∧ f ⊆ S}
  let m : D → Finset S := fun f =>
    (f.2.1.preimage (Set.injOn_of_injective Subtype.val_injective)).toFinset
  have hi : Function.Injective m := by
    intro f g h
    apply Subtype.ext
    ext u
    by_cases hu : u ∈ S
    · simpa [m] using (show (⟨u,hu⟩:S) ∈ m f ↔ (⟨u,hu⟩:S) ∈ m g by rw [h])
    · exact iff_of_false (fun hf => hu (f.2.2 hf)) (fun hg => hu (g.2.2 hg))
  exact ⟨_,isTopologicalBasis_of_subbasis he,
    mk_image_le.trans ((mk_le_of_injective hi).trans hf)⟩
private lemma piBasisBound {A : Type} [ta : TopologicalSpace A] [LinearOrder A]
    [OrderTopology A] (ha : #A ≤ aleph Ordinal.omega0) :
    ∃ B : Set (Set (ℕ → A)), IsTopologicalBasis B ∧ #B ≤ aleph Ordinal.omega0 := by
  let S : Set (Set A) := {s | ∃ a, s = Set.Ioi a ∨ s = Set.Iio a}
  have hs : #S ≤ aleph Ordinal.omega0 := by
    have hh : S ⊆ Set.range Set.Ioi ∪ Set.range Set.Iio := by
      rintro s ⟨a,rfl|rfl⟩
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr ⟨a,rfl⟩
    exact (mk_le_mk_of_subset hh).trans ((mk_union_le _ _).trans
      ((add_le_add (mk_range_le.trans ha) (mk_range_le.trans ha)).trans
        (add_eq_self (aleph0_le_aleph _)).le))
  let B : ℕ → Set (Set (ℕ → A)) := fun n => Set.preimage (fun f : ℕ → A => f n) '' S
  have hc : #(⋃ n, B n) ≤ aleph Ordinal.omega0 := by
    have hsup : (⨆ n, #(B n)) ≤ aleph Ordinal.omega0 :=
      ciSup_le (fun n => (show #(B n) ≤ #S from mk_image_le).trans hs)
    exact (mk_iUnion_le B).trans ((mul_le_mul' (mk_nat.le.trans (aleph0_le_aleph _)) hsup).trans
      (mul_eq_self (aleph0_le_aleph _)).le)
  apply basisBound _ hc
  change (⨅ n, induced (fun f : ℕ → A => f n) ta) = _
  rw [generateFrom_iUnion]
  apply iInf_congr
  intro n
  exact congrArg (induced (fun f : ℕ → A => f n))
    (OrderTopology.topology_eq_generate_intervals (α:=A)) |>.trans induced_generateFrom_eq

private lemma subBasisBound {A : Type} [LinearOrder A] [TopologicalSpace A]
    [OrderTopology A] (ha : #A ≤ aleph Ordinal.omega0)
    (X : Set ((ℕ → A) × unitInterval)) :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B ≤ aleph Ordinal.omega0 := by
  obtain ⟨B,hB,hc⟩ := piBasisBound ha
  have hd := (mk_le_aleph0_iff.mpr
    (Set.countable_coe_iff.mpr (countable_countableBasis unitInterval))).trans (aleph0_le_aleph Ordinal.omega0)
  exact ⟨_,isTopologicalBasis_subtype (hB.prod (isBasis_countableBasis unitInterval)) (fun x => x ∈ X),
    mk_image_le.trans (mk_image2_le.trans ((mul_le_mul' hc hd).trans
      (mul_eq_self (aleph0_le_aleph _)).le))⟩
private lemma cof_weight {Y J : Type} [TopologicalSpace Y] [LinearOrder J]
    {B : Set (Set Y)} (hb : IsTopologicalBasis B) (hcard : #B ≤ aleph Ordinal.omega0)
    (U : J → Set Y) (hu : Monotone U) (ho : ∀ i, IsOpen (U i)) (hc : (⋃ i, U i) = Set.univ)
    (hn : ¬∃ s : Set J, s.Countable ∧ (⋃ i ∈ s, U i) = Set.univ) :
    Order.cof J ≤ aleph Ordinal.omega0 := by
  classical
  let V := {s : Set Y | s ∈ B ∧ ∃ i, s ⊆ U i}
  choose f hf using (fun s : V => s.2.2)
  have he : ∀ y : Y, ∃ s : V, y ∈ U (f s) := by
    intro y
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show y ∈ ⋃ i, U i by rw [hc];trivial)
    obtain ⟨s,hs,hy,hsub⟩ := hb.exists_subset_of_mem_open hi (ho i)
    exact ⟨⟨s,hs,i,hsub⟩, hf ⟨s,hs,i,hsub⟩ hy⟩
  have hco : IsCofinal (Set.range f) := by
    intro j
    by_contra hh
    apply hn
    refine ⟨{j},Set.countable_singleton j,Set.eq_univ_of_forall ?_⟩
    intro y
    obtain ⟨s,hs⟩ := he y
    have hle : f s ≤ j := le_of_not_ge (fun h => hh ⟨f s,Set.mem_range_self _,h⟩)
    exact Set.mem_iUnion₂.mpr ⟨j,rfl,hu hle hs⟩
  exact (Order.cof_le hco).trans (mk_range_le.trans
    ((mk_le_mk_of_subset (show V ⊆ B from fun _ h => h.1)).trans hcard))

private lemma cof_ord_line (J : Type) [LinearOrder J] :
    (Order.cof J).ord.cof = Order.cof J := by
  let S : Set J := {a | ∀ b, WellOrderingRel b a → b < a}
  let : WellFounded (@WellOrderingRel J) := IsWellOrder.wf
  have hs : IsCofinal S := isCofinal_setOfPred_imp_lt _
  have hsub : Subrelation (fun a b : S => a < b) (InvImage WellOrderingRel Subtype.val) := by
    intro a b hab
    rcases trichotomous_of WellOrderingRel a.val b.val with h|h|h
    · exact h
    · exact absurd h (ne_of_lt (show a.val < b.val from hab))
    · exact absurd (a.property b.val h) (not_lt_of_ge (show a.val ≤ b.val from hab.le))
  let : WellFoundedLT S := hsub.wf (InvImage.wf _ (IsWellOrder.wf (r:=WellOrderingRel)))
  rw [← Order.cof_eq_of_isCofinal hs]
  exact Order.cof_ord_cof S

theorem small_cover {A J : Type} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
    [LinearOrder J] (ha : Cardinal.mk A ≤ Cardinal.aleph Ordinal.omega0)
    (X : Set ((ℕ → A) × unitInterval)) (U : J → Set X) (hu : Monotone U)
    (ho : ∀ i, IsOpen (U i)) (hc : (⋃ i, U i) = Set.univ)
    (hn : ¬∃ s : Set J, s.Countable ∧ (⋃ i ∈ s, U i) = Set.univ) :
    ∃ s : Set J, Cardinal.mk s < Cardinal.aleph Ordinal.omega0 ∧ ∀ j, ∃ i ∈ s, j ≤ i := by
  obtain ⟨B,hB,hcB⟩ := subBasisBound ha X
  have hle := cof_weight hB hcB U hu ho hc hn
  obtain ⟨s,hs,he⟩ := Order.exists_cof_eq J
  refine ⟨s,he.trans_lt (hle.lt_of_ne ?_),hs⟩
  intro h
  have heq := cof_ord_line J
  rw [h] at heq
  exact isSingular_aleph_omega0.cof_ord_ne heq

end LL478
end

section
open Set

namespace LL478

theorem glue_aux {A : Type} [TopologicalSpace A] [T2Space A]
    (Y : Set (ℕ → A)) (X : Set ((ℕ → A) × unitInterval)) (hs : Set.InjOn Prod.snd X)
    (hit : ∀ C : Set ((ℕ → A) × unitInterval), IsCompact C → C ⊆ Y ×ˢ Set.univ →
      ¬ (Prod.snd '' C).Countable → (X ∩ C).Nonempty)
    {J : Type} [LinearOrder J]
    (hj : ∀ s : Set J, s.Countable → ∃ j : J, ∀ i ∈ s, i < j)
    (hb : ∀ f : J → X, ∃ L : Set (ℕ → A), IsCompact L ∧ L ⊆ Y ∧
      ∀ j, ∃ i, j ≤ i ∧ (f i).val.1 ∈ L)
    (U : J → Set X) (hm : Monotone U) (ho : ∀ i, IsOpen (U i))
    (hu : (⋃ i, U i) = Set.univ) : ∃ i, U i = Set.univ := by
  by_contra! h
  have hmiss : ∀ i, ∃ x : X, x ∉ U i := by
    intro i
    by_contra! hh
    exact h i (eq_univ_of_forall hh)
  choose f hf using hmiss
  obtain ⟨L, hL, hLY, hfL⟩ := hb f
  choose g hg hgL using hfL
  let p : J → (ℕ → A) × unitInterval := fun i => (f (g i)).val
  have hpX (i : J) : p i ∈ X := (f (g i)).property
  have eventual (r : unitInterval) : ∃ j, ∀ i, j ≤ i → (p i).2 ≠ r := by
    by_cases he : ∃ i, (p i).2 = r
    · obtain ⟨k, hk⟩ := he
      obtain ⟨j, hjk⟩ := mem_iUnion.mp (show f (g k) ∈ ⋃ i, U i by rw [hu]; exact mem_univ _)
      refine ⟨j, fun i hji hi => hf (g i) ?_⟩
      have heq : f (g i) = f (g k) := Subtype.ext (hs (hpX i) (hpX k) (hi.trans hk.symm))
      rw [heq]
      exact hm (hji.trans (hg i)) hjk
    · obtain ⟨j, _⟩ := hj ∅ countable_empty
      exact ⟨j, fun i _ h => he ⟨i, h⟩⟩
  obtain ⟨C, hc, hC, hpc, sub⟩ := cluster hj L hL p hgL eventual
  obtain ⟨x, hx, hxC⟩ := hit C hc (hC.trans (Set.prod_mono hLY (Subset.refl _))) hpc
  obtain ⟨j, hjx⟩ := mem_iUnion.mp (show (⟨x, hx⟩ : X) ∈ ⋃ i, U i by rw [hu]; exact mem_univ _)
  obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp (ho j)
  rw [← hVU] at hjx
  obtain ⟨y, hy, ⟨i, hi, rfl⟩⟩ := mem_closure_iff.mp (sub j hxC) V hVo hjx
  have hmem : f (g i) ∈ U j := by
    rw [← hVU]
    exact hy
  exact hf (g i) (hm ((show j ≤ i from hi).trans (hg i)) hmem)

theorem cover_glue {A : Type} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
    (ha : Cardinal.mk A ≤ Cardinal.aleph Ordinal.omega0) (Y : Set (ℕ → A))
    (X : Set ((ℕ → A) × unitInterval)) (hs : Set.InjOn Prod.snd X)
    (hit : ∀ C : Set ((ℕ → A) × unitInterval), IsCompact C → C ⊆ Y ×ˢ Set.univ →
      ¬ (Prod.snd '' C).Countable → (X ∩ C).Nonempty)
    (bound : ∀ {J : Type} [LinearOrder J], Cardinal.mk J < Cardinal.aleph Ordinal.omega0 →
      (∀ s : Set J, s.Countable → ∃ j : J, ∀ i ∈ s, i < j) →
      ∀ f : J → X, ∃ L : Set (ℕ → A), IsCompact L ∧ L ⊆ Y ∧
        ∀ j, ∃ i, j ≤ i ∧ (f i).val.1 ∈ L) :
    ∀ (κ : Cardinal.{0}) (U : κ.ord.ToType → Set X), Monotone U → (∀ i, IsOpen (U i)) →
      (⋃ i, U i) = Set.univ → ∃ s : Set κ.ord.ToType, s.Countable ∧ (⋃ i ∈ s, U i) = Set.univ := by
  intro κ U hu ho hc
  by_contra hn
  obtain ⟨s, hsκ, hco⟩ := small_cover ha X U hu ho hc hn
  let V : s → Set X := fun j => U j.val
  have hV : (⋃ j, V j) = Set.univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i by rw [hc]; exact mem_univ x)
    obtain ⟨i, hi, hji⟩ := hco j
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hu hji hj⟩
  have hj : ∀ t : Set s, t.Countable → ∃ j : s, ∀ i ∈ t, i < j := by
    intro t ht
    by_contra! he
    apply hn
    refine ⟨Subtype.val '' t, ht.image _, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨j, hx⟩ := mem_iUnion.mp (show x ∈ ⋃ i, V i by rw [hV]; exact mem_univ x)
    obtain ⟨i, hi, hji⟩ := he j
    exact mem_iUnion₂.mpr ⟨i.val, mem_image_of_mem _ hi, hu (show j.val ≤ i.val from hji) hx⟩
  obtain ⟨i, hi⟩ := glue_aux Y X hs hit hj (bound hsκ hj) V (fun _ _ h => hu h)
    (fun j => ho j.val) hV
  exact hn ⟨{i.val}, countable_singleton _, by simpa only [biUnion_singleton] using hi⟩

end LL478
end

section
open LL478
open Set Cardinal Ordinal


theorem Conjectures.BookProblems.BookProblem478 : by
  classical
  exact
    (((Cardinal.aleph Ordinal.omega0) : Cardinal.{0}) < Cardinal.continuum) →
          ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ (∀ x : X, IsGδ ({x} : Set X)) ∧
            (∀ (κ : Cardinal.{0}) (U : κ.ord.ToType → Set (X)), Monotone U → (∀ i, IsOpen (U i)) →
        (⋃ i, U i) = Set.univ → ∃ s : Set κ.ord.ToType, s.Countable ∧ (⋃ i ∈ s, U i) = Set.univ) ∧ ¬ LindelofSpace X := by
  intro h
  let : TopologicalSpace A := LL478.ta
  let : OrderTopology A := LL478.ao
  have he : Cardinal.mk A = wCard := Cardinal.mk_ord_toType _
  have hk : Cardinal.mk (ℕ → A) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,he,Cardinal.mk_nat]
    exact (Cardinal.power_le_power_right h.le).trans (Cardinal.continuum_power_aleph0.le)
  obtain ⟨X,hX,hi,hs,hit⟩ := bern arena hk
  refine ⟨X,inferInstance,inferInstance,tag_gdelta X hi,?_,?_⟩
  · exact cover_glue he.le arena X hi hit (fun {J} [LinearOrder J] hJ hj f => compact_tails X hX hJ hj f)
  · refine notL p ?_ X ?_ ?_
    · intro n s hc
      exact p_bound n s ((Cardinal.le_aleph0_iff_set_countable.mpr hc).trans_lt (cut_unc n))
    · intro q hq
      obtain ⟨m,hm⟩ := (hX hq).1.2
      exact ⟨m,hm _ le_rfl⟩
    · exact fun y h => hs y ⟨fun n => (h n).le,0,fun n _ => h n⟩
end
