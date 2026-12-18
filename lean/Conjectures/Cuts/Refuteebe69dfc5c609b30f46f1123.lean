import Mathlib

/- Statement adapted from The Formal Conjectures Authors,
   FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean,
   OpenProblemsInTopologyII.Chapter17.problem_391 (Apache-2.0).
   See also V. Gutev, arXiv:2606.01431, Question 5.

   Split the nonnegative ray into two layers. A lower point has left
   neighborhoods in its own layer only; an upper point sees both
   layers strictly to its right. The cuts after lower points are clopen,
   and every nonempty closed set has a least point. To prove continuity
   of the least-point selector, cut just beyond the selected point and
   require the set to hit the cut while avoiding its part outside the
   target open set. No nonempty clopen set lies inside the positive
   lower layer. Every continuous selector on the whole space avoids
   that layer: adjoining one point cannot change its value on a closed
   superset of the complement, and finite sets are Vietoris dense.
-/


open Set Topology
open scoped NNReal
namespace Split391
inductive D where
  | lo (r : ℝ≥0)
  | hi (r : ℝ≥0)

open D

def coord : D → ℝ≥0
  | lo x => x
  | hi x => x

instance : Infinite D := Infinite.of_injective lo (fun _ _ h => D.lo.inj h)

def sides (S : Set D) : Prop :=
  (∀ r, lo r ∈ S → 0 < r → ∃ l < r, ∀ x, l < x → x ≤ r → lo x ∈ S) ∧
  (∀ r, hi r ∈ S → ∃ u > r, ∀ x, r < x → x < u → lo x ∈ S ∧ hi x ∈ S)

instance top : TopologicalSpace D where
  IsOpen := sides
  isOpen_univ := ⟨fun _ _ h => ⟨0,h,fun _ _ _ => mem_univ _⟩,
    fun r _ => ⟨r+1,by simp,fun _ _ _ => ⟨mem_univ _,mem_univ _⟩⟩⟩
  isOpen_inter S T h k := by
    constructor
    · intro r hr h0
      obtain ⟨a,ha,pa⟩ := h.1 r hr.1 h0
      obtain ⟨b,hb,pb⟩ := k.1 r hr.2 h0
      exact ⟨max a b,max_lt ha hb,fun x hx hxr =>
        ⟨pa x (lt_of_le_of_lt (le_max_left _ _) hx) hxr,
          pb x (lt_of_le_of_lt (le_max_right _ _) hx) hxr⟩⟩
    · intro r hr
      obtain ⟨a,ha,pa⟩ := h.2 r hr.1
      obtain ⟨b,hb,pb⟩ := k.2 r hr.2
      refine ⟨min a b,lt_min ha hb,?_⟩
      intro x hx hxr
      obtain ⟨a₁,a₂⟩ := pa x hx (lt_of_lt_of_le hxr (min_le_left _ _))
      obtain ⟨b₁,b₂⟩ := pb x hx (lt_of_lt_of_le hxr (min_le_right _ _))
      exact ⟨⟨a₁,b₁⟩,a₂,b₂⟩
  isOpen_sUnion S h := by
    constructor
    · intro r hr h0
      obtain ⟨T,ht,hr⟩ := mem_sUnion.mp hr
      obtain ⟨a,ha,pa⟩ := (h T ht).1 r hr h0
      exact ⟨a,ha,fun x hx hxr => mem_sUnion_of_mem (pa x hx hxr) ht⟩
    · intro r hr
      obtain ⟨T,ht,hr⟩ := mem_sUnion.mp hr
      obtain ⟨a,ha,pa⟩ := (h T ht).2 r hr
      exact ⟨a,ha,fun x hx hxr => ⟨mem_sUnion_of_mem (pa x hx hxr).1 ht,
        mem_sUnion_of_mem (pa x hx hxr).2 ht⟩⟩

def cut (r : ℝ≥0) : Set D := {y | coord y < r ∨ y = lo r}

theorem lo_cut {r x : ℝ≥0} : lo x ∈ cut r ↔ x ≤ r := by
  simp [cut,coord,le_iff_lt_or_eq]

theorem hi_cut {r x : ℝ≥0} : hi x ∈ cut r ↔ x < r := by
  simp [cut,coord]

theorem clopen_cut (r : ℝ≥0) : IsClopen (cut r) := by
  constructor
  · apply isOpen_compl_iff.mp
    change sides _
    constructor
    · intro x hx _
      have h : r < x := lt_of_not_ge (fun h => hx (lo_cut.mpr h))
      exact ⟨r,h,fun _ hy _ he => hy.not_ge (lo_cut.mp he)⟩
    · intro x hx
      have h : r ≤ x := le_of_not_gt (fun h => hx (hi_cut.mpr h))
      exact ⟨x+1,by simp,fun _ hy _ =>
        ⟨fun he => (h.trans_lt hy).not_ge (lo_cut.mp he),
          fun he => (h.trans_lt hy).not_gt (hi_cut.mp he)⟩⟩
  · change sides _
    constructor
    · intro x hx h0
      exact ⟨0,h0,fun _ _ hy => lo_cut.mpr (hy.trans (lo_cut.mp hx))⟩
    · intro x hx
      exact ⟨r,hi_cut.mp hx,fun _ _ hy => ⟨lo_cut.mpr hy.le,hi_cut.mpr hy⟩⟩

instance sep : TotallySeparatedSpace D := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y h
  by_cases e : coord x = coord y
  · cases x <;> cases y <;> simp only [coord] at e <;> subst_vars
    · exact (h rfl).elim
    · exact ⟨_,clopen_cut _,lo_cut.mpr le_rfl,fun h => (hi_cut.mp h).false⟩
    · exact ⟨_,(clopen_cut _).compl,fun h => (hi_cut.mp h).false,
        fun h => h (lo_cut.mpr le_rfl)⟩
    · exact (h rfl).elim
  rcases lt_or_gt_of_ne e with hxy | hyx
  · obtain ⟨r,hr,hr'⟩ := exists_between hxy
    refine ⟨cut r,clopen_cut _,Or.inl hr,?_⟩
    rintro (h' | rfl)
    · exact hr'.not_gt h'
    · exact (lt_irrefl _ hr')
  · obtain ⟨r,hr,hr'⟩ := exists_between hyx
    refine ⟨(cut r)ᶜ,(clopen_cut _).compl,?_,fun h => h (Or.inl hr)⟩
    rintro (h' | rfl)
    · exact hr'.not_gt h'
    · exact (lt_irrefl _ hr')

def gap : Set D := {p | ∃ x, 0 < x ∧ p = lo x}

theorem open_gap : IsOpen gap := by
  change sides _
  constructor
  · exact fun _ _ h => ⟨0,h,fun x hx _ => ⟨x,hx,rfl⟩⟩
  · rintro _ ⟨_,_,h⟩
    cases h

theorem nonempty_gap : gap.Nonempty := ⟨lo 1,1,by norm_num,rfl⟩

theorem gap_bad {V : Set D} (hv : V ⊆ gap) (hc : IsClopen V) (hn : V.Nonempty) : False := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨x,hx,rfl⟩ := hv hp
  have ho : sides V := hc.isOpen
  obtain ⟨l,hl,hl'⟩ := ho.1 x hp hx
  obtain ⟨y,hy,hy'⟩ := exists_between hl
  have hny : hi y ∈ Vᶜ := by
    intro he
    obtain ⟨_,_,he'⟩ := hv he
    cases he'
  have ho' : sides Vᶜ := hc.isClosed.isOpen_compl
  obtain ⟨r,hr,hr'⟩ := ho'.2 y hny
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hy' hr)
  exact (hr' z hz (hz'.trans_le (min_le_right _ _))).1
    (hl' z (hy.trans hz) (hz'.le.trans (min_le_left _ _)))

end Split391


open Set Topology
open scoped NNReal
namespace Split391
open D

def family : Set (Set D) := {s | s.Nonempty ∧ IsClosed s}

def least (s : Set D) (p : D) : Prop :=
  p ∈ s ∧ (∀ q ∈ s, coord p ≤ coord q) ∧ (lo (coord p) ∈ s → p = lo (coord p))

theorem least_exists (s : Set D) (hs : s ∈ family) : ∃ p, least s p := by
  let r := sInf (coord '' s)
  have hr (p) (hp : p ∈ s) : r ≤ coord p := csInf_le (OrderBot.bddBelow _) (mem_image_of_mem _ hp)
  by_cases hl : lo r ∈ s
  · exact ⟨lo r,hl,hr,fun _ => rfl⟩
  refine ⟨hi r,?_,hr,fun h => (hl h).elim⟩
  by_contra hx
  have ho : sides sᶜ := hs.2.isOpen_compl
  obtain ⟨u,hu,hu'⟩ := ho.2 r hx
  apply hu.not_ge
  apply le_csInf (hs.1.image coord)
  rintro _ ⟨p,hp,rfl⟩
  have h := hr p hp
  rcases h.eq_or_lt with he|he
  · cases p <;> simp only [coord] at he <;> subst_vars
    · exact (hl hp).elim
    · exact (hx hp).elim
  · by_contra! hh
    have h' := hu' (coord p) he hh
    cases p
    · exact h'.1 hp
    · exact h'.2 hp

theorem choose_cut {s : Set D} {p : D} (h : least s p) {r : ℝ≥0}
    (hh : (s ∩ cut r).Nonempty) : p ∈ cut r := by
  obtain ⟨q,hq,hq'⟩ := hh
  have hle := h.2.1 q hq
  rcases hq' with hq'|rfl
  · exact Or.inl (hle.trans_lt hq')
  · change coord p ≤ r at hle
    rcases hle.eq_or_lt with he|he
    · subst r
      exact Or.inr (h.2.2 hq)
    · exact Or.inl he

theorem local_cut {s : Set D} {p : D} (h : least s p) {U : Set D} (hu : IsOpen U) (hp : p ∈ U) :
    ∃ r, p ∈ cut r ∧ s ⊆ U ∪ (cut r)ᶜ := by
  cases p with
  | lo x =>
    refine ⟨x,lo_cut.mpr le_rfl,?_⟩
    intro y hy
    by_cases e : y ∈ cut x
    · have hle : x ≤ coord y := h.2.1 y hy
      rcases e with e|rfl
      · exact (hle.not_gt e).elim
      · exact Or.inl hp
    · exact Or.inr e
  | hi x =>
    have hu' : sides U := hu
    obtain ⟨r,hr,hw⟩ := hu'.2 x hp
    obtain ⟨b,hb,hbr⟩ := exists_between hr
    refine ⟨b,hi_cut.mpr hb,?_⟩
    intro y hy
    by_cases e : y ∈ cut b
    · have hle : x ≤ coord y := h.2.1 y hy
      rcases hle.eq_or_lt with he|he
      · cases y <;> simp only [coord] at he <;> subst_vars
        · have hh := h.2.2 hy
          cases hh
        · exact Or.inl hp
      · rcases e with e|rfl
        · have h' := hw (coord y) he (lt_trans e hbr)
          cases y
          · exact Or.inl h'.1
          · exact Or.inl h'.2
        · exact Or.inl (hw b hb hbr).1
    · exact Or.inr e

theorem has_choice :
    ∃ f : Set D → D, (letI := TopologicalSpace.vietoris D
      ContinuousOn f family ∧ ∀ s ∈ family, f s ∈ s) := by
  classical
  let := TopologicalSpace.vietoris D
  let f := fun s : Set D => if hs : s ∈ family then (least_exists s hs).choose else lo 0
  have hf (s) (hs : s ∈ family) : least s (f s) := by
    unfold f
    rw [dite_eq_left hs]
    exact (least_exists s hs).choose_spec
  refine ⟨f,?_,fun s hs => (hf s hs).1⟩
  intro s hs
  apply Filter.tendsto_def.mpr
  intro V hv
  obtain ⟨U,hsub,hu,hp⟩ := mem_nhds_iff.mp hv
  obtain ⟨r,hr,hS⟩ := local_cut (hf s hs) hu hp
  have ho := TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (clopen_cut r).isOpen
  have ho' := (hu.union (clopen_cut r).isClosed.isOpen_compl).powerset_vietoris
  have hsn : s ∈ {t : Set D | (t ∩ cut r).Nonempty} := ⟨f s,(hf s hs).1,hr⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hsn),
    mem_nhdsWithin_of_mem_nhds (ho'.mem_nhds hS),self_mem_nhdsWithin] with t ht ht' htf
  change t ⊆ U ∪ (cut r)ᶜ at ht'
  exact hsub ((ht' (hf t htf).1).resolve_right (fun he => he (choose_cut (hf t htf) ht)))

end Split391


open Set Topology
namespace Split391
open D

theorem all_avoid (f : Set D → D)
    (hf : letI := TopologicalSpace.vietoris D; ContinuousOn f family)
    (hs : ∀ s ∈ family, f s ∈ s) : f univ ∉ gap := by
  let := TopologicalSpace.vietoris D
  let F := gapᶜ
  have hFc : IsClosed F := open_gap.isClosed_compl
  have hFn : F.Nonempty := ⟨hi 0,by rintro ⟨_,_,h⟩;cases h⟩
  have hf' : ContinuousOn f family := hf
  have one (s : Set D) (hsf : F ⊆ s) (hc : IsClosed s) (x : D) :
      f (s ∪ {x}) = f s := by
    have u : Continuous (fun x : D => s ∪ {x}) :=
      TopologicalSpace.vietoris.continuous_union.comp
        (continuous_const.prodMk TopologicalSpace.vietoris.continuous_singleton)
    have c : Continuous (fun x : D => f (s ∪ {x})) :=
      hf'.comp_continuous u (fun y => ⟨⟨y,Or.inr rfl⟩,hc.union isClosed_singleton⟩)
    by_contra hn
    obtain ⟨V,hv,hx,h'⟩ := exists_isClopen_of_totally_separated hn
    refine gap_bad ?_ (hv.preimage c) ⟨x,hx⟩
    intro y hy
    by_contra he
    have hys := hsf (show y ∈ F from he)
    change f (s ∪ {y}) ∈ V at hy
    rw [Set.union_singleton,Set.insert_eq_of_mem hys] at hy
    exact h' hy
  have fin (t : Set D) (ht : t.Finite) : f (F ∪ t) = f F := by
    induction t, ht using Set.Finite.induction_on with
    | empty => simp
    | @insert a t _ ht ih =>
      rw [Set.union_insert,← Set.union_singleton,one _ subset_union_left (hFc.union ht.isClosed),ih]
  let S : Set (Set D) := {t | t.Finite ∧ t ⊆ univ}
  have hlim : (univ : Set D) ∈ closure S := by
    unfold S
    rw [TopologicalSpace.vietoris.closure_finite_subsets,closure_univ]
    exact subset_univ _
  have hu : Continuous (fun t : Set D => F ∪ t) :=
    TopologicalSpace.vietoris.continuous_union.comp (continuous_const.prodMk continuous_id)
  have hscl : F ∪ (univ:Set D) ∈ family := by rw [union_univ]; exact ⟨Set.univ_nonempty,isClosed_univ⟩
  have hc : ContinuousWithinAt (fun t => f (F ∪ t)) S univ :=
    (hf' _ hscl).comp (f := fun t : Set D => F ∪ t) (s := S) hu.continuousWithinAt
      (fun t ht => ⟨hFn.mono subset_union_left,hFc.union ht.1.isClosed⟩)
  have h := hc.mem_closure (t := {f F}) hlim (fun t ht => fin t ht.1)
  rw [isClosed_singleton.closure_eq,union_univ] at h
  rw [show f univ = f F from h]
  exact hs F ⟨hFn,hFc⟩

end Split391

open Split391
theorem Conjectures.Cuts.Refuteebe69dfc5c609b30f46f1123 : ¬ (by
  classical
  exact
    ∀ (X : Type) (t : TopologicalSpace X), Infinite X → T2Space X → TotallySeparatedSpace X →
          (∃ f : Set X → X, (letI := TopologicalSpace.vietoris X; ContinuousOn f ({s : Set X | s.Nonempty ∧ IsClosed s}) ∧ ∀ s ∈ ({s : Set X | s.Nonempty ∧ IsClosed s}), f s ∈ s)) → Dense ({x : X | ∃ f : Set X → X, (letI := TopologicalSpace.vietoris X; ContinuousOn f ({s : Set X | s.Nonempty ∧ IsClosed s}) ∧ ∀ s ∈ ({s : Set X | s.Nonempty ∧ IsClosed s}), f s ∈ s) ∧ f Set.univ = x})) := by
  intro h
  have hd := h D Split391.top inferInstance inferInstance Split391.sep has_choice
  obtain ⟨x,hx,f,⟨hf,hs⟩,hfx⟩ := hd.inter_open_nonempty gap open_gap nonempty_gap
  exact all_avoid f hf hs (hfx.symm ▸ hx)
