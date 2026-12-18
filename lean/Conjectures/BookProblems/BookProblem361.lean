import Mathlib

/- The statement is adapted from The Formal Conjectures Authors,
   FormalConjectures/Books/OpenProblemsInTopologyII/Chapter15.lean,
   OpenProblemsInTopologyII.Chapter15.problem_361 (Apache-2.0).
   This proof uses monotone compact tests indexed by Baire space.

   If no subset witnesses weak Whyburn, unions of families whose
   closures stay in A are safe whenever their tails are monochromatic
   for each member of a countable separating family.  For a finite initial segment of
   a Baire code, call it covered if a single safe family handles all
   tests below that finite initial segment.  Maxima of codes let us narrow the covering
   sets by one binary test at a time, retaining child-wise coverage.
   A diagonal union therefore turns child-wise coverage into coverage
   of the parent.  An uncovered branch is impossible by compactness.
-/

open Set Topology
namespace WAP361

theorem follow {S : ℕ → Type} (start : S 0) (P : ∀ n, S n → S (n+1) → Prop)
    (h : ∀ n t, ∃ u, P n t u) : ∃ a : ∀ n, S n, ∀ n, P n (a n) (a (n+1)) := by
  let a := Nat.rec (motive := S) start (fun n t => (h n t).choose)
  exact ⟨a, fun n => (h n (a n)).choose_spec⟩

variable {Y : Type} [TopologicalSpace Y]

theorem glue {U : ℕ → Set Y}
    (hU : ∀ x y : Y, x ≠ y → ∃ i, x ∈ interior (U i) ∧ y ∈ interior ((U i)ᶜ))
    {A : Set Y} (hn : ¬ ∃ B ⊆ A, ∃ x, closure B \ A = {x})
    (B : ℕ → Set Y) (hb : ∀ n, closure (B n) ⊆ A)
    (hc : ∀ i, (∀ n, i < n → B n ⊆ U i) ∨ (∀ n, i < n → B n ⊆ (U i)ᶜ)) :
    closure (⋃ n, B n) ⊆ A := by
  let S := ⋃ n, B n
  have tails (x : Y) (hx : x ∈ closure S \ A) (i : ℕ) (V : Set Y)
      (hv : x ∈ interior V) : ∃ n, i < n ∧ ∃ y ∈ B n, y ∈ V := by
    let K := ⋃ n ∈ Finset.range (i+1), closure (B n)
    have hk : IsClosed K := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hnk : x ∉ K := by
      intro he
      obtain ⟨n,_,h⟩ := mem_iUnion₂.mp he
      exact hx.2 (hb n h)
    obtain ⟨y,⟨hy,hky⟩,hys⟩ := mem_closure_iff_nhds.mp hx.1 (interior V ∩ Kᶜ)
      ((isOpen_interior.inter hk.isOpen_compl).mem_nhds ⟨hv,hnk⟩)
    obtain ⟨n,hyn⟩ := mem_iUnion.mp hys
    refine ⟨n,?_,y,hyn,interior_subset hy⟩
    by_contra! he
    exact hky (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (by omega),subset_closure hyn⟩)
  by_contra h
  obtain ⟨x,hx,hxa⟩ := not_subset.mp h
  have hx' : x ∈ closure S \ A := ⟨hx,hxa⟩
  refine hn ⟨S,?_,x,?_⟩
  · intro y hy
    obtain ⟨n,hyn⟩ := mem_iUnion.mp hy
    exact hb n (subset_closure hyn)
  · ext y
    rw [mem_singleton_iff]
    refine ⟨fun hy => ?_,fun he => he.symm ▸ hx'⟩
    by_contra hne
    obtain ⟨i,hi,hj⟩ := hU y x hne
    rcases hc i with h|h
    · obtain ⟨n,hn',z,hz,hzc⟩ := tails x hx' i _ hj
      exact hzc (h n hn' hz)
    · obtain ⟨n,hn',z,hz,hzc⟩ := tails y hy i _ hi
      exact h n hn' hz hzc

abbrev Code := ℕ → ℕ

def seg (a : Code) (n : ℕ) : Set Code := {b | ∀ i < n, b i ≤ a i}

theorem seg_upd (a : Code) (n k : ℕ) (b : Code) :
    b ∈ seg (Function.update a n k) (n+1) ↔ b ∈ seg a n ∧ b n ≤ k := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · simpa [Function.update_of_ne hi.ne] using h i (by omega)
    · simpa using h n (by omega)
  · rintro ⟨hb,hk⟩ i hi
    by_cases e : i = n
    · simpa [e] using hk
    · rw [Function.update_of_ne e]
      exact hb i (by omega)

def covered (R : Code → Y → Prop) (A : Set Y) (a : Code) (n : ℕ) : Prop :=
  ∃ B : Set Y, closure B ⊆ A ∧ ∀ b ∈ seg a n, ∃ y ∈ B, R b y

theorem cover_parent {U : ℕ → Set Y}
    (hU : ∀ x y : Y, x ≠ y → ∃ i, x ∈ interior (U i) ∧ y ∈ interior ((U i)ᶜ))
    {A : Set Y} (hn : ¬ ∃ B ⊆ A, ∃ x, closure B \ A = {x})
    {R : Code → Y → Prop} (hr : ∀ b c : Code, b ≤ c → ∀ y, R c y → R b y)
    {a : Code} {n : ℕ} (hc : ∀ k, covered R A (Function.update a n k) (n+1)) :
    covered R A a n := by
  let P := fun (S : Set Y) => ∀ k : ℕ, ∃ B : Set Y, B ⊆ S ∧ closure B ⊆ A ∧
    ∀ b ∈ seg a n, b n ≤ k → ∃ y ∈ B, R b y
  have hp : P univ := by
    intro k
    obtain ⟨B,hB,hR⟩ := hc k
    exact ⟨B,subset_univ _,hB,fun b hb hk => hR b ((seg_upd a n k b).mpr ⟨hb,hk⟩)⟩
  have step (S : Set Y) (hs : P S) (V : Set Y) : P (S ∩ V) ∨ P (S ∩ Vᶜ) := by
    by_contra! h
    obtain ⟨hl,hr'⟩ := h
    unfold P at hl hr'
    push Not at hl hr'
    obtain ⟨k,hk⟩ := hl
    obtain ⟨l,hl⟩ := hr'
    obtain ⟨B,hbs,hba,hbr⟩ := hs (max k l)
    obtain ⟨b,hb,hbk,hb'⟩ := hk (B ∩ V) (inter_subset_inter_left _ hbs)
      ((closure_mono inter_subset_left).trans hba)
    obtain ⟨c,hc',hcl,hc''⟩ := hl (B ∩ Vᶜ) (inter_subset_inter_left _ hbs)
      ((closure_mono inter_subset_left).trans hba)
    have hd : b ⊔ c ∈ seg a n := fun i hi => sup_le (hb i hi) (hc' i hi)
    obtain ⟨y,hy,hy'⟩ := hbr (b ⊔ c) hd (max_le_max hbk hcl)
    by_cases he : y ∈ V
    · exact hb' y ⟨hy,he⟩ (hr _ _ le_sup_left _ hy')
    · exact hc'' y ⟨hy,he⟩ (hr _ _ le_sup_right _ hy')
  obtain ⟨s,hs⟩ := follow (S := fun _ => {S : Set Y // P S}) ⟨univ,hp⟩
    (fun i S T => T.val ⊆ S.val ∧ (T.val ⊆ U i ∨ T.val ⊆ (U i)ᶜ)) (by
      intro i S
      rcases step S S.property (U i) with h|h
      · exact ⟨⟨_,h⟩,inter_subset_left,Or.inl inter_subset_right⟩
      · exact ⟨⟨_,h⟩,inter_subset_left,Or.inr inter_subset_right⟩)
  have anti : Antitone (fun i => (s i).val) := antitone_nat_of_succ_le fun i => (hs i).1
  choose B hb hb' hb'' using fun i => (s i).property i
  refine ⟨⋃ i, B i,glue hU hn B hb' ?_,?_⟩
  · intro i
    rcases (hs i).2 with h|h
    · exact Or.inl fun j hj => (hb j).trans ((anti hj).trans h)
    · exact Or.inr fun j hj => (hb j).trans ((anti hj).trans h)
  · intro b h
    obtain ⟨y,hy,hy'⟩ := hb'' (b n) b h le_rfl
    exact ⟨y,mem_iUnion.mpr ⟨_,hy⟩,hy'⟩

end WAP361

open Set Topology
namespace WAP361

theorem finish {Y : Type} [TopologicalSpace Y] [T1Space Y] {U : ℕ → Set Y}
    (hU : ∀ x y : Y, x ≠ y → ∃ i, x ∈ interior (U i) ∧ y ∈ interior ((U i)ᶜ))
    {A : Set Y} {f : Y} (hf : f ∉ A)
    {R : Code → Y → Prop} (hr : ∀ b c : Code, b ≤ c → ∀ y, R c y → R b y)
    (hbasis : ∀ s ∈ 𝓝 f, ∃ a, ∀ y, R a y → y ∈ s)
    (hbranch : ∀ a, ∃ n, ∃ y ∈ A, ∀ b ∈ seg a n, R b y) :
    ∃ B ⊆ A, ∃ x, closure B \ A = {x} := by
  by_contra hn
  have h₀ : ¬covered R A 0 0 := by
    rintro ⟨B,hB,h⟩
    apply hf
    apply hB
    apply mem_closure_iff_nhds.mpr
    intro s hs
    obtain ⟨a,ha⟩ := hbasis s hs
    obtain ⟨y,hy,hyr⟩ := h a (fun _ hi => (Nat.not_lt_zero _ hi).elim)
    exact ⟨y,ha y hyr,hy⟩
  obtain ⟨a,ha⟩ := follow (S := fun n => {a : Code // ¬covered R A a n}) ⟨0,h₀⟩
    (fun n t u => ∀ i < n, u.val i = t.val i) (by
      intro n t
      have h : ¬∀ k, covered R A (Function.update t.val n k) (n+1) :=
        fun hc => t.property (cover_parent hU hn hr hc)
      obtain ⟨k,hk⟩ := not_forall.mp h
      exact ⟨⟨_,hk⟩, fun _ hi => Function.update_of_ne hi.ne _ _⟩)
  let d : Code := fun i => (a (i+1)).val i
  have stable (i n : ℕ) (hi : i < n) : (a n).val i = d i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : i < n
      · exact (ha n i h).trans (ih h)
      · obtain rfl : i = n := by omega
        rfl
  obtain ⟨n,y,hy,h⟩ := hbranch d
  refine (a n).property ⟨{y},by simpa using hy,?_⟩
  intro b hb
  exact ⟨y,mem_singleton y,h b fun i hi => (hb i hi).trans_eq (stable i n hi)⟩
end WAP361

open Filter Topology Metric Set
namespace WAP361

noncomputable def rad (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
theorem rp (i : ℕ) : 0 < rad i := by unfold rad; positivity
theorem ra : Antitone rad := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

variable {X : Type} [MetricSpace X] (d : ℕ → X)

noncomputable def slab (a : Code) (i : ℕ) : Set X :=
  ⋃ j ∈ Finset.range (a (i+1)+1), closedBall (d j) (rad i)
noncomputable def box (a : Code) : Set X := ⋂ i, slab d a i

theorem slab_mono {a b : Code} {i : ℕ} (h : a (i+1) ≤ b (i+1)) :
    slab d a i ⊆ slab d b i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
  rw [Finset.mem_range] at hj
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),hx⟩

theorem box_mono {a b : Code} (h : a ≤ b) : box d a ⊆ box d b := by
  exact iInter_mono fun i => slab_mono d (h (i+1))

theorem closed_slab (a : Code) (i : ℕ) : IsClosed (slab d a i) :=
  isClosed_biUnion_finset fun _ _ => isClosed_closedBall

theorem box_compact [CompleteSpace X] (a : Code) : IsCompact (box d a) := by
  refine TotallyBounded.isCompact_of_isClosed ?_ (isClosed_iInter (closed_slab d a))
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt he
  refine ⟨d '' (↑(Finset.range (a (i+1)+1)) : Set ℕ),
    (Finset.finite_toSet _).image d,?_⟩
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx i)
  exact mem_iUnion₂.mpr ⟨d j,mem_image_of_mem d hj,closedBall_subset_ball hi hx⟩

theorem cofinal (hd : DenseRange d) {K : Set X} (hk : IsCompact K) (m : ℕ) :
    ∃ a : Code, a 0 = m ∧ K ⊆ box d a := by
  have cover (i : ℕ) : ∃ t : Finset ℕ, K ⊆ ⋃ j ∈ t, ball (d j) (rad i) := by
    refine hk.elim_finite_subcover (fun j => ball (d j) (rad i)) (fun _ => isOpen_ball) ?_
    intro x _
    obtain ⟨j,hj⟩ := hd.exists_dist_lt x (rp i)
    exact mem_iUnion.mpr ⟨j,mem_ball.mpr hj⟩
  choose t ht using cover
  let a : Code := Nat.rec m (fun i _ => (t i).sup id)
  refine ⟨a,rfl,?_⟩
  intro x hx
  refine mem_iInter.mpr (fun i => ?_)
  obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (ht i hx)
  have hj' : j ≤ a (i+1) := Finset.le_sup (f := id) hj
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),ball_subset_closedBall hx'⟩

theorem box_open [CompleteSpace X] (a : Code) {U : Set X} (hu : IsOpen U) (hh : box d a ⊆ U) :
    ∃ n : ℕ, ∀ b ∈ seg a n, box d b ⊆ U := by
  by_contra! h
  have h' (n : ℕ) : ∃ b ∈ seg a n, ∃ x ∈ box d b, x ∉ U := by
    obtain ⟨b,hb,hb'⟩ := h n
    exact ⟨b,hb,not_subset.mp hb'⟩
  choose b hb x hx hx' using h'
  let c : Code := fun i => max (a i) ((Finset.range (i+1)).sup fun j => b j i)
  have hc (n : ℕ) : b n ≤ c := by
    intro i
    rcases lt_or_ge i n with hi|hi
    · exact (hb n i hi).trans (le_max_left _ _)
    · exact le_max_of_le_right (Finset.le_sup (f := fun j => b j i)
        (Finset.mem_range.mpr (by omega : n < i + 1)))
  obtain ⟨z,_,φ,hφ,hz⟩ := (box_compact d c).tendsto_subseq (x := x)
    (fun n => box_mono d (hc n) (hx n))
  have hnc : z ∈ Uᶜ := hu.isClosed_compl.mem_of_tendsto hz
    (Eventually.of_forall fun n => hx' (φ n))
  apply hnc
  apply hh
  refine mem_iInter.mpr fun i => (closed_slab d a i).mem_of_tendsto hz ?_
  filter_upwards [eventually_ge_atTop (i+2)] with n hn
  have hle : n ≤ φ n := hφ.id_le n
  exact slab_mono d (hb (φ n) (i+1) (by omega)) (mem_iInter.mp (hx (φ n)) i)
end WAP361

open Set Topology
namespace WAP361

theorem sep {X : Type} [TopologicalSpace X] {d : ℕ → X} (hd : DenseRange d) :
    ∃ U : ℕ → Set C(X,ℝ), ∀ g h : C(X,ℝ), g ≠ h →
      ∃ n, g ∈ interior (U n) ∧ h ∈ interior ((U n)ᶜ) := by
  let V := fun p : ℕ × ℚ × Bool => if p.2.2 then
    {g : C(X,ℝ) | g (d p.1) < (p.2.1 : ℝ)}
    else {g : C(X,ℝ) | (p.2.1 : ℝ) < g (d p.1)}
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℚ × Bool)
  refine ⟨V ∘ e, ?_⟩
  intro g h hne
  have hw : ∃ i, g (d i) ≠ h (d i) := by
    by_contra! hall
    apply hne
    ext x
    have hs : range d ⊆ {z | g z = h z} := by
      rintro _ ⟨i,rfl⟩
      exact hall i
    exact closure_minimal hs (isClosed_eq g.continuous h.continuous) (hd x)
  obtain ⟨i,hi⟩ := hw
  have hev : Continuous (fun f : C(X,ℝ) => f (d i)) := by fun_prop
  rcases lt_or_gt_of_ne hi with hlt|hlt
  · obtain ⟨q,hg,hh⟩ := exists_rat_btwn hlt
    obtain ⟨n,hn⟩ := he (i,q,true)
    refine ⟨n,?_⟩
    rw [Function.comp_apply,hn]
    change g ∈ interior {f : C(X,ℝ) | f (d i) < (q:ℝ)} ∧
      h ∈ interior ({f : C(X,ℝ) | f (d i) < (q:ℝ)}ᶜ)
    refine ⟨(isOpen_lt hev continuous_const).interior_eq.symm ▸ hg, ?_⟩
    exact mem_interior.mpr ⟨{f : C(X,ℝ) | (q:ℝ) < f (d i)},fun f ht ht' => (show (q:ℝ) < f (d i) from ht).asymm ht',
      isOpen_lt continuous_const hev,hh⟩
  · obtain ⟨q,hh,hg⟩ := exists_rat_btwn hlt
    obtain ⟨n,hn⟩ := he (i,q,false)
    refine ⟨n,?_⟩
    rw [Function.comp_apply,hn]
    change g ∈ interior {f : C(X,ℝ) | (q:ℝ) < f (d i)} ∧
      h ∈ interior ({f : C(X,ℝ) | (q:ℝ) < f (d i)}ᶜ)
    refine ⟨(isOpen_lt continuous_const hev).interior_eq.symm ▸ hg, ?_⟩
    exact mem_interior.mpr ⟨{f : C(X,ℝ) | f (d i) < (q:ℝ)},fun f ht ht' => (show f (d i) < (q:ℝ) from ht).asymm ht',
      isOpen_lt hev continuous_const,hh⟩
end WAP361


open Set Topology
namespace WAP361

theorem wap {X : Type} [MetricSpace X] [CompleteSpace X] {d : ℕ → X} (hd : DenseRange d)
    {A : Set C(X,ℝ)} {f : C(X,ℝ)} (hx : f ∈ closure A) (hf : f ∉ A) :
    ∃ B ⊆ A, ∃ g, closure B \ A = {g} := by
  obtain ⟨U,hU⟩ := sep hd
  let R : Code → C(X,ℝ) → Prop :=
    fun a y => ∀ x ∈ box d a, dist (y x) (f x) < rad (a 0)
  have hr (b c : Code) (h : b ≤ c) (y : C(X,ℝ)) (hy : R c y) : R b y :=
    fun x hxb => (hy x (box_mono d h hxb)).trans_le (ra (h 0))
  have H := nhds_basis_uniformity (x := f)
    (Metric.uniformity_basis_dist.compactConvergenceUniformity (α := X) (β := ℝ))
  refine finish hU hf hr ?_ ?_
  · intro s hs
    obtain ⟨⟨K,ε⟩,⟨hk,he⟩,ht⟩ := H.mem_iff.mp hs
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
    obtain ⟨a,ha,ha'⟩ := cofinal d hd hk m
    have hme : rad (a 0) < ε := ha.symm ▸ hm
    exact ⟨a,fun y hy => ht (fun x h => (hy x (ha' h)).trans hme)⟩
  · intro a
    have hnb : {y | R a y} ∈ 𝓝 f :=
      H.mem_iff.mpr ⟨(box d a,rad (a 0)),⟨box_compact d a,rp _⟩,fun _ h => h⟩
    obtain ⟨y,hy,hyA⟩ := mem_closure_iff_nhds.mp hx _ hnb
    have ho : IsOpen {x | dist (y x) (f x) < rad (a 0)} :=
      isOpen_lt (y.continuous.dist f.continuous) continuous_const
    obtain ⟨n,hn⟩ := box_open d a ho (fun x h => hy x h)
    refine ⟨n+1,y,hyA,?_⟩
    intro b hb x hxb
    have h : dist (y x) (f x) < rad (a 0) := hn b
      (fun i hi => hb i (by omega)) hxb
    exact h.trans_le (ra (hb 0 (by omega)))

theorem main (X : Type) [TopologicalSpace X] [PolishSpace X] (A : Set C(X,ℝ))
    (ha : ¬ IsClosed A) : ∃ B ⊆ A, ∃ g, closure B \ A = {g} := by
  obtain ⟨f,hf,hf'⟩ := not_subset.mp (mt isClosed_of_closure_subset ha)
  cases isEmpty_or_nonempty X with
  | inl h =>
    obtain ⟨g,_,hg⟩ := mem_closure_iff_nhds.mp hf univ Filter.univ_mem
    exact (hf' ((Subsingleton.elim g f) ▸ hg)).elim
  | inr h =>
    let := TopologicalSpace.upgradeIsCompletelyMetrizable X
    exact wap (TopologicalSpace.denseRange_denseSeq X) hf hf'
end WAP361

theorem Conjectures.BookProblems.BookProblem361 : by
  classical
  exact
    ∀ (X : Type) (_ : TopologicalSpace X), PolishSpace X →
          ∀ A : Set C(X, ℝ), ¬ IsClosed A → ∃ B ⊆ A, ∃ f, closure B \ A = {f} := by
  intro X t hp A ha
  exact @WAP361.main X t hp A ha
