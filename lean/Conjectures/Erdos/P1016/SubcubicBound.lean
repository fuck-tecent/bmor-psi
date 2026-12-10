import Conjectures.Erdos.P1016.MarkedForests


/-! A length-two cutoff catches both possible obstructions to simplicity
in the residual multigraph. Edge multiplicities are retained until this
step. -/

namespace PancyclicPaper
open Finset SimpleGraph Matrix
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (ends : E → Sym2 V)

omit [DecidableEq E] [Fintype E] in
private theorem one_pair_region {u v : V} (S : Finset E) (hn : S.Nonempty)
    (hall : ∀ e ∈ S, ends e = s(u,v)) : carriedBy (graphOfLabels ends S) (labelVertices ends S) := by
  obtain ⟨i,hi⟩ := hn
  have hv : labelVertices ends S = {u,v} := by
    ext x
    simp only [labelVertices,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨e,he,hx⟩; rwa [hall e he,Sym2.mem_iff] at hx
    · exact fun h ↦ ⟨i,hi,hall i hi ▸ Sym2.mem_iff.mpr h⟩
  rw [hv]
  have hr : (graphOfLabels ends S).Reachable u v := by
    by_cases he : u = v
    · exact he ▸ Reachable.refl u
    · exact Adj.reachable (show (graphOfLabels ends S).Adj u v from ⟨⟨i,hi,hall _ hi⟩,he⟩)
  refine ⟨⟨u,by simp⟩,?_,?_⟩
  · rintro a b ⟨⟨e,he,hab⟩,_⟩
    rcases Sym2.eq_iff.mp ((hall _ he).symm.trans hab) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Reachable.refl _
    · exact hr
    · exact hr.symm
    · exact Reachable.refl _

theorem loop_is_cyclic {i : E} {v : V} (hi : ends i = s(v,v)) : cyclicSupport ends {i} := by
  have hb : Pi.single i (1 : Bit) ∈ evenSpace ends := by
    apply LinearMap.mem_ker.mpr
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    funext x
    simp [col_apply,incidence,hi,vertexPair,CharTwo.add_self_eq_zero]
  let z : evenSpace ends := ⟨_,hb⟩
  refine ⟨one_pair_region ends {i} (by simp) (by simpa),z,?_,?_⟩
  · ext e
    simp [labelSupport,z, Pi.single_apply]
  · intro h
    have := congrFun (congrArg Subtype.val h) i
    simp [z] at this

theorem parallel_is_cyclic {i j : E} (hij : i ≠ j) (he : ends i = ends j) : cyclicSupport ends {i,j} := by
  obtain ⟨⟨u,v⟩,huv⟩ := Sym2.mk_surjective (ends i)
  have reg : carriedBy (graphOfLabels ends {i,j}) (labelVertices ends {i,j}) := by
    apply one_pair_region ends _ (by simp) (u := u) (v := v)
    intro e h
    rcases mem_insert.mp h with rfl | h
    · exact huv.symm
    obtain rfl := mem_singleton.mp h
    exact he.symm.trans huv.symm
  have hb : (Pi.single i 1 + Pi.single j 1 : E → Bit) ∈ evenSpace ends := by
    apply LinearMap.mem_ker.mpr
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_add,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
    funext x
    simp [col_apply,incidence,he,CharTwo.add_self_eq_zero]
  let z : evenSpace ends := ⟨_,hb⟩
  refine ⟨reg,z,?_,?_⟩
  · ext e
    by_cases ha : e = i <;> by_cases hb : e = j <;> simp_all [labelSupport,z,Pi.single_apply]
  · intro h
    have := congrFun (congrArg Subtype.val h) i
    simp [z,hij] at this

def survivingLabels (W : Finset E) (U : Finset V) : Finset E :=
  univ.filter fun e ↦ e ∉ W ∧ ∀ v ∈ ends e, v ∉ U

theorem residual_simple {U : Finset V} {D : ℕ} (hD : 2 ≤ D) (W : Finset E)
    (cover : ∀ S : Finset E, cyclicSupport ends S → Disjoint S W → S.card ≤ D →
      ∃ v ∈ U, v ∈ labelVertices ends S) :
    (∀ e ∈ survivingLabels ends W U, ¬(ends e).IsDiag) ∧
      (survivingLabels ends W U : Set E).InjOn ends := by
  have impossible (S : Finset E) (hS : S ⊆ survivingLabels ends W U) (hc : cyclicSupport ends S)
      (hs : S.card ≤ D) : False := by
    obtain ⟨v,hv,hh⟩ := cover S hc (Finset.disjoint_left.mpr fun e he ↦ (mem_filter.mp (hS he)).2.1) hs
    obtain ⟨e,he,ht⟩ := (mem_filter.mp hh).2
    exact (mem_filter.mp (hS he)).2.2 v ht hv
  constructor
  · intro e he hd
    obtain ⟨⟨x,y⟩,hx⟩ := Sym2.mk_surjective (ends e)
    rw [← hx] at hd
    have eq : x = y := Sym2.mk_isDiag_iff.mp hd
    subst y
    exact impossible {e} (singleton_subset_iff.mpr he) (loop_is_cyclic ends hx.symm) (by simp; omega)
  · intro i hi j hj he
    by_contra hn
    exact impossible {i,j} (insert_subset hi (singleton_subset_iff.mpr hj))
      (parallel_is_cyclic ends hn he) (by simp [hn]; omega)

end
end PancyclicPaper


/-! A nonempty circulation inside an isolated region obstructs the
outside-forest event regardless of the number of edges in that cycle.
Only the boundary and one internal coordinate need to be observed. -/

namespace PancyclicPaper
open SimpleGraph Finset Matrix
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (ends : E → Sym2 V)

def internalLabels (P : Finset V) : Finset E :=
  univ.filter fun e ↦ ∀ v ∈ ends e, v ∈ P

omit [DecidableEq V] [DecidableEq E] in
theorem mem_internal {P : Finset V} {e : E} :
    e ∈ internalLabels ends P ↔ ∀ v ∈ ends e, v ∈ P := by simp [internalLabels]

def cutLabels (P : Finset V) : Finset E :=
  univ.filter fun e ↦ (∃ v ∈ ends e, v ∈ P) ∧ ∃ v ∈ ends e, v ∉ P

def silent [Fintype (evenSpace ends)] (S : Finset E) :=
  matchingValues (observeEdges ends S) 0

omit [DecidableEq E] in
theorem silent_iff [Fintype (evenSpace ends)] (S : Finset E) (z : evenSpace ends) :
    z ∈ silent ends S ↔ ∀ e ∈ S, z.val e = 0 := by
  simp only [silent,matchingValues,mem_filter,mem_univ,true_and]
  exact ⟨fun h e he ↦ congrFun h (⟨e,he⟩ : S),fun h ↦ funext fun e ↦ h e.val e.prop⟩

private theorem pair_off (s : Sym2 V) (v : V) (h : v ∉ s) : vertexPair s v = 0 := by
  induction s using Sym2.inductionOn with
  | _ a b =>
    simp only [Sym2.mem_iff,not_or] at h
    simp [vertexPair,h.1,h.2]

def insideCirculation (P : Finset V) (z : evenSpace ends)
    (hcut : ∀ e ∈ cutLabels ends P, z.val e = 0) : evenSpace ends := by
  let I := internalLabels ends P
  let g (e : E) := if e ∈ I then z.val e else 0
  refine ⟨g,LinearMap.mem_ker.mpr ?_⟩
  funext v
  change (∑ e, vertexPair (ends e) v * g e) = 0
  by_cases hv : v ∈ P
  · have hz := congrFun (LinearMap.mem_ker.mp z.prop) v
    change (∑ e, vertexPair (ends e) v * z.val e) = 0 at hz
    rw [← hz]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ I
    · simp [g,he]
    by_cases hve : v ∈ ends e
    · have hout : ∃ w ∈ ends e, w ∉ P := by simpa [I,internalLabels] using he
      have hz' := hcut e (mem_filter.mpr ⟨mem_univ _,⟨v,hve,hv⟩,hout⟩)
      simp [g,hz']
    · simp [pair_off _ _ hve]
  · apply sum_eq_zero
    intro e _
    by_cases he : e ∈ I
    · have hve : v ∉ ends e := fun h ↦ hv ((mem_filter.mp he).2 v h)
      simp [pair_off _ _ hve]
    · simp [g,he]

theorem insideCirculation_at (P : Finset V) (z : evenSpace ends) (hcut) (e : E) :
    (insideCirculation ends P z hcut).val e = if e ∈ internalLabels ends P then z.val e else 0 := rfl

variable [Fintype (evenSpace ends)]

def cutPivot (S : Finset E) (i : E) := (silent ends S).filter fun z ↦ z.val i = 1

theorem pivot_excludes_forest (W : Finset E) (P : Finset V) (i : E) (hi : i ∈ internalLabels ends P)
    (hw : Disjoint (internalLabels ends P) W) :
    Disjoint (labelledForest ends W) (cutPivot ends (cutLabels ends P) i) := by
  refine Finset.disjoint_left.mpr fun z hF hA ↦ ?_
  obtain ⟨hs,hone⟩ := mem_filter.mp hA
  let y := insideCirculation ends P z ((silent_iff _ _ _).mp hs)
  have hy : labelSupport ends y ⊆ labelSupport ends z \ W := by
    intro e he
    have ht := (mem_filter.mp he).2
    change (if e ∈ internalLabels ends P then z.val e else 0) = 1 at ht
    split at ht
    · rename_i h
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,Finset.disjoint_left.mp hw h⟩
    · exact False.elim (zero_ne_one ht)
  have hzero := congrFun (congrArg Subtype.val ((mem_filter.mp hF).2 y hy)) i
  change (if i ∈ internalLabels ends P then z.val i else 0) = 0 at hzero
  simp [hi,hone] at hzero

omit [DecidableEq E] in
/-- Translation by a feasible internal circulation exchanges the two
values of the distinguished bit in a boundary fiber. -/
theorem fiber_bit_half (A : Finset (evenSpace ends)) (i : E) (w : evenSpace ends)
    (stable : ∀ z ∈ A, z+w ∈ A) (hi : w.val i = 1) :
    2*(((A.filter fun z ↦ z.val i = 1).dens):ℝ) = A.dens := by
  classical
  let B := A.filter fun z ↦ z.val i = 1
  let C := A.filter fun z ↦ z.val i ≠ 1
  have eq : B.card = C.card := by
    apply card_bij (fun z _ ↦ z+w)
    · intro z hz
      obtain ⟨hs,hb⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨stable _ hs,by simp [hb,hi,CharTwo.add_self_eq_zero]⟩
    · exact fun _ _ _ _ he ↦ add_right_cancel he
    · intro z hz
      obtain ⟨hs,hb⟩ := mem_filter.mp hz
      have z0 := (show ∀ t : Bit, t ≠ 1 → t = 0 by decide) _ hb
      refine ⟨z+w,mem_filter.mpr ⟨stable _ hs,by simp [z0,hi]⟩,?_⟩
      apply Subtype.ext
      funext e
      change (z.val e + w.val e) + w.val e = z.val e
      simp [add_assoc,CharTwo.add_self_eq_zero]
  have count := card_filter_add_card_filter_not (s := A) (fun z ↦ z.val i = 1)
  change B.card + C.card = A.card at count
  rw [← eq] at count
  change 2 * (B.dens:ℝ) = A.dens
  simp only [dens,NNRat.cast_div,NNRat.cast_natCast,← count,Nat.cast_add,NNRat.cast_add]
  ring

omit [DecidableEq E] in
theorem cut_pivot_half {S : Finset E} {i : E} (w : evenSpace ends)
    (hs : w ∈ silent ends S) (hi : w.val i = 1) :
    2*((cutPivot ends S i).dens:ℝ) = (silent ends S).dens := by
  apply fiber_bit_half ends _ _ w _ hi
  intro z hz
  exact (silent_iff _ _ _).mpr fun e he ↦ by
    simp [(silent_iff _ _ _).mp hz e he,(silent_iff _ _ _).mp hs e he]

end
end PancyclicPaper


/-! The small-boundary cyclic components occurring between two cycles
are few when their complements stay connected. A pivot for each region
can be any selected edge of an internal circulation. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E ι : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (ends : E → Sym2 V) [Fintype (evenSpace ends)]

omit [Fintype V] in
private theorem pivot_pair {S T : Finset E} {i j : E} (w v : evenSpace ends)
    (hw : w ∈ silent ends (S ∪ T)) (hv : v ∈ silent ends (S ∪ T))
    (hi : w.val i = 1) (hj : v.val j = 1) (hz : v.val i = 0)
    (hind : ((silent ends (S ∪ T)).dens:ℝ) = ((silent ends S).dens:ℝ)*((silent ends T).dens:ℝ)) :
    (((cutPivot ends S i ∩ cutPivot ends T j).dens):ℝ) =
      ((cutPivot ends S i).dens:ℝ)*((cutPivot ends T j).dens:ℝ) := by
  let U := S ∪ T
  have hs := (silent_iff ends _ _).mp hw
  have ht := (silent_iff ends _ _).mp hv
  have hwS : w ∈ silent ends S := (silent_iff ends _ _).mpr fun e he ↦ hs e (mem_union_left _ he)
  have hvT : v ∈ silent ends T := (silent_iff ends _ _).mpr fun e he ↦ ht e (mem_union_right _ he)
  have eq : cutPivot ends S i ∩ cutPivot ends T j =
      (cutPivot ends U i).filter fun z ↦ z.val j = 1 := by
    ext z
    simp only [cutPivot,mem_inter,mem_filter,silent_iff,U,mem_union]
    grind
  rw [eq]
  have h := fiber_bit_half ends (cutPivot ends U i) j v (fun z h ↦ by
    obtain ⟨hU,hz'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨(silent_iff ends _ _).mpr (fun e he ↦ ?_),by simp [hz,hz']⟩
    simp [(silent_iff ends _ _).mp hU e he,ht e he]) hj
  have hU := cut_pivot_half ends w hw hi
  have hS := cut_pivot_half ends w hwS hi
  have hT := cut_pivot_half ends v hvT hj
  change 2*((cutPivot ends U i).dens:ℝ) = _ at hU
  rw [← hU,← hS,← hT,← h] at hind
  linarith only [hind]

omit [Fintype V] [Fintype (evenSpace ends)] [DecidableEq V] [DecidableEq E] in
private theorem inside_misses_cut {P Q : Finset V} (hPQ : P = Q ∨ Disjoint P Q) :
    Disjoint (internalLabels ends P) (cutLabels ends Q) := by
  refine Finset.disjoint_left.mpr fun e hI hC ↦ ?_
  obtain ⟨⟨v,hv,hQ⟩,⟨u,hu,hnot⟩⟩ := (mem_filter.mp hC).2
  rcases hPQ with rfl | hd
  · exact hnot ((mem_filter.mp hI).2 u hu)
  · exact Finset.disjoint_left.mp hd ((mem_filter.mp hI).2 v hv) hQ

private theorem half_lower {a x p : ℝ} (h : 1/a ≤ x) (hp : 2*p = x) : 1/(2*a) ≤ p := by
  linarith only [h,hp,show 1/(2*a) = (1/a)/2 by ring]

private theorem count_from_mean {N d : ℕ} {p μ : ℝ} (h : p*(1+μ) ≤ 1)
    (hp : 2/5 ≤ p) (hμ : 0 ≤ 1+μ) (hl : (N:ℝ)/(2*(2:ℝ)^d) ≤ μ) : N ≤ 3*2^d := by
  have h' := (mul_le_mul_of_nonneg_right hp hμ).trans h
  have bound : (N:ℝ)/(2*(2:ℝ)^d) ≤ 3/2 := by linarith only [h',hl]
  have hmul := (div_le_iff₀ (by positivity)).mp bound
  exact_mod_cast (show (N:ℝ) ≤ 3*2^d by linarith only [hmul])

/-- With one connected component inside each cut and a connected exterior,
deleting two cuts yields three components. These three finite component
counts suffice for pairwise independence of the pivots. -/
theorem cyclic_cut_count [Fintype ι] (hconn : (underlyingGraph ends).Connected)
    (P : ι → Finset V) (W : Finset E) (d : ℕ)
    (hforest : (2/5:ℝ) ≤ (labelledForest ends W).dens)
    (hdis : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hn : ∀ i, ∃ w : evenSpace ends, (labelSupport ends w).Nonempty ∧
      labelSupport ends w ⊆ internalLabels ends (P i))
    (hout : ∀ i, Disjoint (internalLabels ends (P i)) W)
    (hsize : ∀ i, (cutLabels ends (P i)).card ≤ d)
    (hsep : ∀ i j, i ≠ j → Disjoint (cutLabels ends (P i)) (cutLabels ends (P j)))
    (hone : ∀ i, componentsAfter ends (cutLabels ends (P i)) = 2)
    (htwo : ∀ i j, i ≠ j → componentsAfter ends (cutLabels ends (P i) ∪ cutLabels ends (P j)) = 3) :
    Fintype.card ι ≤ 3 * 2^d := by
  classical
  choose w hne hsup using hn
  choose p hp using hne
  let S (i : ι) := cutLabels ends (P i)
  let A (i : ι) := cutPivot ends (S i) (p i)
  have hp1 (i) : (w i).val (p i) = 1 := (mem_filter.mp (hp i)).2
  have hsil (i j : ι) : w i ∈ silent ends (S j) := by
    have hPQ : P i = P j ∨ Disjoint (P i) (P j) := by
      by_cases h : i = j
      · exact Or.inl (congrArg P h)
      · exact Or.inr (hdis h)
    refine (silent_iff ends _ _).mpr fun e he ↦ (show ∀ x : Bit, x ≠ 1 → x = 0 by decide) _ ?_
    intro h
    exact Finset.disjoint_left.mp (inside_misses_cut ends hPQ) (hsup i (mem_filter.mpr ⟨mem_univ _,h⟩)) he
  have hunion (i j k : ι) : w k ∈ silent ends (S i ∪ S j) := by
    refine (silent_iff ends _ _).mpr fun e he ↦ (mem_union.mp he).elim ?_ ?_
    · exact (silent_iff ends _ _).mp (hsil k i) e
    · exact (silent_iff ends _ _).mp (hsil k j) e
  have hpair (i j : ι) (hn : i ≠ j) : ((A i ∩ A j).dens:ℝ) = ((A i).dens:ℝ)*((A j).dens:ℝ) := by
    refine pivot_pair ends (w i) (w j) (hunion i j i) (hunion i j j) (hp1 i) (hp1 j) ?_ ?_
    · apply (show ∀ x : Bit, x ≠ 1 → x = 0 by decide)
      intro h
      have hi := (mem_internal ends).mp (hsup i (hp i))
      have hj := (mem_internal ends).mp (hsup j (show p i ∈ labelSupport ends (w j) from mem_filter.mpr ⟨mem_univ _,h⟩))
      let u := ((ends (p i)).out).1
      have hu : u ∈ ends (p i) := Sym2.out_fst_mem _
      exact Finset.disjoint_left.mp (hdis hn) (hi _ hu) (hj _ hu)
    · have hcomp : 0 + componentsAfter ends (S i) + componentsAfter ends (S j) =
          (S i ∩ S j).card + Nat.card (underlyingGraph ends).ConnectedComponent + componentsAfter ends (S i ∪ S j) := by
        rw [disjoint_iff_inter_eq_empty.mp (hsep i j hn),htwo i j hn,hone i,hone j,
          card_connectedComponent_eq_one_iff.mpr hconn,card_empty]
      have hj := pair_probability_of_components ends (S i) (S j) 0 0 hcomp
      simpa only [silent,matching_union,pow_zero,one_mul] using hj
  have upper := avoidance_of_uncorrelated (labelledForest ends W) A
    (fun i ↦ pivot_excludes_forest ends W (P i) (p i) (hsup i (hp i)) (hout i))
    (fun i j h ↦ (hpair i j h).le)
  have lower : (Fintype.card ι:ℝ)/(2*(2:ℝ)^d) ≤ ∑ i, ((A i).dens:ℝ) := by
    calc
      _ = ∑ _i : ι, 1/(2*2^d : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := sum_le_sum fun i _ ↦ by
        have hhalf := cut_pivot_half ends (w i) (hsil i i) (hp1 i)
        have hS := probability_of_edge_values ends (S i) 0
        have hlow : 1/(2:ℝ)^d ≤ (silent ends (S i)).dens :=
          (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hsize i))).trans hS
        change _ ≤ ((cutPivot ends (S i) (p i)).dens:ℝ)
        exact half_lower hlow hhalf
  have hsum : (0:ℝ) ≤ ∑ i, ((A i).dens:ℝ) := sum_nonneg fun i _ ↦ NNRat.cast_nonneg _
  exact count_from_mean (N := Fintype.card ι) (d := d) upper hforest (add_nonneg zero_le_one hsum) lower

end
end PancyclicPaper


/-! Deleting all edges between the parts of a partition gives one
component for each connected nonempty part. The two- and three-part
instances translate regional connectivity into the exponents of cut
probabilities. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E α : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (ends : E → Sym2 V)

omit [Fintype V] [DecidableEq V] in
private theorem component_count_of_colors [Fintype α] (H : SimpleGraph V) (c : V → α)
    (h : ∀ u v, H.Reachable u v ↔ c u = c v) (hs : Function.Surjective c) :
    Nat.card H.ConnectedComponent = Fintype.card α := by
  let f : H.ConnectedComponent → α := ConnectedComponent.lift c (fun u v p _ ↦ (h u v).mp p.reachable)
  have hi : Function.Injective f := by
    intro C D
    induction C,D using ConnectedComponent.ind₂ with
    | h u v => exact fun eq ↦ ConnectedComponent.sound ((h u v).mpr eq)
  have ho : Function.Surjective f := fun i ↦ by
    obtain ⟨v,hv⟩ := hs i
    exact ⟨H.connectedComponentMk v,hv⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,ho⟩)).trans Nat.card_eq_fintype_card

omit [Fintype V] [DecidableEq V] in
private theorem count_monochrome [Fintype α] (G H : SimpleGraph V) (c : V → α)
    (hadj : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ c u = c v)
    (hpart : ∀ i, (G.induce {u | c u = i}).Connected) :
    Nat.card H.ConnectedComponent = Fintype.card α := by
  have along {u v} (p : H.Walk u v) : c u = c v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact ((hadj _ _).mp h).2.trans ih
  apply component_count_of_colors H c
  · intro u v
    constructor
    · exact fun ⟨p⟩ ↦ along p
    · intro he
      let i := c u
      let inc : G.induce {u | c u = i} →g H := ⟨Subtype.val,fun {a b} h ↦ (hadj _ _).mpr
        ⟨h, a.prop.trans b.prop.symm⟩⟩
      exact ((hpart i).preconnected ⟨u,rfl⟩ ⟨v,he.symm⟩).map inc
  · intro i
    obtain ⟨v⟩ := (hpart i).nonempty
    exact ⟨v.val,v.prop⟩

omit [Fintype V] [DecidableEq E] in
private theorem not_cut_mk {e : E} {u v : V} (he : ends e = s(u,v)) (P : Finset V) :
    e ∉ cutLabels ends P ↔ (u ∈ P ↔ v ∈ P) := by
  simp [cutLabels,he,Sym2.mem_iff]; tauto

omit [Fintype V] [DecidableEq E] in
theorem after_cut_adj (P : Finset V) (u v : V) :
    (graphAfter ends (cutLabels ends P)).Adj u v ↔
      (underlyingGraph ends).Adj u v ∧ (u ∈ P ↔ v ∈ P) := by
  constructor
  · rintro ⟨⟨⟨e,h⟩,he⟩,hn⟩
    exact ⟨⟨⟨e,he⟩,hn⟩,(not_cut_mk ends he P).mp h⟩
  · rintro ⟨⟨⟨e,he⟩,hn⟩,h⟩
    exact ⟨⟨⟨e,(not_cut_mk ends he P).mpr h⟩,he⟩,hn⟩

omit [Fintype V] [DecidableEq E] in
theorem single_cut_components (P : Finset V)
    (ha : ((underlyingGraph ends).induce (P:Set V)).Connected)
    (hb : ((underlyingGraph ends).induce (P:Set V)ᶜ).Connected) : componentsAfter ends (cutLabels ends P) = 2 := by
  let c (u : V) : Bool := decide (u ∈ P)
  refine (count_monochrome (underlyingGraph ends) (graphAfter ends _) c ?_ ?_).trans (by decide)
  · intro u v
    rw [after_cut_adj]; simp [c,decide_eq_decide]
  · intro i
    cases i
    · have he : {u | c u = false} = (P:Set V)ᶜ := by ext u; simp [c]
      rwa [he]
    · have he : {u | c u = true} = (P:Set V) := by ext u; simp [c]
      rwa [he]

omit [Fintype V] in
theorem double_cut_components (P Q : Finset V) (hd : Disjoint P Q)
    (ha : ((underlyingGraph ends).induce (P:Set V)).Connected)
    (hb : ((underlyingGraph ends).induce (Q:Set V)).Connected)
    (hc : ((underlyingGraph ends).induce ((P ∪ Q : Finset V):Set V)ᶜ).Connected) :
    componentsAfter ends (cutLabels ends P ∪ cutLabels ends Q) = 3 := by
  let c (u : V) : Fin 3 := if u ∈ P then 0 else if u ∈ Q then 1 else 2
  have colors (u v : V) : c u = c v ↔ (u ∈ P ↔ v ∈ P) ∧ (u ∈ Q ↔ v ∈ Q) := by
    by_cases hup : u ∈ P <;> by_cases huq : u ∈ Q <;> by_cases hvp : v ∈ P <;> by_cases hvq : v ∈ Q <;>
      simp_all [c,Finset.disjoint_left.mp hd]
  refine (count_monochrome (underlyingGraph ends) (graphAfter ends _) c ?_ ?_).trans (by decide)
  · intro u v
    rw [colors]
    constructor
    · rintro ⟨⟨⟨e,h⟩,he⟩,hn⟩
      exact ⟨⟨⟨e,he⟩,hn⟩,(not_cut_mk ends he P).mp (fun hh ↦ h (mem_union_left _ hh)),
        (not_cut_mk ends he Q).mp (fun hh ↦ h (mem_union_right _ hh))⟩
    · rintro ⟨⟨⟨e,he⟩,hn⟩,hp,hq⟩
      exact ⟨⟨⟨e,fun h ↦ (mem_union.mp h).elim ((not_cut_mk ends he P).mpr hp)
        ((not_cut_mk ends he Q).mpr hq)⟩,he⟩,hn⟩
  · intro i
    fin_cases i
    · have he : {u | c u = 0} = (P:Set V) := by
        ext u; by_cases h : u ∈ P <;> by_cases h' : u ∈ Q <;> simp [c,h,h']
      change ((underlyingGraph ends).induce {u | c u = 0}).Connected
      rwa [he]
    · have he : {u | c u = 1} = (Q:Set V) := by
        ext u; by_cases h : u ∈ P <;> by_cases h' : u ∈ Q <;> simp_all [c,Finset.disjoint_left.mp hd]
      change ((underlyingGraph ends).induce {u | c u = 1}).Connected
      rwa [he]
    · have he : {u | c u = 2} = ((P ∪ Q : Finset V):Set V)ᶜ := by
        ext u; by_cases h : u ∈ P <;> by_cases h' : u ∈ Q <;> simp [c,h,h']
      change ((underlyingGraph ends).induce {u | c u = 2}).Connected
      rwa [he]

end
end PancyclicPaper


/-! Disjoint cyclic regions attached to one connected set. Removing any
one or two of the regions leaves a connected exterior; this is the
connectivity needed in the small-cut estimate for cyclic link components. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private theorem connected_from_boundary (H : SimpleGraph V) (hH : H.Connected) (K R : Set V)
    (hK : (H.induce K).Connected) (hKR : K ⊆ R)
    (hborder : ∀ u ∈ R, ∀ v ∉ R, H.Adj u v → u ∈ K) : (H.induce R).Connected := by
  obtain ⟨k⟩ := hK.nonempty
  let r : R := ⟨k.val,hKR k.prop⟩
  let J := H.induce R
  have atK (u : R) (hu : u.val ∈ K) : J.Reachable u r := by
    let inc : H.induce K →g J := ⟨fun a ↦ ⟨a.val,hKR a.prop⟩,fun h ↦ h⟩
    exact (hK.preconnected ⟨u.val,hu⟩ k).map inc
  let bad (v : V) := ∃ h : v ∈ R, ¬J.Reachable ⟨v,h⟩ r
  have step {u v : V} (ha : H.Adj u v) (hu : bad u) : bad v := by
    obtain ⟨h,hn⟩ := hu
    by_cases hv : v ∈ R
    · exact ⟨hv,fun hh ↦ hn ((Adj.reachable (show J.Adj ⟨u,h⟩ ⟨v,hv⟩ from ha)).trans hh)⟩
    · exact (hn (atK ⟨u,h⟩ (hborder u h v hv ha))).elim
  have along {u v} (p : H.Walk u v) : bad u → bad v := by
    induction p with
    | nil => exact id
    | cons a _ ih => exact fun hu ↦ ih (step a hu)
  apply J.connected_iff_exists_forall_reachable.mpr
  refine ⟨r,fun u ↦ ?_⟩
  by_contra h
  obtain ⟨p⟩ := hH.preconnected u.val r.val
  obtain ⟨_,hn⟩ := along p ⟨u.prop,fun h' ↦ h h'.symm⟩
  exact hn (Reachable.refl _)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem cut_disjoint_of_separation (ends : E → Sym2 V) {P Q : Finset V}
    (hd : Disjoint P Q) (hsep : ∀ p ∈ P, ∀ q ∈ Q, ¬(underlyingGraph ends).Adj p q) :
    Disjoint (cutLabels ends P) (cutLabels ends Q) := by
  apply Finset.disjoint_left.mpr
  intro e hp hq
  obtain ⟨p,hpe,hp⟩ := (mem_filter.mp hp).2.1
  obtain ⟨q,hqe,hq⟩ := (mem_filter.mp hq).2.1
  have hn : p ≠ q := fun h ↦ Finset.disjoint_left.mp hd hp (h ▸ hq)
  exact hsep p hp q hq ⟨⟨e,(Sym2.mem_and_mem_iff hn).mp ⟨hpe,hqe⟩⟩,hn⟩

/-- At most 3·2^d cyclic regions, independently of the sizes of their
internal cycles. All edges leaving each region end in the common core. -/
theorem cyclic_branches_at_core (ends : E → Sym2 V) [Fintype (evenSpace ends)] [Fintype ι]
    (hH : (underlyingGraph ends).Connected) (K : Finset V) (hK : connectedRegion (underlyingGraph ends) K)
    (P : ι → Finset V) (hP : ∀ i, connectedRegion (underlyingGraph ends) (P i))
    (hdis : Pairwise (fun i j ↦ Disjoint (P i) (P j))) (hKdis : ∀ i, Disjoint (P i) K)
    (attach : ∀ i v, v ∈ P i → ∀ u ∉ P i, (underlyingGraph ends).Adj v u → u ∈ K)
    (W : Finset E) (d : ℕ)
    (hforest : (2/5:ℝ) ≤ (labelledForest ends W).dens)
    (cyclic : ∀ i, ∃ w : evenSpace ends, (labelSupport ends w).Nonempty ∧
      labelSupport ends w ⊆ internalLabels ends (P i))
    (hout : ∀ i, Disjoint (internalLabels ends (P i)) W)
    (hsize : ∀ i, (cutLabels ends (P i)).card ≤ d) : Fintype.card ι ≤ 3*2^d := by
  let H := underlyingGraph ends
  have complement (i) : (H.induce (P i:Set V)ᶜ).Connected := by
    apply connected_from_boundary H hH _ _ hK (fun _ hk ↦ Finset.disjoint_right.mp (hKdis i) hk)
    intro u hu v hv h
    exact attach i v (not_not.mp hv) u hu h.symm
  apply cyclic_cut_count ends hH P W d hforest hdis cyclic hout hsize
  · intro i j hn
    apply cut_disjoint_of_separation ends (hdis hn)
    intro u hu v hv ha
    exact Finset.disjoint_left.mp (hKdis j) hv (attach i u hu v (Finset.disjoint_right.mp (hdis hn) hv) ha)
  · intro i
    exact single_cut_components ends (P i) (hP i) (complement i)
  · intro i j hn
    apply double_cut_components ends _ _ (hdis hn) (hP i) (hP j)
    apply connected_from_boundary H hH _ _ hK
    · intro v hv h
      rcases mem_union.mp h with hi | hj
      · exact Finset.disjoint_left.mp (hKdis i) hi hv
      · exact Finset.disjoint_left.mp (hKdis j) hj hv
    · intro u hu v hv h
      have hnu : u ∉ P i ∪ P j := hu
      have hv' : v ∈ P i ∪ P j := not_not.mp hv
      rcases mem_union.mp hv' with hvi | hvj
      · exact attach i v hvi u (fun hh ↦ hnu (mem_union_left _ hh)) h.symm
      · exact attach j v hvj u (fun hh ↦ hnu (mem_union_right _ hh)) h.symm

end
end PancyclicPaper


/-! Bounding short connections by a pair of positions on two walks.
Within a pair of short arcs the girth forces all sufficiently short paths
with the same endpoints to agree. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V ι : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

omit [DecidableEq V] [Fintype V] in
private theorem segment_to_index {u v : V} (p : G.Walk u v) (i k : ℕ) (hk : 0 < k) (hi : i ≤ p.length) :
    ∃ q : G.Walk (p.getVert (i/k*k)) (p.getVert i),
      q.length ≤ k ∧ q.edges ⊆ p.edges := by
  have ht := Nat.div_mul_le_self i k
  let r := (p.take i).drop (i/k*k)
  have hs : (p.take i).getVert (i/k*k) = p.getVert (i/k*k) := by
    rw [Walk.take_getVert,inf_eq_right.mpr ht]
  refine ⟨r.copy hs rfl,?_,?_⟩
  · simp only [Walk.length_copy,r,Walk.drop_length,Walk.take_length,inf_eq_left.mpr hi]
    have hmod := Nat.mod_lt i hk
    have hsum := Nat.mod_add_div i k
    rw [Nat.mul_comm k] at hsum
    omega
  · simp only [Walk.edges_copy,r,Walk.edges_drop,Walk.edges_take]
    exact List.Sublist.subset ((List.drop_sublist ..).trans (List.take_sublist ..))

omit [Fintype V] in
private theorem separated_walks {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (hd : Disjoint p.support.toFinset q.support.toFinset) {u v} (t : G.Walk u v)
    (hu : u ∈ p.support) (hv : v ∈ q.support) (he : t.edgeSet ⊆ p.edgeSet ∪ q.edgeSet) : False := by
  have stay {u v} (w : G.Walk u v) (h : w.edgeSet ⊆ p.edgeSet ∪ q.edgeSet) (hx : u ∈ p.support) :
      v ∈ p.support := by
    induction w with
    | nil => exact hx
    | @cons u v x ha w ih =>
      have hhead := h (show s(u,v) ∈ (w.cons ha).edges by simp)
      have tail : w.edgeSet ⊆ p.edgeSet ∪ q.edgeSet := fun e he ↦ h (List.mem_cons_of_mem _ he)
      rcases hhead with hp | hq
      · exact ih tail (p.snd_mem_support_of_mem_edges hp)
      · exact (Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hx)
          (List.mem_toFinset.mpr (q.fst_mem_support_of_mem_edges hq))).elim
  exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr (stay t he hu)) (List.mem_toFinset.mpr hv)

omit [Fintype V] in
/-- The connectors can have different endpoints on each walk. They only
need pairwise disjoint edge sets and the indicated uniform length bound. -/
theorem count_short_connections [Fintype ι] {D k t : ℕ} (hg : noShortCycle G D)
    (hk : 0 < k) (hlen : 2*(2*k+t) ≤ D) {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (hsep : Disjoint p.support.toFinset q.support.toFinset)
    (x y : ι → V) (hx : ∀ i, x i ∈ p.support) (hy : ∀ i, y i ∈ q.support)
    (conn : ∀ i, G.Walk (x i) (y i)) (hsize : ∀ i, (conn i).length ≤ t)
    (hdis : Pairwise (fun i j ↦ Disjoint (conn i).edges.toFinset (conn j).edges.toFinset)) :
    Fintype.card ι ≤ (p.length/k+1)*(q.length/k+1) := by
  choose m hm hm' using fun i ↦ p.mem_support_iff_exists_getVert.mp (hx i)
  choose n hn hn' using fun i ↦ q.mem_support_iff_exists_getVert.mp (hy i)
  let code (i : ι) : Fin (p.length/k+1) × Fin (q.length/k+1) :=
    (⟨m i/k,Nat.lt_succ_of_le (Nat.div_le_div_right (hm' i))⟩,⟨n i/k,Nat.lt_succ_of_le (Nat.div_le_div_right (hn' i))⟩)
  let A (i : Fin (p.length/k+1)) := p.getVert (i.val*k)
  let B (i : Fin (q.length/k+1)) := q.getVert (i.val*k)
  have route (i : ι) : ∃ w : G.Walk (A (code i).1) (B (code i).2),
      w.IsPath ∧ w.length ≤ 2*k+t ∧ w.edgeSet ⊆ (p.edgeSet ∪ q.edgeSet) ∪ (conn i).edgeSet := by
    obtain ⟨s,hs,hse⟩ := segment_to_index p (m i) k hk (hm' i)
    obtain ⟨s',hs',hse'⟩ := segment_to_index q (n i) k hk (hn' i)
    let w := ((s.copy rfl (hm i)).append (conn i)).append (s'.copy rfl (hn i)).reverse
    refine ⟨w.bypass,w.bypass_isPath,?_,?_⟩
    · apply w.length_bypass_le_length.trans
      simp only [w,Walk.length_append,Walk.length_reverse,Walk.length_copy]
      have := hsize i; omega
    · intro e he
      have hh := w.edges_bypass_subset_edges he
      simp only [w,Walk.edges_append,Walk.edges_copy,Walk.edges_reverse,List.mem_append,List.mem_reverse] at hh
      rcases hh with (h | h) | h
      · exact Or.inl (Or.inl (hse h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (hse' h))
  have hi : Function.Injective code := by
    intro i j he
    by_contra hne
    obtain ⟨r,hr,hrl,hri⟩ := route i
    have h := route j
    rw [← he] at h
    obtain ⟨s,hs,hsl,hsj⟩ := h
    have eq := short_walk_unique G hg r s hr.isTrail.edges_nodup.isChain hs.isTrail.edges_nodup.isChain
      (by omega)
    rw [← eq] at hsj
    apply separated_walks p q hsep r (p.getVert_mem_support _) (q.getVert_mem_support _)
    intro e he'
    rcases hri he' with h | hi
    · exact h
    rcases hsj he' with h | hj
    · exact h
    exact (Finset.disjoint_left.mp (hdis hne) (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)).elim
  simpa using Fintype.card_le_of_injective code hi

end
end PancyclicPaper


/-! Handshaking in the labelled graph and in its residual simple graph.
The degree counts both ends of a loop. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def labelDegree (ends : E → Sym2 V) (v : V) : ℕ := ∑ e, (ends e).toMultiset.count v

omit [Fintype V] [DecidableEq E] in
theorem incident_le_degree (ends : E → Sym2 V) (v : V) :
    (incidentLabels ends v).card ≤ labelDegree ends v := by
  rw [incidentLabels,card_eq_sum_ones, sum_filter]
  refine sum_le_sum fun e _ ↦ ?_
  split_ifs with h
  · exact Multiset.count_pos.mpr (Sym2.mem_toMultiset.mpr h)
  · exact Nat.zero_le _

omit [DecidableEq E] in
theorem label_handshake (ends : E → Sym2 V) :
    ∑ v, labelDegree ends v = 2 * Fintype.card E := by
  simp only [labelDegree, sum_comm (γ := V)]
  have two (e : E) : ∑ v, (ends e).toMultiset.count v = 2 := by
    rw [← Sym2.card_toMultiset (ends e)]
    exact Multiset.sum_count_eq_card (fun a _ ↦ mem_univ a)
  simp [two, Nat.mul_comm]

omit [DecidableEq E] in
/-- With all but the marked vertices cubic, both bounds for the number
of ambient vertices follow from the rank and the total degree. -/
theorem vertex_rank_bounds (ends : E → Sym2 V) (hc : (underlyingGraph ends).Connected)
    (P : Finset V) (hd : ∀ v, labelDegree ends v ≤ 3)
    (hreg : ∀ v ∉ P, labelDegree ends v = 3) :
    let r := Module.finrank Bit (evenSpace ends)
    2*r ≤ Fintype.card V + 2 ∧ Fintype.card V + 2 ≤ 2*r + 3*P.card := by
  have rank := cycle_rank_formula ends
  rw [card_connectedComponent_eq_one_iff.mpr hc] at rank
  have hsum := label_handshake ends
  have hi : ∑ v, labelDegree ends v ≤ 3*Fintype.card V := by
    simpa [mul_comm] using (sum_le_sum (s := (univ : Finset V)) fun v _ ↦ hd v)
  have outside : ∑ v ∈ Pᶜ, labelDegree ends v = Pᶜ.card * 3 := by
    rw [sum_congr rfl (fun v hv ↦ hreg v (mem_compl.mp hv)),sum_const,smul_eq_mul]
  have partition := sum_add_sum_compl P (labelDegree ends)
  rw [outside, card_compl] at partition
  have := P.card_le_univ
  dsimp only
  omega

omit [Fintype V] [DecidableEq E] in
theorem embedded_degree_le {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] {ends : E → Sym2 V} (f : LabelEmbedding G ends) (x : X) :
    G.degree x ≤ (incidentLabels ends (f.vertex x)).card := by
  let embed (e : G.incidenceSet x) : incidentLabels ends (f.vertex x) :=
    ⟨f.edge ⟨e.val,e.prop.1⟩,mem_filter.mpr ⟨mem_univ _,by
      rw [f.endpoints]
      exact Sym2.mem_map.mpr ⟨x,e.prop.2,rfl⟩⟩⟩
  have hi : Function.Injective embed := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 X) (f.edge.injective (congrArg Subtype.val h)))
  simpa only [Fintype.card_coe,card_incidenceSet_eq_degree] using Fintype.card_le_of_injective _ hi

/-- Under the two simplicity conclusions of short-cycle removal every
surviving label gives a distinct edge of the induced graph. -/
theorem surviving_edge_count (ends : E → Sym2 V) (W : Finset E) (U : Finset V)
    (hl : ∀ e ∈ survivingLabels ends W U, ¬(ends e).IsDiag)
    (hp : (survivingLabels ends W U : Set E).InjOn ends) :
    (survivingLabels ends W U).card = (residualGraph ends W U).edgeFinset.card := by
  let J := residualGraph ends W U
  let vertex := Function.Embedding.subtype (fun v : V ↦ v ∈ (U : Set V)ᶜ)
  have eq : (survivingLabels ends W U).image ends = J.edgeFinset.map vertex.sym2Map := by
    ext d
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective d
    constructor
    · rintro h
      obtain ⟨e,he,hab⟩ := mem_image.mp h
      obtain ⟨hw,hu⟩ := (mem_filter.mp he).2
      let x : ((U : Set V)ᶜ : Set V) := ⟨a,hu _ (hab ▸ Sym2.mem_mk_left ..)⟩
      let y : ((U : Set V)ᶜ : Set V) := ⟨b,hu _ (hab ▸ Sym2.mem_mk_right ..)⟩
      have hne : a ≠ b := fun h ↦ hl _ he (hab ▸ Sym2.mk_isDiag_iff.mpr h)
      exact mem_map.mpr ⟨s(x,y),J.mem_edgeFinset.mpr (show J.Adj x y from ⟨⟨⟨e,hw⟩,hab⟩,hne⟩),rfl⟩
    · rintro h
      obtain ⟨g,hg,hval⟩ := mem_map.mp h
      obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective g
      obtain ⟨⟨⟨e,hw⟩,he⟩,_⟩ := J.mem_edgeFinset.mp hg
      change ends e = s(x.val,y.val) at he
      refine mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hw,?_⟩,he.trans hval⟩
      intro v hv
      rw [he,Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact x.prop
      · exact y.prop
  simpa only [card_image_of_injOn hp,card_map] using congrArg card eq

/-- A deleted edge consumes at least one incidence in the deleted vertex
set, including when the edge is a loop. -/
private theorem deleted_labels_le (ends : E → Sym2 V) (W : Finset E) (U : Finset V)
    (hw : ∀ e ∈ W, ∃ v ∈ U, v ∈ ends e) :
    (survivingLabels ends W U)ᶜ.card ≤ ∑ v ∈ U, labelDegree ends v := by
  have subset : (survivingLabels ends W U)ᶜ ⊆ U.biUnion (incidentLabels ends) := by
    intro e he
    have missed := mem_compl.mp he
    by_cases h : e ∈ W
    · obtain ⟨v,hv,hh⟩ := hw e h
      exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    · by_contra h'
      apply missed
      exact mem_filter.mpr ⟨mem_univ _,h,fun v hv hu ↦
        h' (mem_biUnion.mpr ⟨v,hu,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)⟩
  exact (card_le_card subset).trans (card_biUnion_le.trans
    (sum_le_sum fun v _ ↦ incident_le_degree ends v))

/-- The mean deficit is at most three times the ratio of deleted to
remaining vertices. All edges marked separately must meet the deleted
vertices. -/
theorem residual_mean_deficit (ends : E → Sym2 V) (W : Finset E) (U : Finset V)
    (hw : ∀ e ∈ W, ∃ v ∈ U, v ∈ ends e)
    (hd : ∀ v, labelDegree ends v ≤ 3) (hreg : ∀ v ∉ U, labelDegree ends v = 3)
    (hl : ∀ e ∈ survivingLabels ends W U, ¬(ends e).IsDiag)
    (hp : (survivingLabels ends W U : Set E).InjOn ends) :
    meanDeficit (residualGraph ends W U) ≤
      3*(U.card:ℝ)/Fintype.card ((U : Set V)ᶜ : Set V) := by
  let J := residualGraph ends W U
  let N := Fintype.card ((U : Set V)ᶜ : Set V)
  have hN : N = Uᶜ.card := by
    exact Fintype.card_of_subtype Uᶜ (fun v ↦ mem_compl)
  have high : ∑ v ∈ U, labelDegree ends v ≤ 3*U.card := by
    simpa [mul_comm] using sum_le_sum (s := U) fun v _ ↦ hd v
  have outside : ∑ v ∈ Uᶜ, labelDegree ends v = N*3 := by
    rw [hN,sum_congr rfl (fun v hv ↦ hreg v (mem_compl.mp hv)),sum_const,smul_eq_mul]
  have part := sum_add_sum_compl U (labelDegree ends)
  rw [outside,label_handshake] at part
  have deleted := deleted_labels_le ends W U hw
  rw [card_compl,surviving_edge_count ends W U hl hp] at deleted
  have hand := J.sum_degrees_eq_twice_card_edges
  have bound : 3*N ≤ (∑ v, J.degree v) + 3*U.card := by
    change _ - J.edgeFinset.card ≤ _ at deleted
    omega
  have cast : (3:ℝ)*N ≤ (∑ v, (J.degree v:ℝ)) + 3*(U.card:ℝ) := by exact_mod_cast bound
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  change ∑ v, (3-(J.degree v:ℝ)) ≤ _
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  change (N:ℝ)*3 - _ ≤ _
  linarith


end
end PancyclicPaper


/-! In a subcubic graph a forest proportion above the proposed bound
forces a pair of disjoint cycles with many shared components. This form
keeps the rank, the marked vertices, and the numerical parameters as
inputs, and constructs the residual graph by short-cycle removal. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (ends : E → Sym2 V) [Fintype (evenSpace ends)]

/-- The set of marked labels can be any collection whose edges touch P.
In particular it can contain every edge meeting P. -/
theorem many_links_of_large_forest (hc : (underlyingGraph ends).Connected)
    (P : Finset V) (W : Finset E) (marked : ∀ e ∈ W, ∃ v ∈ P, v ∈ ends e)
    (hd : ∀ v, labelDegree ends v ≤ 3) (hreg : ∀ v ∉ P, labelDegree ends v = 3)
    {r D s L k K b cap : ℕ} (rank : Module.finrank Bit (evenSpace ends) = r)
    (hD : 2 ≤ D) (hs : 2*s ≤ D) (hk : 0 < k) (hK : k < K+1) (hL : 2*K ≤ L)
    (horder : P.card + cap + 2 ≤ r) (hP : 3*P.card ≤ r)
    {ε : ℝ} (hε : 0 < ε)
    (hcap : (2*D:ℝ)*((2*D:ℝ)^3+1)*2^D ≤ cap*(4*ε))
    (δ : ℝ) (δbound : 3*((P.card:ℝ)+cap)/r ≤ δ) (δlt : δ < 1)
    (c : ℝ) (cpos : 0 < c) (clower : c ≤ 1-L*δ/2-9*r/(2:ℝ)^k)
    (numeric : (1+(2:ℝ)^b*((L:ℝ)^5/2^s))*(1+(3/2:ℝ)*L^2/2^s) /
      (c*Real.log (((K+1:ℕ):ℝ)/k)) ≤ ε)
    (hforest : 1/2+ε < ((labelledForest ends W).dens:ℝ)) :
    ∃ S : Finset V, S.card ≤ cap ∧
      (∀ v ∈ S, ∃ T, cyclicSupport ends T ∧ Disjoint T W ∧ T.card ≤ D ∧
        v ∈ labelVertices ends T ∧ labelVertices ends T ⊆ S) ∧
      let J := residualGraph ends W (S ∪ P)
      noShortCycle J D ∧ ∃ f : LabelEmbedding J ends,
        (∀ x, f.vertex x = x.val) ∧ (∀ e, f.edge e ∉ W) ∧
        ∃ C ∈ cycleFamily J L, ∃ T ∈ cycleFamily J L,
          Disjoint (cycleVertices C) (cycleVertices T) ∧
          b+1 < (mutualComponents ends (f.labels C) (f.labels T)).card := by
  obtain ⟨S,hcard,hcontains,hcover⟩ := labelled_short_cover ends hc W D ε hε hforest.le
  have hScap : S.card ≤ cap := by
    exact_mod_cast (le_of_mul_le_mul_right (hcard.trans hcap) (by positivity : 0 < 4*ε))
  let U := S ∪ P
  let X := ((U:Set V)ᶜ : Set V)
  let J := residualGraph ends W U
  have hU : U.card ≤ P.card + cap := by
    have := card_union_le S P
    dsimp [U]; omega
  have remain : Fintype.card X + U.card = Fintype.card V := by
    have he : Fintype.card X = Uᶜ.card := Fintype.card_of_subtype Uᶜ (fun _ ↦ mem_compl)
    rw [he,card_compl]; exact Nat.sub_add_cancel U.card_le_univ
  have bounds := vertex_rank_bounds ends hc P hd hreg
  dsimp only at bounds
  rw [rank] at bounds
  have lo : r ≤ Fintype.card X := by omega
  have hi : Fintype.card X ≤ 3*r := by omega
  have hr : 0 < r := by omega
  let : Nonempty X := Fintype.card_pos_iff.mp (lt_of_lt_of_le hr lo)
  have covered : ∀ T : Finset E, cyclicSupport ends T → Disjoint T W → T.card ≤ D →
      ∃ v ∈ U, v ∈ labelVertices ends T := by
    intro T hT hw ht
    obtain ⟨v,hv,hh⟩ := hcover T hT hw ht
    exact ⟨v,mem_union_left _ hv,hh⟩
  obtain ⟨hnodiag,hinj⟩ := residual_simple ends hD W covered
  have hg := residual_girth ends W (P := P) hcover
  obtain ⟨f,hf,hout⟩ := residual_embedding ends W U
  have hdeg (x : X) : (incidentLabels ends (f.vertex x)).card ≤ 3 :=
    (incident_le_degree ends _).trans (hd _)
  have hj (x : X) : J.degree x ≤ 3 := (embedded_degree_le J f x).trans (hdeg x)
  have deficit : meanDeficit J ≤ δ := by
    have m := residual_mean_deficit ends W U (fun e he ↦ by
      obtain ⟨v,hv,h⟩ := marked e he
      exact ⟨v,mem_union_right _ hv,h⟩) hd
      (fun v hv ↦ hreg v (fun h ↦ hv (mem_union_right _ h))) hnodiag hinj
    apply m.trans (le_trans _ δbound)
    change 3*(U.card:ℝ)/Fintype.card X ≤ _
    gcongr
    · exact_mod_cast hU
  have coef : c ≤ 1 - L*meanDeficit J/2-3*Fintype.card X/(2:ℝ)^k := by
    apply clower.trans
    have hh : 3*(Fintype.card X:ℝ) ≤ 9*r := by exact_mod_cast (show 3*Fintype.card X ≤ 9*r by omega)
    gcongr
  refine ⟨S,hScap,hcontains,hg,f,hf,hout,?_⟩
  by_contra! hlinks
  have hbound := forest_from_residual f hc (fun x p hp ↦ hs.trans_lt (hg x p hp)) hj hdeg W
    (fun C _ ↦ Finset.disjoint_left.mpr fun e he hw ↦ by
      obtain ⟨i,_,rfl⟩ := mem_map.mp he
      exact hout i hw) hlinks (deficit.trans_lt δlt) hk hK hL (cpos.trans_le coef)
  have hlog : 0 < Real.log (((K+1:ℕ):ℝ)/k) :=
    Real.log_pos ((one_lt_div (by exact_mod_cast hk)).mpr (by exact_mod_cast hK))
  apply (not_lt_of_ge (hbound.trans (add_le_add_right (le_trans _ numeric) _))) hforest
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos cpos hlog)
  exact mul_le_mul_of_nonneg_right coef hlog.le

end
end PancyclicPaper


/-! Each small shared component outside the deleted vertices supplies a
short walk in the residual graph. Paths from distinct components have
disjoint edge sets. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X V E : Type*} [DecidableEq V] [DecidableEq X] [DecidableEq E]
variable [Fintype V] [Fintype X] [Fintype E]

theorem cycle_vertices_support {G : SimpleGraph V} {x} (p : G.Walk x x) (hp : p.IsCycle) :
    cycleVertices p.edges.toFinset = p.support.toFinset := by
  classical
  ext w
  simpa only [cycleVertices,mem_filter,mem_univ,true_and,List.mem_toFinset] using
    (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil (w := w)).symm

private theorem small_components
    (H : SimpleGraph V) (J : SimpleGraph X) (f : X → V)
    {d k t : ℕ} (hg : noShortCycle J d) (hk : 0 < k) (hlen : 2*(2*k+t) ≤ d)
    {a b c e : X} (p : J.Walk a b) (q : J.Walk c e) (hd : Disjoint p.support.toFinset q.support.toFinset)
    (T : Finset H.ConnectedComponent)
    (hits : ∀ i ∈ T, (∃ x ∈ p.support, H.connectedComponentMk (f x) = i) ∧
      ∃ x ∈ q.support, H.connectedComponentMk (f x) = i)
    (back : ∀ i : T, ∃ m : i.val.toSimpleGraph →g J, ∀ x, f (m x) = x.val)
    (inj : Function.Injective f) (size : ∀ i ∈ T, Nat.card i ≤ t+1) :
    T.card ≤ (p.length/k+1)*(q.length/k+1) := by
  choose x hx hxc using fun i : T ↦ (hits i i.prop).1
  choose y hy hyc using fun i : T ↦ (hits i i.prop).2
  choose m hm using back
  have route (i : T) : ∃ w : J.Walk (x i) (y i), w.length ≤ t ∧
      ∀ v ∈ w.support, H.connectedComponentMk (f v) = i.val := by
    let u : i.val := ⟨f (x i),hxc i⟩
    let v : i.val := ⟨f (y i),hyc i⟩
    obtain ⟨r⟩ := i.val.connected_toSimpleGraph.preconnected u v
    let s := r.bypass
    let w := (s.map (m i)).copy (inj (hm i u)) (inj (hm i v))
    refine ⟨w,?_,?_⟩
    · simp only [w,Walk.length_copy,Walk.length_map]
      have := size _ i.prop
      have := r.bypass_isPath.length_lt_natCard
      change r.bypass.length ≤ t
      omega
    · intro v hv
      simp only [w,Walk.support_copy,Walk.support_map,List.mem_map] at hv
      obtain ⟨u,_,rfl⟩ := hv
      rw [hm]
      exact u.prop
  choose walk hlength stay using route
  have hdis : Pairwise (fun i j ↦ Disjoint (walk i).edges.toFinset (walk j).edges.toFinset) := by
    intro i j hn
    apply Finset.disjoint_left.mpr
    intro edge hi hj
    let v := (edge.out).1
    have hv : v ∈ edge := Sym2.out_fst_mem _
    exact hn (Subtype.ext ((stay i v ((walk i).mem_support_of_mem_edges (List.mem_toFinset.mp hi) hv)).symm.trans
      (stay j v ((walk j).mem_support_of_mem_edges (List.mem_toFinset.mp hj) hv))))
  simpa only [Fintype.card_coe] using count_short_connections hg hk hlen p q hd x y hx hy walk hlength hdis

/-- In the graph obtained by deleting the two cycle edge sets, count
shared components small enough to connect the two cycles in t steps. -/
theorem small_mutual_components (ends : E → Sym2 V) (W : Finset E) (U : Finset V)
    (marked : ∀ e ∈ W, ∃ v ∈ U, v ∈ ends e)
    (f : LabelEmbedding (residualGraph ends W U) ends) (vertex : ∀ x, f.vertex x = x.val)
    {C B} (hc : isCycleSet (residualGraph ends W U) C) (hb : isCycleSet (residualGraph ends W U) B)
    (dis : Disjoint (cycleVertices C) (cycleVertices B))
    {d k t : ℕ} (hg : noShortCycle (residualGraph ends W U) d) (hk : 0 < k) (hlen : 2*(2*k+t) ≤ d)
    (T : Finset (graphAfter ends (f.labels C ∪ f.labels B)).ConnectedComponent)
    (hT : T ⊆ mutualComponents ends (f.labels C) (f.labels B))
    (avoid : ∀ i ∈ T, ∀ v ∈ i.supp, v ∉ U) (size : ∀ i ∈ T, Nat.card i ≤ t+1) :
    T.card ≤ (C.card/k+1)*(B.card/k+1) := by
  let J := residualGraph ends W U
  let H := graphAfter ends (f.labels C ∪ f.labels B)
  obtain ⟨u,p,hp,rfl⟩ := hc
  obtain ⟨v,q,hq,rfl⟩ := hb
  have hpC : isCycleSet J p.edges.toFinset := ⟨u,p,hp,rfl⟩
  have hqC : isCycleSet J q.edges.toFinset := ⟨v,q,hq,rfl⟩
  rw [cycle_vertices_support p hp,cycle_vertices_support q hq] at dis
  rw [List.toFinset_card_of_nodup hp.edges_nodup,List.toFinset_card_of_nodup hq.edges_nodup,
    Walk.length_edges,Walk.length_edges]
  apply small_components H J f.vertex hg hk hlen p q dis T _ _ f.vertex.injective size
  · intro i hi
    have hit := mem_inter.mp (hT hi)
    rw [f.labels_vertices hpC,cycle_vertices_support p hp] at hit
    rw [f.labels_vertices hqC,cycle_vertices_support q hq] at hit
    constructor
    · obtain ⟨_,h,rfl⟩ := mem_image.mp hit.1
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact ⟨_,List.mem_toFinset.mp hx,rfl⟩
    · obtain ⟨_,h,rfl⟩ := mem_image.mp hit.2
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact ⟨_,List.mem_toFinset.mp hx,rfl⟩
  · intro i
    let lift (x : i.val) : ((U:Set V)ᶜ : Set V) := ⟨x.val,avoid i.val i.prop x.val x.prop⟩
    refine ⟨⟨lift,fun {a b} h ↦ ?_⟩,fun _ ↦ vertex _⟩
    obtain ⟨⟨⟨e,_⟩,he⟩,hne⟩ := h
    change ends e = s(a.val,b.val) at he
    have hw : e ∉ W := by
      intro h
      obtain ⟨z,hz,hm⟩ := marked e h
      rw [he,Sym2.mem_iff] at hm
      rcases hm with rfl | rfl
      · exact (lift a).prop hz
      · exact (lift b).prop hz
    exact ⟨⟨⟨e,hw⟩,he⟩,hne⟩

end
end PancyclicPaper


/-! A component with no internal circulation has at most three times
as many vertices as attachment vertices if the others are cubic. Edge
labels may have multiplicity throughout this count. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (ends : E → Sym2 V)

def componentLabels (A : Finset E) (i : (graphAfter ends A).ConnectedComponent) : Finset E :=
  internalLabels ends i.supp.toFinset \ A

omit [DecidableEq E] [Fintype V] [Fintype E] in
theorem same_component_on_label {A : Finset E} {e : E} (he : e ∉ A) {x y : V}
    (hx : x ∈ ends e) (hy : y ∈ ends e) :
    (graphAfter ends A).connectedComponentMk x = (graphAfter ends A).connectedComponentMk y := by
  by_cases h : x = y
  · rw [h]
  · exact ConnectedComponent.sound (Adj.reachable (show (graphAfter ends A).Adj x y from
      ⟨⟨⟨e,he⟩,(Sym2.mem_and_mem_iff h).mp ⟨hx,hy⟩⟩,h⟩))

theorem mem_componentLabels {A : Finset E} {e : E} {v : V} (hv : v ∈ ends e)
    (i : (graphAfter ends A).ConnectedComponent) :
    e ∈ componentLabels ends A i ↔ e ∉ A ∧ v ∈ i.supp := by
  constructor
  · intro h
    obtain ⟨hi,he⟩ := mem_sdiff.mp h
    exact ⟨he,Set.mem_toFinset.mp ((mem_internal ends).mp hi v hv)⟩
  · rintro ⟨he,h⟩
    exact mem_sdiff.mpr ⟨(mem_internal ends).mpr (fun u hu ↦ Set.mem_toFinset.mpr
      ((same_component_on_label ends he hu hv).trans h)),he⟩

/-- Injection of a forest's labels into a dimension bounded by the
number of vertices that carry them. Isolated ambient vertices do not
contribute to the count. -/
theorem independent_card_le_vertices (I : Finset E) (Y : Finset V)
    (ind : independentLabels ends I) (within : I ⊆ internalLabels ends Y) : I.card ≤ Y.card := by
  let A := Iᶜ
  let H := graphAfter ends A
  have hz (z : (observeEdges ends A).ker) : z = 0 := by
    apply Subtype.ext
    apply ind z.val
    intro e he
    by_contra hm
    have h := congrFun (LinearMap.mem_ker.mp z.prop) (⟨e,mem_compl.mpr hm⟩ : A)
    change z.val.val e = 0 at h
    exact zero_ne_one (h.symm.trans (mem_filter.mp he).2)
  have sub : Subsingleton (observeEdges ends A).ker := ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  have rank0 := (unobservedEquiv ends A).finrank_eq
  have hzero := (Module.finrank_zero_iff (R := Bit) (M := (observeEdges ends A).ker)).mpr sub
  have hr := rank0.symm.trans hzero
  have rank := cycle_rank_formula (remaining ends A)
  rw [hr,zero_add] at rank
  have count : Fintype.card {e // e ∉ A} = I.card := by
    apply Fintype.card_of_subtype
    intro e
    simp [A]
  rw [count] at rank
  let f (v : ↥(Yᶜ : Finset V)) := H.connectedComponentMk v.val
  have isolate (v : ↥(Yᶜ : Finset V)) {u} (p : H.Walk v.val u) : v.val = u := by
    cases p with
    | nil => rfl
    | cons h _ =>
      obtain ⟨⟨⟨e,he⟩,hv⟩,_⟩ := h
      change ends e = s(v.val,_) at hv
      have hI : e ∈ I := by simpa only [A,mem_compl,not_not] using he
      exact (mem_compl.mp v.prop ((mem_internal ends).mp (within hI) _ (hv ▸ Sym2.mem_mk_left ..))).elim
  have hf : Function.Injective f := fun v _ h ↦ Subtype.ext (isolate v (ConnectedComponent.exact h).some)
  have size := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := ↥Yᶜ),Fintype.card_coe, card_compl] at size
  change _ = I.card + Nat.card H.ConnectedComponent at rank
  omega

/-- Count the cubic vertices by incidences that remain inside this
component. No lower degree bound is needed on the attachment vertices. -/
theorem acyclic_component_size (A : Finset E) (i : (graphAfter ends A).ConnectedComponent)
    (ind : independentLabels ends (componentLabels ends A i))
    (reg : ∀ v ∈ i.supp, v ∉ labelVertices ends A → labelDegree ends v = 3) :
    Nat.card i ≤ 3*(i.supp.toFinset ∩ labelVertices ends A).card := by
  let I := componentLabels ends A i
  let Y := i.supp.toFinset
  let B := labelVertices ends A
  have edges : I.card ≤ Y.card :=
    independent_card_le_vertices ends I Y ind (fun _ h ↦ (mem_sdiff.mp h).1)
  have full (v) (hv : v ∈ Y \ B) :
      ∑ e : I, (ends e.val).toMultiset.count v = 3 := by
    obtain ⟨hy,hB⟩ := mem_sdiff.mp hv
    rw [← reg v (Set.mem_toFinset.mp hy) hB]
    change ∑ e : I, (ends e.val).toMultiset.count v = ∑ e, (ends e).toMultiset.count v
    rw [sum_coe_sort I (fun e : E ↦ (ends e).toMultiset.count v)]
    apply sum_subset (subset_univ _) (fun e _ he ↦ ?_)
    apply Multiset.count_eq_zero.mpr
    intro h
    have hve := Sym2.mem_toMultiset.mp h
    have hA : e ∉ A := fun ha ↦ hB (mem_filter.mpr ⟨mem_univ _,e,ha,hve⟩)
    exact he ((mem_componentLabels ends hve i).mpr ⟨hA,Set.mem_toFinset.mp hy⟩)
  have lower : (Y \ B).card*3 ≤ 2*I.card := by
    have h := sum_le_univ_sum_of_nonneg (s := Y \ B)
      (f := labelDegree (fun e : I ↦ ends e.val)) (fun v ↦ Nat.zero_le _)
    rw [label_handshake,Fintype.card_coe] at h
    simpa only [labelDegree,sum_congr rfl full,sum_const,smul_eq_mul] using h
  have split := card_sdiff_add_card_inter Y B
  have eq : Nat.card i = Y.card := i.ncard_supp.symm.trans i.supp.ncard_eq_toFinset_card'
  change Nat.card i ≤ 3*(Y ∩ B).card
  omega

end
end PancyclicPaper


/-! Count shared components by their contacts with the marked vertices,
by their number of endpoints on the two cycles, and by short paths.
Only cyclic components with few endpoints remain. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (ends : E → Sym2 V)

omit [DecidableEq E] [Fintype E] in
private def avoiding_edges_on (A : Finset E) (P : Finset V)
    (hd : Disjoint (labelVertices ends A) P) :
    (underlyingGraph ends).induce (P:Set V) →g graphAfter ends A := by
  refine ⟨Subtype.val, fun {a b} h ↦ ?_⟩
  obtain ⟨⟨e,he⟩,hn⟩ := h
  exact ⟨⟨⟨e,fun ha ↦ Finset.disjoint_left.mp hd
    (mem_filter.mpr ⟨mem_univ _,e,ha,he ▸ Sym2.mem_mk_left ..⟩) a.prop⟩,he⟩,hn⟩

omit [DecidableEq E] [Fintype E] in
theorem marked_component_count (A : Finset E) (P : Finset V)
    (hd : Disjoint (labelVertices ends A) P) :
    (touchedComponents (graphAfter ends A) P).card ≤
      Nat.card ((underlyingGraph ends).induce (P:Set V)).ConnectedComponent := by
  let J := (underlyingGraph ends).induce (P:Set V)
  let inc := avoiding_edges_on ends A P hd
  let tag := ConnectedComponent.map inc
  let := Fintype.ofFinite J.ConnectedComponent
  have hsub : touchedComponents (graphAfter ends A) P ⊆ (univ : Finset J.ConnectedComponent).image tag := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    refine mem_image.mpr ⟨J.connectedComponentMk ⟨v,hv⟩,mem_univ _,?_⟩
    rfl
  exact (card_le_card hsub).trans (card_image_le.trans_eq (by rw [card_univ,Nat.card_eq_fintype_card]))

private theorem many_terminals (H : SimpleGraph V) (B : Finset V) (T : Finset H.ConnectedComponent)
    (t : ℕ) (h : ∀ i ∈ T, t < (i.supp.toFinset ∩ B).card) :
    T.card ≤ B.card/(t+1) := by
  let parts (i : H.ConnectedComponent) := i.supp.toFinset ∩ B
  have hd : (T : Set H.ConnectedComponent).PairwiseDisjoint parts := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hn (ConnectedComponent.eq_of_common_vertex
      (Set.mem_toFinset.mp (mem_inter.mp hi).1) (Set.mem_toFinset.mp (mem_inter.mp hj).1))
  have sub : T.biUnion parts ⊆ B := by
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hi).2
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  calc
    _ = ∑ _i ∈ T, (t+1) := by simp
    _ ≤ ∑ i ∈ T, (parts i).card := sum_le_sum fun i hi ↦ h i hi
    _ = _ := (card_biUnion hd).symm
    _ ≤ _ := card_le_card sub

private theorem packed_avoids_independent {S : Finset V} {A : Finset E}
    (hd : Disjoint (labelVertices ends A) S)
    (supports : ∀ v ∈ S, ∃ T, cyclicSupport ends T ∧ v ∈ labelVertices ends T ∧ labelVertices ends T ⊆ S)
    (i : (graphAfter ends A).ConnectedComponent)
    (hind : independentLabels ends (componentLabels ends A i)) :
    ∀ v ∈ i.supp, v ∉ S := by
  intro v hi hv
  obtain ⟨T,hT,hvT,hsub⟩ := supports v hv
  have dis : Disjoint A T := labels_disjoint_of_vertices ends (Finset.disjoint_of_subset_right hsub hd)
  have leH : graphOfLabels ends T ≤ graphAfter ends A := by
    rintro a b ⟨⟨e,he,hab⟩,hn⟩
    exact ⟨⟨⟨e,Finset.disjoint_right.mp dis he⟩,hab⟩,hn⟩
  obtain ⟨z,hz,hn⟩ := hT.2
  apply hn (hind z ?_)
  rw [hz]
  intro e he
  let u := (ends e).out.1
  have hu := Sym2.out_fst_mem (ends e)
  apply (mem_componentLabels ends hu i).mpr
  have hr := (hT.1.2.2 _ (mem_filter.mpr ⟨mem_univ _,e,he,hu⟩) v hvT).mono leH
  exact ⟨Finset.disjoint_right.mp dis he,(ConnectedComponent.sound hr).trans hi⟩

def cyclicSmallLinks (A B : Finset E) (P : Finset V) (t : ℕ) :=
  (mutualComponents ends A B).filter fun i ↦
    i ∉ touchedComponents (graphAfter ends (A ∪ B)) P ∧
    (i.supp.toFinset ∩ labelVertices ends (A ∪ B)).card ≤ t ∧
    ¬independentLabels ends (componentLabels ends (A ∪ B) i)

/-- A finite version of the link count with exactly one class left to
bound by the small-cut probability estimate. -/
theorem mutual_component_partition (P S : Finset V) (W : Finset E)
    (marked : ∀ e ∈ W, ∃ v ∈ P, v ∈ ends e)
    (reg : ∀ v ∉ P, labelDegree ends v = 3)
    (supports : ∀ v ∈ S, ∃ T, cyclicSupport ends T ∧ v ∈ labelVertices ends T ∧ labelVertices ends T ⊆ S)
    (f : LabelEmbedding (residualGraph ends W (S ∪ P)) ends) (vertex : ∀ x, f.vertex x = x.val)
    {C B} (hc : isCycleSet (residualGraph ends W (S ∪ P)) C)
    (hb : isCycleSet (residualGraph ends W (S ∪ P)) B) (dis : Disjoint (cycleVertices C) (cycleVertices B))
    {d k t : ℕ} (hg : noShortCycle (residualGraph ends W (S ∪ P)) d) (hk : 0 < k)
    (hlen : 2*(2*k+3*t) ≤ d) :
    (mutualComponents ends (f.labels C) (f.labels B)).card ≤
      Nat.card ((underlyingGraph ends).induce (P:Set V)).ConnectedComponent + (C.card+B.card)/(t+1) +
        (C.card/k+1)*(B.card/k+1) + (cyclicSmallLinks ends (f.labels C) (f.labels B) P t).card := by
  let A := f.labels C ∪ f.labels B
  let H := graphAfter ends A
  let M := mutualComponents ends (f.labels C) (f.labels B)
  let Q := labelVertices ends A
  let markedComps := touchedComponents H P
  let large := M.filter fun i ↦ t < (i.supp.toFinset ∩ Q).card
  let trees := M.filter fun i ↦ i ∉ markedComps ∧ (i.supp.toFinset ∩ Q).card ≤ t ∧
    independentLabels ends (componentLabels ends A i)
  let cyclic := cyclicSmallLinks ends (f.labels C) (f.labels B) P t
  have cover : M ⊆ ((markedComps ∪ large) ∪ trees) ∪ cyclic := by
    intro i hi
    simp only [large,trees,cyclic,cyclicSmallLinks,mem_union,mem_filter]
    change ((_ ∨ i ∈ M ∧ _) ∨ i ∈ M ∧ _) ∨ i ∈ M ∧ _
    by_cases hm : i ∈ markedComps
    · exact Or.inl (Or.inl (Or.inl hm))
    by_cases ht : t < (i.supp.toFinset ∩ Q).card
    · exact Or.inl (Or.inl (Or.inr ⟨hi,ht⟩))
    by_cases ind : independentLabels ends (componentLabels ends A i)
    · exact Or.inl (Or.inr ⟨hi,hm,le_of_not_gt ht,ind⟩)
    · exact Or.inr ⟨hi,hm,le_of_not_gt ht,ind⟩
  have Qeq : Q = (cycleVertices C).map f.vertex ∪ (cycleVertices B).map f.vertex := by
    rw [← f.labels_vertices hc,← f.labels_vertices hb]
    ext v
    simp only [Q,A,labelVertices,mem_filter,mem_univ,true_and,mem_union]
    grind
  have Qsize : Q.card ≤ C.card+B.card := by
    rw [Qeq]
    apply (card_union_le _ _).trans
    simpa only [card_map] using Nat.add_le_add (cycle_vertex_count_le _ hc) (cycle_vertex_count_le _ hb)
  have avoid : Disjoint Q (S ∪ P) := by
    rw [Qeq]
    apply Finset.disjoint_left.mpr
    intro v hv
    rcases mem_union.mp hv with hv | hv <;> obtain ⟨x,_,rfl⟩ := mem_map.mp hv <;>
      rw [vertex] <;> exact x.prop
  have hmark := marked_component_count ends A P (Finset.disjoint_of_subset_right subset_union_right avoid)
  have hlarge := many_terminals H Q large t (fun _ h ↦ (mem_filter.mp h).2)
  have hlarge' := hlarge.trans (Nat.div_le_div_right Qsize)
  have htrees : trees.card ≤ (C.card/k+1)*(B.card/k+1) := by
    apply small_mutual_components ends W (S ∪ P) (fun e h ↦ by
      obtain ⟨v,hv,hh⟩ := marked e h
      exact ⟨v,mem_union_right _ hv,hh⟩) f vertex hc hb dis hg hk hlen trees
      (fun _ h ↦ (mem_filter.mp h).1)
    · intro i h v hv hu
      obtain ⟨hn,_,hind⟩ := (mem_filter.mp h).2
      rcases mem_union.mp hu with hvS | hvP
      · exact packed_avoids_independent ends (Finset.disjoint_of_subset_right subset_union_left avoid)
          supports i hind v hv hvS
      · exact hn (mem_image.mpr ⟨v,hvP,hv⟩)
    · intro i h
      obtain ⟨hn,ht,hind⟩ := (mem_filter.mp h).2
      have size := acyclic_component_size ends A i hind (fun v hv _ ↦ reg v
        (fun hvP ↦ hn (mem_image.mpr ⟨v,hvP,hv⟩)))
      change (i.supp.toFinset ∩ labelVertices ends A).card ≤ t at ht
      omega
  have total := (card_le_card cover).trans (card_union_le (s := (markedComps ∪ large) ∪ trees) (t := cyclic))
  have ab := card_union_le (s := markedComps) (t := large)
  have abc := card_union_le (s := markedComps ∪ large) (t := trees)
  change M.card ≤ _ + _ + _ + cyclic.card
  change markedComps.card ≤ _ at hmark
  omega

end
end PancyclicPaper


/-! A circulation avoiding a cycle in a subcubic graph is supported
away from that cycle's vertices. Multiplicities count both ends of any
loop in this statement. -/

namespace PancyclicPaper
open Finset SimpleGraph Matrix
open scoped Classical
noncomputable section
variable {X V E : Type*} [DecidableEq X] [DecidableEq V] [DecidableEq E]
variable [Fintype X] [Fintype V] [Fintype E]

omit [Fintype V] in
theorem endpoint_count_bit (s : Sym2 V) (v : V) : ((s.toMultiset.count v : ℕ) : Bit) = vertexPair s v := by
  induction s using Sym2.inductionOn with
  | _ a b =>
    by_cases ha : v = a <;> by_cases hb : v = b <;>
      simp_all [Sym2.toMultiset, vertexPair, eq_comm, CharTwo.add_self_eq_zero]
    decide

omit [DecidableEq E] [Fintype V] in
theorem even_support_degree (ends : E → Sym2 V) (z : evenSpace ends) (v : V) :
    Even (∑ e ∈ labelSupport ends z, (ends e).toMultiset.count v) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  simp only [Nat.cast_sum,labelSupport,sum_filter]
  have h := congrFun (LinearMap.mem_ker.mp z.prop) v
  change (∑ e, vertexPair (ends e) v * z.val e) = 0 at h
  rw [← h]
  refine sum_congr rfl fun e _ ↦ ?_
  rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (z.val e) with he | he <;> simp [he, endpoint_count_bit]

variable {G : SimpleGraph X} [Fintype G.edgeSet] {ends : E → Sym2 V}

private theorem two_labels (f : LabelEmbedding G ends) {C} (hc : isCycleSet G C) {v}
    (hv : v ∈ labelVertices ends (f.labels C)) :
    2 ≤ ∑ e ∈ f.labels C, (ends e).toMultiset.count v := by
  rw [f.labels_vertices hc] at hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  obtain ⟨u,p,hp,rfl⟩ := hc
  rw [cycle_vertices_support p hp,List.mem_toFinset] at hx
  obtain ⟨y,w,hy,heq⟩ := Set.ncard_eq_two.mp (hp.ncard_neighborSet_toSubgraph_eq_two hx)
  have edge (v) (h : v ∈ ({y,w} : Set X)) : ∃ e ∈ f.labels p.edges.toFinset,
      s(x,v).map f.vertex = ends e := by
    have ha : v ∈ p.toSubgraph.neighborSet x := heq ▸ h
    have he := Walk.adj_toSubgraph_iff_mem_edges.mp ha
    let i : G.edgeSet := ⟨s(x,v),p.edges_subset_edgeSet he⟩
    exact ⟨f.edge i,mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,List.mem_toFinset.mpr he⟩,rfl⟩,
      (f.endpoints i).symm⟩
  obtain ⟨i,hi,hei⟩ := edge y (by simp)
  obtain ⟨j,hj,hej⟩ := edge w (by simp)
  have hn : i ≠ j := by
    intro eq
    apply hy
    have h : s(x,y) = s(x,w) := f.vertex.sym2Map.injective (hei.trans ((congrArg ends eq).trans hej.symm))
    rcases Sym2.eq_iff.mp h with hh | hh
    · exact hh.2
    · exact hh.2.trans hh.1
  have lower (a : X) (i : E) (h : s(x,a).map f.vertex = ends i) :
      1 ≤ (ends i).toMultiset.count (f.vertex x) := by
    exact Multiset.count_pos.mpr (Sym2.mem_toMultiset.mpr (h ▸ Sym2.mem_mk_left ..))
  have h := sum_le_sum_of_subset_of_nonneg (f := fun e ↦ (ends e).toMultiset.count (f.vertex x))
    (insert_subset hi (singleton_subset_iff.mpr hj)) (fun _ _ _ ↦ Nat.zero_le _)
  rw [sum_insert (by simpa using hn),sum_singleton] at h
  exact (Nat.add_le_add (lower y i hei) (lower w j hej)).trans h

theorem circulation_misses_cycle (f : LabelEmbedding G ends) {C} (hc : isCycleSet G C)
    (hd : ∀ v, labelDegree ends v ≤ 3) (z : evenSpace ends)
    (dis : Disjoint (labelSupport ends z) (f.labels C)) :
    Disjoint (labelVertices ends (labelSupport ends z)) (labelVertices ends (f.labels C)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hcV
  obtain ⟨e,he,hh⟩ := (mem_filter.mp hv).2
  let count (i : E) := (ends i).toMultiset.count v
  have hpos : 0 < ∑ i ∈ labelSupport ends z, count i :=
    (Multiset.count_pos.mpr (Sym2.mem_toMultiset.mpr hh)).trans_le
      (single_le_sum (fun i _ ↦ Nat.zero_le (count i)) he)
  have even := even_support_degree ends z v
  have two := two_labels f hc hcV
  have sum := sum_le_univ_sum_of_nonneg (s := labelSupport ends z ∪ f.labels C) (f := count)
    (fun _ ↦ Nat.zero_le _)
  rw [sum_union dis] at sum
  change _ ≤ labelDegree ends v at sum
  change Even (∑ i ∈ labelSupport ends z, count i) at even
  change 2 ≤ ∑ i ∈ f.labels C, count i at two
  obtain ⟨m,hm⟩ := even
  have := hd v
  omega

end
end PancyclicPaper


/-! Extract a connected cyclic region from a circulation in one
component after deleting the two observed cycles. Exterior neighbours
must lie among that component's attachment vertices. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (ends : E → Sym2 V)

theorem branch_region (A : Finset E) (i : (graphAfter ends A).ConnectedComponent)
    (z : evenSpace ends) (nz : z ≠ 0) (hs : labelSupport ends z ⊆ componentLabels ends A i)
    (avoid : Disjoint (labelVertices ends (labelSupport ends z)) (labelVertices ends A))
    (hd : ∀ v, labelDegree ends v ≤ 3) :
    ∃ Y : Finset V, connectedRegion (underlyingGraph ends) Y ∧ Y ⊆ i.supp.toFinset ∧
      Disjoint Y (labelVertices ends A) ∧
      (∀ v ∈ Y, ∀ u ∉ Y, (underlyingGraph ends).Adj v u → u ∈ labelVertices ends A) ∧
      (∃ w : evenSpace ends, (labelSupport ends w).Nonempty ∧ labelSupport ends w ⊆ internalLabels ends Y) ∧
      (cutLabels ends Y).card ≤ 3*(i.supp.toFinset ∩ labelVertices ends A).card := by
  let Q := labelVertices ends A
  let H := underlyingGraph ends
  let J := away H Q
  have memQ {e : E} (he : e ∈ A) {v : V} (hv : v ∈ ends e) : v ∈ Q :=
    mem_filter.mpr ⟨mem_univ _,e,he,hv⟩
  have noneQ {e : E} (he : e ∈ labelSupport ends z) {v : V} (hv : v ∈ ends e) : v ∉ Q :=
    Finset.disjoint_left.mp avoid (mem_filter.mpr ⟨mem_univ _,e,he,hv⟩)
  have someEdge : (labelSupport ends z).Nonempty := by
    by_contra! hempty
    apply nz
    apply Subtype.ext
    funext e
    apply (show ∀ t : Bit, t ≠ 1 → t = 0 by decide)
    exact fun h ↦ notMem_empty e (hempty ▸ mem_filter.mpr ⟨mem_univ _,h⟩ : e ∈ (∅ : Finset E))
  obtain ⟨e,he⟩ := someEdge
  let u := (ends e).out.1
  have hu : u ∈ ends e := Sym2.out_fst_mem _
  have hui := ((mem_componentLabels ends hu i).mp (hs he)).2
  let c := J.connectedComponentMk u
  let Y := c.supp.toFinset
  have stay {v : V} (hv : v ∈ Y) : v ∉ Q := by
    have hv' := Set.mem_toFinset.mp hv
    change J.connectedComponentMk v = J.connectedComponentMk u at hv'
    obtain ⟨p⟩ := ConnectedComponent.exact hv'
    cases p with
    | nil => exact noneQ he hu
    | cons h _ => exact h.2.1
  have ui : u ∈ Y := Set.mem_toFinset.mpr rfl
  have hle : J ≤ graphAfter ends A := by
    rintro v w ⟨⟨⟨a,ha⟩,hn⟩,hv,_⟩
    exact ⟨⟨⟨a,fun hh ↦ hv (memQ hh (ha ▸ Sym2.mem_mk_left ..))⟩,ha⟩,hn⟩
  have sub : Y ⊆ i.supp.toFinset := by
    intro v hv
    have h : J.connectedComponentMk v = J.connectedComponentMk u := Set.mem_toFinset.mp hv
    exact Set.mem_toFinset.mpr ((ConnectedComponent.sound ((ConnectedComponent.exact h).mono hle)).trans hui)
  have border {v w : V} (hv : v ∈ Y) (hw : w ∉ Y) (ha : H.Adj v w) : w ∈ Q := by
    by_contra h
    exact hw (Set.mem_toFinset.mpr ((c.mem_supp_congr_adj (show J.Adj v w from ⟨ha,stay hv,h⟩)).mp
      (Set.mem_toFinset.mp hv)))
  have endsStay {a : E} {v w : V} (hv : v ∈ ends a) (hw : w ∈ ends a) (hy : v ∈ Y) (hQ : w ∉ Q) :
      w ∈ Y := by
    by_cases eq : v = w
    · exact eq ▸ hy
    by_contra h
    exact hQ (border hy h ⟨⟨a,(Sym2.mem_and_mem_iff eq).mp ⟨hv,hw⟩⟩,eq⟩)
  have zcut (a) (ha : a ∈ cutLabels ends Y) : z.val a = 0 := by
    apply (show ∀ t : Bit, t ≠ 1 → t = 0 by decide)
    intro hone
    have hs' : a ∈ labelSupport ends z := mem_filter.mpr ⟨mem_univ _,hone⟩
    simp only [cutLabels,mem_filter,mem_univ,true_and] at ha
    obtain ⟨⟨v,hv,hy⟩,⟨w,hw,hn⟩⟩ := ha
    exact hn (endsStay hv hw hy (noneQ hs' hw))
  let y := insideCirculation ends Y z zcut
  have yinside : labelSupport ends y ⊆ internalLabels ends Y := by
    intro a ha
    by_contra h
    have hy := (mem_filter.mp ha).2
    change (if a ∈ internalLabels ends Y then z.val a else 0) = 1 at hy
    simp [h] at hy
  have hei := (mem_internal ends).mpr (fun w hw ↦ endsStay hu hw ui (noneQ he hw))
  have ynon : (labelSupport ends y).Nonempty := by
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change (if e ∈ internalLabels ends Y then z.val e else 0) = 1
    simpa [hei] using (mem_filter.mp he).2
  have charge : cutLabels ends Y ⊆ (i.supp.toFinset ∩ Q).biUnion (incidentLabels ends) := by
    intro a ha
    simp only [cutLabels,mem_filter,mem_univ,true_and] at ha
    obtain ⟨⟨v,hv,hy⟩,⟨w,hw,hn⟩⟩ := ha
    have haA : a ∉ A := fun h ↦ stay hy (memQ h hv)
    have hQ : w ∈ Q := by_contra fun h ↦ hn (endsStay hv hw hy h)
    have hi := (same_component_on_label ends haA hw hv).trans (Set.mem_toFinset.mp (sub hy))
    exact mem_biUnion.mpr ⟨w,mem_inter.mpr ⟨Set.mem_toFinset.mpr hi,hQ⟩,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  refine ⟨Y,?_,sub,Finset.disjoint_left.mpr (fun _ ↦ stay),fun _ hv _ hw h ↦ border hv hw h,⟨y,ynon,yinside⟩,?_⟩
  · change (H.induce (Y:Set V)).Connected
    rw [show (Y:Set V) = c.supp by exact Set.coe_toFinset _]
    apply SimpleGraph.Connected.mono (G := c.toSimpleGraph) _ c.connected_toSimpleGraph
    exact fun _ _ h ↦ h.1
  · exact (card_le_card charge).trans ((card_biUnion_le_card_mul _ _ 3
      (fun v _ ↦ (incident_le_degree ends v).trans (hd v))).trans_eq (Nat.mul_comm _ _))

end
end PancyclicPaper


/-! Reserve one shared component as a connection between the cycles.
Every other cyclic component with few contacts yields a disjoint
small-cut region attached to that connected core. -/

namespace PancyclicPaper
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq X]
variable [Fintype V] [Fintype E] [Fintype X]
variable {ends : E → Sym2 V} {G : SimpleGraph X} [Fintype G.edgeSet]

private theorem vertices_union (A B : Finset E) :
    labelVertices ends (A ∪ B) = labelVertices ends A ∪ labelVertices ends B := by
  ext v
  simp only [labelVertices,mem_filter,mem_univ,true_and,mem_union]
  grind

private theorem region_of_component {A B : Finset E}
    (ha : carriedBy (graphOfLabels ends A) (labelVertices ends A))
    (hb : carriedBy (graphOfLabels ends B) (labelVertices ends B))
    (i : (graphAfter ends (A ∪ B)).ConnectedComponent) (hi : i ∈ mutualComponents ends A B) :
    connectedRegion (underlyingGraph ends) (i.supp.toFinset ∪ labelVertices ends (A ∪ B)) := by
  let H := underlyingGraph ends
  have leH (T : Finset E) : graphOfLabels ends T ≤ H := by
    rintro _ _ ⟨⟨e,_,he⟩,hne⟩
    exact ⟨⟨e,he⟩,hne⟩
  have hc : (H.induce i.supp).Connected := by
    apply SimpleGraph.Connected.mono (G := i.toSimpleGraph) _ i.connected_toSimpleGraph
    rintro _ _ ⟨⟨⟨e,_⟩,he⟩,hn⟩
    exact ⟨⟨e,he⟩,hn⟩
  have hC := carried_region ha (leH A)
  have hB := carried_region hb (leH B)
  obtain ⟨a,ha,haci⟩ := mem_image.mp (mem_inter.mp hi).1
  obtain ⟨b,hb,hbci⟩ := mem_image.mp (mem_inter.mp hi).2
  have hjoin := H.induce_union_connected hc.preconnected hC.preconnected ⟨a,haci,ha⟩
  have full := H.induce_union_connected hjoin.preconnected hB.preconnected ⟨b,Or.inl hbci,hb⟩
  unfold connectedRegion
  rw [vertices_union (ends := ends) A B, coe_union, coe_union, Set.coe_toFinset, ← Set.union_assoc]
  exact full

theorem few_cyclic_small_links (f : LabelEmbedding G ends) [Fintype (evenSpace ends)]
    (conn : (underlyingGraph ends).Connected) (P : Finset V) (W : Finset E)
    (marked : ∀ e ∈ W, ∃ v ∈ P, v ∈ ends e) (hd : ∀ v, labelDegree ends v ≤ 3)
    (hforest : 2/5 ≤ ((labelledForest ends W).dens:ℝ))
    {C B} (hc : isCycleSet G C) (hb : isCycleSet G B) (t : ℕ) :
    (cyclicSmallLinks ends (f.labels C) (f.labels B) P t).card ≤ 3*2^(3*t)+1 := by
  let A := f.labels C ∪ f.labels B
  let H := graphAfter ends A
  let Q := labelVertices ends A
  let T := cyclicSmallLinks ends (f.labels C) (f.labels B) P t
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with empty | nonempty
  · simp [empty]
  obtain ⟨anchor,ha⟩ := nonempty
  let K := anchor.supp.toFinset ∪ Q
  have core : connectedRegion (underlyingGraph ends) K :=
    region_of_component (f.labels_carried hc) (f.labels_carried hb) anchor (mem_filter.mp ha).1
  let R := T.erase anchor
  have spec (i : R) : i.val ∉ touchedComponents H P ∧ (i.val.supp.toFinset ∩ Q).card ≤ t ∧
      ¬independentLabels ends (componentLabels ends A i.val) := (mem_filter.mp (mem_of_mem_erase i.prop)).2
  have witness (i : R) : ∃ z : evenSpace ends, z ≠ 0 ∧ labelSupport ends z ⊆ componentLabels ends A i.val := by
    have h := (spec i).2.2
    simp only [independentLabels,not_forall] at h
    obtain ⟨z,hz,hn⟩ := h
    exact ⟨z,hn,hz⟩
  choose z nz hsup using witness
  have dis (i : R) : Disjoint (labelVertices ends (labelSupport ends (z i))) Q := by
    have away : Disjoint (labelSupport ends (z i)) A :=
      Finset.disjoint_left.mpr fun e he ↦ (mem_sdiff.mp (hsup i he)).2
    change Disjoint _ (labelVertices ends (f.labels C ∪ f.labels B))
    rw [vertices_union,Finset.disjoint_union_right]
    exact ⟨circulation_misses_cycle f hc hd _ (Finset.disjoint_of_subset_right subset_union_left away),
      circulation_misses_cycle f hb hd _ (Finset.disjoint_of_subset_right subset_union_right away)⟩
  choose Y hY sub miss border cyclic bound using fun i : R ↦
    branch_region ends A i.val (z i) (nz i) (hsup i) (dis i) hd
  have inComp (i : R) {v} (hv : v ∈ Y i) : H.connectedComponentMk v = i.val :=
    Set.mem_toFinset.mp (sub i hv)
  have n := cyclic_branches_at_core ends conn K core Y hY
    (fun {i j} hn ↦ Finset.disjoint_left.mpr fun v hv hj ↦
      hn (Subtype.ext ((inComp i hv).symm.trans (inComp j hj))))
    (fun i ↦ Finset.disjoint_left.mpr fun v hv h ↦ (mem_union.mp h).elim
      (fun hm ↦ (ne_of_mem_erase i.prop) ((inComp i hv).symm.trans (Set.mem_toFinset.mp hm)))
      (Finset.disjoint_left.mp (miss i) hv))
    (fun i v hv u hu h ↦ mem_union_right _ (border i v hv u hu h)) W (3*t) hforest cyclic
    (fun i ↦ Finset.disjoint_left.mpr fun e he hw ↦ by
      obtain ⟨v,hv,hh⟩ := marked e hw
      exact (spec i).1 (mem_image.mpr ⟨v,hv,inComp i ((mem_internal ends).mp he v hh)⟩))
    (fun i ↦ (bound i).trans (Nat.mul_le_mul_left 3 (spec i).2.1))
  rw [Fintype.card_coe] at n
  have eq := card_erase_add_one ha
  change (T.erase anchor).card ≤ _ at n
  omega

end
end PancyclicPaper


/-! Finite forest bound for a connected subcubic labelled graph. Once
the rank and the two sizes of the marked set are specified, all remaining
conditions are scalar inequalities in the chosen cutoff parameters. -/

namespace PancyclicPaper
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem subcubic_forest_bound (ends : E → Sym2 V) [Fintype (evenSpace ends)]
    (hc : (underlyingGraph ends).Connected)
    (P : Finset V) (W : Finset E) (marked : ∀ e ∈ W, ∃ v ∈ P, v ∈ ends e)
    (hd : ∀ v, labelDegree ends v ≤ 3) (hreg : ∀ v ∉ P, labelDegree ends v = 3)
    {r D s L k K a t b cap : ℕ} (rank : Module.finrank Bit (evenSpace ends) = r)
    (hD : 2 ≤ D) (hs : 2*s ≤ D) (hk : 0 < k) (hK : k < K+1) (hL : 2*K ≤ L)
    (ha : 0 < a) (harcs : 2*(2*a+3*t) ≤ D)
    (links : Nat.card ((underlyingGraph ends).induce (P:Set V)).ConnectedComponent +
      (2*L)/(t+1) + (L/a+1)^2 + 3*2^(3*t) ≤ b)
    (horder : P.card + cap + 2 ≤ r) (hP : 3*P.card ≤ r)
    {ε : ℝ} (hε : 0 < ε)
    (hcap : (2*D:ℝ)*((2*D:ℝ)^3+1)*2^D ≤ cap*(4*ε))
    (δ : ℝ) (δbound : 3*((P.card:ℝ)+cap)/r ≤ δ) (δlt : δ < 1)
    (c : ℝ) (cpos : 0 < c) (clower : c ≤ 1-L*δ/2-9*r/(2:ℝ)^k)
    (numeric : (1+(2:ℝ)^b*((L:ℝ)^5/2^s))*(1+(3/2:ℝ)*L^2/2^s) /
      (c*Real.log (((K+1:ℕ):ℝ)/k)) ≤ ε) :
    ((labelledForest ends W).dens:ℝ) ≤ 1/2+ε := by
  by_contra! h
  obtain ⟨S,_,hinside,hg,f,hf,_,C,hC,B,hB,dis,high⟩ :=
    many_links_of_large_forest ends hc P W marked hd hreg rank hD hs hk hK hL horder hP hε hcap
      δ δbound δlt c cpos clower numeric h
  have cSpec : isCycleSet _ C ∧ C.card ≤ L := (mem_filter.mp hC).2
  have bSpec : isCycleSet _ B ∧ B.card ≤ L := (mem_filter.mp hB).2
  have partition := mutual_component_partition ends P S W marked hreg (fun v hv ↦ by
    obtain ⟨T,hT,_,_,hv',ht⟩ := hinside v hv
    exact ⟨T,hT,hv',ht⟩) f hf cSpec.1 bSpec.1 dis hg ha harcs
  have cyc := few_cyclic_small_links f hc P W marked hd (by linarith : (2/5:ℝ) ≤ (labelledForest ends W).dens)
    cSpec.1 bSpec.1 t
  have sizes : C.card + B.card ≤ 2*L := by have := cSpec.2; have := bSpec.2; omega
  have quot : (C.card+B.card)/(t+1) ≤ (2*L)/(t+1) := Nat.div_le_div_right sizes
  have arcs : (C.card/a+1)*(B.card/a+1) ≤ (L/a+1)^2 := by
    rw [sq]; exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.div_le_div_right cSpec.2))
      (Nat.succ_le_succ (Nat.div_le_div_right bSpec.2))
  omega

end
end PancyclicPaper


/-! Choose the length and girth bands at the rank thresholds actually
used in the pancyclic argument. All bounds are uniform in the graph
order and the rank above each threshold. -/

namespace PancyclicPaper
open SimpleGraph Finset
open scoped Classical
noncomputable section

private theorem linear_pow_bound {m : ℕ} (hm : 16 ≤ m) : 32*(m+1) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih => rw [pow_succ]; omega

private theorem polynomial_pow_bound (n : ℕ) (hn : 256 ≤ n) : n^10 ≤ 2^n := by
  let m := n/16
  have hm : 16 ≤ m := by dsimp [m]; omega
  have small := linear_pow_bound hm
  have nle : n ≤ 2^m := by dsimp [m] at *; omega
  have h := Nat.pow_le_pow_left nle 10
  rw [← pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [m]; omega))

private theorem short_cover_budget {n B : ℕ} (hn : 256 ≤ n) (hB : 0 < B) (hBn : B ≤ n) :
    (2*(16*n):ℝ)*((2*(16*n):ℝ)^3+1)*2^(16*n) ≤ ((2:ℕ)^(32*n):ℕ)*(4*(1/(B:ℝ))) := by
  have base : 32*n ≤ (2:ℕ)^n := by have := linear_pow_bound (m := n) (by omega); omega
  have one : 1 ≤ (2:ℕ)^(3*n) := Nat.one_le_two_pow
  have mid : (32*n)^3+1 ≤ (2:ℕ)^(3*n+1) := by
    have hh := Nat.pow_le_pow_left base 3
    rw [← pow_mul,mul_comm n 3] at hh
    rw [pow_succ 2 (3*n)]; omega
  have h : (32*n)*((32*n)^3+1)*2^(16*n)*B ≤ 2^(32*n) := by
    calc
      _ ≤ (2^n)*(2^(3*n+1))*2^(16*n)*2^n := by gcongr; omega
      _ = 2^(n+(3*n+1)+16*n+n) := by simp only [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have cast : (32*(n:ℝ))*((32*(n:ℝ))^3+1)*2^(16*n)*B ≤ (2:ℝ)^(32*n) := by exact_mod_cast h
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  push_cast
  have h' := (le_div_iff₀ hb).mpr cast
  calc
    _ = (32*(n:ℝ))*((32*(n:ℝ))^3+1)*2^(16*n) := by ring
    _ ≤ (2:ℝ)^(32*n)/B := h'
    _ ≤ _ := by rw [show (2:ℝ)^(32*n)*(4*(1/(B:ℝ))) = 4*((2:ℝ)^(32*n)/B) by ring]; linarith [show 0 ≤ (2:ℝ)^(32*n)/B by positivity]

private theorem weight_budget {n L k K B : ℕ} (hn : 0 < n) (hB : 0 < B) (hk : 0 < k)
    (hL : L^5 ≤ (2:ℕ)^n) (hLpos : 1 ≤ L) (hK : K = k*2^(16*B)) :
    (1+(2:ℝ)^(4*n)*((L:ℝ)^5/2^(8*n)))*(1+(3/2:ℝ)*L^2/2^(8*n)) /
      ((1/2:ℝ)*Real.log (((K+1:ℕ):ℝ)/k)) ≤ 1/(B:ℝ) := by
  have hL' : (L:ℝ)^5 ≤ (2:ℝ)^n := by exact_mod_cast hL
  have one : (L:ℝ)^2 ≤ (2:ℝ)^n := by
    exact (pow_le_pow_right₀ (by exact_mod_cast hLpos) (by decide : 2 ≤ 5)).trans hL'
  have p : (0:ℝ) < 2^(8*n) := by positivity
  have h₁ : (2:ℝ)^(4*n)*((L:ℝ)^5/2^(8*n)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ p,one_mul]
    calc
      _ ≤ (2:ℝ)^(4*n)*2^n := by gcongr
      _ = 2^(4*n+n) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (3/2:ℝ)*L^2/2^(8*n) ≤ 1 := by
    rw [div_le_iff₀ p,one_mul]
    calc
      _ ≤ (2:ℝ)^n*2 := by nlinarith only [one,show 0 ≤ (2:ℝ)^n by positivity]
      _ = 2^(n+1) := (pow_succ ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm : (2:ℝ)^(16*B) ≤ ((K+1:ℕ):ℝ)/k := by
    apply (le_div_iff₀ hk').mpr
    exact_mod_cast (show 2^(16*B)*k ≤ K+1 by rw [hK,mul_comm]; omega)
  have lg := Real.log_le_log (by positivity) hm
  rw [Real.log_pow] at lg
  have half : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : 8*(B:ℝ) ≤ Real.log (((K+1:ℕ):ℝ)/k) := by
    push_cast at lg ⊢
    nlinarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg B)]
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have positive : 0 < (1/2:ℝ)*Real.log (((K+1:ℕ):ℝ)/k) := by linarith
  have num := mul_le_mul (add_le_add_right h₁ 1) (add_le_add_right h₂ 1)
    (by positivity) (by norm_num)
  apply (div_le_div_iff₀ positive hb).mpr
  nlinarith only [mul_le_mul_of_nonneg_right num hb.le,hlog]

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

set_option maxHeartbeats 800000 in
/-- At each pancyclic rank threshold the subcubic forest estimate
has no free numerical parameters or graph-geometric side conditions. -/
theorem subcubic_forest_at_scale (ends : E → Sym2 V) [Fintype (evenSpace ends)]
    (hc : (underlyingGraph ends).Connected) (P : Finset V) (W : Finset E)
    (marked : ∀ e ∈ W, ∃ v ∈ P, v ∈ ends e)
    (hd : ∀ v, labelDegree ends v ≤ 3) (hreg : ∀ v ∉ P, labelDegree ends v = 3)
    {base j r : ℕ} (hbase : 2^(2^forestAccuracy 0) ≤ base)
    (hrank : Module.finrank Bit (evenSpace ends) = r) (hr : scale base (j+1) ≤ r)
    (hsize : P.card ≤ 2^(16*scale base j))
    (hcomp : Nat.card ((underlyingGraph ends).induce (P:Set V)).ConnectedComponent ≤ 2*scale base j) :
    ((labelledForest ends W).dens:ℝ) ≤ multiplier j := by
  let R := scale base j
  let B := 2^(j+4)
  let M := 2^(16*B)
  let t := 4096*M
  let n := Nat.log 2 r / 64
  let k := 256*n
  let K := k*M
  let L := 512*n*M
  have hB : 16 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ j+4)
  have height : 2^(2^(20*B)) ≤ R := scale_height_lower hbase j
  have cut : 3*t ≤ 2^(20*B) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 16*B+14 ≤ 20*B by omega)
    rw [pow_add] at h
    change 3*(4096*M) ≤ _
    change M*16384 ≤ _ at h
    omega
  have powcut : 2^(3*t) ≤ R := (Nat.pow_le_pow_right (by decide : 0 < 2) cut).trans height
  change 2^(256*R) ≤ r at hr
  have lg := Nat.le_log_of_pow_le (b := 2) (by decide) hr
  have Rn : 4*R ≤ n := by dsimp [n]; omega
  have mt : M ≤ t := by dsimp [t]; omega
  have hm : 0 < M := Nat.two_pow_pos _
  have tpos : 4096 ≤ t := by dsimp [t]; omega
  have tR : 3*t < R := Nat.lt_of_lt_of_le Nat.lt_two_pow_self powcut
  have hn : 256 ≤ n := by omega
  have nB : B ≤ n := by
    have : 16*B < M := Nat.lt_two_pow_self
    omega
  have lower : 2^(64*n) ≤ r := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 64*n ≤ Nat.log 2 r by dsimp [n]; omega)).trans
    (Nat.pow_log_le_self 2 (lt_of_lt_of_le (Nat.two_pow_pos _) hr).ne')
  have upper : r ≤ 2^(128*n) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 r+1 ≤ 128*n by dsimp [n] at *; omega))
  let cap := 2^(32*n)
  have Ph : P.card ≤ cap := hsize.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show 16*R ≤ 32*n by omega))
  have fourcap : 4*cap ≤ r := by
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 32*n+2 ≤ 64*n by omega)).trans lower
    simpa only [pow_add,show (2:ℕ)^2 = 4 by decide,Nat.mul_comm 4 cap] using h
  have cappos : 0 < cap := Nat.two_pow_pos _
  have Kpos : k ≤ K := Nat.le_mul_of_pos_right _ hm
  have Lpos : 0 < L := by dsimp [L]; positivity
  have Lsq : L ≤ n^2 := by
    have factor : 512*M ≤ n := by change 3*(4096*M) < R at tR; omega
    simpa [L,sq,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left n factor
  have L5 : L^5 ≤ 2^n := by
    have h := Nat.pow_le_pow_left Lsq 5
    rw [← pow_mul] at h
    exact h.trans (polynomial_pow_bound n hn)
  have Lone : L ≤ 2^n := (Nat.le_self_pow (by decide : 5 ≠ 0) L).trans L5
  have rlarge : 24*cap*L ≤ r := by
    calc
      _ ≤ 2^5*2^(32*n)*2^n := by change 24*2^(32*n)*L ≤ _; gcongr <;> norm_num
      _ = 2^(5+32*n+n) := by simp only [pow_add]
      _ ≤ _ := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans lower
  have freq : 36*r ≤ 2^k := by
    calc
      _ ≤ 2^(128*n)*2^6 := by nlinarith only [upper,show 0 ≤ r by omega]
      _ = 2^(128*n+6) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k]; omega)
  have divsize : 2*L/(t+1) ≤ n := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < t+1)).mpr
    dsimp [L,t]; nlinarith
  have arcs : (L/n+1)^2 ≤ R := by
    have hL : L/n = 512*M := by
      change 512*n*M/n = 512*M
      rw [show 512*n*M = (512*M)*n by ring, Nat.mul_div_cancel _ (by omega)]
    have ha : 512*M+1 ≤ 2^t := by
      have h : t < 2^t := Nat.lt_two_pow_self
      dsimp [t] at *; omega
    rw [hL]
    exact (Nat.pow_le_pow_left ha 2).trans ((by rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide : 0 < 2); omega :
      (2^t)^2 ≤ (2:ℕ)^(3*t)).trans powcut)
  have posL : 0 < (L:ℝ) := by exact_mod_cast Lpos
  have posr : 0 < (r:ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos _) hr
  unfold multiplier
  rw [show (2:ℝ)^(j+4) = (B:ℝ) by simp [B]]
  clear hbase height cut hr lg
  have band : 2*K ≤ L := by dsimp [K,k,L]; exact le_of_eq (by ring)
  have linkCount : Nat.card ((underlyingGraph ends).induce (P:Set V)).ConnectedComponent +
      2*L/(t+1) + (L/n+1)^2 + 3*2^(3*t) ≤ 4*n := by
    change Nat.card _ ≤ 2*R at hcomp
    omega
  have kp : 0 < k := by dsimp [k]; omega
  have hcovers := short_cover_budget hn (show 0 < B by omega) nB
  have hw := weight_budget (show 0 < n by omega) (show 0 < B by omega) kp L5 Lpos
    (show K = k*2^(16*B) from rfl)
  have epsilon : 0 < 1/(B:ℝ) := one_div_pos.mpr (by exact_mod_cast (show 0 < B by omega))
  have delta : 1/(4*(L:ℝ)) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    have : (1:ℝ) ≤ L := by exact_mod_cast Lpos
    linarith
  refine subcubic_forest_bound ends hc P W marked hd hreg (D := 16*n) (s := 8*n) (L := L)
    (k := k) (K := K) (a := n) (t := t) (b := 4*n) (cap := cap) hrank (by omega) (by omega)
    kp (by omega) band (by omega) (by omega) linkCount (by omega) (by omega) epsilon (by simpa only [Nat.cast_mul,Nat.cast_ofNat,cap] using hcovers)
    (1/(4*(L:ℝ))) ?_ delta (1/2) (by norm_num) ?_ hw
  · apply (div_le_div_iff₀ posr (by positivity)).mpr
    have hP' : (P.card:ℝ) ≤ cap := by exact_mod_cast Ph
    have hprod : 24*(cap:ℝ)*L ≤ r := by exact_mod_cast rlarge
    nlinarith [mul_le_mul_of_nonneg_right hP' posL.le]
  · have hf : 9*(r:ℝ)/(2:ℝ)^k ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have : 36*(r:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast freq
      linarith
    have hterm : (L:ℝ)*(1/(4*L))/2 = 1/8 := by field_simp; ring
    linarith

end
end PancyclicPaper
