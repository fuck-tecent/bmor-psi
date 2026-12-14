import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle006
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle020
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle025
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle035
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle044
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle046

section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 TransitionMarkFibre L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J d P : ℕ}
variable {x y : PhysicalState K J} {k : PhysicalChoice K J}
variable (m : SignedBox K)

def distinctBands := ∀ i j p, p ∈ m.s i → p ∈ m.s j → i=j

theorem signed_rep (hdis : distinctBands m) {f : Fin K → ℕ}
    (hf : ∀ i, f i ∈ m.s i) (hA : (∏ i, f i) ∈ sliceMarks m.A m.B) :
    m.f (∏ i, f i) = f := by
  have hr := m.hf _ hA
  have he := m.hprod _ hA
  funext i
  have hpr := m.hp i _ (hr i)
  have hv : m.f (∏ j, f j) i ∣ ∏ j, f j :=
    (dvd_prod_of_mem (m.f (∏ j, f j)) (mem_univ i)).trans (dvd_of_eq he)
  obtain ⟨j,_,hj⟩ := (hpr.prime.dvd_finsetProd_iff f).mp hv
  have hij := ((Nat.dvd_prime (m.hp j _ (hf j))).mp hj).resolve_left hpr.ne_one
  have ht := hdis i j _ (hr i) (hij.symm ▸ hf j)
  exact hij.trans (congrArg f ht.symm)

theorem signed_description (hdis : distinctBands m) (e : SlotOp (Fin K) J ℕ)
    (he : e.Valid (fun i => ↑(m.s i))) (ho : e.oldProd ∈ sliceMarks m.A m.B)
    (hn : e.newProd ∈ sliceMarks m.A m.B) :
    slot m.f e.newProd e.oldProd e.kept e.pick = e ∧
    e.kept ∈ allPads m.s J ∧
    (e.newProd,e.oldProd) ∈ goodMarks (L5Box.retained m.A m.f e.kept) m.B := by
  have h₁ : ∀ i, e.old i ∈ m.s i := fun i => (he i).2.2.1
  have h₂ : ∀ i, e.new i ∈ m.s i := fun i => (he i).2.2.2.1
  have hr₁ : m.f e.oldProd = e.old := signed_rep m hdis h₁ ho
  have hr₂ : m.f e.newProd = e.new := signed_rep m hdis h₂ hn
  refine ⟨?_,Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (he i).2.1,
    mem_retained.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hn,ho⟩,?_⟩,?_⟩⟩
  · unfold slot
    rw [hr₁,hr₂]
  · by_contra h
    obtain ⟨i,hi⟩ := (D1.not_coprime_prod_iff_common_slot m.s m.hp hdis
      (Fintype.mem_piFinset.mpr h₂) (Fintype.mem_piFinset.mpr h₁)).mp h
    exact (he i).2.2.2.2.2.2 hi.symm
  · rintro ⟨i,hi⟩
    rcases hi with ⟨j,l,hj,heq⟩ | ⟨j,hj⟩
    · exact (ne_of_lt hj) ((he i).1 heq)
    · simp only [forbid,mem_insert,mem_singleton,hr₁,hr₂] at hj
      exact hj.elim (fun h => (he i).2.2.2.2.2.1 ⟨j,h⟩)
        (fun h => (he i).2.2.2.2.1 ⟨j,h⟩)

theorem signed_cross_pair (hx : m.VertexFacts d x) (hy : m.VertexFacts d y) :
    ∃ p ∈ liveRect m.M m.N m.Z,
      x.1.1 = (MarkBox.labelProdAt x:ℤ)*p.1 ∧ y.1.2 = (p.2:ℤ) := by
  obtain ⟨n,hl,hh,hr,he⟩ := hx.factor
  refine ⟨(n,y.1.2.natAbs),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hl,hh⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr hy.vert,hy.long⟩⟩,hr⟩,?_,?_⟩
  · change x.1.1 = (MarkBox.labelProdAt x:ℤ)*n
    rw [← Nat.cast_mul,← he,Int.natCast_natAbs,abs_of_nonneg hx.nonneg.1]
  · exact (Int.natCast_natAbs _ |>.trans (abs_of_nonneg hy.nonneg.2)).symm

theorem choices_live (hdis : distinctBands m) (hx : m.VertexFacts d x)
    (hy : m.VertexFacts d y) (hk : k ∈ choices m J d P x y)
    (hne : edgeFactor (bandV m.s) m.B m.D d (x,y,k) ≠ 0) :
    k ∈ options (m.slice J d) x y := by
  let e := decodeSlot (x,y,k)
  have ha := (mem_choices.mp hk).2
  have hsrc : e.src = x.2 := MarkBox.decoded_src x y k
  have hdst : e.dst = y.2 := ha.2.1
  have ho : e.oldProd ∈ sliceMarks m.A m.B := ha.2.2.1
  have hn : e.newProd ∈ sliceMarks m.A m.B := ha.2.2.2.1
  obtain ⟨hop,hpad,hgood⟩ := signed_description m hdis e ha.1 ho hn
  obtain ⟨p,hp,hp₁,hp₂⟩ := signed_cross_pair m hx hy
  obtain ⟨q,hq,hq₁,hq₂⟩ := signed_cross_pair m hy hx
  have hs : e.srcProd = MarkBox.labelProdAt x := by
    unfold SlotOp.srcProd MarkBox.labelProdAt
    rw [hsrc]
  have ht : e.dstProd = MarkBox.labelProdAt y := by
    unfold SlotOp.dstProd MarkBox.labelProdAt
    rw [hdst]
  have hs' : srcState e p q = x := by unfold srcState; rw [hs,← hp₁,← hq₂,hsrc]
  have ht' : dstState e p q = y := by unfold dstState; rw [ht,← hq₁,← hp₂,hdst]
  have harc : arc (slot m.f e.newProd e.oldProd e.kept e.pick) p q = (x,y,k) := by
    rw [hop,arc,hs',ht']
    rfl
  have ht₀ : slotEdge (⇑plateau) m.B m.D e.oldProd e.newProd
      (fibreProd p) (fibreProd q) ≠ 0 := by
    intro hh
    apply hne
    rw [← harc,edgeFactor_slot _ _ _ _ _ _ _ (m.hprod _ hn) (m.hprod _ ho) (pad_pos m.positive hpad),hh,mul_zero]
  apply mem_options.mpr
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(e.kept,(e.newProd,e.oldProd),(p,q),e.pick),
    in_slotPackets.mpr ⟨hpad,hgood,mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ht₀⟩⟩,harc⟩,ha.2.2.2.2.1⟩

theorem mat_choices (hdis : ∀ i j p, p ∈ m.s i → p ∈ m.s j → i=j)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) {x y : PhysicalState K J}
    (hx : x ∈ m.states J d) (hy : y ∈ m.states J d) :
    m.mat J d x y = ∑ k ∈ choices m J d P x y, edgeFactor (bandV m.s) m.B m.D d (x,y,k) := by
  refine sum_subset (options_subset m hP x y) ?_
  intro k hk hn
  exact Classical.byContradiction fun hne =>
    hn (choices_live m hdis (m.vertexFacts hx) (m.vertexFacts hy) hk hne)


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset TransitionMarkFibre D2 D5 D5.PhysicalWalk CResidual CResidual.C4 Walk
open scoped Classical ComplexConjugate
noncomputable section
variable {K J n d P : ℕ} (m : SignedBox K)

theorem choices_step {x y : PhysicalState K J} {k : PhysicalChoice K J}
    (hk : k ∈ choices m J d P x y) : StepBounds (m.H d) P x y k := by
  obtain ⟨hp,hl⟩ := mem_choices.mp hk
  refine ⟨?_,hp⟩
  have h := hl.2.2.2.2
  have hb : (crossV x.1 y.1).natAbs ≤ m.H d := calc
    _ ≤ (decodeSlot (x,y,k)).sharedProd * (8*m.B) := h.2.2
    _ ≤ 2*d*(8*m.B) := Nat.mul_le_mul_right _ h.1.2.le
    _ = _ := by unfold H; ring
  simpa using (Nat.cast_le (α := ℝ)).mpr hb

theorem state_bound (hP : ∀ i p, p ∈ m.s i → p ≤ P) {x : PhysicalState K J}
    (hx : m.VertexFacts d x) : StateBounds (m.U d) P x :=
  ⟨hx.state.horizontal,hx.state.primitive,fun i j =>
    ⟨(hx.state.label i j).1,hP i _ (hx.label i j)⟩⟩

theorem iter_mat (hdis : ∀ i j p, p ∈ m.s i → p ∈ m.s j → i=j)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (v : PhysicalState K J → ℂ)
    {x : PhysicalState K J} (hx : x ∈ m.states J d) (n : ℕ) :
    (D7.applyKernel (m.states J d) (m.mat J d))^[n] v x =
    (D7.applyKernel (m.states J d) (Slots.matrix (choices m J d P)
      (fun a b k => edgeFactor (bandV m.s) m.B m.D d (a,b,k))))^[n] v x := by
  induction n generalizing x with
  | zero => simp only [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply sum_congr rfl
    intro y hy
    rw [mat_choices m hdis hP hx hy,ih hy]
    rfl

theorem trace_code (hdis : ∀ i j p, p ∈ m.s i → p ∈ m.s j → i=j)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (hd : 0 < d) (J R : ℕ) :
    ∃ T : Finset (PhysicalPath.Index (2*R) (coordRadius (2*R) (m.H d)) K (J+1) P),
      (∀ x, x ∈ T ↔
        canonical (PhysicalPath.startOf x.2.1 x.2.2) (PhysicalPath.complementOf x.2.1 x.2.2) ∧
          PhysicalPath.fromIndex x ∈ paths (m.states J d) (choices m J d P) (2*R)) ∧
      (∀ x ∈ T, vertex x.1 (2*R) = (1,0)) ∧
      (m.posEnergy J d R:ℂ) = ∑ x ∈ T, codeWeight (bandV m.s) m.B m.D d x.1 := by
  let Q := paths (m.states J d) (choices m J d P) (2*R)
  have hu : 0 < (m.U d:ℝ) := by exact_mod_cast m.hU hd
  have hH : 0 ≤ (m.H d:ℝ) := by positivity
  have hS (x : PhysicalState K J) (hx : x ∈ m.states J d) :=
    m.state_bound hP (m.vertexFacts hx)
  have hq (q : PhysicalPath (2*R) K (J + 1)) (h : q ∈ Q) : q.HasRoot :=
    hasRoot_path hu hS h
  have hb (q : PhysicalPath (2*R) K (J + 1)) (h : q ∈ Q) :
      (q.rooted (q.complement (hq q h))).Bounded (coordRadius (2*R) (m.H d)) P :=
    bounded_path hu hH hS (fun _ _ _ hk => m.choices_step hk) h (hq q h)
  refine ⟨PhysicalPath.indices Q hq hb, PhysicalPath.mem_indices Q hq hb, ?_, ?_⟩
  · intro x hx
    obtain ⟨hc, hpath⟩ := (PhysicalPath.mem_indices Q hq hb x).mp hx
    exact (PhysicalPath.closed_fromIndex x hc).mp (path_closed hpath)
  · rw [m.energy_trace,← sum_signed Q hq hb]
    unfold Q
    rw [← sum_matrix_signed (choices_update m J d P)]
    refine sum_congr rfl fun p _ => sum_congr rfl fun x hx => ?_
    rw [m.iter_mat hdis hP _ hx]

end
end SmoothPred.L5Box.SignedBox

end


section
open Finset Set
noncomputable section
namespace SmoothPred.L5Box.Offset
open D5 D2 D5.PhysicalWalk V2.Intrinsic CResidual.C4 L5Kernel
variable {n R K J P : ℕ}
def gate (m : SignedBox K) (d : ℕ) (c : (D5.Code n R K (J+1) P)) (j : Fin n) : Prop :=
  let e := codeOp c j
  e.oldProd ∈ sliceMarks m.A m.B ∧ e.newProd ∈ sliceMarks m.A m.B ∧
    (d ≤ e.sharedProd ∧ e.sharedProd < 2*d) ∧
    (e.sharedProd:ℤ) ∣ crossV (vertex c j.val) (vertex c (j.val+1)) ∧
    (crossV (vertex c j.val) (vertex c (j.val+1))).natAbs ≤ e.sharedProd * (8*m.B)

lemma signed_at_path (m : SignedBox K) (d : ℕ)
    (c : (D5.Code n R K (J+1) P)) (z : RootRows) (hdet : unitRow (start z) (complement z)) (j : Fin n) :
    (rootPath c z).data.changes j ∈
      choices m J d P
        (stateAt (rootPath c z) j.val) (stateAt (rootPath c z) (j.val+1)) ↔
      (codeOp c j).Valid (fun i => ↑(m.s i)) ∧ gate m d c j := by
  rw [mem_choices]
  have hl : ∀ i, 0 < ((rootPath c z).data.changes j i).2 ∧
      ((rootPath c z).data.changes j i).2 ≤ P := by
    intro i
    rw [(rootPath_changes c z j i).2]
    exact ⟨Nat.succ_pos _,(c.2.2 j i).2.isLt⟩
  rw [and_iff_right hl]
  unfold CResidual.C4.legal stateAt
  simp only [rootPath_labels,rootPath_pos _ _ j.isLt.le,rootPath_pos _ _ j.isLt]
  rw [place_cross hdet]
  change (codeOp c j).Valid (fun i => ↑(m.s i)) ∧ (codeOp c j).dst = listAt c (j.val+1) ∧ gate m d c j ↔ _
  rw [codeOp_dst, and_iff_right rfl]

theorem signed_path_iff (states : Finset (D5.PhysicalState K J))
    (m : SignedBox K) (d : ℕ)
    {U V : ℝ} (hV : 0 < V)
    (hS : ∀ s ∈ states, StateBounds U P s)
    (hdiv : ∀ s ∈ states, ∀ i m, (s.2 i m:ℤ) ∣ s.1.1)
    (c : (D5.Code n R K (J+1) P)) (z : RootRows) (hz : z ∈ plainRoots U V 1 16 1 2) :
    rootPath c z ∈ paths states (choices m J d P) n ↔
      Legal c (fun i => ↑(m.s i)) (gate m d) ∧ DividesActive c (start z) (complement z) ∧ present states c z := by
  rw [mem_paths_iff (choices_update _ _ _ _)]
  have hc := rootIndex_canonical hV hz
  have hcl : (rootPath c z).Closed ↔ vertex c n = (1,0) :=
    PhysicalPath.closed_fromIndex _ hc
  rw [hcl]
  constructor
  · rintro ⟨hclose,hmem,hedge⟩
    have hop j := (signed_at_path m d c z hc.1 j).mp (hedge j)
    refine ⟨⟨hclose,?_,fun j => (hop j).1,fun j => (hop j).2⟩,?_,hmem⟩
    · intro j hj
      have he := (hS _ (hmem j hj)).primitive
      change IsCoprime ((rootPath c z).pos j).1 ((rootPath c z).pos j).2 at he
      rw [rootPath_pos c z hj] at he
      exact (place_primitive hc.1 _).mp he
    · intro j hj p hp
      obtain ⟨⟨i,m⟩,_,rfl⟩ := Finset.mem_image.mp hp
      have he := hdiv _ (hmem j hj) i m
      change ( ((rootPath c z).labels j i m : ℕ):ℤ) ∣ ((rootPath c z).pos j).1 at he
      rw [rootPath_labels,rootPath_pos c z hj] at he
      exact he
  · rintro ⟨hlegal,_,hmem⟩
    exact ⟨hlegal.closed,hmem,fun j =>
      (signed_at_path m d c z hc.1 j).mpr ⟨hlegal.slots j,hlegal.edge j⟩⟩

end SmoothPred.L5Box.Offset
end

end


section
namespace SmoothPred.L5Box.Offset
open Finset D5 CResidual.C4 Walk V2.Intrinsic V2.Count L5Kernel C4Cyclic MeasureTheory AddCircle
open scoped Classical
noncomputable section
variable {n R K J P q : ℕ}

def mult (m : SignedBox K) (c : (D5.Code n R K (J+1) P)) (j : Fin n) : ℂ :=
  let e := codeOp c j
  (tent ((e.oldProd:ℝ)/m.B) : ℂ) * (tent ((e.newProd:ℝ)/m.B) : ℂ) *
    signed m.B m.D (L5Kernel.det (vertex c j.val) (vertex c (j.val+1)) / (e.sharedProd:ℤ))
      e.oldProd e.newProd

theorem signed_norm {B D : ℝ} (hB : 0 < B) (t b a : ℤ)
    (hb : B ≤ (b:ℝ) ∧ (b:ℝ) ≤ 4*B) (ha : B ≤ (a:ℝ) ∧ (a:ℝ) ≤ 4*B) :
    ‖signed B D t b a‖ ≤ 1 := by
  unfold signed L5Kernel.entry
  rw [signed_arc (measurable_majorSet B D) _ _ _ _
    (fun he => by simp only [he,on_plateau hB hb ha,Complex.ofReal_one]),norm_mul,Complex.norm_real]
  refine (mul_le_of_le_one_left (norm_nonneg _) (plateau_bound _)).trans ?_
  have hu (θ : Torus) (_ : θ ∈ (majorSet B D)ᶜ) : ‖fourier (t-b+a) θ‖ ≤ 1 := by
    rw [fourier_apply,Circle.norm_coe]
  unfold arc
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hu).trans ?_
  rw [one_mul]
  exact measureReal_le_one

theorem mult_norm (m : SignedBox K) (d : ℕ) (c : (D5.Code n R K (J+1) P)) (j : Fin n)
    (h : gate m d c j) : ‖mult m c j‖ ≤ 1 := by
  have hg (p : ℕ) (hp : p ∈ sliceMarks m.A m.B) :
      (m.B:ℝ) ≤ ((p:ℤ):ℝ) ∧ ((p:ℤ):ℝ) ≤ 4*m.B := by exact_mod_cast (mem_filter.mp hp).2
  have ht (p : ℕ) : ‖(tent ((p:ℝ)/m.B) : ℂ)‖ ≤ 1 := by
    have hh := tent_bounds (show 0 ≤ (p:ℝ)/m.B by positivity)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2
  simp only [mult,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (ht _)).trans (ht _))).trans ?_
  exact (signed_norm (by exact_mod_cast m.hB) _ _ _ (hg _ h.1) (hg _ h.2.1))

theorem coeff_code (m : SignedBox K) (d : ℕ) (ν : Fin K → ℝ) (c : (D5.Code n R K (J+1) P))
    (γ : DetOneRows (ZMod q)) :
    coefficient ν d (fun _ => 1) (fun _ _ => 1) (fun x _ => ∏ j, mult m x j) c γ =
      codeWeight ν m.B m.D d c := by
  rw [coefficient,code_prefactors]
  simp only [labelPhase,star_one,mul_one,prod_const_one,one_mul,Complex.ofReal_mul,Complex.ofReal_prod,
    codeWeight,codeFactor,mult,signed,sharedValues,prod_mul_distrib]
  ring


end
end SmoothPred.L5Box.Offset

end


section
open Finset Set
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.L5Box.Offset
open V2.Intrinsic CResidual.C4 Walk SmoothPred.D5 SmoothPred.D2 SmoothPred.D5.PhysicalWalk

variable {n R K J P : ℕ}

private theorem canonical_index_inj
    (x y : PhysicalPath.Index n R K (J+1) P)
    (hx : canonical (PhysicalPath.startOf x.2.1 x.2.2) (PhysicalPath.complementOf x.2.1 x.2.2))
    (hy : canonical (PhysicalPath.startOf y.2.1 y.2.2) (PhysicalPath.complementOf y.2.1 y.2.2))
    (h : PhysicalPath.fromIndex x = PhysicalPath.fromIndex y) :
    x = y := by
  have H (z : PhysicalPath.Index n R K (J+1) P)
      (hz : canonical (PhysicalPath.startOf z.2.1 z.2.2) (PhysicalPath.complementOf z.2.1 z.2.2)) :
      ∃ (hr : (PhysicalPath.fromIndex z).HasRoot)
        (hb : ((PhysicalPath.fromIndex z).rooted ((PhysicalPath.fromIndex z).complement hr)).Bounded R P),
        (PhysicalPath.fromIndex z).toIndex hr hb = z := by
    let hr := PhysicalPath.fromIndex_hasRoot z hz
    have hb : ((PhysicalPath.fromIndex z).rooted ((PhysicalPath.fromIndex z).complement hr)).Bounded R P := by
      rw [PhysicalPath.rooted_fromIndex z hz hr]
      exact decode_bounded z.1
    exact ⟨hr,hb,PhysicalPath.toIndex_fromIndex z hz hr hb⟩
  obtain ⟨hxR,hxB,heX⟩ := H x hx
  obtain ⟨hyR,hyB,heY⟩ := H y hy
  rw [← heX,← heY]
  have h_congr (u v : (D5.PhysicalPath n K (J+1))) (e : u=v)
      (hu : u.HasRoot) (hv : v.HasRoot)
      (bu : (u.rooted (u.complement hu)).Bounded R P)
      (bv : (v.rooted (v.complement hv)).Bounded R P) :
      u.toIndex hu bu = v.toIndex hv bv := by
    subst v
    rfl
  exact h_congr _ _ h hxR hyR hxB hyB

private theorem rootIndex_inj {c d : (D5.Code n R K (J+1) P)} {z w : RootRows}
    (he : rootIndex c z = rootIndex d w) :
    c = d ∧ z = w := by
  refine ⟨congrArg Prod.fst he,?_⟩
  obtain ⟨⟨m,k⟩,b⟩ := z
  obtain ⟨⟨m',k'⟩,b'⟩ := w
  have hm : (m:ℤ) = (m':ℤ) := congrArg (fun x => x.2.1.1) he
  have hk : (k:ℤ) = (k':ℤ) := congrArg (fun x => x.2.1.2) he
  have hb : b=b' := congrArg (fun x => x.2.2) he
  have hm0 : m=m' := by exact_mod_cast hm
  have hk0 : k=k' := by exact_mod_cast hk
  subst m'
  subst k'
  subst b'
  rfl

set_option maxHeartbeats 4000000 in
theorem signed_paths_eq_roots
    (states : Finset (D5.PhysicalState K J)) (m : SignedBox K) (d : ℕ)
    {U V H : ℝ} (hU : 0 < U) (hV : 0 < V) (hH : 0 ≤ H)
    (hS : ∀ s ∈ states, StateBounds U P s)
    (hVert : ∀ s ∈ states, V ≤ (s.1.2:ℝ) ∧ (s.1.2:ℝ) ≤ 2*V)
    (hDiv : ∀ s ∈ states, ∀ i m, (s.2 i m:ℤ) ∣ s.1.1)
    (hC : ∀ (s t : (D5.PhysicalState K J)) k, k ∈ choices m J d P s t → StepBounds H P s t k)
    (ν : Fin K → ℝ) :
    (∑ w ∈ paths states (choices m J d P) n, pathWeight ν (edgeFactor ν m.B m.D d) w) =
      ∑ c ∈ compatibleCodes (n:=n) (R:=coordRadius n H) (J:=J) (P:=P) (fun i => ↑(m.s i)) (gate m d),
        ∑ _z ∈ liveRoots states U V c, codeWeight ν m.B m.D d c := by
  classical
  let R := coordRadius n H
  let Q := paths states (choices m J d P) n
  let S := compatibleCodes (n:=n) (R:=R) (J:=J) (P:=P) (fun i => ↑(m.s i)) (gate m d)
  let Kz := S.sigma fun c => liveRoots states U V c
  have hmem {c : D5.Code n R K (J+1) P} {z : RootRows} :
      ⟨c,z⟩ ∈ Kz ↔ z ∈ plainRoots U V 1 16 1 2 ∧ rootPath c z ∈ Q := by
    rw [Finset.mem_sigma,mem_compatibleCodes,mem_liveRoots]
    constructor
    · rintro ⟨⟨hcode,_⟩,hz,hd,hp⟩
      exact ⟨hz,(signed_path_iff states m d hV hS hDiv c z hz).mpr
        ⟨hcode,hd,hp⟩⟩
    · rintro ⟨hz,hq⟩
      obtain ⟨hcode,hd,hp⟩ := (signed_path_iff states m d hV hS hDiv c z hz).mp hq
      exact ⟨⟨hcode,compatible_of_dividesActive (rootIndex_canonical hV hz).1 hd⟩,hz,hd,hp⟩
  have hsurj : ∀ w ∈ Q, ∃ (c : D5.Code n R K (J+1) P) (z : RootRows), z ∈ plainRoots U V 1 16 1 2 ∧ rootPath c z = w := by
    intro w hw
    have hR : w.HasRoot := hasRoot_path hU hS hw
    have hB : (w.rooted (w.complement hR)).Bounded R P := bounded_path hU hH hS hC hw hR
    let s := w.complement hR
    let c := encodeRecord (w.rooted s) hB
    let z : RootRows := ⟨(w.start.1.toNat,s.1.toNat),(w.start.2,s.2)⟩
    have hc : canonical w.start s := w.canonical_complement hR
    have hu : (z.1.1:ℤ)=w.start.1 := Int.toNat_of_nonneg hR.1.le
    have hco : (z.1.2:ℤ)=s.1 := Int.toNat_of_nonneg hc.2.1
    have hStart : start z = w.start := Prod.ext hu rfl
    have hComp : complement z = s := Prod.ext hco rfl
    have hIdx : rootIndex c z = w.toIndex hR hB :=
      Prod.ext rfl (Prod.ext (Prod.ext hu hco) rfl)
    have hx : rootPath c z = w := by rw [rootPath,hIdx,PhysicalPath.fromIndex_toIndex]
    refine ⟨c,z,?_,hx⟩
    have hs0 : stateAt w 0 ∈ states :=
      ((mem_paths_iff (choices_update _ _ _ _) w).mp hw).2.1 0 (Nat.zero_le n)
    have hs := (hS _ hs0).horizontal
    have hv := hVert _ hs0
    change U ≤ (w.start.1:ℝ) ∧ (w.start.1:ℝ) ≤ 16*U at hs
    change V ≤ (w.start.2:ℝ) ∧ (w.start.2:ℝ) ≤ 2*V at hv
    have huR : (z.1.1:ℝ)=(w.start.1:ℝ) := by exact_mod_cast hu
    have hzd : unitRow (start z) (complement z) := by rw [hStart,hComp]; exact hc.1
    have hu₀ : 0 < z.1.1 := by exact_mod_cast (show (0:ℤ) < z.1.1 by rw [hu]; exact hR.1)
    have hu₁ : z.1.1 ≤ ⌊U*16⌋₊ := by
      apply Nat.le_floor
      rw [huR,mul_comm U]
      exact hs.2
    have hu₂ : U*1 ≤ (z.1.1:ℝ) := by rw [huR, mul_one]; exact hs.1
    have hu₃ : z.1.2 < z.1.1 := by exact_mod_cast (show (z.1.2:ℤ)<(z.1.1:ℤ) by rw [hu,hco]; exact hc.2.2)
    have hp : z.1.1.Coprime z.1.2 := by
      apply Nat.isCoprime_iff_coprime.mp
      refine ⟨z.2.2,-z.2.1,?_⟩
      linear_combination (unitRow_iff_arithmetic z).mp hzd
    have hbelow : 1 ≤ (z.2.1:ℝ)/V := (le_div_iff₀ hV).mpr (by simpa [z] using hv.1)
    have habove : (z.2.1:ℝ)/V ≤ 2 := (div_le_iff₀ hV).mpr (by simpa [z] using hv.2)
    exact (mem_plainRoots hV z).mpr ⟨⟨hu₀,hu₁,hu₂,hu₃,hp⟩,hbelow,habove,hzd⟩
  change (∑ w ∈ Q, pathWeight ν (edgeFactor ν m.B m.D d) w) =
      ∑ c ∈ S, ∑ z ∈ liveRoots states U V c, codeWeight ν m.B m.D d c
  rw [← Finset.sum_sigma S (fun c => liveRoots states U V c)
    (fun p => codeWeight ν m.B m.D d p.1)]
  symm
  refine Finset.sum_bij (fun p _ => rootPath p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    exact (hmem.mp hp).2
  · rintro ⟨c,z⟩ hz ⟨c',z'⟩ hz' he
    have hc := rootIndex_canonical hV (hmem.mp hz).1
    have hc' := rootIndex_canonical hV (hmem.mp hz').1
    obtain ⟨hC,hzz⟩ := rootIndex_inj (canonical_index_inj _ _ hc hc' he)
    change c = c' at hC
    subst c'
    subst z'
    rfl
  · intro w hw
    obtain ⟨c,z,hz,he⟩ := hsurj w hw
    exact ⟨⟨c,z⟩,hmem.mpr ⟨hz,he.symm ▸ hw⟩,he⟩
  · intro p hp
    exact (pathWeight_code (rootIndex p.1 p.2) ν m.B m.D d (rootIndex_canonical hV (hmem.mp hp).1)).symm

end SmoothPred.L5Box.Offset
end

end


section
open Finset Set
noncomputable section
namespace SmoothPred.L5Box.Offset
open D5 D2 D5.PhysicalWalk V2.Intrinsic V2.BV V2.Count CResidual.C4 Walk
variable {n R K J P : ℕ}
def matrix (m : SignedBox K) (d P : ℕ) (ν : Fin K → ℝ) : (D5.PhysicalState K J) → (D5.PhysicalState K J) → ℂ :=
  Slots.matrix (choices m J d P) (fun a b k => edgeFactor ν m.B m.D d (a,b,k))

def traceOn (states : Finset (D5.PhysicalState K J)) (m : SignedBox K) (d P n : ℕ) (ν : Fin K → ℝ) : ℂ :=
  ∑ p ∈ states.image Prod.fst,
    D7.wpair states (fun _ => statePrefactor ν J) (D7.positionIndicator Prod.fst p)
      ((D7.applyKernel states (matrix m d P ν))^[n] (D7.positionIndicator Prod.fst p))

theorem signed_atoms
    (states : Finset (D5.PhysicalState K J)) (m : SignedBox K) (d : ℕ)
    {U V H : ℝ} (hU : 0 < U) (hV : 0 < V) (hH : 0 ≤ H) (hn : 0 < n)
    (hS : ∀ s ∈ states, StateBounds U P s)
    (hVert : ∀ s ∈ states, V ≤ (s.1.2:ℝ) ∧ (s.1.2:ℝ) ≤ 2*V)
    (hDiv : ∀ s ∈ states, ∀ i m, (s.2 i m:ℤ) ∣ s.1.1)
    (hC : ∀ (s t : (D5.PhysicalState K J)) k, k ∈ choices m J d P s t → StepBounds H P s t k)
    (ν : Fin K → ℝ)
    (F : D5.Code n (coordRadius n H) K (J+1) P → ℝ → ℝ → ℝ → ℂ)
    (hF : ∀ c ∈ compatibleCodes (fun i => ↑(m.s i)) (gate m d), GridEvaluation states U V 0 c (F c)) :
    (U*V)⁻¹ • traceOn states m d P n ν =
      ∑ c ∈ compatibleCodes (fun i => ↑(m.s i)) (gate m d), ∑ γ : (DetOneRows (ZMod 1)),
        codeWeight ν m.B m.D d c * arithmeticAtom U V 1 16 1 2 c γ (F c) := by
  classical
  unfold traceOn matrix
  rw [sum_matrix_signed (choices_update m J d P),
    signed_paths_eq_roots states m d hU hV hH hS hVert hDiv hC,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hcode := (mem_compatibleCodes.mp hc).1
  have hcomp := (mem_compatibleCodes.mp hc).2
  have hp := (alphabet_satisfies hn hcode.slots m.hp : ∀ p ∈ alphabet c, p.Prime)
  rw [arithmeticAtom_sum_eq_physicalRoots hV hcode.primitive hcomp hp]
  apply congrArg (fun z : ℂ => (U*V)⁻¹ • z)
  unfold liveRoots
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  rw [hF c hc z hz]
  by_cases hPz : present states c z <;> simp [hPz,e]

end SmoothPred.L5Box.Offset
end

end


section
open Finset Set Filter Real
open scoped BigOperators Topology
noncomputable section
namespace SmoothPred.L5Box.Offset
open V2.Intrinsic CResidual.C4 Walk SmoothPred.D5 SmoothPred.D6 SmoothPred.D5.PhysicalWalk SmoothPred.V2.BV SmoothPred.V2.Count

set_option maxHeartbeats 700000 in
theorem eventually_offset_transfer {C δ E : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (U V H BV : ℝ) (P : ℕ),
        exp (δ*L) ≤ U → exp (L^(76/100:ℝ)/2)*U ≤ V → V ≤ exp (2*L) →
        0 ≤ BV → BV+2 ≤ exp (C*L^(72/100:ℝ)) → 0 ≤ H →
        H ≤ exp (C*L^(21/100:ℝ)) → (P:ℝ) ≤ exp (L^(1/5:ℝ)) →

        let n := d6PathLength 1 L
        let J := marks 1 L
        let R := coordRadius n H
        let Code := D5.Code n R K (J+1) P
        let ModRoot := DetOneRows (ZMod 1)
        ∀ (states : Finset (D5.PhysicalState K J))
          (m : SignedBox K) (d : ℕ)
          (ν : Fin K → ℝ)
          (F : Code → ℝ → ℝ → ℝ → ℂ),
          (∀ s ∈ states, StateBounds U P s) →
          (∀ s ∈ states, V ≤ (s.1.2:ℝ) ∧ (s.1.2:ℝ) ≤ 2*V) →
          (∀ s ∈ states, ∀ i m, (s.2 i m:ℤ) ∣ s.1.1) →
          (∀ (s t : D5.PhysicalState K J) k,
            k ∈ choices m J d P s t → StepBounds H P s t k) →
          (∀ i, 0 < ν i) → (∏ i, (ν i)⁻¹) ≤ exp C → 0 < d →
          (∀ c ∈ compatibleCodes (fun i => ↑(m.s i)) (gate m d), GridEvaluation states U V 0 c (F c)) →
          (∀ c ∈ compatibleCodes (fun i => ↑(m.s i)) (gate m d), SectionBounds 1 16 1 2 1 BV (F c)) →
          ‖(U*V)⁻¹ • traceOn states m d P n ν -
             (∑ c ∈ compatibleCodes (fun i => ↑(m.s i)) (gate m d), ∑ γ : ModRoot,
                codeWeight ν m.B m.D d c *
                  modelAtom 1 16 1 2 1 c (F c))‖ ≤ exp (-(E*(n:ℝ)*log L)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_signed_intrinsic_transfer hC hδ hE K]
    with L hL hT
  intro U V H BV P hu hv hv' hBV hBV' hH hH' hP
  dsimp only
  let n := d6PathLength 1 L
  let J := marks 1 L
  let R := coordRadius n H
  intro states m d ν F hS hVert hDiv hCstep hν hν' hd hEval hSec
  have hU0 : 0 < U := (exp_pos _).trans_le hu
  have hV0 : 0 < V := (mul_pos (exp_pos _) hU0).trans_le hv
  have hn1 : (1:ℝ) ≤ (n:ℝ) := (one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (d6_path_scale hL (show (0:ℝ) ≤ 1 by norm_num)).1
  have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hn1)
  rw [signed_atoms states m d hU0 hV0 hH hn hS hVert hDiv hCstep ν F hEval]
  have hq : ((1:ℕ):ℝ) ≤ 2*exp (L^(5/100:ℝ)) := by
    have := Real.one_le_exp (show 0 ≤ L^(5/100:ℝ) by positivity)
    norm_num; linarith
  have hscale := hT U V 16 H BV 1 1 P 1 hu hv hv' (by norm_num) (by norm_num)
    hBV (by norm_num) (by norm_num) hH hH' hP hq (by simpa only [mul_one,one_mul] using hBV')
  dsimp only at hscale
  have h := hscale (fun i => ↑(m.s i)) (gate m d) ν d (fun _ => 1)
    (fun _ _ => 1) (fun c _ => ∏ j, mult m c j) (fun c _ => F c)
    (fun i p hp => ⟨m.hp i p hp,Nat.coprime_one_right _⟩) hν hν' (by exact_mod_cast hd)
    (fun _ => by simp) (fun c hc j => by
      unfold sharedValues
      exact_mod_cast ((mem_compatibleCodes.mp hc).1.edge j).2.2.1.1)
    (fun _ _ _ => by simp) (fun c hc _ => by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ =>
        mult_norm m d c j ((mem_compatibleCodes.mp hc).1.edge j)))
    (fun c hc _ => hSec c hc)
  simpa only [coeff_code] using h

end SmoothPred.L5Box.Offset
end

end


section
namespace SmoothPred.L5Box.Offset
open TransitionMarkFibre TransitionMarkFibre.MarkBox Walk
open Set Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV SmoothPred.V2.BV SmoothPred.V2.Count
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {C E δ : ℝ}

def v1TransferConst (C : ℝ) (K : ℕ) : ℝ := C + v1BudgetConst C K + 2

private theorem v1Budget_pos (hC : 0 ≤ C) (K : ℕ) : 0 ≤ v1BudgetConst C K := by
  unfold v1BudgetConst
  positivity

private theorem v1Budget_plus_two (hC : 0 ≤ C) (K : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    exp (v1BudgetConst C K*L^((22:ℝ)/100)) + 2 ≤
      exp (v1TransferConst C K*L^((72:ℝ)/100)) := by
  let X := L^((22:ℝ)/100)
  let Y := L^((72:ℝ)/100)
  let A := v1BudgetConst C K
  have ha : 0 ≤ A := v1Budget_pos hC K
  have hy : 1 ≤ Y := one_le_rpow hL (by norm_num)
  have hx : 1 ≤ X := one_le_rpow hL (by norm_num)
  have hxy : X ≤ Y := rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hE : 1 ≤ exp (A*X) := one_le_exp (mul_nonneg ha (by linarith))
  have hlog : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  change exp (A*X)+2 ≤ _
  calc
    _ ≤ 3*exp (A*X) := by linarith
    _ = exp (log 3+A*X) := by rw [exp_add,exp_log (by norm_num)]
    _ ≤ _ := exp_le_exp.mpr (by
      change log 3 + A*X ≤ (C+A+2)*Y
      nlinarith only [hlog,hy,mul_le_mul_of_nonneg_left hxy ha,mul_nonneg hC
        (show (0:ℝ)≤Y by linarith)])

set_option maxHeartbeats 400000 in




theorem eventually_signed_physical_model (hC : 0 ≤ C) (hδ : 0 < δ) (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (m : MarkBox K) (b : SignedBox K) (d P : ℕ),
        b.s = m.s → b.B = m.B →
        0 < d → m.disjoint →
        (∀ i p, p ∈ m.s i → p ≤ P) →
        exp (δ*L) ≤ (m.U d:ℝ) →
        exp (L^(76/100:ℝ)/2)*(m.U d:ℝ) ≤ m.height → m.height ≤ exp (2*L) →
        ((8*m.H d:ℕ):ℝ) ≤ exp (C*L^(21/100:ℝ)) → (P:ℝ) ≤ exp (L^(1/5:ℝ)) →
        ∀ (μ : Fin K → ℕ → ℝ) (ν : Fin K → ℝ) (Z : Fin K → ℕ)
          (Δ ε : Fin K → ℝ),
          (∀ i, 0 < ν i) → (∏ i, (ν i)⁻¹) ≤ exp C →
          (∀ i, (Z i:ℝ) ≤ exp (L^((1:ℝ)/5))) →
          (∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1) →
          let J := marks 1 L
          let n := d6PathLength 1 L
          let W := coordRadius n ((8*m.H d:ℕ):ℝ)
          let F := fun c : D5.Code n W K (J+1) P =>
            codeF m μ Z Δ ε c (m.U d:ℝ) m.height 0 (v1CodeMask m μ Z Δ ε c (1/16))
          ‖(((m.U d:ℝ)*m.height)⁻¹ •
              traceOn (m.enlargedTrimmed J d (m.v1LocalGate μ Z Δ ε)) b d P n ν) -
             (∑ c ∈ compatibleCodes (fun i => ↑(b.s i)) (gate b d),
              ∑ _γ : DetOneRows (ZMod 1),
                codeWeight ν b.B b.D d c *
                  modelAtom 1 16 1 2 1 c (F c))‖ ≤ exp (-(E*(n:ℝ)*log L)) := by
  let C' := v1TransferConst C K
  have hCC' : C ≤ C' := by
    unfold C' v1TransferConst
    linarith only [v1Budget_pos hC K]
  filter_upwards [eventually_signedEnlarged_grid_sections hC K,
    eventually_offset_transfer (C:=C') (hC.trans hCC') hδ hE K,
    eventually_ge_atTop (1:ℝ)] with L hs hmodel hL
  intro m b d P hsB hb hd hdis hband hU hgap hHt hH hP μ ν Z Δ ε hν hν' hZ hΔ
  dsimp only
  let BV := exp (v1BudgetConst C K*L^((22:ℝ)/100))
  have hH' : ((8*m.H d:ℕ):ℝ) ≤ exp (C'*L^((21:ℝ)/100)) := hH.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC' (by positivity)))
  have hν'' : (∏ i,(ν i)⁻¹) ≤ exp C' := hν'.trans (exp_le_exp.mpr hCC')
  have hβ : |(0:ℝ)| *(m.M:ℝ)*(m.N:ℝ) ≤ exp (C*L^((1:ℝ)/20)) := by simp; positivity
  have hn : 0 < d6PathLength 1 L := by
    have h := (Real.one_le_rpow hL (by norm_num : (0:ℝ)≤1/2)).trans
      (d6_path_scale hL (by norm_num : (0:ℝ)≤1)).1
    exact_mod_cast h
  have H := hmodel (m.U d) m.height ((8*m.H d:ℕ):ℝ) BV P hU hgap hHt
    (by positivity) (v1Budget_plus_two hC K hL) (by positivity) hH' hP
  dsimp only at H
  refine H (m.enlargedTrimmed (marks 1 L) d (m.v1LocalGate μ Z Δ ε)) b d ν
    (fun c => codeF m μ Z Δ ε c (m.U d:ℝ) m.height 0 (v1CodeMask m μ Z Δ ε c (1/16)))
    (fun _ hx => m.enlarged_stateBounds hband (mem_filter.mp hx).1)
    (fun x hx => ((m.mem_enlarged x).mp (mem_filter.mp hx).1).2.1)
    (fun _ hx => m.enlarged_labelDiv (mem_filter.mp hx).1) ?_ hν hν'' hd ?_ ?_
  · intro x y k hk
    have he : b.H d = 8*m.H d := by unfold SignedBox.H MarkBox.H; rw [hb]; ring
    exact he ▸ b.choices_step hk
  ·
    intro c hc
    have hcode := (mem_compatibleCodes.mp hc).1
    have hvalid : ∀ j, (codeOp c j).Valid m.bands := by
      unfold MarkBox.bands
      rw [← hsB]
      exact hcode.slots
    have hprime := alphabet_prime hn (fun i p hp => m.hp i p hp) hvalid
    have htest := hs m d P 0 μ Z Δ ε hd hP hH hβ hZ hΔ hband c hdis hvalid hcode.primitive hprime
    exact htest.1
  ·
    intro c hc
    have hcode := (mem_compatibleCodes.mp hc).1
    have hvalid : ∀ j, (codeOp c j).Valid m.bands := by
      unfold MarkBox.bands
      rw [← hsB]
      exact hcode.slots
    have hprime := alphabet_prime hn (fun i p hp => m.hp i p hp) hvalid
    have htest := hs m d P 0 μ Z Δ ε hd hP hH hβ hZ hΔ hband c hdis hvalid hcode.primitive hprime
    exact htest.2

end
end SmoothPred.L5Box.Offset

end


section
namespace SmoothPred.L5Box.Offset
open Finset TransitionMarkFibre D2 D5 CResidual.C4 L5Kernel C4Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : SignedBox K)
theorem flip_choice {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {u v : PhysicalState K J} {k : PhysicalChoice K J}
    (hk : k ∈ choices m J d P u v) :
    back u k ∈ choices m J d P v u ∧ back v (back u k) = k ∧
    decodeSlot (v,u,back u k) = (decodeSlot (u,v,k)).reverse := by
  obtain ⟨_,hh⟩ := mem_choices.mp hk
  let e := decodeSlot (u,v,k)
  have hs : e.src = u.2 := MarkBox.decoded_src u v k
  have ht : e.dst = v.2 := hh.2.1
  have he : e.Valid (fun i => ↑(m.s i)) := hh.1
  have hr : decodeSlot (v,u,back u k) = e.reverse := by
    change SlotOp.ofSrc e.pick v.2 e.old = e.reverse
    rw [← ht]
    exact SlotOp.srcEquiv.left_inv e.reverse
  refine ⟨?_,?_,hr⟩
  · apply mem_choices.mpr
    refine ⟨fun i => ⟨m.positive i _ (he i).2.2.1,hP i _ (he i).2.2.1⟩,?_⟩
    unfold CResidual.C4.legal
    dsimp only
    rw [hr]
    have hcross : crossV v.1 u.1 = -crossV u.1 v.1 := by unfold crossV; ring
    rw [hcross,Int.natAbs_neg,dvd_neg]
    exact ⟨(SlotOp.valid_reverse_iff e _).mpr he,hs,hh.2.2.2.1,
      hh.2.2.1,hh.2.2.2.2⟩
  · funext i
    refine Prod.ext rfl ?_
    change v.2 i (e.pick i) = e.new i
    rw [← ht]
    simp only [SlotOp.dst,Fin.insertNth_apply_same]

theorem matrix_star {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (ν : Fin K → ℝ) (u v : PhysicalState K J) :
    matrix m d P ν u v = star (matrix m d P ν v u) := by
  unfold matrix Slots.matrix
  rw [star_sum]
  refine sum_bij' (fun k _ => back u k) (fun k _ => back v k)
    (fun k hk => (flip_choice m hP hk).1) (fun k hk => (flip_choice m hP hk).1)
    (fun k hk => (flip_choice m hP hk).2.1) (fun k hk => (flip_choice m hP hk).2.1) ?_
  intro k hk
  have h := (flip_choice m hP hk).2.2
  have he : L5Kernel.det v.1 u.1 = -L5Kernel.det u.1 v.1 := by unfold L5Kernel.det; ring
  have hdiv : ((decodeSlot (u,v,k)).sharedProd:ℤ) ∣ L5Kernel.det u.1 v.1 := by
    rw [show L5Kernel.det u.1 v.1 = crossV u.1 v.1 by unfold L5Kernel.det crossV;ring]
    exact (mem_choices.mp hk).2.2.2.2.2.2.1
  have hneg {a b : ℤ} (h : b ∣ a) : -a/b = -(a/b) := by
    obtain ⟨z,rfl⟩ := h
    by_cases hb : b = 0
    · simp [hb]
    rw [← mul_neg,Int.mul_ediv_cancel_left _ hb,Int.mul_ediv_cancel_left _ hb]
  simp only [edgeFactor,h,SlotOp.oldProd_reverse,SlotOp.newProd_reverse,
    SlotOp.sharedProd_reverse,he,hneg hdiv]
  rw [entry_flip _ _ (fun t => by simp [neg_div,plateau_even])]
  simp only [star_mul',Complex.star_def,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

end
end SmoothPred.L5Box.Offset

end


section
namespace SmoothPred.L5Box.Offset
open Finset TransitionMarkFibre D2 D5 CResidual.C4 L5Kernel C4Cyclic
open MarkBox (labelProdAt)
open scoped Classical ComplexConjugate
noncomputable section
variable {K J d : ℕ} (b : SignedBox K) (m : MarkBox K)



def carrier (hb : 1 < b.B) (hn : 2 ≤ b.N) : MarkBox K := by
  have hz : 0 < b.Z := by have := b.hcut; omega
  have he : roughCut 0 b.Z = b.Z := by
    simp [roughCut,Real.exp_log (show 0 < (b.Z:ℝ) by exact_mod_cast hz)]
  exact ⟨0,b.Z,b.M,b.N,b.B,b.s,b.f,∅,hz,b.hM,hn,hb,
    by rw [he]; have := b.hcut; omega,b.hp,by rw [he]; exact b.hsmall,by simp,by simp⟩

theorem upper_floor (hb : b.B = m.B) (hm : b.M = m.M)
    {u : PhysicalState K J} (hu : u ∈ b.states J d) : u.1.1.natAbs ≤ 16 * m.U d := by
  obtain ⟨v,k,h⟩ := b.source_mem hu
  obtain ⟨hh,hd⟩ := mem_filter.mp h
  obtain ⟨⟨z,⟨a,t⟩,⟨p,q⟩,i⟩,hy,he⟩ := mem_image.mp hh
  have heq := congrArg Prod.fst he
  change srcState (slot b.f a t z i) p q = u at heq
  rw [← heq]
  rw [← he] at hd
  simp only [L5Box.place,encodeArc,decodeSlot_arc] at hd
  change d ≤ padD z ∧ padD z < 2*d at hd
  obtain ⟨_,hab,hpq⟩ := in_slotPackets.mp hy
  obtain ⟨ha,ht⟩ := mem_product.mp (mem_filter.mp (mem_retained.mp hab).1).1
  have hp := (b.active_mem (mem_product.mp (mem_filter.mp hpq).1).1).2.1
  have hpos : (srcState (slot b.f a t z i) p q).1.1 = ((padD z*t*p.1 : ℕ):ℤ) := by
    simp only [srcState,(slot_products b.f z i (b.hprod _ ha) (b.hprod _ ht)).1,Nat.cast_mul]
  rw [hpos,Int.natAbs_natCast,MarkBox.U,← hb,← hm]
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul (show padD z+1 ≤ 2*d from hd.2)
    (le_refl (4*b.B))) (le_refl b.M)
  rw [show (padD z+1)*(4*b.B)*b.M = padD z*(4*b.B)*b.M+4*(b.B*b.M) by ring,
    show 2*d*(4*b.B)*b.M = 8*(d*b.B*b.M) by ring] at h₂
  have hl := Nat.mul_le_mul (show 1 ≤ b.B from b.hB) b.hM
  have hhi := Nat.mul_le_mul (Nat.mul_le_mul (le_refl (padD z)) (mem_filter.mp ht).2.2) hp
  change padD z*t*p.1 ≤ padD z*(4*b.B)*b.M at hhi
  omega

theorem subset_enlarged (hs : b.s=m.s) (hb : b.B=m.B) (hm : b.M=m.M) (hn : b.N=m.N) :
    b.states J d ⊆ m.enlarged J d := by
  intro u hu
  have h := b.vertexFacts hu
  rw [m.mem_enlarged]
  obtain ⟨n,_,_,_,he⟩ := h.factor
  refine ⟨?_,?_,h.state.primitive,?_,⟨n,he⟩⟩
  · have hx : ((u.1.1.natAbs:ℕ):ℝ) = u.1.1 := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h.nonneg.1]
    rw [← hx]
    have h₁ : m.U d ≤ b.U d := by unfold MarkBox.U SignedBox.U; rw [←hb,←hm]; omega
    exact_mod_cast And.intro (h₁.trans h.horiz.1) (upper_floor b m hb hm hu)
  · have hy : ((u.1.2.natAbs:ℕ):ℝ) = u.1.2 := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h.nonneg.2]
    rw [←hy,MarkBox.height,← hn,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    have hv : b.N ≤ u.1.2.natAbs*2 := by have := h.vert; omega
    exact_mod_cast And.intro hv h.vert.2
  · rw [← hs]
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (h.label i)

end
end SmoothPred.L5Box.Offset

end


section
namespace SmoothPred.L5Box.Offset
open Finset TransitionMarkFibre D2 D5 CResidual.C4 L5Kernel C4Cyclic
open MarkBox (labelProdAt)
open scoped Classical ComplexConjugate
noncomputable section
variable {K J d P : ℕ} (b : SignedBox K) (m : MarkBox K)
variable {u v : PhysicalState K J} {c r : ℕ → ℂ}



theorem same_product (hs : b.s=m.s) (hu : u ∈ m.enlarged J d)
    (hv : v ∈ b.states J d) (hpos : v.1 = u.1) : labelProdAt u=labelProdAt v := by
  obtain ⟨_,_,_,hPad,hD⟩ := (m.mem_enlarged u).mp hu
  have hV := b.vertexFacts hv
  obtain ⟨a,_,_,hrough,he⟩ := hV.factor
  have hPadV : v.2 ∈ allPads m.s (J+1) := by
    rw [←hs]
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (hV.label i)
  have hcop : (labelProdAt u).Coprime a := b.pad_coprime (hs.symm ▸ hPad) hrough
  have hG : labelProdAt u ∣ labelProdAt v := by
    apply hcop.dvd_of_dvd_mul_right
    rw [← he,hpos]
    exact hD
  have hsub := Nat.primeFactorsList_sublist_of_dvd hG (b.labelPos hv).ne'
  have hlen : (labelProdAt u).primeFactorsList.length =
      (labelProdAt v).primeFactorsList.length :=
    (m.labelProdAt_factor_count hPad).trans (m.labelProdAt_factor_count hPadV).symm
  have hu0 : labelProdAt u ≠ 0 := by
    exact (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      m.positive _ _ (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hPad i) j)).ne'
  exact ((Nat.prod_primeFactorsList hu0).symm.trans
    (congrArg List.prod (hsub.eq_of_length hlen))).trans (Nat.prod_primeFactorsList (b.labelPos hv).ne')

theorem active_position (hne : b.endpoint J d c r u.1 ≠ 0) :
    ∃ v ∈ b.states J d, v.1=u.1 := by
  by_contra no
  exact hne (by rw [SignedBox.endpoint,dite_eq_right no])

theorem extended_facts (hs : b.s=m.s) (hu : u ∈ m.enlarged J d)
    (hne : b.endpoint J d c r u.1 ≠ 0) : b.VertexFacts d u := by
  obtain ⟨v,hv,he⟩ := active_position b hne
  have h := b.vertexFacts hv
  have hp := same_product b m hs hu hv he
  have hl : ∀ i j, u.2 i j ∈ b.s i := by
    rw [hs]; exact (m.enlarged_geometry hu).2.2.2.1
  refine ⟨⟨?_,?_,fun i j => ⟨b.positive i _ (hl i j), b.hsmall i _ (hl i j)⟩⟩,?_,?_,?_,hl,?_,?_⟩
  · rw [←he]; exact h.state.horizontal
  · rw [←he]; exact h.state.primitive
  · rw [←he]; exact h.nonneg
  · rw [←he]; exact h.horiz
  · rw [←he]; exact h.vert
  · rw [←he,hp]; exact h.factor
  · rw [←he]; exact h.long

theorem supported (hs : b.s=m.s) (hd : distinctBands b)
    (hu : u ∈ m.enlarged J d) (hv : v ∈ m.enlarged J d)
    (h₁ : b.endpoint J d c r u.1 ≠ 0) (h₂ : b.endpoint J d c r v.1 ≠ 0)
    (hne : matrix b d P (bandV b.s) u v ≠ 0) :
    u ∈ b.states J d ∧ v ∈ b.states J d := by
  obtain ⟨k,hk,he⟩ := exists_ne_zero_of_sum_ne_zero hne
  have h := mem_options.mp (choices_live b hd (extended_facts b m hs hu h₁)
    (extended_facts b m hs hv h₂) hk he)
  exact ⟨mem_union.mpr (Or.inl (mem_image.mpr ⟨_,h,rfl⟩)),
    mem_union.mpr (Or.inr (mem_image.mpr ⟨_,h,rfl⟩))⟩

end
end SmoothPred.L5Box.Offset

end


section
namespace SmoothPred.L5Box.Offset
open Finset TransitionMarkFibre D2 D5 CResidual.C4 L5Kernel C4Cyclic
open MarkBox (labelProdAt)
open scoped Classical ComplexConjugate
noncomputable section
variable {K J d P : ℕ} (b : SignedBox K) (m : MarkBox K)

def pairOn (b : SignedBox K) (d : ℕ) (c r : ℕ → ℂ) (S : Finset (PhysicalState K J))
    (A : PhysicalState K J → PhysicalState K J → ℂ) :=
  D7.wpair S (fun _ => statePrefactor (bandV b.s) J) (fun u => b.endpoint J d c r u.1)
    (D7.applyKernel S A (fun u => b.endpoint J d c r u.1))

theorem edges (d : ℕ) (c r : ℕ → ℂ) (S : Finset (PhysicalState K J))
    (A : PhysicalState K J → PhysicalState K J → ℂ) :
    pairOn b d c r S A = ∑ y ∈ S ×ˢ S,
      ((statePrefactor (bandV b.s) J:ℝ):ℂ) * star (b.endpoint J d c r y.1.1) *
        (A y.1 y.2 * b.endpoint J d c r y.2.1) := by
  simp only [pairOn,D7.wpair,D7.applyKernel,sum_product,mul_sum]

theorem pair_equal (hs : b.s=m.s) (hb : b.B=m.B) (hm : b.M=m.M) (hn : b.N=m.N)
    (hdis : distinctBands b) (hP : ∀ i p, p ∈ b.s i → p ≤ P)
    (good : PhysicalState K J → Prop) (c r : ℕ → ℂ) :
    pairOn b d c r ((b.states J d).filter good) (b.mat J d) =
    pairOn b d c r (m.enlargedTrimmed J d good) (matrix b d P (bandV b.s)) := by
  let S := (b.states J d).filter good
  have hsub : S ⊆ m.enlargedTrimmed J d good :=
    filter_subset_filter _ (subset_enlarged b m hs hb hm hn)
  rw [edges,edges]
  trans ∑ y ∈ S ×ˢ S,
      ((statePrefactor (bandV b.s) J:ℝ):ℂ) * star (b.endpoint J d c r y.1.1) *
        (matrix b d P (bandV b.s) y.1 y.2 * b.endpoint J d c r y.2.1)
  · refine sum_congr rfl fun y hy => ?_
    obtain ⟨hu,hv⟩ := mem_product.mp hy
    have hm' : b.mat J d y.1 y.2 = matrix b d P (bandV b.s) y.1 y.2 :=
      mat_choices b hdis hP (mem_filter.mp hu).1 (mem_filter.mp hv).1
    rw [hm']
  · refine sum_subset (product_subset_product hsub hsub) ?_
    rintro ⟨u,v⟩ h hnot
    obtain ⟨hu,hv⟩ := mem_product.mp h
    dsimp only
    by_cases h₁ : b.endpoint J d c r u.1 = 0
    · rw [h₁,star_zero,mul_zero,zero_mul]
    by_cases h₂ : b.endpoint J d c r v.1 = 0
    · rw [h₂,mul_zero,mul_zero]
    by_cases he : matrix b d P (bandV b.s) u v = 0
    · rw [he,zero_mul,mul_zero]
    obtain ⟨hx,hy⟩ := supported b m hs hdis (mem_filter.mp hu).1 (mem_filter.mp hv).1 h₁ h₂ he
    exact (hnot (mem_product.mpr ⟨mem_filter.mpr ⟨hx,(mem_filter.mp hu).2⟩,
      mem_filter.mpr ⟨hy,(mem_filter.mp hv).2⟩⟩)).elim

end
end SmoothPred.L5Box.Offset

end


section
open Finset Set
open scoped BigOperators
noncomputable section
namespace SmoothPred.L5Box.Offset
open V2.Intrinsic CResidual.C4 D5 D2 D5.PhysicalWalk V2.Walk
variable {n R K J P : ℕ}

def offsetCodes (states : Finset (D5.PhysicalState K J)) (b : SignedBox K) (d : ℕ) : Finset (D5.Code n R K (J+1) P) := by
  classical
  exact (codes (fun i => ↑(b.s i)) (Offset.gate b d)).filter (fun c => present states c identityRows)

theorem mem_offsetCodes {states : Finset (D5.PhysicalState K J)} {b : SignedBox K} {d : ℕ} {c : (D5.Code n R K (J+1) P)} :
    c ∈ offsetCodes states b d ↔
      Legal c (fun i => ↑(b.s i)) (Offset.gate b d) ∧ present states c identityRows := by
  classical
  simp only [offsetCodes,Finset.mem_filter,mem_codes]

theorem offsetPath_mem_iff (states : Finset (D5.PhysicalState K J)) (b : SignedBox K) (d : ℕ)
    (hPrim : ∀ s ∈ states, IsCoprime s.1.1 s.1.2)
    (c : (D5.Code n R K (J+1) P)) :
    modelPath c ∈ paths states (choices b J d P) n ↔
      c ∈ offsetCodes states b d := by
  rw [mem_offsetCodes,mem_paths_iff (choices_update _ _ _ _)]
  have hclose : (modelPath c).Closed ↔ vertex c n = (1,0) :=
    PhysicalPath.closed_fromIndex _ identityRows_canonical
  rw [hclose]
  constructor
  · rintro ⟨hc,hS,hE⟩
    have hstep j := (signed_at_path b d c identityRows
      identityRows_canonical.1 j).mp (hE j)
    refine ⟨⟨hc,?_,fun j => (hstep j).1,fun j => (hstep j).2⟩,hS⟩
    intro j hj
    have h := hPrim _ (hS j hj)
    rw [modelPath_state c hj] at h
    exact h
  · rintro ⟨hc,hS⟩
    exact ⟨hc.closed,hS, fun j =>
      (signed_at_path b d c identityRows identityRows_canonical.1 j).mpr
        ⟨hc.slots j,hc.edge j⟩⟩



theorem offsetCodes_gate_iff (hR : 1 ≤ R) (gate : (D5.PhysicalState K J) → Prop) (draw : Draw P)
    (b : SignedBox K) (d : ℕ) (c : (D5.Code n R K (J+1) P)) :
    c ∈ offsetCodes (modelStates R gate draw) b d ↔
      Legal c (fun i => ↑(b.s i)) (Offset.gate b d) ∧
      (∀ j ≤ n, gate (vertex c j,listAt c j)) ∧ lineDrawAllows c draw := by
  rw [mem_offsetCodes]
  refine and_congr_right fun hc => ?_
  have hBox {j : ℕ} (hj : j ≤ n) : (vertex c j,listAt c j) ∈ boxedStates R P K J := by
    apply (mem_boxedStates _).mpr
    have hz : (vertex c j).1.natAbs ≤ R ∧ (vertex c j).2.natAbs ≤ R := by
      cases j with
      | zero => simp [vertex,hR]
      | succ k =>
        rw [vertex,dite_eq_left (show k < n by omega)]
        exact ⟨signedCoord_bound _,signedCoord_bound _⟩
    exact ⟨hz.1,hz.2,fun i m => alphabet_range c (list_mem c j i m)⟩
  have hLine (j : ℕ) :
      lineHit draw (vertex c j,listAt c j) ↔
        ∀ p ∈ heldTags c j, draw p = pathLine c j p := by
    simp only [lineHit,heldTags,Finset.mem_filter,Finset.mem_univ,true_and,pathLine]
    refine forall_congr' fun p => ?_
    have heq : (∃ i m, listAt c j i m = tagValue p) ↔ tagValue p ∈ active c j := by
      constructor
      · rintro ⟨i,m,he⟩
        exact Finset.mem_image.mpr ⟨(i,m),Finset.mem_univ _,he⟩
      · intro hp
        obtain ⟨⟨i,m⟩,_,he⟩ := Finset.mem_image.mp hp
        exact ⟨i,m,he⟩
    rw [heq]
  change (∀ j ≤ n, stateAt (modelPath c) j ∈ modelStates R gate draw) ↔ _
  constructor
  · intro h
    have h' (j : ℕ) (hj : j ≤ n) := h j hj
    refine ⟨?_,?_⟩
    · intro j hj
      have hJ := h' j hj
      rw [modelPath_state c hj,mem_modelStates] at hJ
      exact hJ.2.2.1
    · intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hJ := h' j hj'
      rw [modelPath_state c hj',mem_modelStates] at hJ
      exact (hLine j).mp hJ.2.2.2
  · rintro ⟨hG,hL⟩ j hj
    rw [modelPath_state c hj, mem_modelStates]
    exact ⟨hBox hj,hc.primitive j hj,hG j hj,
      (hLine j).mpr (hL j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩

set_option maxHeartbeats 3000000 in


theorem offset_matrix_eq_code_sum
    (states : Finset (D5.PhysicalState K J)) (b : SignedBox K) (d : ℕ)
    (hBox : ∀ s ∈ states, s ∈ boxedStates R P K J)
    (hPrim : ∀ s ∈ states, IsCoprime s.1.1 s.1.2)
    (E : (D5.PhysicalState K J) → (D5.PhysicalState K J) → PhysicalChoice K J → ℂ)
    (w : (D5.PhysicalState K J) → ℝ) :
    D7.wpair states w (D7.positionIndicator Prod.fst (1,0))
      ((D7.applyKernel states (Slots.matrix (choices b J d P) E))^[n]
        (D7.positionIndicator Prod.fst (1,0))) =
      ∑ c ∈ offsetCodes (R:=R) (P:=P) (n:=n) states b d, weightedProduct E w (modelPath c) := by
  classical
  let Q := paths states (choices b J d P) n
  let Q₀ := Q.filter fun a => a.start=(1,0)
  let S := offsetCodes (R:=R) (P:=P) (n:=n) states b d
  rw [matrix_at_eq_paths (choices_update b J d P)]
  change (∑ a ∈ Q₀, weightedProduct E w a) = ∑ c ∈ S, weightedProduct E w (modelPath c)
  symm
  refine Finset.sum_bij (fun c _ => modelPath c) ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_filter.mpr ⟨(offsetPath_mem_iff states b d hPrim c).mpr hc,rfl⟩
  · intro c _ d _ e
    have h := congrArg PhysicalPath.data e
    rw [modelPath_data,modelPath_data] at h
    exact (recordEquiv n R K (J+1) P).symm.injective (Subtype.ext h)
  · intro a ha
    obtain ⟨haQ,ha₀⟩ := Finset.mem_filter.mp ha
    have H := (mem_paths_iff (choices_update b J d P) a).mp haQ
    have hb : a.data.Bounded R P := by
      refine ⟨?_,?_,?_⟩
      · intro j
        have hT := (mem_boxedStates _).mp (hBox _ (H.2.1 (j.val+1) j.isLt))
        have hS := And.intro hT.1 hT.2.1
        change ((a.pos (j.val+1)).1).natAbs ≤ R ∧ ((a.pos (j.val+1)).2).natAbs ≤ R at hS
        simpa only [PhysicalPath.pos,dite_eq_left j.isLt,Fin.eta] using hS
      · exact ((mem_boxedStates _).mp (hBox _ (H.2.1 0 (Nat.zero_le _)))).2.2
      · intro j
        exact (mem_choices.mp (H.2.2 j)).1
    let c := encodeRecord a.data hb
    have hx : modelPath c = a := by
      have hD : (modelPath c).data=a.data := (modelPath_data c).trans (decode_encode_record _ hb)
      cases a with
      | mk z r =>
        change PhysicalPath.mk (1,0) (modelPath c).data = PhysicalPath.mk z r
        change z=(1,0) at ha₀
        rw [hD,ha₀]
    exact ⟨c,(offsetPath_mem_iff states b d hPrim c).mp (hx.symm ▸ haQ),hx⟩
  · intro c hc
    rfl

end SmoothPred.L5Box.Offset
end

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 TransitionMarkFibre L5Box
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J d P : ℕ}
variable {m : SignedBox K} {x : PhysicalState K J} {y : Step K J} {E : Finset ℕ}
    {S : Finset (Fin K)} {a : Draw P} {ρ : ℝ} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)}

def picked (y : Step K J) : Fin K → Fin (J+1) := fun i => (y.2 i).1

structure Swing (m : SignedBox K) (d : ℕ) (x : PhysicalState K J)
    (E : Finset ℕ) (a : Draw P) (ρ : ℝ) (S : Finset (Fin K)) (y : Step K J) : Prop where
  choice : y.2 ∈ choices m J d P x y.1
  prim : IsCoprime y.1.1.1 y.1.1.2
  hor : tau ρ y.1.1 ∈ Set.Icc (1/16) 16
  class_eq : reused y E = S
  hits : ∀ i ∈ S, Hit a (incoming y i) y.1.1

def Swings (m : SignedBox K) (d : ℕ) (x : PhysicalState K J)
    (E : Finset ℕ) (a : Draw P) (ρ : ℝ) (S : Finset (Fin K)) (W : Finset (Step K J)) :=
  ∀ y ∈ W, Swing m d x E a ρ S y

namespace Swing
variable (h : Swing m d x E a ρ S y)
include h

theorem active (i : S) : incoming y i ∈ E := by
  have hh : i.1 ∈ reused y E := h.class_eq.symm ▸ i.2
  exact (mem_filter.mp hh).2

theorem mem (i : Fin K) : incoming y i ∈ m.s i :=
  ((mem_choices.mp h.choice).2.1 i).2.2.2.1

theorem pad_band :
    d ≤ sharedKey x.2 (picked y) ∧ sharedKey x.2 (picked y) < 2*d :=
  (mem_choices.mp h.choice).2.2.2.2.2.1

theorem pad_support :
    (sharedKey x.2 (picked y):ℤ) ∣ crossV x.1 y.1.1 ∧
    (crossV x.1 y.1.1).natAbs ≤ sharedKey x.2 (picked y)*(8*m.B) :=
  (mem_choices.mp h.choice).2.2.2.2.2.2

theorem transversal (hd : distinctBands m) (i : Fin K) :
    ¬ incoming y i ∣ sharedKey x.2 (picked y) := by
  let e := decodeSlot (x,y.1,y.2)
  have he : e.Valid (fun i => ↑(m.s i)) := (mem_choices.mp h.choice).2.1
  have hi := m.hp i _ (h.mem i)
  intro hdiv
  change incoming y i ∣ ∏ j, ∏ l, e.kept j l at hdiv
  obtain ⟨j,_,hj⟩ := (hi.prime.dvd_finsetProd_iff _).mp hdiv
  obtain ⟨l,_,hl⟩ := (hi.prime.dvd_finsetProd_iff _).mp hj
  have hmem : e.kept j l ∈ m.s j := (he j).2.1 l
  have hy := ((Nat.dvd_prime (m.hp _ _ hmem)).mp hl).resolve_left hi.ne_one
  have hij := hd i j _ (h.mem i) (hy.symm ▸ hmem)
  subst j
  exact (he i).2.2.2.2.2.1 ⟨l,hy.symm⟩

end Swing

namespace Swings
variable (h : Swings m d x E a ρ S W)
include h

theorem pos_inj : Set.InjOn (fun y : Step K J => y.1.1) ↑(targets S W f c) := by
  intro y hy z hz he
  obtain ⟨hy,hfy,hcy⟩ := target_iff.mp hy
  obtain ⟨hz,hfz,hcz⟩ := target_iff.mp hz
  have hk := slot_eq (hfy.trans hfz.symm) (hcy.trans hcz.symm)
  have h₁ := (mem_choices.mp (h y hy).choice).2.2.1
  have h₂ := (mem_choices.mp (h z hz).choice).2.2.1
  change (decodeSlot (x,y.1,y.2)).dst = y.1.2 at h₁
  rw [hk] at h₁
  exact Prod.ext (Prod.ext he (h₁.symm.trans h₂)) hk

theorem fresh_mem (y : Step K J) (hy : y ∈ W) : fresh S y ∈ freshSpace S m.s :=
  Fintype.mem_piFinset.mpr fun i => (h y hy).mem i.1

theorem decomp (cost : Step K J → ℝ) :
    (∑ y ∈ W, cost y) =
      ∑ f ∈ freshSpace S m.s, ∑ c ∈ configs S W f, ∑ y ∈ targets S W f c, cost y := by
  rw [← sum_fiberwise_of_maps_to h.fresh_mem]
  apply sum_congr rfl
  intro f _
  exact (sum_fiberwise_of_maps_to (fun y (hy : y ∈ subrow S W f) =>
    (mem_image_of_mem (config S) hy : config S y ∈ configs S W f)) cost).symm

theorem active (hc : c ∈ configs S W f) (i : S) : c.2 i ∈ E := by
  obtain ⟨y,hy,_,rfl⟩ := config_iff.mp hc
  exact (h y hy).active i

theorem mem (hc : c ∈ configs S W f) (i : S) : c.2 i ∈ m.s i.1 := by
  obtain ⟨y,hy,_,rfl⟩ := config_iff.mp hc
  exact (h y hy).mem i.1

end Swings



end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 D6 TransitionMarkFibre L5Box
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.V2.PhaseBV
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J d P : ℕ}
variable {m : SignedBox K} {x : PhysicalState K J} {y : Step K J} {E : Finset ℕ}
    {S : Finset (Fin K)} {a : Draw P} {ρ : ℝ} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)}

structure Source (B : ℕ) (x : PhysicalState K J) (ρ : ℝ) : Prop where
  hB : 32 ≤ B
  prim : IsCoprime x.1.1 x.1.2
  lo : 1/16 ≤ tau ρ x.1
  good : ∀ l : Fin K → Fin (J+1), 0 < sharedKey x.2 l →
    V5.GoodSlope ((sharedKey x.2 l:ℝ)*(tau ρ (smallCompanion x.1)/tau ρ x.1)) B

theorem source_of_code {n N : ℕ} (m : MarkBox K)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (c : D5.Code n N K (J+1) P) (hr : ρ ∈ Set.Icc 0 1)
    (hτ : ∀ j ≤ n, tau ρ (vertex c j) ∈ Set.Icc (1/16) 16)
    (hm : v1CodeMask m μ Z Δ ε c (1/16) ρ = true)
    (hB : 32 ≤ m.B) (j : Fin (n+1)) (hj : IsCoprime (vertex c j).1 (vertex c j).2) :
    Source m.B (vertex c j,listAt c j) ρ :=
  ⟨hB,hj,(hτ _ (Nat.le_of_lt_succ j.isLt)).1,
    fun l hl => V5.code_v1_goodSlope m μ Z Δ ε c (by norm_num) hr
      (fun i hi => (hτ i hi).1) hm j l hl⟩

def frameSize := 12*(256:ℝ)^2

def modelCost (m : SignedBox K) (x : PhysicalState K J) (y : Step K J) :=
  let op := decodeSlot (x,y.1,y.2)
  ‖comparison m.B m.D (crossV x.1 y.1.1 / (op.sharedProd:ℤ)) op.oldProd op.newProd‖

namespace Swings
variable (h : Swings m d x E a ρ S W)
include h

theorem target_shape (hx : Source m.B x ρ) (hd : 0 < d)
    (hc : c ∈ configs S W f) :
    ∃ u v : Point, ∃ r s : ℝ,
      L5Kernel.det u v = (sharedKey x.2 c.1:ℤ) ∧ Shape m.B frameSize r s ∧
      ∀ y ∈ targets S W f c, Placed u v y.1.1 r s := by
  obtain ⟨z,hz,_,hz'⟩ := config_iff.mp hc
  have hpos : 0 < sharedKey x.2 c.1 := by
    rw [← hz']
    exact hd.trans_le (h z hz).pad_band.1
  have hz0 : 0 < tau ρ x.1 := lt_of_lt_of_le (by norm_num) hx.lo
  have hg := hx.good c.1 hpos
  let D : ℤ := sharedKey x.2 c.1
  have hgg : V5.GoodSlope ((D:ℝ)*(tau ρ (smallCompanion x.1)/tau ρ x.1)) m.B := by
    simpa only [D,Int.cast_natCast] using hg
  obtain ⟨u,v,r,s,he,hs,hn,_⟩ := V5.c4_physical_box
    (by exact_mod_cast hx.hB : (32:ℝ) ≤ m.B) (by norm_num : (1:ℝ)≤256)
    (show 0 < D from Int.natCast_pos.mpr hpos) (smallCompanion_spec hx.prim).1 hz0 hgg
  refine ⟨u,v,r,s,he,hs,?_⟩
  intro y hy
  obtain ⟨hy,_,hcy⟩ := target_iff.mp hy
  have hkey : picked y = c.1 := congrArg Prod.fst hcy
  have hsup := (h y hy).pad_support
  rw [hkey] at hsup
  refine hn _ hsup.1 ?_ ?_
  · have hb : (crossV x.1 y.1.1).natAbs ≤ sharedKey x.2 c.1*m.B*256 := by
      refine hsup.2.trans ?_
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    unfold D
    exact_mod_cast hb
  · have hyh := (h y hy).hor
    rw [abs_div,abs_of_pos hz0,abs_of_nonneg (by linarith [hyh.1] : 0 ≤ tau ρ y.1.1)]
    exact (div_le_iff₀ hz0).mpr (by linarith [hx.lo,hyh.2])

theorem fixed_line (hd : distinctBands m) (hx : Source m.B x ρ) (hd' : 0 < d)
    (hD : 0 ≤ m.D) (hc : c ∈ configs S W f) (i : S) :
    (∑ y ∈ targets S W f c, modelCost m x y) ≤ lineCost frameSize m.D m.B (c.2 i) := by
  obtain ⟨u,v,r,s,he,hs,hf⟩ := h.target_shape hx hd' hc
  have hp := m.hp i.1 _ (h.mem hc i)
  have hdet : (L5Kernel.det u v : ZMod (c.2 i)) ≠ 0 := by
    rw [he,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨y,hy,_,rfl⟩ := config_iff.mp hc
    exact_mod_cast (h y hy).transversal hd i
  have hprim (y) (hy : y ∈ targets S W f c) := (h y (target_iff.mp hy).1).prim
  have hhit (y) (hy : y ∈ targets S W f c) : Hit a (c.2 i) y.1.1 := by
    rw [← (target_iff.mp hy).2.2]
    exact (h y (target_iff.mp hy).1).hits i i.2
  have hpair (y) (hy : y ∈ targets S W f c) (z) (hz : z ∈ targets S W f c) :
      (L5Kernel.det y.1.1 z.1.1 : ZMod (c.2 i))=0 := by
    simpa only [V5.det,L5Kernel.det,mul_comm z.1.1.1 y.1.1.2] using
      hit_cross (hprim y hy) (hprim z hz) (hhit y hy) (hhit z hz)
  exact comparison_sum hs hp hdet (f:=fun y : Step K J => y.1.1) hf h.pos_inj hprim hpair hD
    (fun y => crossV x.1 y.1.1 / ((decodeSlot (x,y.1,y.2)).sharedProd:ℤ))
    (fun y => (decodeSlot (x,y.1,y.2)).oldProd) (fun y => (decodeSlot (x,y.1,y.2)).newProd)

theorem free_line (hx : Source m.B x ρ) (hd : 0 < d) (hD : 0 ≤ m.D)
    (hc : c ∈ configs S W f) :
    (∑ y ∈ targets S W f c, modelCost m x y) ≤ 4*(8*frameSize+1)*m.D^3 := by
  obtain ⟨u,v,r,s,_,hs,hf⟩ := h.target_shape hx hd hc
  exact unpinned_sum hs (f:=fun y : Step K J => y.1.1) hf h.pos_inj hD
    (fun y => crossV x.1 y.1.1 / ((decodeSlot (x,y.1,y.2)).sharedProd:ℤ))
    (fun y => (decodeSlot (x,y.1,y.2)).oldProd) (fun y => (decodeSlot (x,y.1,y.2)).newProd)

end Swings



end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 D6 TransitionMarkFibre L5Box
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.V2.PhaseBV
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J d P : ℕ}
variable {m : SignedBox K} {x : PhysicalState K J} {y : Step K J} {E : Finset ℕ}
    {S : Finset (Fin K)} {a : Draw P} {ρ : ℝ} {W : Finset (Step K J)}
    {f : FreshArray S} {c : Config S (J+1)}

def classPrice (V : Fin K → ℝ) (S : Finset (Fin K)) (R : ℕ) (L : ℝ) :=
  L * (∏ i ∈ S, (V i)⁻¹) * (R:ℝ)^S.card

def baseCost (D : ℝ) := 4*(8*frameSize+1)*D^3
def pinCost (B : ℕ) (D ε : ℝ) := baseCost D*(ε+(B:ℝ)^(-(1:ℝ)/10))

theorem baseCost_nn {D : ℝ} (hD : 0 ≤ D) : 0 ≤ baseCost D := by
  unfold baseCost frameSize
  positivity

namespace Swings
variable (h : Swings m d x E a ρ S W)
include h

set_option maxHeartbeats 1000000 in
theorem class_price (hv : ∀ i, 1/4 ≤ bandV m.s i)
    (cost : Step K J → ℝ) (hcost : ∀ y ∈ W, cost y ≤ modelCost m x y * rowFactor (bandV m.s) S y)
    {L : ℝ} (hl : 0 ≤ L) (ht : ∀ f ∈ freshSpace S m.s, ∀ c ∈ configs S W f,
      (∑ y ∈ targets S W f c, modelCost m x y) ≤ L) :
    (∑ y ∈ W, cost y) ≤ classPrice (bandV m.s) S E.card L := by
  let M := (J+1)^K
  let V := bandV m.s
  let B := ∏ i ∈ S, (V i)⁻¹
  have hM : 0 < (M:ℝ) := by unfold M; positivity
  have hp (i) : 0 < V i := lt_of_lt_of_le (by norm_num) (hv i)
  have hB : 0 ≤ B := prod_nonneg fun i _ => inv_nonneg.mpr (hp i).le
  have hn : ∑ f ∈ freshSpace S m.s, freshWeight S V f = 1 := by
    apply fresh_mass_normalized S m.s (fun i p => ((p:ℝ)*V i)⁻¹)
    intro i
    simpa only [bandMu,V,mul_inv] using bandMu_one hv i
  rw [h.decomp cost]
  calc
    _ ≤ ∑ f ∈ freshSpace S m.s, classPrice V S E.card L * freshWeight S V f := by
      apply sum_le_sum
      intro f hf
      let F := freshWeight S V f
      have hF : 0 ≤ F := prod_nonneg fun i _ => inv_nonneg.mpr
        (mul_nonneg (Nat.cast_nonneg _) (hp i.1).le)
      have hc : (configs S W f).card ≤ M*E.card^S.card := by
        simpa only [Fintype.card_fin] using config_card_le S E (J+1) (configs S W f)
          (fun _ hc i => h.active hc i)
      calc
        _ ≤ ∑ _c ∈ configs S W f, L * (B/M * F) := by
          apply sum_le_sum
          intro c hc'
          calc
            _ ≤ ∑ y ∈ targets S W f c, modelCost m x y * (B/M * F) := by
              apply sum_le_sum
              intro y hy
              obtain ⟨hy',h₁,h₂⟩ := target_iff.mp hy
              refine (hcost y hy').trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              have hh := v1_factor_le_fresh_mass S V hp f c.2 M (by unfold M; positivity)
                (fun i => m.positive i.1 _ (Fintype.mem_piFinset.mp hf i))
              rw [← h₁,← h₂,labels_eq] at hh
              unfold F
              rw [← h₁]
              exact hh
            _ ≤ _ := by
              rw [← sum_mul]
              exact mul_le_mul_of_nonneg_right (ht f hf c hc') (by positivity)
        _ ≤ (M*E.card^S.card:ℕ) * (L * (B/M * F)) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
        _ = _ := by
          push_cast
          change _ = L * B * (E.card:ℝ)^S.card * F
          field_simp
    _ = _ := by rw [← mul_sum,hn,mul_one]

theorem pinned_price (hd : distinctBands m) (hx : Source m.B x ρ) (hd' : 0 < d)
    (hD : 0 ≤ m.D) (hv : ∀ i, 1/4 ≤ bandV m.s i) (hne : S.Nonempty)
    {ε : ℝ} (he : 0 ≤ ε) (hp : ∀ i p, p ∈ m.s i → 1/(p:ℝ) ≤ ε)
    (cost : Step K J → ℝ) (hcost : ∀ y ∈ W, cost y ≤ modelCost m x y * rowFactor (bandV m.s) S y) :
    (∑ y ∈ W, cost y) ≤ classPrice (bandV m.s) S E.card (pinCost m.B m.D ε) := by
  refine h.class_price hv cost hcost (mul_nonneg (baseCost_nn hD) (by positivity)) ?_
  intro f hf c hc
  let i : S := ⟨hne.choose,hne.choose_spec⟩
  refine (h.fixed_line hd hx hd' hD hc i).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left (hp _ _ (h.mem hc i)) _) (baseCost_nn hD)

theorem plain_price (hx : Source m.B x ρ) (hd' : 0 < d)
    (hD : 0 ≤ m.D) (hv : ∀ i, 1/4 ≤ bandV m.s i)
    (cost : Step K J → ℝ) (hcost : ∀ y ∈ W, cost y ≤ modelCost m x y * rowFactor (bandV m.s) S y) :
    (∑ y ∈ W, cost y) ≤ classPrice (bandV m.s) S E.card (baseCost m.D) :=
  h.class_price hv cost hcost (baseCost_nn hD) (fun _ _ _ hc => h.free_line hx hd' hD hc)

end Swings


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box SmoothPred.V4 SmoothPred.V4.Actual
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

open SmoothPred.V4.Register
variable {x y : PhysicalState K J} {k : PhysicalChoice K J}
    {E F F' : Finset (PrimeTag P)} {a b b' : Draw P}

theorem released_fixed (hk : k ∈ choices m J d P x y)
    (p : PrimeTag P) (hx : p ∈ stateTags x P) (hy : p ∉ stateTags y P) :
    ∃ i, x.2 i (k i).1 = tagValue p := by
  obtain ⟨i,j,he⟩ := (mem_filter.mp hx).2
  have hL := choices_update m J d P x y k hk i
  by_cases h : j = (k i).1
  · exact ⟨i,h ▸ he⟩
  · have hh := congrFun hL j
    rw [Function.update_apply,ite_eq_right h] at hh
    exact (hy (mem_filter.mpr ⟨mem_univ _,i,j,hh.trans he⟩)).elim

theorem sparse_unique (hk : k ∈ choices m J d P x y)
    (hF : Disjoint (stateTags y P) F) (hF' : Disjoint (stateTags y P) F')
    (hm : middle x y E F a b ≠ 0) (hm' : middle x y E F' a b' ≠ 0)
    (hl : leaving x k F = leaving x k F') : F = F' ∧ b = b' := by
  have hEq : F = F' := by
    ext p
    by_cases hy : p ∈ stateTags y P
    · simp [disjoint_left.mp hF hy,disjoint_left.mp hF' hy]
    by_cases hx : p ∈ stateTags x P
    · obtain ⟨i,hi⟩ := released_fixed hk p hx hy
      have hh : i ∈ leaving x k F ↔ i ∈ leaving x k F' := by rw [hl]
      simpa only [leaving,mem_filter,mem_univ,true_and,hi,free_tag_iff] using hh
    · exact (kept_mask p hx hy hm).symm.trans (kept_mask p hx hy hm')
  subst F'
  exact ⟨rfl,(middleDraw_unique _ _ _ _ _ _ hm).trans (middleDraw_unique _ _ _ _ _ _ hm').symm⟩

theorem incoming_tag (hk : k ∈ choices m J d P x y) (i : Fin K) (p : PrimeTag P)
    (he : (k i).2 = tagValue p) : p ∈ stateTags y P := by
  have hL := choices_update m J d P x y k hk i
  have hh := congrFun hL (k i).1
  rw [Function.update_self] at hh
  exact mem_filter.mpr ⟨mem_univ _,i,(k i).1,hh.trans he⟩

theorem sparse_hit (hk : k ∈ choices m J d P x y)
    (hE : Disjoint (stateTags x P) E)
    (hm : middle x y E F a b ≠ 0)
    (i : Fin K) (hi : i ∈ reused (y,k) (E.image tagValue)) :
    Hit a (incoming (y,k) i) y.1 := by
  obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hi).2
  have hy := incoming_tag hk i p he.symm
  have hx : p ∉ stateTags x P := fun h => disjoint_left.mp hE h hp
  unfold middle tensorMatrix at hm
  have hh := prod_ne_zero_iff.mp hm p (mem_univ _)
  simp only [actualMode,hx,hy,hp,ite_true,ite_false,frameMiddle,fixedCoordinate] at hh
  refine ⟨p,he,?_⟩
  by_contra h
  simp [h] at hh


def newTag (hk : k ∈ choices m J d P x y) (i : Fin K) : PrimeTag P :=
  tagOf (k i).2 ((mem_choices.mp hk).1 i).2
    (m.hp i _ ((mem_choices.mp hk).2.1 i).2.2.2.1)

theorem newTag_inj (hd : distinctBands m) (hk : k ∈ choices m J d P x y) :
    Function.Injective (newTag hk) := by
  intro i j he
  have hb : ∀ i, tagValue (newTag hk i) ∈ m.s i :=
    fun i => ((mem_choices.mp hk).2.1 i).2.2.2.1
  exact hd _ _ _ (hb i) (he.symm ▸ hb j)

theorem newTag_unused (hd : distinctBands m) (hk : k ∈ choices m J d P x y) (i : Fin K) :
    newTag hk i ∉ stateTags x P := by
  intro h
  obtain ⟨j,l,he⟩ := (mem_filter.mp h).2
  let op := decodeSlot (x,y,k)
  have hh : op.Valid (fun i => ↑(m.s i)) := (mem_choices.mp hk).2.1
  have hv := (op.valid_iff_src (fun i => ↑(m.s i))).mp hh
  have hs : op.src = x.2 := decoded_src _ _ _
  rw [hs] at hv
  have heq : j = i := hd _ _ _ ((hv j).2.1 l)
    (he.symm ▸ (show tagValue (newTag hk i) ∈ m.s i from (hv i).2.2.1))
  subst j
  exact (hv i).2.2.2 ⟨l,he⟩

theorem fresh_exact (hd : distinctBands m) (hk : k ∈ choices m J d P x y)
    (hm : middle x y E F a b ≠ 0) :
    ((stateTags y P ∪ F) \ (stateTags x P ∪ E)) =
      (univ \ reused (y,k) (E.image tagValue)).image (newTag hk) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hp
    have hx' : p ∉ stateTags x P := fun he => hx (mem_union_left _ he)
    have he : p ∉ E := fun h => hx (mem_union_right _ h)
    have hy' : p ∈ stateTags y P := by
      by_contra hu
      exact he ((kept_mask p hx' hu hm).mpr ((mem_union.mp hy).resolve_left hu))
    obtain ⟨i,j,hj⟩ := (mem_filter.mp hy').2
    have hL := congrFun (choices_update m J d P x y k hk i) j
    rw [Function.update_apply] at hL
    by_cases hh : j = (k i).1
    · rw [ite_eq_left hh] at hL
      have hq : tagValue (newTag hk i) = tagValue p := hL.symm.trans hj
      refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,tagValue_inj hq⟩
      intro hr
      exact he ((free_tag_iff p).mp (hq ▸
        (show tagValue (newTag hk i) ∈ E.image tagValue from (mem_filter.mp hr).2)))
    · rw [ite_eq_right hh] at hL
      exact (hx' (mem_filter.mpr ⟨mem_univ _,i,j,hL.symm.trans hj⟩)).elim
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine mem_sdiff.mpr ⟨mem_union_left _ (incoming_tag hk i _ rfl),?_⟩
    intro h
    have hr := (mem_union.mp h).resolve_left (newTag_unused hd hk i)
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,mem_image_of_mem tagValue hr⟩)

theorem fresh_product (hd : distinctBands m) (hk : k ∈ choices m J d P x y)
    (hm : middle x y E F a b ≠ 0) :
    (∏ p ∈ ((stateTags y P ∪ F) \ (stateTags x P ∪ E)), (tagSize p:ℝ)⁻¹) =
      ∏ i ∈ univ \ reused (y,k) (E.image tagValue), ((incoming (y,k) i:ℝ)+1)⁻¹ := by
  rw [fresh_exact hd hk hm,prod_image (newTag_inj hd hk).injOn]
  apply prod_congr rfl
  intro i _
  simp only [tagSize,Nat.cast_succ]
  rfl


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box SmoothPred.V4 SmoothPred.V4.Actual
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

structure CFrame (m : SignedBox K) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (s : ℝ) : Prop where
  inj : Function.Injective (fun b => (pos b,mask b))
  held : ∀ b, Disjoint (stateTags (pos b) P) (mask b)
  source : ∀ b, Source m.B (pos b) s
  upper : ∀ b, tau s (pos b).1 ≤ 16
  disj : distinctBands m
  harmonic : ∀ i, 1/4 ≤ bandV m.s i
  hD : 0 ≤ m.D

def frameRow (m : SignedBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (x : Draw P × B)
    (S I : Finset (Fin K)) (W : Finset (Edge B K J P)) : Prop :=
  ∀ u ∈ W, u.2 ∈ choices m J d P (pos x.2) (pos u.1.2) ∧
    amp pos mask x u.1 ≠ 0 ∧ kind pos mask x u = (S,I)

variable {W : Finset (Edge B K J P)}
namespace CFrame
variable (h : CFrame m pos mask s) (hs : frameRow m d pos mask x S I W)
include h hs
theorem forget_inj : Set.InjOn (forget (P:=P) pos) (↑W : Set (Edge B K J P)) := by
  rintro ⟨⟨b,y⟩,k⟩ hu ⟨⟨b',y'⟩,k'⟩ hv he
  obtain ⟨hk,hm,hc⟩ := hs _ hu
  obtain ⟨_,hm',hc'⟩ := hs _ hv
  change (pos y,k) = (pos y',k') at he
  obtain ⟨hp,rfl⟩ := Prod.mk.inj he
  have hl : leaving (pos x.2) k (mask y) = leaving (pos x.2) k (mask y') :=
    congrArg Prod.snd (hc.trans hc'.symm)
  change middle _ (pos y') _ (mask y') _ b' ≠ 0 at hm'
  have hh := h.held y'
  rw [← hp] at hm' hh
  obtain ⟨hf,hb⟩ := sparse_unique hk (h.held y) hh hm hm' hl
  have hy : y = y' := h.inj (Prod.ext hp hf)
  exact Prod.ext (Prod.ext hb hy) rfl

theorem swings :
    Swings m d (pos x.2) ((mask x.2).image tagValue) x.1 s S (W.image (forget pos)) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨hk,hm,hc⟩ := hs v hv
  have hh : reused (forget pos v) ((mask x.2).image tagValue) = S := congrArg Prod.fst hc
  refine ⟨hk,(h.source _).prim,⟨(h.source _).lo,h.upper _⟩,hh,?_⟩
  intro i hi
  exact sparse_hit hk (h.held _) hm i (hh.symm ▸ hi)

theorem sum_le (cost : Edge B K J P → ℝ) (c : ℝ)
    (hc : ∀ u ∈ W, cost u ≤ c*(modelCost m (pos x.2) (forget pos u)*rowFactor V S (forget pos u))) :
    ∑ u ∈ W, cost u ≤ c * ∑ u ∈ W.image (forget pos), modelCost m (pos x.2) u * rowFactor V S u := by
  rw [sum_image (h.forget_inj hs),mul_sum]
  exact sum_le_sum hc
end CFrame


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 D6 TransitionMarkFibre L5Box
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.V2.PhaseBV
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s : ℝ} {ε : ℝ} {R : ℕ}

def commonFactor (m : SignedBox K) (d : ℕ) (x y : PhysicalState K J) (k : PhysicalChoice K J) : ℂ :=
  let e := decodeSlot (x,y,k)
  ((slotPrefactor (bandV m.s) ((d:ℝ)/e.sharedProd) J : ℝ) : ℂ) *
    (tent ((e.oldProd:ℝ)/m.B) : ℂ) * (tent ((e.newProd:ℝ)/m.B) : ℂ)

def compWeight (m : SignedBox K) (d : ℕ) : Weight K J := fun x y k =>
  let e := decodeSlot (x,y,k)
  commonFactor m d x y k * comparison m.B m.D
    (crossV x.1 y.1 / (e.sharedProd:ℤ)) e.oldProd e.newProd

def exactWeight (m : SignedBox K) (d : ℕ) : Weight K J := fun x y k =>
  let e := decodeSlot (x,y,k)
  commonFactor m d x y k * (if crossV x.1 y.1 / (e.sharedProd:ℤ) =
    (e.oldProd:ℤ)-e.newProd then 1 else 0)

theorem actual_split (m : SignedBox K) (d : ℕ) (x y : PhysicalState K J) (k : PhysicalChoice K J) :
    edgeFactor (bandV m.s) m.B m.D d (x,y,k) = exactWeight m d x y k - compWeight m d x y k := by
  unfold exactWeight compWeight
  dsimp only
  rw [← mul_sub,← signed_split]
  rfl

theorem common_bound (hv : ∀ i, 1/4 ≤ bandV m.s i) (hd : 0 < d)
    {x y : PhysicalState K J} {k : PhysicalChoice K J}
    (hk : k ∈ choices m J d P x y) : ‖commonFactor m d x y k‖ ≤ entryScale (bandV m.s) J := by
  let op := decodeSlot (x,y,k)
  let D := op.sharedProd
  let V := bandV m.s
  have hD : d ≤ D := (mem_choices.mp hk).2.2.2.2.2.1.1
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hd.trans_le hD
  have hr : (d:ℝ)/D ≤ 1 := (div_le_one hD').mpr (Nat.cast_le.mpr hD)
  have hs : slotPrefactor V ((d:ℝ)/D) J = entryScale V J * ((d:ℝ)/D) := by
    unfold slotPrefactor entryScale
    rw [Fintype.card_fin,Nat.cast_pow,div_eq_mul_inv (∏ i, (V i)⁻¹),mul_comm _ (∏ i, (V i)⁻¹)]
  have hp := entryScale_nn (V:=V) (fun i => lt_of_lt_of_le (by norm_num) (hv i)) J
  have hsp : 0 ≤ slotPrefactor V ((d:ℝ)/D) J := hs.symm ▸ mul_nonneg hp (by positivity)
  simp only [commonFactor,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change |slotPrefactor V ((d:ℝ)/D) J| * |tent ((op.oldProd:ℝ)/m.B)| * |tent ((op.newProd:ℝ)/m.B)| ≤ _
  have ht (n : ℕ) : |tent ((n:ℝ)/m.B)| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := tent_bounds (show 0 ≤ (n:ℝ)/m.B by positivity)
    rwa [abs_of_nonneg h₁]
  rw [abs_of_nonneg hsp,hs]
  exact (mul_le_of_le_one_right (by positivity) (ht _)).trans
    ((mul_le_of_le_one_right (by positivity) (ht _)).trans (mul_le_of_le_one_right hp hr))

def CompBound (m : SignedBox K) (d P : ℕ) (c : Weight K J) :=
  ∀ x y, ∀ k ∈ choices m J d P x y,
    ‖c x y k‖ ≤ modelCost m x (y,k) * entryScale (bandV m.s) J

theorem comp_bound (hv : ∀ i, 1/4 ≤ bandV m.s i) (hd : 0 < d) (P J : ℕ) :
    CompBound m d P (compWeight (J:=J) m d) := by
  intro x y k hk
  rw [compWeight,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (common_bound hv hd hk) (norm_nonneg _)

structure CWindow (m : SignedBox K) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (s : ℝ) (R : ℕ) (ε : ℝ) : Prop extends CFrame m pos mask s where
  labels_le : ∀ i p, p ∈ m.s i → p ≤ P
  atom : ∀ i p, p ∈ m.s i → 1/(p:ℝ) ≤ ε
  rank : ∀ b, (mask b).card ≤ R
  nonneg : 0 ≤ ε

def compBudget (m : SignedBox K) (R : ℕ) (ε : ℝ) (S : Finset (Fin K)) :=
  classPrice (bandV m.s) S R (if S=∅ then baseCost m.D else pinCost m.B m.D ε)

namespace CWindow
variable (h : CWindow m pos mask s R ε)
include h

theorem step_cost {u : Edge B K J P} (hk : u.2 ∈ choices m J d P (pos x.2) (pos u.1.2))
    (hn : amp pos mask x u.1 ≠ 0) (hs : kind pos mask x u = (S,I))
    {c : ℂ} (hc : ‖c‖ ≤ modelCost m (pos x.2) (forget pos u)*entryScale (bandV m.s) J) :
    ‖c*amp pos mask x u.1‖ * wt pos mask u.1 ≤ wt pos mask x *
      (modelCost m (pos x.2) (forget pos u)*rowFactor (bandV m.s) S (forget pos u)) := by
  have hh := middle_weighted_row_exact (pos x.2) (pos u.1.2) (mask x.2) (mask u.1.2) x.1 u.1.1
  rw [fresh_product h.disj hk hn] at hh
  have hs' : reused (pos u.1.2,u.2) ((mask x.2).image tagValue) = S := congrArg Prod.fst hs
  rw [hs'] at hh
  rw [norm_mul,mul_assoc]
  have hn' : 0 ≤ modelCost m (pos x.2) (forget pos u) := norm_nonneg _
  have hv : ∀ i, 0 < bandV m.s i := fun i => lt_of_lt_of_le (by norm_num) (h.harmonic i)
  apply (mul_le_mul hc hh (mul_nonneg (norm_nonneg _) (frameWeight_pos _ _).le)
    (mul_nonneg hn' (entryScale_nn hv J))).trans
  unfold wt rowFactor entryScale forget
  exact le_of_eq (by ring)

theorem estimate {W : Finset (Edge B K J P)} (hd : 0 < d) (hs : frameRow m d pos mask x S I W)
    (cost : Edge B K J P → ℝ)
    (hc : ∀ u ∈ W, cost u ≤ wt pos mask x *
      (modelCost m (pos x.2) (forget pos u)*rowFactor (bandV m.s) S (forget pos u))) :
    ∑ u ∈ W, cost u ≤ compBudget m R ε S * wt pos mask x := by
  rw [mul_comm]
  refine (h.sum_le hs cost _ hc).trans (mul_le_mul_of_nonneg_left ?_ (frameWeight_pos _ _).le)
  let U := (mask x.2).image tagValue
  have hr : U.card ≤ R := card_image_le.trans (h.rank x.2)
  have hmon (L : ℝ) (hl : 0 ≤ L) :
      classPrice (bandV m.s) S U.card L ≤ classPrice (bandV m.s) S R L :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hr) _)
      (mul_nonneg hl (prod_nonneg fun i _ => inv_nonneg.mpr
        (le_trans (by norm_num) (h.harmonic i))))
  unfold compBudget
  split
  · exact ((h.swings hs).plain_price (h.source _) hd h.hD h.harmonic _ (fun _ _ => le_rfl)).trans
      (hmon _ (baseCost_nn h.hD))
  · rename_i hne
    have hn := h.nonneg
    exact ((h.swings hs).pinned_price h.disj (h.source _) hd h.hD h.harmonic
      (nonempty_iff_ne_empty.mpr hne) hn h.atom _ (fun _ _ => le_rfl)).trans
      (hmon _ (mul_nonneg (baseCost_nn h.hD) (by positivity)))

end CWindow




end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box SmoothPred.V4 SmoothPred.V4.Actual
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

variable {R : ℕ} {δ : ℝ}
def cSlots (m : SignedBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (S I : Finset (Fin K)) (x y : Draw P × B) :=
  (choices m J d P (pos x.2) (pos y.2)).filter fun k =>
    amp pos mask x y ≠ 0 ∧ kind pos mask x (y,k) = (S,I)

def cMatrix (m : SignedBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (c : Weight K J) (S I : Finset (Fin K)) :
    Matrix (Draw P × B) (Draw P × B) ℂ := fun x y =>
  ∑ k ∈ cSlots m d pos mask S I x y, c (pos x.2) (pos y.2) k * amp pos mask x y

def cRows (m : SignedBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (S I : Finset (Fin K))
    (x : Draw P × B) (T : Finset (Draw P × B)) :=
  T.biUnion fun y => ({y} ×ˢ cSlots m d pos mask S I x y)

theorem cRows_iff {u : Edge B K J P} {T : Finset (Draw P × B)} :
    u ∈ cRows m d pos mask S I x T ↔
    u.1 ∈ T ∧ u.2 ∈ cSlots m d pos mask S I x u.1 := by
  simp only [cRows,mem_biUnion,mem_product,mem_singleton]
  constructor
  · rintro ⟨y,hy,he,hk⟩
    rw [he]
    exact ⟨hy,hk⟩
  · exact fun ⟨h1,h2⟩ => ⟨u.1,h1,rfl,h2⟩

theorem cRows_sum (T : Finset (Draw P × B)) (f : Edge B K J P → ℝ) :
    (∑ u ∈ cRows m d pos mask S I x T, f u) =
    ∑ y ∈ T, ∑ k ∈ cSlots m d pos mask S I x y, f (y,k) := by
  unfold cRows
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro y _
    rw [sum_product,sum_singleton]
  · intro y _ z _ he
    exact disjoint_left.mpr fun u hu hv => he
      ((mem_singleton.mp (mem_product.mp hu).1).symm.trans (mem_singleton.mp (mem_product.mp hv).1))

theorem CWindow.slice_row (h : CWindow m pos mask s R δ)
    (hd : 0 < d) {c : Weight K J} (hc : CompBound m d P c) (S I : Finset (Fin K)) (x : Draw P × B)
    (T : Finset (Draw P × B)) :
    ∑ y ∈ T, ‖cMatrix m d pos mask c S I x y‖ * wt pos mask y ≤
      compBudget m R δ S * wt pos mask x := by
  let f : Edge B K J P → ℝ := fun u =>
    ‖c (pos x.2) (pos u.1.2) u.2 * amp pos mask x u.1‖ * wt pos mask u.1
  have hs : frameRow m d pos mask x S I (cRows m d pos mask S I x T) :=
    fun _ hu => mem_filter.mp (cRows_iff.mp hu).2
  have hh := h.estimate hd hs f (fun u hu => h.step_cost (hs _ hu).1
    (hs _ hu).2.1 (hs _ hu).2.2 (hc _ _ _ (hs _ hu).1))
  rw [cRows_sum] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro y _
  unfold f
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (frameWeight_pos _ _).le


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box SmoothPred.V4 SmoothPred.V4.Actual
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

open scoped Matrix
variable {R : ℕ} {δ : ℝ} {y : Draw P × B} {k : PhysicalChoice K J}

theorem flip_choices (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    {u v : PhysicalState K J} (hk : k ∈ choices m J d P u v) :
    back u k ∈ choices m J d P v u ∧ back v (back u k) = k ∧
    decodeSlot (v,u,back u k) = (decodeSlot (u,v,k)).reverse := by
  obtain ⟨_,hh⟩ := mem_choices.mp hk
  let e := decodeSlot (u,v,k)
  have hs : e.src = u.2 := decoded_src u v k
  have ht : e.dst = v.2 := hh.2.1
  have he : e.Valid (fun i => ↑(m.s i)) := hh.1
  have hr : decodeSlot (v,u,back u k) = e.reverse := by
    change SlotOp.ofSrc e.pick v.2 e.old = e.reverse
    rw [← ht]
    exact SlotOp.srcEquiv.left_inv e.reverse
  refine ⟨?_,?_,hr⟩
  · apply mem_choices.mpr
    refine ⟨fun i => ⟨m.positive i _ (he i).2.2.1,hp i _ (he i).2.2.1⟩,?_⟩
    unfold legal
    dsimp only
    rw [hr]
    refine ⟨(SlotOp.valid_reverse_iff e _).mpr he,hs,hh.2.2.2.1,
      hh.2.2.1,hh.2.2.2.2.1,?_⟩
    rw [SlotOp.sharedProd_reverse,show crossV v.1 u.1 = -crossV u.1 v.1 by unfold crossV; ring,
      Int.natAbs_neg, dvd_neg]
    exact hh.2.2.2.2.2
  · funext i
    refine Prod.ext rfl ?_
    change v.2 i (e.pick i) = e.new i
    rw [← ht]
    simp only [SlotOp.dst,Fin.insertNth_apply_same]

theorem comparison_flip (W D : ℝ) (t b a : ℤ) :
    comparison W D (-t) a b = conj (comparison W D t b a) := by
  rw [comparison,comparison,Int.cast_neg,neg_div,plateau_even,L5Kernel.arc_flip,
      map_mul,Complex.conj_ofReal]

theorem modelCost_flip (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    {u v : PhysicalState K J} (hk : k ∈ choices m J d P u v) :
    modelCost m v (u,back u k) = modelCost m u (v,k) := by
  have hd : ((decodeSlot (u,v,k)).sharedProd:ℤ) ∣ crossV u.1 v.1 :=
    (mem_choices.mp hk).2.2.2.2.2.2.1
  unfold modelCost
  dsimp only
  rw [(flip_choices hp hk).2.2,SlotOp.sharedProd_reverse,SlotOp.oldProd_reverse,
    SlotOp.newProd_reverse,show crossV v.1 u.1 = -crossV u.1 v.1 by unfold crossV; ring,
    Int.neg_ediv_of_dvd hd,comparison_flip,RCLike.norm_conj]

theorem CompBound.rev_bound {c : Weight K J} (hc : CompBound m d P c)
    (hp : ∀ i p, p ∈ m.s i → p ≤ P) : CompBound m d P (rev c) := by
  intro x y k hk
  rw [rev,norm_star,← modelCost_flip hp hk]
  exact hc _ _ _ (flip_choices hp hk).1

theorem cKind_flip (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    (hk : k ∈ choices m J d P (pos x.2) (pos y.2)) :
    kind pos mask y (x,back (pos x.2) k) =
      (kind pos mask x (y,k)).swap := by
  have he := (flip_choices hp hk).2.1
  apply Prod.ext
  · rfl
  · change leaving (pos y.2) (back (pos x.2) k) (mask x.2) =
      reused (pos y.2,k) ((mask x.2).image tagValue)
    unfold leaving reused incoming
    apply filter_congr
    intro i _
    have hi := congrArg Prod.snd (congrFun he i)
    change (pos y.2).2 i (back (pos x.2) k i).1 = (k i).2 at hi
    simp only [hi]

theorem cSlots_flip (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    (hk : k ∈ cSlots m d pos mask S I x y) :
    back (pos x.2) k ∈ cSlots m d pos mask I S y x ∧
      back (pos y.2) (back (pos x.2) k) = k := by
  obtain ⟨hh,hn,hk⟩ := mem_filter.mp hk
  obtain ⟨h1,h2,_⟩ := flip_choices hp hh
  exact ⟨mem_filter.mpr ⟨h1,by rw [← amp_star]; exact star_ne_zero.mpr hn,
    by rw [cKind_flip hp hh,hk];rfl⟩,h2⟩

theorem cMatrix_star (hp : ∀ i p, p ∈ m.s i → p ≤ P) (c : Weight K J) :
    star (cMatrix m d pos mask c S I x y) = cMatrix m d pos mask (rev c) I S y x := by
  unfold cMatrix
  rw [star_sum]
  refine sum_bij' (fun k _ => back (pos x.2) k) (fun k _ => back (pos y.2) k)
    (fun _ hk => (cSlots_flip hp hk).1) (fun _ hk => (cSlots_flip hp hk).1)
    (fun _ hk => (cSlots_flip hp hk).2) (fun _ hk => (cSlots_flip hp hk).2) ?_
  intro k hk
  rw [star_mul',amp_star,rev,(cSlots_flip hp hk).2]

theorem CWindow.slice_col (h : CWindow m pos mask s R δ)
    (hd : 0 < d) {c : Weight K J} (hc : CompBound m d P c) (S I : Finset (Fin K)) (y : Draw P × B)
    (T : Finset (Draw P × B)) :
    ∑ x ∈ T, ‖cMatrix m d pos mask c S I x y‖ * wt pos mask x ≤
      compBudget m R δ I * wt pos mask y := by
  refine le_trans (le_of_eq ?_) (h.slice_row hd (hc.rev_bound h.labels_le) I S y T)
  apply sum_congr rfl
  intro x _
  rw [← cMatrix_star h.labels_le,norm_star]


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box SmoothPred.V4 SmoothPred.V4.Actual
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

variable {R : ℕ} {δ : ℝ}
open scoped Matrix Matrix.Norms.L2Operator
variable [Fintype B]

theorem budget_nn' (hv : ∀ i, 1/4 ≤ bandV m.s i) (hD : 0 ≤ m.D) (hδ : 0 ≤ δ)
    (R : ℕ) (S : Finset (Fin K)) :
    0 ≤ compBudget m R δ S := by
  unfold compBudget classPrice pinCost
  have h₀ := baseCost_nn hD
  have h₁ : 0 ≤ ∏ i ∈ S, (bandV m.s i)⁻¹ :=
    prod_nonneg fun i _ => inv_nonneg.mpr (le_trans (by norm_num) (hv i))
  split <;> positivity

theorem CWindow.slice_op (h : CWindow m pos mask s R δ) (hd : 0 < d)
    {c : Weight K J} (hc : CompBound m d P c) (S I : Finset (Fin K)) :
    ‖cMatrix m d pos mask c S I‖ ≤ Real.sqrt (compBudget m R δ S * compBudget m R δ I) := by
  apply matrix_schur _ (wt pos mask) (fun i => frameWeight_pos _ _)
    _ _ (budget_nn' h.harmonic h.hD h.nonneg R S) (budget_nn' h.harmonic h.hD h.nonneg R I)
  · exact fun i => h.slice_row hd hc S I i univ
  · exact fun i => h.slice_col hd hc S I i univ

def cKernel (m : SignedBox K) (d P : ℕ) (pos : B → PhysicalState K J)
    (c : Weight K J) (x y : B) : ℂ :=
  ∑ k ∈ choices m J d P (pos x) (pos y), c (pos x) (pos y) k

omit [Fintype B] in
theorem c_compressed_sum (m : SignedBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (c : Weight K J) :
    compressed pos mask (cKernel m d P pos c) =
    ∑ u : Kinds K, cMatrix m d pos mask c u.1 u.2 := by
  ext x y
  rw [Matrix.sum_apply]
  change (∑ k ∈ choices m J d P (pos x.2) (pos y.2), c _ _ k) * amp pos mask x y = _
  rw [sum_mul]
  have h₀ : ∀ k ∈ choices m J d P (pos x.2) (pos y.2),
      kind pos mask x (y,k) ∈ (univ : Finset (Kinds K)) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to h₀]
  apply sum_congr rfl
  rintro ⟨S,I⟩ _
  unfold cMatrix cSlots
  by_cases hn : amp pos mask x y = 0
  · simp [hn]
  · apply sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [mem_filter,ne_eq,hn,not_false_eq_true,true_and]

omit [Fintype B] in
theorem c_compressed_split (m : SignedBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (c : Weight K J) :
    compressed pos mask (cKernel m d P pos c) =
    cMatrix m d pos mask c ∅ ∅ + ∑ u ∈ changes K, cMatrix m d pos mask c u.1 u.2 := by
  rw [c_compressed_sum]
  exact (add_sum_erase _ _ (mem_univ (∅,∅))).symm


def priceCap (K R : ℕ) (D : ℝ) := baseCost D * 4^K * ((R:ℝ)+1)^K
def attenuation (B : ℕ) (δ : ℝ) := δ+(B:ℝ)^(-(1:ℝ)/10)

theorem priceCap_nn (K R : ℕ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ priceCap K R D := by
  have := baseCost_nn hD
  unfold priceCap
  positivity

theorem class_price_le (S : Finset (Fin K)) (hv : ∀ i, 1/4 ≤ bandV m.s i)
    (R : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    classPrice (bandV m.s) S R L ≤ L * 4^K * ((R:ℝ)+1)^K := by
  have hK : S.card ≤ K := by simpa using card_le_univ S
  have h₁ : (∏ i ∈ S, (bandV m.s i)⁻¹) ≤ 4^K := by
    calc
      _ ≤ ∏ _i ∈ S, (4:ℝ) :=
        prod_le_prod₀ (fun i _ => inv_nonneg.mpr (le_trans (by norm_num) (hv i)))
          (fun i _ => (inv_anti₀ (by norm_num) (hv i)).trans_eq (by norm_num))
      _ ≤ _ := by rw [prod_const];exact pow_le_pow_right₀ (by norm_num) hK
  have h₂ : (R:ℝ)^S.card ≤ ((R:ℝ)+1)^K :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) R)]) hK)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hL) h₂ (by positivity) (by positivity)

theorem comp_budget_pair {u : Kinds K} (hu : u ∈ changes K)
    (hv : ∀ i, 1/4 ≤ bandV m.s i) (hD : 0 ≤ m.D) (hδ : 0 ≤ δ)
    (ha : attenuation m.B δ ≤ 1) (R : ℕ) :
    Real.sqrt (compBudget m R δ u.1 * compBudget m R δ u.2) ≤
      priceCap K R m.D * Real.sqrt (attenuation m.B δ) := by
  have hcap := priceCap_nn K R hD
  have hl := baseCost_nn hD
  have hp (S : Finset (Fin K)) (hs : S ≠ ∅) :
      compBudget m R δ S ≤ priceCap K R m.D * attenuation m.B δ := by
    rw [compBudget,ite_eq_right hs]
    refine (class_price_le S hv R (mul_nonneg hl (by positivity))).trans_eq ?_
    unfold priceCap attenuation
    ring
  have hh (S : Finset (Fin K)) : compBudget m R δ S ≤ priceCap K R m.D := by
    by_cases he : S = ∅
    · rw [compBudget,ite_eq_left he]
      exact class_price_le S hv R hl
    · exact (hp S he).trans (mul_le_of_le_one_right hcap ha)
  rw [← Real.sqrt_sq hcap, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [sq,mul_assoc]
  by_cases h₁ : u.1 = ∅
  · have h₂ : u.2 ≠ ∅ := fun h₂ => (mem_erase.mp hu).1 (Prod.ext h₁ h₂)
    exact mul_le_mul (hh _) (hp _ h₂) (budget_nn' hv hD hδ R _) hcap
  · rw [mul_comm (compBudget m R δ u.1)]
    exact mul_le_mul (hh _) (hp _ h₁) (budget_nn' hv hD hδ R _) hcap

set_option maxHeartbeats 1700000 in
theorem CWindow.change_norm (h : CWindow m pos mask s R δ) (hd : 0 < d)
    {c : Weight K J} (hc : CompBound m d P c) (ha : attenuation m.B δ ≤ 1) :
    ‖compressed pos mask (cKernel m d P pos c) - cMatrix m d pos mask c ∅ ∅‖ ≤
      4^K * priceCap K R m.D * Real.sqrt (attenuation m.B δ) := by
  rw [c_compressed_split,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun u hu => (h.slice_op hd hc u.1 u.2).trans
    (comp_budget_pair hu h.harmonic h.hD h.nonneg ha R))).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  have h0 := priceCap_nn K R h.hD
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast changes_count K) (by positivity)


end
end SmoothPred.CResidual.C4

end
