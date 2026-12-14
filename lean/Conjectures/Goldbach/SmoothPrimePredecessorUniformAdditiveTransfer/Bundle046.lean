import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle017
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle018
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle024
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle025
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle028
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle033
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle045

section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ}



def edgeFactor (V : Fin K → ℝ) (B : ℕ) (D d : ℝ) (u : Arc K J) : ℂ :=
  let e := decodeSlot u
  ((slotPrefactor V (d/e.sharedProd) J : ℝ) : ℂ) *
    (tent ((e.oldProd:ℝ)/B) : ℂ) * (tent ((e.newProd:ℝ)/B) : ℂ) *
    L5Kernel.entry (majorSet B D) (fun t => plateau ((t:ℝ)/B))
      (L5Kernel.det u.1.1 u.2.1.1 / (e.sharedProd:ℤ)) e.oldProd e.newProd

def pairedArc (V : Fin K → ℝ) (B : ℕ) (D d : ℝ) (c r : ℕ → ℂ) (u : Arc K J) : ℂ :=
  ((statePrefactor V J : ℝ) : ℂ) * star (coeffAt c r u.1) * edgeFactor V B D d u * coeffAt c r u.2.1

theorem edgeFactor_slot (V : Fin K → ℝ) (B : ℕ) (D d : ℝ)
    (f : ℕ → Fin K → ℕ) (z : Pad K J) (k : Pick K J)
    {a b : ℕ} (ha : ∏ i, f a i = a) (hb : ∏ i, f b i = b)
    (hd : 0 < padD z) (p q : Pair) :
    edgeFactor V B D d (arc (slot f a b z k) p q) =
    ((slotPrefactor V (d/padD z) J : ℝ) : ℂ) * (tent ((b:ℝ)/B) : ℂ) * (tent ((a:ℝ)/B) : ℂ) *
      slotEdge (⇑plateau) B D b a (fibreProd p) (fibreProd q) := by
  let e := slot f a b z k
  obtain ⟨hs,ht⟩ := slot_products f z k ha hb
  have hp : (srcState e p q).1 = firstLift (padD z) b p q := by
    simp only [e,srcState,firstLift,hs,Nat.cast_mul]
  have hq : (dstState e p q).1 = firstLift (padD z) a q p := by
    simp only [e,dstState,firstLift,ht,Nat.cast_mul]
  rw [edgeFactor,decodeSlot_arc,lift_scaled _ _ _ hd]
  change ((slotPrefactor V (d/padD z) J : ℝ) : ℂ) * (tent ((e.oldProd:ℝ)/B) : ℂ) *
    (tent ((e.newProd:ℝ)/B) : ℂ) * L5Kernel.entry _ _
      (L5Kernel.det (srcState e p q).1 (dstState e p q).1 / (padD z:ℤ))
      e.oldProd e.newProd = _
  rw [hp,hq,show e.oldProd = b from hb,show e.newProd = a from ha]

theorem pairedArc_slot (V : Fin K → ℝ) (B : ℕ) (D d : ℝ)
    (c r : ℕ → ℂ) (f : ℕ → Fin K → ℕ) (z : Pad K J) (k : Pick K J)
    {a b : ℕ} (ha : ∏ i, f a i = a) (hb : ∏ i, f b i = b)
    (hd : 0 < padD z) (ha' : 0 < a) (hb' : 0 < b) (p q : Pair) :
    pairedArc V B D d c r (arc (slot f a b z k) p q) =
    ((statePrefactor V J * slotPrefactor V (d/padD z) J : ℝ) : ℂ) *
      (fibreCoef B c r p b * conj (fibreCoef B c r q a) *
      slotEdge (⇑plateau) B D b a (fibreProd p) (fibreProd q)) := by
  obtain ⟨hs,ht⟩ := slot_products f z k ha hb
  obtain ⟨hp,hq⟩ := endpoint_swap (slot f a b z k) p q c r
    (hs.symm ▸ Nat.mul_pos hd hb') (ht.symm ▸ Nat.mul_pos hd ha')
  rw [pairedArc,edgeFactor_slot V B D d f z k ha hb hd]
  simp only [TransitionMarkFibre.arc,hp,hq,Complex.star_def,fibreCoef,Complex.ofReal_mul,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem pairedArc_sum (V : Fin K → ℝ) (B : ℕ) (D : ℝ) (c r : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (f : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (hc : ∀ i p, p ∈ s i → (p:ℝ)*μ i p = (V i)⁻¹)
    {z : Pad K J} (hz : z ∈ allPads s J) (hd : 0 < padD z)
    {a b : ℕ} (ha : ∏ i, f a i = a) (hb : ∏ i, f b i = b)
    (ha' : 0 < a) (hb' : 0 < b) (p q : Pair) :
    (∑ k : Pick K J, pairedArc V B D 1 c r (arc (slot f a b z k) p q)) =
    (((∏ i, (V i)⁻¹)^2 : ℝ) : ℂ) * ((padW μ z : ℂ) *
      (fibreCoef B c r p b * conj (fibreCoef B c r q a) *
      slotEdge (⇑plateau) B D b a (fibreProd p) (fibreProd q))) := by
  rw [← mul_assoc,← Complex.ofReal_mul,← slot_mass s μ V hc hz hd,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun k _ => pairedArc_slot V B D 1 c r f z k ha hb hd ha' hb' p q
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ}

def retained (A : Finset ℕ) (f : ℕ → Fin K → ℕ) (z : Pad K J) :=
  A.filter (fun a => ¬ padBad (forbid f a a) z)

theorem mem_retained {A : Finset ℕ} {f : ℕ → Fin K → ℕ} {z : Pad K J} {a b B : ℕ} :
    (a,b) ∈ goodMarks (retained A f z) B ↔ (a,b) ∈ goodMarks A B ∧ ¬ padBad (forbid f a b) z := by
  have he : padBad (forbid f a b) z ↔ padBad (forbid f a a) z ∨ padBad (forbid f b b) z := by
    simp only [padBad,forbid,mem_insert,mem_singleton,or_self]
    constructor
    · rintro ⟨i,h|⟨j,h|h⟩⟩
      · exact Or.inl ⟨i,Or.inl h⟩
      · exact Or.inl ⟨i,Or.inr ⟨j,h⟩⟩
      · exact Or.inr ⟨i,Or.inr ⟨j,h⟩⟩
    · rintro (⟨i,h|⟨j,h⟩⟩|⟨i,h|⟨j,h⟩⟩)
      · exact ⟨i,Or.inl h⟩
      · exact ⟨i,Or.inr ⟨j,Or.inl h⟩⟩
      · exact ⟨i,Or.inl h⟩
      · exact ⟨i,Or.inr ⟨j,Or.inr h⟩⟩
  simp only [goodMarks,retained,mem_filter,mem_product,sliceMarks,he]
  tauto

def liveRect (M N Z : ℕ) := (fibreSet M N Z).filter (fun p => Rough Z p.1)
def livePairs (M N Z B : ℕ) (D : ℝ) (a b : ℕ) :=
  (liveRect M N Z ×ˢ liveRect M N Z).filter (fun pq =>
    slotEdge (⇑plateau) B D b a (fibreProd pq.1) (fibreProd pq.2) ≠ 0)

theorem livePair_sum {M N Z B : ℕ} (D : ℝ) {c r : ℕ → ℂ} (hc : ∀ m, ¬ Rough Z m → c m=0)
    (a b : ℕ) :
    (∑ pq ∈ livePairs M N Z B D a b, fibreCoef B c r pq.1 b * conj (fibreCoef B c r pq.2 a) *
      slotEdge (⇑plateau) B D b a (fibreProd pq.1) (fibreProd pq.2)) =
      markPair M N Z c r B (slotEdge (⇑plateau) B D) a b := by
  unfold markPair
  rw [← sum_product']
  apply sum_subset
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hx).1
    exact mem_product.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1⟩
  · rintro ⟨p,q⟩ hpq hnot
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    by_cases hm : Rough Z p.1
    · by_cases hn : Rough Z q.1
      · have h : slotEdge (⇑plateau) B D b a (fibreProd p) (fibreProd q) = 0 :=
          Classical.byContradiction fun h' => hnot (mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_filter.mpr ⟨hp,hm⟩,mem_filter.mpr ⟨hq,hn⟩⟩,h'⟩)
        simp [h]
      · simp [fibreCoef,hc _ hn]
    · simp [fibreCoef,hc _ hm]

abbrev PadPacket (K J : ℕ) := Pad K J × Pair × (Pair × Pair) × Pick K J
def place (f : ℕ → Fin K → ℕ) (y : PadPacket K J) : Arc K J :=
  encodeArc f (y.2.1,y.2.2.1,y.1,y.2.2.2)
def takeBack (u : Arc K J) : PadPacket K J :=
  let y := decodeArc u
  (y.2.2.1,y.1,y.2.1,y.2.2.2)
def slotPackets (s : Fin K → Finset ℕ) (f : ℕ → Fin K → ℕ) (J M N Z B : ℕ)
    (D : ℝ) (A : Finset ℕ) : Finset (PadPacket K J) :=
  (allPads s J).biUnion fun z =>
    (goodMarks (retained A f z) B).biUnion fun ab =>
      (livePairs M N Z B D ab.1 ab.2).biUnion fun pq =>
        univ.image fun k : Pick K J => (z,ab,pq,k)

theorem in_slotPackets {s : Fin K → Finset ℕ} {f : ℕ → Fin K → ℕ} {J M N Z B : ℕ}
    {D : ℝ} {A : Finset ℕ} {z : Pad K J} {ab : Pair} {pq : Pair × Pair} {k : Pick K J} :
    (z,ab,pq,k) ∈ slotPackets s f J M N Z B D A ↔
    z ∈ allPads s J ∧ ab ∈ goodMarks (retained A f z) B ∧ pq ∈ livePairs M N Z B D ab.1 ab.2 := by
  rcases ab with ⟨a,b⟩; rcases pq with ⟨⟨m,n⟩,⟨r,t⟩⟩
  simp [slotPackets]
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J M N Z B : ℕ} {D : ℝ} {A : Finset ℕ}
  {s : Fin K → Finset ℕ} {f : ℕ → Fin K → ℕ}

theorem sum_slotPackets (F : PadPacket K J → ℂ) :
    (∑ y ∈ slotPackets s f J M N Z B D A, F y) =
    ∑ z ∈ allPads s J, ∑ ab ∈ goodMarks (retained A f z) B,
      ∑ pq ∈ livePairs M N Z B D ab.1 ab.2, ∑ k : Pick K J, F (z,ab,pq,k) := by
  unfold slotPackets
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro z _
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro ab _
      rw [sum_biUnion]
      · exact sum_congr rfl fun pq _ => sum_image (by intro i _ j _ h; exact (Prod.mk.inj
          (Prod.mk.inj (Prod.mk.inj h).2).2).2)
      · intro p _ q _ hpq
        apply disjoint_left.mpr
        intro x h1 h2
        obtain ⟨i,_,rfl⟩ := mem_image.mp h1
        obtain ⟨j,_,he⟩ := mem_image.mp h2
        exact hpq (congrArg (fun y : PadPacket K J => y.2.2.1) he.symm)
    · intro p _ q _ hpq
      apply disjoint_left.mpr
      intro x h1 h2
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp h1
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp h2
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,he⟩ := mem_image.mp hv
      exact hpq (congrArg (fun y : PadPacket K J => y.2.1) he.symm)
  · intro p _ q _ hpq
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp h1
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp h2
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hu
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,he⟩ := mem_image.mp hb
    exact hpq (congrArg (fun y : PadPacket K J => y.1) he.symm)

def graphArcs (s : Fin K → Finset ℕ) (f : ℕ → Fin K → ℕ) (J M N Z B : ℕ)
    (D : ℝ) (A : Finset ℕ) := (slotPackets s f J M N Z B D A).image (place f)

theorem takeBack_place (hB : 0 < B) (hs : ∀ i p, p ∈ s i → 0 < p)
    (hf : ∀ a ∈ sliceMarks A B, ∏ i, f a i = a)
    {y : PadPacket K J} (hy : y ∈ slotPackets s f J M N Z B D A) : takeBack (place f y) = y := by
  rcases y with ⟨z,⟨a,b⟩,⟨p,q⟩,k⟩
  obtain ⟨hz,hab,_⟩ := in_slotPackets.mp hy
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_retained.mp hab).1).1
  simp only [takeBack,place,decodeArc_eq f z k p q (pad_pos hs hz)
    (hB.trans_le (mem_filter.mp ha).2.1) (hB.trans_le (mem_filter.mp hb).2.1) (hf a ha) (hf b hb)]

def averageGap (s : Fin K → Finset ℕ) (f : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (J M N Z B : ℕ) (D : ℝ) (A : Finset ℕ) (c r : ℕ → ℂ) :=
  ∑ z ∈ allPads s J, (padW μ z:ℂ) * signedForm M N Z (retained A f z) c r B (⇑plateau) D

theorem graphArcs_sum (V : Fin K → ℝ) (μ : Fin K → ℕ → ℝ) {c r : ℕ → ℂ}
    (hB : 0 < B) (hs : ∀ i p, p ∈ s i → 0 < p)
    (hf : ∀ a ∈ sliceMarks A B, ∏ i, f a i = a)
    (hμ : ∀ i p, p ∈ s i → (p:ℝ)*μ i p = (V i)⁻¹)
    (hc : ∀ m, ¬ Rough Z m → c m=0) :
    (∑ u ∈ graphArcs s f J M N Z B D A, pairedArc V B D 1 c r u) =
      (((∏ i, (V i)⁻¹)^2 : ℝ) : ℂ) * averageGap s f μ J M N Z B D A c r := by
  have hin : Set.InjOn (place (J:=J) f) (↑(slotPackets s f J M N Z B D A)) := by
    intro i hi j hj he
    rw [← takeBack_place hB hs hf hi,← takeBack_place hB hs hf hj,he]
  rw [graphArcs,sum_image hin,sum_slotPackets,averageGap,mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [signed_exact,good_difference,mul_sum,mul_sum]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_retained.mp hab).1).1
  rw [← livePair_sum D hc,mul_sum,mul_sum]
  apply sum_congr rfl
  rintro ⟨p,q⟩ _
  exact pairedArc_sum V B D c r s f μ hμ hz (pad_pos hs hz) (hf a ha) (hf b hb)
    (hB.trans_le (mem_filter.mp ha).2.1) (hB.trans_le (mem_filter.mp hb).2.1) p q

end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J M N Z B : ℕ} {D : ℝ} {A : Finset ℕ}
  {s : Fin K → Finset ℕ} {f : ℕ → Fin K → ℕ}

theorem slotEdge_flip (B : ℕ) (D : ℝ) (b a u v : ℕ) :
    slotEdge (⇑plateau) B D a b v u = conj (slotEdge (⇑plateau) B D b a u v) := by
  have h : imbalance a b v u = -imbalance b a u v := by unfold imbalance; ring
  unfold slotEdge
  rw [h]
  exact entry_flip _ _ (fun t => by rw [Int.cast_neg,neg_div,plateau_even]) _ _ _

theorem flip_place (z : Pad K J) (a b : ℕ) (p q : Pair) (k : Pick K J) :
    flipArc (place f (z,(a,b),(p,q),k)) = place f (z,(b,a),(q,p),k) := by
  simp only [place,encodeArc,flip_arc]
  rfl

theorem flip_graphArcs {u : Arc K J} (hu : u ∈ graphArcs s f J M N Z B D A) :
    flipArc u ∈ graphArcs s f J M N Z B D A ∧ flipArc (flipArc u) = u := by
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,k⟩,hy,rfl⟩ := mem_image.mp hu
  rw [flip_place,flip_place]
  obtain ⟨hz,hab,hpq⟩ := in_slotPackets.mp hy
  obtain ⟨hu,hc⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨hpq,he⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  refine ⟨mem_image.mpr ⟨_,in_slotPackets.mpr ⟨hz,mem_filter.mpr
    ⟨mem_product.mpr ⟨hb,ha⟩,hc.symm⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,?_⟩⟩,rfl⟩,rfl⟩
  exact (slotEdge_flip B D b a (fibreProd p) (fibreProd q)).trans_ne ((map_ne_zero _).mpr he)

theorem factor_reverse (V : Fin K → ℝ) (d : ℝ)
    (_hB : 0 < B) (hs : ∀ i p, p ∈ s i → 0 < p)
    (hf : ∀ a ∈ sliceMarks A B, ∏ i, f a i = a)
    {u : Arc K J} (hu : u ∈ graphArcs s f J M N Z B D A) :
    edgeFactor V B D d (flipArc u) = star (edgeFactor V B D d u) := by
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,k⟩,hy,rfl⟩ := mem_image.mp hu
  rw [flip_place]
  obtain ⟨hz,hab,_⟩ := in_slotPackets.mp hy
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_retained.mp hab).1).1
  simp only [place,encodeArc]
  rw [edgeFactor_slot V B D d f z k (hf b hb) (hf a ha) (pad_pos hs hz),
    edgeFactor_slot V B D d f z k (hf a ha) (hf b hb) (pad_pos hs hz),
    slotEdge_flip B D b a,Complex.star_def]
  simp only [map_mul,Complex.conj_ofReal]
  ring

def signedMatrix (E : Finset (Arc K J)) (V : Fin K → ℝ) (B : ℕ) (D d : ℝ)
    (u v : PhysicalState K J) := ∑ k ∈ options E u v, edgeFactor V B D d (u,v,k)

theorem signedMatrix_star (V : Fin K → ℝ) (d : ℝ)
    (hB : 0 < B) (hs : ∀ i p, p ∈ s i → 0 < p)
    (hf : ∀ a ∈ sliceMarks A B, ∏ i, f a i = a)
    (u v : PhysicalState K J) :
    signedMatrix (graphArcs s f J M N Z B D A) V B D d u v =
      star (signedMatrix (graphArcs s f J M N Z B D A) V B D d v u) := by
  unfold signedMatrix
  rw [star_sum]
  refine sum_bij' (fun k _ => back u k) (fun k _ => back v k) ?_ ?_ ?_ ?_ ?_
  · exact fun k hk => mem_options.mpr (flip_graphArcs (mem_options.mp hk)).1
  · exact fun k hk => mem_options.mpr (flip_graphArcs (mem_options.mp hk)).1
  · exact fun k hk => congrArg (fun y => y.2.2) (flip_graphArcs (mem_options.mp hk)).2
  · exact fun k hk => congrArg (fun y => y.2.2) (flip_graphArcs (mem_options.mp hk)).2
  · intro k hk
    exact (congrArg star (factor_reverse V d hB hs hf (mem_options.mp hk))).trans
      (star_star _) |>.symm

def signedPairing (E : Finset (Arc K J)) (V : Fin K → ℝ) (B : ℕ) (D d : ℝ) (c r : ℕ → ℂ) :=
  D7.wpair (vertices E) (fun _ => statePrefactor V J) (coeffAt c r)
    (D7.applyKernel (vertices E) (signedMatrix E V B D d) (coeffAt c r))

theorem signedPairing_sum (E : Finset (Arc K J)) (V : Fin K → ℝ)
    (B : ℕ) (D d : ℝ) (c r : ℕ → ℂ) :
    signedPairing E V B D d c r = ∑ u ∈ E, pairedArc V B D d c r u := by
  rw [arc_sum_reindex]
  simp only [signedPairing,D7.wpair,D7.applyKernel,signedMatrix,pairedArc,mul_sum,sum_mul,mul_assoc]


end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J M N Z B : ℕ} {D : ℝ} {A : Finset ℕ}
  {s : Fin K → Finset ℕ} {f : ℕ → Fin K → ℕ} {μ : Fin K → ℕ → ℝ}

theorem padW_total (J : ℕ) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1) :
    (∑ z ∈ allPads s J, padW μ z) = 1 := by
  unfold allPads padW
  rw [← prod_univ_sum (κ := fun _ : Fin K => Fin J → ℕ)
    (fun i => Fintype.piFinset (fun _ : Fin J => s i)) (fun i r => ∏ j, μ i (r j))]
  apply Finset.prod_eq_one
  intro i _
  rw [← prod_univ_sum (κ := fun _ : Fin J => ℕ) (fun _ => s i) (fun _ u => μ i u)]
  exact Finset.prod_eq_one fun _ _ => hn i

theorem padW_nn (hw : ∀ i x, 0 ≤ μ i x) (z : Pad K J) : 0 ≤ padW μ z :=
  prod_nonneg fun i _ => prod_nonneg fun _ _ => hw i _

theorem pad_failure {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    (hmax : ∀ i x, x ∈ s i → μ i x ≤ W)
    {a b : ℕ} (ha : ∀ i, f a i ∈ s i) (hb : ∀ i, f b i ∈ s i) :
    (∑ z ∈ (allPads s J).filter (padBad (forbid f a b)), padW μ z) ≤
      padAllowance (Fin K) J W := by
  have hF : ∀ i, forbid f a b i ⊆ s i := by
    intro i x hx
    simp only [forbid,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ha i
    · exact hb i
  refine le_trans ?_ (padAllowance_bound s f μ J hW hw hn hmax ha hb)
  refine le_trans (le_of_eq ?_) (D1.pad_failure_all_bands_le (J:=J) s (forbid f a b) hF μ hw hn)
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_filter,allPads,padBad]

theorem pad_missing (s : Fin K → Finset ℕ) (μ : Fin K → ℕ → ℝ) (J : ℕ)
    (f : ℕ → Fin K → ℕ) (A : Finset ℕ) (B : ℕ) (F : Pair → ℂ)
    (hn : ∀ i, ∑ x ∈ s i, μ i x = 1) :
    (∑ ab ∈ goodMarks A B, F ab) -
      (∑ z ∈ allPads s J, (padW μ z:ℂ)*∑ ab ∈ goodMarks (retained A f z) B, F ab) =
    ∑ ab ∈ goodMarks A B,
      ((∑ z ∈ (allPads s J).filter (padBad (forbid f ab.1 ab.2)),padW μ z:ℝ):ℂ)*F ab := by
  have he (z : Pad K J) : goodMarks (retained A f z) B =
      (goodMarks A B).filter (fun ab => ¬ padBad (forbid f ab.1 ab.2) z) := by
    ext ⟨a,b⟩; rw [mem_retained,mem_filter]
  simp_rw [he,sum_filter,mul_sum]
  rw [sum_comm (s:=allPads s J),← sum_sub_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  have h := sum_filter_add_sum_filter_not (allPads s J) (padBad (forbid f a b)) (padW μ)
  rw [padW_total J hn] at h
  rw [sub_eq_iff_eq_add]
  simp only [Complex.ofReal_sum,sum_mul]
  conv_lhs => rw [← one_mul (F (a,b)),← Complex.ofReal_one,← h,Complex.ofReal_add,add_mul]
  simp only [Complex.ofReal_sum,sum_mul,sum_filter,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,mul_ite,mul_zero,zero_mul]

theorem pad_missing_bound {W C : ℝ} (hW : 0 ≤ W)
    (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    (hmax : ∀ i x, x ∈ s i → μ i x ≤ W)
    (hf : ∀ a ∈ sliceMarks A B, ∀ i, f a i ∈ s i)
    (F : Pair → ℂ) (hF : ∀ ab ∈ goodMarks A B, ‖F ab‖ ≤ C) :
    ‖(∑ ab ∈ goodMarks A B, F ab) -
      (∑ z ∈ allPads s J, (padW μ z:ℂ)*∑ ab ∈ goodMarks (retained A f z) B, F ab)‖ ≤
      (goodMarks A B).card * padAllowance (Fin K) J W * C := by
  rw [pad_missing s μ J f A B F hn]
  refine (norm_sum_le_of_le _ (n:=fun _ => padAllowance (Fin K) J W*C) ?_).trans_eq ?_
  · intro ab hab
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hab).1
    have ht := pad_failure (J:=J) hW hw hn hmax (hf _ ha) (hf _ hb)
    have hh := sum_nonneg (s:=(allPads s J).filter (padBad (forbid f ab.1 ab.2)))
      (fun z _ => padW_nn hw z)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
    exact mul_le_mul ht (hF ab hab) (norm_nonneg _) (hh.trans ht)
  · rw [sum_const,nsmul_eq_mul,mul_assoc]
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box L5
open scoped BigOperators ComplexConjugate Classical
noncomputable section

theorem dominated_good_subset {A' : Finset ℕ} {Y M N Z K B : ℕ} {bands : ℕ → Finset ℕ} {T : Finset ℕ}
    {c r : ℕ → ℂ} {U H A W R₀ : ℝ}
    (hb : 0 < B) (hby : B ≤ Y) (hp : PrimeBands bands) (ht : T ⊆ range K)
    (hl : ((2:ℝ)^K)^2 ≤ log Y)
    (hc : ∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y)
    (h : Dominated Y M N Z r A' (U+1) H A W R₀) (ha' : A' ⊆ markingProducts bands T) :
    GoodModel Y M N Z A' c r B U H A W R₀ := by
  intro ψ ψ' ψ'' hz h₁ h₂ hW hA
  have hL : 0 < log Y := lt_of_lt_of_le (by positivity) hl
  obtain ⟨S,s,_,hbij,hm⟩ := h B hb hby
  have hdiv (a) (ha : a ∈ sliceMarks A' B) :
      (a.divisors.card:ℝ) ≤ 2^K := by
    exact_mod_cast mark_divisor_count hp ht (ha' (mem_filter.mp ha).1)
  refine (coprime_model hb hbij (by positivity) hdiv
    (fun v v' hv hv' => hm v v' c c hv hv' hc hc ψ ψ' ψ'' hz h₁ h₂ hW hA)).trans ?_
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
  rw [neg_add_rev,add_comm (-(1:ℝ)),Real.rpow_add hL,Real.rpow_neg_one]
  field_simp

set_option maxHeartbeats 1650000 in



theorem eventual_fibre_model_subset {A κ η σ ρ Q U H W R₀ Aψ : ℝ} (hA : 1 ≤ A)
    (hκ : (1:ℝ)/10 ≤ κ) (hκ₁ : κ < (1:ℝ)/5)
    (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ)
    (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hH : 0 ≤ H) (hR : 0 ≤ R₀) (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N : ℕ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
      let H₀ := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H₀ α)‖ →
      let Z := roughCut ρ x
      let marks := markingProducts (localBands κ x) T
      ∃ (B : ℕ) (c r : ℕ → ℂ), 0 < B ∧ B ≤ x ∧ (sliceMarks marks B).Nonempty ∧
        (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y) ∧
        (∀ k, ¬ Rough (roughCut κ x) k → c k=0) ∧
        (∀ n ∉ longSet N Z, r n=0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ)*(log Y)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(targetE (U+1) H+3)) ∧
        (∀ A' ⊆ marks, GoodModel Y M N Z A' c r B U H Aψ W R₀) ∧
        (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-fibreCost A Q) < fibreEnergy M N Z marks c r B := by
  let U' := U+1
  let G := targetD U' H+1
  have hd : 0 ≤ targetD U' H := by
    unfold targetD requiredD targetE targetP requiredP classTarget corrCost U'
    linarith
  have hg : 1 ≤ G := by unfold G; linarith
  have hh : H ≤ G := by
    unfold G targetD requiredD targetE targetP requiredP classTarget corrCost U'
    linarith
  have hp : 0 ≤ targetP U' H := by unfold targetP requiredP classTarget U'; linarith
  have hκ0 : 0 < κ := by linarith
  have hκ2 : κ < 1 := by linarith
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (((2:ℝ)^Nbands)^2),
    eventually_block_start (eventually_localBands_bounds hκ0 hκ2 Nbands),
    eventually_ge_atTop (4:ℕ),ht.eventually_ge_atTop 4, eventual_qualified hκ hκ₁ Nbands,
    eventual_major_bound (ι:=ℕ) (A:=Aψ) (W:=W) (U:=U') (P:=targetP U' H)
      (F:=2) (E:=targetE U' H) (C:=1) (G:=G) hH hd le_rfl le_rfl le_rfl hR,
    eventual_fibre_obstruction (ι:=ℕ) hA hκ0 hκ2 hη hη₁ hκσ hκρ hρ₁ hρσ hg hQ Nbands
      (C:=1) (G:=G) (B:=targetE U' H) le_rfl hg hp le_rfl] with
    Y h1 h2 hbands hy hl hq hmaj hfar x X hx D flip M N hmn hnx hbox T hT hne α hα H₀ hbig Z marks
  have hu := Real.rpow_nonneg (Real.log_natCast_nonneg Y) H
  have hc₀ := (Nat.floor_le hu).trans (Real.rpow_le_rpow_of_exponent_le h1 hh)
  obtain ⟨B,c,r,hb,hbx,hne',hc,hcz,hr,hbad⟩ :=
    hfar x X hx flip M N _ _ hmn hnx hbox hc₀ le_rfl T hT hne α hα hbig
  refine ⟨B,c,r,hb,hbx,hne',hc,hcz,hr.1,?_,?_,?_,hbad⟩
  · simpa only [Real.rpow_one] using hr.2.1
  · simpa only [show 2*(1:ℝ)+targetE U' H+1=targetE U' H+3 by ring] using hr.2.2.1
  · intro A' ha'
    refine dominated_good_subset hb (hbx.trans (hx.le.trans hx.end_le)) (hbands x X hx).1 hT h2 hc ?_ ha'
    intro b hb hby
    obtain ⟨S,s,hs,hi,hbij⟩ := marks_exists hy hl hb hby (sliceMarks A' b)
      (fun _ h => (mem_filter.mp h).2) (fun _ h => product_qualified hne
        (fun i hi => hq x X hx i (hT hi)) (ha' (mem_filter.mp h).1))
    refine ⟨S,s,hs,hbij,?_⟩
    obtain ⟨hm,hn,_⟩ := ordered_far_scale hmn hbox
    have hmy := hbox.2.2.2.1.trans (Nat.mul_le_mul_left 8 (hx.le.trans hx.end_le))
    simpa only [Real.rpow_one] using hmaj b M N Z hb hby hm hn hmy r hr S id s hs hi

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J M N Z B Y : ℕ} {D : ℝ} {A : Finset ℕ} {c r : ℕ → ℂ}
  {s : Fin K → Finset ℕ} {f : ℕ → Fin K → ℕ} {μ : Fin K → ℕ → ℝ}

def padForm (s : Fin K → Finset ℕ) (f : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (J M N Z B : ℕ) (A : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) (c r : ℕ → ℂ) :=
  ∑ z ∈ allPads s J, (padW μ z:ℂ)*∑ ab ∈ goodMarks (retained A f z) B,
      markPair M N Z c r B F ab.1 ab.2

theorem averageGap_eq (D : ℝ) : averageGap s f μ J M N Z B D A c r =
    padForm s f μ J M N Z B A detMark c r -
    padForm s f μ J M N Z B A (modelKernel (⇑plateau) B D) c r := by
  simp only [averageGap,padForm,signed_exact,mul_sub,sum_sub_distrib]

theorem padModel_bound {U H W : ℝ} (J : ℕ) (f : ℕ → Fin K → ℕ)
    (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    (hW : ∀ x, ‖deriv (deriv (⇑plateau)) x‖ ≤ W)
    (hmod : ∀ A' ⊆ A, GoodModel Y M N Z A' c r B U H 1 W 8) :
    ‖padForm s f μ J M N Z B A (modelKernel (⇑plateau) B ((log Y)^H)) c r‖ ≤
      (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U) := by
  obtain ⟨h1,h2,_⟩ := plateau_derivs
  refine (norm_sum_le_of_le _ (n:=fun z => padW μ z*((B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U))) ?_).trans_eq ?_
  · intro z _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (padW_nn hw z)]
    exact mul_le_mul_of_nonneg_left (hmod (retained A f z) (filter_subset _ _)
      _ _ _ plateau_zero h1 h2 hW plateau_bound) (padW_nn hw z)
  · rw [← sum_mul,padW_total J hn,one_mul]

theorem markPair_det {a b : ℕ} (hM : 2 ≤ M) (hab : a.Coprime b) :
    markPair M N Z c r B detMark a b = markPair M N Z c r B exactMark a b := by
  unfold markPair
  refine sum_congr rfl (fun p hp => sum_congr rfl (fun q hq => ?_))
  rw [exactMark_coprime (Nat.zero_lt_of_lt (fibre_range hM p hp).1)
      (Nat.zero_lt_of_lt (fibre_range hM q hq).1) hab]

theorem padDet_bound {U E W : ℝ} (hM : 2 ≤ M) (hB : 0 < B)
    (hsmall : 17^3*B^4 ≤ M*N) (hY : 1024 ≤ log Y) (hy : 32 ≤ Y)
    (hMN : M*N ≤ 8*Y) (hc : ∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ log Y)
    (hr : ∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^E)
    (hW : 0 ≤ W) (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    (hmax : ∀ i x, x ∈ s i → μ i x ≤ W)
    (hf : ∀ a ∈ sliceMarks A B, ∀ i, f a i ∈ s i)
    (hpad : 16*padAllowance (Fin K) J W ≤ (log Y)^(-(U+2*(1+E)+4))) :
    ‖(∑ ab ∈ goodMarks A B, markPair M N Z c r B detMark ab.1 ab.2) -
      padForm s f μ J M N Z B A detMark c r‖ ≤ (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U) := by
  let H := 4*(M*N)/B
  have h0 : 0 < log Y := by linarith
  have hH : H ≤ Y^2 := (Nat.div_le_self _ _).trans (by nlinarith)
  have hlog : 1+log H ≤ 3*log Y := by
    by_cases hz : H=0
    · simp only [hz,Nat.cast_zero,Real.log_zero]; linarith
    have he := Real.log_le_log (by positivity : 0 < (H:ℝ)) (by exact_mod_cast hH :
      (H:ℝ) ≤ (Y:ℝ)^2)
    rw [Real.log_pow] at he
    push_cast at he
    linarith
  have hcost := badPair_price (u:=U) (E:=E) (Nat.cast_nonneg H)
    (Nat.cast_nonneg B) (Nat.cast_nonneg (M*N)) hY
    (by exact_mod_cast (Nat.div_mul_le_self (4*(M*N)) B)) hlog
  refine (pad_missing_bound (J:=J) (C:=8*(H:ℝ)*(1+log H)^3*(log Y*(log Y)^E)^2) hW hw hn
    hmax hf (fun ab => markPair M N Z c r B detMark ab.1 ab.2) ?_).trans (le_trans ?_ hcost)
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
    rw [markPair_det hM (mem_filter.mp hz).2]
    exact markPair_bound hM hB (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
      (mem_filter.mp hb).2.2 hsmall h0.le (by positivity) hc hr
  · have hh := Real.log_natCast_nonneg H
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcard : (sliceMarks A B).card ≤ 4*B := by
      simpa using card_le_card (sliceMarks_bounds (A:=A) hB)
    have hcard' : (goodMarks A B).card ≤ (4*B)*(4*B) :=
      (card_le_card (filter_subset _ _)).trans (by rw [card_product]; exact Nat.mul_le_mul hcard hcard)
    have hp : 0 ≤ padAllowance (Fin K) J W := by unfold padAllowance; positivity
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard') hp).trans ?_
    push_cast
    exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hpad (sq_nonneg (B:ℝ)))
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section

theorem allowance_price {K J : ℕ} {L F : ℝ} (h2 : 2 ≤ L)
    (hk : 48*(K:ℝ) ≤ L) (hj : (J:ℝ) ≤ L) :
    16*padAllowance (Fin K) J (L^(-(F+3))) ≤ L^(-F) := by
  have h0 : 0 < L := by linarith
  have hc : ((J.choose 2:ℕ):ℝ) ≤ L^2 :=
    (by exact_mod_cast Nat.choose_le_pow J 2 : ((J.choose 2:ℕ):ℝ) ≤ (J:ℝ)^2).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg J) hj _)
  unfold padAllowance
  rw [Fintype.card_fin]
  calc
    _ = 16*(K:ℝ)*(((J.choose 2:ℕ):ℝ)+2*J)*L^(-(F+3)) := by ring
    _ ≤ (L^3)*L^(-(F+3)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ 16*(K:ℝ)*(3*L^2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
        _ = 48*(K:ℝ)*L^2 := by ring
        _ ≤ L*L^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [← Real.rpow_natCast (x:=L) (n:=3),← Real.rpow_add h0]
      congr 1; push_cast; ring

theorem eventually_band_min {κ : ℝ} (hκ : 0 < κ) (F : ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ i, ∀ p ∈ localBands κ x i,
      4*(log Y)^F ≤ (p:ℝ) := by
  have ht : Tendsto (fun x : ℕ => log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_block_start (eventually_exp_lower hκ (show 2 ≤ |F|+2 by simp) 1),
    tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,
    eventually_block_start (ht.eventually_ge_atTop (2^|F|))]
    with Y hbig hsc hl x X hx i p hp
  have hw : 0 ≤ bandWidth κ x := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hlow := (Real.exp_le_exp.mpr (le_canonicalBandScale hw i)).trans
    (mem_canonicalBand.mp hp).2.1.le
  obtain ⟨_,h1,h2,h3,_⟩ := hsc x hx.lower (by exact_mod_cast hx.le.trans hx.end_le)
  have h0 := zero_lt_one.trans_le h1
  have hy := h0.trans_le h2
  have he := hbig x X hx
  rw [pow_one,Real.rpow_add h0,Real.rpow_two] at he
  refine le_trans ?_ (he.trans hlow)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine ((Real.rpow_le_rpow_of_exponent_le (h1.trans h2) (le_abs_self F)).trans
          (Real.rpow_le_rpow hy.le h3 (abs_nonneg _))).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) h0.le,mul_comm]
  exact mul_le_mul_of_nonneg_left ((hl x X hx).trans (by nlinarith)) (by positivity)

def bandV {K : ℕ} (s : Fin K → Finset ℕ) (i : Fin K) := ∑ p ∈ s i, (p:ℝ)⁻¹
def bandMu {K : ℕ} (s : Fin K → Finset ℕ) (i : Fin K) (p : ℕ) :=
  (p:ℝ)⁻¹*(bandV s i)⁻¹

theorem bandMu_nn {K : ℕ} (s : Fin K → Finset ℕ) (i : Fin K) (p : ℕ) :
    0 ≤ bandMu s i p := by unfold bandMu bandV; positivity

theorem bandMu_one {K : ℕ} {s : Fin K → Finset ℕ} (hv : ∀ i, 1/4 ≤ bandV s i)
    (i : Fin K) : ∑ p ∈ s i, bandMu s i p = 1 := by
  simp only [bandMu,← sum_mul]
  exact mul_inv_cancel₀ (show bandV s i ≠ 0 by linarith [hv i])

theorem bandMu_eq {K : ℕ} {s : Fin K → Finset ℕ} (hs : ∀ i p, p ∈ s i → 0 < p)
    (i : Fin K) (p : ℕ) (hp : p ∈ s i) : (p:ℝ)*bandMu s i p = (bandV s i)⁻¹ := by
  rw [bandMu,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (hs i p hp).ne'),one_mul]

theorem bandMu_bound {K : ℕ} {s : Fin K → Finset ℕ} (hv : ∀ i, 1/4 ≤ bandV s i)
    {Y : ℕ} {F : ℝ} (h1 : 0 < log Y) (i : Fin K) (p : ℕ) (hp : 4*(log Y)^F ≤ p) :
    bandMu s i p ≤ (log Y)^(-F) := by
  have h0 : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hp
  have hV : 0 < bandV s i := by linarith [hv i]
  rw [bandMu,← mul_inv,Real.rpow_neg h1.le]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hv i) h0.le]
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J M N Z B Y : ℕ} {D : ℝ} {A : Finset ℕ} {c r : ℕ → ℂ}
  {s : Fin K → Finset ℕ} {f : ℕ → Fin K → ℕ} {μ : Fin K → ℕ → ℝ}

structure PadData (s : Fin K → Finset ℕ) (f : ℕ → Fin K → ℕ)
    (A : Finset ℕ) (Y Z B J : ℕ) (F : ℝ) : Prop where
  hp : ∀ i p, p ∈ s i → p.Prime
  small : ∀ i p, p ∈ s i → p ≤ Z
  hf : ∀ a ∈ sliceMarks A B, ∀ i, f a i ∈ s i
  prod : ∀ a ∈ sliceMarks A B, ∏ i, f a i = a
  low : ∀ i, 1/4 ≤ bandV s i
  high : ∀ i, bandV s i ≤ 2
  max : ∀ i p, p ∈ s i → bandMu s i p ≤ (log Y)^(-(F+3))
  price : 16*padAllowance (Fin K) J ((log Y)^(-(F+3))) ≤ (log Y)^(-F)

theorem band_scale {w : ℝ} (hv : ∀ i, log 2/2 ≤ (∑ p ∈ canonicalBand w i, (p:ℝ)⁻¹) ∧
    (∑ p ∈ canonicalBand w i, (p:ℝ)⁻¹) ≤ 2*log 2) (i : ℕ) :
    1/4 ≤ (∑ p ∈ canonicalBand w i, (p:ℝ)⁻¹) ∧
    (∑ p ∈ canonicalBand w i, (p:ℝ)⁻¹) ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  obtain ⟨h1,h2⟩ := hv i
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem eventually_band_small {κ ρ : ℝ} (hκ : 0 < κ) (hgap : κ < 1-ρ) (N : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ i ∈ range N, ∀ p ∈ localBands κ x i, p ≤ roughCut ρ x := by
  filter_upwards [eventually_label_scale hκ hgap N 1] with x hs i hi p hp
  have h : p ∈ markingProducts (localBands κ x) {i} := by
    let f : BandChoice (localBands κ x) {i} := fun j => ⟨p,by
      have hj : j.val=i := mem_singleton.mp j.property
      rw [hj]; exact hp⟩
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    change (∏ _j : ↥({i}:Finset ℕ), p) = p
    simp
  simpa using hs {i} (singleton_subset_iff.mpr hi) p h

theorem eventually_padData {κ ρ : ℝ} (hκ : 0 < κ) (hgap : κ < 1-ρ)
    (N : ℕ) (F : ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ T ⊆ range N,
    ∀ e : Fin T.card ≃ ↥T, ∀ B J : ℕ, (J:ℝ) ≤ log Y →
      let s := fun i => localBands κ x (e i)
      ∃ f : ℕ → Fin T.card → ℕ, PadData s f (markingProducts (localBands κ x) T)
        Y (roughCut ρ x) B J F := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2,ht.eventually_ge_atTop (48*N),
    eventually_block_start (eventually_band_small hκ hgap N),
    eventually_block_start ((tendsto_bandWidth_atTop hκ).eventually
      eventually_canonicalBand_reciprocals_bounds),eventually_band_min hκ (F+3)] with
    Y h2 h48 hsm hv hmin x X hx T hT e B J hj s
  have hlow (i : Fin T.card) : 1/4 ≤ bandV s i := (band_scale (hv x X hx) (e i)).1
  have ht : (T.card:ℝ) ≤ N := by exact_mod_cast (card_le_card hT).trans_eq (card_range N)
  obtain ⟨f,hf⟩ := indexed_reps (localBands κ x) T (sliceMarks
    (markingProducts (localBands κ x) T) B) e (filter_subset _ _)
  refine ⟨f,fun i p hp => (mem_canonicalBand.mp hp).1,
    fun i p hp => hsm x X hx _ (hT (e i).property) p hp,
    fun a ha => (hf a ha).1,fun a ha => (hf a ha).2,hlow,
    fun i => (band_scale (hv x X hx) (e i)).2,
    fun i p hp => bandMu_bound hlow (by linarith) i p (hmin x X hx _ _ hp),
    allowance_price h2 (by linarith) hj⟩

theorem PadData.normalization {F : ℝ} (h : PadData s f A Y Z B J F) :
    ((2:ℝ)^K)⁻¹ ≤ ∏ i, (bandV s i)⁻¹ := by
  rw [prod_inv_distrib,← one_div,← one_div]
  refine one_div_le_one_div_of_le (prod_pos fun i _ => by linarith [h.low i]) ?_
  simpa using Finset.prod_le_prod₀ (s:=univ) (fun i _ => by linarith [h.low i] : ∀ i ∈ univ, 0 ≤ bandV s i)
    (fun i _ => h.high i)

end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J M N Z B Y : ℕ} {D : ℝ} {A : Finset ℕ} {c r : ℕ → ℂ}
  {s : Fin K → Finset ℕ} {f : ℕ → Fin K → ℕ}

theorem surviving_gap {E L V W : ℝ} {a b c : ℂ} (hL : 4 ≤ L) (hV : 0 ≤ V)
    (hE : V*L^(-W) < E) (ha : |E-a.re| ≤ V*L^(-(W+1)))
    (hb : ‖a-b‖ ≤ V*L^(-(W+1))) (hc : ‖c‖ ≤ V*L^(-(W+1))) :
    V*L^(-(W+1)) < ‖b-c‖ := by
  have hp : 0 < L := by linarith
  have h : V*L^(-W) = L*(V*L^(-(W+1))) := by
    rw [show -(W+1) = -W-1 by ring,Real.rpow_sub hp,Real.rpow_one]
    field_simp
  have hv : 0 ≤ V*L^(-(W+1)) := by positivity
  have hr := Complex.re_le_norm (b-c)
  have hr' := (Complex.re_le_norm (a-b)).trans hb
  rw [Complex.sub_re] at hr hr'
  linarith only [h,hE,(abs_le.mp ha).2,(Complex.re_le_norm c).trans hc,hr,hr',
    mul_le_mul_of_nonneg_right hL hv]

theorem norm_price {L V W q : ℝ} {z : ℂ} (hL : 1 ≤ L) (_hV : 0 ≤ V) (hq : 1/L ≤ q^2)
    (hz : V*L^(-W) < ‖z‖) : V*L^(-(W+1)) < ‖((q^2 : ℝ):ℂ)*z‖ := by
  have hp := zero_lt_one.trans_le hL
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have e : V*L^(-(W+1)) = 1/L*(V*L^(-W)) := by
    rw [show -(W+1) = -W-1 by ring,Real.rpow_sub hp,Real.rpow_one]
    ring
  rw [e]
  exact (mul_lt_mul_of_pos_left hz (by positivity : 0 < 1/L)).trans_le
    (mul_le_mul_of_nonneg_right hq (norm_nonneg z))

theorem pairing_large {U H W E : ℝ}
    (hY : 1024 ≤ log Y) (hy : 32 ≤ Y) (hK : ((2:ℝ)^K)^2 ≤ log Y)
    (hM : 2 ≤ M) (hB : 0 < B) (hsmall : 17^3*B^4 ≤ M*N) (hMN : M*N ≤ 8*Y)
    (hc : ∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ log Y) (hcs : ∀ m, ¬ Rough Z m → c m=0)
    (hr : ∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^E)
    (hW : ∀ x, ‖deriv (deriv (⇑plateau)) x‖ ≤ W)
    (hdata : PadData s f A Y Z B J (U+1+2*(1+E)+4))
    (hmod : ∀ A' ⊆ A, GoodModel Y M N Z A' c r B (U+1) H 1 W 8)
    (hbig : (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U) < fibreEnergy M N Z A c r B)
    (hremove : |fibreEnergy M N Z A c r B -
        (∑ z ∈ goodMarks A B, markPair M N Z c r B detMark z.1 z.2).re| ≤
          (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-(U+1))) :
    (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-(U+1+1)) <
      ‖signedPairing (graphArcs s f J M N Z B ((log Y)^H) A)
        (bandV s) B ((log Y)^H) 1 c r‖ := by
  have hs : ∀ i p, p ∈ s i → 0 < p := fun i p hp => (hdata.hp i p hp).pos
  have h1 : 1 ≤ log Y := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hn := bandMu_one hdata.low
  have hq : 1/log Y ≤ (∏ i, (bandV s i)⁻¹)^2 := by
    refine (one_div_le_one_div_of_le (by positivity) hK).trans ?_
    rw [one_div,← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hdata.normalization _
  rw [signedPairing_sum,graphArcs_sum (bandV s) (bandMu s) hB hs hdata.prod (bandMu_eq hs) hcs,
    averageGap_eq]
  refine norm_price h1 (by positivity) hq ?_
  exact surviving_gap (by linarith) (by positivity) hbig hremove
    (padDet_bound hM hB hsmall hY hy hMN hc hr (by positivity) (bandMu_nn s) hn
      hdata.max hdata.hf hdata.price) (padModel_bound J f (bandMu_nn s) hn hW hmod)

end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section

def gapPower (A Q : ℝ) := fibreCost A Q+1+1
def longPower (A Q H : ℝ) := targetE (fibreCost A Q+1+1) H+3
def padPower (A Q H : ℝ) := fibreCost A Q+1+2*(1+longPower A Q H)+4

set_option maxHeartbeats 1600000 in
theorem eventual_graph_obstruction {A κ η σ ρ Q H : ℝ} (hA : 1 ≤ A)
    (hκ : (1:ℝ)/10 ≤ κ) (hκ₁ : κ < (1:ℝ)/5)
    (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ)
    (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hgap : κ < 1-ρ) (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N : ℕ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      ∀ T ⊆ range Nbands, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
      let H₀ := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H₀ α)‖ →
      let Z := roughCut ρ x
      let marks := markingProducts (localBands κ x) T
      ∃ (B : ℕ) (c r : ℕ → ℂ), 0 < B ∧ B ≤ x ∧ (sliceMarks marks B).Nonempty ∧ 8*B ≤ Z ∧
        (∀ a ∈ sliceMarks marks B, 2 ≤ a) ∧
        (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ log Y) ∧
        (∀ k, ¬ Rough (roughCut κ x) k → c k=0) ∧
        (∀ n ∉ longSet N Z, r n=0) ∧
        (∑ n ∈ longSet N Z, ‖r n‖^2) ≤ (N:ℝ)*(log Y)^2 ∧
        (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(longPower A Q H)) ∧
        ∀ e : Fin T.card ≃ ↥T, ∀ J : ℕ, (J:ℝ) ≤ log Y →
          let s := fun i => localBands κ x (e i)
          ∃ f : ℕ → Fin T.card → ℕ, PadData s f marks Y Z B J (padPower A Q H) ∧
            (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-(gapPower A Q)) <
              ‖signedPairing (graphArcs s f J M N Z B ((log Y)^H) marks)
                (bandV s) B ((log Y)^H) 1 c r‖ := by
  obtain ⟨_,_,W,_,hW⟩ := plateau_derivs
  have hu : 0 ≤ fibreCost A Q+1 := by unfold fibreCost rectCost; linarith
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : 0 < κ := by linarith
  have h1 : κ < 1 := by linarith
  filter_upwards [ht.eventually_ge_atTop 1024,eventually_ge_atTop (32:ℕ),
    ht.eventually_ge_atTop (((2:ℝ)^Nbands)^2),
    eventual_fibre_model_subset (W:=W) (Aψ:=1) hA hκ hκ₁ hη hη₁ hκσ hκρ hρ₁ hρσ hQ hu hH
      (by norm_num : (0:ℝ) ≤ 8) Nbands,
    eventually_coprime_removal h0 h1 Nbands (fibreCost A Q+1) (longPower A Q H),
    eventually_block_start (eventually_small_slice h0 h1 Nbands),
    eventually_block_start (eventually_slot_scale h0 h1 hgap hκρ Nbands 8),
    eventually_padData h0 hgap Nbands (padPower A Q H),eventually_short_above]
    with Y h1024 hy hK hm hr' hsmall hs hd hshort x X hx D flip M N hmn hnx hbox
      T hT hne α hα H₀ hbig Z marks
  obtain ⟨B,c,r,hB,hbx,hne',hc,hcs,hrs,he,hpt,hmod,henergy⟩ :=
    hm x X hx flip M N hmn hnx hbox T hT hne α hα hbig
  obtain ⟨hzz,hslot⟩ := hs x X hx
  obtain ⟨hz,ha⟩ := hslot T hT hne B hne'
  refine ⟨B,c,r,hB,hbx,hne',hz,ha,hc,hcs,hrs,he,hpt,?_⟩
  intro e J hj s
  obtain ⟨f,hdata⟩ := hd x X hx T hT e B J hj
  refine ⟨f,hdata,?_⟩
  have hM : 2 ≤ M := by
    have hu : 1 < (Y:ℝ)^((1:ℝ)/10) := Real.one_lt_rpow
      (by exact_mod_cast (show 1 < Y by omega)) (by norm_num)
    have : 1 < M := by exact_mod_cast hu.trans_le (hshort x X hx M hbox.1)
    omega
  have hrough : ∀ m, ¬ Rough Z m → c m=0 :=
    fun m hh => hcs m (fun h => hh (fun p hp hpm => hzz.trans_lt (h p hp hpm)))
  have hK' : ((2:ℝ)^T.card)^2 ≤ log Y := by
    have := (card_le_card hT).trans_eq (card_range Nbands)
    apply le_trans _ hK
    gcongr; norm_num
  have hhi := hbox.2.2.2.1
  have hlo := hbox.2.2.1
  exact pairing_large h1024 hy hK' hM hB ((hsmall x X hx T hT hne B hne').trans hlo)
    (hhi.trans (Nat.mul_le_mul_left 8 (hx.le.trans hx.end_le))) hc hrough hpt hW hdata hmod henergy
    (hr' x X hx T hT hne B M N Z hB hne' hM hhi hlo c r hc hpt)

end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ}

structure SignedBox (K : ℕ) where
  M : ℕ
  N : ℕ
  Z : ℕ
  B : ℕ
  D : ℝ
  s : Fin K → Finset ℕ
  f : ℕ → Fin K → ℕ
  A : Finset ℕ
  hM : 2 ≤ M
  hB : 0 < B
  hcut : 8*B ≤ Z
  hp : ∀ i p, p ∈ s i → p.Prime
  hsmall : ∀ i p, p ∈ s i → p ≤ Z
  ha : ∀ a ∈ sliceMarks A B, 2 ≤ a
  hf : ∀ a ∈ sliceMarks A B, ∀ i, f a i ∈ s i
  hprod : ∀ a ∈ sliceMarks A B, ∏ i, f a i = a

namespace SignedBox
variable (m : SignedBox K)

def E (J : ℕ) := graphArcs m.s m.f J m.M m.N m.Z m.B m.D m.A
def U (d : ℕ) := (d*m.B*m.M+1)/2
def H (d : ℕ) := 16*d*m.B
def slice (J d : ℕ) := (m.E J).filter fun u =>
  d ≤ (decodeSlot u).sharedProd ∧ (decodeSlot u).sharedProd < 2*d
def states (J d : ℕ) := vertices (m.slice J d)
def mat (J d : ℕ) := signedMatrix (m.slice J d) (bandV m.s) m.B m.D d
def slicePair (J d : ℕ) := signedPairing (m.slice J d) (bandV m.s) m.B m.D d
def fullPair (J : ℕ) := signedPairing (m.E J) (bandV m.s) m.B m.D 1
def sharedIndex (u : Arc K J) := Nat.log 2 (decodeSlot u).sharedProd
def occupied (J : ℕ) := (m.E J).image sharedIndex

theorem hU {d : ℕ} (hd : 0 < d) : 0 < m.U d := by
  have := Nat.mul_pos (Nat.mul_pos hd m.hB) (show 0 < m.M by have := m.hM; omega)
  unfold U; omega
theorem hH {d : ℕ} (hd : 0 < d) : 0 < m.H d := Nat.mul_pos (by positivity) m.hB
theorem positive (i : Fin K) (p : ℕ) (hp : p ∈ m.s i) : 0 < p := (m.hp i _ hp).pos
theorem shared_pos {u : Arc K J} (hu : u ∈ m.E J) : 0 < (decodeSlot u).sharedProd := by
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,k⟩,hy,rfl⟩ := mem_image.mp hu
  simp only [place,encodeArc,decodeSlot_arc]
  exact pad_pos m.positive (in_slotPackets.mp hy).1

theorem slice_index (J j : ℕ) :
    m.slice J (2^j) = (m.E J).filter (fun u => sharedIndex u = j) := by
  ext u
  rw [slice,mem_filter,mem_filter]
  unfold sharedIndex
  refine and_congr_right fun hu => ?_
  have hpos := m.shared_pos hu
  constructor
  · rintro ⟨hl,hr⟩
    exact Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [pow_succ,mul_comm];exact hr)
  · intro he
    rw [← he]
    exact ⟨Nat.pow_log_le_self 2 hpos.ne',by
      simpa only [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2)
        (decodeSlot u).sharedProd⟩

theorem reverse_slice {d : ℕ} {y : Arc K J} (hy : y ∈ m.slice J d) :
    flipArc y ∈ m.slice J d ∧ flipArc (flipArc y) = y := by
  obtain ⟨hy,hd⟩ := mem_filter.mp hy
  obtain ⟨h1,h2⟩ := flip_graphArcs hy
  refine ⟨mem_filter.mpr ⟨h1,?_⟩,h2⟩
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,k⟩,_,rfl⟩ := mem_image.mp hy
  simp only [place,encodeArc,decodeSlot_arc,flip_arc] at hd ⊢
  exact hd

theorem mat_star (J d : ℕ) (u v : PhysicalState K J) :
    m.mat J d u v = star (m.mat J d v u) := by
  unfold mat signedMatrix
  rw [star_sum]
  refine sum_bij' (fun k _ => back u k) (fun k _ => back v k) ?_ ?_ ?_ ?_ ?_
  · exact fun k hk => mem_options.mpr (m.reverse_slice (mem_options.mp hk)).1
  · exact fun k hk => mem_options.mpr (m.reverse_slice (mem_options.mp hk)).1
  · exact fun k hk => congrArg (fun y => y.2.2) (m.reverse_slice (mem_options.mp hk)).2
  · exact fun k hk => congrArg (fun y => y.2.2) (m.reverse_slice (mem_options.mp hk)).2
  · intro k hk
    exact (congrArg star (factor_reverse (bandV m.s) d m.hB m.positive m.hprod
      (mem_filter.mp (mem_options.mp hk)).1)).trans (star_star _) |>.symm

theorem arc_scale (d : ℕ) (hd : 0 < d) (c r : ℕ → ℂ) (u : Arc K J) :
    pairedArc (bandV m.s) m.B m.D 1 c r u =
      (d:ℂ)⁻¹ * pairedArc (bandV m.s) m.B m.D d c r u := by
  have h : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  apply mul_left_cancel₀ h
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  simp only [pairedArc,edgeFactor,slotPrefactor,
    Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_natCast,div_eq_mul_inv]
  ring

theorem fullPair_decomp (J : ℕ) (c r : ℕ → ℂ) :
    m.fullPair J c r = ∑ j ∈ m.occupied J, ((2^j : ℕ):ℂ)⁻¹*m.slicePair J (2^j) c r := by
  rw [fullPair,signedPairing_sum]
  have hmap : ∀ u ∈ m.E J, sharedIndex u ∈ m.occupied J := fun u _h => mem_image_of_mem _ _h
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro j _
  rw [← m.slice_index J j,slicePair,signedPairing_sum,mul_sum]
  exact sum_congr rfl fun u _ => m.arc_scale _ (by positivity) _ _ u

theorem source_mem {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.states J d) :
    ∃ v k, (u,v,k) ∈ m.slice J d := by
  rcases mem_union.mp hu with h|h
  · obtain ⟨⟨u,v,k⟩,he,rfl⟩ := mem_image.mp h; exact ⟨v,k,he⟩
  · obtain ⟨⟨u,v,k⟩,he,rfl⟩ := mem_image.mp h; exact ⟨u,back u k,(m.reverse_slice he).1⟩


end SignedBox
end
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real L5 CResidual L5Kernel TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : SignedBox K)

theorem active_mem {p : Pair} (hp : p ∈ liveRect m.M m.N m.Z) :
    m.M/2 < p.1 ∧ p.1 ≤ m.M ∧ m.N/2 < p.2 ∧ p.2 ≤ m.N ∧ Rough m.Z p.1 ∧ Rough m.Z p.2 := by
  obtain ⟨hp,h1⟩ := mem_filter.mp hp
  obtain ⟨hp,hq⟩ := mem_product.mp hp
  obtain ⟨hq,h2⟩ := mem_filter.mp hq
  exact ⟨(mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2,(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2,h1,h2⟩
theorem pad_coprime {z : Pad K J} (hz : z ∈ allPads m.s J)
    {u : ℕ} (hu : Rough m.Z u) : (padD z).Coprime u := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  have hj := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hz i) j
  have hpr := m.hp i _ hj
  exact hpr.coprime_iff_not_dvd.mpr (fun h => not_lt_of_ge (m.hsmall i _ hj) (hu _ hpr h))

theorem horizontal {D b d v : ℕ} (hD : d ≤ D ∧ D < 2*d) (hb : b ∈ sliceMarks m.A m.B)
    (hv : m.M/2 < v) (hv' : v ≤ m.M) :
    m.U d ≤ D*b*v ∧ D*b*v ≤ 16*m.U d := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hD.1 (mem_filter.mp hb).2.1)
    (show m.M ≤ 2*v by omega)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hD.2.le (mem_filter.mp hb).2.2) hv'
  rw [show D*b*(2*v) = 2*(D*b*v) by ring] at h₁
  rw [show 2*d*(4*m.B)*m.M = 8*(d*m.B*m.M) by ring] at h₂
  unfold U
  omega

structure VertexFacts (m : SignedBox K) (d : ℕ) (u : PhysicalState K J) : Prop where
  state : PhysicalWalk.StateBounds (m.U d) m.Z u
  nonneg : 0 ≤ u.1.1 ∧ 0 ≤ u.1.2
  horiz : m.U d ≤ u.1.1.natAbs ∧ u.1.1.natAbs ≤ 16*m.U d
  vert : m.N/2 < u.1.2.natAbs ∧ u.1.2.natAbs ≤ m.N
  label : ∀ i j, u.2 i j ∈ m.s i
  factor : ∃ n, m.M/2 < n ∧ n ≤ m.M ∧ Rough m.Z n ∧
    u.1.1.natAbs = MarkBox.labelProdAt u*n
  long : Rough m.Z u.1.2.natAbs

theorem vertexFacts {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.states J d) :
    VertexFacts m d u := by
  obtain ⟨v,k,h⟩ := m.source_mem hu
  obtain ⟨hh,hd⟩ := mem_filter.mp h
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,i⟩,hy,he⟩ := mem_image.mp hh
  have heq := congrArg Prod.fst he
  change srcState (slot m.f a b z i) p q = u at heq
  rw [← heq]
  rw [← he] at hd
  simp only [place,encodeArc,decodeSlot_arc] at hd
  change d ≤ padD z ∧ padD z < 2*d at hd
  obtain ⟨hz,hab,hpq⟩ := in_slotPackets.mp hy
  obtain ⟨hab,hg⟩ := mem_retained.mp hab
  obtain ⟨hab,hc⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hpq,ht⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hpl,hpu,_,_,hpr,hpn⟩ := m.active_mem hp
  obtain ⟨_,_,hql,hqu,_,hqn⟩ := m.active_mem hq
  have hu' := edge_primitive m.hB (by decide : 4 ≤ 8) (mem_filter.mp ha).2.2
    (mem_filter.mp hb).2.2 (by simpa using plateau_zero) (r:=q.1) ht
    (m.ha a ha) m.hcut hc hpr hpn hqn (m.pad_coprime hz hpn) (m.pad_coprime hz hqn)
  have hh' := m.horizontal hd hb hpl hpu
  have hpa := m.hprod a ha
  have hpb := m.hprod b hb
  have hvo := slot_valid m.s m.f i (m.hf a ha) (m.hf b hb) hpa hpb m.hp hc hz hg
  let e := slot m.f a b z i
  have hl : ∀ j l, e.src j l ∈ m.s j :=
    fun j l => ((e.valid_iff_src _).mp hvo j).2.1 l
  have he₁ : e.srcProd = padD z*b := (slot_products m.f z i hpa hpb).1
  have hpos : (srcState e p q).1.1 = ((padD z*b*p.1 : ℕ):ℤ) := by
    simp only [srcState,he₁,Nat.cast_mul]
  change VertexFacts m d (srcState e p q)
  constructor
  · constructor
    · rw [hpos]; exact_mod_cast hh'
    · rw [hpos]; exact hu'.2.1.isCoprime
    · exact fun j l => ⟨m.positive j _ (hl j l),m.hsmall j _ (hl j l)⟩
  · rw [hpos]; exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩
  · rw [hpos,Int.natAbs_natCast]; exact hh'
  · exact ⟨hql,hqu⟩
  · exact hl
  · refine ⟨p.1,hpl,hpu,hpr,?_⟩
    rw [hpos,Int.natAbs_natCast,← he₁]
    rfl
  · exact hqn
end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real L5 CResidual L5Kernel TransitionMarkFibre D2 D5
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : SignedBox K)

theorem stepBounds {d : ℕ} {u v : PhysicalState K J} {k : PhysicalChoice K J}
    (h : k ∈ options (m.slice J d) u v) :
    PhysicalWalk.StepBounds (m.H d) m.Z u v k := by
  obtain ⟨hh,hd⟩ := mem_filter.mp (mem_options.mp h)
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,i⟩,hy,he⟩ := mem_image.mp hh
  have hu := congrArg Prod.fst he
  have hv := congrArg (fun y : Arc K J => y.2.1) he
  have hk := congrArg (fun y : Arc K J => y.2.2) he
  change srcState (slot m.f a b z i) p q = u at hu
  change dstState (slot m.f a b z i) p q = v at hv
  change choice (slot m.f a b z i) = k at hk
  rw [← hu,← hv,← hk]
  rw [← he] at hd
  simp only [place,encodeArc,decodeSlot_arc] at hd
  change d ≤ padD z ∧ padD z < 2*d at hd
  obtain ⟨_,hab,hpq⟩ := in_slotPackets.mp hy
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_retained.mp hab).1).1
  obtain ⟨hs,ht⟩ := slot_products m.f z i (m.hprod a ha) (m.hprod b hb)
  refine ⟨?_,fun j => ⟨m.positive j _ (m.hf a ha j),m.hsmall j _ (m.hf a ha j)⟩⟩
  have hl := slotEdge_small m.hB (by decide : 4 ≤ 8) (mem_filter.mp ha).2.2
    (mem_filter.mp hb).2.2 (by simpa using plateau_zero) (mem_filter.mp hpq).2
  have hbound : (L5Kernel.det (firstLift (padD z) b p q) (firstLift (padD z) a q p)).natAbs ≤
      m.H d := by
    rw [lift_det,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hd.2.le hl).trans_eq (by unfold H; ring)
  have hdet : crossV (srcState (slot m.f a b z i) p q).1 (dstState (slot m.f a b z i) p q).1 =
      L5Kernel.det (firstLift (padD z) b p q) (firstLift (padD z) a q p) := by
    simp only [srcState,dstState,crossV,L5Kernel.det,firstLift,hs,ht,Nat.cast_mul]
  rw [hdet,← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast hbound

theorem update (J d : ℕ) : PhysicalWalk.RespectsLists (options (m.slice J d)) := by
  intro u v k hk j
  obtain ⟨hh,_⟩ := mem_filter.mp (mem_options.mp hk)
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,i⟩,_,he⟩ := mem_image.mp hh
  have hu := congrArg Prod.fst he
  have hv := congrArg (fun y : Arc K J => y.2.1) he
  have hk' := congrArg (fun y : Arc K J => y.2.2) he
  change srcState (slot m.f a b z i) p q = u at hu
  change dstState (slot m.f a b z i) p q = v at hv
  change choice (slot m.f a b z i) = k at hk'
  rw [← hu,← hv,← hk']
  change (slot m.f a b z i).dst j = Function.update ((slot m.f a b z i).src j) _ _
  rw [SlotOp.dst_eq_update]
  rfl



end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real L5 CResidual L5Kernel TransitionMarkFibre D2 D5
open MarkBox (labelProdAt posNat posNat_inj restore restore_posNat weight_nonneg)
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : SignedBox K)
theorem allsmall {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.states J d)
    {n : ℕ} (hn : Rough m.Z n) : (labelProdAt u).Coprime n := by
  have h := m.vertexFacts hu
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  have hp := m.hp i _ (h.label i j)
  exact hp.coprime_iff_not_dvd.mpr (fun he => not_lt_of_ge (m.hsmall i _ (h.label i j)) (hn _ hp he))

theorem labelPos {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.states J d) :
    0 < labelProdAt u := by
  have h := (m.vertexFacts hu).label
  exact prod_pos fun i _ => prod_pos fun j _ => m.positive i _ (h i j)

theorem label_unique {d : ℕ} {u v : PhysicalState K J}
    (hu : u ∈ m.states J d) (hv : v ∈ m.states J d) (he : u.1 = v.1) :
    labelProdAt u = labelProdAt v := by
  obtain ⟨a,_,_,ha,h₁⟩ := (m.vertexFacts hu).factor
  obtain ⟨b,_,_,hb,h₂⟩ := (m.vertexFacts hv).factor
  rw [he,h₂] at h₁
  apply Nat.dvd_antisymm
  · apply (m.allsmall hu hb).dvd_of_dvd_mul_right
    rw [h₁]
    exact dvd_mul_right _ _
  · apply (m.allsmall hv ha).dvd_of_dvd_mul_right
    rw [← h₁]
    exact dvd_mul_right _ _

def endpoint (J d : ℕ) (c r : ℕ → ℂ) (p : Point) : ℂ :=
  if h : ∃ u ∈ m.states J d, u.1 = p then coeffAt c r (Classical.choose h) else 0

theorem endpoint_eq {d : ℕ} (c r : ℕ → ℂ) {u : PhysicalState K J}
    (hu : u ∈ m.states J d) :
    m.endpoint J d c r u.1 = coeffAt c r u := by
  have h : ∃ v ∈ m.states J d, v.1 = u.1 := ⟨u,hu,rfl⟩
  rw [endpoint,dite_eq_left h]
  obtain ⟨hv,he⟩ := Classical.choose_spec h
  have heG := m.label_unique hv hu he
  unfold labelProdAt at heG
  unfold coeffAt
  rw [he,heG]

def endpoints (u : PhysicalState K J) : Pair := (u.1.1.natAbs/labelProdAt u,u.1.2.natAbs)
theorem endpoints_mem {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.states J d) :
    endpoints u ∈ fibreSet m.M m.N m.Z := by
  have h := m.vertexFacts hu
  obtain ⟨k,hlo,hhi,_,he⟩ := h.factor
  unfold endpoints
  rw [he,Nat.mul_div_cancel_left _ (m.labelPos hu)]
  exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,mem_filter.mpr ⟨mem_Ioc.mpr h.vert,h.long⟩⟩

theorem endpoint_bound {d : ℕ} {c r : ℕ → ℂ} {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hc : ∀ n ∈ Ioc (m.M/2) m.M, ‖c n‖ ≤ C) (hr : ∀ n ∈ longSet m.N m.Z, ‖r n‖ ≤ E)
    (p : Point) : ‖m.endpoint J d c r p‖ ≤ C*E := by
  unfold endpoint
  split
  · rename_i h
    obtain ⟨hv,_⟩ := Classical.choose_spec h
    obtain ⟨hm,hn⟩ := mem_product.mp (m.endpoints_mem hv)
    simp only [coeffAt,norm_mul,norm_star]
    exact mul_le_mul (hc _ hm) (hr _ hn) (norm_nonneg _) hC
  · rw [norm_zero]; positivity

theorem position_pair (J d : ℕ) (c r : ℕ → ℂ) :
    m.slicePair J d c r =
      D7.wpair (m.states J d) (fun _ => statePrefactor (bandV m.s) J)
        (fun u => m.endpoint J d c r u.1)
        (D7.applyKernel (m.states J d) (m.mat J d)
          (fun u => m.endpoint J d c r u.1)) := by
  unfold slicePair signedPairing D7.wpair D7.applyKernel
  dsimp only
  apply sum_congr rfl
  intro u hu
  rw [m.endpoint_eq c r hu]
  apply congrArg (fun z : ℂ => ((statePrefactor (bandV m.s) J:ℝ):ℂ) * star (coeffAt c r u) * z)
  apply sum_congr rfl
  intro v hv
  rw [m.endpoint_eq c r hv]
  rfl

theorem endpoints_inj {d : ℕ} (z : Pad K (J+1)) :
    Set.InjOn (endpoints (K:=K) (J:=J)) (↑((m.states J d).filter (fun u => u.2 = z))) := by
  intro u hu v hv he
  obtain ⟨hu,hz⟩ := mem_filter.mp hu
  obtain ⟨hv,hz'⟩ := mem_filter.mp hv
  have hl : labelProdAt u = labelProdAt v := by unfold labelProdAt; rw [hz,hz']
  obtain ⟨k,_,_,_,hk⟩ := (m.vertexFacts hu).factor
  obtain ⟨l,_,_,_,hl'⟩ := (m.vertexFacts hv).factor
  have e : u.1.1.natAbs/labelProdAt u = v.1.1.natAbs/labelProdAt v := congrArg Prod.fst he
  rw [hk,hl',Nat.mul_div_cancel_left _ (m.labelPos hu),Nat.mul_div_cancel_left _ (m.labelPos hv)] at e
  refine Prod.ext (posNat_inj (m.vertexFacts hu).nonneg (m.vertexFacts hv).nonneg ?_)
    (hz.trans hz'.symm)
  exact Prod.ext (show u.1.1.natAbs=v.1.1.natAbs by rw [hk,hl',hl,e]) (show u.1.2.natAbs = v.1.2.natAbs from congrArg Prod.snd he)
end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real L5 CResidual L5Kernel TransitionMarkFibre D2 D5
open MarkBox (labelProdAt posNat posNat_inj restore restore_posNat weight_nonneg)
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : SignedBox K)

theorem z_upper {d : ℕ} (z : Pad K (J+1))
    (hz : ∃ u ∈ m.states J d, u.2=z) :
    padD z ≤ 8*d*m.B := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,k,h⟩ := m.source_mem hu
  obtain ⟨hh,hd⟩ := mem_filter.mp h
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,i⟩,hy,he⟩ := mem_image.mp hh
  have heq := congrArg Prod.fst he
  change srcState (slot m.f a b z i) p q = u at heq
  rw [← heq]
  rw [← he] at hd
  simp only [place,encodeArc,decodeSlot_arc] at hd
  change d ≤ padD z ∧ padD z < 2*d at hd
  obtain ⟨_,hab,_⟩ := in_slotPackets.mp hy
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_retained.mp hab).1).1
  change (slot m.f a b z i).srcProd ≤ _
  rw [(slot_products m.f z i (m.hprod _ ha) (m.hprod _ hb)).1]
  exact (Nat.mul_le_mul hd.2.le (mem_filter.mp hb).2.2).trans_eq (by ring)

theorem band_nonneg (i : Fin K) : 0 ≤ bandV m.s i := by unfold bandV; positivity

theorem fibre_mass {c r : ℕ → ℂ} {L : ℝ} (_hL : 0 ≤ L)
    (hc : ∀ k ∈ Ioc (m.M/2) m.M, ‖c k‖ ≤ L)
    (hr : ∑ n ∈ longSet m.N m.Z, ‖r n‖^2 ≤ (m.N:ℝ)*L^2) :
    (∑ p ∈ fibreSet m.M m.N m.Z, ‖c p.1‖^2 * ‖r p.2‖^2) ≤ ((m.M*m.N:ℕ):ℝ)*L^4 := by
  rw [fibreSet,sum_product]
  simp_rw [← mul_sum]
  rw [← sum_mul]
  have hcm : (∑ i ∈ Ioc (m.M/2) m.M, ‖c i‖^2) ≤ m.M*L^2 := by
    refine (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2)).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (sq_nonneg _)
  exact (mul_le_mul hcm hr (by positivity) (by positivity)).trans_eq (by push_cast;ring)

def mass (J d : ℕ) (c r : ℕ → ℂ) := D7.energy (m.states J d)
  (fun _ => statePrefactor (bandV m.s) J) (fun u => m.endpoint J d c r u.1)

theorem mass_bound (J d : ℕ) {c r : ℕ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ i, 1/4 ≤ bandV m.s i)
    (hc : ∀ k ∈ Ioc (m.M/2) m.M, ‖c k‖ ≤ L)
    (hr : ∑ n ∈ longSet m.N m.Z, ‖r n‖^2 ≤ (m.N:ℝ)*L^2) :
    m.mass J d c r ≤ (8*(d:ℝ)*m.B)*(((m.M*m.N:ℕ):ℝ)*L^4) := by
  have hmap : ∀ u ∈ m.states J d, u.2 ∈ allPads m.s (J+1) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (m.vertexFacts hu |>.label i)
  unfold mass D7.energy
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) hmap]
  let Q := (8*(d:ℝ)*m.B)*(((m.M*m.N:ℕ):ℝ)*L^4)
  refine (sum_le_sum (g:=fun z => padW (bandMu m.s) z * Q) ?_).trans_eq ?_
  · intro z hz
    by_cases hu : ∃ u ∈ m.states J d, u.2=z
    · have hw : statePrefactor (bandV m.s) J = (padD z:ℝ) * padW (bandMu m.s) z :=
        (pad_density m.s (bandMu m.s) (bandV m.s) (bandMu_eq m.positive) hz).symm
      have hz' : (padD z:ℝ) ≤ 8*(d:ℝ)*m.B := by exact_mod_cast m.z_upper z hu
      have hpos := padW_nn (bandMu_nn m.s) z
      rw [← mul_sum,hw]
      have hf : (∑ u ∈ (m.states J d).filter (fun u => u.2=z), ‖m.endpoint J d c r u.1‖^2)
          ≤ ((m.M*m.N:ℕ):ℝ)*L^4 := by
        refine le_trans ?_ (m.fibre_mass hL hc hr)
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
          (s:=((m.states J d).filter (fun u => u.2=z)).image endpoints)
          (by intro p hp; obtain ⟨u,hu,rfl⟩ := mem_image.mp hp; exact m.endpoints_mem (mem_filter.mp hu).1)
          (fun _ _ _ => by positivity))
        rw [sum_image (m.endpoints_inj z)]
        apply le_of_eq
        apply sum_congr rfl
        intro u hu'
        rw [m.endpoint_eq c r (mem_filter.mp hu').1,coeffAt,norm_mul,norm_star,mul_pow]
        rfl
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hz' hpos) hf (by positivity) (by positivity)).trans_eq ?_
      unfold Q; ring
    · have he : (m.states J d).filter (fun u => u.2=z) = ∅ := by
        ext u; simp only [mem_filter,notMem_empty,iff_false]; exact fun h => hu ⟨u,h⟩
      rw [he,sum_empty]
      exact mul_nonneg (padW_nn (bandMu_nn m.s) z) (by unfold Q; positivity)
  · rw [← sum_mul,padW_total _ (bandMu_one hv),one_mul]

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real L5 CResidual L5Kernel TransitionMarkFibre D2 D5
open MarkBox (labelProdAt posNat posNat_inj restore restore_posNat weight_nonneg)
open scoped Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : SignedBox K)

def positions (J d : ℕ) := (m.states J d).image Prod.fst
def width (d : ℕ) : ℝ := (m.H d:ℝ)/(m.U d:ℝ)^2
def slope (u : Point) : ℝ := (u.2.natAbs:ℝ)/(u.1.natAbs:ℝ)
def seg (d : ℕ) (u : Point) : ℤ := ⌊slope u/m.width d⌋
def segments (J d : ℕ) := (m.positions J d).image (m.seg d)
def segBudget (d : ℕ) := (2*16^2*m.H d+1)*(16+1)

theorem positions_nonneg {J d : ℕ} {p : Point} (hp : p ∈ m.positions J d) :
    0 ≤ p.1 ∧ 0 ≤ p.2 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact (m.vertexFacts hu).nonneg

theorem seg_card (J : ℕ) {d : ℕ} (hd : 0 < d) (j : ℤ) :
    ((m.positions J d).filter (fun p => m.seg d p = j)).card ≤ m.segBudget d := by
  let T := (m.positions J d).filter (fun p => m.seg d p = j)
  have hin : Set.InjOn posNat (↑T) :=
    fun _ hp _ hq h => posNat_inj (m.positions_nonneg (mem_filter.mp hp).1)
      (m.positions_nonneg (mem_filter.mp hq).1) h
  change T.card ≤ _
  rw [← card_image_of_injOn hin]
  apply D7.slope_segment_uniform_card (C := 16) (H := m.H d) (m.hU hd)
    (T.image posNat) ((j:ℝ)*m.width d)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨u,hu,he⟩ := mem_image.mp (mem_filter.mp hq).1
    have h := m.vertexFacts hu
    apply Nat.isCoprime_iff_coprime.mp
    rw [← he]
    exact (show IsCoprime (restore (posNat u.1)).1 (restore (posNat u.1)).2 by
      rw [restore_posNat h.nonneg]; exact h.state.primitive)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq₀,heq⟩ := mem_filter.mp hq
    obtain ⟨u,hu,he⟩ := mem_image.mp hq₀
    have h := (m.vertexFacts hu).horiz
    rw [he] at h
    have hδ : 0 < m.width d := div_pos (Nat.cast_pos.mpr (m.hH hd))
      (pow_pos (Nat.cast_pos.mpr (m.hU hd)) _)
    refine ⟨h.1,h.2,?_,?_⟩
    · change (j:ℝ) * m.width d ≤ slope q
      rw [← heq]
      exact (le_div_iff₀ hδ).mp (Int.floor_le _)
    · change slope q ≤ (j:ℝ)*m.width d + m.width d
      rw [← heq,← add_one_mul]
      exact ((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)).le

theorem seg_edge {d : ℕ} (hd : 0 < d) {u v : PhysicalState K J}
    (hu : u ∈ m.states J d) (hv : v ∈ m.states J d)
    {k : PhysicalChoice K J} (hk : k ∈ options (m.slice J d) u v) :
    |m.seg d v.1 - m.seg d u.1| ≤ 2 := by
  have h₁ := m.vertexFacts hu
  have h₂ := m.vertexFacts hv
  have hdet := (m.stepBounds hk).det
  have hi : |crossV u.1 v.1| ≤ (m.H d:ℤ) := by exact_mod_cast hdet
  refine D7.determinant_band_implies_segment_band (C := 1) (m.hU hd) (m.hH hd)
    (posNat u.1) (posNat v.1) h₁.horiz.1 h₂.horiz.1 ?_
  change |crossV (restore (posNat u.1)) (restore (posNat v.1))| ≤ ((1:ℕ):ℤ) * m.H d
  rw [restore_posNat h₁.nonneg, restore_posNat h₂.nonneg,Nat.cast_one,one_mul]
  exact hi

theorem seg_overlap (J d : ℕ) (p : Point) :
    ((m.segments J d).filter fun j => |j - m.seg d p| ≤ 2).card ≤ 5 := by
  have hs : ((m.segments J d).filter fun j => |j - m.seg d p| ≤ 2) ⊆
      Icc (m.seg d p-2) (m.seg d p+2) := by
    intro j hj
    have h := abs_le.mp (mem_filter.mp hj).2
    exact mem_Icc.mpr (by omega)
  refine (card_le_card hs).trans ?_
  rw [Int.card_Icc]
  omega

def posEnergy (J d R : ℕ) :=
  ∑ p ∈ m.positions J d, D7.energy (m.states J d) (fun _ => statePrefactor (bandV m.s) J)
    ((D7.applyKernel (m.states J d) (m.mat J d))^[R] (D7.positionIndicator Prod.fst p))

theorem detailed (J d : ℕ) (u : PhysicalState K J) (_ : u ∈ m.states J d)
    (v : PhysicalState K J) (_ : v ∈ m.states J d) :
    ((statePrefactor (bandV m.s) J:ℝ):ℂ) * m.mat J d u v =
      ((statePrefactor (bandV m.s) J:ℝ):ℂ) * star (m.mat J d v u) := by
  rw [m.mat_star J d u v]

theorem pair_trace (J : ℕ) {d R : ℕ} (hd : 0 < d) (hR : 2 ≤ R)
    {c r : ℕ → ℂ} {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hc : ∀ n ∈ Ioc (m.M/2) m.M, ‖c n‖ ≤ C) (hr : ∀ n ∈ longSet m.N m.Z, ‖r n‖ ≤ E) :
    let W := m.mass J d c r
    ‖m.slicePair J d c r‖ ^ 2 ≤ 5 * W *
      (W ^ (1 - (1:ℝ)/R) *
        (((m.segBudget d:ℝ)*(C*E)^2 * m.posEnergy J d R) ^ ((1:ℝ)/R))) := by
  rw [m.position_pair]
  have hband : ∀ u ∈ m.states J d, ∀ v ∈ m.states J d,
      ¬ |m.seg d v.1 - m.seg d u.1| ≤ 2 → m.mat J d u v = 0 := by
    intro u hu v hv h
    exact sum_eq_zero fun k hk => (h (m.seg_edge hd hu hv hk)).elim
  have ht := D7.weighted_position_trace_pairing_sq (m.states J d)
    (m.positions J d) (m.segments J d) (m.mat J d) (fun _ => statePrefactor (bandV m.s) J)
    Prod.fst (m.seg d) (fun j k => |j-k| ≤ 2)
    (fun _ _ => weight_nonneg J m.band_nonneg) (fun _ h => mem_image_of_mem _ h)
    (fun _ h => mem_image_of_mem _ h) hband (m.detailed J d)
    (m.endpoint J d c r) 5 R hR (fun u _ => m.seg_overlap J d u.1)
    (C*E) (m.segBudget d) (by positivity) (Nat.cast_nonneg _)
    (fun p _ => m.endpoint_bound hC hE hc hr p)
    (fun j _ => Nat.cast_le.mpr (m.seg_card J hd j))
  simpa only [Nat.cast_ofNat,posEnergy,mass] using ht

theorem energy_trace (J d R : ℕ) :
    (m.posEnergy J d R:ℂ) =
    ∑ p ∈ m.positions J d, D7.wpair (m.states J d) (fun _ => statePrefactor (bandV m.s) J)
      (D7.positionIndicator Prod.fst p) ((D7.applyKernel (m.states J d) (m.mat J d))^[2*R]
        (D7.positionIndicator Prod.fst p)) := by
  rw [posEnergy,Complex.ofReal_sum]
  exact sum_congr rfl fun p _ =>
    (D7.even_position_pair_energy (m.states J d) (m.mat J d)
      (fun _ => statePrefactor (bandV m.s) J) Prod.fst R (m.detailed J d) p).symm


end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.Walk
open Finset TransitionMarkFibre D2 D5 D5.PhysicalWalk
open scoped Classical ComplexConjugate
noncomputable section
variable {K J n : ℕ}
private def entry (l : List (Entry K J)) (j : ℕ) : Entry K J :=
  l.getD j (((0, 0), fun _ _ => 0), fun _ => (0, 0))

private def state (s : PhysicalState K J) (l : List (Entry K J)) : ℕ → PhysicalState K J
  | 0 => s
  | j + 1 => (entry l j).1

private theorem state_cons (s : PhysicalState K J) (x : Entry K J)
    (l : List (Entry K J)) (j : ℕ) :
    state s (x :: l) (j + 1) = state x.1 l j := by
  cases j <;> simp only [state, entry, List.getD_cons_zero, List.getD_cons_succ]

variable {states : Finset (PhysicalState K J)}
variable {choices : PhysicalState K J → PhysicalState K J → Finset (PhysicalChoice K J)}

private theorem step {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) {j : ℕ} (hj : j < l.length) :
    state s l (j + 1) ∈ states ∧ (entry l j).2 ∈ choices (state s l j) (state s l (j + 1)) := by
  induction l generalizing s j with
  | nil => simp at hj
  | cons x l ih =>
    obtain ⟨u, k⟩ := x
    obtain ⟨hu, hk, hl⟩ := hl
    cases j with
    | zero => simpa only [state, entry, List.getD_cons_zero] using And.intro hu hk
    | succ j =>
      have hj' : j < l.length := Nat.lt_of_succ_lt_succ hj
      simpa only [state_cons, entry, List.getD_cons_succ] using ih hl hj'

private theorem last {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) : state s l l.length = t := by
  induction l generalizing s with
  | nil => exact hl
  | cons x l ih =>
    obtain ⟨u, k⟩ := x
    rw [List.length_cons, state_cons]
    exact ih hl.2.2

private theorem pos_path (s : PhysicalState K J) (l : List (Entry K J))
    {j : ℕ} (hj : j ≤ n) : (path n s l).pos j = (state s l j).1 := by
  cases j with
  | zero => rfl
  | succ j => simp only [PhysicalPath.pos, dite_eq_left (show j < n by omega), path, state]; rfl

private theorem labels_path (hupdate : RespectsLists choices)
    {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) (hlen : l.length = n) :
    ∀ j ≤ n, (path n s l).labels j = (state s l j).2 := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < n := hj
    have h := hupdate _ _ _ (step hl (show j < l.length by omega)).2
    funext i m
    have hchange :
        (path n s l).data.changes ⟨j, hj'⟩ = (entry l j).2 := rfl
    have hval := congrFun (h i) m
    rw [Function.update_apply] at hval
    simp only [PhysicalPath.labels, dite_eq_left hj', hchange, ih hj'.le]
    exact hval.symm


private theorem prod_walk (E : PhysicalState K J → PhysicalState K J → PhysicalChoice K J → ℂ)
    (s : PhysicalState K J) (l : List (Entry K J)) :
    Slots.pathProd E s l = ∏ j : Fin l.length,
      E (state s l j.val) (state s l (j.val + 1)) (entry l j.val).2 := by
  induction l generalizing s with
  | nil => simp [Slots.pathProd]
  | cons x l ih =>
    obtain ⟨t, k⟩ := x
    rw [Slots.pathProd, List.length_cons, Fin.prod_univ_succ, ih]
    change E s t k * (∏ j : Fin l.length, _) =
      E s t k * (∏ j : Fin l.length,
        E (state s ((t, k) :: l) (j.val + 1)) (state s ((t, k) :: l) (j.val + 1 + 1))
          (entry ((t, k) :: l) (j.val + 1)).2)
    congr 1
    apply prod_congr rfl
    intro j _
    simp only [state_cons, entry, List.getD_cons_succ]

private theorem mem_closedWalks {x : WalkIndex K J} (hx : x ∈ closedWalks states choices n) :
    x.1 ∈ states ∧ x.2.1 ∈ states ∧ x.2.1.1 = x.1.1 ∧
      x.2.2.length = n ∧ Slots.legal states choices x.1 x.2.1 x.2.2 := by
  classical
  obtain ⟨hs, ht, hl⟩ := (show x.1 ∈ states ∧
    x.2.1 ∈ (states.filter fun t : PhysicalState K J => t.1 = x.1.1) ∧
    x.2.2 ∈ Slots.walks states choices n x.1 x.2.1 by simpa only [closedWalks, mem_sigma] using hx)
  obtain ⟨ht, hp⟩ := mem_filter.mp ht
  exact ⟨hs, ht, hp, (Slots.mem_walks states choices n _ _ _).mp hl⟩

private theorem indexedPath_inj (hupdate : RespectsLists choices) :
    Set.InjOn (indexedPath (K := K) (J := J) n) (closedWalks states choices n) := by
  rintro ⟨s, t, l⟩ hx ⟨s', t', l'⟩ hy hq
  obtain ⟨_, _, _, hlen, hlegal⟩ := mem_closedWalks hx
  obtain ⟨_, _, _, hlen', hlegal'⟩ := mem_closedWalks hy
  change l.length = n at hlen
  change l'.length = n at hlen'
  have hs : s = s' := Prod.ext (congrArg PhysicalPath.start hq)
    (congrArg (fun q => q.data.initial) hq)
  subst s'
  have hl : l = l' := by
    refine List.ext_getElem (hlen.trans hlen'.symm) (fun j hj hj' => ?_)
    have hjn : j < n := by omega
    have he : entry l j = entry l' j := by
      apply Prod.ext
      · apply Prod.ext
        · exact congrArg (fun q => q.data.cols ⟨j, hjn⟩) hq
        · have he := congrArg (fun q => q.labels (j + 1)) hq
          change (path n s l).labels (j + 1) = (path n s l').labels (j + 1) at he
          rw [labels_path hupdate hlegal hlen _ hjn, labels_path hupdate hlegal' hlen' _ hjn] at he
          exact he
      · exact congrArg (fun q => q.data.changes ⟨j, hjn⟩) hq
    simpa only [entry, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] using he
  subst l'
  have ht : t = t' := (last hlegal).symm.trans (last hlegal')
  subst t'
  rfl


def pathWeight (V : Fin K → ℝ) (F : Arc K J → ℂ) (q : PhysicalPath n K (J+1)) :=
  ((statePrefactor V J:ℝ):ℂ) * ∏ j : Fin n,
    F (stateAt q j.val,stateAt q (j.val+1),q.data.changes j)

theorem pathWeight_eq (hupdate : RespectsLists choices)
    {s t : PhysicalState K J} {l : List (Entry K J)}
    (hl : Slots.legal states choices s t l) (hlen : l.length = n)
    (V : Fin K → ℝ) (F : Arc K J → ℂ) :
    pathWeight V F (path n s l) =
      ((statePrefactor V J : ℝ) : ℂ) * Slots.pathProd (fun u v k => F (u,v,k)) s l := by
  subst n
  rw [pathWeight,prod_walk]
  congr 1
  apply prod_congr rfl
  intro j _
  have he (i : ℕ) (hi : i ≤ l.length) : stateAt (path l.length s l) i = state s l i :=
    Prod.ext (pos_path s l hi) (labels_path hupdate hl rfl i hi)
  rw [he _ j.isLt.le,he _ j.isLt]
  rfl

theorem sum_matrix_signed (hupdate : RespectsLists choices)
    (V : Fin K → ℝ) (F : Arc K J → ℂ) (n : ℕ) :
    ∑ p ∈ states.image Prod.fst,
      D7.wpair states (fun _ => statePrefactor V J) (D7.positionIndicator Prod.fst p)
        ((D7.applyKernel states (Slots.matrix choices (fun u v k => F (u,v,k))))^[n]
          (D7.positionIndicator Prod.fst p)) =
      ∑ q ∈ paths states choices n, pathWeight V F q := by
  calc
    _ = ∑ p ∈ states.image Prod.fst, ∑ s ∈ states with s.1 = p,
        ∑ t ∈ states with t.1 = s.1, ∑ l ∈ Slots.walks states choices n s t,
          ((statePrefactor V J : ℝ) : ℂ) * Slots.pathProd (fun u v k => F (u,v,k)) s l := by
      simp only [Slots.position_paths]
      refine sum_congr rfl fun p _ => sum_congr rfl fun s hs => ?_
      rw [(mem_filter.mp hs).2]
    _ = _ := by
      rw [sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem Prod.fst hs)]
      rw [paths, sum_image (indexedPath_inj hupdate)]
      simp only [closedWalks, sum_sigma]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => sum_congr rfl fun l hl => ?_
      have hlegal := (Slots.mem_walks states choices n s t l).mp hl
      exact (pathWeight_eq hupdate hlegal.2 hlegal.1 V F).symm

end
end SmoothPred.L5Box.Walk

end


section
namespace SmoothPred.L5Box.Walk
open Finset TransitionMarkFibre D2 D5 D5.PhysicalWalk L5 CResidual CResidual.C5 L5Kernel C4Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {K J n W P : ℕ}

theorem det_place {p s : Point} (h : canonical p s) (u v : Point) :
    L5Kernel.det (D5.place p s u) (D5.place p s v) = L5Kernel.det u v := by
  have e := h.1
  unfold unitRow at e
  simp only [L5Kernel.det,D5.place]
  linear_combination (u.1*v.2-v.1*u.2)*e

def codeFactor (V : Fin K → ℝ) (B : ℕ) (D d : ℝ) (x : Code n W K (J+1) P) (j : Fin n) : ℂ :=
  let e := codeOp x j
  ((slotPrefactor V (d/e.sharedProd) J : ℝ) : ℂ) *
    (tent ((e.oldProd:ℝ)/B) : ℂ) * (tent ((e.newProd:ℝ)/B) : ℂ) *
    L5Kernel.entry (majorSet B D) (fun t => plateau ((t:ℝ)/B))
      (L5Kernel.det (vertex x j.val) (vertex x (j.val+1)) / (e.sharedProd:ℤ)) e.oldProd e.newProd

def codeWeight (V : Fin K → ℝ) (B : ℕ) (D d : ℝ) (x : Code n W K (J+1) P) : ℂ :=
  ((statePrefactor V J:ℝ):ℂ) * ∏ j : Fin n, codeFactor V B D d x j

open PhysicalPath in
theorem pathWeight_code (x : Index n W K (J+1) P) (V : Fin K → ℝ) (B : ℕ) (D d : ℝ)
    (h : canonical (startOf x.2.1 x.2.2) (complementOf x.2.1 x.2.2)) :
    pathWeight V (edgeFactor V B D d) (fromIndex x) = codeWeight V B D d x.1 := by
  unfold pathWeight codeWeight
  apply congrArg (fun z : ℂ => ((statePrefactor V J : ℝ) : ℂ) * z)
  apply prod_congr rfl
  intro j _
  have hop : decodeSlot (stateAt (fromIndex x) j.val, stateAt (fromIndex x) (j.val+1),
      (fromIndex x).data.changes j) = codeOp x.1 j := by
    change (fromIndex x).op j = _
    unfold op
    rw [labels_fromIndex] ; rfl
  simp only [edgeFactor,codeFactor,hop]
  simp only [stateAt,pos_fromIndex x j.isLt.le,
    pos_fromIndex x j.isLt,det_place h]

open PhysicalPath in
theorem sum_signed (Q : Finset (PhysicalPath n K (J+1)))
    (h : ∀ q ∈ Q, q.HasRoot)
    (hb : ∀ q (hq : q ∈ Q), (q.rooted (q.complement (h q hq))).Bounded W P)
    (V : Fin K → ℝ) (B : ℕ) (D d : ℝ) :
    ∑ q ∈ Q, pathWeight V (edgeFactor V B D d) q =
      ∑ x ∈ indices Q h hb, codeWeight V B D d x.1 := by
  let f := fun q : {q // q ∈ Q} => q.val.toIndex (h q.val q.property) (hb q.val q.property)
  have hinj : Function.Injective f := by
    intro q r he
    apply Subtype.ext
    simpa only [f, fromIndex_toIndex] using congrArg fromIndex he
  calc
    _ = ∑ q ∈ Q.attach, pathWeight V (edgeFactor V B D d) q.val := (sum_attach _ _).symm
    _ = ∑ x ∈ indices Q h hb, pathWeight V (edgeFactor V B D d) (fromIndex x) := by
      change _ = ∑ x ∈ Q.attach.image f, pathWeight V (edgeFactor V B D d) (fromIndex x)
      rw [sum_image (fun _ _ _ _ he => hinj he)]
      apply sum_congr rfl
      intro q _
      rw [show fromIndex (f q) = q.val from fromIndex_toIndex _ _ _]
    _ = _ := sum_congr rfl fun x hx => pathWeight_code x V B D d ((mem_indices Q h hb x).mp hx).1

end
end SmoothPred.L5Box.Walk

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real L5Kernel C4Cyclic L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι κ I : Type*} [Fintype I]
def label (b : I → ℕ) : ℤ := ((∏ i, b i : ℕ):ℤ)
def vWeight (b : I → ℕ) : ℝ := ∏ i, V5.invSqrtP (b i)
def vTent (W : ℝ) (b : I → ℕ) (c : ℂ) : ℂ :=
  (vWeight b : ℂ) * ((tent ((label b:ℝ)/W):ℂ) * c)

theorem vWeight_mass (b : I → ℕ) :
    vWeight b ^ 2 * (label b:ℝ) ≤ 1 := by
  rw [vWeight, ← prod_pow, label, Int.cast_natCast, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_le_one₀ (fun _ _ => by positivity) ?_
  intro i _
  rw [V5.invSqrtP_sq,inv_mul_le_iff₀ (by positivity),mul_one]
  linarith

theorem vTent_mass {W : ℝ} {b : I → ℕ} {c : ℂ}
    (hw : 0 < W) (hb : W ≤ (label b:ℝ)) (hc : ‖c‖ ≤ 1) :
    ‖vTent W b c‖^2 * W ≤ 1 := by
  have hpos := hw.trans_le hb
  have htu := tent_bounds (div_nonneg hpos.le hw.le)
  rw [vTent,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg htu.1,mul_pow,sq_abs]
  have htc : (tent ((label b:ℝ)/W) * ‖c‖)^2 ≤ 1 :=
    pow_le_one₀ (mul_nonneg htu.1 (norm_nonneg _))
      ((mul_le_of_le_one_left (norm_nonneg _) htu.2).trans hc)
  refine (mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) htc) hb hw.le
    (sq_nonneg _)).trans (vWeight_mass _)

theorem eventual_empty_v1 {δ τ A E G H : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hA : 0 ≤ A) (hgain : τ+E < A)
    (hG : 0 ≤ G) (hH : 0 ≤ H) :
    ∀ᶠ l : ℝ in atTop, ∀ (W r s : ℝ) (u v : Pos) (d : ℤ)
      (S : Finset ι) (T : Finset κ) (p : ι → Pos) (q : κ → Pos)
      (b : ι → I → ℕ) (a : κ → I → ℕ) (c : ι → ℂ) (c' : κ → ℂ),
      Real.exp (l^δ) ≤ W → Real.log W ≤ H*l^τ →
      Shape W G r s → det u v = d → d ≠ 0 →
      (∀ i ∈ S, Placed u v (p i) r s) → (∀ j ∈ T, Placed u v (q j) r s) →
      Set.InjOn (indexed p (label ∘ b)) S → Set.InjOn (indexed q (label ∘ a)) T →
      (∀ i ∈ S, W ≤ (label (b i):ℝ) ∧ (label (b i):ℝ) ≤ 4*W) →
      (∀ j ∈ T, W ≤ (label (a j):ℝ) ∧ (label (a j):ℝ) ≤ 4*W) →
      (∀ i ∈ S, ‖c i‖ ≤ 1) → (∀ j ∈ T, ‖c' j‖ ≤ 1) →
      ∀ g : κ → ℂ, V5.energy S (V5.applyKernel T
        (signedKernel p q (label ∘ b) (label ∘ a) d W (l^A)
          (fun i => vTent W (b i) (c i)) (fun j => vTent W (a j) (c' j))) g) ≤
          (l^(-E))^2 * V5.energy T g := by
  filter_upwards [eventual_empty_energy (ι:=ι) (κ:=κ) hδ hτ hA hgain hG hH
    (by norm_num : (0:ℝ)<1)] with
    l h W r s u v d S T p q b a c c' hlo hup hs huv hd hp hq hi hj hb ha hc hc'
  have hw := zero_lt_one.trans_le hs.hW
  exact h W r s u v d S T p q (label ∘ b) (label ∘ a) _ _ hlo hup hs huv hd hp hq hi hj hb ha
    (fun i hi' => vTent_mass hw (hb i hi').1 (hc i hi'))
    (fun j hj' => vTent_mass hw (ha j hj').1 (hc' j hj'))

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter SmoothPred.D2 SmoothPred.D5
open SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J n W P : ℕ}

abbrev Site (K : ℕ) := Point × (Fin K → ℕ)

def nominal (x : Site K) := label x.2

theorem site_inj {m : MarkBox K} (hd : m.disjoint) {S : Finset (Site K)}
    (hs : ∀ x ∈ S, ∀ i, x.2 i ∈ m.s i) :
    Set.InjOn (indexed (Prod.fst : Site K → Point) (nominal (K:=K))) ↑S := by
  intro x hx y hy he
  have hp : (∏ i, x.2 i) = (∏ i, y.2 i) := Int.ofNat_inj.mp (congrArg Prod.snd he)
  refine Prod.ext (congrArg (fun z : Point × ℤ => z.1) he) ?_
  funext i
  have hxi := m.hp _ _ (hs x hx i)
  have hdiv : x.2 i ∣ ∏ j, y.2 j := hp ▸ dvd_prod_of_mem x.2 (mem_univ i)
  obtain ⟨j,_,hj⟩ := (hxi.prime.dvd_finsetProd_iff _).mp hdiv
  have heq := ((Nat.dvd_prime (m.hp _ _ (hs y hy j))).mp hj).resolve_left hxi.ne_one
  have hij := hd i j _ (hs x hx i) (heq.symm ▸ hs y hy j)
  exact heq.trans (congrArg y.2 hij.symm)

def localBand (ρ G : ℝ) (B : ℕ) (d : ℤ) (z p : Point) : Prop :=
  d ∣ crossV z p ∧ tau ρ p ∈ Set.Icc (1/16) 16 ∧
  |(p.2:ℝ)/tau ρ p-(z.2:ℝ)/tau ρ z| ≤ (d:ℝ)*(B:ℝ)*G

def localSites (m : MarkBox K) (ρ G : ℝ) (d : ℤ) (z : Point) (x : Site K) : Prop :=
  localBand ρ G m.B d z x.1 ∧ (∀ i, x.2 i ∈ m.s i) ∧
    (m.B:ℝ) ≤ (nominal x:ℝ) ∧ (nominal x:ℝ) ≤ 4*m.B

def emptyEntry (m : MarkBox K) (d : ℤ) (D : ℝ) (e e' : Site K → ℂ) :=
  signedKernel Prod.fst Prod.fst nominal nominal d (m.B:ℝ) D
    (fun x => vTent m.B x.2 (e x)) (fun y => vTent m.B y.2 (e' y))

set_option maxHeartbeats 1500000 in



theorem eventual_empty_code {δ τ A E G H : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hA : 0 ≤ A) (hgain : τ+E < A)
    (hG : 1 ≤ G) (hH : 0 ≤ H) :
    ∀ᶠ l : ℝ in atTop, ∀ (J n W P : ℕ) (m : MarkBox K)
      (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
      (c : D5.Code n W K (J+1) P) (ρ : ℝ), ρ ∈ Set.Icc 0 1 →
      (∀ j ≤ n, tau ρ (vertex c j) ∈ Set.Icc (1/16) 16) →
      v1CodeMask m μ Z Δ ε c (1/16) ρ = true → 32 ≤ m.B → m.disjoint →
      Real.exp (l^δ) ≤ m.B → Real.log m.B ≤ H*l^τ →
      ∀ j : Fin (n+1), IsCoprime (vertex c j).1 (vertex c j).2 →
      ∀ pick : Fin K → Fin (J+1), 0 < sharedKey (listAt c j) pick →
      let d : ℤ := sharedKey (listAt c j) pick
      ∀ (S T : Finset (Site K)) (e e' : Site K → ℂ),
        (∀ i ∈ S, localSites m ρ G d (vertex c j) i) →
        (∀ i ∈ T, localSites m ρ G d (vertex c j) i) →
        (∀ i ∈ S, ‖e i‖ ≤ 1) → (∀ i ∈ T, ‖e' i‖ ≤ 1) →
        ∀ g : Site K → ℂ,
          V5.energy S (V5.applyKernel T (emptyEntry m d (l^A) e e') g) ≤
            (l^(-E))^2 * V5.energy T g := by
  filter_upwards [eventual_empty_v1 (ι:=Site K) (κ:=Site K) (I:=Fin K) hδ hτ hA hgain
    (by positivity : 0 ≤ 12*(256*G)^2) hH] with
    l h J n W P m μ Z Δ ε c ρ hr ht hm hB hd hlo hup j hj pick hp d S T e e' hs ht' he he'
  obtain ⟨u,v,r,s,huv,hshape,hplace,_⟩ :=
    V5.c4_box_of_code_v1 m μ Z Δ ε c hr ht hm hB hG j hj pick hp
  have hplaced {x : Site K} (hl : localSites m ρ G d (vertex c j) x) :
      Placed u v x.1 r s := hplace x.1 hl.1.1 hl.1.2.1 hl.1.2.2
  exact h m.B r s u v d S T Prod.fst Prod.fst Prod.snd Prod.snd e e' hlo hup hshape
    huv (Int.natCast_pos.mpr hp).ne' (fun i hi => hplaced (hs i hi))
    (fun i hi => hplaced (ht' i hi)) (site_inj hd (fun i hi => (hs i hi).2.1))
    (site_inj hd (fun i hi => (ht' i hi).2.1)) (fun i hi => (hs i hi).2.2)
    (fun i hi => (ht' i hi).2.2) he he'

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 TransitionMarkFibre L5Box L5Kernel
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J d P : ℕ}
variable {m : SignedBox K} {x y : PhysicalState K J} {k : PhysicalChoice K J}

def legal (m : SignedBox K) (d : ℕ) (x y : PhysicalState K J) (k : PhysicalChoice K J) : Prop :=
  let e := decodeSlot (x,y,k)
  e.Valid (fun i => ↑(m.s i)) ∧ e.dst = y.2 ∧
    e.oldProd ∈ sliceMarks m.A m.B ∧ e.newProd ∈ sliceMarks m.A m.B ∧
    (d ≤ e.sharedProd ∧ e.sharedProd < 2*d) ∧
    (e.sharedProd:ℤ) ∣ crossV x.1 y.1 ∧ (crossV x.1 y.1).natAbs ≤ e.sharedProd * (8*m.B)

def choices (m : SignedBox K) (J d P : ℕ) (x y : PhysicalState K J) : Finset (PhysicalChoice K J) :=
  (Fintype.piFinset (fun _ : Fin K => (univ : Finset (Fin (J+1))) ×ˢ Icc 1 P)).filter
    (legal m d x y)

theorem mem_choices :
    k ∈ choices m J d P x y ↔ (∀ i, 0 < (k i).2 ∧ (k i).2 ≤ P) ∧ legal m d x y k := by
  simp only [choices,mem_filter,Fintype.mem_piFinset,mem_product,mem_univ,true_and,mem_Icc]
  rfl

theorem choices_update (m : SignedBox K) (J d P : ℕ) :
    PhysicalWalk.RespectsLists (choices m J d P) := by
  intro x y k hk i
  have hd := (mem_choices.mp hk).2.2.1
  have hi := congrFun hd i
  change (decodeSlot (x,y,k)).dst i = y.2 i at hi
  rw [SlotOp.dst_eq_update,MarkBox.decoded_src] at hi
  exact hi.symm

theorem arc_legal {z : Pad K J} {a b : ℕ} {p q : Pair} {i : Pick K J}
    (hy : (z,(a,b),(p,q),i) ∈ slotPackets m.s m.f J m.M m.N m.Z m.B m.D m.A)
    (hd : d ≤ padD z ∧ padD z < 2*d) :
    let e := slot m.f a b z i
    legal m d (srcState e p q) (dstState e p q) (choice e) := by
  have h := in_slotPackets.mp hy
  obtain ⟨hab,hpad⟩ := mem_retained.mp h.2.1
  obtain ⟨hz,hcop⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  let e := slot m.f a b z i
  have he : decodeSlot (srcState e p q,dstState e p q,choice e) = e := decodeSlot_arc e p q
  change legal m d (srcState e p q) (dstState e p q) (choice e)
  unfold legal
  dsimp only
  rw [he]
  have heo : e.oldProd = b := m.hprod _ hb
  have hen : e.newProd = a := m.hprod _ ha
  refine ⟨slot_valid m.s m.f i (m.hf a ha) (m.hf b hb) (m.hprod a ha) (m.hprod b hb)
    m.hp hcop h.1 hpad,rfl,heo.symm ▸ hb,hen.symm ▸ ha,hd,?_⟩
  obtain ⟨hs,ht⟩ := slot_products m.f z i (m.hprod a ha) (m.hprod b hb)
  have hdet : crossV (srcState e p q).1 (dstState e p q).1 =
      (padD z:ℤ) * imbalance b a (fibreProd p) (fibreProd q) := by
    rw [← lift_det]
    simp only [e,srcState,dstState,crossV,L5Kernel.det,firstLift,hs,ht,Nat.cast_mul]
  rw [hdet,Int.natAbs_mul,Int.natAbs_natCast]
  have hl := slotEdge_small m.hB (by decide : 4 ≤ 8) (mem_filter.mp ha).2.2
    (mem_filter.mp hb).2.2 (by simpa using plateau_zero) (mem_filter.mp h.2.2).2
  exact ⟨dvd_mul_right _ _,Nat.mul_le_mul_left _ hl⟩

theorem options_subset (m : SignedBox K) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (x y : PhysicalState K J) : options (m.slice J d) x y ⊆ choices m J d P x y := by
  intro k hk
  obtain ⟨hh,hd⟩ := mem_filter.mp (mem_options.mp hk)
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,i⟩,hy,he⟩ := mem_image.mp hh
  have hu := congrArg Prod.fst he
  have hv := congrArg (fun y : Arc K J => y.2.1) he
  have hk' := congrArg (fun y : Arc K J => y.2.2) he
  change srcState (slot m.f a b z i) p q = x at hu
  change dstState (slot m.f a b z i) p q = y at hv
  change choice (slot m.f a b z i) = k at hk'
  rw [← hu,← hv,← hk']
  rw [← he] at hd
  simp only [L5Box.place,encodeArc,decodeSlot_arc] at hd
  obtain ⟨_,hab,_⟩ := in_slotPackets.mp hy
  have ha := (mem_product.mp (mem_filter.mp (mem_retained.mp hab).1).1).1
  exact mem_choices.mpr ⟨fun j => ⟨m.positive j _ (m.hf a ha j),hP j _ (m.hf a ha j)⟩,
    arc_legal hy hd⟩


end
end SmoothPred.CResidual.C4

end
