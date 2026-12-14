import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle033
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle034
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle040
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle041
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle043
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle044
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle047
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle049

section
namespace SmoothPred.CResidual.C4.Empty
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box (SignedBox bandV bandMu sliceMarks tent)
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}
theorem retainedLabels_eq {u v : (PhysicalState K J)} {k : (PhysicalChoice K J)}
    (hk : k ∈ choices m J d P u v) :
    retainedLabels (choicePick k) u = retainedLabels (choicePick k) v := by
  funext i j
  unfold retainedLabels choicePick
  by_cases h : j = (k i).1
  · simp [h]
  · simp only [h,ite_false]
    have hL := congrFun (choices_update m J d P u v k hk i) j
    rw [Function.update_apply,ite_eq_right h] at hL
    exact hL.symm

theorem empty_masks_eq {u v : (PhysicalState K J)} {k : (PhysicalChoice K J)} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hk : k ∈ choices m J d P u v)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) F)
    (hm : middle u v E F a b ≠ 0)
    (hIn : reused (v,k) (E.image tagValue) = ∅)
    (hOut : leaving u k F = ∅) : E=F := by
  ext p
  constructor
  · intro hEp
    have hu := fun h => disjoint_left.mp hE h hEp
    by_cases hv : p ∈ stateTags v P
    · obtain ⟨i,j,hj⟩ := (mem_filter.mp hv).2
      have hh := congrFun (choices_update m J d P u v k hk i) j
      rw [Function.update_apply] at hh
      by_cases he : j=(k i).1
      · rw [ite_eq_left he] at hh
        have hi : i∈reused (v,k) (E.image tagValue) :=
          mem_filter.mpr ⟨mem_univ _,by
            unfold incoming
            rw [←hh,hj]
            exact mem_image_of_mem _ hEp⟩
        exact (show False by simpa only [hIn,Finset.notMem_empty] using hi).elim
      · rw [ite_eq_right he] at hh
        exact (hu (mem_filter.mpr ⟨mem_univ _,i,j,hh.symm.trans hj⟩)).elim
    · exact (kept_mask p hu hv hm).mp hEp
  · intro hFp
    have hv := fun h => disjoint_left.mp hF h hFp
    by_cases hu : p ∈ stateTags u P
    · obtain ⟨i,hi⟩ := released_fixed hk p hu hv
      have hI : i∈leaving u k F := mem_filter.mpr ⟨mem_univ _,hi ▸ mem_image_of_mem _ hFp⟩
      exact (show False by simpa only [hOut,Finset.notMem_empty] using hI).elim
    · exact (kept_mask p hu hv hm).mpr hFp

theorem retainedLines_eq {u v : (PhysicalState K J)} {k : (PhysicalChoice K J)}
    {E F : (Finset (PrimeTag P))} {a b : Draw P} (hm : middle u v E F a b ≠ 0)
    (hk : k ∈ choices m J d P u v) :
    retainedLines (P:=P) (choicePick k) u = retainedLines (choicePick k) v := by
  funext p
  have he := retainedTag_iff (retainedLabels_eq hk) p
  by_cases hp : p ∈ retainedTags (choicePick k) u
  · have hq := he.mp hp
    simp only [retainedLines,hp,hq,ite_true]
    by_contra hh
    unfold middle tensorMatrix at hm
    apply prod_ne_zero_iff.mp hm p (mem_univ _)
    simp [actualMode,retainedTag_state hp,retainedTag_state hq,frameMiddle,hh]
  · simp only [retainedLines,hp,he.not.mp hp,ite_false]

theorem empty_key_eq {u v : (PhysicalState K J)} {k : (PhysicalChoice K J)} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hk : k ∈ choices m J d P u v)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) F)
    (hm : middle u v E F a b ≠ 0)
    (hIn : reused (v,k) (E.image tagValue) = ∅)
    (hOut : leaving u k F = ∅) :
    emptyKey (choicePick k) u E a = emptyKey (choicePick k) v F b := by
  obtain rfl := empty_masks_eq hk hE hF hm hIn hOut
  exact Prod.ext (retainedLabels_eq hk) (Prod.ext rfl
    (Prod.ext (middle_unchanged_free hE hF hm) (retainedLines_eq hm hk)))

private theorem diff_with_common (A B E : (Finset (PrimeTag P))) (hE : Disjoint A E) :
    ((A ∪ E) \ (B ∪ E)) = A \ B := by
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_union,not_or]
  exact ⟨fun h => ⟨h.1.resolve_right h.2.2,h.2.1⟩,
    fun h => ⟨Or.inl h.1,h.2,fun he => disjoint_left.mp hE h.1 he⟩⟩

theorem middle_empty_label_factor {u v : (PhysicalState K J)} {E : (Finset (PrimeTag P))} {a b : Draw P} {k : (PhysicalChoice K J)}
    (hdis : distinctBands m) (hP : ∀ i p, p∈m.s i → p≤P)
    (hk : k∈choices m J d P u v)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) E)
    (hn : middle u v E E a b ≠ 0)
    (hIn : reused (v,k) (E.image tagValue)=∅)
    (hOut : leaving u k E=∅) :
    middle u v E E a b =
      ((Repeat.tagRoot (fun i : Fin K => u.2 i (k i).1)):ℂ) *
      ((Repeat.tagRoot (fun i : Fin K => v.2 i (k i).1)):ℂ) := by
  have hk' := (flip_choices hP hk).1
  have hRevIn : reused (u,back u k) (E.image tagValue)=∅ := hOut
  have hn' : middle v u E E b a ≠ 0 := by
    have h : star (middle u v E E a b) = middle v u E E b a := by
      unfold middle
      rw [←Matrix.conjTranspose_apply,tensor_adjoint]
      simp_rw [frame_star]
    exact h ▸ (star_ne_zero.mpr hn)
  have hv := fresh_exact hdis hk hn
  have hu := fresh_exact hdis hk' hn'
  rw [diff_with_common _ _ _ hF,hIn,sdiff_empty] at hv
  rw [diff_with_common _ _ _ hE,hRevIn,sdiff_empty] at hu
  rw [middle_empty_number hE hF hn,hu,hv,prod_image (newTag_inj hdis hk').injOn,
    prod_image (newTag_inj hdis hk).injOn,Repeat.tagRoot,Repeat.tagRoot,
    Complex.ofReal_prod,Complex.ofReal_prod]
  congr 1
  · apply prod_congr rfl
    intro i _
    have hi := congrFun (choices_update m J d P u v k hk i) (k i).1
    rw [Function.update_self] at hi
    exact congrArg (fun f : ℕ => (invSqrtP f:ℂ)) hi.symm

variable {U : Type*} [Fintype U] (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P)))

def fixedEmptySlots (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : SignedBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (x y : (Draw P × U)) : Finset (PhysicalChoice K J) := by
  classical
  exact (cSlots m d pos mask (∅ : Finset (Fin K)) (∅ : Finset (Fin K)) x y).filter
    (fun k : (PhysicalChoice K J) => choicePick k=pick)

def fixedEmptyMat (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : SignedBox K) (d : ℕ) (w : Weight K J) (pick : ((Fin K → Fin (J+1)))) : Matrix (Draw P × U) (Draw P × U) ℂ := by
  classical
  exact fun x y => ∑ k ∈ fixedEmptySlots pos mask m d pick x y,
    w (pos x.2) (pos y.2) k * amp pos mask x y


theorem fixedEmptySlots_one (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : SignedBox K) (d : ℕ)
    {pick : ((Fin K → Fin (J+1)))} {x y : (Draw P × U)} {u v : (PhysicalChoice K J)}
    (hu : u ∈ fixedEmptySlots pos mask m d pick x y)
    (hv : v ∈ fixedEmptySlots pos mask m d pick x y) : u=v := by
  have hU : u ∈ cSlots m d pos mask ∅ ∅ x y ∧ choicePick u=pick := by
    simpa only [fixedEmptySlots,Finset.mem_filter] using hu
  have hV : v ∈ cSlots m d pos mask ∅ ∅ x y ∧ choicePick v=pick := by
    simpa only [fixedEmptySlots,Finset.mem_filter] using hv
  have hu' : u ∈ choices m J d P (pos x.2) (pos y.2) :=
    (Finset.mem_filter.mp hU.1).1
  have hv' : v ∈ choices m J d P (pos x.2) (pos y.2) :=
    (Finset.mem_filter.mp hV.1).1
  have hp := hU.2.trans hV.2.symm
  funext i
  have hi := congrFun hp i
  apply Prod.ext hi
  have h₁ := congrFun (choices_update m J d P _ _ _ hu' i) (u i).1
  have h₂ := congrFun (choices_update m J d P _ _ _ hv' i) (v i).1
  rw [Function.update_self] at h₁ h₂
  exact h₁.symm.trans ((congrArg ((pos y.2).2 i) hi).trans h₂)

theorem slice_empty_eq_sum_pick (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : SignedBox K) (d : ℕ)
    (w : Weight K J) :
    cMatrix m d pos mask w ∅ ∅ =
      ∑ pick : ((Fin K → Fin (J+1))), fixedEmptyMat pos mask m d w pick := by
  ext x y
  rw [Matrix.sum_apply]
  unfold cMatrix fixedEmptyMat fixedEmptySlots
  exact (sum_fiberwise_of_maps_to (fun k _ => mem_univ (choicePick k))
    (fun k => w (pos x.2) (pos y.2) k * amp pos mask x y)).symm

def unscaledFixedEmptyMat (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : SignedBox K) (d : ℕ) (w : Weight K J) (pick : ((Fin K → Fin (J+1)))) : Matrix (Draw P × U) (Draw P × U) ℂ :=
  ((((J+1)^K:ℕ):ℝ)) • fixedEmptyMat pos mask m d w pick

theorem slice_empty_eq_average_pick (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : SignedBox K) (d : ℕ)
    (w : Weight K J) :
    cMatrix m d pos mask w ∅ ∅ =
      ((((J+1)^K:ℕ):ℝ))⁻¹ • ∑ pick : ((Fin K → Fin (J+1))),
        unscaledFixedEmptyMat pos mask m d w pick := by
  rw [slice_empty_eq_sum_pick]
  simp_rw [unscaledFixedEmptyMat]
  rw [← Finset.smul_sum,← mul_smul,
    inv_mul_cancel₀ (show (((J+1)^K:ℕ):ℝ)≠0 by positivity),one_smul]

theorem slice_empty_norm_le_pick_bound (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : SignedBox K) (d : ℕ)
    (w : Weight K J) {L : ℝ}
    (h : ∀ pick : ((Fin K → Fin (J+1))), ‖unscaledFixedEmptyMat pos mask m d w pick‖ ≤ L) :
    ‖cMatrix m d pos mask w ∅ ∅‖ ≤ L := by
  let hN := (((J+1)^K:ℕ):ℝ)
  have hp : 0 < hN := by dsimp [hN]; positivity
  rw [slice_empty_eq_average_pick,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => h i))) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem fixedEmpty_entry_key (pos : U → (PhysicalState K J)) (mask : U → (Finset (PrimeTag P))) (m : SignedBox K) (d : ℕ)
    {pick : ((Fin K → Fin (J+1)))} {x y : (Draw P × U)}
    (hx : IsCoprime (pos x.2).1.1 (pos x.2).1.2)
    (hy : IsCoprime (pos y.2).1.1 (pos y.2).1.2)
    (hE : Disjoint (stateTags (pos x.2) P) (mask x.2))
    (hF : Disjoint (stateTags (pos y.2) P) (mask y.2))
    {k : (PhysicalChoice K J)} (hk : k ∈ fixedEmptySlots pos mask m d pick x y) :
    emptyKey pick (pos x.2) (mask x.2) x.1 =
      emptyKey pick (pos y.2) (mask y.2) y.1 ∧
    supportedDraw (pos x.2) (mask x.2) x.1 ∧ supportedDraw (pos y.2) (mask y.2) y.1 := by
  have h : k ∈ cSlots m d pos mask ∅ ∅ x y ∧ choicePick k=pick := by
    simpa only [fixedEmptySlots,Finset.mem_filter] using hk
  obtain ⟨hf,hpick⟩ := h
  have h' : k ∈ choices m J d P (pos x.2) (pos y.2) ∧
      amp pos mask x y≠0 ∧ kind pos mask x (y,k)=(∅,∅) := by
    simpa only [cSlots,Finset.mem_filter] using hf
  obtain ⟨hChoice,hAmp,hKind⟩ := h'
  subst pick
  exact ⟨empty_key_eq hChoice hE hF hAmp (congrArg Prod.fst hKind) (congrArg Prod.snd hKind),
    middle_supported_row hAmp,middle_supported_col hAmp⟩





end
end SmoothPred.CResidual.C4.Empty

end


section
namespace SmoothPred.CResidual.C4.Empty
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box (SignedBox bandV bandMu sliceMarks tent)
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}
theorem canonical_middle_nonzero {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hdis : distinctBands m) (hpu : IsCoprime u.1.1 u.1.2) (hpv : IsCoprime v.1.1 v.1.2)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) F)
    (ha : supportedDraw u E a) (hb : supportedDraw v F b)
    (hK : emptyKey pick u E a=emptyKey pick v F b)
    (hk : canonicalChoice pick v∈choices m J d P u v) :
    middle u v E F a b ≠0 := by
  have hEF : E=F := congrArg (fun x : EmptyKey K J P => x.2.1) hK
  subst F
  have hD : freeDraw E a=freeDraw E b := congrArg (fun x : EmptyKey K J P => x.2.2.1) hK
  unfold middle tensorMatrix
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  by_cases hu : p∈stateTags u P <;> by_cases hv : p∈stateTags v P
  · have hp : p ∈ retainedTags pick v := by
      obtain ⟨i,j,hj⟩ := (mem_filter.mp hv).2
      have hne : j ≠ pick i := by
        intro hji
        subst j
        have hp' : newTag hk i = p := tagValue_inj hj
        exact newTag_unused hdis hk i (hp'.symm ▸ hu)
      exact mem_filter.mpr ⟨mem_univ _,i,j,hne,hj⟩
    have hp' := (retainedTag_iff (congrArg Prod.fst hK) p).mpr hp
    have he : tagLine p u.1=tagLine p v.1 := by
      have he' := congrFun (congrArg (fun s : EmptyKey K J P => s.2.2.2) hK) p
      change retainedLines pick u p = retainedLines pick v p at he'
      simpa only [retainedLines,hp,hp',ite_true] using he'
    simp [actualMode,hu,hv,frameMiddle,he,ha.1 p hu,hb.1 p hv,fixedCoordinate]
  · have h : p∉E := fun hp => disjoint_left.mp hE hu hp
    simp [actualMode,hu,hv,h,frameMiddle,unitEntry,ha.1 p hu,hb.2 p hv h,
      V3.constantCoordinate,Real.sqrt_ne_zero'] <;> positivity
  · have h : p∉E := fun hp => disjoint_left.mp hF hv hp
    simp [actualMode,hu,hv,h,frameMiddle,unitEntry,ha.2 p hu h,hb.1 p hv,
      V3.constantCoordinate,Real.sqrt_ne_zero'] <;> positivity
  · by_cases he : p∈E
    · have hab := congrFun hD p
      simp only [freeDraw,he,ite_true] at hab
      simp [actualMode,hu,hv,he,frameMiddle,Matrix.one_apply,hab]
    · simp [actualMode,hu,hv,he,frameMiddle,unitEntry,ha.2 p hu he,hb.2 p hv he]


def originalGate (B D : ℕ) (u v : Repeat.Node (Fin K)) : Prop :=
  ¬ Repeat.collides u v ∧ (crossV u.1 v.1).natAbs ≤ D * (8*B)

theorem canonical_choice_iff {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))}
    (h : retainedLabels pick u=retainedLabels pick v)
    (hu : slotListOK (carrier m).bands u.2) (hv : slotListOK (carrier m).bands v.2)
    (hP : ∀ i p, p∈m.s i → p≤P)
    (hM : slotScalar pick u ∈ sliceMarks m.A m.B ∧ slotScalar pick v ∈ sliceMarks m.A m.B)
    (hD : d ≤ sharedKey u.2 pick ∧ sharedKey u.2 pick < 2*d)
    (hdv : (sharedKey u.2 pick:ℤ) ∣ crossV u.1 v.1) :
    canonicalChoice pick v ∈ choices m J d P u v ↔
      originalGate m.B (sharedKey u.2 pick) (choiceNode pick u) (choiceNode pick v) := by
  rw [mem_choices]
  constructor
  · intro hk
    exact ⟨(canonical_op_valid_iff h hu hv).mp hk.2.1,hk.2.2.2.2.2.2.2⟩
  · rintro ⟨hc,hk⟩
    refine ⟨fun i => ⟨(m.hp i _ ((hv i).2 _)).pos,hP i _ ((hv i).2 _)⟩,?_⟩
    exact ⟨(canonical_op_valid_iff h hu hv).mpr hc,canonical_dst h,hM.1,hM.2,hD,hdv,hk⟩

theorem canonicalChoice_eq_of_pick {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))} {k : PhysicalChoice K J}
    (hk : k∈choices m J d P u v) (hp : choicePick k=pick) :
    k=canonicalChoice pick v := by
  subst pick
  funext i
  refine Prod.ext (show (k i).1 = (canonicalChoice (choicePick k) v i).1 from rfl) ?_
  have h := congrFun (choices_update m J d P u v k hk i) (k i).1
  rw [Function.update_self] at h
  exact h.symm

theorem emptySlots_eq_if (m : SignedBox K) (d : ℕ) {B : Type*}
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P))) (pick : ((Fin K → Fin (J+1)))) (x y : Draw P × B)
    (hdis : distinctBands m) (hpu : IsCoprime (pos x.2).1.1 (pos x.2).1.2)
    (hpv : IsCoprime (pos y.2).1.1 (pos y.2).1.2)
    (hu : slotListOK (carrier m).bands (pos x.2).2) (hv : slotListOK (carrier m).bands (pos y.2).2)
    (hE : Disjoint (stateTags (pos x.2) P) (mask x.2))
    (hF : Disjoint (stateTags (pos y.2) P) (mask y.2))
    (ha : supportedDraw (pos x.2) (mask x.2) x.1)
    (hb : supportedDraw (pos y.2) (mask y.2) y.1)
    (hK : emptyKey pick (pos x.2) (mask x.2) x.1=emptyKey pick (pos y.2) (mask y.2) y.1)
    (hP : ∀ i p, p∈m.s i → p≤P)
    (hM : slotScalar pick (pos x.2)∈(sliceMarks m.A m.B) ∧ slotScalar pick (pos y.2)∈(sliceMarks m.A m.B))
    (hD : d ≤ sharedKey (pos x.2).2 pick ∧ sharedKey (pos x.2).2 pick<2*d) :
    fixedEmptySlots pos mask m d pick x y =
      if originalGate m.B (sharedKey (pos x.2).2 pick) (choiceNode pick (pos x.2)) (choiceNode pick (pos y.2))
      then {canonicalChoice pick (pos y.2)} else ∅ := by
  let u := pos x.2
  let v := pos y.2
  let k := canonicalChoice pick v
  let X := fixedEmptySlots pos mask m d pick x y
  let D := sharedKey u.2 pick
  have hc : k∈choices m J d P u v ↔ originalGate m.B D (choiceNode pick u) (choiceNode pick v) := by
    exact canonical_choice_iff (congrArg Prod.fst hK) hu hv hP hM hD
      (retained_product_dvd (m:=carrier m) hdis pick hu hP hpu hpv hK)
  have hk' : k∈X ↔ k∈choices m J d P u v := by
    constructor
    · intro h
      exact (mem_filter.mp (mem_filter.mp h).1).1
    · intro h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h,canonical_middle_nonzero hdis hpu hpv hE hF ha hb hK h,?_⟩,rfl⟩
      have hEF : mask x.2=mask y.2 := congrArg (fun s : EmptyKey K J P => s.2.1) hK
      apply Prod.ext
      · apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨p,hp,hv'⟩ := mem_image.mp (mem_filter.mp hi).2
        have hv'' := incoming_tag h i p hv'.symm
        exact disjoint_left.mp hF hv'' (hEF ▸ hp)
      · apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨p,hp,hu'⟩ := mem_image.mp (mem_filter.mp hi).2
        have hu'' : p ∈ stateTags u P := mem_filter.mpr ⟨mem_univ _,i,pick i,hu'.symm⟩
        exact disjoint_left.mp hE hu'' (hEF.symm ▸ hp)
  have huniq (l : PhysicalChoice K J) (hl : l∈X) : l=k :=
    canonicalChoice_eq_of_pick (mem_filter.mp (mem_filter.mp hl).1).1 (mem_filter.mp hl).2
  change X = if originalGate m.B D (choiceNode pick u) (choiceNode pick v) then {k} else ∅
  by_cases h : originalGate m.B D (choiceNode pick u) (choiceNode pick v)
  · rw [ite_eq_left h]
    have hin : k∈X := hk'.mpr (hc.mpr h)
    exact subset_antisymm (fun l hl => mem_singleton.mpr (huniq l hl))
      (by simpa only [singleton_subset_iff] using hin)
  · rw [ite_eq_right h]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact h (hc.mp (hk'.mp (huniq l hl ▸ hl)))




end
end SmoothPred.CResidual.C4.Empty

end


section
namespace SmoothPred.CResidual.C4.Empty
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box (SignedBox bandV bandMu sliceMarks tent)
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}
theorem choice_old_new_scalar {u v : (PhysicalState K J)} {k : PhysicalChoice K J}
    (hk : k ∈ choices m J d P u v) :
    (decodeSlot (u,v,k)).oldProd=slotScalar (choicePick k) u ∧
      (decodeSlot (u,v,k)).newProd=slotScalar (choicePick k) v := by
  refine ⟨rfl,?_⟩
  unfold SlotOp.newProd slotScalar
  apply prod_congr rfl
  intro i _
  have hi := congrFun (choices_update m J d P _ _ _ hk i) (k i).1
  rw [Function.update_self] at hi
  exact hi.symm

theorem fixed_choice_marks {u v : (PhysicalState K J)} {k : PhysicalChoice K J}
    (hk : k ∈ choices m J d P u v) :
    slotScalar (choicePick k) u ∈ (sliceMarks m.A m.B) ∧ slotScalar (choicePick k) v ∈ (sliceMarks m.A m.B) := by
  have h := (mem_choices.mp hk).2
  obtain ⟨h₁,h₂⟩ := choice_old_new_scalar hk
  exact ⟨h₁ ▸ h.2.2.1,h₂ ▸ h.2.2.2.1⟩

theorem sharedKey_eq_slot {u v : (PhysicalState K J)} {k : PhysicalChoice K J}
    (hk : k ∈ choices m J d P u v) :
    d ≤ sharedKey u.2 (choicePick k) ∧ sharedKey u.2 (choicePick k) < 2*d :=
  (mem_choices.mp hk).2.2.2.2.2.1

def emptyIndexOK {B : Type*} (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (m : SignedBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (x : Draw P × B) : Prop :=
  supportedDraw (pos x.2) (mask x.2) x.1 ∧
  slotScalar pick (pos x.2) ∈ (sliceMarks m.A m.B) ∧
  d ≤ sharedKey (pos x.2).2 pick ∧ sharedKey (pos x.2).2 pick < 2*d

theorem unscaled_empty_support {B : Type*} [Fintype B]
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (m : SignedBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (w : Weight K J)
    (hPrim : ∀ z, IsCoprime (pos z).1.1 (pos z).1.2)
    (hMask : ∀ z, Disjoint (stateTags (pos z) P) (mask z))
    (x y : Draw P × B) (h : unscaledFixedEmptyMat pos mask m d w pick x y≠0) :
    emptyKey pick (pos x.2) (mask x.2) x.1 = emptyKey pick (pos y.2) (mask y.2) y.1 ∧
    emptyIndexOK pos mask m d pick x ∧ emptyIndexOK pos mask m d pick y := by
  have hex : ∃ k ∈ fixedEmptySlots pos mask m d pick x y, True := by
    by_contra! h'
    apply h
    have hz : fixedEmptyMat pos mask m d w pick x y=0 :=
      sum_eq_zero fun k hk => (h' k hk).elim
    simp only [unscaledFixedEmptyMat,Matrix.smul_apply,hz,smul_zero]
  obtain ⟨k,hk,_⟩ := hex
  obtain ⟨hKey,hα,hβ⟩ := fixedEmpty_entry_key pos mask m d (hPrim x.2) (hPrim y.2)
    (hMask x.2) (hMask y.2) hk
  have hh : k∈cSlots m d pos mask ∅ ∅ x y ∧ choicePick k=pick := mem_filter.mp hk
  have hf : k∈choices m J d P (pos x.2) (pos y.2) := (mem_filter.mp hh.1).1
  have hMarks := hh.2 ▸ fixed_choice_marks hf
  have hD := hh.2 ▸ sharedKey_eq_slot hf
  have he := sharedKey_of_same_retained pick (congrArg Prod.fst hKey)
  exact ⟨hKey,⟨hα,hMarks.1,hD⟩,⟨hβ,hMarks.2,he ▸ hD⟩⟩

private theorem active_energy_rect {I T : Type*} (S : Finset I) (J : Finset T)
    (p : I → Prop) (q' : T → Prop) [DecidablePred p] [DecidablePred q']
    (K : I → T → ℂ)
    (h : ∀ i∈S, ∀ j∈J, K i j≠0 → p i ∧ q' j) (f : T → ℂ) :
    V5.energy S (V5.applyKernel J K f) =
      V5.energy (S.filter p) (V5.applyKernel (J.filter q') K f) := by
  unfold V5.energy
  refine (Finset.sum_subset (filter_subset p S) ?_).symm.trans ?_
  · intro i hi hnot
    have hbad : ¬p i := fun hep => hnot (mem_filter.mpr ⟨hi,hep⟩)
    have hzero : V5.applyKernel J K f i = 0 := by
      apply sum_eq_zero
      intro j hj
      have hz : K i j = 0 := by by_contra hh; exact hbad (h i hi j hj hh).1
      rw [hz,zero_mul]
    simp [hzero]
  · apply sum_congr rfl
    intro i hi
    have his := (mem_filter.mp hi).1
    congr 1
    congr 1
    exact (Finset.sum_subset (filter_subset q' J) (fun j hj hnot => by
      have hz : K i j = 0 := by
        by_contra hn
        exact hnot (mem_filter.mpr ⟨hj,(h i his j hj hn).2⟩)
      simp [hz])).symm

theorem empty_block_restrict {B : Type*} [Fintype B]
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (m : SignedBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (w : Weight K J)
    (hPrim : ∀ z, IsCoprime (pos z).1.1 (pos z).1.2)
    (hMask : ∀ z, Disjoint (stateTags (pos z) P) (mask z))
    (S T : Finset (Draw P × B)) (f : Draw P × B → ℂ) :
    let V := unscaledFixedEmptyMat pos mask m d w pick
    V5.energy S (V5.applyKernel T V f) =
      V5.energy (S.filter (emptyIndexOK pos mask m d pick))
        (V5.applyKernel (T.filter (emptyIndexOK pos mask m d pick)) V f) :=
  active_energy_rect S T _ _ _ (fun i _ j _ hn =>
    (unscaled_empty_support pos mask m d pick w hPrim hMask i j hn).2) f

theorem compatibleKey_node_inj {B : Type*}
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (hInj : Function.Injective (fun z => (pos z,mask z)))
    (m : SignedBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1))))
    (hdis : distinctBands m) (hLabels : ∀ z, slotListOK (carrier m).bands (pos z).2)
    (s : EmptyKey K J P) :
    Set.InjOn (fun (x : Draw P × B) => choiceNode pick (pos x.2))
      {x | emptyIndexOK pos mask m d pick x ∧ emptyKey pick (pos x.2) (mask x.2) x.1=s} := by
  intro x hx y hy he
  have hk := hx.2.trans hy.2.symm
  have hp : (pos x.2).1 = (pos y.2).1 := congrArg (fun n : Repeat.Node (Fin K) => n.1) he
  have hscalar : slotScalar pick (pos x.2)=slotScalar pick (pos y.2) :=
    congrArg (fun u : Repeat.Node (Fin K) => tagProductNat u.2) he
  obtain ⟨h₁,h₂,h₃⟩ := empty_key_position_scalar_inj (m:=carrier m) hdis pick (hLabels x.2) (hLabels y.2)
    hx.1.1 hy.1.1 hk hp hscalar
  exact Prod.ext h₃ (hInj (Prod.ext h₁ h₂))


theorem pull_energy {I T : Type*} (S : Finset I) (j : I → T) (f : I → ℂ)
    (M : I → I → ℂ) (N : T → T → ℂ) (hinj : Set.InjOn j ↑S)
    (he : ∀ x ∈ S, ∀ y ∈ S, M x y = N (j x) (j y))
    (ε : ℝ) (hn : ∀ g, V5.energy (S.image j) (V5.applyKernel (S.image j) N g) ≤
      ε^2 * V5.energy (S.image j) g) :
    V5.energy S (V5.applyKernel S M f) ≤ ε^2 * V5.energy S f := by
  have hmap : Set.MapsTo j S (S.image j) := fun _ hx => mem_image_of_mem _ hx
  have hh := hn (pad S j f)
  unfold V5.energy at hh ⊢
  rw [pad_energy hmap hinj f, sum_image hinj] at hh
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro x hx
  apply congrArg (fun z : ℂ => ‖z‖^2)
  unfold V5.applyKernel
  rw [pad_sum hmap hinj f (fun t z => N (j x) t * z) (by simp)]
  exact sum_congr rfl fun y hy => by rw [he x hx y hy]





end
end SmoothPred.CResidual.C4.Empty

end


section
namespace SmoothPred.CResidual.C4
open SmoothPred.L5Box
open Finset Real Filter SmoothPred.D2 SmoothPred.D5
open SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J n W P : ℕ}

theorem signed_inj {m : SignedBox K} (hd : distinctBands m) {S : Finset (Site K)}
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

def signedSites (m : SignedBox K) (ρ G : ℝ) (d : ℤ) (z : Point) (x : Site K) : Prop :=
  localBand ρ G m.B d z x.1 ∧ (∀ i, x.2 i ∈ m.s i) ∧
    (m.B:ℝ) ≤ (nominal x:ℝ) ∧ (nominal x:ℝ) ≤ 4*m.B

def signedEntry (m : SignedBox K) (d : ℤ) (D : ℝ) (e e' : Site K → ℂ) :=
  signedKernel Prod.fst Prod.fst nominal nominal d (m.B:ℝ) D
    (fun x => vTent m.B x.2 (e x)) (fun y => vTent m.B y.2 (e' y))

private theorem slope_block_bounds {B G ρ : ℝ} {D : ℤ} {z p : Point}
    (_hB : 0 < B) (hG : 1 ≤ G) (_hD : 0 < D)
    (hz : tau ρ z ∈ Set.Icc (1/16) 16) (hp : tau ρ p ∈ Set.Icc (1/16) 16)
    (hclose : |(p.2:ℝ)/tau ρ p-(z.2:ℝ)/tau ρ z| ≤ (D:ℝ)*B*G) :
    |(crossV z p:ℝ)| ≤ (D:ℝ)*B*(256*G) ∧ |tau ρ p/tau ρ z| ≤ 256*G := by
  have hz' : 0 < tau ρ z := (by norm_num : (0:ℝ)<1/16).trans_le hz.1
  have hp' : 0 < tau ρ p := (by norm_num : (0:ℝ)<1/16).trans_le hp.1
  constructor
  · rw [V5.cross_slope hz' hp',abs_mul,abs_of_pos (mul_pos hz' hp')]
    have hC : tau ρ z*tau ρ p ≤ 256 := by
      exact (mul_le_mul hz.2 hp.2 hp'.le (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul hC hclose (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [abs_of_nonneg (div_nonneg hp'.le hz'.le)]
    apply (div_le_iff₀ hz').mpr
    have h := mul_le_mul (show (256:ℝ)≤256*G by linarith) hz.1
      (by norm_num) (by positivity : 0≤256 * G)
    linarith only [h,hp.2]

set_option maxHeartbeats 1600000 in
theorem eventual_signed_sites {δ τ A E G H : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hA : 0 ≤ A) (hgain : τ+E < A)
    (hG : 1 ≤ G) (hH : 0 ≤ H) :
    ∀ᶠ l : ℝ in atTop, ∀ (J : ℕ) (m : SignedBox K) (x : PhysicalState K J) (ρ : ℝ),
      Source m.B x ρ → tau ρ x.1 ≤ 16 → distinctBands m →
      Real.exp (l^δ) ≤ m.B → Real.log m.B ≤ H*l^τ →
      ∀ pick : Fin K → Fin (J+1), 0 < sharedKey x.2 pick →
      let d : ℤ := sharedKey x.2 pick
      ∀ (S T : Finset (Site K)) (e e' : Site K → ℂ),
        (∀ i ∈ S, signedSites m ρ G d x.1 i) →
        (∀ i ∈ T, signedSites m ρ G d x.1 i) →
        (∀ i ∈ S, ‖e i‖ ≤ 1) → (∀ i ∈ T, ‖e' i‖ ≤ 1) →
        ∀ g : Site K → ℂ,
          V5.energy S (V5.applyKernel T (signedEntry m d (l^A) e e') g) ≤
            (l^(-E))^2 * V5.energy T g := by
  filter_upwards [eventual_empty_v1 (ι:=Site K) (κ:=Site K) (I:=Fin K) hδ hτ hA hgain
    (by positivity : 0 ≤ 12*(256*G)^2) hH] with
    l h J m x ρ hx hx' hd hlo hup pick hp d S T e e' hs ht' he he'
  have hz : tau ρ x.1 ∈ Set.Icc (1/16) 16 := ⟨hx.lo,hx'⟩
  have hpos : 0 < d := Int.natCast_pos.mpr hp
  have hgg : V5.GoodSlope ((d:ℝ)*(tau ρ (smallCompanion x.1)/tau ρ x.1)) m.B := by
    simpa only [d,Int.cast_natCast] using hx.good pick hp
  obtain ⟨u,v,r,s,huv,hshape,hplace,_⟩ := V5.c4_physical_box
    (by exact_mod_cast hx.hB : (32:ℝ) ≤ m.B) (by linarith : (1:ℝ)≤256*G)
    hpos (smallCompanion_spec hx.prim).1 (lt_of_lt_of_le (by norm_num) hz.1) hgg
  have hplaced {i : Site K} (hl : signedSites m ρ G d x.1 i) :
      Placed u v i.1 r s := by
    have hh := slope_block_bounds (by exact_mod_cast m.hB : (0:ℝ) < m.B) hG hpos hz
      hl.1.2.1 hl.1.2.2
    exact hplace _ hl.1.1 hh.1 hh.2
  exact h m.B r s u v d S T Prod.fst Prod.fst Prod.snd Prod.snd e e' hlo hup hshape
    huv (Int.natCast_pos.mpr hp).ne' (fun i hi => hplaced (hs i hi))
    (fun i hi => hplaced (ht' i hi)) (signed_inj hd (fun i hi => (hs i hi).2.1))
    (signed_inj hd (fun i hi => (ht' i hi).2.1)) (fun i hi => (hs i hi).2.2)
    (fun i hi => (ht' i hi).2.2) he he'

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real SmoothPred.D2 SmoothPred.D5 L5Box
open SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J : ℕ} {κ : Type*} [DecidableEq κ]

def posSlope (ρ : ℝ) (z : Point) : ℝ := (z.2 : ℝ) / tau ρ z
def signedStrip (ρ : ℝ) (d : ℤ) (B : ℕ) (z : Point) : ℤ :=
  ⌊posSlope ρ z / (2048*(d:ℝ)*(B:ℝ))⌋

def gatedSigned (m : SignedBox K) (d : ℤ) (D : ℝ)
    (line : Site K → κ) (e e' : Site K → ℂ) (i j : Site K) : ℂ :=
  if line i = line j then signedEntry m d D e e' i j else 0

theorem signed_small (B : ℕ) (hB : 0 < B) (D : ℝ) (k b a : ℤ)
    (hb : (B:ℝ) ≤ (b:ℝ) ∧ (b:ℝ) ≤ 4 * B)
    (ha : (B:ℝ) ≤ (a:ℝ) ∧ (a:ℝ) ≤ 4 * B)
    (h : signed B D k b a ≠ 0) : |k| ≤ 8 * (B : ℤ) := by
  by_contra H
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hbnd : (8:ℝ)*(B:ℝ) ≤ |(k:ℝ)| := by
    norm_cast
    omega
  have hn : k ≠ b-a := by
    intro he
    rw [he,Int.cast_sub] at hbnd
    have H : |(b:ℝ)-(a:ℝ)| ≤ 3*(B:ℝ) :=
      abs_le.mpr ⟨by linarith only [hb.1,ha.2],by linarith only [hb.2,ha.1]⟩
    linarith only [H,hBR,hbnd]
  have hp : 8 ≤ |(k:ℝ)/(B:ℝ)| := by
    rw [abs_div,abs_of_pos hBR,le_div_iff₀ hBR]
    exact hbnd
  apply h
  rw [signed_split, if_neg hn, comparison, plateau_zero _ hp, Complex.ofReal_zero, zero_mul, sub_zero]

theorem slope_close_of_cross {d : ℤ} {B : ℕ} {ρ : ℝ} {z p : Point}
    (hB : 0 < B) (hd : 0 < d)
    (hz : tau ρ z ∈ Set.Icc (1/16) 16) (hp : tau ρ p ∈ Set.Icc (1/16) 16)
    (h : |crossV z p| ≤ d * (8*(B:ℤ))) :
    |posSlope ρ p - posSlope ρ z| ≤ 2048 * (d:ℝ) * (B:ℝ) := by
  have hz' := (by norm_num : (0:ℝ)<1/16).trans_le hz.1
  have hp' := (by norm_num : (0:ℝ)<1/16).trans_le hp.1
  have hC : (1:ℝ)/256 ≤ tau ρ z * tau ρ p := by
    convert mul_le_mul hz.1 hp.1 (by norm_num : (0:ℝ)≤1/16) hz'.le using 1 <;> norm_num
  have h' : |(crossV z p : ℝ)| ≤ (d:ℝ) * (8*(B:ℝ)) := by exact_mod_cast h
  rw [V5.cross_slope hz' hp',abs_mul,abs_of_pos (mul_pos hz' hp')] at h'
  have hc := mul_le_mul_of_nonneg_right hC (abs_nonneg (posSlope ρ p - posSlope ρ z))
  unfold posSlope at *
  linarith only [hc,h']

theorem near_strips {x y W : ℝ} {a b : ℤ} (hW : 0 < W)
    (ha : ⌊x/W⌋ = a) (hb : ⌊y/W⌋ = b) (h : |b-a| ≤ 1) :
    |y-x| ≤ 2*W := by
  have hax := Int.floor_le (x/W)
  have hbx := Int.lt_floor_add_one (x/W)
  have hay := Int.floor_le (y/W)
  have hby := Int.lt_floor_add_one (y/W)
  rw [ha] at hax hbx
  rw [hb] at hay hby
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hl' : (-1:ℝ) ≤ (b:ℝ)-(a:ℝ) := by exact_mod_cast hl
  have hu' : (b:ℝ)-(a:ℝ) ≤ 1 := by exact_mod_cast hu
  rw [le_div_iff₀ hW] at hax hay
  rw [div_lt_iff₀ hW] at hbx hby
  exact abs_le.mpr ⟨by nlinarith only [hax,hbx,hay,hby,mul_le_mul_of_nonneg_right hl' hW.le],
    by nlinarith only [hax,hbx,hay,hby,mul_le_mul_of_nonneg_right hu' hW.le]⟩



end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4.Empty
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box (SignedBox bandV bandMu sliceMarks tent)
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

def pairWeight (m : SignedBox K) (d D : ℕ) (u v : Site K) : ℂ :=
  (∏ i, (bandV m.s i)⁻¹) • signedEntry m D m.D (fun _ => 1)
    (fun _ => (((d:ℝ)/D:ℝ):ℂ)) u v

def oldBlock (m : SignedBox K) (d D : ℕ) (u v : Site K) :=
  if ¬ Repeat.collides u v then pairWeight m d D u v else 0

theorem node_nominal (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) :
    nominal (choiceNode pick u) = (slotScalar pick u:ℤ) := rfl

theorem size_of_nominal {n : ℕ} {a : Site K} (ha : nominal a = (n:ℤ)) (hn : n ∈ sliceMarks m.A m.B) :
    (m.B:ℝ) ≤ (nominal a:ℝ) ∧ (nominal a:ℝ) ≤ 4*m.B := by
  rw [ha,Int.cast_natCast]
  exact_mod_cast (mem_filter.mp hn).2

theorem zero_gate {d D : ℕ} (u v : Site K) (hD : (D:ℤ) ∣ crossV u.1 v.1)
    (hu : (m.B:ℝ) ≤ (nominal u:ℝ) ∧ (nominal u:ℝ) ≤ 4*m.B)
    (hv : (m.B:ℝ) ≤ (nominal v:ℝ) ∧ (nominal v:ℝ) ≤ 4*m.B)
    (hn : ¬originalGate m.B D u v) :
    oldBlock m d D u v = 0 := by
  unfold oldBlock pairWeight signedEntry signedKernel
  split
  · rename_i hc
    have hz : signed m.B m.D (crossV u.1 v.1/(D:ℤ)) (nominal u) (nominal v) = 0 := by
      by_contra H
      have hh := signed_small m.B m.hB m.D _ _ _ hu hv H
      apply hn
      refine ⟨hc,?_⟩
      have hk : (crossV u.1 v.1/(D:ℤ)).natAbs ≤ 8*m.B := by
        rw [← Int.natCast_natAbs] at hh
        exact_mod_cast hh
      calc
        _ = ((D:ℤ) * (crossV u.1 v.1/(D:ℤ))).natAbs :=
          congrArg Int.natAbs (Int.mul_ediv_cancel' hD).symm
        _ ≤ D*(8*m.B) := by
          rw [Int.natAbs_mul,Int.natAbs_natCast]
          exact Nat.mul_le_mul_left D hk
    change _ • (_ * signed m.B m.D (crossV u.1 v.1/(D:ℤ)) (nominal u) (nominal v)) = _
    rw [hz,mul_zero,smul_zero]
  · rfl

private theorem scalar_step (M p t u z a b V r : ℂ) (hp : M*p=V*r) :
    M*((p*t*u*z)*(a*b)) = V * ((a*(t*1))*(b*(u*r))*z) := by
  calc
    _ = (M*p)*(t*u*z*(a*b)) := by ring
    _ = _ := by rw [hp]; ring

set_option maxHeartbeats 280000 in
theorem w_atom (m : SignedBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (u v : (PhysicalState K J)) :
    fullWeight m d u v (canonicalChoice pick v) =
    ((slotPrefactor (bandV m.s) ((d:ℝ)/(sharedKey u.2 pick)) J : ℝ):ℂ) *
    (tent ((slotScalar pick u:ℝ)/m.B) : ℂ) * (tent ((slotScalar pick v:ℝ)/m.B) : ℂ) *
    signed m.B m.D (crossV u.1 v.1/(sharedKey u.2 pick:ℤ))
      (slotScalar pick u) (slotScalar pick v) := by
  rfl

set_option maxHeartbeats 280000 in
theorem w_pair (m : SignedBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (u v : (PhysicalState K J)) :
    pairWeight m d (sharedKey u.2 pick) (choiceNode pick u) (choiceNode pick v) =
    ((∏ i, (bandV m.s i)⁻¹ : ℝ):ℂ) *
    (((vWeight (choiceNode pick u).2:ℂ)*((tent ((slotScalar pick u:ℝ)/m.B):ℂ)*1)) *
      ((vWeight (choiceNode pick v).2:ℂ)*((tent ((slotScalar pick v:ℝ)/m.B):ℂ)*
        (((d:ℝ)/(sharedKey u.2 pick):ℝ):ℂ))) *
      signed m.B m.D (crossV u.1 v.1/(sharedKey u.2 pick:ℤ)) (slotScalar pick u) (slotScalar pick v)) := by
  unfold pairWeight signedEntry signedKernel vTent
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,map_one]
  have hu : ((label (choiceNode pick u).2):ℝ) = (slotScalar pick u:ℝ) := Int.cast_natCast _
  have hv : ((label (choiceNode pick v).2):ℝ) = (slotScalar pick v:ℝ) := Int.cast_natCast _
  rw [hu,hv]
  rfl

set_option maxHeartbeats 400000 in
theorem unscaled_canonical_atom (m : SignedBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (u v : (PhysicalState K J))
    (hdis : distinctBands m) (hP : ∀ i p, p∈m.s i → p≤P)
    (E : (Finset (PrimeTag P))) (x y : Draw P)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) E)
    (hk : canonicalChoice pick v ∈ choices m J d P u v)
    (hAmp : middle u v E E x y ≠ 0) :
    ((((J+1)^K:ℕ):ℝ):ℂ) *
      (fullWeight m d u v (canonicalChoice pick v)*middle u v E E x y) =
      pairWeight m d (sharedKey u.2 pick) (choiceNode pick u) (choiceNode pick v) := by
  let D := sharedKey u.2 pick
  let B := slotScalar pick u
  let A := slotScalar pick v
  let ν := bandV m.s
  have hIn : reused (v,canonicalChoice pick v) (E.image tagValue)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hi).2
    exact disjoint_left.mp hF (incoming_tag hk i p he.symm) hp
  have hOut : leaving u (canonicalChoice pick v) E=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hi).2
    have hu : p∈stateTags u P := mem_filter.mpr ⟨mem_univ _,i,pick i,he.symm⟩
    exact disjoint_left.mp hE hu hp
  have hmid := middle_empty_label_factor hdis hP hk hE hF hAmp hIn hOut
  have hs : (((J+1)^K:ℕ):ℝ) * slotPrefactor ν ((d:ℝ)/D) J =
      (∏ i, (ν i)⁻¹) * ((d:ℝ)/D) := by
    have h : (((J+1)^K:ℕ):ℝ)≠0 := by positivity
    unfold slotPrefactor
    rw [Fintype.card_fin,← Nat.cast_pow,← mul_assoc,← mul_assoc,mul_inv_cancel₀ h,one_mul]
  have hs' := congrArg (fun z : ℝ => (z:ℂ)) hs
  simp only [Complex.ofReal_mul] at hs'
  have hmid' : middle u v E E x y =
      (vWeight (choiceNode pick u).2:ℂ) * (vWeight (choiceNode pick v).2:ℂ) := hmid
  rw [hmid',w_atom,w_pair]
  exact scalar_step _ _ _ _ _ _ _ _ _ hs'


end
end SmoothPred.CResidual.C4.Empty

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real SmoothPred.D2 SmoothPred.D5 L5Box
open SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K J : ℕ} {κ : Type*} [DecidableEq κ]

set_option maxHeartbeats 1600000 in



theorem eventual_signed_strip_energy {δ τ A E H : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hA : 0 ≤ A) (hgain : τ+E < A) (hH : 0 ≤ H) :
    ∀ᶠ l : ℝ in atTop, ∀ (J : ℕ) (m : SignedBox K) (d : ℤ) (ρ : ℝ),
      0 < d → distinctBands m →
      Real.exp (l^δ) ≤ m.B → Real.log m.B ≤ H*l^τ →
      ∀ (S T : Finset (Site K)) (line : Site K → κ) (e e' : Site K → ℂ),
        (∀ i ∈ S ∪ T, tau ρ i.1 ∈ Set.Icc (1/16) 16 ∧
          (∀ k, i.2 k ∈ m.s k) ∧ ((m.B:ℝ) ≤ (nominal i:ℝ) ∧ (nominal i:ℝ) ≤ 4*m.B)) →
        (∀ x ∈ S, ∃ z : PhysicalState K J, z.1 = x.1 ∧ Source m.B z ρ ∧
          ∃ pick : Fin K → Fin (J+1), (sharedKey z.2 pick:ℤ) = d) →
        (∀ i ∈ S, ∀ j ∈ S ∪ T, line i = line j → d ∣ crossV i.1 j.1) →
        (∀ i ∈ S, ‖e i‖ ≤ 1) → (∀ j ∈ T, ‖e' j‖ ≤ 1) →
        ∀ g : Site K → ℂ,
          V5.energy S (V5.applyKernel T (gatedSigned m d (l^A) line e e') g) ≤
            9 * (l^(-E))^2 * V5.energy T g := by
  filter_upwards [eventual_signed_sites (K:=K) hδ hτ hA hgain (by norm_num : (1:ℝ)≤4096) hH] with
    l h J m d ρ hd hdis hlo hup S T line e e' hsites hanchor hdiv he he' g
  let W : ℝ := 2048*(d:ℝ)*(m.B:ℝ)
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hBR : (0:ℝ) < m.B := by exact_mod_cast m.hB
  have hW : 0 < W := by dsimp [W]; positivity
  let key (x : Site K) := (line x, signedStrip ρ d m.B x.1)
  calc
    _ ≤ (2*(1:ℝ)+1)^2 * (l^(-E))^2 * V5.energy T g :=
      V5.strip_band_energy S T key key 1 _ g ((l^(-E))^2) (sq_nonneg _) ?_ ?_
    _ = _ := by norm_num
  · intro i hi j hj hn
    have hline : line i = line j := by
      by_contra hne
      exact hn (by simp [gatedSigned,hne])
    refine ⟨hline,?_⟩
    have hn' : signed m.B (l^A) (crossV i.1 j.1/d) (nominal i) (nominal j) ≠ 0 := by
      intro e0
      apply hn
      rw [gatedSigned,if_pos hline,signedEntry,signedKernel]
      change _ * signed m.B (l^A) (crossV i.1 j.1/d) (nominal i) (nominal j) = 0
      rw [e0,mul_zero]
    have hh := signed_small _ m.hB _ _ _ _
      (hsites _ (mem_union_left _ hi)).2.2 (hsites _ (mem_union_right _ hj)).2.2 hn'
    have hcross : |crossV i.1 j.1| ≤ d * (8 * (m.B:ℤ)) := by
      have e1 := Int.mul_ediv_cancel' (hdiv i hi j (mem_union_right _ hj) hline)
      calc
        |crossV i.1 j.1| = |d * (crossV i.1 j.1/d)| := by rw [e1]
        _ = d * |crossV i.1 j.1/d| := by rw [abs_mul,abs_of_pos hd]
        _ ≤ _ := mul_le_mul_of_nonneg_left hh hd.le
    have hp := slope_close_of_cross m.hB hd
      (hsites _ (mem_union_left _ hi)).1 (hsites _ (mem_union_right _ hj)).1 hcross
    change |⌊posSlope ρ j.1 / W⌋ - ⌊posSlope ρ i.1 / W⌋| ≤ (1:ℤ)
    apply V5.floor_sub_le_abs (N:=1)
    rw [← sub_div,abs_div,abs_of_pos hW, div_le_iff₀ hW, Nat.cast_one,one_mul]
    exact hp
  · intro a ha b hb
    obtain ⟨i,hi,hkey⟩ := mem_image.mp ha
    obtain ⟨z,hz,hsource,pick,hpick⟩ := hanchor i hi
    have hdN : 0 < sharedKey z.2 pick := by exact_mod_cast (hpick.symm ▸ hd)
    have ij := V5.mem_stripNeighbours.mp hb
    have hlocal (j : Site K) (hj : j ∈ S ∪ T)
        (hk : (key j).1 = a.1) (hwidth : |(key j).2-a.2| ≤ 1) :
        signedSites m ρ 4096 d z.1 j := by
      have hdv : d ∣ crossV i.1 j.1 := hdiv i hi j hj
        ((congrArg Prod.fst hkey).trans hk.symm)
      have hbound := near_strips hW
        (show ⌊posSlope ρ i.1/W⌋ = a.2 from congrArg Prod.snd hkey)
        (show ⌊posSlope ρ j.1/W⌋ = (key j).2 from rfl) hwidth
      obtain ⟨ht,hbands,hsize⟩ := hsites j hj
      unfold signedSites localBand
      refine ⟨⟨hz.symm ▸ hdv, ht, ?_⟩,hbands,hsize⟩
      rw [hz]
      change |posSlope ρ j.1 - posSlope ρ i.1| ≤ (d:ℝ)*(m.B:ℝ)*4096
      exact hbound.trans_eq (by dsimp [W]; ring)
    have HS (j) (hj : j ∈ V5.block S key a) : signedSites m ρ 4096 d z.1 j := by
      obtain ⟨hs,hkey⟩ := mem_filter.mp hj
      exact hlocal j (mem_union_left _ hs) (congrArg Prod.fst hkey) (by rw [hkey]; norm_num)
    have HT (j) (hj : j ∈ V5.block T key b) : signedSites m ρ 4096 d z.1 j := by
      obtain ⟨ht,hkey⟩ := mem_filter.mp hj
      exact hlocal j (mem_union_right _ ht) ((congrArg Prod.fst hkey).trans ij.1.symm)
        (by rw [hkey]; exact ij.2)
    have Hloc := h J m z ρ hsource (hz ▸ (hsites i (mem_union_left _ hi)).1.2)
      hdis hlo hup pick hdN
    dsimp only at Hloc
    rw [hpick] at Hloc
    refine le_trans (le_of_eq ?_) (Hloc (V5.block S key a) (V5.block T key b) e e' HS HT
      (fun i hi => he _ (mem_filter.mp hi).1) (fun j hj => he' _ (mem_filter.mp hj).1) g)
    apply sum_congr rfl
    intro i hi
    apply congrArg (fun p : ℂ => ‖p‖^2)
    unfold V5.applyKernel
    apply sum_congr rfl
    intro j hj
    have ha' := congrArg Prod.fst (mem_filter.mp hi).2
    have hb' := congrArg Prod.fst (mem_filter.mp hj).2
    change line i = a.1 at ha'
    change line j = b.1 at hb'
    simp [gatedSigned,ha'.trans (ij.1.trans hb'.symm)]

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real SmoothPred.D2 SmoothPred.D5 L5Box
open SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.V5
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K : ℕ} {κ : Type*} [DecidableEq κ]

def signedFactor (m : SignedBox K) (e : Site K → ℂ) (x : Site K) : ℂ :=
  (tent ((nominal x:ℝ)/m.B) : ℂ)*e x

def signedBare (m : SignedBox K) (e e' : Site K → ℂ) (i j : Site K) : ℂ :=
  conj (signedFactor m e i) * signedFactor m e' j

theorem signedBare_bound (m : SignedBox K) (e e' : Site K → ℂ) (i j : Site K)
    (hi : ‖e i‖ ≤ 1) (hj : ‖e' j‖ ≤ 1) : ‖signedBare m e e' i j‖ ≤ 1 := by
  have hp (x : Site K) : 0 ≤ (nominal x:ℝ)/m.B := by
    unfold nominal label
    positivity
  have hf (e : Site K → ℂ) (x : Site K) (hx : ‖e x‖ ≤ 1) : ‖signedFactor m e x‖ ≤ 1 := by
    rw [signedFactor,norm_mul,Complex.norm_real,Real.norm_of_nonneg (tent_bounds (hp x)).1]
    exact (mul_le_mul_of_nonneg_left hx (tent_bounds (hp x)).1).trans_eq (mul_one _)
      |>.trans (tent_bounds (hp x)).2
  rw [signedBare,norm_mul,Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_left (hf e' j hj) (norm_nonneg _)).trans_eq (mul_one _)
    |>.trans (hf e i hi)

def numericalOld (m : SignedBox K) (d : ℤ) (P : ℝ)
    (line : Site K → κ) (e e' : Site K → ℂ) (V : Fin K → ℝ)
    (i j : Site K) : ℂ :=
  if line i = line j ∧ ¬ Repeat.collides i j then
    ((∏ k, (V k)⁻¹) : ℝ) • signedEntry m d P e e' i j else 0

theorem c4_numerical_factor (m : SignedBox K) (d : ℤ) (P : ℝ)
    (e e' : Site K → ℂ) (V : Fin K → ℝ) (i j : Site K) :
    Repeat.numerical V (fun i j : Site K =>
      signedBare m e e' i j * signed m.B P (crossV i.1 j.1 / d) (nominal i) (nominal j)) i j =
      ((∏ k, (V k)⁻¹) : ℝ) • signedEntry m d P e e' i j := by
  unfold Repeat.numerical signedEntry signedKernel vTent signedBare signedFactor
  change _ • _ = _ • (conj ((vWeight i.2:ℂ) * _) * ((vWeight j.2:ℂ) * _) * _)
  simp only [Complex.real_smul,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  change _ = _
  rw [show Repeat.tagRoot i.2 = vWeight i.2 from rfl,
    show Repeat.tagRoot j.2 = vWeight j.2 from rfl]
  simp only [nominal, crossV, L5Kernel.det]
  ring

theorem numerical_old_error (m : SignedBox K) (d : ℤ) (P ρ : ℝ)
    (hd : d ≠ 0) (hP : 0 ≤ P)
    (S T : Finset (Site K)) (line : Site K → κ) (e e' : Site K → ℂ)
    (V : Fin K → ℝ) (hV : ∀ k, 0 < V k)
    (hn : ∀ k, ∑ q ∈ m.s k, Repeat.atoms m.s V k q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ k q, q ∈ m.s k → Repeat.atoms m.s V k q ≤ ε)
    (hpos : ∀ i ∈ S ∪ T, (∃ w, V5.det i.1 w = 1) ∧
      1/16 ≤ tau ρ i.1 ∧ tau ρ i.1 ≤ 16 ∧
      i.2 ∈ Fintype.piFinset m.s ∧ ∀ k, 0 < i.2 k)
    (hsize : ∀ i ∈ S ∪ T, (m.B : ℤ) ≤ nominal i ∧ nominal i ≤ 4 * (m.B : ℤ))
    (hdiv : ∀ i ∈ S, ∀ j ∈ T, line i = line j → d ∣ crossV i.1 j.1)
    (he : ∀ i ∈ S, ‖e i‖ ≤ 1) (he' : ∀ j ∈ T, ‖e' j‖ ≤ 1)
    (x : Site K → ℂ) :
    Real.sqrt (V5.energy S (fun i =>
      ((∏ k, (V k)⁻¹) : ℝ) • V5.applyKernel T (gatedSigned m d P line e e') x i -
        V5.applyKernel T (numericalOld m d P line e e' V) x i)) ≤
      (257 * ((K:ℝ) * ε) * (1+100*P^3)) * Real.sqrt (V5.energy T x) := by
  classical
  let eligible (i j : Site K) := line i = line j ∧ |crossV i.1 j.1/d| ≤ 8*(m.B:ℤ)
  let orig (i j : Site K) := line i = line j ∧ ¬ Repeat.collides i j
  let origK := numericalOld m d P line e e' V
  let g (i j : Site K) := signedBare m e e' i j
  let newV := Repeat.numerical V (fun i j : Site K =>
    g i j * signed m.B P (V5.det i.1 j.1 / d) (Repeat.tagProduct i.2) (Repeat.tagProduct j.2))
  have cross_det (i j : Site K) : V5.det i.1 j.1 = crossV i.1 j.1 := by
    unfold V5.det crossV
    ring
  have hnom (i : Site K) : V5.Repeat.tagProduct i.2 = nominal i := rfl
  have hsite (i) (hi : i ∈ S ∪ T) :
      (m.B:ℝ) ≤ (nominal i:ℝ) ∧ (nominal i:ℝ) ≤ 4*(m.B:ℝ) := by
    exact ⟨by exact_mod_cast (hsize i hi).1, by exact_mod_cast (hsize i hi).2⟩
  have Hab := Repeat.c4_repeat_error S T m.B m.hB P hP d hd 1 ρ 1 m.s V g origK eligible orig
    hV zero_lt_one hn ε hε ha
    (fun i hi => by simpa only [V5.rootCoord,one_mul,tau] using hpos i hi)
    (fun i hi => hsize i hi) (fun i hi j hj hii => by
      rw [cross_det]
      exact ⟨hdiv i hi j hj hii.1,hii.2,signedBare_bound _ _ _ _ _ (he _ hi) (he' _ hj)⟩) x
  have Hbind (i) (hi : i ∈ S) (j) (hj : j ∈ T) :
      V5.expandedKernel origK eligible Repeat.collides orig newV i j =
        ((∏ k, (V k)⁻¹) : ℝ) • gatedSigned m d P line e e' i j := by
    have hnum := c4_numerical_factor m d P e e' V i j
    have hnew : newV i j = ((∏ k, (V k)⁻¹) : ℝ) • signedEntry m d P e e' i j := by
      simpa only [newV,g,cross_det,hnom] using hnum
    by_cases hline : line i = line j
    · by_cases hr : Repeat.collides i j
      · by_cases hh : |crossV i.1 j.1/d| ≤ 8*(m.B:ℤ)
        · simp [V5.expandedKernel,V5.addedKernel,origK,numericalOld,hline,hr,gatedSigned,eligible,orig,hh,hnew]
        · have hz : signed m.B P (crossV i.1 j.1/d) (nominal i) (nominal j) = 0 := by
            by_contra hz
            exact hh (signed_small _ m.hB _ _ _ _
              (hsite i (mem_union_left _ hi)) (hsite j (mem_union_right _ hj)) hz)
          have hz' : signedEntry m d P e e' i j = 0 := by
            unfold signedEntry signedKernel
            change _ * signed m.B P (crossV i.1 j.1/d) (nominal i) (nominal j) = 0
            rw [hz,mul_zero]
          simp [V5.expandedKernel,V5.addedKernel,origK,numericalOld,hline,hr,gatedSigned,eligible,orig,hh,hz']
      · simp [V5.expandedKernel,V5.addedKernel,origK,numericalOld,hline,hr,gatedSigned]
    · simp [V5.expandedKernel,V5.addedKernel,origK,numericalOld,hline,gatedSigned,eligible]
  have Hact (i) (hi : i ∈ S) :
    V5.applyKernel T (V5.expandedKernel origK eligible Repeat.collides orig newV) x i =
     ((∏ k, (V k)⁻¹) : ℝ) • V5.applyKernel T (gatedSigned m d P line e e') x i := by
    unfold V5.applyKernel
    rw [Finset.smul_sum]
    exact sum_congr rfl fun j hj => by rw [Hbind i hi j hj,smul_mul_assoc]
  rw [V5.energy] at Hab ⊢
  have heq :
    (∑ i ∈ S, ‖(V5.applyKernel T (V5.expandedKernel origK eligible Repeat.collides orig newV) x i -
      V5.applyKernel T origK x i)‖^2) =
      ∑ i ∈ S, ‖((∏ k, (V k)⁻¹) : ℝ) • V5.applyKernel T (gatedSigned m d P line e e') x i -
        V5.applyKernel T (numericalOld m d P line e e' V) x i‖^2 := by
    exact sum_congr rfl fun i hi => by rw [Hact i hi]
  rw [← heq]
  simpa only [Fintype.card_fin] using Hab

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4.Empty
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box (SignedBox bandV bandMu sliceMarks tent)
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

theorem oldBlock_eq (m : SignedBox K) (d D : ℕ) :
    oldBlock m d D =
      numericalOld m D m.D (fun _ => ()) (fun _ => 1)
        (fun _ => (((d:ℝ)/D:ℝ):ℂ)) (bandV m.s) := by
  funext u v
  simp only [oldBlock,pairWeight,numericalOld,true_and]

set_option maxHeartbeats 1000000 in
theorem entry_eq (m : SignedBox K) (d : ℕ) {B : Type*}
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P))) (pick : ((Fin K → Fin (J+1)))) (x y : Draw P × B)
    {ρ : ℝ} (h : CFrame m pos mask ρ)
    (hL : ∀ z, slotListOK (carrier m).bands (pos z).2)
    (hP : ∀ i p, p∈m.s i → p≤P)
    (hx : emptyIndexOK pos mask m d pick x) (hy : emptyIndexOK pos mask m d pick y)
    (hK : emptyKey pick (pos x.2) (mask x.2) x.1=emptyKey pick (pos y.2) (mask y.2) y.1) :
    unscaledFixedEmptyMat pos mask m d (fullWeight m d) pick x y =
      oldBlock m d (sharedKey (pos x.2).2 pick)
        (choiceNode pick (pos x.2)) (choiceNode pick (pos y.2)) := by
  have hpu := (h.source x.2).prim
  have hpv := (h.source y.2).prim
  have hu := hL x.2
  have hv := hL y.2
  have hE := h.held x.2
  have hF := h.held y.2
  have hM := And.intro hx.2.1 hy.2.1
  have hD := hx.2.2
  have hdv := retained_product_dvd (m:=carrier m) h.disj pick hu hP hpu hpv hK
  have hg := emptySlots_eq_if m d pos mask pick x y h.disj hpu hpv hu hv hE hF hx.1 hy.1 hK hP hM hD
  unfold unscaledFixedEmptyMat fixedEmptyMat
  change (↑((J+1)^K:ℕ):ℝ) •
    (∑ k ∈ fixedEmptySlots pos mask m d pick x y,
      fullWeight m d (pos x.2) (pos y.2) k * amp pos mask x y) = _
  rw [hg]
  split
  · rename_i he
    simp only [sum_singleton,Complex.real_smul,oldBlock,ite_eq_left he.1]
    have hk : canonicalChoice pick (pos y.2)∈choices m J d P (pos x.2) (pos y.2) :=
      (canonical_choice_iff (congrArg Prod.fst hK) hu hv hP hM hD hdv).mpr he
    have hA := canonical_middle_nonzero h.disj hpu hpv hE hF hx.1 hy.1 hK hk
    have hh : mask x.2=mask y.2 := congrArg (fun k : EmptyKey K J P => k.2.1) hK
    unfold amp
    rw [←hh] at hA hF ⊢
    exact unscaled_canonical_atom m d pick (pos x.2) (pos y.2) h.disj hP
      (mask x.2) x.1 y.1 hE hF hk hA
  · rename_i he
    rw [sum_empty,smul_zero]
    exact (zero_gate _ _ hdv (size_of_nominal (node_nominal _ _) hx.2.1)
      (size_of_nominal (node_nominal _ _) hy.2.1) he).symm


end
end SmoothPred.CResidual.C4.Empty

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5

theorem sqrt_energy_triangle {I : Type*} (S : Finset I) (f g : I → ℂ) :
    Real.sqrt (energy S (fun i => f i + g i)) ≤
      Real.sqrt (energy S f) + Real.sqrt (energy S g) := by
  classical
  let a : EuclideanSpace ℂ (↥S) := WithLp.toLp 2 (fun i => f i.1)
  let b : EuclideanSpace ℂ (↥S) := WithLp.toLp 2 (fun i => g i.1)
  have hh := norm_add_le a b
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at hh
  have hs (k : I → ℝ) : (∑ i : ↥S, k i.1) = ∑ i ∈ S, k i := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach S k
  simp only [a,b,WithLp.ofLp_add,WithLp.ofLp_toLp,Pi.add_apply] at hh
  unfold energy
  rw [← hs (fun i => ‖f i + g i‖^2),← hs (fun i => ‖f i‖^2),← hs (fun i => ‖g i‖^2)]
  exact hh

theorem sqrt_energy_real_smul {I : Type*} (S : Finset I) (c : ℝ) (hc : 0 ≤ c) (f : I → ℂ) :
    Real.sqrt (energy S (fun i => c • f i)) = c * Real.sqrt (energy S f) := by
  simp only [energy,norm_smul,Real.norm_of_nonneg hc,mul_pow,← mul_sum,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

end SmoothPred.V5

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real SmoothPred.D2 SmoothPred.D5 L5Box
open SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K : ℕ} {κ : Type*} [DecidableEq κ]

theorem numerical_old_norm (m : SignedBox K) (d : ℤ) (P ρ : ℝ)
    (hd : d ≠ 0) (hP : 0 ≤ P)
    (S T : Finset (Site K)) (line : Site K → κ) (e e' : Site K → ℂ)
    (V : Fin K → ℝ) (hV : ∀ k, 0 < V k)
    (hn : ∀ k, ∑ q ∈ m.s k, V5.Repeat.atoms m.s V k q = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ k q, q ∈ m.s k → V5.Repeat.atoms m.s V k q ≤ ε)
    (hpos : ∀ i ∈ S ∪ T, (∃ w, V5.det i.1 w = 1) ∧
      1/16 ≤ tau ρ i.1 ∧ tau ρ i.1 ≤ 16 ∧
      i.2 ∈ Fintype.piFinset m.s ∧ ∀ k, 0 < i.2 k)
    (hsize : ∀ i ∈ S ∪ T, (m.B : ℤ) ≤ nominal i ∧ nominal i ≤ 4 * (m.B : ℤ))
    (hdiv : ∀ i ∈ S, ∀ j ∈ T, line i = line j → d ∣ crossV i.1 j.1)
    (he : ∀ i ∈ S, ‖e i‖ ≤ 1) (he' : ∀ j ∈ T, ‖e' j‖ ≤ 1)
    (x : Site K → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmain : V5.energy S (V5.applyKernel T (gatedSigned m d P line e e') x) ≤
      δ^2 * V5.energy T x) :
    Real.sqrt (V5.energy S (V5.applyKernel T (numericalOld m d P line e e' V) x)) ≤
      ((∏ k, (V k)⁻¹)*δ + 257 * ((K:ℝ) * ε) * (1+100*P^3)) *
        Real.sqrt (V5.energy T x) := by
  let f := V5.applyKernel T (gatedSigned m d P line e e') x
  let g := V5.applyKernel T (numericalOld m d P line e e' V) x
  let C := ∏ k, (V k)⁻¹
  have hc : 0 ≤ C := prod_nonneg fun k _ => (inv_pos.mpr (hV k)).le
  have heq : g = (fun i => C • f i + -(C • f i - g i)) := by funext i; abel
  have H₀ := numerical_old_error m d P ρ hd hP S T line e e' V hV hn ε hε ha
    hpos hsize hdiv he he' x
  have H₁ : Real.sqrt (V5.energy S f) ≤ δ * Real.sqrt (V5.energy T x) := by
    exact (Real.sqrt_le_sqrt hmain).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ])
  change Real.sqrt (V5.energy S g) ≤ _
  calc
    _ = Real.sqrt (V5.energy S (fun i => C • f i + -(C • f i - g i))) :=
      congrArg (fun g => Real.sqrt (V5.energy S g)) heq
    _ ≤ Real.sqrt (V5.energy S (fun i => C • f i)) +
          Real.sqrt (V5.energy S (fun i => -(C • f i - g i))) :=
      V5.sqrt_energy_triangle _ _ _
    _ ≤ _ := by
      rw [V5.sqrt_energy_real_smul _ _ hc,add_mul]
      have H₂ : V5.energy S (fun i => -(C • f i - g i)) =
          V5.energy S (fun i => C • f i - g i) := by simp only [V5.energy,norm_neg]
      rw [H₂]
      exact add_le_add ((mul_le_mul_of_nonneg_left H₁ hc).trans_eq (by simp only [C]; ring)) H₀

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Filter Real SmoothPred.D2 SmoothPred.D5 L5Box
open SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {K : ℕ} {κ : Type*} [DecidableEq κ]

set_option maxHeartbeats 2000000 in
theorem eventual_numerical_old {A E v : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hv : 0 < v) (hgain : E+2 < A) :
    ∀ᶠ l : ℝ in atTop, ∀ (J : ℕ) (m : SignedBox K) (d : ℤ) (ρ : ℝ),
      0 < d → distinctBands m → Real.exp (l^(1/20:ℝ)) ≤ m.B → Real.log m.B ≤ l →
      ∀ (S T : Finset (Site K)) (line : Site K → κ) (e e' : Site K → ℂ)
        (V : Fin K → ℝ),
        (∀ k, v ≤ V k) → (∀ k, ∑ q ∈ m.s k, V5.Repeat.atoms m.s V k q = 1) →
        (∀ k q, q ∈ m.s k → Real.exp (l^(1/20:ℝ)) ≤ q) →
        (∀ i ∈ S ∪ T, (∃ w, V5.det i.1 w = 1) ∧ tau ρ i.1 ∈ Set.Icc (1/16) 16 ∧
          (∀ k, i.2 k ∈ m.s k) ∧ (m.B:ℤ) ≤ nominal i ∧ nominal i ≤ 4*(m.B:ℤ)) →
        (∀ x ∈ S, ∃ z : PhysicalState K J, z.1 = x.1 ∧ Source m.B z ρ ∧
          ∃ pick : Fin K → Fin (J+1), (sharedKey z.2 pick:ℤ)=d) →
        (∀ i ∈ S, ∀ j ∈ S ∪ T, line i = line j → d ∣ crossV i.1 j.1) →
        (∀ i ∈ S, ‖e i‖ ≤ 1) → (∀ j ∈ T, ‖e' j‖ ≤ 1) →
        ∀ x : Site K → ℂ,
          V5.energy S (V5.applyKernel T (numericalOld m d (l^A) line e e' V) x) ≤
            (l^(-E))^2 * V5.energy T x := by
  have hC : 0 < v⁻¹ := inv_pos.mpr hv
  filter_upwards [
    eventual_signed_strip_energy (K:=K) (κ:=κ) (δ:=1/20) (τ:=1) (E:=E+1) (H:=1)
      (by norm_num) (by norm_num) hA (by linarith) (by norm_num),
    V5.Repeat.eventual_repeat_price K v 1 (1/20) A (E+1) hv (by norm_num) (by norm_num)
      hA (by positivity),
    shrink_power (C:=3*v⁻¹^K+1) (by linarith : -(E+1) < -E) (by norm_num : (0:ℝ)<1),
    eventually_gt_atTop (1:ℝ)] with l hmain hrepeat hsmall hl
  intro J m d ρ hd hdis hlB hUB S T line e e' V hV hnorm htag hpos hanchor hdiv he he' x
  let price := v⁻¹ * exp (-(l^(1/20:ℝ)))
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have hv' (k : Fin K) : 0 < V k := hv.trans_le (hV k)
  have hpa (k q) (hq : q ∈ m.s k) : V5.Repeat.atoms m.s V k q ≤ price :=
    V5.Repeat.atoms_bound m.s V v hv hV hq _ (htag k q hq)
  have ht (i : Site K) (hi : i ∈ S ∪ T) :
      tau ρ i.1 ∈ Set.Icc (1/16) 16 ∧ (∀ k, i.2 k ∈ m.s k) ∧
        (m.B : ℝ) ≤ (nominal i : ℝ) ∧ (nominal i : ℝ) ≤ 4*m.B := by
    obtain ⟨_,ht,hb,ha,hh⟩ := hpos i hi
    exact ⟨ht,hb,by exact_mod_cast ha,by exact_mod_cast hh⟩
  have hpp (i : Site K) (hi : i ∈ S ∪ T) :
      (∃ w, V5.det i.1 w = 1) ∧ 1/16 ≤ tau ρ i.1 ∧ tau ρ i.1 ≤ 16 ∧
        i.2 ∈ Fintype.piFinset m.s ∧ ∀ k, 0 < i.2 k := by
    obtain ⟨hw,ht,hb,_,_⟩ := hpos i hi
    exact ⟨hw,ht.1,ht.2,Fintype.mem_piFinset.mpr hb,
      fun k => (m.hp k _ (hb k)).pos⟩
  have h1 := hmain J m d ρ hd hdis hlB (by simpa using hUB) S T line e e'
    ht hanchor hdiv he he' x
  have h2 := numerical_old_norm m d (l^A) ρ hd.ne' (by positivity) S T line e e' V
    hv' hnorm price hprice hpa hpp (fun i hi => (hpos i hi).2.2.2)
    (fun i hi j hj => hdiv i hi j (mem_union_right _ hj)) he he' x
    (3*l^(-(E+1))) (by positivity)
    (by convert h1 using 1 <;> ring)
  have hprod : (∏ k, (V k)⁻¹) ≤ v⁻¹^K := by
    have hh := prod_le_prod₀ (s := (univ : Finset (Fin K))) (fun k _ => (inv_pos.mpr (hv' k)).le)
      (fun k _ => inv_anti₀ hv (hV k))
    simpa only [prod_const,card_univ,Fintype.card_fin] using hh
  have hr' : 257 * ((K:ℝ)*price) * (1+100*(l^A)^3) ≤ l^(-(E+1)) := by
    simpa only [price,one_mul] using hrepeat
  have hcoeff : (∏ k, (V k)⁻¹)*(3*l^(-(E+1))) + 257 * ((K:ℝ)*price)*(1+100*(l^A)^3) ≤ l^(-E) := by
    refine (add_le_add (mul_le_mul_of_nonneg_right hprod (by positivity)) hr').trans ?_
    rw [one_mul] at hsmall
    convert hsmall using 1 <;> ring
  have H := h2.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  have ha0 : 0 ≤ V5.energy S (V5.applyKernel T (numericalOld m d (l^A) line e e' V) x) :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have hb0 : 0 ≤ V5.energy T x := sum_nonneg (fun _ _ => sq_nonneg _)
  have H' := pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
  rwa [Real.sq_sqrt ha0,mul_pow,Real.sq_sqrt hb0] at H'

end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4.Empty
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.PhaseBV SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box (SignedBox bandV bandMu bandMu_one sliceMarks tent)
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

theorem band_normalized (m : SignedBox K) (h : ∀ i, 1/4 ≤ bandV m.s i) (k : Fin K) :
    ∑ q ∈ m.s k, V5.Repeat.atoms m.s (bandV m.s) k q = 1 := by
  refine Eq.trans ?_ (bandMu_one h k)
  apply sum_congr rfl
  intro q hq
  rw [Repeat.atoms,ite_eq_left hq,mul_inv,bandMu]

def PointOK (m : SignedBox K) (ρ : ℝ) (i : Site K) :=
  (∃ w, V5.det i.1 w = 1) ∧ tau ρ i.1 ∈ Set.Icc (1/16) 16 ∧
    (∀ k, i.2 k ∈ m.s k) ∧ (m.B:ℤ) ≤ nominal i ∧ nominal i ≤ 4*(m.B:ℤ)

theorem point_ok {B : Type*}
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P))) (pick : ((Fin K → Fin (J+1)))) (x : Draw P × B)
    {ρ : ℝ} (h : CFrame m pos mask ρ) (hL : ∀ z, slotListOK (carrier m).bands (pos z).2)
    (hx : emptyIndexOK pos mask m d pick x) :
    PointOK m ρ (choiceNode pick (pos x.2)) := by
  let z := (pos x.2).1
  have hu : unitRow z (smallCompanion z) := (smallCompanion_spec (h.source x.2).prim).1
  refine ⟨⟨smallCompanion z,?_⟩,⟨(h.source _).lo,h.upper _⟩,fun k => (hL x.2 k).2 (pick k),?_⟩
  · change V5.det z (smallCompanion z) = 1
    rw [V5.det,mul_comm (smallCompanion z).1]
    exact hu
  · change (m.B:ℤ) ≤ (slotScalar pick (pos x.2):ℤ) ∧
      (slotScalar pick (pos x.2):ℤ) ≤ 4*(m.B:ℤ)
    exact_mod_cast (mem_filter.mp hx.2.1).2

def SiteSet (m : SignedBox K) (J d D : ℕ) (ρ : ℝ) (S : Finset (Site K)) : Prop :=
  d ≤ D ∧ (∀ x ∈ S, PointOK m ρ x) ∧
    (∀ x ∈ S, ∃ z : PhysicalState K J, z.1 = x.1 ∧ Source m.B z ρ ∧
      ∃ pick : Fin K → Fin (J+1), (sharedKey z.2 pick:ℤ) = (D:ℤ)) ∧
    (∀ i ∈ S, ∀ j ∈ S, (D:ℤ) ∣ crossV i.1 j.1)

theorem site_set {B : Type*} (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    {ρ : ℝ} (h : CFrame m pos mask ρ)
    (hL : ∀ z, slotListOK (carrier m).bands (pos z).2)
    (hP : ∀ i p, p∈m.s i → p≤P) (pick : ((Fin K → Fin (J+1))))
    (S : Finset (Draw P × B)) (key : EmptyKey K J P)
    (hs : ∀ x ∈ S, emptyIndexOK pos mask m d pick x ∧
      emptyKey pick (pos x.2) (mask x.2) x.1 = key)
    (z : Draw P × B) (hz : z ∈ S) :
    let D := sharedKey (pos z.2).2 pick
    (∀ x ∈ S, sharedKey (pos x.2).2 pick = D) ∧
    SiteSet m J d D ρ (S.image (fun x => choiceNode pick (pos x.2))) := by
  dsimp only
  have hk x hx y hy := (hs x hx).2.trans (hs y hy).2.symm
  have hD x hx := sharedKey_of_same_retained pick (congrArg Prod.fst (hk x hx z hz))
  refine ⟨hD,(hs z hz).1.2.2.1,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact point_ok pos mask pick x h hL (hs x hx).1
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨pos x.2,rfl,h.source x.2,pick,congrArg Nat.cast (hD x hx)⟩
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [← hD x hx]
    exact retained_product_dvd (m:=carrier m) h.disj pick (hL x.2) hP
      (h.source _).prim (h.source _).prim (hk x hx y hy)



end
end SmoothPred.CResidual.C4.Empty

end


section
namespace SmoothPred.CResidual.C4.Empty
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box (SignedBox bandV bandMu sliceMarks tent)
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P : ℕ}

private theorem same_key {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (K : I → A) (M : Matrix I I ℂ) (p : I → Prop) [DecidablePred p]
    {ε : ℝ} (hε : 0≤ε) (hs : ∀ i j, M i j ≠ 0 → K i = K j)
    (hr : ∀ S : Finset I, ∀ f : I → ℂ,
      V5.energy S (V5.applyKernel S M f) = V5.energy (S.filter p) (V5.applyKernel (S.filter p) M f))
    (hl : ∀ S : Finset I, ∀ a : A, (∀ x ∈ S, p x ∧ K x = a) → ∀ f : I → ℂ,
      V5.energy S (V5.applyKernel S M f) ≤ ε^2 * V5.energy S f) :
    ‖M‖ ≤ ε := by
  apply matrix_norm_of_energy _ _ hε
  intro f
  let key : I → A × ℤ := fun x => (K x,0)
  have hb (a : A × ℤ) (b : A × ℤ) (h : b ∈ stripNeighbours 0 a) :
      V5.energy (V5.block univ key a) (V5.applyKernel (V5.block univ key b) M f) ≤
        ε^2 * V5.energy (V5.block univ key b) f := by
    obtain ⟨hy₁,hy₂⟩ := mem_stripNeighbours.mp h
    have he : b=a := Prod.ext hy₁.symm (by have := abs_le.mp hy₂; omega)
    subst b
    let S := V5.block univ key a
    have hak : ∀ x ∈ S.filter p, p x ∧ K x = a.1 := by
      intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      have hk : key x = a := (mem_filter.mp hx).2
      exact ⟨hp,congrArg Prod.fst hk⟩
    have hmono : V5.energy (S.filter p) f ≤ V5.energy S f := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _; positivity
    exact (hr S f).trans_le ((hl _ a.1 hak f).trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg ε)))
  have hh := strip_band_energy univ univ key key 0 M f (ε^2) (sq_nonneg ε)
    (fun i _ j _ hn => ⟨hs i j hn,by simp [key]⟩) (fun a _ b h => hb a b h)
  norm_num at hh
  exact hh

set_option maxHeartbeats 900000 in
theorem empty_slice_norm_of_blockEnergy {B : Type*} [Fintype B]
    (m : SignedBox K) (d : ℕ) (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    {s ε : ℝ} (hFrame : CFrame m pos mask s) (hε : 0 ≤ ε)
    (hLocal : ∀ (pick : ((Fin K → Fin (J+1)))) (S : Finset (Draw P × B)) (key : EmptyKey K J P),
      (∀ x ∈ S, emptyIndexOK pos mask m d pick x ∧ emptyKey pick (pos x.2) (mask x.2) x.1 = key) →
      ∀ f : Draw P × B → ℂ,
        V5.energy S (V5.applyKernel S (unscaledFixedEmptyMat pos mask m d (fullWeight m d) pick) f) ≤
          ε^2 * V5.energy S f) :
    ‖cMatrix m d pos mask (fullWeight m d) ∅ ∅‖ ≤ ε := by
  apply slice_empty_norm_le_pick_bound pos mask m d (fullWeight m d)
  intro pick
  have hp := fun z => (hFrame.source z).prim
  exact same_key (fun x : Draw P × B => emptyKey pick (pos x.2) (mask x.2) x.1)
    (unscaledFixedEmptyMat pos mask m d (fullWeight m d) pick)
    (emptyIndexOK pos mask m d pick) hε
    (fun i j hn => (unscaled_empty_support pos mask m d pick (fullWeight m d) hp hFrame.held i j hn).1)
    (fun S => empty_block_restrict pos mask m d pick (fullWeight m d) hp hFrame.held S S)
    (hLocal pick)

end
end SmoothPred.CResidual.C4.Empty

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.L5Box (SignedBox bandV bandMu sliceMarks tent)
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {K J P d : ℕ} {m : SignedBox K}

namespace Empty
theorem eventual_site_bound {E A : ℝ} (he : 0 ≤ E) (ha : 0 ≤ A)
    (hgain : 2 + E < A) (K : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (J d D : ℕ) (m : SignedBox K) (ρ : ℝ),
      distinctBands m → (∀ k, 1/4 ≤ bandV m.s k) → 0 < d → m.D = l^A →
      exp (l^((1:ℝ)/20)) ≤ m.B → log m.B ≤ l →
      (∀ i p, p ∈ m.s i → exp (l^((1:ℝ)/20)) ≤ (p:ℝ)) →
      ∀ S, SiteSet m J d D ρ S →
        ∀ g : Site K → ℂ, V5.energy S (V5.applyKernel S (oldBlock m d D) g) ≤
          (l^(-E))^2 * V5.energy S g := by
  filter_upwards [eventual_numerical_old (K:=K) (κ:=Unit) ha he
    (by norm_num : (0:ℝ) < 1/4) (by linarith)] with
    l h J d D m ρ hdis hv hd hm hlo hup htag S hs g
  have hp := hd.trans_le hs.1
  rw [oldBlock_eq,hm]
  refine h J m D ρ (by exact_mod_cast hp) hdis hlo hup S S (fun _ => ()) (fun _ => 1)
    (fun _ => (((d:ℝ)/D:ℝ):ℂ)) (bandV m.s) hv (band_normalized m hv) htag ?_
    hs.2.2.1 ?_ (by simp) ?_ g
  · rw [union_idempotent]
    exact hs.2.1
  · rw [union_idempotent]
    exact fun i hi j hj _ => hs.2.2.2 i hi j hj
  · intro i hi
    have hD : 0 < (D:ℝ) := by exact_mod_cast hp
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ d/(D:ℝ))]
    exact (div_le_one hD).mpr (Nat.cast_le.mpr hs.1)

private theorem pull_site_energy {I T : Type*} [DecidableEq T] (S : Finset I) (j : I → T) (f : I → ℂ)
    (M : I → I → ℂ) (N : T → T → ℂ) (hinj : Set.InjOn j ↑S)
    (he : ∀ x ∈ S, ∀ y ∈ S, M x y = N (j x) (j y))
    (ε : ℝ) (hn : ∀ g, V5.energy (S.image j) (V5.applyKernel (S.image j) N g) ≤
      ε^2 * V5.energy (S.image j) g) :
    V5.energy S (V5.applyKernel S M f) ≤ ε^2 * V5.energy S f := by
  have hmap : Set.MapsTo j S (S.image j) := fun _ hx => mem_image_of_mem _ hx
  have hh := hn (pad S j f)
  unfold V5.energy at hh ⊢
  rw [pad_energy hmap hinj f, sum_image hinj] at hh
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro x hx
  apply congrArg (fun z : ℂ => ‖z‖^2)
  unfold V5.applyKernel
  rw [pad_sum hmap hinj f (fun t z => N (j x) t * z) (by simp)]
  exact sum_congr rfl fun y hy => by rw [he x hx y hy]

set_option maxHeartbeats 1000000 in
theorem fixed_block_bound {B : Type*} (m : SignedBox K) (d : ℕ)
    (pos : B → PhysicalState K J) (mask : B → Finset (PrimeTag P)) {s ε : ℝ}
    (hf : CFrame m pos mask s)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hL : ∀ b, slotListOK (carrier m).bands (pos b).2)
    (hsite : ∀ D S, SiteSet m J d D s S →
      ∀ g : Site K → ℂ, V5.energy S (V5.applyKernel S (oldBlock m d D) g) ≤ ε^2 * V5.energy S g)
    (pick : Fin K → Fin (J+1)) (S : Finset (Draw P × B)) (key : EmptyKey K J P)
    (hs : ∀ x ∈ S, emptyIndexOK pos mask m d pick x ∧
      emptyKey pick (pos x.2) (mask x.2) x.1 = key) (f : Draw P × B → ℂ) :
    V5.energy S (V5.applyKernel S (unscaledFixedEmptyMat pos mask m d (fullWeight m d) pick) f) ≤
      ε^2 * V5.energy S f := by
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨hD,hT⟩ := site_set pos mask hf hL hP pick S key hs z hz
    let j : Draw P × B → Site K := fun x => choiceNode pick (pos x.2)
    have hi : Set.InjOn j (↑S) :=
      (compatibleKey_node_inj pos mask hf.inj m d pick hf.disj hL key).mono
        (fun x hx => hs x hx)
    refine pull_site_energy S j f _ _ hi ?_ ε (hsite _ _ hT)
    intro x hx y hy
    rw [entry_eq m d pos mask pick x y hf hL hP (hs x hx).1 (hs y hy).1
      ((hs x hx).2.trans (hs y hy).2.symm),hD x hx]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn,V5.energy]
end Empty

theorem eventual_empty_bound {E A : ℝ} (he : 0 ≤ E) (ha : 0 ≤ A)
    (hgain : 2 + E < A) (K : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (B : Type) [Fintype B] (P d : ℕ) (m : SignedBox K)
      (pos : B → PhysicalState K (marks 1 l)) (mask : B → Finset (PrimeTag P)) (s : ℝ),
      CFrame m pos mask s → 0 < d → m.D = l^A →
      exp (l^((1:ℝ)/20)) ≤ m.B → log m.B ≤ l →
      (∀ i p, p ∈ m.s i → p ≤ P) →
      (∀ i p, p ∈ m.s i → exp (l^((1:ℝ)/20)) ≤ (p:ℝ)) →
      (∀ b, slotListOK (carrier m).bands (pos b).2) →
      ‖cMatrix m d pos mask (fullWeight m d) ∅ ∅‖ ≤ l^(-E) := by
  filter_upwards [Empty.eventual_site_bound he ha hgain K,eventually_gt_atTop (0:ℝ)] with
    l h hl B fi P d m pos mask s hf hd hm hlo hup hP htag hL
  exact Empty.empty_slice_norm_of_blockEnergy m d pos mask hf (by positivity)
    (Empty.fixed_block_bound m d pos mask hf hP hL
      (fun D => h (marks 1 l) d D m s hf.disj hf.harmonic hd hm hlo hup htag))



end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.L5Box
open Finset Real Filter L5 TransitionMarkFibre D6
open scoped Classical Topology
noncomputable section

theorem actual_major (η : ℝ) (hη : η ∈ Set.Ioo (0:ℝ) (1/4))
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ K : ℕ, 1≤K ∧ MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong :=
  Offset.select_major (fun he hh hg K => CResidual.C4.eventual_empty_bound he hh hg K)
    η hη A hA

theorem eventual_actual_major (η : ℝ) (hη : η ∈ Set.Ioo (0:ℝ) (1/4)) :
    ∀ᶠ A : ℝ in atTop,
      ∃ K : ℕ, 1≤K ∧ MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong :=
  (eventually_ge_atTop (1:ℝ)).mono fun A hA => actual_major η hη A hA


end
end SmoothPred.L5Box

end


section
namespace SmoothPred.Assembly



theorem exactGoal_of_fixedRankDecay (h : FixedRankDecay) : ExactGoal :=
  exactGoal_of_majorLong_and_decay L5Box.eventual_actual_major h

theorem exactGoal_of_decay (h : FixedRankDecay) : ExactGoal :=
  exactGoal_of_fixedRankDecay h


end SmoothPred.Assembly

end


section
namespace SmoothPred.Assembly
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Filter Finset SmoothPred.D6 SmoothPred.D5



def ChartAtThreshold : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ 174 < d6ReuseExponent 1 K ∧
    ∀ᶠ A : ℝ in atTop, ChartAnalytic K (constD K) loD A 88

theorem threshold_of_fixedRankDecay (h : FixedRankDecay) : ChartAtThreshold := by
  obtain ⟨K,hk,hr,e,f,g,R,he,hf,hg,hR,hd⟩ := h
  refine ⟨K,hk,hr,?_⟩
  filter_upwards [eventually_ge_atTop (((88:ℝ)+2)/min e f)] with A hA
  exact chart_of_decay he hf hg hR (by norm_num) hA hd

theorem exactGoal_of_majorLong_and_chart
    (hMajor : ∀ η ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ A : ℝ in atTop,
      ∃ K : ℕ, 1≤K ∧ MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong)
    (h : ChartAtThreshold) : ExactGoal := by
  obtain ⟨K,hk,hr,ha⟩ := h
  apply exactGoal_of_majorLong_and_emptyMiddle hMajor
  refine ⟨K,hk,hr,?_⟩
  filter_upwards [ha] with A hA
  exact emptyMiddle_of_chart_analytic loD_pos (by norm_num : (0:ℝ) ≤ 87)
    (by norm_num; exact hA)


end SmoothPred.Assembly

end


section
namespace SmoothPred.Assembly

theorem exactGoal_of_chart_at_threshold (h : ChartAtThreshold) : ExactGoal :=
  exactGoal_of_majorLong_and_chart L5Box.eventual_actual_major h

end SmoothPred.Assembly

end


section
open Finset Real Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV SmoothPred.V2.Count
open SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

def PrincipalDecay (K : ℕ) (C v e f g R : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P q : ℕ) [NeZero q]
      (a : ℤ) (β : ℝ)
      (μ : Fin K → ℕ → ℝ) (ν : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
    m.BandData 1 L C v P μ ν Z Δ ε → Geometry m L C d → SpacingData 1 L Z Δ ε →
    Int.gcd a (q:ℤ)=1 → (q:ℝ) ≤ exp (L^(1/20:ℝ)) →
    |β| * (m.M:ℝ)*m.N ≤ 16*exp (L^(1/20:ℝ)) →
    ∀ s ∈ Set.Icc (1:ℝ) 16, ∀ t ∈ Set.Icc (1:ℝ) 2, ∀ ρ ∈ Set.Icc (0:ℝ) 1,
      ∀ γ : DetOneRows (ZMod q), ∀ D (S T : Finset (Repeat.Node (Fin K))),
        ∀ H : ChartEnvelope m d D (coordRadius (d6PathLength 1 L) (m.H d)) q ρ S T,
        ∀ F : ↥(S∪T)→ℂ,
        V5.energy univ (V5.applyKernel univ
          (H.principalKernel β (m.U d:ℝ) m.height s t a γ) F) ≤
          (R*((q:ℝ)^(-e)*(1+|transitionOscillation m d D β s t|)^(-f)+(m.B:ℝ)^(-g))*
            (1+log (2+(m.B:ℝ)^(1/300:ℝ))))^2 * V5.energy univ F

theorem principal_of_power {K : ℕ} {C v e f g R E A : ℝ} (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hA : (E+2)/min e f ≤ A) (h : PrincipalDecay K C v e f g R) :
    PrincipalEstimate K C v A E := by
  filter_upwards [h,eventually_geometry_budget he hf hg hR hE hA C] with L hdec hnum
  intro m d P q iq a β μ ν Z Δ ε hBand hG hSpace hGcd hq hβ hMinor s hs t ht ρ hρ γ D S T env F
  have hscale := (transitionOscillation_scale m hG.pos ⟨env.dLo,env.dHi⟩ β s t hs ht).1
  have hcap := (hnum m q β _ hG (NeZero.pos q) hscale hMinor).2
  have hlog := Real.log_nonneg
    (show 1 ≤ 2+(m.B:ℝ)^(1/300:ℝ) by linarith [rpow_nonneg (Nat.cast_nonneg (α:=ℝ) m.B) (1/300:ℝ)])
  apply (hdec m d P q a β μ ν Z Δ ε hBand hG hSpace hGcd hq hβ s hs t ht ρ hρ γ D S T env F).trans
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcap 2)
  unfold V5.energy
  positivity

end SmoothPred.TransitionMarkFibre.MarkBox.VZone

namespace SmoothPred.Assembly
open SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.TransitionMarkFibre.MarkBox.VZone SmoothPred.D6

def PrincipalAtThreshold : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ 174 < d6ReuseExponent 1 K ∧
    ∀ᶠ A : ℝ in atTop, PrincipalEstimate K (constD K) loD A 89

theorem exactGoal_of_principal (h : PrincipalAtThreshold) : ExactGoal := by
  obtain ⟨K,hk,hr,ha⟩ := h
  apply exactGoal_of_chart_at_threshold
  refine ⟨K,hk,hr,?_⟩
  filter_upwards [ha] with A hA
  exact chart_of_principal (by norm_num : (0:ℝ) ≤ 88) (by norm_num; exact hA)

theorem exactGoal_of_principal_decay {K : ℕ} {e f g R : ℝ}
    (hk : 1 ≤ K) (hr : 174 < d6ReuseExponent 1 K)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hR : 0 ≤ R)
    (h : PrincipalDecay K (constD K) loD e f g R) : ExactGoal := by
  apply exactGoal_of_principal
  refine ⟨K,hk,hr,?_⟩
  filter_upwards [eventually_ge_atTop (((89:ℝ)+2)/min e f)] with A hA
  exact principal_of_power he hf hg hR (by norm_num) hA h


end SmoothPred.Assembly
end

end


section
namespace SmoothPred.V5PhysicalCutoff

open Set Metric SmoothPred.M1Operator SmoothPred.M1Fibre SmoothPred.M1Energy SmoothPred.M1BadTubes SmoothPred.M1BadForm
open scoped NNReal

noncomputable section

set_option maxHeartbeats 400000 in
def coordBump : ContDiffBump (0 : Vec) := ⟨1000000,2000000,by norm_num,by norm_num⟩
set_option maxHeartbeats 400000 in
def parameterBump : ContDiffBump (0 : Vec) := ⟨48,49,by norm_num,by norm_num⟩
set_option maxHeartbeats 400000 in
def scalarBump : ContDiffBump (3/2 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
set_option maxHeartbeats 400000 in
def linearBump : ContDiffBump (257/32 : ℝ) := ⟨255/32,8,by norm_num,by norm_num⟩

set_option maxHeartbeats 400000 in
def oneEnd (p : Vec) (x : X) : ℝ :=
  coordBump x.1 * scalarBump x.2 * linearBump (dot p x.1)

set_option maxHeartbeats 400000 in
def cutoff (p : Vec) (x y : X) : ℂ :=
  (parameterBump p * oneEnd p x * oneEnd p y : ℝ)

set_option maxHeartbeats 400000 in
def packedCut (z : Vec×(X×X)) : ℂ := cutoff z.1 z.2.1 z.2.2

set_option maxHeartbeats 400000 in
theorem oneEnd_contDiff {n : ℕ∞} : ContDiff ℝ n (Function.uncurry oneEnd) := by
  have h1 : ContDiff ℝ n (fun z : Vec×X => coordBump z.2.1) :=
    coordBump.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ n (fun z : Vec×X => scalarBump z.2.2) :=
    scalarBump.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ n (fun z : Vec×X => linearBump (dot z.1 z.2.1)) := by
    apply linearBump.contDiff.comp
    unfold dot
    fun_prop
  exact (h1.mul h2).mul h3

set_option maxHeartbeats 400000 in
theorem packedCut_contDiff {n : ℕ∞} : ContDiff ℝ n packedCut := by
  let iL (z : Vec×(X×X)) : Vec×X := (z.1,z.2.1)
  let iR (z : Vec×(X×X)) : Vec×X := (z.1,z.2.2)
  have hL : ContDiff ℝ n iL := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hR : ContDiff ℝ n iR := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have h1 : ContDiff ℝ n (fun z : Vec×(X×X) => parameterBump z.1) := by
    change ContDiff ℝ n (parameterBump ∘ (Prod.fst : Vec×(X×X) → Vec))
    exact parameterBump.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ n ((Function.uncurry oneEnd) ∘ iL) := (oneEnd_contDiff (n:=n)).comp hL
  have h3 : ContDiff ℝ n ((Function.uncurry oneEnd) ∘ iR) := (oneEnd_contDiff (n:=n)).comp hR
  have hRe : ContDiff ℝ n (fun z : Vec×(X×X) => parameterBump z.1*oneEnd z.1 z.2.1*oneEnd z.1 z.2.2) := by
    change ContDiff ℝ n (fun z : Vec×(X×X) =>
      parameterBump z.1*((Function.uncurry oneEnd) ∘ iL) z*((Function.uncurry oneEnd) ∘ iR) z)
    exact (h1.mul h2).mul h3
  have hCo : ContDiff ℝ n (fun r : ℝ => (r:ℂ)) := Complex.ofRealCLM.contDiff
  change ContDiff ℝ n ((fun r : ℝ => (r:ℂ)) ∘
    (fun z : Vec×(X×X) => parameterBump z.1*oneEnd z.1 z.2.1*oneEnd z.1 z.2.2))
  exact hCo.comp hRe

set_option maxHeartbeats 400000 in
theorem cutoff_contDiff (p : Vec) {n : ℕ∞} : ContDiff ℝ n (Function.uncurry (cutoff p)) := by
  let ins (z : X×X) : Vec×(X×X) := (p,z)
  have hIns : ContDiff ℝ n ins := contDiff_const.prodMk contDiff_id
  change ContDiff ℝ n (packedCut ∘ ins)
  exact (packedCut_contDiff (n:=n)).comp hIns

set_option maxHeartbeats 400000 in
theorem oneEnd_eq_one (p : Vec) (x : X)
    (hx : ‖x.1‖≤1000000) (hy : x.2∈Icc (1:ℝ) 2) (hlin : dot p x.1∈Icc (1/16:ℝ) 16) :
    oneEnd p x=1 := by
  have h1 : coordBump x.1=1 := coordBump.one_of_mem_closedBall
    (by simpa [coordBump,mem_closedBall_iff_norm] using hx)
  have h2 : scalarBump x.2=1 := scalarBump.one_of_mem_closedBall (by
    rw [mem_closedBall_iff_norm,Real.norm_eq_abs,abs_le]
    change -(1/2:ℝ)≤x.2-3/2 ∧ x.2-3/2≤1/2
    constructor <;> linarith [hy.1,hy.2])
  have h3 : linearBump (dot p x.1)=1 := linearBump.one_of_mem_closedBall (by
    rw [mem_closedBall_iff_norm,Real.norm_eq_abs,abs_le]
    change -(255/32:ℝ)≤dot p x.1-257/32 ∧ dot p x.1-257/32≤255/32
    constructor <;> linarith [hlin.1,hlin.2])
  simp [oneEnd,h1,h2,h3]

set_option maxHeartbeats 400000 in
theorem cutoff_eq_one (p : Vec) (x y : X) (hp : ‖p‖≤48)
    (hx : ‖x.1‖≤1000000) (hx₂ : x.2∈Icc (1:ℝ) 2) (hlx : dot p x.1∈Icc (1/16:ℝ) 16)
    (hy : ‖y.1‖≤1000000) (hy₂ : y.2∈Icc (1:ℝ) 2) (hly : dot p y.1∈Icc (1/16:ℝ) 16) :
    cutoff p x y=1 := by
  have h0 : parameterBump p=1 := parameterBump.one_of_mem_closedBall
    (by simpa [parameterBump,mem_closedBall_iff_norm] using hp)
  simp [cutoff,h0,oneEnd_eq_one p x hx hx₂ hlx,oneEnd_eq_one p y hy hy₂ hly]

set_option maxHeartbeats 400000 in
theorem oneEnd_le_one (p : Vec) (x : X) : 0≤oneEnd p x ∧ oneEnd p x≤1 := by
  unfold oneEnd
  exact ⟨mul_nonneg (mul_nonneg coordBump.nonneg scalarBump.nonneg) linearBump.nonneg,
    mul_le_one₀ (mul_le_one₀ coordBump.le_one scalarBump.nonneg scalarBump.le_one)
      linearBump.nonneg linearBump.le_one⟩

set_option maxHeartbeats 400000 in
theorem cutoff_norm (p : Vec) (x y : X) : ‖cutoff p x y‖≤1 := by
  unfold cutoff
  rw [Complex.norm_real,Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg parameterBump.nonneg (oneEnd_le_one p x).1) (oneEnd_le_one p y).1)]
  exact mul_le_one₀ (mul_le_one₀ parameterBump.le_one (oneEnd_le_one p x).1 (oneEnd_le_one p x).2)
    (oneEnd_le_one p y).1 (oneEnd_le_one p y).2

set_option maxHeartbeats 400000 in
theorem oneEnd_support (p : Vec) (x : X) (hn : oneEnd p x≠0) :
    x∈rect 2000000 (1/2) 3 ∧ (1/32:ℝ)≤ |dot p x.1| := by
  obtain ⟨h12,h3⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h12
  have hvec : x.1 ∈ Function.support coordBump := h1
  have hscale : x.2 ∈ Function.support scalarBump := h2
  have hlin : dot p x.1 ∈ Function.support linearBump := h3
  rw [coordBump.support_eq,mem_ball_iff_norm,sub_zero] at hvec
  rw [scalarBump.support_eq,mem_ball_iff_norm,Real.norm_eq_abs] at hscale
  rw [linearBump.support_eq,mem_ball_iff_norm,Real.norm_eq_abs] at hlin
  change ‖x.1‖<2000000 at hvec
  change |x.2-3/2|<1 at hscale
  change |dot p x.1-257/32|<8 at hlin
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hvec
  obtain ⟨h1x,h1y⟩ := max_lt_iff.mp hvec
  obtain ⟨hxL,hxR⟩ := abs_lt.mp hscale
  obtain ⟨hfL,_⟩ := abs_lt.mp hlin
  exact ⟨⟨⟨abs_le.mp h1x.le,abs_le.mp h1y.le⟩,⟨by linarith,by linarith⟩⟩,
    (show (1/32:ℝ)≤dot p x.1 by linarith).trans (le_abs_self _)⟩

set_option maxHeartbeats 400000 in
theorem cutoff_support (p : Vec) (x y : X) (hn : cutoff p x y≠0) :
    x∈rect 2000000 (1/2) 3 ∧ y∈rect 2000000 (1/2) 3 ∧ (1/32:ℝ)≤ |dot p x.1| := by
  have hprod : parameterBump p*oneEnd p x*oneEnd p y ≠ 0 := by
    intro h
    exact hn (by simp [cutoff,h])
  obtain ⟨hpx,hy⟩ := mul_ne_zero_iff.mp hprod
  have hx := (mul_ne_zero_iff.mp hpx).2
  exact ⟨(oneEnd_support p x hx).1,(oneEnd_support p y hy).1,(oneEnd_support p x hx).2⟩

set_option maxHeartbeats 400000 in
theorem packedCut_hasCompactSupport : HasCompactSupport packedCut := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Vec×(X×X)) (2000000:ℝ))
  intro z hn
  have hC : cutoff z.1 z.2.1 z.2.2≠0 := hn
  have h0 : parameterBump z.1≠0 := by
    intro h
    exact hC (by simp [cutoff,h])
  have hp : z.1∈Function.support parameterBump := h0
  rw [parameterBump.support_eq,mem_ball_iff_norm,sub_zero] at hp
  change ‖z.1‖<49 at hp
  obtain ⟨hx,hy,_⟩ := cutoff_support _ _ _ hC
  have hxVec := norm_in_box z.2.1.1 2000000 hx.1
  have hyVec := norm_in_box z.2.2.1 2000000 hy.1
  have hxS : ‖z.2.1.2‖≤2000000 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩
  have hyS : ‖z.2.2.2‖≤2000000 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
  rw [mem_closedBall_iff_norm,sub_zero,Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  rw [Prod.norm_def] at hp
  exact max_le (by linarith) (max_le (max_le hxVec hxS) (max_le hyVec hyS))

set_option maxHeartbeats 400000 in
theorem packedCut_derivatives (m : ℕ) :
    ∃ C, 0≤C ∧ ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i packedCut z‖≤C :=
  packedCut_hasCompactSupport.exists_bound_iteratedFDeriv packedCut_contDiff m

set_option maxHeartbeats 400000 in
theorem cutoff_uniform_fderiv :
    ∃ C, 0≤C ∧ ∀ p (z : X×X), ‖fderiv ℝ (Function.uncurry (cutoff p)) z‖≤C := by
  obtain ⟨C,hC⟩ := (packedCut_contDiff (n:=1)).continuous_fderiv (by norm_num)
    |>.bounded_above_of_compact_support (packedCut_hasCompactSupport.fderiv (𝕜:=ℝ))
  let C₀ : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  refine ⟨C₀,NNReal.coe_nonneg _,?_⟩
  have hLip : LipschitzWith C₀ packedCut :=
    lipschitzWith_of_nnNorm_fderiv_le (packedCut_contDiff (n:=1)).differentiable_one
      (fun z => (hC z).trans (le_max_left _ _))
  intro p z
  have hL : LipschitzWith C₀ (Function.uncurry (cutoff p)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := hLip.dist_le_mul (p,x) (p,y)
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hh
    exact hh
  exact norm_fderiv_le_of_lipschitz ℝ hL







end
end SmoothPred.V5PhysicalCutoff

end


section
open Finset Set
open scoped Classical
noncomputable section
namespace SmoothPred.V4.Actual

open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.M3
open SmoothPred.M1Fibre (dot)
open SmoothPred.M1Sharp SmoothPred.V5PhysicalCutoff
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

theorem ChartEnvelope.windowLinear_norm : ‖C.windowLinear‖≤48 := by
  have h := C.linear.choose_spec.choose_spec
  unfold ChartEnvelope.windowLinear
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (h.1.trans (by norm_num)) h.2.1

theorem ChartEnvelope.windowPoint_on_core (u : ↥(S∪T)) :
    ‖(C.windowPoint u).1‖≤1000000 ∧ (C.windowPoint u).2∈Set.Icc (1:ℝ) 2 ∧
      dot C.windowLinear (C.windowPoint u).1∈Set.Icc (1/16:ℝ) 16 := by
  obtain ⟨_,h1,h2,h3,h4⟩ := C.sample_domain u
  have hB : 0<(m.B:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt m.hB)
  have hA1 := (Real.rpow_pos_of_pos hB ((1:ℝ)/10)).trans_le C.scale₁
  have hA2 := (Real.rpow_pos_of_pos hB ((1:ℝ)/10)).trans_le C.scale₂
  have h₃ : (m.B:ℝ)≤((C.sample u).2.2:ℝ) := by exact_mod_cast h3
  have h₄ : ((C.sample u).2.2:ℝ)<2*(m.B:ℝ) := by exact_mod_cast h4
  constructor
  · change ‖(((C.sample u).1:ℝ)/C.A₁,((C.sample u).2.1:ℝ)/C.A₂)‖≤1000000
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,
      abs_of_pos hA1,abs_of_pos hA2]
    exact max_le ((div_le_iff₀ hA1).mpr (h1.trans (by nlinarith)))
      ((div_le_iff₀ hA2).mpr (h2.trans (by nlinarith)))
  · refine ⟨?_,?_⟩
    · change ((C.sample u).2.2:ℝ)/(m.B:ℝ)∈Set.Icc 1 2
      exact ⟨(le_div_iff₀ hB).mpr (by simpa using h₃),(div_le_iff₀ hB).mpr h₄.le⟩
    · rw [C.windowPoint_linear]
      exact (C.nodes _ u.property).2.2.1

theorem ChartEnvelope.cutoff_eq_one (u v : ↥(S∪T)) :
    V5PhysicalCutoff.cutoff C.windowLinear (C.windowPoint u) (C.windowPoint v)=1 := by
  obtain ⟨hu,huz,hup⟩ := C.windowPoint_on_core u
  obtain ⟨hv,hvz,hvp⟩ := C.windowPoint_on_core v
  exact V5PhysicalCutoff.cutoff_eq_one _ _ _ C.windowLinear_norm hu huz hup hv hvz hvp

end SmoothPred.V4.Actual
end

end
