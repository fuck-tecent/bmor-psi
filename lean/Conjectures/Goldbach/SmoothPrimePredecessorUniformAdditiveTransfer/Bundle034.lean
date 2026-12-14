import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle018
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle022
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle025
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle027
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle033

section
open Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4.Register SmoothPred.V5
open SmoothPred.V2.Count SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P d q : ℕ} {m : MarkBox K}

def originalGate (D : ℕ) (u v : Repeat.Node (Fin K)) : Prop :=
  crossV u.1 v.1 = (D:ℤ) *
    ((Repeat.tagProduct u.2:ℤ)-(Repeat.tagProduct v.2:ℤ)) ∧ ¬ Repeat.collides u v

theorem canonicalChoice_eq_of_pick {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))} {k : PhysicalChoice K J}
    (hk : k∈m.fullChoices J d P u v) (hp : choicePick k=pick) :
    k=canonicalChoice pick v := by
  subst pick
  funext i
  refine Prod.ext (show (k i).1 = (canonicalChoice (choicePick k) v i).1 from rfl) ?_
  have h := congrFun (PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
    (padGate d) u v k hk i) (k i).1
  rw [Function.update_self] at h
  exact h.symm

theorem emptySlots_eq_if (m : MarkBox K) (d : ℕ) {B : Type*}
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P))) (pick : ((Fin K → Fin (J+1)))) (x y : Draw P × B)
    (hpu : IsCoprime (pos x.2).1.1 (pos x.2).1.2)
    (hpv : IsCoprime (pos y.2).1.1 (pos y.2).1.2)
    (hu : slotListOK m.bands (pos x.2).2) (hv : slotListOK m.bands (pos y.2).2)
    (hE : Disjoint (stateTags (pos x.2) P) (mask x.2))
    (hF : Disjoint (stateTags (pos y.2) P) (mask y.2))
    (ha : supportedDraw (pos x.2) (mask x.2) x.1)
    (hb : supportedDraw (pos y.2) (mask y.2) y.1)
    (hK : emptyKey pick (pos x.2) (mask x.2) x.1=emptyKey pick (pos y.2) (mask y.2) y.1)
    (hP : ∀ i p, p∈m.s i → p≤P)
    (hM : slotScalar pick (pos x.2)∈m.A ∧ slotScalar pick (pos y.2)∈m.A)
    (hD : d ≤ sharedKey (pos x.2).2 pick ∧ sharedKey (pos x.2).2 pick<2*d) :
    fixedEmptySlots pos mask m d pick x y =
      if originalGate (sharedKey (pos x.2).2 pick) (choiceNode pick (pos x.2)) (choiceNode pick (pos y.2))
      then {canonicalChoice pick (pos y.2)} else ∅ := by
  let u := pos x.2
  let v := pos y.2
  let k := canonicalChoice pick v
  let X := fixedEmptySlots pos mask m d pick x y
  let D := sharedKey u.2 pick
  have hc : k∈m.fullChoices J d P u v ↔ originalGate D (choiceNode pick u) (choiceNode pick v) := by
    have hh := canonical_choice_iff (congrArg Prod.fst hK) hu hv hP hM hD
    exact hh.trans and_comm
  have hk' : k∈X ↔ k∈m.fullChoices J d P u v := by
    constructor
    · intro h
      exact (mem_filter.mp (mem_filter.mp h).1).1
    · intro h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h,canonical_middle_nonzero hpu hpv hE hF ha hb hK h,?_⟩,rfl⟩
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
  change X = if originalGate D (choiceNode pick u) (choiceNode pick v) then {k} else ∅
  by_cases h : originalGate D (choiceNode pick u) (choiceNode pick v)
  · rw [ite_eq_left h]
    have hin : k∈X := hk'.mpr (hc.mpr h)
    exact subset_antisymm (fun l hl => mem_singleton.mpr (huniq l hl))
      (by simpa only [singleton_subset_iff] using hin)
  · rw [ite_eq_right h]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact h (hc.mp (hk'.mp (huniq l hl ▸ hl)))

def tagProductNat (a : Fin K → ℕ) : ℕ := ∏ i, a i

def transitionAngle (D : ℕ) (U V s t ρ β : ℝ)
    (u v : Repeat.Node (Fin K)) : ℝ :=
  β*((realPlaced U V s t ρ u.1).1*(realPlaced U V s t ρ v.1).2/(D*tagProductNat u.2:ℕ) -
    (realPlaced U V s t ρ v.1).1*(realPlaced U V s t ρ u.1).2/(D*tagProductNat v.2:ℕ))

def transitionRawPhase (D d : ℕ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (u v : Repeat.Node (Fin K)) : ℂ :=
  (((d:ℝ)/(D:ℝ)):ℂ) * ξ (tagProductNat v.2) * star (ξ (tagProductNat u.2)) *
    e (transitionAngle D U V s t ρ β u v) *
    modularChar a (edgeModAngle γ (D*tagProductNat u.2) (D*tagProductNat v.2) u.1 v.1)

theorem transitionRawPhase_le_one [NeZero q] (D d : ℕ) (hd : 0 < d) (hD : d ≤ D)
    (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ b, ‖ξ b‖ ≤ 1) (γ : (DetOneRows (ZMod q)))
    (u v : Repeat.Node (Fin K)) :
    ‖transitionRawPhase D d β U V s t ρ a ξ γ u v‖ ≤ 1 := by
  unfold transitionRawPhase
  simp only [norm_mul,norm_star,e_norm,modularChar_norm,mul_one]
  have hp : (0:ℝ)<D := Nat.cast_pos.mpr (hd.trans_le hD)
  rw [← Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)]
  calc
    _ ≤ (d:ℝ)/D*‖ξ (tagProductNat v.2)‖ :=
      mul_le_of_le_one_right (by positivity) (hξ _)
    _ ≤ (d:ℝ)/D := mul_le_of_le_one_right (by positivity) (hξ _)
    _ ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hD)

end SmoothPred.V4.Actual
end

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4.Register SmoothPred.V5
open SmoothPred.V2.Count SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P d q : ℕ} [NeZero q]

theorem unscaled_canonical_atom (m : MarkBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (u v : (PhysicalState K J))
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (hdis : m.disjoint) (hP : ∀ i p, p∈m.s i → p≤P)
    (E : (Finset (PrimeTag P))) (x y : Draw P)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) E)
    (hk : canonicalChoice pick v∈m.fullChoices J d P u v)
    (hAmp : middle u v E E x y≠0) :
    ((((J+1)^K:ℕ):ℝ):ℂ) *
      (modelEdgeValue ν d β U V s t ρ a ξ γ u v (canonicalChoice pick v)*middle u v E E x y) =
      Repeat.numerical ν (transitionRawPhase (sharedKey u.2 pick) d β U V s t ρ a ξ γ)
        (choiceNode pick u) (choiceNode pick v) := by
  let op := canonicalOp pick u v
  let D := sharedKey u.2 pick
  let B := tagProductNat (choiceNode pick u).2
  let A := tagProductNat (choiceNode pick v).2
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
  have hsrc : op.srcProd = D*B := by rw [SlotOp.srcProd_eq,mul_comm]; rfl
  have hdst : op.dstProd = D*A := by rw [SlotOp.dstProd_eq,mul_comm]; rfl
  have harg : op.phaseArg (realPlaced U V s t ρ u.1) (realPlaced U V s t ρ v.1) β =
      transitionAngle D U V s t ρ β (choiceNode pick u) (choiceNode pick v) := by
    unfold SlotOp.phaseArg transitionAngle
    rw [hsrc,hdst]
    rfl
  have hs : (((J+1)^K:ℕ):ℝ) * slotPrefactor ν ((d:ℝ)/D) J =
      (∏ i, (ν i)⁻¹) * ((d:ℝ)/D) := by
    have h : (((J+1)^K:ℕ):ℝ)≠0 := by positivity
    unfold slotPrefactor
    rw [Fintype.card_fin,← Nat.cast_pow,← mul_assoc,← mul_assoc,mul_inv_cancel₀ h,one_mul]
  have hs' := congrArg (fun z : ℝ => (z:ℂ)) hs
  simp only [Complex.ofReal_mul] at hs'
  unfold modelEdgeValue
  change ((((J+1)^K:ℕ):ℝ):ℂ) *
    ((op.edgeWeight (realPlaced U V s t ρ u.1) (realPlaced U V s t ρ v.1) β
      (fun x => ((slotPrefactor ν (d/x) J:ℝ):ℂ)) ξ e *
      modularChar a (edgeModAngle γ op.srcProd op.dstProd u.1 v.1)) * middle u v E E x y) = _
  rw [hmid]
  unfold SlotOp.edgeWeight Repeat.numerical transitionRawPhase
  simp only [Complex.real_smul,Complex.ofReal_mul]
  change ((((J+1)^K:ℕ):ℝ):ℂ) *
    (((((slotPrefactor ν ((d:ℝ)/D) J : ℝ):ℂ) * ξ A * star (ξ B) *
      e (op.phaseArg (realPlaced U V s t ρ u.1) (realPlaced U V s t ρ v.1) β) *
      modularChar a (edgeModAngle γ op.srcProd op.dstProd u.1 v.1)) *
      (((Repeat.tagRoot (choiceNode pick u).2):ℂ) *
       ((Repeat.tagRoot (choiceNode pick v).2):ℂ)))) = _
  rw [harg,hsrc,hdst]
  rw [show ((((J+1)^K:ℕ):ℝ):ℂ) *
    (((((slotPrefactor ν ((d:ℝ)/D) J:ℝ):ℂ)*ξ A*star (ξ B)*
      e (transitionAngle D U V s t ρ β (choiceNode pick u) (choiceNode pick v))*
      modularChar a (edgeModAngle γ (D*B) (D*A) u.1 v.1))*
      (((Repeat.tagRoot (choiceNode pick u).2):ℂ)*((Repeat.tagRoot (choiceNode pick v).2):ℂ)))) =
    (((((J+1)^K:ℕ):ℝ):ℂ)*((slotPrefactor ν ((d:ℝ)/D) J:ℝ):ℂ)) *
      (ξ A * star (ξ B) * e (transitionAngle D U V s t ρ β (choiceNode pick u) (choiceNode pick v)) *
        modularChar a (edgeModAngle γ (D*B) (D*A) u.1 v.1) *
        ((Repeat.tagRoot (choiceNode pick u).2:ℂ)*(Repeat.tagRoot (choiceNode pick v).2:ℂ))) by ring,
    hs']
  simp only [Complex.ofReal_div]
  dsimp only [A,B,D,choiceNode]
  ring

theorem unscaled_fixed_entry_eq (m : MarkBox K) (d : ℕ) {B : Type*}
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P))) (pick : ((Fin K → Fin (J+1)))) (x y : Draw P × B)
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (hdis : m.disjoint)
    (hpu : IsCoprime (pos x.2).1.1 (pos x.2).1.2)
    (hpv : IsCoprime (pos y.2).1.1 (pos y.2).1.2)
    (hu : slotListOK m.bands (pos x.2).2) (hv : slotListOK m.bands (pos y.2).2)
    (hE : Disjoint (stateTags (pos x.2) P) (mask x.2))
    (hF : Disjoint (stateTags (pos y.2) P) (mask y.2))
    (ha : supportedDraw (pos x.2) (mask x.2) x.1)
    (hb : supportedDraw (pos y.2) (mask y.2) y.1)
    (hK : emptyKey pick (pos x.2) (mask x.2) x.1=emptyKey pick (pos y.2) (mask y.2) y.1)
    (hP : ∀ i p, p∈m.s i → p≤P)
    (hM : slotScalar pick (pos x.2)∈m.A ∧ slotScalar pick (pos y.2)∈m.A)
    (hD : d ≤ sharedKey (pos x.2).2 pick ∧ sharedKey (pos x.2).2 pick<2*d) :
    unscaledFixedEmptyMat pos mask m d (modelEdgeValue ν d β U V s t ρ a ξ γ)
      pick x y =
      if originalGate (sharedKey (pos x.2).2 pick) (choiceNode pick (pos x.2)) (choiceNode pick (pos y.2))
      then Repeat.numerical ν (transitionRawPhase (sharedKey (pos x.2).2 pick) d β U V s t ρ a ξ γ)
        (choiceNode pick (pos x.2)) (choiceNode pick (pos y.2)) else 0 := by
  have hg := emptySlots_eq_if m d pos mask pick x y hpu hpv hu hv hE hF ha hb hK hP hM hD
  unfold unscaledFixedEmptyMat fixedEmptyMat
  change (↑((J+1)^K:ℕ):ℝ) •
    (∑ k ∈ fixedEmptySlots pos mask m d pick x y,
      modelEdgeValue ν d β U V s t ρ a ξ γ (pos x.2) (pos y.2) k * amp pos mask x y) = _
  rw [hg]
  split
  · rename_i he
    simp only [sum_singleton,Complex.real_smul]
    have hk : canonicalChoice pick (pos y.2)∈m.fullChoices J d P (pos x.2) (pos y.2) :=
      (canonical_choice_iff (congrArg Prod.fst hK) hu hv hP hM hD).mpr (and_comm.mp he)
    have hA := canonical_middle_nonzero hpu hpv hE hF ha hb hK hk
    have hh : mask x.2=mask y.2 := congrArg (fun k : EmptyKey K J P => k.2.1) hK
    unfold amp at *
    rw [←hh] at hA hF ⊢
    exact unscaled_canonical_atom m d pick (pos x.2) (pos y.2) ν β U V s t ρ a ξ γ hdis hP
      (mask x.2) x.1 y.1 hE hF hk hA
  · simp

end SmoothPred.V4.Actual
end

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5

variable {I J A B : Type*} [DecidableEq A] [DecidableEq B]

def block (S : Finset I) (key : I → A) (a : A) : Finset I :=
  S.filter (fun i => key i = a)

private theorem block_row_square (S : Finset B) (z : B → ℂ) (N : ℕ)
    (hN : S.card ≤ N) :
    ‖∑ j ∈ S, z j‖^2 ≤ (N : ℝ) * ∑ j ∈ S, ‖z j‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (∑ j ∈ S, z j)) (norm_sum_le S z) 2
  apply h.trans
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (f := fun _ => (1:ℝ)) (g := fun j => ‖z j‖^2) (r := fun j => ‖z j‖)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  exact (by simpa using hcs : (∑ j ∈ S, ‖z j‖)^2 ≤ (S.card:ℝ) * ∑ j ∈ S, ‖z j‖^2).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (sum_nonneg fun _ _ => sq_nonneg _))





theorem neighbour_block_energy (S : Finset I) (T : Finset J)
    (key : I → A) (key' : J → B) (neigh : A → Finset B)
    (M : I → J → ℂ) (x : J → ℂ) (R C : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hrow : ∀ a ∈ S.image key, (neigh a).card ≤ R)
    (hcol : ∀ b ∈ T.image key', ((S.image key).filter (fun a => b ∈ neigh a)).card ≤ C)
    (hzero : ∀ i ∈ S, ∀ j ∈ T, key' j ∉ neigh (key i) → M i j = 0)
    (hlocal : ∀ a ∈ S.image key, ∀ b ∈ neigh a,
      energy (block S key a) (applyKernel (block T key' b) M x) ≤
        δ * energy (block T key' b) x) :
    energy S (applyKernel T M x) ≤
      (R : ℝ) * (C : ℝ) * δ * energy T x := by
  classical
  have hpartition (i : I) (hi : i ∈ S) :
      applyKernel T M x i = ∑ b ∈ neigh (key i), applyKernel (block T key' b) M x i := by
    unfold applyKernel
    let T' := T.filter (fun j => key' j ∈ neigh (key i))
    have hchange : (∑ j ∈ T, M i j * x j) = ∑ j ∈ T', M i j * x j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      by_cases hh : key' j ∈ neigh (key i)
      · rw [if_pos hh]
      · rw [if_neg hh,hzero i hi j hj hh,zero_mul]
    rw [hchange,← sum_fiberwise_of_maps_to (s:=T') (t:=neigh (key i))
      (g:=key') (fun j hj => (mem_filter.mp hj).2)]
    apply sum_congr rfl
    intro b hb
    congr 1
    ext j
    simp only [T', block, mem_filter]
    exact ⟨fun ⟨⟨hj,_⟩,he⟩ => ⟨hj,he⟩, fun ⟨hj,he⟩ => ⟨⟨hj,he.symm ▸ hb⟩,he⟩⟩
  have hS (i : I) (hi : i ∈ S) : key i ∈ S.image key := mem_image_of_mem key hi
  have hdecomp :
    (∑ i ∈ S, ∑ b ∈ neigh (key i), ‖applyKernel (block T key' b) M x i‖^2) =
      ∑ a ∈ S.image key, ∑ b ∈ neigh a,
        energy (block S key a) (applyKernel (block T key' b) M x) := by
    rw [← sum_fiberwise_of_maps_to hS]
    apply sum_congr rfl
    intro a ha
    change (∑ i ∈ block S key a, ∑ b ∈ neigh (key i), _) = _
    trans ∑ i ∈ block S key a, ∑ b ∈ neigh a, ‖applyKernel (block T key' b) M x i‖^2
    · apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    · exact sum_comm
  have htarget (b : B) (hb : b ∉ T.image key') :
      block T key' b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hb (mem_image.mpr (mem_filter.mp hj |>.imp id id |> fun ⟨h₁,h₂⟩ => ⟨j,h₁,h₂⟩))
  have hcolCount :
      (∑ a ∈ S.image key, ∑ b ∈ neigh a, energy (block T key' b) x) ≤
        (C : ℝ) * energy T x := by
    have hc' (a : A) :
        (∑ b ∈ neigh a, energy (block T key' b) x) =
          ∑ b ∈ T.image key', if b ∈ neigh a then energy (block T key' b) x else 0 := by
      rw [← sum_filter]
      symm
      apply sum_subset
      · intro b hb
        exact (mem_filter.mp hb).2
      · intro b hb hbb
        rw [htarget b (fun hmem => hbb (mem_filter.mpr ⟨hmem,hb⟩)), energy, sum_empty]
    simp only [hc']
    rw [sum_comm]
    calc
      _ = ∑ b ∈ T.image key', (((S.image key).filter (fun a => b ∈ neigh a)).card : ℝ) *
          energy (block T key' b) x := by
        apply sum_congr rfl
        intro b hb
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ T.image key', (C : ℝ) * energy (block T key' b) x := by
        apply sum_le_sum
        intro b hb
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol b hb)
          (sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by
        rw [← mul_sum]
        congr 1
        exact sum_fiberwise_of_maps_to (s:=T) (g:=key') (fun j hj => mem_image_of_mem key' hj) (fun j => ‖x j‖^2)
  calc
    _ ≤ ∑ i ∈ S, (R : ℝ) * ∑ b ∈ neigh (key i), ‖applyKernel (block T key' b) M x i‖^2 := by
      apply sum_le_sum
      intro i hi
      rw [hpartition i hi]
      exact block_row_square _ _ _ (hrow _ (hS i hi))
    _ = (R:ℝ) * ∑ a ∈ S.image key, ∑ b ∈ neigh a,
          energy (block S key a) (applyKernel (block T key' b) M x) := by rw [← mul_sum,hdecomp]
    _ ≤ (R:ℝ) * (δ * ∑ a ∈ S.image key, ∑ b ∈ neigh a, energy (block T key' b) x) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      rw [mul_sum]
      exact sum_le_sum fun b hb => hlocal a ha b hb
    _ ≤ (R:ℝ) * (δ * ((C : ℝ) * energy T x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcolCount hδ) (Nat.cast_nonneg _)
    _ = _ := by ring

end SmoothPred.V5

end


section
open Finset
open scoped BigOperators
namespace SmoothPred.V5

variable {I J κ : Type*} [DecidableEq κ]

def stripNeighbours (N : ℕ) (a : κ × ℤ) : Finset (κ × ℤ) :=
  {a.1} ×ˢ Icc (a.2 - (N : ℤ)) (a.2 + (N : ℤ))

theorem mem_stripNeighbours {N : ℕ} {a b : κ × ℤ} :
    b ∈ stripNeighbours N a ↔ a.1 = b.1 ∧ |b.2 - a.2| ≤ (N : ℤ) := by
  simp only [stripNeighbours, mem_product, mem_singleton, mem_Icc, abs_le]
  constructor <;> rintro ⟨h, hl, hu⟩ <;> exact ⟨h.symm, by omega, by omega⟩

theorem stripNeighbours_card (N : ℕ) (a : κ × ℤ) :
    (stripNeighbours N a).card = 2*N+1 := by
  rw [stripNeighbours, card_product, card_singleton, one_mul, Int.card_Icc]
  have hh : a.2 + (N:ℤ) + 1 - (a.2 - (N:ℤ)) = ((2*N+1 : ℕ):ℤ) := by
    push_cast
    ring
  rw [hh, Int.toNat_natCast]

theorem stripNeighbours_symm {N : ℕ} {a b : κ × ℤ} :
    b ∈ stripNeighbours N a ↔ a ∈ stripNeighbours N b := by
  rw [mem_stripNeighbours,mem_stripNeighbours,abs_sub_comm]
  exact and_congr_left' eq_comm



theorem strip_band_energy (S : Finset I) (T : Finset J)
    (key : I → κ × ℤ) (key' : J → κ × ℤ) (N : ℕ)
    (M : I → J → ℂ) (x : J → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsup : ∀ i ∈ S, ∀ j ∈ T, M i j ≠ 0 →
      (key i).1 = (key' j).1 ∧ |(key' j).2 - (key i).2| ≤ (N : ℤ))
    (hlocal : ∀ a ∈ S.image key, ∀ b ∈ stripNeighbours N a,
      energy (block S key a) (applyKernel (block T key' b) M x) ≤
        δ * energy (block T key' b) x) :
    energy S (applyKernel T M x) ≤
      (2*(N:ℝ)+1)^2 * δ * energy T x := by
  classical
  have H := neighbour_block_energy S T key key' (stripNeighbours N) M x
    (2*N+1) (2*N+1) δ hδ (fun a _ => (stripNeighbours_card _ _).le)
    (fun b _ => by
      rw [← stripNeighbours_card N b]
      apply card_le_card
      intro a ha
      exact stripNeighbours_symm.mp (mem_filter.mp ha).2)
    (fun i hi j hj h => by
      by_contra hn
      exact h (mem_stripNeighbours.mpr (hsup i hi j hj hn))) hlocal
  push_cast at H
  simpa only [pow_two] using H

theorem floor_sub_le_abs {x y : ℝ} {N : ℕ}
    (h : |x-y| ≤ (N:ℝ)) : |⌊x⌋ - ⌊y⌋| ≤ (N:ℤ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h1 : ⌊x⌋ ≤ ⌊y⌋ + (N:ℤ) := by
    rw [← Int.floor_add_intCast]
    apply Int.floor_mono
    push_cast
    linarith
  have h2 : ⌊y⌋ ≤ ⌊x⌋ + (N:ℤ) := by
    rw [← Int.floor_add_intCast]
    apply Int.floor_mono
    push_cast
    linarith
  exact abs_le.mpr ⟨by omega,by omega⟩


end SmoothPred.V5

end


section
open Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace SmoothPred.V5

theorem matrix_norm_of_energy {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ x, energy univ (applyKernel univ M x) ≤ δ^2 * energy univ x) :
    ‖M‖ ≤ δ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro v
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have H := Real.sqrt_le_sqrt (h (WithLp.ofLp v))
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ] at H
  exact H

theorem amplitude_average_matrix {I A : Type*} [Fintype I] [DecidableEq I]
    (S : Finset A) (a : A → ℝ) (M : A → Matrix I I ℂ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (has : ∑ i ∈ S, a i ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hM : ∀ i ∈ S, ‖M i‖ ≤ δ) :
    ‖∑ i ∈ S, (a i : ℂ) • M i‖ ≤ δ := by
  calc
    _ ≤ ∑ i ∈ S, ‖(a i : ℂ) • M i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, a i * δ := by
      apply sum_le_sum
      intro i hi
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ha i hi)]
      exact mul_le_mul_of_nonneg_left (hM i hi) (ha i hi)
    _ ≤ _ := by
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right has hδ

theorem matrix_signed_stability {I : Type*} [Fintype I] [DecidableEq I]
    (old ext : Matrix I I ℂ) (a b : ℝ) (ha : ‖ext‖ ≤ a) (hb : ‖ext-old‖ ≤ b) :
    ‖old‖ ≤ a+b := by
  calc
    ‖old‖ = ‖ext - (ext - old)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖ext‖ + ‖ext-old‖ := norm_sub_le _ _
    _ ≤ a+b := add_le_add ha hb


end SmoothPred.V5

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4.Register SmoothPred.V5
open SmoothPred.V2.Count SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P : ℕ}

def fixedBlockKey {B : Type*} (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (pick : ((Fin K → Fin (J+1)))) (H ρ : ℝ) (x : Draw P × B) : EmptyKey K J P × ℤ :=
  (emptyKey pick (pos x.2) (mask x.2) x.1,slopeCell H ρ (pos x.2).1)

theorem unscaledFixed_nonzero_support {B : Type*} [Fintype B] (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (m : MarkBox K) (d : ℕ) (w : Weight K J) (pick : ((Fin K → Fin (J+1)))) (ρ : ℝ) (hd : 0<d)
    (hPrim : ∀ z, IsCoprime (pos z).1.1 (pos z).1.2)
    (hMask : ∀ z, Disjoint (stateTags (pos z) P) (mask z))
    (hLow : ∀ z, 1/16 ≤ tau ρ (pos z).1)
    (x y : Draw P × B) (h : unscaledFixedEmptyMat pos mask m d w pick x y≠0) :
    (fixedBlockKey pos mask pick (m.H d) ρ x).1 =
      (fixedBlockKey pos mask pick (m.H d) ρ y).1 ∧
      |(fixedBlockKey pos mask pick (m.H d) ρ y).2-
        (fixedBlockKey pos mask pick (m.H d) ρ x).2|≤257 := by
  have hex : ∃ k ∈ fixedEmptySlots pos mask m d pick x y, True := by
    by_contra! h'
    apply h
    have hz : fixedEmptyMat pos mask m d w pick x y=0 :=
      sum_eq_zero fun k hk => (h' k hk).elim
    simp only [unscaledFixedEmptyMat,Matrix.smul_apply,hz,smul_zero]
  obtain ⟨k,hk,_⟩ := hex
  have hh := fixedEmpty_entry_key pos mask m d (hPrim x.2) (hPrim y.2)
    (hMask x.2) (hMask y.2) hk
  refine ⟨hh.1,?_⟩
  have hf : k ∈ m.fullChoices J d P (pos x.2) (pos y.2) :=
    (mem_filter.mp (mem_filter.mp hk).1).1
  have hh := (m.fullStep hf).det
  have ha : |(crossV (pos x.2).1 (pos y.2).1:ℝ)|≤(m.H d:ℝ) := by exact_mod_cast hh
  exact slopeCell_neighbor (Nat.cast_pos.mpr (m.hH hd)) (hLow x.2) (hLow y.2) ha

set_option maxHeartbeats 950000 in
theorem empty_slice_norm_of_blockEnergy {B : Type*} [Fintype B]
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P))) (m : MarkBox K) (d : ℕ)
    (w : Weight K J) (ρ : ℝ) (hd : 0<d)
    (hPrim : ∀ z, IsCoprime (pos z).1.1 (pos z).1.2)
    (hMask : ∀ z, Disjoint (stateTags (pos z) P) (mask z))
    (hLow : ∀ z, 1/16 ≤ tau ρ (pos z).1) {ε : ℝ} (hε : 0≤ε)
    (hLocal : ∀ (pick : ((Fin K → Fin (J+1)))) (f : (Draw P × B) → ℂ)
      (a b : EmptyKey K J P × ℤ) (S T : Finset (Draw P × B)),
      let key := fixedBlockKey pos mask pick (m.H d) ρ
      let M := unscaledFixedEmptyMat pos mask m d w pick
      (∀ x, x∈S ↔ key x=a) → (∀ x, x∈T ↔ key x=b) →
      a.1=b.1 → |b.2-a.2|≤257 →
      V5.energy S (V5.applyKernel T M f) ≤ ε^2*V5.energy T f) :
    ‖sliceMat m d pos mask w ∅ ∅‖ ≤ 515*ε := by
  apply slice_empty_norm_le_pick_bound pos mask m d w
  intro pick
  apply matrix_norm_of_energy _ _ (by positivity)
  intro f
  have hh := strip_band_energy (univ : Finset (Draw P × B)) univ
    (fixedBlockKey pos mask pick (m.H d) ρ) (fixedBlockKey pos mask pick (m.H d) ρ)
    257 (unscaledFixedEmptyMat pos mask m d w pick) f (ε^2) (sq_nonneg ε)
    (fun i _ j _ hn => unscaledFixed_nonzero_support pos mask m d w pick ρ hd hPrim hMask hLow i j hn)
    (fun a _ b hb => by
      obtain ⟨hy₁,hy₂⟩ := mem_stripNeighbours.mp hb
      apply hLocal pick f a b _ _ _ _ hy₁ hy₂
      all_goals intro x; simp only [V5.block,Finset.mem_filter,Finset.mem_univ,true_and])
  norm_num [mul_pow] at hh ⊢
  exact hh

end SmoothPred.V4.Actual
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4.Register SmoothPred.V5
open SmoothPred.V2.Count SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P d q : ℕ} [NeZero q]

def emptyIndexOK {B : Type*} (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (m : MarkBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (x : Draw P × B) : Prop :=
  supportedDraw (pos x.2) (mask x.2) x.1 ∧
  slotScalar pick (pos x.2) ∈ m.A ∧
  d ≤ sharedKey (pos x.2).2 pick ∧ sharedKey (pos x.2).2 pick < 2*d

theorem unscaled_empty_indexOK {B : Type*} [Fintype B]
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (m : MarkBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (w : Weight K J)
    (hPrim : ∀ z, IsCoprime (pos z).1.1 (pos z).1.2)
    (hMask : ∀ z, Disjoint (stateTags (pos z) P) (mask z))
    (x y : Draw P × B) (h : unscaledFixedEmptyMat pos mask m d w pick x y≠0) :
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
  have hh : k∈selectedSlots m d pos mask ∅ ∅ x y ∧ choicePick k=pick := mem_filter.mp hk
  have hf : k∈m.fullChoices J d P (pos x.2) (pos y.2) := (mem_filter.mp hh.1).1
  have hMarks := hh.2 ▸ fixed_choice_marks hf
  have hD := hh.2 ▸ sharedKey_eq_slot hf
  have he := sharedKey_of_same_retained pick (congrArg Prod.fst hKey)
  exact ⟨⟨hα,hMarks.1,hD⟩,⟨hβ,hMarks.2,he ▸ hD⟩⟩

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
    (m : MarkBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1)))) (w : Weight K J)
    (hPrim : ∀ z, IsCoprime (pos z).1.1 (pos z).1.2)
    (hMask : ∀ z, Disjoint (stateTags (pos z) P) (mask z))
    (S T : Finset (Draw P × B)) (f : Draw P × B → ℂ) :
    let V := unscaledFixedEmptyMat pos mask m d w pick
    V5.energy S (V5.applyKernel T V f) =
      V5.energy (S.filter (emptyIndexOK pos mask m d pick))
        (V5.applyKernel (T.filter (emptyIndexOK pos mask m d pick)) V f) :=
  active_energy_rect S T _ _ _ (fun i _ j _ hn =>
    unscaled_empty_indexOK pos mask m d pick w hPrim hMask i j hn) f

theorem compatibleKey_node_inj {B : Type*}
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (hInj : Function.Injective (fun z => (pos z,mask z)))
    (m : MarkBox K) (d : ℕ) (pick : ((Fin K → Fin (J+1))))
    (hdis : m.disjoint) (hLabels : ∀ z, slotListOK m.bands (pos z).2)
    (s : EmptyKey K J P) :
    Set.InjOn (fun (x : Draw P × B) => choiceNode pick (pos x.2))
      {x | emptyIndexOK pos mask m d pick x ∧ emptyKey pick (pos x.2) (mask x.2) x.1=s} := by
  intro x hx y hy he
  have hk := hx.2.trans hy.2.symm
  have hp : (pos x.2).1 = (pos y.2).1 := congrArg (fun n : Repeat.Node (Fin K) => n.1) he
  have hscalar : slotScalar pick (pos x.2)=slotScalar pick (pos y.2) :=
    congrArg (fun u : Repeat.Node (Fin K) => tagProductNat u.2) he
  obtain ⟨h₁,h₂,h₃⟩ := empty_key_position_scalar_inj hdis pick (hLabels x.2) (hLabels y.2)
    hx.1.1 hy.1.1 hk hp hscalar
  exact Prod.ext h₃ (hInj (Prod.ext h₁ h₂))

end SmoothPred.V4.Actual
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4.Register SmoothPred.V5
open SmoothPred.V2.Count SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K q : ℕ} [NeZero q]

def eligibleGate (D : ℕ) (u v : (Repeat.Node (Fin K))) : Prop :=
  crossV u.1 v.1 = (D:ℤ)*(Repeat.tagProduct u.2-Repeat.tagProduct v.2)

def oldNumerical (D : ℕ) (ν : Fin K → ℝ) (g : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ) (u v : (Repeat.Node (Fin K))) : ℂ :=
  if originalGate D u v then Repeat.numerical ν g u v else 0

def enlargedNumerical (D : ℕ) (ν : Fin K → ℝ) (g : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ) (u v : (Repeat.Node (Fin K))) : ℂ :=
  if eligibleGate D u v then Repeat.numerical ν g u v else 0

theorem repeat_extension_is_eligible (D : ℕ) (ν : Fin K → ℝ) (g : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ) :
    V5.expandedKernel (oldNumerical D ν g) (eligibleGate D) Repeat.collides (originalGate D)
      (Repeat.numerical ν g) = enlargedNumerical D ν g := by
  funext u v
  by_cases he : crossV u.1 v.1 = (D:ℤ)*(Repeat.tagProduct u.2-Repeat.tagProduct v.2) <;>
    by_cases hc : Repeat.collides u v <;>
    simp [V5.expandedKernel,V5.addedKernel,oldNumerical,enlargedNumerical,originalGate,eligibleGate,he,hc]

theorem actual_transition_repeat_join
    (m : MarkBox K) (d D : ℕ) (hd : 0<d) (hD : d≤D)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ n, ‖ξ n‖≤1) (γ : (DetOneRows (ZMod q)))
    (S T : Finset (Repeat.Node (Fin K)))
    (hνNorm : ∀ i, ∑ p ∈ m.s i, Repeat.atoms m.s ν i p=1)
    (ε : ℝ) (hε : 0≤ε) (hAtoms : ∀ i p, p∈m.s i → Repeat.atoms m.s ν i p≤ε)
    (hNode : ∀ u∈S∪T, (∃ w, V5.det u.1 w=1) ∧
      1/16 ≤ rootCoord 1 ρ u.1 ∧ rootCoord 1 ρ u.1 ≤ 16 ∧
      u.2∈Fintype.piFinset m.s ∧ ∀ k, 0<u.2 k)
    (f : (Repeat.Node (Fin K)) → ℂ) :
    let g := transitionRawPhase (K:=K) D d β U V s t ρ a ξ γ
    Real.sqrt (V5.energy S (fun u => V5.applyKernel T (enlargedNumerical D ν g) f u -
      V5.applyKernel T (oldNumerical D ν g) f u)) ≤
      257*((K:ℝ)*ε)*Real.sqrt (V5.energy T f) := by
  dsimp only
  let g := transitionRawPhase (K:=K) D d β U V s t ρ a ξ γ
  rw [←repeat_extension_is_eligible D ν g]
  have hh := Repeat.transition_repeat_error S T (D:ℤ) 1 ρ 1 m.s ν g
    (oldNumerical D ν g) (eligibleGate D) (originalGate D) hν (by norm_num)
    hνNorm ε hε hAtoms hNode
    (fun u _ v _ he => ⟨(by simpa only [eligibleGate,V5.det,crossV,mul_comm] using he),transitionRawPhase_le_one D d hd hD β U V s t ρ a ξ hξ γ u v⟩) f
  simpa only [Fintype.card_fin] using hh

end SmoothPred.V4.Actual
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V5

def onImage {Y Z : Type*} (T : Finset Y) (g : Y → Z) (f : Y → ℂ) (z : Z) : ℂ :=
  if h : ∃ y∈T, g y=z then f h.choose else 0

theorem onImage_eq {Y Z : Type*} (T : Finset Y) (g : Y → Z)
    (hg : Set.InjOn g (↑T)) (f : Y → ℂ) (y : Y) (hy : y∈T) :
    onImage T g f (g y)=f y := by
  unfold onImage
  have he : ∃ t∈T, g t=g y := ⟨y,hy,rfl⟩
  rw [dite_eq_left he,hg he.choose_spec.1 hy he.choose_spec.2]

theorem energy_image_input {Y Z : Type*} [DecidableEq Z] (T : Finset Y) (g : Y → Z)
    (hg : Set.InjOn g (↑T)) (f : Y → ℂ) :
    energy (T.image g) (onImage T g f) = energy T f := by
  unfold energy
  rw [sum_image hg]
  exact sum_congr rfl fun y hy => congrArg (fun z : ℂ => ‖z‖^2) (onImage_eq T g hg f y hy)

theorem energy_image_rect {I J X Y : Type*} [DecidableEq X] [DecidableEq Y] (S : Finset I) (T : Finset J)
    (r : I → X) (s : J → Y) (hr : Set.InjOn r ↑S) (hs : Set.InjOn s ↑T)
    (A : X → Y → ℂ) (R : I → J → ℂ) (hR : ∀ i∈S,∀ j∈T, R i j=A (r i) (s j))
    (x : J → ℂ) :
    energy S (applyKernel T R x) =
      energy (S.image r) (applyKernel (T.image s) A (onImage T s x)) := by
  unfold energy
  rw [sum_image hr]
  apply sum_congr rfl
  intro i hi
  apply congrArg (fun z : ℂ => ‖z‖^2)
  unfold applyKernel
  rw [sum_image hs]
  apply sum_congr rfl
  intro j hj
  rw [hR i hi j hj,onImage_eq T s hs x j hj]

theorem sqrt_energy_triangle_relabel {X : Type*} (S : Finset X) (x y : X → ℂ) :
    Real.sqrt (energy S (fun i => x i+y i)) ≤
      Real.sqrt (energy S x)+Real.sqrt (energy S y) := by
  let u := (EuclideanSpace.equiv S ℂ).symm (fun i : S => x i.val)
  let v := (EuclideanSpace.equiv S ℂ).symm (fun i : S => y i.val)
  have h := norm_add_le u v
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq] at h
  change Real.sqrt (∑ i : S, ‖x i.val+y i.val‖^2) ≤
    Real.sqrt (∑ i : S, ‖x i.val‖^2)+Real.sqrt (∑ i : S, ‖y i.val‖^2) at h
  simpa only [energy,← Finset.sum_coe_sort S] using h

theorem sqrt_energy_stability {X : Type*} (S : Finset X) (x y : X → ℂ) :
    Real.sqrt (energy S x) ≤ Real.sqrt (energy S y)+
      Real.sqrt (energy S (fun i => y i-x i)) := by
  have h := sqrt_energy_triangle_relabel S y (fun i => -(y i-x i))
  have ha : (fun i => y i + -(y i-x i))=x := funext fun i => by ring
  rw [ha] at h
  simpa only [energy,norm_neg] using h

end SmoothPred.V5
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V5
open SmoothPred.V2.Count SmoothPred.V2.PhaseBV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P q : ℕ} [NeZero q]

structure ChartEnvelope (m : MarkBox K) (d D W q : ℕ) (ρ : ℝ) (S T : Finset (Repeat.Node (Fin K))) where
  dLo : d≤D
  dHi : D<2*d
  C₁ : Point
  C₂ : Point
  A₁ : ℝ
  A₂ : ℝ
  determinant : L5Kernel.det C₁ C₂ = (D:ℤ)
  area : A₁*A₂=m.B
  scale₁ : (m.B:ℝ)^((1:ℝ)/10)≤A₁
  scale₂ : (m.B:ℝ)^((1:ℝ)/10)≤A₂
  commonCoprime : D.Coprime q
  markCoprime : ∀ v∈S∪T, (tagProductNat v.2).Coprime q
  posHeight : ∀ v∈S∪T, |v.1.2|≤(W:ℤ)
  nodes : ∀ v∈S∪T, v.2∈Fintype.piFinset m.s ∧ tagProductNat v.2 ∈ m.A ∧ tau ρ v.1 ∈ Icc (1/16:ℝ) 16 ∧
    ∃ h : Point, v.1=place C₁ C₂ h ∧ IsCoprime h.1 h.2 ∧
      |(h.1:ℝ)|≤(6*132096)*A₁ ∧ |(h.2:ℝ)|≤(2*132096)*A₂
  linear : ∃ l₁ l₂ : ℝ, |l₁|≤16 ∧ |l₂|≤48 ∧ ∀ h : Point,
    tau ρ (place C₁ C₂ h) = l₁*((h.1:ℝ)/A₁)+l₂*((h.2:ℝ)/A₂)

set_option maxHeartbeats 4000000 in
theorem empty_norm_of_chart_energy {B : Type*} [Fintype B]
    (pos : B → (PhysicalState K J)) (mask : B → (Finset (PrimeTag P)))
    (hInj : Function.Injective (fun z => (pos z,mask z)))
    (m : MarkBox K) (d W : ℕ) (hd : 0<d) (hB : 32 ≤ m.B) (hdis : m.disjoint)
    (hP : ∀ i p, p∈m.s i → p≤P)
    (hCoprime : ∀ i p, p∈m.s i → p.Coprime q)
    (hHeight : ∀ z, |(pos z).1.2| ≤ (W:ℤ))
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ i, ‖ξ i‖≤1) (γ : (DetOneRows (ZMod q)))
    (hPrim : ∀ z, IsCoprime (pos z).1.1 (pos z).1.2)
    (hMask : ∀ z, Disjoint (stateTags (pos z) P) (mask z))
    (hLabels : ∀ z, slotListOK m.bands (pos z).2)
    (hτ : ∀ z, tau ρ (pos z).1 ∈ Icc (1/16:ℝ) 16)
    (hFirst : ∀ z, realV1First m ρ (pos z))
    (hνNorm : ∀ i, ∑ p∈m.s i, Repeat.atoms m.s ν i p=1)
    {ε δ : ℝ} (hε : 0≤ε) (hδ : 0≤δ)
    (hAtoms : ∀ i p, p∈m.s i → Repeat.atoms m.s ν i p≤ε)
    (hAnalytic : ∀ D (S T : Finset (Repeat.Node (Fin K))), ChartEnvelope m d D W q ρ S T →
      ∀ f : (Repeat.Node (Fin K)) → ℂ,
        V5.energy S (V5.applyKernel T
          (enlargedNumerical D ν (transitionRawPhase D d β U V s t ρ a ξ γ)) f) ≤
          δ^2*V5.energy T f) :
    ‖sliceMat m d pos mask (modelEdgeValue ν d β U V s t ρ a ξ γ) ∅ ∅‖ ≤
      515*(δ+257*((K:ℝ)*ε)) := by
  let w := modelEdgeValue (J:=J) ν d β U V s t ρ a ξ γ
  apply empty_slice_norm_of_blockEnergy pos mask m d w ρ hd hPrim hMask
    (fun z => (hτ z).1) (by positivity)
  intro pick f p p' S T key₀ M₀ hS hT hk hneigh
  dsimp only [key₀,M₀] at hS hT ⊢
  let C := emptyIndexOK pos mask m d pick
  let S₀ := S.filter C
  let T₀ := T.filter C
  let M := unscaledFixedEmptyMat pos mask m d w pick
  rw [empty_block_restrict pos mask m d pick w hPrim hMask S T f]
  change V5.energy S₀ (V5.applyKernel T₀ M f) ≤
    (δ+257*((K:ℝ)*ε))^2 * V5.energy T f
  have heT : V5.energy T₀ f ≤ V5.energy T f :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left heT (sq_nonneg _))
  by_cases hSn : S₀.Nonempty
  · obtain ⟨z,hz⟩ := hSn
    letI : DecidableEq (Repeat.Node (Fin K)) := instDecidableEqProd
    let rz (x : Draw P × B) := choiceNode pick (pos x.2)
    let S₁ := S₀.image rz
    let T₁ := T₀.image rz
    let D := sharedKey (pos z.2).2 pick
    have hz0 := (mem_filter.mp hz).1
    have hz1 : emptyIndexOK pos mask m d pick z := (mem_filter.mp hz).2
    have hL (x : Draw P × B) (hx : x∈S₀) :
        emptyIndexOK pos mask m d pick x ∧ emptyKey pick (pos x.2) (mask x.2) x.1=p.1 :=
      ⟨(mem_filter.mp hx).2,congrArg Prod.fst ((hS x).mp (mem_filter.mp hx).1)⟩
    have hR (x : Draw P × B) (hx : x∈T₀) :
        emptyIndexOK pos mask m d pick x ∧ emptyKey pick (pos x.2) (mask x.2) x.1=p.1 :=
      ⟨(mem_filter.mp hx).2,(congrArg Prod.fst ((hT x).mp (mem_filter.mp hx).1)).trans hk.symm⟩
    have hKey (x : Draw P × B) (hh : x∈S₀∨x∈T₀) :
        emptyIndexOK pos mask m d pick x ∧
          emptyKey pick (pos z.2) (mask z.2) z.1=emptyKey pick (pos x.2) (mask x.2) x.1 := by
      have hq := hh.elim (hL x) (hR x)
      exact ⟨hq.1,(hL z hz).2.trans hq.2.symm⟩
    have hiz : Set.InjOn rz ↑S₀ := fun u hu v hv he =>
      compatibleKey_node_inj pos mask hInj m d pick hdis hLabels p.1 (hL u hu) (hL v hv) he
    have hiT : Set.InjOn rz ↑T₀ := fun u hu v hv he =>
      compatibleKey_node_inj pos mask hInj m d pick hdis hLabels p.1 (hR u hu) (hR v hv) he
    let g := transitionRawPhase (K:=K) D d β U V s t ρ a ξ γ
    have hEntry (x : Draw P × B) (hx : x∈S₀) (y : Draw P × B) (hy : y∈T₀) :
        M x y=oldNumerical D ν g (rz x) (rz y) := by
      have hh := unscaled_fixed_entry_eq m d pos mask pick x y ν β U V s t ρ a ξ γ
        hdis (hPrim x.2) (hPrim y.2) (hLabels x.2) (hLabels y.2) (hMask x.2) (hMask y.2)
        (hL x hx).1.1 (hR y hy).1.1 ((hL x hx).2.trans (hR y hy).2.symm)
        hP ⟨(hL x hx).1.2.1,(hR y hy).1.2.1⟩ (hL x hx).1.2.2
      change M x y = _ at hh
      rw [hh]
      have hD := sharedKey_of_same_retained pick (congrArg Prod.fst (hKey x (Or.inl hx)).2)
      rw [←hD]
      rfl
    obtain ⟨C₁,C₂,A₁,A₂,hdet,harea,hA₁,hA₂,hcoords,hlinear⟩ :=
      anchored_empty_chart hd hdis hP pick (hPrim z.2) (hLabels z.2) (hτ z.2)
        (hFirst z.2) hB hz1.2.2.1 (E:=mask z.2) (a:=z.1)
    have hAll (u : (Repeat.Node (Fin K))) (hu : u∈S₁∪T₁) :
        ∃ x : Draw P × B, (x∈S₀∨x∈T₀) ∧ rz x=u := by
      rcases mem_union.mp hu with hu | hu
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        exact ⟨x,Or.inl hx,rfl⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        exact ⟨x,Or.inr hx,rfl⟩
    have hEnv : ChartEnvelope m d D W q ρ S₁ T₁ := by
      refine ⟨hz1.2.2.1,hz1.2.2.2,C₁,C₂,A₁,A₂,hdet,harea,hA₁,hA₂,?_,?_,?_,?_,hlinear⟩
      · change (sharedKey (pos z.2).2 pick).Coprime q
        rw [sharedKey_prod]
        exact Nat.coprime_prod_left_iff.mpr fun i _ => hCoprime i.1 _ ((hLabels z.2 i.1).2 _)
      · intro u hu
        obtain ⟨x,_,rfl⟩ := hAll u hu
        unfold tagProductNat
        exact Nat.coprime_prod_left_iff.mpr fun i _ => hCoprime i _ ((hLabels x.2 i).2 _)
      · intro u hu
        obtain ⟨x,_,rfl⟩ := hAll u hu
        exact hHeight x.2
      intro u hu
      obtain ⟨x,hx,rfl⟩ := hAll u hu
      refine ⟨Fintype.mem_piFinset.mpr (fun i => (hLabels x.2 i).2 _),
        (hKey x hx).1.2.1,hτ x.2,hcoords _ _ _ (hPrim x.2) (hτ x.2) (hKey x hx).2 ?_⟩
      have hzCell := congrArg Prod.snd ((hS z).mp hz0)
      rcases hx with hx | hx
      · have hX := congrArg Prod.snd ((hS x).mp (mem_filter.mp hx).1)
        change slopeCell (m.H d) ρ (pos z.2).1=p.2 at hzCell
        change slopeCell (m.H d) ρ (pos x.2).1=p.2 at hX
        rw [hzCell,hX,sub_self,abs_zero]
        norm_num
      · have hX := congrArg Prod.snd ((hT x).mp (mem_filter.mp hx).1)
        change slopeCell (m.H d) ρ (pos z.2).1=p.2 at hzCell
        change slopeCell (m.H d) ρ (pos x.2).1=p'.2 at hX
        rwa [hzCell,hX]
    have hNode : ∀ v∈S₁∪T₁, (∃ w, V5.det v.1 w=1) ∧
        1/16 ≤ rootCoord 1 ρ v.1 ∧ rootCoord 1 ρ v.1 ≤ 16 ∧
        v.2∈Fintype.piFinset m.s ∧ ∀ i, 0<v.2 i := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := hAll v hv
      have hsmall := (smallCompanion_spec (hPrim x.2)).1
      have hdet' : V5.det (pos x.2).1 (smallCompanion (pos x.2).1) = 1 := by
        simpa only [V5.det,unitRow,mul_comm] using hsmall
      exact ⟨⟨_,hdet'⟩,by rw [coord_tau]; exact (hτ x.2).1,
        by rw [coord_tau]; exact (hτ x.2).2,
        Fintype.mem_piFinset.mpr (fun i => (hLabels x.2 i).2 _),
        fun i => (m.hp i _ ((hLabels x.2 i).2 _)).pos⟩
    rw [energy_image_rect S₀ T₀ rz rz hiz hiT _ _ hEntry f,
      ←energy_image_input T₀ rz hiT f]
    let fx := onImage T₀ rz f
    have ha := hAnalytic D S₁ T₁ hEnv fx
    have he := actual_transition_repeat_join m d D hd hEnv.dLo ν hν β U V s t ρ a ξ hξ γ
      S₁ T₁ hνNorm ε hε hAtoms hNode fx
    have hb := Real.sqrt_le_sqrt ha
    rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hδ] at hb
    have hh := (sqrt_energy_stability S₁ _ _).trans (add_le_add hb he)
    have hh' : Real.sqrt (V5.energy S₁ (V5.applyKernel T₁ (oldNumerical D ν g) fx)) ≤
        (δ+257*((K:ℝ)*ε))*Real.sqrt (V5.energy T₁ fx) := by
      rw [add_mul]
      exact hh
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh' 2
    rw [mul_pow,Real.sq_sqrt (by unfold V5.energy; positivity),
      Real.sq_sqrt (by unfold V5.energy; positivity)] at hs
    dsimp only [S₁,T₁,fx] at hs
    exact hs
  · have he : S₀=∅ := not_nonempty_iff_eq_empty.mp hSn
    rw [he]
    unfold V5.energy
    simp only [sum_empty]
    positivity

end SmoothPred.V4.Actual
end

end


section
open Set Finset MeasureTheory
open scoped BigOperators Interval ENNReal Matrix.Norms.L2Operator Classical
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V2.Count SmoothPred.V2.BV SmoothPred.V2.PhaseBV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.V4

variable {R W K J P q : ℕ} [NeZero q]

theorem zetaTwo_one_le : 1 ≤ V2.Primitive.zetaTwo := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
    ({1}:Finset ℕ) (fun n _ => by positivity)
  simpa [V2.Primitive.zetaTwo] using h

private theorem modRoot_card_pos (q : ℕ) [NeZero q] : 0 < Fintype.card (DetOneRows (ZMod q)) :=
  Fintype.card_pos_iff.mpr ⟨SL2_detOneRows (ZMod q) 1⟩

theorem normalized_mod_avg_bound (q : ℕ) [NeZero q] (A : DetOneRows (ZMod q) → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ u, ‖A u‖ ≤ B) :
    ‖modAverageFactor q • ∑ u, A u‖ ≤ B := by
  have hC : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) =
      Fintype.card (DetOneRows (ZMod q)) :=
    (Nat.card_congr (SL2_detOneRows _)).trans Nat.card_eq_fintype_card
  have hc : 0 < (Fintype.card (DetOneRows (ZMod q)):ℝ) := by exact_mod_cast modRoot_card_pos q
  have hz : 0 < V2.Primitive.zetaTwo := zero_lt_one.trans_le zetaTwo_one_le
  rw [norm_smul,modAverageFactor,hC,Real.norm_eq_abs,abs_of_pos (mul_pos (inv_pos.mpr hz) (inv_pos.mpr hc))]
  have hsum : ‖∑ u, A u‖ ≤ (Fintype.card (DetOneRows (ZMod q)):ℝ)*B :=
    (norm_sum_le _ _).trans (by
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        (sum_le_sum (fun u (_ : u ∈ Finset.univ) => hA u) :
          (∑ u, ‖A u‖) ≤ ∑ _u : DetOneRows (ZMod q), B))
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [mul_assoc,← mul_assoc ((Fintype.card (DetOneRows (ZMod q)):ℝ)⁻¹),
    inv_mul_cancel₀ hc.ne',one_mul]
  exact mul_le_of_le_one_left hB (inv_le_one_of_one_le₀ zetaTwo_one_le)

set_option maxHeartbeats 1600000 in
theorem v1_signed_model_bound (hW : 1 ≤ W) (hR : 0 < R)
    (m : MarkBox K) (hdis : m.disjoint) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (μ : Fin K → ℕ → ℝ) (ν : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hν : ∀ i, 0 < ν i) (hNorm : ∀ i, ∑ p ∈ m.s i, ((p:ℝ)*ν i)⁻¹=1)
    (d : ℕ) {U V : ℝ} (hV : 0 < V) (β : ℝ) (a : ℤ) (ξ : ℕ → ℂ)
    {η₀ : ℝ} (hη : 0 ≤ η₀)
    (hMiddle : ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
      ∀ γ : (DetOneRows (ZMod q)), ‖goodMiddle (P:=P)
        (S:=baseModelStates (P:=P) W (supportedGate m.bands
          (realV1Gate (J:=J) m μ Z Δ ε U V) s t ρ)) (H:=R*K) m d ν β U V s t ρ a ξ γ‖ ≤ η₀) :
    let F := fun c : (D5.Code (2*R) W K (J+1) P) => codeF m μ Z Δ ε c U V β (v1CodeMask m μ Z Δ ε c (1/16))
    ‖∑ c ∈ compatibleCodes m.bands (slotEdge m.markGate (padGate d)), ∑ γ : (DetOneRows (ZMod q)),
       coefficient ν d ξ (modularPhase a) (fun _ _ => 1) c γ *
        modelAtom 1 16 1 2 q c (F c)‖ ≤ 15 * η₀^(2*R) := by
  dsimp only
  rw [signed_model_eq_integral_of_lineAverage hW (Nat.mul_pos (by decide) hR) m.bands
    m.markGate (padGate d) (fun i p hp => m.hp i p hp) hdis
    (realV1Gate (J:=J) m μ Z Δ ε U V) ν d β U V a ξ _
    (fun c _ => v1CodeF_measurable m μ Z Δ ε c U V β)
    (fun c _ s _ t _ ρ hρ => v1CodeF_eq_realModel m μ Z Δ ε c hV.ne' β s t ρ hρ)]
  apply normalized_mod_avg_bound q _ (by positivity)
  intro γ
  apply integralPath_norm_le_box
  intro s hs t ht ρ hρ
  exact markbox_supported_moment_norm_le m hdis hP ν hν hNorm d R W
    (realV1Gate (J:=J) m μ Z Δ ε U V) β U V s t ρ a ξ γ (hMiddle s hs t ht ρ hρ γ)

end SmoothPred.V2.Intrinsic
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV
open SmoothPred.D5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

theorem andBit_variation (f g : ℝ → Bool) (S : Set ℝ) :
    eVariationOn (fun r => bitReal (f r && g r)) S ≤
      eVariationOn (fun r => bitReal (f r)) S+eVariationOn (fun r => bitReal (g r)) S := by
  let test (i : Bool) := if i then f else g
  have hdet (x y : ℝ) (h : ∀ i ∈ (univ : Finset Bool), test i x=test i y) :
      (f x && g x)=(f y && g y) := by
    have hf := h true (mem_univ _)
    have hg := h false (mem_univ _)
    dsimp [test] at hf hg
    rw [hf,hg]
  have hv := finite_gate_variation (univ : Finset Bool) test (fun r => f r && g r) S
    (fun x _ y _ h => hdet x y h)
  simpa [test,Fintype.sum_bool,add_comm] using hv

def codeVariation (m : MarkBox K) (Z : Fin K → ℕ) (Δ : Fin K → ℝ)
    (c : (Code n W K (J+1) P)) (U V β H E : ℝ) : ℝ :=
  phaseBudget (range (n+1)) (range n) (2*Real.pi*β*U*V) H 16
    (codeGoodCost m Z Δ c (1/16)+E)

theorem codeF_sectionBounds (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (c : (Code n W K (J+1) P)) {U V β H E : ℝ}
    (hW : 1≤U*V) (hΔ : ∀ i, 0≤Δ i) (hE0 : 0≤E)
    (hvertex : ∀ j≤n, |vertexRealA c j|≤H ∧ |vertexRealB c j|≤H)
    (aux : ℝ → Bool) (haux : Measurable aux)
    (hE : eVariationOn (fun r => bitReal (aux r)) (Icc (0:ℝ) 1) ≤ ENNReal.ofReal E) :
    SectionBounds 1 16 1 2 1 (codeVariation m Z Δ c U V β H E)
      (codeF m μ Z Δ ε c U V β aux) := by
  have hCost : 0 ≤ codeGoodCost m Z Δ c (1/16) := codeGoodCost_nonneg m Z Δ c _ (by norm_num) hΔ
  have hgood := codeGoodMask_measurable m μ Z Δ ε c (1/16)
  have hpair : Measurable (fun r => (codeGoodMask m μ Z Δ ε c (1/16) r,aux r)) :=
    hgood.prodMk haux
  have hBV := (andBit_variation (codeGoodMask m μ Z Δ ε c (1/16)) aux (Icc (0:ℝ) 1)).trans
    (add_le_add (codeGoodMask_BV m μ Z Δ ε c _ (by norm_num) hΔ) hE)
  rw [← ENNReal.ofReal_add hCost hE0] at hBV
  unfold codeF codeVariation
  refine rawRootF_sectionBounds _ _ ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ _ _ _ _
    ((measurable_of_finite (fun u : Bool×Bool => u.1 && u.2)).comp hpair)
    (add_nonneg hCost hE0) hBV (by norm_num) hW (by norm_num) ?_ ?_ ?_
  · intro j hj
    have h := Finset.mem_range.mp hj
    exact ⟨(hvertex j h.le).1,(hvertex (j+1) h).1⟩
  · intro j hj
    have h := Finset.mem_range.mp hj
    exact ⟨(hvertex j h.le).2,(hvertex (j+1) h).2⟩
  · intro j hj
    have hG (k : ℕ) : 1≤|vertexRealG c k| := by
      have hp : 1≤denom c k := denom_pos c k
      unfold vertexRealG
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hp
    exact ⟨hG j,hG (j+1)⟩



end SmoothPred.V2.PhaseBV
end

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def enlarged (J d : ℕ) : Finset (PhysicalState K J) :=
  ((((Icc (m.U d:ℤ) (16*(m.U d:ℤ)) ×ˢ Icc (0:ℤ) (m.N:ℤ)) ×ˢ allPads m.s (J+1)))).filter
    (fun u => IsCoprime u.1.1 u.1.2 ∧ m.height ≤ (u.1.2:ℝ) ∧
      labelProdAt u ∣ u.1.1.natAbs)

theorem mem_enlarged {d : ℕ} (u : PhysicalState K J) :
    u ∈ m.enlarged J d ↔
      ((m.U d:ℝ) ≤ (u.1.1:ℝ) ∧ (u.1.1:ℝ) ≤ 16*(m.U d:ℝ)) ∧
      (m.height ≤ (u.1.2:ℝ) ∧ (u.1.2:ℝ) ≤ 2*m.height) ∧
      IsCoprime u.1.1 u.1.2 ∧ u.2 ∈ allPads m.s (J+1) ∧
      labelProdAt u ∣ u.1.1.natAbs := by
  have hN : 2*m.height = (m.N:ℝ) := by unfold height; ring
  rw [hN]
  simp only [enlarged,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨hx₁,hx₂⟩,⟨hy₀,hy₂⟩⟩,hPad⟩,hprim,hy₁,hD⟩
    exact ⟨⟨by exact_mod_cast hx₁,by exact_mod_cast hx₂⟩,
      ⟨hy₁,by exact_mod_cast hy₂⟩,hprim,hPad,hD⟩
  · rintro ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,hprim,hPad,hD⟩
    have hy₀ : 0 ≤ (u.1.2:ℝ) := (show 0 ≤ m.height by unfold height; positivity).trans hy₁
    exact ⟨⟨⟨⟨by exact_mod_cast hx₁,by exact_mod_cast hx₂⟩,
      ⟨by exact_mod_cast hy₀,by exact_mod_cast hy₂⟩⟩,hPad⟩,hprim,hy₁,hD⟩

theorem enlarged_geometry {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.enlarged J d) :
    (0 ≤ u.1.1 ∧ 0 ≤ u.1.2) ∧ (m.U d ≤ u.1.1.natAbs ∧ u.1.1.natAbs ≤ 16*m.U d) ∧
    ((m.N+1)/2 ≤ u.1.2.natAbs ∧ u.1.2.natAbs ≤ 2*((m.N+1)/2)) ∧
    (∀ i j, u.2 i j ∈ m.s i) ∧ labelProdAt u ∣ u.1.1.natAbs := by
  obtain ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,hcop,hPad,hD⟩ := (m.mem_enlarged u).mp hu
  have hx₀r := (Nat.cast_nonneg _ : 0 ≤ (m.U d:ℝ)).trans hx₁
  have hy₀r := (show 0 ≤ m.height by unfold height; positivity).trans hy₁
  have hx₀ : 0 ≤ u.1.1 := by exact_mod_cast hx₀r
  have hy₀ : 0 ≤ u.1.2 := by exact_mod_cast hy₀r
  have hx : (u.1.1.natAbs:ℝ) = (u.1.1:ℝ) := by
    calc
      _ = ((u.1.1.natAbs:ℤ):ℝ) := (Int.cast_natCast _).symm
      _ = _ := by rw [Int.natCast_natAbs,abs_of_nonneg hx₀]
  have hy : (u.1.2.natAbs:ℝ) = (u.1.2:ℝ) := by
    calc
      _ = ((u.1.2.natAbs:ℤ):ℝ) := (Int.cast_natCast _).symm
      _ = _ := by rw [Int.natCast_natAbs,abs_of_nonneg hy₀]
  have hy₁' : (m.N:ℝ) ≤ 2*(u.1.2.natAbs:ℝ) := by rw [hy]; unfold height at hy₁; linarith
  have hy₂' : (u.1.2.natAbs:ℝ) ≤ (m.N:ℝ) := by rw [hy]; unfold height at hy₂; linarith
  have hy₁N : m.N ≤ 2*u.1.2.natAbs := by exact_mod_cast hy₁'
  have hy₂N : u.1.2.natAbs ≤ m.N := by exact_mod_cast hy₂'
  refine ⟨⟨hx₀,hy₀⟩,⟨?_,?_⟩,⟨by omega,by omega⟩,?_,hD⟩
  · rw [← hx] at hx₁
    exact_mod_cast hx₁
  · rw [← hx] at hx₂
    exact_mod_cast hx₂
  · intro i j
    exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hPad i) j

theorem complete_subset_enlarged (J d : ℕ) : m.complete J d ⊆ m.enlarged J d := by
  intro u hu
  have ⟨_,hy,hv⟩ := (m.mem_complete u).mp hu
  obtain ⟨_,_,_,hLabel,hD⟩ := m.geometry hu
  have hB := m.complete_bounds (fun i p hp => m.hsmall i p hp) hu
  exact (m.mem_enlarged u).mpr ⟨hB.horizontal,⟨hy,hv⟩,hB.primitive,
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (hLabel i),hD⟩

theorem enlarged_stateBounds {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {u : PhysicalState K J} (hu : u ∈ m.enlarged J d) :
    PhysicalWalk.StateBounds (m.U d) P u := by
  obtain ⟨hx,hy,hp,hpad,hD⟩ := (m.mem_enlarged u).mp hu
  have hL (i : Fin K) (j : Fin (J+1)) := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hpad i) j
  exact ⟨hx,hp,fun i j => ⟨m.positive _ _ (hL i j),hP _ _ (hL i j)⟩⟩

theorem enlarged_labelDiv {d : ℕ} {u : PhysicalState K J}
    (hu : u ∈ m.enlarged J d) (i : Fin K) (j : Fin (J+1)) :
    (u.2 i j:ℤ) ∣ u.1.1 := by
  have H := m.enlarged_geometry hu
  have hL : u.2 i j ∣ labelProdAt u :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hDvd := Int.natCast_dvd_natCast.mpr (hL.trans H.2.2.2.2)
  simpa only [Int.natCast_natAbs,abs_of_nonneg H.1.1] using hDvd

private theorem omega_prod {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hp : ∀ i ∈ S, (f i).Prime) :
    ((∏ i ∈ S, f i).primeFactorsList).length = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hi' := hp i (Finset.mem_insert_self _ _)
    have hp' j hj := hp j (Finset.mem_insert_of_mem hj)
    have hn : (∏ j ∈ T, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => (hp' j hj).ne_zero
    rw [Finset.prod_insert hi,(Nat.perm_primeFactorsList_mul hi'.ne_zero hn).length_eq,
      List.length_append,Nat.primeFactorsList_prime hi',ih hp',Finset.card_insert_of_notMem hi]
    simp [Nat.add_comm]

theorem labelProdAt_factor_count {u : PhysicalState K J}
    (hu : u.2 ∈ allPads m.s (J+1)) :
    (labelProdAt u).primeFactorsList.length = K*(J+1) := by
  have he : labelProdAt u = ∏ p : Fin K × Fin (J+1), u.2 p.1 p.2 :=
    (Fintype.prod_prod_type (fun p : Fin K × Fin (J+1) => u.2 p.1 p.2)).symm
  rw [he,omega_prod]
  · simp
  · intro p _
    exact m.hp _ _ (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hu p.1) p.2)

theorem onStates_has_position {d : ℕ} {u : PhysicalState K J} {a b : ℕ → ℂ}
    (h : m.onStates J d a b u ≠ 0) : ∃ v ∈ m.states J d, v.1=u.1 := by
  by_contra hno
  exact h (by unfold onStates endpoint; rw [dite_eq_right hno])




theorem enlarged_same_labelProd {d : ℕ} {u v : PhysicalState K J}
    (hu : u ∈ m.enlarged J d) (hv : v ∈ m.states J d) (hpos : v.1=u.1) :
    labelProdAt u=labelProdAt v := by
  obtain ⟨_,_,_,hPad,hD⟩ := (m.mem_enlarged u).mp hu
  have hV := m.vertexFacts hv
  obtain ⟨r,_,_,hrough,he⟩ := hV.factor
  have hPadV : v.2 ∈ allPads m.s (J+1) :=
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (hV.label i)
  have hcop : (labelProdAt u).Coprime r := m.pad_coprime hPad hrough
  have hG : labelProdAt u ∣ labelProdAt v := by
    apply hcop.dvd_of_dvd_mul_right
    rw [← he,hpos]
    exact hD
  have hsub := Nat.primeFactorsList_sublist_of_dvd hG (m.labelPos hv).ne'
  have hlen : (labelProdAt u).primeFactorsList.length =
      (labelProdAt v).primeFactorsList.length :=
    (m.labelProdAt_factor_count hPad).trans (m.labelProdAt_factor_count hPadV).symm
  have hu0 : labelProdAt u ≠ 0 := by
    exact (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      m.positive _ _ (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hPad i) j)).ne'
  exact ((Nat.prod_primeFactorsList hu0).symm.trans
    (congrArg List.prod (hsub.eq_of_length hlen))).trans (Nat.prod_primeFactorsList (m.labelPos hv).ne')

theorem enlarged_short_from_position {d : ℕ} {u : PhysicalState K J}
    (hu : u ∈ m.enlarged J d) (hpos : ∃ v ∈ m.states J d, v.1=u.1) :
    ∃ n, m.M/2 < n ∧ n ≤ m.M ∧ vaughanCut m.x < n ∧ Rough m.Z n ∧
      u.1.1 = (labelProdAt u:ℤ)*n := by
  obtain ⟨v,hv,he⟩ := hpos
  obtain ⟨n,hl,hh,hc,hr,hn⟩ := m.short_witness (m.active_frame hv).1
  rw [he,← m.enlarged_same_labelProd hu hv he] at hn
  exact ⟨n,hl,hh,hc,hr,hn⟩

theorem enlarged_cross_pair {d : ℕ} {u v : PhysicalState K J}
    (hu : u ∈ m.enlarged J d) (hv : v ∈ m.enlarged J d)
    (hx : ∃ w ∈ m.states J d, w.1=u.1) (hy : m.verticalOK v.1.2) :
    ∃ p ∈ m.S, u.1.1 = (labelProdAt u:ℤ)*p.1 ∧ v.1.2 = (p.2:ℤ) := by
  obtain ⟨n,hl,hh,hcut,hr,he⟩ := m.enlarged_short_from_position hu hx
  obtain ⟨_,⟨hy₁,hy₂⟩,_,_,_⟩ := (m.mem_enlarged v).mp hv
  have h₀ : 0 ≤ (v.1.2:ℝ) := le_trans (by unfold height; positivity) hy₁
  have heq : 2*m.height = (m.N:ℝ) := by unfold height; ring
  rw [heq] at hy₂
  have hv0 : 0 ≤ v.1.2 := by exact_mod_cast h₀
  have hv₁ : v.1.2 ≤ (m.N:ℤ) := by exact_mod_cast hy₂
  have hvN : v.1.2.natAbs ≤ m.N := by omega
  refine ⟨(n,v.1.2.natAbs),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ioc.mpr ⟨hl,hh⟩,mem_Ioc.mpr ⟨hy.1,hvN⟩⟩,hcut,hy.2.1⟩,hr,hy.2.2⟩,he,?_⟩
  simp [abs_of_nonneg hv0]

theorem choices_enlarged_converse (hdis : m.disjoint) {d P : ℕ}
    {u v : PhysicalState K J} (hu : u ∈ m.enlarged J d) (hv : v ∈ m.enlarged J d)
    (hxu : ∃ w ∈ m.states J d, w.1=u.1) (hxv : ∃ w ∈ m.states J d, w.1=v.1)
    (huy : m.verticalOK u.1.2) (hvy : m.verticalOK v.1.2)
    {k : PhysicalChoice K J} (hk : k ∈ m.fullChoices J d P u v) :
    k ∈ options (m.slice J d) u v := by
  obtain ⟨_,ha⟩ := PhysicalWalk.mem_admissibleChoices.mp hk
  let e := decodeSlot (u,v,k)
  have hsrc : e.src = u.2 := decoded_src u v k
  have hdst : e.dst = v.2 := ha.2.1
  have hvo : e.Valid m.bands := ha.1
  have ho : e.oldProd ∈ m.A := ha.2.2.1
  have hn : e.newProd ∈ m.A := ha.2.2.2.1
  have hd : padGate d e.sharedProd := ha.2.2.2.2.1
  have hdet : crossV u.1 v.1 = (e.srcProd:ℤ) - (e.dstProd:ℤ) := ha.2.2.2.2.2
  obtain ⟨hop,hco,hpad,hgood⟩ := m.op_description hdis e hvo ho hn
  obtain ⟨p,hp,hp₁,hp₂⟩ := m.enlarged_cross_pair hu hv hxu hvy
  obtain ⟨q,hq,hq₁,hq₂⟩ := m.enlarged_cross_pair hv hu hxv huy
  have hs : e.srcProd = labelProdAt u := by unfold SlotOp.srcProd labelProdAt; rw [hsrc]
  have ht : e.dstProd = labelProdAt v := by unfold SlotOp.dstProd labelProdAt; rw [hdst]
  have hs' : srcState e p q = u := by
    unfold srcState
    rw [hs,← hp₁,← hq₂,hsrc]
  have ht' : dstState e p q = v := by
    unfold dstState
    rw [ht,← hq₁,← hp₂,hdst]
  have hg : detGate (padD e.kept) e.newProd e.oldProd p q := by
    have hl : (srcState e p q).1 = u.1 := congrArg Prod.fst hs'
    have hr : (dstState e p q).1 = v.1 := congrArg Prod.fst ht'
    rw [← hl,← hr] at hdet
    simp only [srcState,dstState,SlotOp.srcProd_eq,SlotOp.dstProd_eq,
      mul_comm e.oldProd e.sharedProd,mul_comm e.newProd e.sharedProd,Nat.cast_mul] at hdet
    simpa only [detGate,liftPoint,Nat.cast_mul,show padD e.kept = e.sharedProd from rfl] using hdet
  apply mem_options.mpr
  refine mem_filter.mpr ⟨mem_image.mpr ⟨((e.newProd,e.oldProd),(p,q),e.kept,e.pick),?_,?_⟩,hd⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hn,ho⟩,mem_product.mpr
      ⟨mem_product.mpr ⟨hp,hq⟩,mem_product.mpr ⟨hpad,mem_univ _⟩⟩⟩,hco,hgood,hg⟩
  · change arc (slot m.r e.newProd e.oldProd e.kept e.pick) p q = (u,v,k)
    rw [hop,arc,hs',ht']
    rfl

theorem enlarged_edge_support (hdis : m.disjoint) {d P : ℕ}
    {V : Fin K → ℝ} {t : ℝ} {a b ξ : ℕ → ℂ}
    {u v : PhysicalState K J} (hu : u ∈ m.enlarged J d) (hv : v ∈ m.enlarged J d)
    (h₁ : m.onStates J d a b u ≠ 0) (h₂ : m.onStates J d a b v ≠ 0)
    (hne : m.fullMat J d P V t ξ u v ≠ 0) :
    u ∈ m.states J d ∧ v ∈ m.states J d := by
  have ex : ∃ k, k ∈ m.fullChoices J d P u v := by
    by_contra! h
    apply hne
    exact sum_eq_zero fun k hk => (h k hk).elim
  obtain ⟨k,hk⟩ := ex
  have h := mem_options.mp (m.choices_enlarged_converse hdis hu hv (m.onStates_has_position h₁) (m.onStates_has_position h₂) (m.onStates_vertical h₁) (m.onStates_vertical h₂) hk)
  exact ⟨mem_union.mpr (Or.inl (mem_image.mpr ⟨_,h,rfl⟩)),
    mem_union.mpr (Or.inr (mem_image.mpr ⟨_,h,rfl⟩))⟩

theorem restrict_enlarged (hdis : m.disjoint) {d P : ℕ}
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    {S : Finset (PhysicalState K J)} (hS : S ⊆ m.enlarged J d) :
    m.fullPair J d P V t a b ξ S =
    m.fullPair J d P V t a b ξ (S ∩ m.states J d) := by
  rw [pair_as_edges,pair_as_edges]
  symm
  refine sum_subset (product_subset_product inter_subset_left inter_subset_left) ?_
  rintro ⟨u,v⟩ h hnot
  obtain ⟨hu,hv⟩ := mem_product.mp h
  dsimp only
  by_cases h₁ : m.onStates J d a b u = 0
  · rw [h₁,star_zero,mul_zero,zero_mul]
  by_cases h₂ : m.onStates J d a b v = 0
  · rw [h₂,mul_zero,mul_zero]
  by_cases he : m.fullMat J d P V t ξ u v = 0
  · rw [he,zero_mul,mul_zero]
  obtain ⟨hu',hv'⟩ := m.enlarged_edge_support hdis (hS hu) (hS hv)
    h₁ h₂ he
  exact (hnot (mem_product.mpr ⟨mem_inter.mpr ⟨hu,hu'⟩,mem_inter.mpr ⟨hv,hv'⟩⟩)).elim


def enlargedTrimmed (J d : ℕ) (good : PhysicalState K J → Prop) :=
  (m.enlarged J d).filter good

theorem trimmed_subset_enlargedTrimmed (J d : ℕ) (good : PhysicalState K J → Prop) :
    m.trimmed J d good ⊆ m.enlargedTrimmed J d good :=
  Finset.filter_subset_filter _ (m.complete_subset_enlarged J d)

theorem fullPair_enlargedTrimmed_eq_trimmed (hdis : m.disjoint) (J d P : ℕ)
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) (good : PhysicalState K J → Prop) :
    m.fullPair J d P V t a b ξ (m.enlargedTrimmed J d good) =
    m.fullPair J d P V t a b ξ (m.trimmed J d good) := by
  rw [m.restrict_enlarged hdis V t a b ξ (S:=m.enlargedTrimmed J d good) (Finset.filter_subset _ _),
    m.restrict_complete hdis V t a b ξ (S:=m.trimmed J d good) (Finset.filter_subset _ _)]
  have h : m.enlargedTrimmed J d good ∩ m.states J d =
      m.trimmed J d good ∩ m.states J d := by
    ext u
    simp only [Finset.mem_inter,enlargedTrimmed,trimmed,Finset.mem_filter]
    constructor
    · rintro ⟨⟨_,hg⟩,hu⟩
      exact ⟨⟨(m.active_frame hu).1,hg⟩,hu⟩
    · rintro ⟨⟨hu,hg⟩,hs⟩
      exact ⟨⟨m.complete_subset_enlarged J d hu,hg⟩,hs⟩
  rw [h]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}




theorem path_code_labels (m : MarkBox K) (c : (Code n W K (J+1) P)) (hn : 0 < n)
    (hdis : m.disjoint) (hvalid : ∀ j : Fin n, (codeOp c j).Valid m.bands) :
    ∀ j ≤ n, (listAt c j ∈ allPads m.s (J+1)) ∧
      labelProdAt ((0,0),listAt c j) = denom c j := by
  intro j hj
  by_cases hjn : j < n
  · let k : Fin n := ⟨j,hjn⟩
    have hk := (codeOp c k).valid_iff_src m.bands |>.mp (hvalid k)
    have hs := codeOp_src c k
    have hden := (codeOp_denoms c k hdis (hvalid k)).1
    refine ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr ?_),?_⟩
    · intro a
      simpa [hs,MarkBox.bands] using (hk i).2.1 a
    · unfold denom
      rw [show labelProd (active c j) = (codeOp c k).srcProd from hden]
      unfold labelProdAt SlotOp.srcProd
      rw [hs]
  · have he : j = n := by omega
    subst j
    let k : Fin n := ⟨n-1,by omega⟩
    have hk1 : k.val+1 = n := by dsimp [k]; omega
    have hv := (SlotOp.valid_reverse_iff (codeOp c k) m.bands).mpr (hvalid k)
    have hk := ((codeOp c k).reverse.valid_iff_src m.bands).mp hv
    have hs : (codeOp c k).reverse.src = listAt c n := by
      rw [SlotOp.src_reverse,codeOp_dst,hk1]
    have hden := (codeOp_denoms c k hdis (hvalid k)).2
    rw [hk1] at hden
    refine ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr ?_),?_⟩
    · intro a
      simpa [hs,MarkBox.bands] using (hk i).2.1 a
    · unfold denom
      rw [hden,← SlotOp.srcProd_reverse]
      unfold labelProdAt SlotOp.srcProd
      rw [hs]

theorem enlarged_present_v1 (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) (d : ℕ) (c : (Code n W K (J+1) P))
    (hn : 0 < n) (hdis : m.disjoint) (hvalid : ∀ j : Fin n, (codeOp c j).Valid m.bands)
    (hprim : ∀ j≤n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hprime : ∀ p ∈ alphabet c,p.Prime) (hd : 0 < d)
    {z : RootRows} (hz : z ∈ physicalRoots (m.U d:ℝ) m.height 1 16 1 2 c) :
    present (m.enlargedTrimmed J d (m.v1LocalGate μ Z Δ ε)) c z ↔
      (∀ j≤n, physicalRectangle (m.U d:ℝ) m.height (posAt c z j) ∧
        m.spacingGate μ Z Δ ε (posAt c z j,listAt c j)) ∧
      v1CodeMask m μ Z Δ ε c (1/16) ((z.1.2:ℝ)/(z.1.1:ℝ)) = true := by
  classical
  have hU : (0:ℝ) < m.U d := by exact_mod_cast m.hU hd
  have hV : 0 < m.height := by
    have hn0 : 0 < m.N := by have := m.hN; omega
    unfold height
    positivity
  obtain ⟨hz0,hdiv⟩ := mem_physicalRoots.mp hz
  obtain ⟨⟨hu,hub,hua,hc,_⟩,_,_,hdet⟩ := (mem_plainRoots hV z).mp hz0
  have hu16 : (z.1.1:ℝ) ≤ 16*(m.U d:ℝ) := by
    have hh := (Nat.cast_le.mpr hub).trans (Nat.floor_le (show 0≤(m.U d:ℝ)*16 by positivity))
    linarith
  have htau (j : ℕ) (hbox : physicalRectangle (m.U d:ℝ) m.height (posAt c z j)) :
      (1/16:ℝ) ≤ tau ((z.1.2:ℝ)/(z.1.1:ℝ)) (vertex c j) :=
    (grid_tau_box hU hu (by simpa using hua) hu16 hbox.1.1 hbox.1.2).1
  have hex (j : ℕ) (hj : j ≤ n) :
      PhysicalWalk.stateAt (rootPath c z) j ∈ m.enlargedTrimmed J d (m.v1LocalGate μ Z Δ ε) ↔
        physicalRectangle (m.U d:ℝ) m.height (posAt c z j) ∧
          m.v1LocalGate μ Z Δ ε (posAt c z j,listAt c j) := by
    have hp (p : (PhysicalState K J)) := m.mem_enlarged (d:=d) p
    have hstate : PhysicalWalk.stateAt (rootPath c z) j = (posAt c z j,listAt c j) := by
      unfold PhysicalWalk.stateAt
      rw [rootPath_pos c z hj, rootPath_labels]
      rfl
    rw [hstate,enlargedTrimmed,Finset.mem_filter,hp]
    have hcop : IsCoprime (posAt c z j).1 (posAt c z j).2 :=
      (place_primitive hdet (vertex c j)).mpr (hprim j hj)
    obtain ⟨hlist,hlabel⟩ := path_code_labels m c hn hdis hvalid j hj
    constructor
    · rintro ⟨⟨hx,hy,_,_,_⟩,hg⟩
      exact ⟨⟨hx,hy⟩,hg⟩
    · rintro ⟨⟨hx,hy⟩,hg⟩
      have hnat : 0 ≤ (posAt c z j).1 := by
        exact_mod_cast hU.le.trans hx.1
      have hD : ((labelProdAt ((0,0),listAt c j):ℕ):ℤ) ∣ (posAt c z j).1 := by
        rw [hlabel]
        exact denom_dvd_pos hprime hdiv hj
      have hD' : labelProdAt ((posAt c z j,listAt c j):(PhysicalState K J)) ∣ (posAt c z j).1.natAbs := by
        apply Int.natCast_dvd_natCast.mp
        rw [Int.natAbs_of_nonneg hnat]
        exact hD
      exact ⟨⟨hx,hy,hcop,hlist,hD'⟩,hg⟩
  unfold present
  constructor
  · intro h
    have hh j hj := (hex j hj).mp (h j hj)
    refine ⟨fun j hj => ⟨(hh j hj).1,(hh j hj).2.2⟩,?_⟩
    exact (v1CodeMask_grid m μ Z Δ ε c (by norm_num) hu hc hdet hprim
      (fun j hj => htau j (hh j hj).1)).mpr (fun j hj => (hh j hj).2)
  · rintro ⟨hbox,haux⟩ j hj
    have h := (v1CodeMask_grid m μ Z Δ ε c (by norm_num) hu hc hdet hprim
      (fun j hj => htau j (hbox j hj).1)).mp haux
    exact (hex j hj).mpr ⟨(hbox j hj).1,h j hj⟩

theorem v1Enlarged_gridEvaluation (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (d : ℕ) (c : (Code n W K (J+1) P)) (β : ℝ)
    (hn : 0 < n) (hdis : m.disjoint) (hvalid : ∀ j : Fin n, (codeOp c j).Valid m.bands)
    (hprim : ∀ j≤n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hprime : ∀ p ∈ alphabet c,p.Prime) (hd : 0 < d) :
    GridEvaluation (m.enlargedTrimmed J d (m.v1LocalGate μ Z Δ ε)) (m.U d:ℝ) m.height β c
      (codeF m μ Z Δ ε c (m.U d:ℝ) m.height β (v1CodeMask m μ Z Δ ε c (1/16))) := by
  classical
  have hU : (0:ℝ) < m.U d := by exact_mod_cast m.hU hd
  have hV : 0 < m.height := by
    have hn0 : 0 < m.N := by have := m.hN; omega
    unfold height
    positivity
  exact codeF_gridEvaluation m μ Z Δ ε c hU hV hprim hprime _
    (v1CodeMask m μ Z Δ ε c (1/16))
    (fun z hz => enlarged_present_v1 m μ Z Δ ε d c hn hdis hvalid hprim hprime hd hz)

theorem v1Enlarged_sectionBounds (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (d : ℕ) (c : (Code n W K (J+1) P)) {β H : ℝ}
    (hW : 1≤(m.U d:ℝ)*m.height) (hΔ : ∀ i, 0≤Δ i)
    (hvertex : ∀ j≤n, |vertexRealA c j|≤H ∧ |vertexRealB c j|≤H) :
    SectionBounds 1 16 1 2 1 (codeVariation m Z Δ c (m.U d:ℝ) m.height β H
      (v1CodeCost m Z Δ c (1/16)))
      (codeF m μ Z Δ ε c (m.U d:ℝ) m.height β (v1CodeMask m μ Z Δ ε c (1/16))) :=
  codeF_sectionBounds m μ Z Δ ε c hW hΔ
    (v1CodeCost_nonneg m Z Δ c (by norm_num) hΔ) hvertex
    (v1CodeMask m μ Z Δ ε c (1/16))
    (v1CodeMask_measurable m μ Z Δ ε c (1/16))
    (v1CodeMask_BV m μ Z Δ ε c (1/16) (by norm_num) hΔ)



end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D2 SmoothPred.D5 SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

private theorem firstMultiplier_cap_of_label_bound (L : SourceList K J) (A : ℕ)
    (hL : ∀ i j, L i j ≤ P) :
    ∀ a ∈ firstMultipliers L A, a ≤ A*(P+1)^(K*J) := by
  intro a ha
  obtain ⟨⟨l,pick⟩,hm,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have hl := (mem_Icc.mp (mem_product.mp hm).1).2
  have hk : sharedKey L pick ≤ (P+1)^(K*J) := by
    unfold sharedKey SlotOp.sharedProd SlotOp.ofSrc
    calc
      _ ≤ ∏ _i : Fin K, ∏ _j : Fin J, (P+1) :=
        prod_le_prod (fun i _ => prod_le_prod (fun j _ =>
          (hL i ((pick i).succAbove j)).trans (Nat.le_succ P)))
      _ = _ := by
        simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul]
        rw [mul_comm J K]
  exact Nat.mul_le_mul hl hk

theorem firstWindowCost_cap (S : Finset ℕ) {c d low δ X : ℝ} {T : ℕ}
    (hlo : 0 < low) (hδ : 0 ≤ δ) (hX : 0 ≤ X)
    (hU : |c| ≤ X ∧ |d| ≤ X) (hT : ∀ a ∈ S, a ≤ T) :
    firstWindowCost S c d low δ ≤
      (S.card:ℝ)*(4*(2*(T:ℝ)*X/low+δ)+2) := by
  have hh (a : ℕ) (ha : a ∈ S) :
      |(a:ℝ)*c|+|(a:ℝ)*d| ≤ 2*(T:ℝ)*X := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg a),← mul_add]
    have hA : (a:ℝ) ≤ T := by exact_mod_cast hT a ha
    calc
      _ ≤ (T:ℝ)*(|c|+|d|) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ (T:ℝ)*(2*X) :=
        mul_le_mul_of_nonneg_left (by linarith [hU.1,hU.2]) (by positivity)
      _ = _ := by ring
  unfold firstWindowCost
  calc
    _ ≤ ∑ _a ∈ S, (4*(2*(T:ℝ)*X/low+δ)+2) := by
      apply sum_le_sum
      intro a ha
      have h := div_le_div_of_nonneg_right (hh a ha) hlo.le
      linarith
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem codeFirstCost_cap (m : MarkBox K) (c : (Code n W K (J+1) P)) {low X : ℝ}
    (hlo : 0 < low) (hX : 0 ≤ X)
    (hLabel : ∀ j : Fin (n+1), ∀ i k, listAt c j i k ≤ P)
    (hPrim : ∀ j : Fin (n+1), IsCoprime (vertex c j).1 (vertex c j).2)
    (hGeo : ∀ j : Fin (n+1), |((vertex c j).1:ℝ)|+1 ≤ X ∧
      |((vertex c j).2:ℝ)|+1 ≤ X) :
    codeFirstCost m c (fun j => smallCompanion (vertex c j)) low ≤
      (n+1:ℝ)*(m.v1Level:ℝ)*(J+1:ℝ)^K*
        (4*(2*(m.v1Cap J P:ℝ)*X/low+m.v1Width)+2) := by
  let M : ℝ := 4*(2*(m.v1Cap J P:ℝ)*X/low+m.v1Width)+2
  have hM : 0 ≤ M := by
    have := m.v1Width_pos
    unfold M
    positivity
  have hpoint (j : Fin (n+1)) :
      firstWindowCost (firstMultipliers (listAt c j) m.v1Level)
        (smallCompanion (vertex c j)).1 (smallCompanion (vertex c j)).2 low m.v1Width ≤
      (m.v1Level:ℝ)*(J+1:ℝ)^K*M := by
    have hw := (smallCompanion_spec (hPrim j)).2
    refine (firstWindowCost_cap _ hlo m.v1Width_pos.le hX
      ⟨hw.1.trans (hGeo j).1,hw.2.trans (hGeo j).2⟩
      (firstMultiplier_cap_of_label_bound _ _ (hLabel j))).trans ?_
    have hcard : ((firstMultipliers (listAt c j) m.v1Level).card:ℝ) ≤
        (m.v1Level:ℝ)*(J+1:ℝ)^K := by
      exact_mod_cast firstMultipliers_card (listAt c j) m.v1Level
    exact mul_le_mul_of_nonneg_right hcard hM
  unfold codeFirstCost
  refine (sum_le_sum (fun j _ => hpoint j)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  unfold M
  ring


end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

theorem code_slots_bounded (c : (Code n W K (J+1) P)) (j : ℕ) (i : Fin K) (k : Fin (J+1)) :
    listAt c j i k ≤ P := by
  induction j with
  | zero =>
    change (c.2.1 i k).val + 1 ≤ P
    exact Nat.succ_le_of_lt (c.2.1 i k).isLt
  | succ j ih =>
    by_cases h : j < n
    · simp only [listAt,dite_eq_left h]
      split
      · exact Nat.succ_le_of_lt (c.2.2 ⟨j,h⟩ i).2.isLt
      · exact ih
    · simpa only [listAt,dite_eq_right h] using ih

theorem code_coord_bounded (c : (Code n W K (J+1) P)) (hW : 1 ≤ W) (j : ℕ) (hj : j ≤ n) :
    |vertexRealA c j| ≤ W ∧ |vertexRealB c j| ≤ W := by
  cases j with
  | zero =>
    norm_num [vertexRealA,vertexRealB,vertex]
    exact_mod_cast hW
  | succ j =>
    have hx := (decode_bounded c).coords ⟨j,hj⟩
    unfold vertexRealA vertexRealB
    rw [← Int.cast_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.abs_eq_natAbs,Int.cast_natCast,
      Int.cast_natCast]
    exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩

private theorem sharedKey_bound (L : SourceList K J) (hL : ∀ i j, L i j ≤ P)
    (pick : Fin K → Fin (J+1)) : sharedKey L pick ≤ (P+1)^(K*J) := by
  unfold sharedKey SlotOp.sharedProd SlotOp.ofSrc
  calc
    _ ≤ ∏ _i : Fin K, ∏ _j : Fin J, (P+1) :=
      prod_le_prod (fun i _ => prod_le_prod (fun j _ =>
        (hL i ((pick i).succAbove j)).trans (Nat.le_succ P)))
    _ = _ := by
      simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul]
      rw [mul_comm J K]

theorem keySet_bound (L : SourceList K J) (hL : ∀ i j, L i j ≤ P) (Z : ℕ) :
    ∀ a ∈ keySet L Z, a ≤ (P+1)^(K*J)*Z := by
  intro a ha
  obtain ⟨⟨pick,z⟩,hp,rfl⟩ := mem_image.mp ha
  exact Nat.mul_le_mul (sharedKey_bound L hL pick) (mem_Icc.mp (mem_product.mp hp).2).2

private theorem arrSpace_count_cap (m : MarkBox K)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (I : Finset (Fin K)) :
    (m.arrSpace I).card ≤ (P+1)^K := by
  have hc (i : Fin K) : (m.s i).card ≤ P+1 := by
    have hs : m.s i ⊆ range (P+1) := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hP i p hp))
    exact (Finset.card_le_card hs).trans_eq (card_range _)
  have hi : Fintype.card ↥I ≤ K := by
    simpa using (card_le_univ I)
  unfold arrSpace
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : ↥I, (P+1) := prod_le_prod (fun i _ => hc i)
    _ ≤ _ := by
      simp only [prod_const,card_univ]
      exact Nat.pow_le_pow_right (Nat.zero_lt_succ P) hi

private theorem arrSpace_prod_cap (m : MarkBox K)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (I : Finset (Fin K))
    (t : ↥I → ℕ) (ht : t ∈ m.arrSpace I) :
    (∏ i, t i) ≤ (P+1)^K := by
  have hi : Fintype.card ↥I ≤ K := by simpa using (card_le_univ I)
  calc
    _ ≤ ∏ _i : ↥I, (P+1) := prod_le_prod (fun i _ =>
      (hP i _ (Fintype.mem_piFinset.mp ht i)).trans (Nat.le_succ P))
    _ ≤ _ := by
      simp only [prod_const,card_univ]
      exact Nat.pow_le_pow_right (Nat.zero_lt_succ P) hi

private theorem pairCost_cap (S : Finset ℕ) (T M : ℕ)
    {c d low Δ X : ℝ} (hlo : 0 < low) (hΔ : 0 ≤ Δ) (hX : 0 ≤ X)
    (hcd : |c| ≤ X ∧ |d| ≤ X) (hS : ∀ a ∈ S, a ≤ M) :
    spacingWindowCost S T c d low Δ ≤
      (S.card:ℝ)^2 * (4*(2*(M:ℝ)*(T:ℝ)*X/low+Δ)+2) := by
  let G := 4*(2*(M:ℝ)*(T:ℝ)*X/low+Δ)+2
  have hG : 0 ≤ G := by unfold G; positivity
  have hg (q : ℕ×ℕ) (hq : q ∈ spacingPairs S) :
      4*((|slopeFactor T q*c|+|slopeFactor T q*d|)/low+Δ)+2 ≤ G := by
    obtain ⟨⟨h1,h2⟩,_⟩ := And.imp_left mem_product.mp (mem_filter.mp hq)
    have h1' : (q.1:ℝ) ≤ M := by exact_mod_cast hS _ h1
    have h2' : (q.2:ℝ) ≤ M := by exact_mod_cast hS _ h2
    have hdiff : |(q.1:ℝ)-(q.2:ℝ)| ≤ (M:ℝ) := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) q.1,Nat.cast_nonneg (α:=ℝ) q.2]
    have hslope : |slopeFactor T q| ≤ (M:ℝ)*(T:ℝ) := by
      unfold slopeFactor
      rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (T:ℝ) from Nat.cast_nonneg T)]
      exact mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg T)
    have hcd' : |slopeFactor T q*c|+|slopeFactor T q*d| ≤ 2*(M:ℝ)*(T:ℝ)*X := by
      rw [abs_mul,abs_mul,← mul_add]
      refine (mul_le_mul hslope (show |c|+|d| ≤ 2*X by linarith [hcd.1,hcd.2])
        (by positivity) (by positivity)).trans_eq (by ring)
    have hh := div_le_div_of_nonneg_right hcd' hlo.le
    unfold G
    linarith
  unfold spacingWindowCost
  refine (sum_le_sum hg).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hG
  have h := (card_filter_le _ _ : (spacingPairs S).card ≤ (S×ˢS).card)
  rw [card_product] at h
  have hh : (spacingPairs S).card ≤ S.card^2 := by simpa only [sq, spacingPairs] using h
  exact_mod_cast hh

theorem massWindowCost_cap (m : MarkBox K) (L : SourceList K J) (I : Finset (Fin K))
    (Z : ℕ) {c d low Δ X : ℝ}
    (hlo : 0 < low) (hΔ : 0 ≤ Δ) (hX : 0 ≤ X)
    (hcd : |c| ≤ X ∧ |d| ≤ X) (hL : ∀ i j, L i j ≤ P)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) :
    massWindowCost m L I Z c d low Δ ≤
      ((P+1:ℕ):ℝ)^K*((J+1:ℝ)^K*(Z:ℝ))^2*
        (4*(2*(((P+1:ℕ):ℝ)^(K*J)*(Z:ℝ))*((P+1:ℕ):ℝ)^K*X/low+Δ)+2) := by
  let S := m.arrSpace Iᶜ
  let M := (P+1)^(K*J)*Z
  let G : ℝ := 4*(2*(M:ℝ)*((P+1:ℕ):ℝ)^K*X/low+Δ)+2
  have hG : 0 ≤ G := by unfold G; positivity
  have hK : ((keySet L Z).card:ℝ) ≤ (J+1:ℝ)^K*(Z:ℝ) := by
    exact_mod_cast keySet_card L Z
  have hS : (S.card:ℝ) ≤ ((P+1:ℕ):ℝ)^K := by
    exact_mod_cast arrSpace_count_cap m hP Iᶜ
  have hh (u : ↥Iᶜ → ℕ) (hu : u ∈ S) :
      spacingWindowCost (keySet L Z) (∏ j, u j) c d low Δ ≤ ((J+1:ℝ)^K*(Z:ℝ))^2*G := by
    refine (pairCost_cap _ _ M hlo hΔ hX hcd (keySet_bound L hL Z)).trans ?_
    apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2) _
      (by positivity) (by positivity)
    have h := arrSpace_prod_cap m hP Iᶜ u hu
    have h' : ((∏ j, u j : ℕ):ℝ) ≤ ((P+1:ℕ):ℝ)^K := by exact_mod_cast h
    unfold G
    gcongr
  unfold massWindowCost
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_right hS
    (mul_nonneg (sq_nonneg ((J+1:ℝ)^K*(Z:ℝ))) hG)
  exact h.trans_eq (by unfold G M; push_cast; ring)

theorem codeGoodCost_cap (m : MarkBox K) (Z : Fin K → ℕ) (Δ : Fin K → ℝ)
    (c : (Code n W K (J+1) P)) {low X : ℝ} (Zmax : ℕ)
    (hlo : 0 < low) (hX : 0 ≤ X)
    (hZ : ∀ i, Z i ≤ Zmax) (hΔ : ∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hPrim : ∀ j : Fin (n+1), IsCoprime (vertex c j).1 (vertex c j).2)
    (hGeo : ∀ j : Fin (n+1), |((vertex c j).1:ℝ)|+1 ≤ X ∧
      |((vertex c j).2:ℝ)|+1 ≤ X) :
    codeGoodCost m Z Δ c low ≤ (n+1:ℝ)*2^K *
      (((P+1:ℕ):ℝ)^K*((J+1:ℝ)^K*(Zmax:ℝ))^2*
        (4*(2*(((P+1:ℕ):ℝ)^(K*J)*(Zmax:ℝ))*((P+1:ℕ):ℝ)^K*X/low+1)+2)) := by
  let M : ℝ := ((P+1:ℕ):ℝ)^K*((J+1:ℝ)^K*(Zmax:ℝ))^2*
        (4*(2*(((P+1:ℕ):ℝ)^(K*J)*(Zmax:ℝ))*((P+1:ℕ):ℝ)^K*X/low+1)+2)
  have hM : 0 ≤ M := by unfold M; positivity
  have hpoint (j : GoodIndex n K) : (let w := smallCompanion (vertex c j.1)
      let I := j.2.val
      let p := I.max' j.2.property
      massWindowCost m (listAt c j.1) I (Z p) w.1 w.2 low (Δ p)) ≤ M := by
    dsimp only
    let p := j.2.val.max' j.2.property
    have hw := (smallCompanion_spec (hPrim j.1)).2
    have hc := massWindowCost_cap m (listAt c j.1) j.2.val (Z p) hlo (hΔ p).1 hX
      ⟨hw.1.trans (hGeo j.1).1,hw.2.trans (hGeo j.1).2⟩
      (code_slots_bounded c j.1) hP
    refine hc.trans ?_
    have hZ' : (Z p:ℝ) ≤ Zmax := by exact_mod_cast hZ p
    have hΔ' := (hΔ p).2
    have hΔ0 := (hΔ p).1
    unfold M
    gcongr
  unfold codeGoodCost
  refine (sum_le_sum (fun j _ => hpoint j)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hM
  have hi : Fintype.card {I : Finset (Fin K) // I.Nonempty} ≤ 2^K := by
    simpa using (Fintype.card_subtype_le (p := fun I : Finset (Fin K) => I.Nonempty))
  have h := Nat.mul_le_mul_left (n+1) hi
  simpa only [GoodIndex,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using (show (((n+1)*Fintype.card
     {I : Finset (Fin K) // I.Nonempty}:ℕ):ℝ) ≤ (((n+1)*2^K:ℕ):ℝ) by exact_mod_cast h)




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory Filter Real
open scoped ENNReal BigOperators Topology
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {n W K J P : ℕ}

theorem firstWidth_le_one (m : MarkBox K) : m.v1Width ≤ 1 := by
  unfold v1Width
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast m.hB.le) (by norm_num)



theorem v1Variation_envelope (m : MarkBox K) (Z : Fin K → ℕ) (Δ : Fin K → ℝ)
    (c : (Code n W K (J+1) P)) (U V β : ℝ) (Zmax : ℕ) {T : ℝ} (hT : 2 ≤ T)
    (hW : 1 ≤ W) (hn : (n+1:ℝ) ≤ T) (hJ : (J+1:ℝ)^K ≤ T)
    (hP₁ : ((P+1:ℕ):ℝ)^K ≤ T) (hPJ : ((P+1:ℕ):ℝ)^(K*J) ≤ T)
    (hK : (2:ℝ)^K ≤ T) (hZ : ∀ i, Z i ≤ Zmax) (hZmax : (Zmax:ℝ) ≤ T)
    (hXYZ : (W:ℝ)+1 ≤ T) (hB : (m.v1Level:ℝ) ≤ T)
    (hβ : |2*Real.pi*β*U*V| ≤ T) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hΔ : ∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1)
    (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2) :
    codeVariation m Z Δ c U V β W (v1CodeCost m Z Δ c (1/16)) ≤ 20000*T^11 := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h4 : 1 ≤ T^4 := one_le_pow₀ hT1
  have h3 : 1 ≤ T^3 := one_le_pow₀ hT1
  have hδ0 := m.v1Width_pos.le
  have hδ1 := firstWidth_le_one m
  have hGeo (j : Fin (n+1)) : |((vertex c j).1:ℝ)|+1 ≤ T ∧
      |((vertex c j).2:ℝ)|+1 ≤ T := by
    obtain ⟨h1,h2⟩ := code_coord_bounded c hW j (Nat.le_of_lt_succ j.isLt)
    exact ⟨(add_le_add h1 le_rfl).trans hXYZ,(add_le_add h2 le_rfl).trans hXYZ⟩
  have hCap : (m.v1Cap J P:ℝ) ≤ T*T := by
    unfold v1Cap
    push_cast
    exact mul_le_mul hB (by exact_mod_cast hPJ) (by positivity) hT0.le
  have hf : codeFirstCost m c (fun j => smallCompanion (vertex c j)) (1/16) ≤ 134*T^6 := by
    have h := codeFirstCost_cap m c (by norm_num : (0:ℝ)<1/16) hT0.le
      (fun j => code_slots_bounded c j) (fun j => hprim j (Nat.le_of_lt_succ j.isLt)) hGeo
    refine h.trans ?_
    calc
      _ ≤ T*T*T*(4*(2*(T*T)*T/(1/16)+1)+2) := by gcongr
      _ = 128*T^6+6*T^3 := by ring
      _ ≤ _ := by
        have hp : T^3 ≤ T^6 := pow_le_pow_right₀ hT1 (by decide)
        linarith
  have hg : codeGoodCost m Z Δ c (1/16) ≤ 134*T^11 := by
    have h := codeGoodCost_cap m Z Δ c Zmax (by norm_num : (0:ℝ)<1/16)
      hT0.le hZ hΔ hP (fun j => hprim j (Nat.le_of_lt_succ j.isLt)) hGeo
    refine h.trans ?_
    calc
      _ ≤ T*T*(T*(T*T)^2*(4*(2*(T*T)*T*T/(1/16)+1)+2)) := by gcongr
      _ = 128*T^11+6*T^7 := by ring
      _ ≤ _ := by
        have hp : T^7 ≤ T^11 := pow_le_pow_right₀ hT1 (by decide)
        linarith
  have hAngle : angleMagnitude (range n) (2*Real.pi*β*U*V) (W:ℝ) 16 2 ≤ 260*T^4 := by
    unfold angleMagnitude
    simp only [card_range]
    have hnn : (n:ℝ) ≤ T := by linarith
    have hw : (W:ℝ) ≤ T := by linarith
    calc
      _ ≤ 2*T*T*((4*16*2+2)*T^2) := by gcongr
      _ = _ := by ring
  have hf' : codeFirstCost m c (fun j => smallCompanion (vertex c j)) (1/16) ≤ 134*T^11 :=
    hf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by norm_num)) (by norm_num))
  have hAngle' : angleMagnitude (range n) (2*Real.pi*β*U*V) (W:ℝ) 16 2 ≤ 260*T^11 :=
    hAngle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by norm_num)) (by norm_num))
  have hEnd : 6*((n:ℝ)+1) ≤ 6*T^11 := by
    have hh : T ≤ T^11 := by
      simpa only [pow_one] using pow_le_pow_right₀ hT1 (show 1 ≤ 11 by norm_num)
    exact mul_le_mul_of_nonneg_left (hn.trans hh) (by norm_num)
  have hT11 : 1 ≤ T^11 := one_le_pow₀ hT1
  unfold codeVariation phaseBudget v1CodeCost
  simp only [card_range,Nat.cast_add,Nat.cast_one]
  linarith only [hf',hg,hAngle',hEnd,hT11]

theorem SectionBounds.raiseBudget {a b c d M B B' : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
    (h : SectionBounds a b c d M B F) (hb : B ≤ B') : SectionBounds a b c d M B' F :=
  ⟨h.measurable,h.bounded,
    fun s hs ρ hρ => (h.varT s hs ρ hρ).trans (ENNReal.ofReal_le_ofReal hb),
    fun s hs t ht => (h.varRho s hs t ht).trans (ENNReal.ofReal_le_ofReal hb),
    fun t ht ρ hρ => (h.varS t ht ρ hρ).trans (ENNReal.ofReal_le_ofReal hb)⟩


end SmoothPred.V2.PhaseBV
end

end
