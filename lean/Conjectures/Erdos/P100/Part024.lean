import Conjectures.Erdos.P100.Part023

namespace Diameter100.CircleDistances
open Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def circleParameterMatch (z : ℝ × ℝ) (p : XY × XY) : Prop :=
  circlePinRelation p.1 p.2 (circleChart z.1,circleChart z.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circleParameterMatch_iff (z : ℝ × ℝ) (p : XY × XY) :
    circleParameterMatch z p ↔ circleChartDistance p.1 z.1 = circleChartDistance p.2 z.2 := by
  unfold circleParameterMatch circlePinRelation circlePinConstant circleChartDistance
  constructor <;> intro h <;> linarith only [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def regularCirclePins (B : Finset XY) : Finset (XY × XY) :=
  (B ×ˢ B).filter fun p => circlePinConstant p.1 p.2 ≠ 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_five_point_budget (B : Finset XY) (hB : ∀ p ∈ B, p ≠ (0,0))
    (X : Finset ℝ) (T : Finset (X × X)) (hT : T.card = 5) :
    ((regularCirclePins B).filter fun p => ∀ z ∈ T, circleParameterMatch (z.1.val,z.2.val) p).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra hpq
  obtain ⟨hpR,hpT⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqR,hqT⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpB,hpk⟩ := Finset.mem_filter.mp hpR
  obtain ⟨hqB,_⟩ := Finset.mem_filter.mp hqR
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hpB
  obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hqB
  let F (z : X × X) := (circleChart z.1.val,circleChart z.2.val)
  have hF : Function.Injective F := by
    intro z w h
    exact Prod.ext (Subtype.ext (circleChart_injective (Prod.ext_iff.mp h).1))
      (Subtype.ext (circleChart_injective (Prod.ext_iff.mp h).2))
  have hcard : (T.image F).card = 5 := (Finset.card_image_of_injective T hF).trans hT
  have hfour := circle_pin_intersections_le_four (T.image F) p.1 p.2 q.1 q.2
    (hB _ hp₁) (hB _ hp₂) (hB _ hq₁) (hB _ hq₂) hpk hpq (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨circleChart_unit _,circleChart_unit _,hpT w hw,hqT w hw⟩)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem monotone_piece_on_finset (X : Finset ℝ) (U : Set ℝ) (f : ℝ → ℝ)
    (h : StrictMonoOn f U ∨ StrictAntiOn f U) :
    StrictMonoOn (fun x : X => f x.val) (Subtype.val ⁻¹' U) ∨
      StrictAntiOn (fun x : X => f x.val) (Subtype.val ⁻¹' U) := by
  rcases h with hm | hm
  · exact Or.inl (fun _ hx _ hy hxy => hm hx hy hxy)
  · exact Or.inr (fun _ hx _ hy hxy => hm hx hy hxy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_parameter_grid_visits : ∀ (X : Finset ℝ) (p : XY × XY) (hp₁ : p.1 ≠ (0,0)) (hp₂ : p.2 ≠ (0,0)) {i j : ℕ} (a : X → Fin i) (b : X → Fin j) (ha : Monotone a) (hb : Monotone b), (((Finset.univ : Finset (X × X)).filter fun z => circleParameterMatch (z.1.val,z.2.val) p).image fun z => (a z.1,b z.2)).card ≤ 81*(i+j) := fun (X : Finset Real) (p : Prod Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY) (hp₁ : @Ne Diameter100.CircleDistances.XY (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p) (@Prod.mk Real Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) (hp₂ : @Ne Diameter100.CircleDistances.XY (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p) (@Prod.mk Real Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) {i j : Nat} (a : (↥X) → Fin i) (b : (↥X) → Fin j) (ha : @Monotone (↥X) (Fin i) (@Subtype.preorder Real Real.instPreorder fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@PartialOrder.toPreorder (Fin i) (@Fin.instPartialOrder i)) a) (hb : @Monotone (↥X) (Fin j) (@Subtype.preorder Real Real.instPreorder fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@PartialOrder.toPreorder (Fin j) (@Fin.instPartialOrder j)) b) => @Exists.casesOn (Finset Real) (fun (R : Finset Real) => And (@LE.le Nat instLENat (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))))) (fun (x : @Exists (Finset Real) fun (R : Finset Real) => And (@LE.le Nat instLENat (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))))) => @LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) (Diameter100.CircleDistances.circleChartDistance_monotone_cover (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p) hp₁) fun (R : Finset Real) (h : And (@LE.le Nat instLENat (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))))) => @And.casesOn (@LE.le Nat instLENat (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) (fun (x : And (@LE.le Nat instLENat (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))))) => @LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) h fun (hR : @LE.le Nat instLENat (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (right : @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) => @Exists.casesOn (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) (fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) (fun (x : @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) => @LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) right fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) (h : And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) => @And.casesOn (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))) (fun (x : And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) => @LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) h fun (hU : ∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (hmono : ∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))) => @Exists.casesOn (Finset Real) (fun (R : Finset Real) => And (@LE.le Nat instLENat (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))))) (fun (x : @Exists (Finset Real) fun (R : Finset Real) => And (@LE.le Nat instLENat (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))))) => @LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) (Diameter100.CircleDistances.circleChartDistance_monotone_cover (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p) hp₂) fun (S : Finset Real) (h : And (@LE.le Nat instLENat (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))))) => @And.casesOn (@LE.le Nat instLENat (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) (fun (x : And (@LE.le Nat instLENat (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i))))) => @LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) h fun (hS : @LE.le Nat instLENat (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (right : @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) => @Exists.casesOn (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) (fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) (fun (x : @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) fun (U : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) => And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (U i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (U i)))) => @LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) right fun (V : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) → Set Real) (h : And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (V i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (V i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (V i)))) => @And.casesOn (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (V i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (V i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (V i))) (fun (x : And (∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (V i) x) (∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (V i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (V i)))) => @LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) h fun (hV : ∀ (x : Real), @Exists (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) fun (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Membership.mem Real (Set Real) (@Set.instMembership Real) (V i) x) (hanti : ∀ (i : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)), Or (@StrictMonoOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (V i)) (@StrictAntiOn Real Real Real.instPreorder Real.instPreorder (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (V i))) => let P := @Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X))); @id (@LE.le Nat instLENat (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (z : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) z)) (b (@Prod.snd (↥X) (↥X) z))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))) (let f := fun (z : @Subtype Real fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) => Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) z); let g := fun (z : @Subtype Real fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) => Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) z); let UP := fun (k : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => @Set.preimage (↥X) Real (@Subtype.val Real fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (U k); let VP := fun (l : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => @Set.preimage (↥X) Real (@Subtype.val Real fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (V l); have hcardR := @Eq.mpr (@LE.le Nat instLENat (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real R)) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) (@id (@Eq Prop (@LE.le Nat instLENat (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real R)) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@congrFun' Nat Prop (@LE.le Nat instLENat (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R)))) (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real R))) (@congrArg Nat (Nat → Prop) (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real R)) (@LE.le Nat instLENat) (@Eq.trans Nat (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fintype.card (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Fintype.card (↥R) (@Finset.Subtype.fintype Real R))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real R)) (@Fintype.card_sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R)) (@congr Nat Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fintype.card (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Fintype.card (↥R) (@Finset.Subtype.fintype Real R)) (@Finset.card Real R) (@congrArg Nat (Nat → Nat) (@Fintype.card (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)) (Fintype.card_fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Fintype.card_coe Real R (@Finset.Subtype.fintype Real R))))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@Decidable.byContradiction (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real R)) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) ((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real R)).decLe (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) fun (a : Not (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real R)) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) => (by omega)); have hcardS := @Eq.mpr (@LE.le Nat instLENat (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real S)) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) (@id (@Eq Prop (@LE.le Nat instLENat (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real S)) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@congrFun' Nat Prop (@LE.le Nat instLENat (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S)))) (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real S))) (@congrArg Nat (Nat → Prop) (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real S)) (@LE.le Nat instLENat) (@Eq.trans Nat (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fintype.card (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Fintype.card (↥S) (@Finset.Subtype.fintype Real S))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real S)) (@Fintype.card_sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S)) (@congr Nat Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fintype.card (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Fintype.card (↥S) (@Finset.Subtype.fintype Real S)) (@Finset.card Real S) (@congrArg Nat (Nat → Nat) (@Fintype.card (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)) (Fintype.card_fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Fintype.card_coe Real S (@Finset.Subtype.fintype Real S))))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@Decidable.byContradiction (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real S)) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) ((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real S)).decLe (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9)))) fun (a : Not (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Finset.card Real S)) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) => (by omega)); have hEq := fun (z : Prod (↥X) (↥X)) (hz : @Membership.mem (Prod (↥X) (↥X)) (Finset (Prod (↥X) (↥X))) (@SetLike.instMembership (Finset (Prod (↥X) (↥X))) (Prod (↥X) (↥X)) (@Finset.instSetLike (Prod (↥X) (↥X)))) P z) => @Iff.mp (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (@Eq Real (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p) (@Prod.fst Real Real (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))))) (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p) (@Prod.snd Real Real (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z)))))) (Diameter100.CircleDistances.circleParameterMatch_iff (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (@And.right (@Membership.mem (Prod (↥X) (↥X)) (Finset (Prod (↥X) (↥X))) (@SetLike.instMembership (Finset (Prod (↥X) (↥X))) (Prod (↥X) (↥X)) (@Finset.instSetLike (Prod (↥X) (↥X)))) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X))) z) (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (@Iff.mp (@Membership.mem (Prod (↥X) (↥X)) (Finset (Prod (↥X) (↥X))) (@SetLike.instMembership (Finset (Prod (↥X) (↥X))) (Prod (↥X) (↥X)) (@Finset.instSetLike (Prod (↥X) (↥X)))) (@Finset.filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X)))) z) (And (@Membership.mem (Prod (↥X) (↥X)) (Finset (Prod (↥X) (↥X))) (@SetLike.instMembership (Finset (Prod (↥X) (↥X))) (Prod (↥X) (↥X)) (@Finset.instSetLike (Prod (↥X) (↥X)))) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X))) z) (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p)) (@Finset.mem_filter (Prod (↥X) (↥X)) (fun (z : Prod (↥X) (↥X)) => Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z))) p) (fun (a : Prod (↥X) (↥X)) => Classical.propDecidable (Diameter100.CircleDistances.circleParameterMatch (@Prod.mk Real Real (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) a)) (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) a))) p)) (@Finset.univ (Prod (↥X) (↥X)) (@instFintypeProd (↥X) (↥X) (@Finset.Subtype.fintype Real X) (@Finset.Subtype.fintype Real X))) z) hz)); have hcov₁ := fun (z : Prod (↥X) (↥X)) (x : @Membership.mem (Prod (↥X) (↥X)) (Finset (Prod (↥X) (↥X))) (@SetLike.instMembership (Finset (Prod (↥X) (↥X))) (Prod (↥X) (↥X)) (@Finset.instSetLike (Prod (↥X) (↥X)))) P z) => hU (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.fst (↥X) (↥X) z)); have hcov₂ := fun (z : Prod (↥X) (↥X)) (x : @Membership.mem (Prod (↥X) (↥X)) (Finset (Prod (↥X) (↥X))) (@SetLike.instMembership (Finset (Prod (↥X) (↥X))) (Prod (↥X) (↥X)) (@Finset.instSetLike (Prod (↥X) (↥X)))) P z) => hV (@Subtype.val Real (fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Prod.snd (↥X) (↥X) z)); have hmono₁ := fun (k : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) => monotone_piece_on_finset X (U k) (Diameter100.CircleDistances.circleChartDistance (@Prod.fst Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (hmono k); have hmono₂ := fun (l : Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) => monotone_piece_on_finset X (V l) (Diameter100.CircleDistances.circleChartDistance (@Prod.snd Diameter100.CircleDistances.XY Diameter100.CircleDistances.XY p)) (hanti l); have h := @Diameter100.AlgebraicGeometry.equal_value_grid_card_of_monotone_covers (↥X) (↥X) Real (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@Subtype.instLinearOrder Real Real.linearOrder fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) (@Subtype.instLinearOrder Real Real.linearOrder fun (x : Real) => @Membership.mem Real (Finset Real) (@SetLike.instMembership (Finset Real) Real (@Finset.instSetLike Real)) X x) Real.linearOrder (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S)) i j P UP VP f g a b ha hb hEq hcov₁ hcov₂ hmono₁ hmono₂; @LE.le.trans Nat Nat.instPreorder (@Finset.card (Prod (Fin i) (Fin j)) (@Finset.image (Prod (↥X) (↥X)) (Prod (Fin i) (Fin j)) (fun (a b : Prod (Fin i) (Fin j)) => @instDecidableEqProd (Fin i) (Fin j) (instDecidableEqFin i) (instDecidableEqFin j) a b) (fun (p : Prod (↥X) (↥X)) => @Prod.mk (Fin i) (Fin j) (a (@Prod.fst (↥X) (↥X) p)) (b (@Prod.snd (↥X) (↥X) p))) P)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R))) (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j)) h (@Nat.mul_le_mul_right (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R))) (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S)))) (@OfNat.ofNat Nat (nat_lit 81) (instOfNatNat (nat_lit 81))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j) (@Nat.mul_le_mul (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥R) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real R) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real R))) (@Fintype.card (Sum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S)) (@instFintypeSum (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (↥S) (Fin.fintype (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Finset.card Real S) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Finset.Subtype.fintype Real S))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) hcardR hcardS)))
end Diameter100.CircleDistances
namespace Diameter100.CircleDistances
open Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circleMatches (X : Finset ℝ) (B : Finset XY) :
    Finset ((ℝ × ℝ) × (XY × XY)) :=
  ((X ×ˢ X) ×ˢ (B ×ˢ B)).filter fun z => circleParameterMatch z.1 z.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circleRegularMatches (X : Finset ℝ) (B : Finset XY) :
    Finset ((ℝ × ℝ) × (XY × XY)) :=
  ((X ×ˢ X) ×ˢ regularCirclePins B).filter fun z => circleParameterMatch z.1 z.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circleEqualRadiusMatches (X : Finset ℝ) (B : Finset XY) :
    Finset ((ℝ × ℝ) × (XY × XY)) :=
  (circleMatches X B).filter fun z => circlePinConstant z.2.1 z.2.2 = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_matches_split (X : Finset ℝ) (B : Finset XY) :
    (circleMatches X B).card = (circleRegularMatches X B).card+
      (circleEqualRadiusMatches X B).card := by
  classical
  let F := circleMatches X B
  let same (z : (ℝ × ℝ) × (XY × XY)) := circlePinConstant z.2.1 z.2.2 = 0
  have he : (F.filter fun z => ¬ same z) = circleRegularMatches X B := by
    ext z
    simp [F,same,circleMatches,circleRegularMatches,regularCirclePins,and_assoc,and_left_comm,and_comm]
  rw [← he]
  change F.card = _ + (F.filter same).card
  rw [Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := F) same).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_energy_lower (X : Finset ℝ) (B : Finset XY) (D : Finset ℝ)
    (hD : ∀ t ∈ X, ∀ p ∈ B, circleChartDistance p t ∈ D) :
    (X.card*B.card)^2 ≤ D.card*(circleMatches X B).card := by
  classical
  have he : productValueMatches X B (fun t p => circleChartDistance p t) = circleMatches X B := by
    ext z
    simp [productValueMatches,circleMatches,circleParameterMatch_iff]
  rw [← he]
  exact product_value_energy_lower X B (fun t p => circleChartDistance p t) D hD
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_equal_radius_energy_bound (X : Finset ℝ) (B : Finset XY) :
    (circleEqualRadiusMatches X B).card ≤ 2*X.card^2*B.card := by
  classical
  let T := circleEqualRadiusMatches X B
  let U := (X ×ˢ X) ×ˢ B
  let key (z : (ℝ × ℝ) × (XY × XY)) : (ℝ × ℝ) × XY := (z.1,z.2.1)
  have hU (z : (ℝ × ℝ) × (XY × XY)) (hz : z ∈ T) : key z ∈ U := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    exact Finset.mem_product.mpr ⟨h₁,(Finset.mem_product.mp h₂).1⟩
  have hF (p : (ℝ × ℝ) × XY) : (T.filter fun z => key z = p).card ≤ 2 := by
    let F := T.filter fun z => key z = p
    let V := F.image fun z => z.2.2
    have he : V.card = F.card := Finset.card_image_of_injOn (by
      intro z hz z' hz' hh
      have hkey := (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm
      exact Prod.ext (Prod.ext_iff.mp hkey).1 (Prod.ext (Prod.ext_iff.mp hkey).2 hh))
    change F.card ≤ _
    rw [← he]
    have hv : circleChart p.1.2 ≠ (0,0) := by
      intro h
      have hu := circleChart_unit p.1.2
      rw [h] at hu
      norm_num [radiusSquared] at hu
    apply fixed_radius_and_dot_card_le_two V (circleChart p.1.2) hv (radiusSquared p.2)
      (dot (circleChart p.1.1) p.2)
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hzT,hzp⟩ := Finset.mem_filter.mp hz
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hzT
    have hz₁ : z.1 = p.1 := (Prod.ext_iff.mp hzp).1
    have hz₂ : z.2.1 = p.2 := (Prod.ext_iff.mp hzp).2
    have hrad : radiusSquared z.2.2 = radiusSquared p.2 := by
      unfold circlePinConstant at hc
      rw [hz₂] at hc
      linarith only [hc]
    have hmatch := (Finset.mem_filter.mp hm).2
    unfold circleParameterMatch circlePinRelation at hmatch
    rw [hc,hz₁,hz₂] at hmatch
    refine ⟨hrad,?_⟩
    have hsym : dot z.2.2 (circleChart p.1.2) = dot (circleChart p.1.2) z.2.2 := by
      unfold dot
      ring
    rw [hsym]
    linarith only [hmatch]
  calc
    _ = ∑ p ∈ U, (T.filter fun z => key z = p).card :=
      Finset.card_eq_sum_card_fiberwise (f := key) hU
    _ ≤ ∑ _ ∈ U, 2 := Finset.sum_le_sum (fun p _ => hF p)
    _ = _ := by simp [U,Finset.card_product,pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_regular_energy_at_scale (X : Finset ℝ) (B : Finset XY)
    (hB : ∀ p ∈ B, p ≠ (0,0)) (r : ℝ) (hr : 1 ≤ r) (hrX : r ≤ X.card) :
    ((circleRegularMatches X B).card:ℝ) ≤ 3240*((regularCirclePins B).card:ℝ)*r +
      32*(120:ℝ)^(1/5:ℝ)*X.card*X.card*
        (81*((regularCirclePins B).card:ℝ)/r)^(4/5:ℝ) := by
  classical
  have hholder : Real.HolderConjugate (5:ℝ) (5/4:ℝ) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have h := ordered_product_curve_incidence_at_scale X X (regularCirclePins B)
    (fun z p => circleParameterMatch (z.1.val,z.2.val) p) 5 1 81 (by decide) hholder r hr hrX hrX
    (fun {i j} a b ha hb p hp => by
      obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact @circle_parameter_grid_visits X p (hB _ hp₁) (hB _ hp₂) i j a b ha hb)
    (circle_five_point_budget B hB X)
  rw [circleRegularMatches,product_incidence_card_eq_sum]
  norm_num [Nat.factorial_succ] at h ⊢
  exact h
end Diameter100.CircleDistances
namespace Diameter100.CircleDistances
open Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavy_unit_circle_chart_distance_bound (A : Finset XY) (X : Finset ℝ)
    (hX : ∀ t ∈ X, circleChart t ∈ A) (s : ℝ) (hs : 2 ≤ s)
    (hn : (A.card:ℝ) = s^100) (hm : s^94 ≤ X.card) :
    (A.card:ℝ) ≤ 45000*(LineDistances.squaredDistanceValues A).card := by
  classical
  let B := A.erase (0,0)
  let n : ℝ := A.card
  let m : ℝ := X.card
  let b : ℝ := B.card
  let N : ℝ := (regularCirclePins B).card
  let r := s^80
  let D := LineDistances.squaredDistanceValues A
  change n ≤ 45000*(D.card:ℝ)
  have hsp : 0 < s := by linarith only [hs]
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hn' : n = s^100 := hn
  have hnp : 0 < n := by rw [hn']; positivity
  have hmp : 0 < m := (pow_pos hsp 94).trans_le hm
  have hn₂ : 2 ≤ n := by
    rw [hn']
    exact (by norm_num : (2:ℝ) ≤ (2:ℝ)^100).trans (pow_le_pow_left₀ (by norm_num) hs _)
  have hB (p : XY) (hp : p ∈ B) : p ≠ (0,0) := (Finset.mem_erase.mp hp).1
  have hsub : B ⊆ A := Finset.erase_subset _ _
  have hb : b ≤ n := by dsimp only [n,b]; exact_mod_cast Finset.card_le_card hsub
  have hb₁ : n ≤ b+1 := by
    have he : A.card ≤ B.card+1 := by
      by_cases hp : (0,0) ∈ A
      · exact (Finset.card_erase_add_one hp).symm.le
      · simp [B,Finset.erase_eq_of_notMem hp]
    dsimp only [n,b]
    exact_mod_cast he
  have hb₂ : n ≤ 2*b := by linarith only [hb₁,hn₂]
  have hbp : 0 ≤ b := by dsimp [b]; positivity
  have hD (t : ℝ) (ht : t ∈ X) (p : XY) (hp : p ∈ B) : circleChartDistance p t ∈ D := by
    refine Finset.mem_image.mpr ⟨(circleChart t,p),Finset.mem_product.mpr ⟨hX t ht,hsub hp⟩,?_⟩
    exact (circleChartDistance_eq p t).symm
  have hN : N ≤ s^200 := by
    have hc : (regularCirclePins B).card ≤ B.card^2 := by
      simpa only [regularCirclePins,Finset.card_product,pow_two] using
        (Finset.card_filter_le (s := B ×ˢ B) (p := fun p => circlePinConstant p.1 p.2 ≠ 0))
    have hNb : N ≤ b^2 := by dsimp [N,b]; exact_mod_cast hc
    calc
      _ ≤ n^2 := hNb.trans (pow_le_pow_left₀ hbp hb _)
      _ = _ := by rw [hn',← pow_mul]
  have hNp : 0 ≤ N := by dsimp [N]; positivity
  have hr : 1 ≤ r := one_le_pow₀ hs₁
  have hrm : r ≤ m := (pow_le_pow_right₀ hs₁ (by decide : (80:ℕ) ≤ 94)).trans hm
  have hreg := circle_regular_energy_at_scale X B hB r hr hrm
  change ((circleRegularMatches X B).card:ℝ) ≤
    3240*N*r + 32*(120:ℝ)^(1/5:ℝ)*m*m*(81*N/r)^(4/5:ℝ) at hreg
  have hfac₁ : (120:ℝ)^(1/5:ℝ) ≤ 3 := by
    calc
      _ ≤ ((3:ℝ)^5)^(1/5:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
  have hfac₂ : (81*N/r)^(4/5:ℝ) ≤ 81*s^96 := by
    have hbase : 81*N/r ≤ (3*s^24)^5 := by
      apply (div_le_iff₀ (by dsimp [r]; positivity)).mpr
      calc
        _ ≤ 81*s^200 := mul_le_mul_of_nonneg_left hN (by norm_num)
        _ ≤ 243*s^200 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by dsimp [r]; ring
    calc
      _ ≤ ((3*s^24)^5)^(4/5:ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = (3*s^24)^4 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
        norm_num [Real.rpow_natCast]
      _ = _ := by ring
  have hlinear : 3240*N*r ≤ 3240*m^2*n := by
    calc
      _ ≤ 3240*s^200*r := by gcongr
      _ = 3240*s^280 := by dsimp [r]; ring
      _ ≤ 3240*s^288 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hs₁ (by decide : (280:ℕ) ≤ 288)) (by norm_num)
      _ = 3240*(s^94)^2*s^100 := by ring
      _ ≤ _ := by rw [hn']; gcongr
  have hmoment : 32*(120:ℝ)^(1/5:ℝ)*m*m*(81*N/r)^(4/5:ℝ) ≤ 7776*m^2*n := by
    calc
      _ ≤ 32*3*m*m*(81*s^96) := by gcongr
      _ = 7776*m^2*s^96 := by ring
      _ ≤ _ := by
        rw [hn']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs₁ (by decide : (96:ℕ) ≤ 100))
          (by positivity)
  have hdeg : ((circleEqualRadiusMatches X B).card:ℝ) ≤ 2*m^2*n := by
    have he : ((circleEqualRadiusMatches X B).card:ℝ) ≤ 2*m^2*b := by
      dsimp [m,b]
      exact_mod_cast circle_equal_radius_energy_bound X B
    exact he.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have htotal : ((circleMatches X B).card:ℝ) ≤ 11018*m^2*n := by
    rw [circle_matches_split,Nat.cast_add]
    nlinarith only [hreg,hlinear,hmoment,hdeg]
  have hlower : (m*b)^2 ≤ (D.card:ℝ)*(circleMatches X B).card := by
    dsimp [m,b]
    exact_mod_cast circle_energy_lower X B D hD
  have hcomp : (m*n)^2 ≤ 4*(m*b)^2 := by
    calc
      _ ≤ (m*(2*b))^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hb₂ hmp.le) _
      _ = _ := by ring
  have hupper := hlower.trans (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ (D.card:ℝ)))
  have hwhole := hcomp.trans (mul_le_mul_of_nonneg_left hupper (by norm_num : 0 ≤ (4:ℝ)))
  by_contra! hfail
  have hstrict := mul_lt_mul_of_pos_right hfail (show 0 < m^2*n by positivity)
  have hnon : 0 ≤ (D.card:ℝ)*(m^2*n) := by positivity
  nlinarith only [hwhole,hstrict,hnon]
end Diameter100.CircleDistances
namespace Diameter100.LineDistances
open Diameter100.CircleDistances
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavy_circle_distance_bound (A X : Finset Plane) (hXA : X ⊆ A)
    (o : ℂ) (r : ℝ) (hr : 0 < r)
    (hcircle : ∀ p ∈ X, ‖planeIso.symm p-o‖ = r)
    (hn : (2:ℝ)^100 ≤ A.card) (hm : (A.card:ℝ)^(19/20:ℝ) ≤ X.card) :
    (A.card:ℝ) ≤ 45000*(lengths A).card := by
  classical
  let v : ℂ := (r:ℂ)
  have hv : v ≠ 0 := by dsimp only [v]; exact_mod_cast hr.ne'
  let F := lineCoordinates o v
  let S := A.image F
  let Y := X.image F
  let Z := Y.erase (-1,0)
  let f (p : XY) : ℝ := p.2/(1+p.1)
  let U := Z.image f
  let s := (A.card:ℝ)^(1/100:ℝ)
  have hs : 2 ≤ s := by
    calc
      _ = (((2:ℝ)^100)^(1/100:ℝ)) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hn (by norm_num)
  have hpow (j : ℕ) : s^j = (A.card:ℝ)^((j:ℝ)/100) := by
    dsimp [s]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hS : S.card = A.card := Finset.card_image_of_injective _ (lineCoordinates_injective o v hv)
  have hY : Y.card = X.card := Finset.card_image_of_injective _ (lineCoordinates_injective o v hv)
  have hYunit (p : XY) (hp : p ∈ Y) : radiusSquared p = 1 := by
    obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp hp
    rw [← hxp]
    let z := (planeIso.symm x-o)/v
    calc
      radiusSquared (F x) = ‖z‖^2 := by
        change z.re^2+z.im^2 = _
        rw [Complex.sq_norm,Complex.normSq_apply]
        ring
      _ = 1 := by
        dsimp only [z,v]
        rw [norm_div,hcircle x hx]
        simp [Complex.norm_real,abs_of_pos hr,hr.ne']
  have hZunit (p : XY) (hp : p ∈ Z) : radiusSquared p = 1 ∧ p ≠ (-1,0) := by
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hp
    exact ⟨hYunit p hy,hne⟩
  have hZcard : X.card ≤ Z.card+1 := by
    rw [← hY]
    by_cases hz : (-1,0) ∈ Y
    · exact (Finset.card_erase_add_one hz).symm.le
    · rw [show Z = Y from Finset.erase_eq_of_notMem hz]
      omega
  have hUcard : U.card = Z.card := Finset.card_image_of_injOn (by
    intro p hp q hq he
    exact (circleChart_of_unit p (hZunit p hp).1 (hZunit p hp).2).symm.trans
      ((congrArg circleChart he).trans (circleChart_of_unit q (hZunit q hq).1 (hZunit q hq).2)))
  have hUline : ∀ t ∈ U, circleChart t ∈ S := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    change circleChart (p.2/(1+p.1)) ∈ S
    rw [circleChart_of_unit p (hZunit p hp).1 (hZunit p hp).2]
    exact Finset.image_subset_image hXA (Finset.mem_erase.mp hp).2
  have hN : (S.card:ℝ) = s^100 := by rw [hS,hpow]; norm_num
  have hM : s^94 ≤ U.card := by
    have hea : s^95 ≤ (X.card:ℝ) := by rw [hpow]; norm_num at hm ⊢; exact hm
    have heb : (X.card:ℝ) ≤ (U.card:ℝ)+1 := by rw [hUcard]; exact_mod_cast hZcard
    have hec : s^94+1 ≤ s^95 := by
      have hs₁ : 1 ≤ s^94 := one_le_pow₀ (by linarith only [hs])
      calc
        _ ≤ 2*s^94 := by linarith only [hs₁]
        _ ≤ s*s^94 := mul_le_mul_of_nonneg_right hs (zero_le_one.trans hs₁)
        _ = _ := (pow_succ' s 94).symm
    linarith only [hea,heb,hec]
  have hD : (squaredDistanceValues S).card ≤ (lengths A).card := by
    refine (Finset.card_le_card (s := squaredDistanceValues S)
      (t := (lengths A).image fun z => z^2/‖v‖^2) ?_).trans Finset.card_image_le
    intro z hz
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨dist x y,
      Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩,
      (lineCoordinates_squaredDistance o v x y).symm⟩
  rw [← hS]
  exact (heavy_unit_circle_chart_distance_bound S U hUline s hs hN hM).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by norm_num))
end Diameter100.LineDistances
namespace Diameter100.Iteration
open Diameter100.AlgebraicGeometry MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ConicCircle (P : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ (o : ℂ) (r : ℝ), 0 < r ∧
    ∀ z : ℂ, eval (complexRealCoordinates z) P = 0 → ‖z-o‖ = r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HeavyNoncircularConicDistanceBound : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (A X : Finset Plane) (P : MvPolynomial (Fin 2) ℝ), N ≤ A.card →
      X ⊆ A → Prime P → P.totalDegree = 2 → ¬ ConicCircle P →
      (∀ x ∈ X, eval (complexRealCoordinates (planeIso.symm x)) P = 0) →
      (A.card:ℝ)^(19/20:ℝ) ≤ X.card → (A.card:ℝ) ≤ C*(lengths A).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavyPrimeQuadraticDistanceBound_of_noncircular
    (h : HeavyNoncircularConicDistanceBound) : HeavyPrimeQuadraticDistanceBound := by
  classical
  obtain ⟨N,C,hC,hbound⟩ := h
  refine ⟨max N (2^100),max C 45000,hC.trans (le_max_left _ _),?_⟩
  intro A X P hN hXA hP hd hz hm
  by_cases hcircle : ConicCircle P
  · obtain ⟨o,r,hr,hcircle⟩ := hcircle
    have hlarge : (2:ℝ)^100 ≤ A.card :=
      by exact_mod_cast (le_max_right N (2^100:ℕ)).trans hN
    exact (LineDistances.heavy_circle_distance_bound A X hXA o r hr
      (fun p hp => hcircle _ (hz p hp)) hlarge hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact (hbound A X P ((le_max_left N _).trans hN) hXA hP hd hcircle hz hm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
end Diameter100.Iteration
namespace Diameter100.Iteration
open Diameter100.AlgebraicGeometry MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noncircular_conic_circle_fiber_le_four (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (o : ℂ) (r : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, eval (complexRealCoordinates z) P = 0 ∧ ‖z-o‖ = r) : S.card ≤ 4 := by
  classical
  by_cases hr : 0 < r
  · by_contra! hc
    let Q := planarQuadraticPolynomial 1 0 1 (-2*o.re) (-2*o.im) (o.re^2+o.im^2-r^2)
    have hQ₂ : Q.totalDegree ≤ 2 := planarQuadraticPolynomial_totalDegree ..
    have hEval (z : ℂ) : eval (complexRealCoordinates z) Q = ‖z-o‖^2-r^2 := by
      dsimp only [Q]
      rw [eval_planarQuadraticPolynomial,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      ring
    let x (z : S) := complexRealCoordinates z.val
    have hx : Function.Injective x := by
      intro z w h
      apply Subtype.ext
      exact Complex.ext
        (by simpa [x,complexRealCoordinates] using congrFun h (0 : Fin 2))
        (by simpa [x,complexRealCoordinates] using congrFun h (1 : Fin 2))
    have hcard : 5 ≤ Fintype.card S := by
      simpa only [Fintype.card_coe] using Nat.succ_le_of_lt hc
    obtain ⟨c,hQ⟩ := conic_proportional_of_five_common_zeros x hx hcard P Q hP hP₂ hQ₂ (by
      intro z
      refine ⟨(hS z z.property).1,?_⟩
      change eval (complexRealCoordinates z.val) Q = 0
      rw [hEval,(hS z z.property).2,sub_self])
    apply hnc
    refine ⟨o,r,hr,fun z hz => ?_⟩
    have h : eval (complexRealCoordinates z) Q = 0 := by rw [hQ,map_mul,hz,mul_zero]
    have hsq := sub_eq_zero.mp ((hEval z).symm.trans h)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
    · exact he
    · linarith only [he,hr,norm_nonneg (z-o)]
  · have hzero (z : ℂ) (hz : z ∈ S) : z = o := by
      have h : ‖z-o‖ = 0 := by
        linarith only [(hS z hz).2,le_of_not_gt hr,norm_nonneg (z-o)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h)
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq =>
      (hzero p hp).trans (hzero q hq).symm
    exact hcard.trans (by decide)
end Diameter100.Iteration
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_quadratic_coefficients_eq {a b c d e f A B C D E F : ℝ}
    (h : ∀ x y : ℝ, a*x^2+b*x*y+c*y^2+d*x+e*y+f =
      A*x^2+B*x*y+C*y^2+D*x+E*y+F) :
    a = A ∧ b = B ∧ c = C ∧ d = D ∧ e = E ∧ f = F := by
  have h₀ := h 0 0
  have h₁ := h 1 0
  have h₂ := h (-1) 0
  have h₃ := h 0 1
  have h₄ := h 0 (-1)
  have h₅ := h 1 1
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨by linarith only [h₀,h₁,h₂],by linarith only [h₀,h₁,h₃,h₅],
    by linarith only [h₀,h₃,h₄],by linarith only [h₁,h₂],by linarith only [h₃,h₄],h₀⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem central_conic_affine_norm_rigidity_full_form
    {p q r t a b c d : ℝ} (hQ : p*r-q^2 ≠ 0)
    (hform₁ : p*a^2+2*q*a*c+r*c^2 = p)
    (hform₂ : p*b^2+2*q*b*d+r*d^2 = r)
    (hform₁₂ : p*a*b+q*(a*d+b*c)+r*c*d = q)
    (hnorm₁ : a^2+c^2-1 = t*p) (hnorm₂ : b^2+d^2-1 = t*r)
    (hnorm₁₂ : a*b+c*d = t*q) : t = 0 := by
  have hdetProduct : (p*r-q^2)*(a*d-b*c)^2 = p*r-q^2 := by
    linear_combination (p*b^2+2*q*b*d+r*d^2)*hform₁+p*hform₂-
      (p*a*b+q*(a*d+b*c)+r*c*d+q)*hform₁₂
  have hdet : (a*d-b*c)^2 = 1 := by
    have h : (p*r-q^2)*((a*d-b*c)^2-1) = 0 := by linear_combination hdetProduct
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hQ)
  have htrace : p*(b^2+d^2)+r*(a^2+c^2)-2*q*(a*b+c*d) = p+r := by
    linear_combination (p+r)*hdet-(b^2+d^2)*hform₁-(a^2+c^2)*hform₂+
      2*(a*b+c*d)*hform₁₂
  have h : t*(2*(p*r-q^2)) = 0 := by
    linear_combination htrace-p*hnorm₂-r*hnorm₁+2*q*hnorm₁₂
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (by norm_num) hQ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def planarSymmetricForm (p q r x y : ℝ) : ℝ := p*x^2+2*q*x*y+r*y^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_quadratic_translate_to_center (p q r d e f : ℝ) (h : p*r-q^2 ≠ 0) :
    ∃ u v l : ℝ, ∀ x y : ℝ,
      planarSymmetricForm p q r (x+u) (y+v)+d*(x+u)+e*(y+v)+f =
        planarSymmetricForm p q r x y-l := by
  let D := 2*(p*r-q^2)
  let u := (q*e-r*d)/D
  let v := (q*d-p*e)/D
  have hD : D ≠ 0 := mul_ne_zero (by norm_num) h
  have h₁ : 2*(p*u+q*v)+d = 0 := by
    dsimp only [u,v]
    field_simp [hD]
    dsimp [D]
    ring
  have h₂ : 2*(q*u+r*v)+e = 0 := by
    dsimp only [u,v]
    field_simp [hD]
    dsimp [D]
    ring
  refine ⟨u,v,-(planarSymmetricForm p q r u v+d*u+e*v+f),?_⟩
  intro x y
  unfold planarSymmetricForm
  linear_combination x*h₁+y*h₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem central_conic_affine_level_rigidity
    {p q r l a b c d u v μ t x₀ y₀ x₁ y₁ : ℝ}
    (hQ : p*r-q^2 ≠ 0) (hl : l ≠ 0) (hM : a*d-b*c ≠ 0)
    (hlevel : ∀ x y : ℝ,
      planarSymmetricForm p q r (a*x+b*y+u) (c*x+d*y+v)-l =
        μ*(planarSymmetricForm p q r x y-l))
    (hdistance : ∀ x y : ℝ,
      (a*x+b*y+u-x₁)^2+(c*x+d*y+v-y₁)^2-((x-x₀)^2+(y-y₀)^2) =
        t*(planarSymmetricForm p q r x y-l)) :
    u = 0 ∧ v = 0 ∧ μ = 1 ∧ t = 0 := by
  obtain ⟨h₁,h₁₂,h₂,hu,hv,hconst⟩ := planar_quadratic_coefficients_eq
    (a := p*a^2+2*q*a*c+r*c^2)
    (b := 2*(p*a*b+q*(a*d+b*c)+r*c*d))
    (c := p*b^2+2*q*b*d+r*d^2)
    (d := 2*(a*(p*u+q*v)+c*(q*u+r*v)))
    (e := 2*(b*(p*u+q*v)+d*(q*u+r*v)))
    (f := planarSymmetricForm p q r u v-l)
    (A := μ*p) (B := 2*μ*q) (C := μ*r) (D := 0) (E := 0) (F := -μ*l)
    (fun x y => by
      have h := hlevel x y
      unfold planarSymmetricForm at h ⊢
      linear_combination h)
  have hQu : p*u+q*v = 0 := by
    have h : (a*d-b*c)*(p*u+q*v) = 0 := by
      linear_combination (d/2)*hu-(c/2)*hv
    exact (mul_eq_zero.mp h).resolve_left hM
  have hQv : q*u+r*v = 0 := by
    have h : (a*d-b*c)*(q*u+r*v) = 0 := by
      linear_combination (a/2)*hv-(b/2)*hu
    exact (mul_eq_zero.mp h).resolve_left hM
  have hu₀ : u = 0 := by
    have h : (p*r-q^2)*u = 0 := by linear_combination r*hQu-q*hQv
    exact (mul_eq_zero.mp h).resolve_left hQ
  have hv₀ : v = 0 := by
    have h : (p*r-q^2)*v = 0 := by linear_combination p*hQv-q*hQu
    exact (mul_eq_zero.mp h).resolve_left hQ
  have hμ : μ = 1 := by
    rw [hu₀,hv₀,show planarSymmetricForm p q r 0 0 = 0 by simp [planarSymmetricForm]] at hconst
    have h : (μ-1)*l = 0 := by linear_combination hconst
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hl)
  obtain ⟨hn₁,hn₁₂,hn₂,_,_,_⟩ := planar_quadratic_coefficients_eq
    (a := a^2+c^2-1) (b := 2*(a*b+c*d)) (c := b^2+d^2-1)
    (d := 2*(a*(u-x₁)+c*(v-y₁)+x₀)) (e := 2*(b*(u-x₁)+d*(v-y₁)+y₀))
    (f := (u-x₁)^2+(v-y₁)^2-x₀^2-y₀^2)
    (A := t*p) (B := 2*t*q) (C := t*r) (D := 0) (E := 0) (F := -t*l)
    (fun x y => by
      have h := hdistance x y
      unfold planarSymmetricForm at h
      linear_combination h)
  refine ⟨hu₀,hv₀,hμ,central_conic_affine_norm_rigidity_full_form hQ ?_ ?_ ?_ hn₁ hn₂ ?_⟩
  · simpa only [hμ,one_mul] using h₁
  · simpa only [hμ,one_mul] using h₂
  · rw [hμ] at h₁₂
    linarith only [h₁₂]
  · linarith only [hn₁₂]
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_polynomials_proportional_of_derivative_zero (P Q : Polynomial ℝ)
    (hQ : Q ≠ 0) (hH : P.derivative*Q-P*Q.derivative = 0) :
    ∃ k : ℝ, P = Polynomial.C k*Q := by
  classical
  let R := Q.roots.toFinset
  obtain ⟨c,hc⟩ := (R.finite_toSet.bddAbove : BddAbove (R : Set ℝ))
  have hden (x : ℝ) (hx : x ∈ Set.Ioi c) : Q.eval x ≠ 0 := by
    intro he
    have hmem : x ∈ R :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr he)
    exact (Set.mem_Ioi.mp hx).not_ge (hc hmem)
  let f := fun x : ℝ => P.eval x/Q.eval x
  have hder (x : ℝ) (hx : x ∈ Set.Ioi c) : HasDerivAt f 0 x := by
    have he : P.derivative.eval x*Q.eval x-P.eval x*Q.derivative.eval x = 0 := by
      simpa only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_zero] using
        congrArg (Polynomial.eval x) hH
    simpa only [he,zero_div] using (P.hasDerivAt x).fun_div (Q.hasDerivAt x) (hden x hx)
  obtain ⟨k,hk⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hder x hx).deriv)
  refine ⟨k,sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite c).mono ?_))⟩
  intro x hx
  change (P-Polynomial.C k*Q).eval x = 0
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]
  exact sub_eq_zero.mpr ((div_eq_iff (hden x hx)).mp (hk x hx))
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_planarQuadraticPolynomial (P : MvPolynomial (Fin 2) ℝ)
    (hP : P.totalDegree ≤ 2) :
    ∃ a b c d e f : ℝ, P = planarQuadraticPolynomial a b c d e f := by
  classical
  let μ (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have hμ₁ (i j : ℕ) : μ i j 0 = i := by simp [μ]
  have hμ₂ (i j : ℕ) : μ i j 1 = j := by simp [μ]
  let a := P.coeff (μ 2 0)
  let b := P.coeff (μ 1 1)
  let c := P.coeff (μ 0 2)
  let d := P.coeff (μ 1 0)
  let e := P.coeff (μ 0 1)
  let f := P.coeff (μ 0 0)
  refine ⟨a,b,c,d,e,f,?_⟩
  have hform : planarQuadraticPolynomial a b c d e f =
      monomial (μ 2 0) a+monomial (μ 1 1) b+monomial (μ 0 2) c+
        monomial (μ 1 0) d+monomial (μ 0 1) e+monomial (μ 0 0) f := by
    have h20 : Finsupp.single (0:Fin 2) (1:ℕ)+Finsupp.single 0 1 = μ 2 0 := by
      ext k
      fin_cases k <;> simp [μ]
    have h02 : Finsupp.single (1:Fin 2) (1:ℕ)+Finsupp.single 1 1 = μ 0 2 := by
      ext k
      fin_cases k <;> simp [μ]
    have h10 : Finsupp.single (0:Fin 2) (1:ℕ) = μ 1 0 := by simp [μ]
    have h01 : Finsupp.single (1:Fin 2) (1:ℕ) = μ 0 1 := by simp [μ]
    have h00 : (0 : Fin 2 →₀ ℕ) = μ 0 0 := by simp [μ]
    conv_lhs =>
      simp only [planarQuadraticPolynomial,pow_two,X,C_mul_monomial,monomial_mul_monomial,
        mul_one,C_apply]
    rw [h20,h02,zero_add,zero_add,zero_add,zero_add,zero_add]
    rw [show Finsupp.single (0:Fin 2) (1:ℕ)+Finsupp.single 1 1 = μ 1 1 from rfl]
    rw [h10,h01,h00]
  rw [hform]
  ext m
  have hindex (i j : ℕ) : μ i j = m ↔ i = m 0 ∧ j = m 1 := by
    constructor
    · intro h
      exact ⟨(hμ₁ i j).symm.trans (DFunLike.congr_fun h 0),
        (hμ₂ i j).symm.trans (DFunLike.congr_fun h 1)⟩
    · rintro ⟨h₁,h₂⟩
      ext k
      fin_cases k
      · exact (hμ₁ i j).trans h₁
      · exact (hμ₂ i j).trans h₂
  have hadd (u v : MvPolynomial (Fin 2) ℝ) : (u+v).coeff m = u.coeff m+v.coeff m := by simp
  simp only [hadd,coeff_monomial,hindex]
  by_cases hm : m 0 + m 1 ≤ 2
  · have h : (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨
        (m 0 = 0 ∧ m 1 = 2) ∨ (m 0 = 1 ∧ m 1 = 0) ∨
        (m 0 = 0 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 0) := by omega
    rcases h with h | h | h | h | h | h
    · simpa [h.1,h.2,a] using congrArg P.coeff ((hindex 2 0).mpr ⟨h.1.symm,h.2.symm⟩).symm
    · simpa [h.1,h.2,b] using congrArg P.coeff ((hindex 1 1).mpr ⟨h.1.symm,h.2.symm⟩).symm
    · simpa [h.1,h.2,c] using congrArg P.coeff ((hindex 0 2).mpr ⟨h.1.symm,h.2.symm⟩).symm
    · simpa [h.1,h.2,d] using congrArg P.coeff ((hindex 1 0).mpr ⟨h.1.symm,h.2.symm⟩).symm
    · simpa [h.1,h.2,e] using congrArg P.coeff ((hindex 0 1).mpr ⟨h.1.symm,h.2.symm⟩).symm
    · simpa [h.1,h.2,f] using congrArg P.coeff ((hindex 0 0).mpr ⟨h.1.symm,h.2.symm⟩).symm
  · have hcoeff : P.coeff m = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change P.totalDegree < m.sum (fun _ e => e)
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
      omega
    have ha : ¬ (2 = m 0 ∧ 0 = m 1) := by omega
    have hb : ¬ (1 = m 0 ∧ 1 = m 1) := by omega
    have hc : ¬ (0 = m 0 ∧ 2 = m 1) := by omega
    have hd : ¬ (1 = m 0 ∧ 0 = m 1) := by omega
    have he : ¬ (0 = m 0 ∧ 1 = m 1) := by omega
    have hf : ¬ (0 = m 0 ∧ 0 = m 1) := by omega
    simp [hcoeff,ha,hb,hc,hd,he,hf]
end Diameter100.AlgebraicGeometry

