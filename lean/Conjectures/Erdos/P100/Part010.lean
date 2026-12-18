import Conjectures.Erdos.P100.Part009

namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def incidentClassWeight {α : Type*} [DecidableEq α]
    (E : ℕ → Circle → Finset Link) (classify : Link → α)
    (x : Label) (i : ℕ) (c : α) : ℝ :=
  weight (fun z => (E i z).filter fun e => (e.1 = x ∨ e.2 = x) ∧ classify e = c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prune_frozen {α : Type*} [DecidableEq α] [Inhabited α]
    (X : Finset Label) (C : Finset α) (classify : Link → α)
    (n : ℕ) (E : ℕ → Circle → Finset Link) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ i z, E i z ⊆ X ×ˢ X)
    (hclass : ∀ i z, ∀ e ∈ E i z, classify e ∈ C) :
    ∃ F : ℕ → Circle → Finset Link, (∀ i z, F i z ⊆ E i z) ∧
      (∀ i z, ∀ e ∈ F i z, ∀ x, e.1 = x ∨ e.2 = x →
        3*δ ≤ total C (cumulative (incidentClassWeight E classify x)) (i+1) ∧
        ∀ c, Coherent C (cumulative (incidentClassWeight E classify x)) δ (i+1) c → classify e = c) ∧
      familyWeight (Finset.range n) E ≤ familyWeight (Finset.range n) F+4*δ*X.card := by
  classical
  let Q := X ×ˢ X
  let T := Finset.range n
  let W := fun x i c z => (E i z).filter fun e => (e.1 = x ∨ e.2 = x) ∧ classify e = c
  let a := fun x i c => weight (W x i c)
  let w := fun x => cumulative (a x)
  let I := fun x => T.filter fun i => total C (w x) (i+1) < 3*δ
  let J := fun x => T.filter fun i => ∃ c, Coherent C (w x) δ (i+1) c
  let pick := fun x i =>
    if h : ∃ c, Coherent C (w x) δ (i+1) c then h.choose else default
  let good := fun x i e => 3*δ ≤ total C (w x) (i+1) ∧
    ∀ c, Coherent C (w x) δ (i+1) c → classify e = c
  let F := fun i z => (E i z).filter fun e => good e.1 i e ∧ good e.2 i e
  let Bad := fun x i z => (E i z).filter fun e => (e.1 = x ∨ e.2 = x) ∧ ¬good x i e
  have hW (x : Label) (i : ℕ) (c : α) (z : Circle) : W x i c z ⊆ Q :=
    (Finset.filter_subset ..).trans (hE i z)
  have hBad (x : Label) (i : ℕ) (z : Circle) : Bad x i z ⊆ Q :=
    (Finset.filter_subset ..).trans (hE i z)
  have hna (x : Label) (i : ℕ) (c : α) : 0 ≤ a x i c := by
    change 0 ≤ angleMean.val (fun z => ((W x i c z).card:ℝ))
    rw [← angleMean.const 0]
    exact angleMean.mono (Bnd.const 0) (Bnd.count (hW x i c)) (fun _ => Nat.cast_nonneg _)
  have hF (i : ℕ) (z : Circle) : F i z ⊆ E i z := Finset.filter_subset ..
  have hI (x : Label) {i : ℕ} (hi : i ∈ I x) : total C (w x) (i+1) < 3*δ :=
    (Finset.mem_filter.mp hi).2
  have hJ (x : Label) {i : ℕ} (hi : i ∈ J x) : Coherent C (w x) δ (i+1) (pick x i) := by
    have h := (Finset.mem_filter.mp hi).2
    simpa only [pick,dite_eq_left h] using h.choose_spec
  have hpoint (x : Label) (i : ℕ) (hi : i ∈ T) :
      weight (Bad x i) ≤ (if i ∈ I x then total C (a x) i else 0) +
        (if i ∈ J x then outside C (a x) i (pick x i) else 0) := by
    by_cases hin : i ∈ I x
    · rw [ite_eq_left hin]
      have h₁ := MotionIncidence.weight_cover C Q (Bad x i) (W x i) (hBad x i)
        (fun c _ z => hW x i c z) (by
          intro z e he
          obtain ⟨he,he',_⟩ := Finset.mem_filter.mp he
          exact ⟨classify e,hclass i z e he,Finset.mem_filter.mpr ⟨he,he',rfl⟩⟩)
      apply h₁.trans
      apply le_add_of_nonneg_right
      split_ifs
      · exact Finset.sum_nonneg (fun c _ => hna x i c)
      exact le_rfl
    have hact : 3*δ ≤ total C (w x) (i+1) := le_of_not_gt (fun h => hin (Finset.mem_filter.mpr ⟨hi,h⟩))
    by_cases hjn : i ∈ J x
    · rw [ite_eq_right hin,ite_eq_left hjn,zero_add]
      exact MotionIncidence.weight_cover (C.erase (pick x i)) Q (Bad x i) (W x i) (hBad x i)
        (fun c _ z => hW x i c z) (by
          intro z e he
          obtain ⟨he,he',hn⟩ := Finset.mem_filter.mp he
          have hne : classify e ≠ pick x i := by
            intro heq
            apply hn
            refine ⟨hact,fun c hc => heq.trans ?_⟩
            exact coherent_class hδ (fun c _ => cumulative_mono (a x) c (fun t => hna x t c))
              (fun t c _ => Finset.sum_nonneg (fun j _ => hna x j c)) (hJ x hjn) hc
          exact ⟨classify e,Finset.mem_erase.mpr ⟨hne,hclass i z e he⟩,Finset.mem_filter.mpr ⟨he,he',rfl⟩⟩)
    have hem (z : Circle) : Bad x i z = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨_,_,hn⟩ := Finset.mem_filter.mp he
      exact hn ⟨hact,fun c hc => (hjn (Finset.mem_filter.mpr ⟨hi,c,hc⟩)).elim⟩
    simp only [ite_eq_right hin,ite_eq_right hjn,zero_add,weight,hem,Finset.card_empty,Nat.cast_zero]
    exact (angleMean.const 0).le
  have hcharge (x : Label) : (∑ i ∈ T, weight (Bad x i)) ≤ 4*δ := by
    apply (Finset.sum_le_sum (fun i hi => hpoint x i hi)).trans
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
    have hIt : T.filter (· ∈ I x) = I x :=
      (Finset.filter_mem_eq_inter ..).trans (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
    have hJt : T.filter (· ∈ J x) = J x :=
      (Finset.filter_mem_eq_inter ..).trans (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
    rw [hIt,hJt]
    exact deletion_budget C (a x) hδ (fun i c _ => hna x i c) (I x) (J x) (pick x) (fun _ => hI x) (fun _ => hJ x)
  let Lost := fun z => T.biUnion (fun i => E i z \ F i z)
  let LostAt := fun x z => T.biUnion (fun i => Bad x i z)
  have hL (z : Circle) : Lost z ⊆ Q := by
    intro e he
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    exact hE i z (Finset.mem_sdiff.mp he).1
  have hA (x : Label) (z : Circle) : LostAt x z ⊆ Q := by
    intro e he
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    exact hBad x i z he
  have hcost : weight Lost ≤ 4*δ*X.card := by
    have hcov := MotionIncidence.weight_cover X Q Lost LostAt hL (fun x _ z => hA x z) (by
      intro z e he
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨he,hnot⟩ := Finset.mem_sdiff.mp he
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hE i z he)
      by_cases hg : good e.1 i e
      · have hn : ¬good e.2 i e := fun hh => hnot (Finset.mem_filter.mpr ⟨he,hg,hh⟩)
        exact ⟨e.2,h₂,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨he,Or.inr rfl,hn⟩⟩⟩
      exact ⟨e.1,h₁,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨he,Or.inl rfl,hg⟩⟩⟩)
    apply hcov.trans
    have hh (x : Label) : weight (LostAt x) ≤ 4*δ :=
      (MotionIncidence.weight_cover T Q (LostAt x) (Bad x) (hA x)
        (fun i _ z => hBad x i z) (fun _ _ he => Finset.mem_biUnion.mp he)).trans (hcharge x)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (X.card:ℝ)] using
      (Finset.sum_le_sum (fun x (_ : x ∈ X) => hh x))
  refine ⟨F,hF,?_,?_⟩
  · intro i z e he x hx
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp he
    rcases hx with rfl|rfl
    · exact h₁
    exact h₂
  let Full := fun z => T.biUnion (fun i => E i z)
  let Keep := fun z => T.biUnion (fun i => F i z)
  have hfull (z : Circle) : Full z ⊆ Q := by
    intro e he
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    exact hE i z he
  have hkeep (z : Circle) : Keep z ⊆ Q := by
    intro e he
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    exact hE i z (hF i z he)
  have hpoint' (z : Circle) : ((Full z).card:ℝ) ≤ (Keep z).card+(Lost z).card := by
    have hsub : Full z ⊆ Keep z ∪ Lost z := by
      intro e he
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      by_cases hk : e ∈ F i z
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,hk⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨he,hk⟩⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  have hw := angleMean.mono (Bnd.count hfull) ((Bnd.count hkeep).add (Bnd.count hL)) hpoint'
  rw [angleMean.add (Bnd.count hkeep) (Bnd.count hL)] at hw
  exact hw.trans (add_le_add le_rfl hcost)
end Diameter100.Propagation
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridLevelFamily (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (N i : ℕ) (z : Circle) : Finset Link :=
  (J.filter fun t => N-t.1=i).biUnion fun t => F t z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLevelFamily_cap (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (N : ℕ) (X : Finset Label) (hF : ∀ t ∈ J, ∀ z, F t z ⊆ X ×ˢ X)
    (i : ℕ) (z : Circle) : gridLevelFamily J F N i z ⊆ X ×ˢ X := by
  intro e he
  obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
  exact hF t (Finset.mem_filter.mp ht).1 z he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLevelFamily_pullback (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (N : ℕ) (P : ℕ → Circle → Finset Link) (hP : ∀ i z, P i z ⊆ gridLevelFamily J F N i z)
    (z : Circle) :
    (Finset.range (N+1)).biUnion (fun i => P i z) =
      J.biUnion (fun t => F t z ∩ P (N-t.1) z) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨t,ht,ht'⟩ := Finset.mem_biUnion.mp (hP i z he)
    obtain ⟨ht,heq⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_inter.mpr ⟨ht',heq ▸ he⟩⟩
  intro he
  obtain ⟨t,_,he⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨N-t.1,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..)),
    (Finset.mem_inter.mp he).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLevelFamily_weight (J : Finset GridTag) (F : GridTag → Circle → Finset Link) (N : ℕ) :
    familyWeight (Finset.range (N+1)) (gridLevelFamily J F N) = familyWeight J F := by
  classical
  unfold familyWeight
  apply congrArg weight
  funext z
  rw [gridLevelFamily_pullback J F N (gridLevelFamily J F N) (fun i z => Finset.Subset.refl _) z]
  apply Finset.biUnion_congr rfl
  intro t ht
  exact Finset.inter_eq_left.mpr (fun e he =>
    Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩,he⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_prune_frozen {α : Type*} [DecidableEq α] [Inhabited α]
    (X : Finset Label) (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ X ×ˢ X)
    (N : ℕ) (classify : Link → α) {δ : ℝ} (hδ : 0 ≤ δ) :
    let C := (X ×ˢ X).image classify
    let w := fun x => Propagation.cumulative (Propagation.incidentClassWeight (gridLevelFamily J F N) classify x)
    ∃ G : GridTag → Circle → Finset Link, (∀ t z, G t z ⊆ F t z) ∧
      (∀ t ∈ J, ∀ z, ∀ e ∈ G t z, ∀ x, e.1 = x ∨ e.2 = x →
        3*δ ≤ Propagation.total C (w x) (N-t.1+1) ∧
        ∀ c, Propagation.Coherent C (w x) δ (N-t.1+1) c → classify e = c) ∧
      familyWeight J F ≤ familyWeight J G+4*δ*X.card := by
  classical
  let E := gridLevelFamily J F N
  have hcap := gridLevelFamily_cap J F N X hF
  obtain ⟨P,hP,hkeep,hcost⟩ := Propagation.prune_frozen X ((X ×ˢ X).image classify)
    classify (N+1) E hδ hcap (fun i z e he => Finset.mem_image_of_mem _ (hcap i z he))
  let G := fun t z => F t z ∩ P (N-t.1) z
  refine ⟨G,fun _ _ => Finset.inter_subset_left,?_,?_⟩
  · exact fun t _ z e he => hkeep (N-t.1) z e (Finset.mem_inter.mp he).2
  rw [gridLevelFamily_weight J F N] at hcost
  have he : familyWeight (Finset.range (N+1)) P = familyWeight J G := by
    unfold familyWeight
    exact congrArg weight (funext (gridLevelFamily_pullback J F N P hP))
  rwa [he] at hcost
end Diameter100.Iteration
namespace Diameter100.Propagation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def reflectionClass (e : Link) : Circle := (improper e.1 e.2)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_class_eq {u v : Circle} : u^2 = v^2 ↔
    u = v ∨ (u:ℂ) = -(v:ℂ) := by
  constructor
  · intro h
    have h' := congrArg (fun z : Circle => (z:ℂ)) h
    change (u:ℂ)^2 = (v:ℂ)^2 at h'
    have hprod : ((u:ℂ)-(v:ℂ))*((u:ℂ)+(v:ℂ))=0 := by linear_combination h'
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (Subtype.ext (sub_eq_zero.mp h))
    exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rintro (rfl|h)
  · rfl
  apply Subtype.ext
  change (u:ℂ)^2 = (v:ℂ)^2
  rw [h]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reflectionClass_at {e : Link} {x : Label} (hm : Match e.1 e.2) (hx : Touch e x) :
    reflectionClass e = (reflection x e).1^2 := by
  obtain ⟨ha,hb⟩ := hm.carried_by true
  have hsym : motion true e.1 e.2 = motion true e.2 e.1 :=
    (hb.motion ha (fun he => hm.1 (congrArg Prod.fst he.symm))).symm
  change (motion true e.1 e.2).1^2 = (motion true (other e x) x).1^2
  rcases other_spec hx with h|h
  · rw [hsym]
    have hx₁ : e.1 = x := congrArg Prod.fst h
    have hx₂ : e.2 = other e x := congrArg Prod.snd h
    exact congrArg₂ (fun a b : Label => (motion true a b).1^2) hx₂ hx₁
  have hx₁ : e.1 = other e x := congrArg Prod.fst h
  have hx₂ : e.2 = x := congrArg Prod.snd h
  exact congrArg₂ (fun a b : Label => (motion true a b).1^2) hx₁ hx₂
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic Directions Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angularCost_ancestor (A : Finset Plane) (g : Shift) (x : Plane)
    (J : Finset ℕ) (k : ℕ) (hk : ∀ i ∈ J, i ≤ k) (B : ℝ) :
    angularCost (cell A g k (address g k x)) g x J B = angularCost A g x J B := by
  unfold angularCost
  apply congrArg angleMean.val
  funext ψ
  congr 1
  unfold arcCount
  apply Finset.sum_congr rfl
  intro i hi
  unfold annularRow
  rw [cell_within_ancestor A g (hk i hi) x]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angularCost_of_good_levels (A : Finset Plane) (g : Shift) (x : Plane)
    (J : Finset ℕ) (w : ℕ) (l u B : ℝ) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hgood : ∀ i ∈ J, depthStride w < i ∧
      l*(2:ℝ)^i ≤ (cell A g i (address g i x)).card ∧
      ((cell A g i (address g i x)).card:ℝ) ≤ u*(2:ℝ)^i ∧
      LocalList.AngularGood (cell A g i (address g i x)) g w (i-depthStride w) l u B x) :
    angularCost A g x J B ≤ 6000000*u*(1+Real.log w)^2 := by
  by_cases hne : J.Nonempty
  · let k := J.max' hne
    have hk := hgood k (Finset.max'_mem J hne)
    have hle (i : ℕ) (hi : i ∈ J) : i ≤ k := Finset.le_max' J i hi
    rw [← angularCost_ancestor A g x J k hle B]
    apply hk.2.2.2 J
    intro i hi
    obtain ⟨hi',hl,hu',_⟩ := hgood i hi
    rw [cell_within_ancestor A g (hle i hi) x]
    exact ⟨hi',by have := hle i hi; omega,hl,hu'⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp hne]
  simp only [angularCost,arcCount,Finset.sum_empty,min_eq_right hB,angleMean.const]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def liftCharge (F : ℕ → Circle → Finset Link) (T : ℕ → Finset Label)
    (β : Label → Circle) (r : Label) (i : ℕ) (z : Circle) : Finset Link :=
  (incident (F i z) r).filter fun e => r ∈ T i ∧ (reflection r e).1 = β r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_liftCharge {F : ℕ → Circle → Finset Link} {T : ℕ → Finset Label}
    {β : Label → Circle} {r : Label} {i : ℕ} {z : Circle} {e : Link} :
    e ∈ liftCharge F T β r i z ↔
      e ∈ F i z ∧ Touch e r ∧ r ∈ T i ∧ (reflection r e).1 = β r := by
  classical
  simp only [liftCharge,Finset.mem_filter,mem_incident,and_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_liftCharge_eq_zero {F : ℕ → Circle → Finset Link} {T : ℕ → Finset Label}
    {β : Label → Circle} {r : Label} {i : ℕ} (h : r ∉ T i) :
    weight (liftCharge F T β r i) = 0 := by
  classical
  simp [liftCharge,h,weight,angleMean.const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_charge_all (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) {H B K : ℝ} (hH : 0 ≤ H) (hHB : H ≤ B)
    (hE : ∀ z, Network (A ×ˢ A) z H (E z))
    (I : Finset ℕ) (F : ℕ → Circle → Finset Link) (T : ℕ → Finset Label)
    (β : Label → Circle) (side : Bool) (g : Shift)
    (hsub : ∀ i ∈ I, ∀ z, F i z ⊆ E z)
    (hdis : ∀ z, (I : Set ℕ).PairwiseDisjoint fun i => F i z)
    (hrow : ∀ i ∈ I, ∀ z, ∀ e ∈ F i z, ∀ r, Touch e r →
      coordinate side (other e r) ∈ annularRow A g (coordinate side r) i)
    (hcost : ∀ x L, L ⊆ I → (∀ i ∈ L, ∃ r ∈ T i, coordinate side r = x) →
      angularCost A g x L B ≤ K) :
    (∑ r ∈ A ×ˢ A, ∑ i ∈ I, weight (liftCharge F T β r i)) ≤ (A.card:ℝ)^2*K := by
  classical
  have hl (r : Label) : (∑ i ∈ I, weight (liftCharge F T β r i)) ≤ K := by
    let L := I.filter fun i => r ∈ T i
    have he : ∑ i ∈ I, weight (liftCharge F T β r i) =
        ∑ i ∈ L, weight (liftCharge F T β r i) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro i hi hn
      exact weight_liftCharge_eq_zero (fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩))
    rw [he]
    refine (pivot_charge A A hs side (β r) r g L E (liftCharge F T β r) hH hHB hE ?_ ?_).trans ?_
    · intro i hi z e he
      obtain ⟨he,ht,_,hβ⟩ := mem_liftCharge.mp he
      have hi' := (Finset.mem_filter.mp hi).1
      exact ⟨hsub i hi' z he,ht,hβ,hrow i hi' z e he r ht⟩
    · intro z i hi j hj hne
      exact (hdis z ((Finset.mem_filter.mp hi).1) ((Finset.mem_filter.mp hj).1) hne).mono
        (fun _ he => (mem_liftCharge.mp he).1) (fun _ he => (mem_liftCharge.mp he).1)
    exact hcost (coordinate side r) L (Finset.filter_subset ..) (by
      intro i hi
      exact ⟨r,(Finset.mem_filter.mp hi).2,rfl⟩)
  calc
    _ ≤ ∑ _r ∈ A ×ˢ A, K := Finset.sum_le_sum (fun r _ => hl r)
    _ = _ := by simp [Finset.card_product,Nat.cast_mul,pow_two]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_fiber_card (A : Finset Plane) (side : Bool) (x : Plane) :
    (((A ×ˢ A).filter fun r => coordinate side r = x).card:ℝ) ≤ A.card := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (coordinate (!side))
  · intro r hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
    cases side
    · exact h₁
    exact h₂
  intro r hr s hsr eq
  obtain ⟨_,hr⟩ := Finset.mem_filter.mp hr
  obtain ⟨_,hsr⟩ := Finset.mem_filter.mp hsr
  cases side
  · exact Prod.ext eq (hr.trans hsr.symm)
  exact Prod.ext (hr.trans hsr.symm) eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_charge_assigned (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) {H B K c : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hc : 0 ≤ c) (hHB : H ≤ c*B)
    (hE : ∀ z, Network (A ×ˢ A) z H (E z))
    (I : Finset ℕ) (F : ℕ → Circle → Finset Link) (T : ℕ → Finset Label)
    (β : Label → Circle) (side : Bool) (g : Shift)
    (hsub : ∀ i ∈ I, ∀ z, F i z ⊆ E z)
    (hdis : ∀ z, (I : Set ℕ).PairwiseDisjoint fun i => F i z)
    (hrow : ∀ i ∈ I, ∀ z, ∀ e ∈ F i z, ∀ r, Touch e r →
      coordinate side (other e r) ∈ annularRow A g (coordinate side r) i)
    (hocc : ∀ i ∈ I, ∀ x, (((T i).filter fun r => coordinate side r = x).card:ℝ) ≤ c*A.card)
    (hcost : ∀ x L, L ⊆ I → (∀ i ∈ L, ∃ r ∈ T i, coordinate side r = x) →
      angularCost A g x L B ≤ K) :
    (∑ r ∈ A ×ˢ A, ∑ i ∈ I, weight (liftCharge F T β r i)) ≤ c*(A.card:ℝ)^2*K := by
  classical
  let Y := fun x => (A ×ˢ A).filter (fun r => coordinate side r = x)
  let S := fun x i => (T i).filter (fun r => coordinate side r = x)
  let m := c*(A.card:ℝ)
  have hm : 0 ≤ m := by positivity
  have hl (x : Plane) :
      (∑ r ∈ Y x, ∑ i ∈ I, weight (liftCharge F T β r i)) ≤ m*K := by
    let L := I.filter (fun i => (S x i).Nonempty)
    have hY (r : Label) (hr : r ∈ Y x) : coordinate side r = x := (Finset.mem_filter.mp hr).2
    have he (r : Label) (hr : r ∈ Y x) : ∑ i ∈ I, weight (liftCharge F T β r i) =
        ∑ i ∈ L, weight (liftCharge F T β r i) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro i hi hn
      exact weight_liftCharge_eq_zero (fun hr' =>
        hn (Finset.mem_filter.mpr ⟨hi,r,Finset.mem_filter.mpr ⟨hr',hY r hr⟩⟩))
    have hcap : ((Y x).card:ℝ)*H ≤ m*B := by
      calc
        _ ≤ (A.card:ℝ)*H := mul_le_mul_of_nonneg_right (coordinate_fiber_card A side x) hH
        _ ≤ (A.card:ℝ)*(c*B) := mul_le_mul_of_nonneg_left hHB (Nat.cast_nonneg _)
        _ = _ := by dsimp [m]; ring
    have he' : (∑ r ∈ Y x, ∑ i ∈ I, weight (liftCharge F T β r i)) =
        ∑ r ∈ Y x, ∑ i ∈ L, weight (liftCharge F T β r i) := Finset.sum_congr rfl he
    rw [he']
    refine (partner_charge (Y x) L (S x) A A hs side β id x hY g E
      (liftCharge F T β) hH hB hm hcap hE ?_ ?_ ?_).trans ?_
    · intro i hi
      exact hocc i (Finset.mem_filter.mp hi).1 x
    · intro r hr i hi z e he
      obtain ⟨he,ht,hr',hβ⟩ := mem_liftCharge.mp he
      have hi' := (Finset.mem_filter.mp hi).1
      exact ⟨hsub i hi' z he,ht,hβ,Finset.mem_filter.mpr ⟨hr',hY r hr⟩,
        (hY r hr) ▸ hrow i hi' z e he r ht⟩
    · intro r _ z i hi j hj hne
      exact (hdis z ((Finset.mem_filter.mp hi).1) ((Finset.mem_filter.mp hj).1) hne).mono
        (fun _ he => (mem_liftCharge.mp he).1) (fun _ he => (mem_liftCharge.mp he).1)
    apply mul_le_mul_of_nonneg_left _ hm
    exact hcost x L (Finset.filter_subset ..) (by
      intro i hi
      obtain ⟨r,hr⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨r,Finset.mem_filter.mp hr⟩)
  have hmaps (r : Label) (hr : r ∈ A ×ˢ A) : coordinate side r ∈ A := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hr
    cases side
    · exact h₂
    exact h₁
  calc
    _ = ∑ x ∈ A, ∑ r ∈ Y x, ∑ i ∈ I, weight (liftCharge F T β r i) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _x ∈ A, m*K := Finset.sum_le_sum (fun x _ => hl x)
    _ = _ := by simp [m]; ring
end Diameter100.Propagation
namespace Diameter100.Iteration
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem familyWeight_remove {ι : Type*} (I : Finset ι) (Q : Finset Link)
    (F G : ι → Circle → Finset Link)
    (hF : ∀ i ∈ I, ∀ z, F i z ⊆ Q) (hG : ∀ i ∈ I, ∀ z, G i z ⊆ F i z) :
    familyWeight I F ≤ familyWeight I G+familyWeight I (fun i z => F i z \ G i z) := by
  classical
  let U := fun (P : ι → Circle → Finset Link) z => I.biUnion (fun i => P i z)
  let L := fun i z => F i z \ G i z
  have hb {P : ι → Circle → Finset Link} (h : ∀ i ∈ I, ∀ z, P i z ⊆ Q) :
      Bnd (fun z => ((U P z).card:ℝ)) := by
    apply Bnd.count
    intro z e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact h i hi z he
  have hf := hb hF
  have hg := hb (fun i hi z => (hG i hi z).trans (hF i hi z))
  have hl := hb (P:=L) (fun i hi z => Finset.sdiff_subset.trans (hF i hi z))
  have hv (z : Circle) : ((U F z).card:ℝ) ≤ (U G z).card+(U L z).card := by
    have hs : U F z ⊆ U G z ∪ U L z := by
      intro e he
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      by_cases hh : e ∈ G i z
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,hh⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨he,hh⟩⟩)
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  have h := angleMean.mono hf (hg.add hl) hv
  rwa [angleMean.add hg hl] at h
end Diameter100.Iteration
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic Directions Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_liftCharge_split (F : ℕ → Circle → Finset Link) (T U : ℕ → Finset Label)
    (β : Label → Circle) (r : Label) (i : ℕ) (hU : U i ⊆ T i) :
    weight (liftCharge F T β r i) =
      weight (liftCharge F U β r i)+weight (liftCharge F (fun j => T j \ U j) β r i) := by
  classical
  by_cases h : r ∈ U i
  · simp [liftCharge,weight,h,hU h,Finset.mem_sdiff,angleMean.const]
  simp [liftCharge,weight,h,Finset.mem_sdiff,angleMean.const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coherent_level_delete (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) {H B σ u v W : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hHB : H ≤ Real.sqrt σ*B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hW : 0 ≤ W)
    (hE : ∀ z, Network (A ×ˢ A) z H (E z))
    (I : Finset ℕ) (F : ℕ → Circle → Finset Link) (T : ℕ → Finset Label)
    (β : Label → Circle) (g h : Shift)
    (hsub : ∀ i ∈ I, ∀ z, F i z ⊆ E z)
    (hdis : ∀ z, (I : Set ℕ).PairwiseDisjoint fun i => F i z)
    (hrow : ∀ side, ∀ i ∈ I, ∀ z, ∀ e ∈ F i z, ∀ r, Touch e r →
      coordinate side (other e r) ∈ annularRow A (if side then g else h) (coordinate side r) i)
    (hT : ∀ i ∈ I, T i ⊆ A ×ˢ A)
    (hcap : ∀ i ∈ I, ∀ X ∈ cells A g i, ∀ Y ∈ cells A h i,
      (((T i) ∩ (X ×ˢ Y)).card:ℝ) ≤ (Real.sqrt σ*Y.card)*(Real.sqrt σ*X.card))
    (hclass : ∀ i ∈ I, ∀ z, ∀ e ∈ F i z, ∀ r ∈ T i, Touch e r → reflectionClass e = (β r)^2)
    (hcost : ∀ side x J, J ⊆ I → (∀ i ∈ J, ∃ r ∈ T i, coordinate side r = x) →
      angularCost A (if side then g else h) x J B ≤ W*(if side then u else v)) :
    let G := fun i z => (F i z).filter (fun e => e.1 ∉ T i ∧ e.2 ∉ T i)
    familyWeight I F ≤ familyWeight I G+
      6*(A.card:ℝ)^2*W*Real.sqrt (u*v)*Real.sqrt (Real.sqrt σ) := by
  classical
  let c := Real.sqrt σ
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let G := fun i z => (F i z).filter (fun e => e.1 ∉ T i ∧ e.2 ∉ T i)
  let Lost := fun i z => F i z \ G i z
  let score := fun β' => ∑ r ∈ A ×ˢ A, ∑ i ∈ I, weight (liftCharge F T β' r i)
  have hc : 0 < c := Real.sqrt_pos.mpr hσ
  have hc₁ : c ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hσ₁⟩)
  have hHB' : H ≤ B := hHB.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁ hB)
  have hF (i : ℕ) (hi : i ∈ I) (z : Circle) : F i z ⊆ Q :=
    (hsub i hi z).trans (hE z).1.1.sub
  have hG (i : ℕ) (_ : i ∈ I) (z : Circle) : G i z ⊆ F i z := Finset.filter_subset ..
  have hL (i : ℕ) (hi : i ∈ I) (z : Circle) : Lost i z ⊆ Q :=
    Finset.sdiff_subset.trans (hF i hi z)
  have hlift (i : ℕ) (hi : i ∈ I) :
      weight (Lost i) ≤ ∑ r ∈ A ×ˢ A,
        (weight (liftCharge F T β r i)+weight (liftCharge F T (fun x => -β x) r i)) := by
    let L := (A ×ˢ A) ×ˢ (Finset.univ : Finset Bool)
    let b := fun t : Label × Bool => if t.2 then β t.1 else -β t.1
    have hh := MotionIncidence.weight_cover L Q (Lost i)
      (fun t => liftCharge F T (fun _ => b t) t.1 i) (hL i hi)
      (fun _ _ z _ he => hF i hi z (mem_liftCharge.mp he).1) (by
        intro z e he
        obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
        have ht : ∃ r ∈ T i, Touch e r := by
          by_cases hr : e.1 ∈ T i
          · exact ⟨e.1,hr,Or.inl rfl⟩
          have hr' : e.2 ∈ T i := by
            by_contra h'
            exact hn (Finset.mem_filter.mpr ⟨he,hr,h'⟩)
          exact ⟨e.2,hr',Or.inr rfl⟩
        obtain ⟨r,hr,ht⟩ := ht
        have hmatch := (hE z).1.matches hs (hsub i hi z he)
        have heq : (reflection r e).1^2 = (β r)^2 :=
          (reflectionClass_at hmatch ht).symm.trans (hclass i hi z e he r hr ht)
        rcases phase_class_eq.mp heq with hphase|hphase
        · exact ⟨(r,true),Finset.mem_product.mpr ⟨hT i hi hr,Finset.mem_univ _⟩,
            mem_liftCharge.mpr ⟨he,ht,hr,hphase⟩⟩
        exact ⟨(r,false),Finset.mem_product.mpr ⟨hT i hi hr,Finset.mem_univ _⟩,
          mem_liftCharge.mpr ⟨he,ht,hr,Subtype.ext hphase⟩⟩)
    apply hh.trans_eq
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro r _
    have hu : (Finset.univ : Finset Bool) = {true,false} := by decide
    rw [hu,Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),Finset.sum_singleton]
    rfl
  have hsum : familyWeight I Lost ≤ score β+score (fun r => -β r) := by
    have hbase := MotionIncidence.weight_cover I Q
      (fun z => I.biUnion (fun i => Lost i z)) Lost
      (fun z e he => by
        obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
        exact hL i hi z he) hL (fun z e he => Finset.mem_biUnion.mp he)
    apply hbase.trans ((Finset.sum_le_sum hlift).trans_eq ?_)
    dsimp [score]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_add_distrib)
  have hplain (β' : Label → Circle) : score β' ≤ (A.card:ℝ)^2*W*min u v := by
    have hu' := lift_charge_all A hs E hH hHB' hE I F T β' true g hsub hdis
      (hrow true) (hcost true)
    have hv' := lift_charge_all A hs E hH hHB' hE I F T β' false h hsub hdis
      (hrow false) (hcost false)
    rw [ite_eq_left (rfl : (true : Bool) = true)] at hu'
    rw [ite_eq_right (show (false : Bool) ≠ true by decide)] at hv'
    calc
      _ ≤ min ((A.card:ℝ)^2*W*u) ((A.card:ℝ)^2*W*v) :=
        le_min (hu'.trans_eq (by ring)) (hv'.trans_eq (by ring))
      _ = _ := (mul_min_of_nonneg u v (mul_nonneg (sq_nonneg (A.card:ℝ)) hW)).symm
  have hassign (i : ℕ) : ∃ U : Finset Label, i ∈ I →
      U ⊆ T i ∧ (∀ x, ((U.filter fun r => r.1=x).card:ℝ) ≤ c*A.card) ∧
      ∀ y, ((((T i)\U).filter fun r => r.2=y).card:ℝ) ≤ c*A.card := by
    by_cases hi : i ∈ I
    · obtain ⟨U,hU,h₁,h₂⟩ := assign_level A g h i (T i) (hT i hi) hc (hcap i hi)
      exact ⟨U,fun _ => ⟨hU,h₁,h₂⟩⟩
    exact ⟨∅,fun h => (hi h).elim⟩
  choose U hU using hassign
  let V := fun i => T i \ U i
  have hbudget (β' : Label → Circle) : score β' ≤ (A.card:ℝ)^2*W*c*(u+v) := by
    have hu' := lift_charge_assigned A hs E hH hB hc.le hHB hE I F U β' true g hsub hdis
      (hrow true) (fun i hi x => (hU i hi).2.1 x)
      (fun x J hJ hmem => hcost true x J hJ (by
        intro i hi
        obtain ⟨r,hr,he⟩ := hmem i hi
        exact ⟨r,(hU i (hJ hi)).1 hr,he⟩))
    have hv' := lift_charge_assigned A hs E hH hB hc.le hHB hE I F V β' false h hsub hdis
      (hrow false) (fun i hi x => (hU i hi).2.2 x)
      (fun x J hJ hmem => hcost false x J hJ (by
        intro i hi
        obtain ⟨r,hr,he⟩ := hmem i hi
        exact ⟨r,Finset.sdiff_subset hr,he⟩))
    dsimp [score]
    calc
      _ = (∑ r ∈ A ×ˢ A, ∑ i ∈ I, weight (liftCharge F U β' r i))+
          ∑ r ∈ A ×ˢ A, ∑ i ∈ I, weight (liftCharge F V β' r i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i hi => weight_liftCharge_split F T U β' r i (hU i hi).1)
      _ ≤ (c*(A.card:ℝ)^2)*(W*u)+(c*(A.card:ℝ)^2)*(W*v) := add_le_add hu' hv'
      _ = _ := by ring
  have hnon : 0 ≤ familyWeight I Lost := by
    apply angleMean.lower (Bnd.count (S:=Q) ?_) (fun _ => Nat.cast_nonneg _)
    intro z e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact hL i hi z he
  let d := Real.sqrt (u*v)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hdsq : d^2 = u*v := Real.sq_sqrt (mul_nonneg hu hv)
  have hprod : u*v ≤ 4*d^2 := by rw [hdsq]; nlinarith only [mul_nonneg hu hv]
  have hw₁ : familyWeight I Lost ≤ (2*(A.card:ℝ)^2*W)*min u v :=
    (hsum.trans (add_le_add (hplain β) (hplain (fun r => -β r)))).trans_eq (by ring)
  have hw₂ : familyWeight I Lost ≤ (2*(A.card:ℝ)^2*W)*Real.sqrt σ*(u+v) :=
    (hsum.trans (add_le_add (hbudget β) (hbudget (fun r => -β r)))).trans_eq (by dsimp [c]; ring)
  have hbest := coherent_saving (by positivity : 0 ≤ 2*(A.card:ℝ)^2*W) hu hv hd hnon hprod hw₁ hw₂
  refine (familyWeight_remove I Q F G hF hG).trans (add_le_add le_rfl (hbest.trans_eq ?_))
  dsimp [d]
  ring
end Diameter100.Propagation
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation Directions Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridGraphAtLevel (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (i : ℕ) (z : Circle) : Finset Link :=
  (J.filter fun t => t.1=i).biUnion (fun t => F t z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_gridGraphAtLevel {J : Finset GridTag} {F : GridTag → Circle → Finset Link}
    {i : ℕ} {z : Circle} {e : Link} :
    e ∈ gridGraphAtLevel J F i z ↔ ∃ t ∈ J, t.1=i ∧ e ∈ F t z := by
  classical
  simp only [gridGraphAtLevel,Finset.mem_biUnion,Finset.mem_filter,and_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridGraphAtLevel_weight (J : Finset GridTag) (F : GridTag → Circle → Finset Link) :
    familyWeight (J.image Prod.fst) (gridGraphAtLevel J F) = familyWeight J F := by
  classical
  unfold familyWeight
  apply congrArg weight
  funext z
  ext e
  constructor
  · intro he
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨t,ht,_,he⟩ := mem_gridGraphAtLevel.mp he
    exact Finset.mem_biUnion.mpr ⟨t,ht,he⟩
  intro he
  obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨t.1,Finset.mem_image_of_mem _ ht,mem_gridGraphAtLevel.mpr ⟨t,ht,rfl,he⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridGraphAtLevel_filter (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (P : ℕ → Link → Prop) [∀ i e, Decidable (P i e)] (i : ℕ) (z : Circle) :
    gridGraphAtLevel J (fun t z => (F t z).filter (P t.1)) i z =
      (gridGraphAtLevel J F i z).filter (P i) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨t,ht,hi,he⟩ := mem_gridGraphAtLevel.mp he
    obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mem_gridGraphAtLevel.mpr ⟨t,ht,hi,he⟩,hi ▸ hp⟩
  intro he
  obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
  obtain ⟨t,ht,hi,he⟩ := mem_gridGraphAtLevel.mp he
  exact mem_gridGraphAtLevel.mpr ⟨t,ht,hi,Finset.mem_filter.mpr ⟨he,hi.symm ▸ hp⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridGraphAtLevel_disjoint {A : Finset Plane} {E : Circle → Finset Link}
    (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z) (z : Circle) :
    ((J.image Prod.fst : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i => gridGraphAtLevel J F i z := by
  classical
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro e he₁ he₂
  obtain ⟨t,ht,hi,he₁⟩ := mem_gridGraphAtLevel.mp he₁
  obtain ⟨s,hs,hj,he₂⟩ := mem_gridGraphAtLevel.mp he₂
  have h₁ := (Finset.mem_filter.mp (hF t ht z he₁)).2
  have h₂ := (Finset.mem_filter.mp (hF s hs z he₂)).2
  exact hij (hi.symm.trans ((congrArg Prod.fst (Option.some.inj (h₁.symm.trans h₂))).trans hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridPart_annularRow {A : Finset Plane} {E : Circle → Finset Link}
    (hs : Separated A) {t : GridTag} {z : Circle}
    (hE : Ready (A ×ˢ A) z (E z)) {e : Link} (he : e ∈ gridPart A E t z)
    {r : Label} (hr : Touch e r) {g h : Shift} (hg : t.2.1 = (g,h)) (side : Bool) :
    coordinate side (other e r) ∈ annularRow A (if side then g else h) (coordinate side r) t.1 := by
  classical
  have hspec := gridTag_spec (Finset.mem_filter.mp he).2
  obtain ⟨_,hX,hY⟩ := mem_gridTags.mp hspec.1
  have hg₁ : t.2.1.1 = g := congrArg Prod.fst hg
  have hg₂ : t.2.1.2 = h := congrArg Prod.snd hg
  rw [hg₁] at hX
  rw [hg₂] at hY
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (gridPart_endpoints he)
  have hr' : r ∈ gridLabels t ∧ other e r ∈ gridLabels t := by
    rcases other_spec hr with hh|hh
    · exact (congrArg (fun p : Link => p.1 ∈ gridLabels t ∧ p.2 ∈ gridLabels t) hh).mp ⟨h₁,h₂⟩
    exact (congrArg (fun p : Link => p.2 ∈ gridLabels t ∧ p.1 ∈ gridLabels t) hh).mp ⟨h₂,h₁⟩
  have hsrc : dist (other e r).1 r.1 = span e := by
    rcases other_spec hr with hh|hh
    · exact (dist_comm _ _).trans (congrArg span hh).symm
    exact (congrArg span hh).symm
  have htgt : dist (other e r).2 r.2 = span e :=
    (other_match (hE.matches hs (gridPart_sub A E t z he)) hr).2.symm.trans hsrc
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hr'.1
  obtain ⟨hx',hy'⟩ := Finset.mem_product.mp hr'.2
  have hlo := hspec.2.1
  have hhi := hspec.2.2.1.le
  cases side
  · change (other e r).2 ∈ annularRow A h r.2 t.1
    unfold annularRow
    rw [cell_at_member hY hy]
    exact Finset.mem_filter.mpr ⟨hy',htgt.symm ▸ hlo,htgt.symm ▸ hhi⟩
  change (other e r).1 ∈ annularRow A g r.1 t.1
  unfold annularRow
  rw [cell_at_member hX hx]
  exact Finset.mem_filter.mpr ⟨hx',hsrc.symm ▸ hlo,hsrc.symm ▸ hhi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_coherent_delete (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) {H B σ l₁ l₂ u v : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hHB : H ≤ Real.sqrt σ*B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hE : ∀ z, Network (A ×ˢ A) z H (E z)) (J : Finset GridTag)
    (F : GridTag → Circle → Finset Link) (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (T : ℕ → Finset Label) (β : Label → Circle) (g h : Shift) (w : ℕ)
    (hpair : ∀ t ∈ J, t.2.1 = (g,h))
    (hT : ∀ i ∈ J.image Prod.fst, T i ⊆ A ×ˢ A)
    (hcap : ∀ i ∈ J.image Prod.fst, ∀ X ∈ cells A g i, ∀ Y ∈ cells A h i,
      (((T i) ∩ (X ×ˢ Y)).card:ℝ) ≤ (Real.sqrt σ*Y.card)*(Real.sqrt σ*X.card))
    (hclass : ∀ t ∈ J, ∀ z, ∀ e ∈ F t z, ∀ r ∈ T t.1, Touch e r → reflectionClass e = (β r)^2)
    (hangle : ∀ side, ∀ i ∈ J.image Prod.fst, ∀ r ∈ T i,
      let g' := if side then g else h
      let l := if side then l₁ else l₂
      let u' := if side then u else v
      let x := coordinate side r
      let X := cell A g' i (address g' i x)
      depthStride w < i ∧ l*(2:ℝ)^i ≤ X.card ∧ (X.card:ℝ) ≤ u'*(2:ℝ)^i ∧
      LocalList.AngularGood X g' w (i-depthStride w) l u' B x) :
    let G := fun t z => (F t z).filter (fun e => e.1 ∉ T t.1 ∧ e.2 ∉ T t.1)
    let W := 6000000*(1+Real.log w)^2
    familyWeight J F ≤ familyWeight J G+
      6*(A.card:ℝ)^2*W*Real.sqrt (u*v)*Real.sqrt (Real.sqrt σ) := by
  classical
  let I := J.image Prod.fst
  let P := gridGraphAtLevel J F
  let G := fun t z => (F t z).filter (fun e => e.1 ∉ T t.1 ∧ e.2 ∉ T t.1)
  let W := 6000000*(1+Real.log w)^2
  have hsub (i : ℕ) (_ : i ∈ I) (z : Circle) : P i z ⊆ E z := by
    intro e he
    obtain ⟨t,ht,_,he⟩ := mem_gridGraphAtLevel.mp he
    exact gridPart_sub A E t z (hF t ht z he)
  have hrow (side : Bool) (i : ℕ) (_ : i ∈ I) (z : Circle) (e : Link) (he : e ∈ P i z)
      (r : Label) (hr : Touch e r) :
      coordinate side (other e r) ∈ annularRow A (if side then g else h) (coordinate side r) i := by
    obtain ⟨t,ht,hi,he⟩ := mem_gridGraphAtLevel.mp he
    rw [← hi]
    exact gridPart_annularRow hs (hE z).1 (hF t ht z he) hr (hpair t ht) side
  have hclass' (i : ℕ) (_ : i ∈ I) (z : Circle) (e : Link) (he : e ∈ P i z)
      (r : Label) (hr : r ∈ T i) (hm : Touch e r) : reflectionClass e = (β r)^2 := by
    obtain ⟨t,ht,hi,he⟩ := mem_gridGraphAtLevel.mp he
    exact hclass t ht z e he r (hi.symm ▸ hr) hm
  have hcost (side : Bool) (x : Plane) (L : Finset ℕ) (hL : L ⊆ I)
      (hex : ∀ i ∈ L, ∃ r ∈ T i, coordinate side r = x) :
      angularCost A (if side then g else h) x L B ≤ W*(if side then u else v) := by
    have hnon : 0 ≤ if side then u else v := by cases side <;> assumption
    refine (angularCost_of_good_levels A _ x L w (if side then l₁ else l₂) _
      B hnon hB ?_).trans_eq (by dsimp [W]; ring)
    intro i hi
    obtain ⟨r,hr,he⟩ := hex i hi
    simpa only [he] using hangle side i (hL hi) r hr
  have hh := coherent_level_delete A hs E hH hB hσ hσ₁ hHB hu hv
    (show 0 ≤ W by positivity) hE I P T β g h hsub (gridGraphAtLevel_disjoint J F hF)
    hrow hT hcap hclass' hcost
  have heq : gridGraphAtLevel J G = (fun i z => (P i z).filter (fun e => e.1 ∉ T i ∧ e.2 ∉ T i)) := by
    funext i z
    exact gridGraphAtLevel_filter J F (fun i e => e.1 ∉ T i ∧ e.2 ∉ T i) i z
  change familyWeight I P ≤ familyWeight I _+_ at hh
  rw [← heq,show I = J.image Prod.fst from rfl] at hh
  simpa only [P,gridGraphAtLevel_weight] using hh
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation Scales Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridLabelsAtLevel (J : Finset GridTag) (U : GridTag → Finset Label)
    (i : ℕ) : Finset Label :=
  (J.filter fun t => t.1=i).biUnion U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_gridLabelsAtLevel {J : Finset GridTag} {U : GridTag → Finset Label} {i : ℕ} {r : Label} :
    r ∈ gridLabelsAtLevel J U i ↔ ∃ t ∈ J, t.1=i ∧ r ∈ U t := by
  classical
  simp only [gridLabelsAtLevel,Finset.mem_biUnion,Finset.mem_filter,and_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridTag_eq_of_label {A : Finset Plane} {J : Finset ℕ} {t : GridTag} (ht : t ∈ gridTags A J)
    {i : ℕ} {g h : Shift} {X Y : Finset Plane}
    (hi : t.1 = i) (hg : t.2.1 = (g,h)) (hX : X ∈ cells A g i) (hY : Y ∈ cells A h i)
    {r : Label} (hr : r ∈ gridLabels t) (hr' : r ∈ X ×ˢ Y) :
    t = (i,((g,h),(X,Y))) := by
  obtain ⟨_,htX,htY⟩ := mem_gridTags.mp ht
  have hg₁ : t.2.1.1 = g := congrArg Prod.fst hg
  have hg₂ : t.2.1.2 = h := congrArg Prod.snd hg
  rw [hi,hg₁] at htX
  rw [hi,hg₂] at htY
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_product.mp hr
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hr'
  have hx := (cell_at_member htX hr₁).symm.trans (cell_at_member hX hp₁)
  have hy := (cell_at_member htY hr₂).symm.trans (cell_at_member hY hp₂)
  exact Prod.ext hi (Prod.ext hg (Prod.ext hx hy))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridTag_eq_same_label {A : Finset Plane} {J : Finset ℕ} {t s : GridTag}
    (ht : t ∈ gridTags A J) (hs : s ∈ gridTags A J) (hi : t.1 = s.1) (hg : t.2.1 = s.2.1)
    {r : Label} (hr : r ∈ gridLabels t) (hs' : r ∈ gridLabels s) : t = s := by
  obtain ⟨_,hX,hY⟩ := mem_gridTags.mp hs
  exact gridTag_eq_of_label ht hi hg hX hY hr hs'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_coordinate_cell {A : Finset Plane} {J : Finset ℕ} {t : GridTag}
    (ht : t ∈ gridTags A J) {g h : Shift} (hg : t.2.1 = (g,h))
    {r : Label} (hr : r ∈ gridLabels t) (side : Bool) :
    let g' := if side then g else h
    let x := coordinate side r
    cell A g' t.1 (address g' t.1 x) = if side then t.2.2.1 else t.2.2.2 := by
  obtain ⟨_,hX,hY⟩ := mem_gridTags.mp ht
  have hg₁ : t.2.1.1 = g := congrArg Prod.fst hg
  have hg₂ : t.2.1.2 = h := congrArg Prod.snd hg
  rw [hg₁] at hX
  rw [hg₂] at hY
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hr
  cases side
  · exact cell_at_member hY hy
  exact cell_at_member hX hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLabelsAtLevel_sub {A : Finset Plane} {J : Finset GridTag}
    {U : GridTag → Finset Label} (hJ : J ⊆ gridTags A (graphLevels A))
    (hU : ∀ t ∈ J, U t ⊆ gridLabels t) (i : ℕ) : gridLabelsAtLevel J U i ⊆ A ×ˢ A := by
  intro r hr
  obtain ⟨t,ht,_,hr⟩ := mem_gridLabelsAtLevel.mp hr
  exact gridLabels_sub (hJ ht) (hU t ht hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLabelsAtLevel_cap {A : Finset Plane} {J : Finset GridTag} {U : GridTag → Finset Label}
    (hJ : J ⊆ gridTags A (graphLevels A)) (hU : ∀ t ∈ J, U t ⊆ gridLabels t)
    (g h : Shift) (hpair : ∀ t ∈ J, t.2.1 = (g,h)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hsp : ∀ t ∈ J, ((U t).card:ℝ) ≤ σ*(gridLabels t).card)
    (i : ℕ) (X Y : Finset Plane) (hX : X ∈ cells A g i) (hY : Y ∈ cells A h i) :
    (((gridLabelsAtLevel J U i) ∩ (X ×ˢ Y)).card:ℝ) ≤ (Real.sqrt σ*Y.card)*(Real.sqrt σ*X.card) := by
  classical
  let t : GridTag := (i,((g,h),(X,Y)))
  let S := gridLabelsAtLevel J U i ∩ (X ×ˢ Y)
  have hs (r : Label) (hr : r ∈ S) : t ∈ J ∧ r ∈ U t := by
    obtain ⟨hr,hxy⟩ := Finset.mem_inter.mp hr
    obtain ⟨s,hs,hi,hr⟩ := mem_gridLabelsAtLevel.mp hr
    have he : s = t := gridTag_eq_of_label (hJ hs) hi (hpair s hs) hX hY (hU s hs hr) hxy
    rw [he] at hs hr
    exact ⟨hs,hr⟩
  by_cases ht : t ∈ J
  · have h := (Nat.cast_le.mpr (Finset.card_le_card (fun r hr => (hs r hr).2))).trans (hsp t ht)
    refine h.trans_eq ?_
    simp only [gridLabels,t,Finset.card_product,Nat.cast_mul]
    rw [show (Real.sqrt σ*Y.card)*(Real.sqrt σ*X.card) = (Real.sqrt σ)^2*((X.card:ℝ)*Y.card) by ring,
      Real.sq_sqrt hσ]
  have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun r hr => ht (hs r hr).1)
  change (S.card:ℝ) ≤ _
  rw [he,Finset.card_empty,Nat.cast_zero]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLabelsAtLevel_sum {A : Finset Plane} {J : Finset GridTag} {U : GridTag → Finset Label}
    (hJ : J ⊆ gridTags A (graphLevels A)) (hU : ∀ t ∈ J, U t ⊆ gridLabels t)
    (g h : Shift) (hpair : ∀ t ∈ J, t.2.1 = (g,h)) :
    (∑ i ∈ J.image Prod.fst, (gridLabelsAtLevel J U i).card) = ∑ t ∈ J, (U t).card := by
  classical
  have hcard (i : ℕ) :
      (gridLabelsAtLevel J U i).card = ∑ t ∈ J.filter (fun t => t.1=i), (U t).card := by
    unfold gridLabelsAtLevel
    apply Finset.card_biUnion
    intro t ht s hs hne
    apply Finset.disjoint_left.mpr
    intro r hr hs'
    obtain ⟨ht,hit⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,his⟩ := Finset.mem_filter.mp hs
    exact hne (gridTag_eq_same_label (hJ ht) (hJ hs) (hit.trans his.symm)
      ((hpair t ht).trans (hpair s hs).symm) (hU t ht hr) (hU s hs hs'))
  simp_rw [hcard]
  exact Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem Prod.fst ht) (fun t => (U t).card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_varied_occurrences {A : Finset Plane} (J : Finset GridTag) (U : GridTag → Finset Label)
    (hJ : J ⊆ gridTags A (graphLevels A)) (hU : ∀ t ∈ J, U t ⊆ gridLabels t)
    (g h : Shift) (hpair : ∀ t ∈ J, t.2.1 = (g,h)) {σ : ℝ} (hσ : 0 < σ)
    (hsp : ∀ t ∈ J, ((U t).card:ℝ) ≤ σ*(gridLabels t).card)
    (w : ℕ) (l₁ l₂ : ℝ)
    (h₁ : ∀ t ∈ J, ∀ r ∈ U t, l₁*(2:ℝ)^t.1 ≤ t.2.2.1.card ∧
      LocalList.LevelsGood t.2.2.1 g w t.1 l₁ r.1)
    (h₂ : ∀ t ∈ J, ∀ r ∈ U t, l₂*(2:ℝ)^t.1 ≤ t.2.2.2.card ∧
      LocalList.LevelsGood t.2.2.2 h w t.1 l₂ r.2) :
    (∑ t ∈ J, ((U t).card:ℝ)) ≤ 2*Real.sqrt σ*A.card^2*scaleLimit w := by
  classical
  let I := J.image Prod.fst
  let T := gridLabelsAtLevel J U
  have hc : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hs₁ (i : ℕ) (_ : i ∈ I) (r : Label) (hr : r ∈ T i) :
      l₁*(2:ℝ)^i ≤ (cell A g i (address g i r.1)).card ∧
      LocalList.LevelsGood (cell A g i (address g i r.1)) g w i l₁ r.1 := by
    obtain ⟨t,ht,hi,hr⟩ := mem_gridLabelsAtLevel.mp hr
    have hX := (mem_gridTags.mp (hJ ht)).2.1
    have hg : t.2.1.1 = g := congrArg Prod.fst (hpair t ht)
    rw [hi,hg] at hX
    rw [cell_at_member hX (Finset.mem_product.mp (hU t ht hr)).1]
    exact hi ▸ h₁ t ht r hr
  have hs₂ (i : ℕ) (_ : i ∈ I) (r : Label) (hr : r ∈ T i) :
      l₂*(2:ℝ)^i ≤ (cell A h i (address h i r.2)).card ∧
      LocalList.LevelsGood (cell A h i (address h i r.2)) h w i l₂ r.2 := by
    obtain ⟨t,ht,hi,hr⟩ := mem_gridLabelsAtLevel.mp hr
    have hY := (mem_gridTags.mp (hJ ht)).2.2
    have hg : t.2.1.2 = h := congrArg Prod.snd (hpair t ht)
    rw [hi,hg] at hY
    rw [cell_at_member hY (Finset.mem_product.mp (hU t ht hr)).2]
    exact hi ▸ h₂ t ht r hr
  have hl := varied_occurrences A g h I T w l₁ l₂ (Real.sqrt σ) hc
    (fun i _ => gridLabelsAtLevel_sub hJ hU i)
    (fun i _ X hX Y hY => gridLabelsAtLevel_cap hJ hU g h hpair hσ.le hsp i X Y hX hY)
    hs₁ hs₂
  refine (le_of_eq ?_).trans hl
  exact_mod_cast (gridLabelsAtLevel_sum hJ hU g h hpair).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_coherent_delete_of_cells (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) {H B σ l₁ l₂ u v : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hHB : H ≤ Real.sqrt σ*B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hE : ∀ z, Network (A ×ˢ A) z H (E z)) (J : Finset GridTag)
    (hJ : J ⊆ gridTags A (graphLevels A)) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (U : GridTag → Finset Label) (hU : ∀ t ∈ J, U t ⊆ gridLabels t)
    (hsp : ∀ t ∈ J, ((U t).card:ℝ) ≤ σ*(gridLabels t).card)
    (β : Label → Circle) (g h : Shift) (w : ℕ)
    (hpair : ∀ t ∈ J, t.2.1 = (g,h))
    (hclass : ∀ t ∈ J, ∀ z, ∀ e ∈ F t z, ∀ r ∈ U t, Touch e r → reflectionClass e = (β r)^2)
    (hangle : ∀ side, ∀ t ∈ J, ∀ r ∈ U t,
      let g' := if side then g else h
      let l := if side then l₁ else l₂
      let u' := if side then u else v
      let x := coordinate side r
      let X := if side then t.2.2.1 else t.2.2.2
      depthStride w < t.1 ∧ l*(2:ℝ)^t.1 ≤ X.card ∧ (X.card:ℝ) ≤ u'*(2:ℝ)^t.1 ∧
      LocalList.AngularGood X g' w (t.1-depthStride w) l u' B x) :
    let G := fun t z => (F t z).filter (fun e => e.1 ∉ U t ∧ e.2 ∉ U t)
    let W := 6000000*(1+Real.log w)^2
    familyWeight J F ≤ familyWeight J G+
      6*(A.card:ℝ)^2*W*Real.sqrt (u*v)*Real.sqrt (Real.sqrt σ) := by
  classical
  let T := gridLabelsAtLevel J U
  have hlocal {t : GridTag} (ht : t ∈ J) {r : Label} (hr : r ∈ gridLabels t) :
      r ∈ T t.1 ↔ r ∈ U t := by
    constructor
    · intro hh
      obtain ⟨s,hs,hi,hh⟩ := mem_gridLabelsAtLevel.mp hh
      have he := gridTag_eq_same_label (hJ hs) (hJ ht) hi
        ((hpair s hs).trans (hpair t ht).symm) (hU s hs hh) hr
      exact he ▸ hh
    exact fun hh => mem_gridLabelsAtLevel.mpr ⟨t,ht,rfl,hh⟩
  have hC (t : GridTag) (ht : t ∈ J) (z : Circle) (e : Link) (he : e ∈ F t z)
      (r : Label) (hr : r ∈ T t.1) (hm : Touch e r) : reflectionClass e = (β r)^2 := by
    have hxy := Finset.mem_product.mp (gridPart_endpoints (hF t ht z he))
    have hr' : r ∈ gridLabels t := by
      rcases hm with rfl|rfl
      · exact hxy.1
      exact hxy.2
    exact hclass t ht z e he r ((hlocal ht hr').mp hr) hm
  have hA (side : Bool) (i : ℕ) (_ : i ∈ J.image Prod.fst) (r : Label) (hr : r ∈ T i) :
      let g' := if side then g else h
      let l := if side then l₁ else l₂
      let u' := if side then u else v
      let x := coordinate side r
      let X := cell A g' i (address g' i x)
      depthStride w < i ∧ l*(2:ℝ)^i ≤ X.card ∧ (X.card:ℝ) ≤ u'*(2:ℝ)^i ∧
      LocalList.AngularGood X g' w (i-depthStride w) l u' B x := by
    obtain ⟨t,ht,hi,hr⟩ := mem_gridLabelsAtLevel.mp hr
    let g' := if side then g else h
    let x := coordinate side r
    change depthStride w < i ∧
      (if side then l₁ else l₂)*(2:ℝ)^i ≤ (cell A g' i (address g' i x)).card ∧
      ((cell A g' i (address g' i x)).card:ℝ) ≤ (if side then u else v)*(2:ℝ)^i ∧
      LocalList.AngularGood (cell A g' i (address g' i x)) g' w (i-depthStride w)
        (if side then l₁ else l₂) (if side then u else v) B x
    rw [← hi,grid_coordinate_cell (hJ ht) (hpair t ht) (hU t ht hr) side]
    exact hangle side t ht r hr
  have hh := grid_coherent_delete A hs E hH hB hσ hσ₁ hHB hu hv hE J F hF T β g h w hpair
    (fun i _ => gridLabelsAtLevel_sub hJ hU i)
    (fun i _ X hX Y hY => gridLabelsAtLevel_cap hJ hU g h hpair hσ.le hsp i X Y hX hY)
    hC hA
  let G := fun t z => (F t z).filter (fun e => e.1 ∉ U t ∧ e.2 ∉ U t)
  have he (t : GridTag) (ht : t ∈ J) (z : Circle) :
      (F t z).filter (fun e => e.1 ∉ T t.1 ∧ e.2 ∉ T t.1) = G t z := by
    ext e
    simp only [G,Finset.mem_filter]
    constructor
    · rintro ⟨he,h₁,h₂⟩
      have hp := Finset.mem_product.mp (gridPart_endpoints (hF t ht z he))
      exact ⟨he,fun hu => h₁ ((hlocal ht hp.1).mpr hu),fun hv => h₂ ((hlocal ht hp.2).mpr hv)⟩
    rintro ⟨he,h₁,h₂⟩
    have hp := Finset.mem_product.mp (gridPart_endpoints (hF t ht z he))
    exact ⟨he,fun hu => h₁ ((hlocal ht hp.1).mp hu),fun hv => h₂ ((hlocal ht hp.2).mp hv)⟩
  have hweight :
      familyWeight J (fun t z => (F t z).filter (fun e => e.1 ∉ T t.1 ∧ e.2 ∉ T t.1)) =
        familyWeight J G := by
    unfold familyWeight
    exact congrArg weight (funext (fun z => Finset.biUnion_congr rfl (fun t ht => he t ht z)))
  change familyWeight J F ≤ familyWeight J _+_ at hh
  rw [hweight] at hh
  exact hh
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_young_occurrences {A : Finset Plane} (J : Finset GridTag) (U : GridTag → Finset Label)
    (hJ : J ⊆ gridTags A (graphLevels A)) (hU : ∀ t ∈ J, U t ⊆ gridLabels t)
    (g h : Shift) (hpair : ∀ t ∈ J, t.2.1 = (g,h))
    (N b : ℕ) (hN : ∀ t ∈ J, t.1 ≤ N)
    (f : Label → ℕ → ℕ) (hf : ∀ r, Monotone (f r)) (hrange : ∀ r i, f r i ≤ 2)
    (hy : ∀ t ∈ J, ∀ r ∈ U t, f r (N-t.1+1-b) ≠ f r (N-t.1+1)) :
    (∑ t ∈ J, (U t).card) ≤ 2*b*A.card^2 := by
  classical
  let I := J.image Prod.fst
  let T := gridLabelsAtLevel J U
  let S := A ×ˢ A
  let L := fun r => I.filter (fun i => r ∈ T i)
  have hiN (i : ℕ) (hi : i ∈ I) : i ≤ N := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    exact hN t ht
  have hL (r : Label) : (L r).card ≤ 2*b := by
    let f' := fun i : ℕ => f r (i-b)
    have hm : Monotone f' := fun i j hij => hf r (Nat.sub_le_sub_right hij _)
    let Y := (Finset.range (N+2)).filter (fun i => f' i ≠ f' (i+b))
    have hY : Y.card ≤ 2*b := shifted_changes f' hm 2 (fun i => hrange r (i-b)) (N+2) b
    apply (Finset.card_le_card_of_injOn (fun i => N-i+1) ?_ ?_).trans hY
    · intro i hi
      obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
      obtain ⟨t,ht,he,hr⟩ := mem_gridLabelsAtLevel.mp hr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_,?_⟩
      · change N-i+1 < N+2
        exact Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.sub_le ..))
      dsimp [f']
      rw [Nat.add_sub_cancel,← he]
      exact hy t ht r hr
    intro i hi j hj he
    have hi' := hiN i (Finset.mem_filter.mp hi).1
    have hj' := hiN j (Finset.mem_filter.mp hj).1
    change N-i+1 = N-j+1 at he
    omega
  have hsum (i : ℕ) : (T i).card = ∑ r ∈ S, (if r ∈ T i then 1 else 0) := by
    rw [←Finset.sum_filter]
    have hfilt : S.filter (fun r => r ∈ T i) = T i :=
      (Finset.filter_mem_eq_inter ..).trans
        (Finset.inter_eq_right.mpr (gridLabelsAtLevel_sub hJ hU i))
    simp [hfilt]
  calc
    _ = ∑ i ∈ I, (T i).card := (gridLabelsAtLevel_sum hJ hU g h hpair).symm
    _ = ∑ r ∈ S, ∑ i ∈ I, (if r ∈ T i then 1 else 0) := by
      simp_rw [hsum]
      exact Finset.sum_comm
    _ = ∑ r ∈ S, (L r).card := by
      apply Finset.sum_congr rfl
      intro r _
      rw [←Finset.sum_filter]
      simp [L]
    _ ≤ ∑ _r ∈ S, 2*b := Finset.sum_le_sum (fun r _ => hL r)
    _ = _ := by simp [S,Finset.card_product]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidentLabels_without {Q U : Finset Label} (F : Circle → Finset Link) :
    incidentLabels Q (fun z => (F z).filter (fun e => e.1 ∉ U ∧ e.2 ∉ U)) ⊆
      incidentLabels Q F \ U := by
  classical
  intro r hr
  obtain ⟨hq,z,e,he,hr⟩ := Finset.mem_filter.mp hr
  obtain ⟨he,h₁,h₂⟩ := Finset.mem_filter.mp he
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hq,z,e,he,hr⟩,?_⟩
  rcases hr with rfl|rfl
  · exact h₁
  exact h₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem CellSparse.label_budget {ι : Type*} {J : Finset ι} {Q : ι → Finset Label}
    {F : ι → Circle → Finset Link} {j : ℕ} (h : CellSparse J Q F j)
    {t : ι} (ht : t ∈ J) {L : Finset Label} (hL : L ⊆ incidentLabels (Q t) (F t)) :
    (L.card:ℝ) ≤ (1/2:ℝ)^j*(Q t).card := by
  have he : (2:ℝ)^j*(L.card:ℝ) ≤ (Q t).card := by
    exact_mod_cast (Nat.mul_le_mul_left (2^j) (Finset.card_le_card hL)).trans (h t ht).2
  rw [div_pow,one_pow,one_div_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_root_dyadic_decay (j : ℕ) :
    Real.sqrt (Real.sqrt ((1/2:ℝ)^j)) ≤ (7/8:ℝ)^j := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  calc
    (1/2:ℝ)^j ≤ ((7/8:ℝ)^4)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (((7/8:ℝ)^j)^2)^2 := by simp only [← pow_mul]; congr 1; omega
end Diameter100.Iteration
namespace Diameter100.Propagation
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_phase_lift (c : Circle) : ∃ β : Circle, β^2 = c := by
  refine ⟨Circle.exp ((c:ℂ).arg/2),?_⟩
  rw [pow_two,← Circle.exp_add,add_halves,Circle.exp_arg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coherent_lift_choice (C : Finset Circle) (w : Label → ℕ → Circle → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ x c, c ∈ C → Monotone (fun t => w x t c))
    (hn : ∀ x t c, c ∈ C → 0 ≤ w x t c) :
    ∃ β : Label → Circle, ∀ x t c, Coherent C (w x) δ t c → c = (β x)^2 := by
  classical
  have h (x : Label) : ∃ β : Circle, ∀ t c, Coherent C (w x) δ t c → c = β^2 := by
    by_cases he : ∃ t c, Coherent C (w x) δ t c
    · obtain ⟨t₀,c₀,h₀⟩ := he
      obtain ⟨β,hβ⟩ := exists_phase_lift c₀
      exact ⟨β,fun t c hc => (coherent_class hδ (hw x) (hn x) hc h₀).trans hβ.symm⟩
    exact ⟨1,fun t c hc => (he ⟨t,c,hc⟩).elim⟩
  choose β hβ using h
  exact ⟨β,hβ⟩
end Diameter100.Propagation
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def frozenReflectionWeight (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (N : ℕ) (r : Label) : ℕ → Circle → ℝ :=
  cumulative (incidentClassWeight (gridLevelFamily J F N) reflectionClass r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frozenReflectionWeight_mono (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (N : ℕ) (X : Finset Label) (hF : ∀ t ∈ J, ∀ z, F t z ⊆ X ×ˢ X) (r : Label) (c : Circle) :
    Monotone (fun i => frozenReflectionWeight J F N r i c) := by
  apply cumulative_mono
  intro i
  exact angleMean.lower (Bnd.count (S:=X ×ˢ X) (fun z e he =>
    gridLevelFamily_cap J F N X hF i z (Finset.mem_filter.mp he).1)) (fun _ => Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frozenReflectionWeight_nonneg (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (N : ℕ) (X : Finset Label) (hF : ∀ t ∈ J, ∀ z, F t z ⊆ X ×ˢ X) (r : Label)
    (i : ℕ) (c : Circle) : 0 ≤ frozenReflectionWeight J F N r i c := by
  have h := frozenReflectionWeight_mono J F N X hF r c (Nat.zero_le i)
  simpa only [frozenReflectionWeight,cumulative,Finset.range_zero,Finset.sum_empty] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_prune_reflections (X : Finset Label) (J : Finset GridTag)
    (F : GridTag → Circle → Finset Link) (hF : ∀ t ∈ J, ∀ z, F t z ⊆ X ×ˢ X)
    (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    let C := (X ×ˢ X).image reflectionClass
    let w := frozenReflectionWeight J F N
    ∃ (G : GridTag → Circle → Finset Link) (β : Label → Circle),
      (∀ t z, G t z ⊆ F t z) ∧
      (∀ t ∈ J, ∀ z, ∀ e ∈ G t z, ∀ r, Touch e r →
        3*δ ≤ total C (w r) (N-t.1+1) ∧
        ((∃ c, Coherent C (w r) δ (N-t.1+1) c) → reflectionClass e = (β r)^2)) ∧
      familyWeight J F ≤ familyWeight J G+4*δ*X.card := by
  let C := (X ×ˢ X).image reflectionClass
  let w := frozenReflectionWeight J F N
  let _ : Inhabited Circle := ⟨1⟩
  obtain ⟨G,hG,hkeep,hcost⟩ := grid_prune_frozen X J F hF N reflectionClass hδ
  obtain ⟨β,hβ⟩ := coherent_lift_choice C w hδ
    (fun r c _ => frozenReflectionWeight_mono J F N X hF r c)
    (fun r i c _ => frozenReflectionWeight_nonneg J F N X hF r i c)
  refine ⟨G,β,hG,?_,hcost⟩
  intro t ht z e he r hr
  have ha := hkeep t ht z e he r (hr.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
  refine ⟨ha.1,?_⟩
  rintro ⟨c,hc⟩
  exact (ha.2 c hc).trans (hβ r _ c hc)
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidentLabels_mono {Q : Finset Label} {F G : Circle → Finset Link}
    (h : ∀ z, F z ⊆ G z) : incidentLabels Q F ⊆ incidentLabels Q G := by
  classical
  intro r hr
  obtain ⟨hq,z,e,he,hr⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨hq,z,e,h z he,hr⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish_grid_after_coherent {C K : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hs : Separated A) (hK : Contacts.ConicCap A K) (E : Circle → Finset Link)
    (hE : ∀ z, Ready (A ×ˢ A) z (E z)) (J : Finset GridTag)
    (hJ : J ⊆ gridTags A (graphLevels A)) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (U Y V B : GridTag → Finset Label) (H : GridTag → ℕ) {a D : ℝ}
    (ha : ∀ t ∈ J, 1 ≤ a*(2:ℝ)^t.1)
    (hn : ∀ t ∈ J, ((incidentLabels (gridLabels t) (F t)).card:ℝ) ≤ (a*(2:ℝ)^t.1)^2)
    (hH : ∀ t ∈ J, (H t:ℝ) ≤ a*(2:ℝ)^t.1) (hcap : ∀ t ∈ J, (K:ℝ) ≤ a*(2:ℝ)^t.1)
    (hplane : ∀ t ∈ J, ∀ z, ∀ e ∈ F t z,
      (carried (incidentLabels (gridLabels t) (F t)) true (motion true e.1 e.2)).card ≤ H t)
    (hlabels : ∀ t ∈ J, incidentLabels (gridLabels t) (F t) ⊆ U t ∪ ((Y t ∪ V t) ∪ B t))
    (hcoh : familyWeight J F ≤ familyWeight J
      (fun t z => (F t z).filter (fun e => e.1 ∉ U t ∧ e.2 ∉ U t))+D) :
    ∃ G : GridTag → Circle → Finset Link, (∀ t z, G t z ⊆ F t z) ∧
      (∀ t ∈ J, (incidentLabels (gridLabels t) (G t)).card ≤ 2*(B t).card) ∧
      familyWeight J F ≤ familyWeight J G+D+
        (20*(8*(C:ℝ)+7))*a*((∑ t ∈ J, ((Y t).card:ℝ))+(∑ t ∈ J, ((V t).card:ℝ))) := by
  classical
  let F' := fun t z => (F t z).filter (fun e => e.1 ∉ U t ∧ e.2 ∉ U t)
  let s := fun t : GridTag => (2:ℝ)^t.1
  have hsub (t : GridTag) (z : Circle) : F' t z ⊆ F t z := Finset.filter_subset ..
  have hmon (t : GridTag) :
      incidentLabels (gridLabels t) (F' t) ⊆ incidentLabels (gridLabels t) (F t) :=
    incidentLabels_mono (hsub t)
  have hlocal (t : GridTag) (ht : t ∈ J) (z : Circle) (e : Link) (he : e ∈ F' t z) :
      s t/8 ≤ span e ∧
        (carried (incidentLabels (gridLabels t) (F' t)) true (motion true e.1 e.2)).card ≤ H t := by
    have he₁ := hsub t z he
    have he₂ := hF t ht z he₁
    exact ⟨(gridTag_spec (Finset.mem_filter.mp he₂).2).2.1,
      (Finset.card_le_card (carried_mono (hmon t) ..)).trans (hplane t ht z e he₁)⟩
  have hcover (t : GridTag) (ht : t ∈ J) :
      incidentLabels (gridLabels t) (F' t) ⊆ (Y t ∪ V t) ∪ B t := by
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := Finset.mem_sdiff.mp (incidentLabels_without (F t) hr)
    exact (Finset.mem_union.mp (hlabels t ht hr₁)).resolve_left hr₂
  obtain ⟨G,hG,hcard,hcost⟩ := finish_family hC A hs J gridLabels Y V B F' (fun _ => a) s
    H (fun _ => K) (fun t ht => gridLabels_sub (hJ ht)) (fun _ _ => hK)
    (fun t ht z => MotionIncidence.ready_subset (hE z)
      ((hsub t z).trans ((hF t ht z).trans (gridPart_sub A E t z))))
    (fun t ht z _ he => gridPart_endpoints (hF t ht z (hsub t z he)))
    (fun _ _ => by dsimp [s]; positivity) ha
    (fun t ht => (Nat.cast_le.mpr (Finset.card_le_card (hmon t))).trans (hn t ht))
    hH hcap hlocal hcover
  refine ⟨G,fun t z => (hG t z).trans (hsub t z),hcard,?_⟩
  change familyWeight J F ≤ familyWeight J F'+D at hcoh
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hcost
  linarith only [hcoh,hcost]
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_disjoint_union {ι : Type*} (I : Finset ι) (Q : Finset Link)
    (F : ι → Circle → Finset Link) (hF : ∀ i ∈ I, ∀ z, F i z ⊆ Q)
    (hdis : ∀ z, (I : Set ι).PairwiseDisjoint fun i => F i z) :
    familyWeight I F = ∑ i ∈ I, weight (F i) := by
  classical
  let v := fun i z => ((F i z).card:ℝ)
  have hb : ∀ i ∈ I, Bnd (v i) := fun i hi => Bnd.count (hF i hi)
  change angleMean.val (fun z => ((I.biUnion (fun i => F i z)).card:ℝ)) =
    ∑ i ∈ I, angleMean.val (v i)
  rw [← angleMean.sum I v hb]
  apply congrArg angleMean.val
  funext z
  change ((I.biUnion (fun i => F i z)).card:ℝ) = ∑ i ∈ I, ((F i z).card:ℝ)
  exact_mod_cast Finset.card_biUnion (hdis z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLevelFamily_disjoint {A : Finset Plane} {E : Circle → Finset Link}
    (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z) (N : ℕ) (I : Finset ℕ) (z : Circle) :
    (I : Set ℕ).PairwiseDisjoint fun i => gridLevelFamily J F N i z := by
  classical
  intro i _ j _ hn
  apply Finset.disjoint_left.mpr
  intro e he₁ he₂
  obtain ⟨t,ht,he₁⟩ := Finset.mem_biUnion.mp he₁
  obtain ⟨s,hs,he₂⟩ := Finset.mem_biUnion.mp he₂
  obtain ⟨ht,hi⟩ := Finset.mem_filter.mp ht
  obtain ⟨hs,hj⟩ := Finset.mem_filter.mp hs
  have h₁ := (Finset.mem_filter.mp (hF t ht z he₁)).2
  have h₂ := (Finset.mem_filter.mp (hF s hs z he₂)).2
  have he := Option.some.inj (h₁.symm.trans h₂)
  exact hn (hi.symm.trans (he.symm ▸ hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLevelFamily_prefix {A : Finset Plane} {E : Circle → Finset Link}
    (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z) (N i : ℕ)
    (hN : ∀ t ∈ J, t.1 ≤ N) (hi : i ≤ N) (z : Circle) :
    (Finset.range (N-i+1)).biUnion (fun j => gridLevelFamily J F N j z) =
      (J.biUnion (fun t => F t z)).filter (fun e => (2:ℝ)^i/8 ≤ span e) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨ht,heq⟩ := Finset.mem_filter.mp ht
    have hNt := hN t ht
    have hj' := Finset.mem_range.mp hj
    have hi' : i ≤ t.1 := by omega
    have htag := (gridTag_spec (Finset.mem_filter.mp (hF t ht z he)).2).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t,ht,he⟩,
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi') (by norm_num)).trans htag⟩
  intro he
  obtain ⟨he,hspan⟩ := Finset.mem_filter.mp he
  obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
  have htag := (gridTag_spec (Finset.mem_filter.mp (hF t ht z he)).2).2.2.1
  have hlev : i ≤ t.1 := by
    by_contra! hh
    have hp : (2:ℝ)^(t.1+1) ≤ 2^i := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hp
    nlinarith only [hspan,htag,hp]
  have hNt := hN t ht
  exact Finset.mem_biUnion.mpr ⟨N-t.1,Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩,he⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frozenReflectionWeight_cutoff {A : Finset Plane} {E : Circle → Finset Link}
    (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (N i : ℕ) (hN : ∀ t ∈ J, t.1 ≤ N) (hi : i ≤ N)
    (S : Finset Circle) (r : Label) :
    (∑ c ∈ S, frozenReflectionWeight J F N r (N-i+1) c) =
      weight (fun z => ((J.biUnion (fun t => F t z)).filter
        (fun e => (2:ℝ)^i/8 ≤ span e ∧ Touch e r ∧ reflectionClass e ∈ S))) := by
  classical
  let K := Finset.range (N-i+1)
  let P := gridLevelFamily J F N
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let V := fun j c z => (P j z).filter (fun e => (e.1 = r ∨ e.2 = r) ∧ reflectionClass e = c)
  let W := fun j z => (P j z).filter (fun e => Touch e r ∧ reflectionClass e ∈ S)
  have hP (j : ℕ) (z : Circle) : P j z ⊆ Q := by
    apply gridLevelFamily_cap J F N (A ×ˢ A)
    intro t ht z' e he
    exact (hE z').1.sub (gridPart_sub A E t z' (hF t ht z' he))
  have hclass (j : ℕ) : (∑ c ∈ S, weight (V j c)) = weight (W j) := by
    have hdis (z : Circle) : (S : Set Circle).PairwiseDisjoint fun c => V j c z := by
      intro c _ d _ hn
      apply Finset.disjoint_left.mpr
      intro e hc hd
      exact hn ((Finset.mem_filter.mp hc).2.2.symm.trans (Finset.mem_filter.mp hd).2.2)
    rw [← weight_disjoint_union S Q (V j) (fun _ _ z => (Finset.filter_subset ..).trans (hP j z)) hdis]
    unfold familyWeight
    apply congrArg weight
    funext z
    ext e
    constructor
    · intro he
      obtain ⟨c,hc,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨he,hr,hc'⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr
        ⟨he,hr.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),hc'.symm ▸ hc⟩
    intro he
    obtain ⟨he,hr,hc⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨_,hc,Finset.mem_filter.mpr
      ⟨he,hr.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),rfl⟩⟩
  have hdis (z : Circle) : (K : Set ℕ).PairwiseDisjoint fun j => W j z := by
    intro a ha b hb hn
    exact (gridLevelFamily_disjoint J F hF N K z ha hb hn).mono
      (Finset.filter_subset ..) (Finset.filter_subset ..)
  change (∑ c ∈ S, ∑ j ∈ K, weight (V j c)) = _
  rw [Finset.sum_comm]
  simp_rw [hclass]
  rw [← weight_disjoint_union K Q W (fun j _ z => (Finset.filter_subset ..).trans (hP j z)) hdis]
  unfold familyWeight
  apply congrArg weight
  funext z
  have hp := gridLevelFamily_prefix J F hF N i hN hi z
  have he : (K.biUnion (fun j => W j z)) =
      (K.biUnion (fun j => P j z)).filter (fun e => Touch e r ∧ reflectionClass e ∈ S) := by
    ext e
    constructor
    · intro he
      obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,hj,he⟩,ht⟩
    intro he
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨he,ht⟩⟩
  rw [he]
  change ((Finset.range (N-i+1)).biUnion (fun j => gridLevelFamily J F N j z)).filter _ = _
  rw [hp]
  ext e
  simp only [Finset.mem_filter,and_assoc]
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frozen_grid_motion_witnesses (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (N i : ℕ) (hN : ∀ t ∈ J, t.1 ≤ N) (hi : i ≤ N)
    (I : Finset Motion) (r : Label) {δ : ℝ} (hδ : 0 ≤ δ)
    (hoff : weight (LocalList.incidentFar (fun z => J.biUnion (fun t => F t z)) I ((2:ℝ)^i/8) r) < δ)
    (hactive : 3*δ ≤ total (((A ×ˢ A) ×ˢ (A ×ˢ A)).image reflectionClass)
      (frozenReflectionWeight J F N r) (N-i+1)) :
    (∃ f ∈ I, Carries true f r) ∧
      ((¬ ∃ c, Coherent (((A ×ˢ A) ×ˢ (A ×ˢ A)).image reflectionClass)
          (frozenReflectionWeight J F N r) δ (N-i+1) c) →
        ∃ f ∈ I, ∃ g ∈ I, Carries true f r ∧ Carries true g r ∧
          f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ)) := by
  classical
  let G := fun z => J.biUnion (fun t => F t z)
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let C := Q.image reflectionClass
  let w := frozenReflectionWeight J F N r
  let k := N-i+1
  let d := (2:ℝ)^i/8
  have hG (z : Circle) : Ready (A ×ˢ A) z (G z) := by
    apply MotionIncidence.ready_subset (hE z)
    intro e he
    obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
    exact gridPart_sub A E t z (hF t ht z he)
  have hmem {z : Circle} {e : Link} (he : e ∈ G z) : reflectionClass e ∈ C :=
    Finset.mem_image_of_mem _ ((hG z).1.sub he)
  have htot : total C w k = weight (incidentAbove G d r) := by
    change (∑ c ∈ C, w k c) = _
    rw [frozenReflectionWeight_cutoff J F hE hF N i hN hi C r]
    apply congrArg weight
    funext z
    ext e
    simp only [incidentAbove,Finset.mem_filter,d]
    exact ⟨fun ⟨he,hspan,ht,_⟩ => ⟨he,ht,hspan⟩,fun ⟨he,ht,hspan⟩ => ⟨he,hspan,ht,hmem he⟩⟩
  have hact : δ ≤ weight (incidentAbove G d r) := by
    rw [← htot]
    linarith only [hactive,hδ]
  obtain ⟨hh,hv⟩ := graph_detection A hs G hG I r d δ hoff hact
  refine ⟨hh,fun hvar => hv ?_⟩
  intro c
  have ho : δ ≤ outside C w k (c^2) := by
    by_cases hc : c^2 ∈ C
    · exact le_of_not_gt (fun hlt => hvar ⟨c^2,hc,hactive,hlt⟩)
    rw [outside,Finset.erase_eq_of_notMem hc]
    exact hact.trans_eq htot.symm
  have heq : outside C w k (c^2) =
      weight (fun z => (incidentAbove G d r z).filter (fun e =>
        (reflection r e).1 ≠ c ∧ ((reflection r e).1:ℂ) ≠ -(c:ℂ))) := by
    change (∑ x ∈ C.erase (c^2), w k x) = _
    rw [frozenReflectionWeight_cutoff J F hE hF N i hN hi (C.erase (c^2)) r]
    apply congrArg weight
    funext z
    ext e
    simp only [incidentAbove,Finset.mem_filter,and_assoc,d]
    have hclass (he : e ∈ G z) (ht : Touch e r) :
        reflectionClass e ∈ C.erase (c^2) ↔
          (reflection r e).1 ≠ c ∧ ((reflection r e).1:ℂ) ≠ -(c:ℂ) := by
      have hm := reflectionClass_at ((hG z).matches hs he) ht
      rw [Finset.mem_erase,and_iff_left (hmem he),hm]
      exact (not_congr (phase_class_eq (u:=(reflection r e).1) (v:=c))).trans not_or
    constructor
    · rintro ⟨he,hspan,ht,hc⟩
      exact ⟨he,ht,hspan,(hclass he ht).mp hc⟩
    rintro ⟨he,ht,hspan,hc⟩
    exact ⟨he,hspan,ht,(hclass he ht).mpr hc⟩
  rwa [← heq]
end Diameter100.Iteration
namespace Diameter100.Klein
open scoped Classical ComplexConjugate
open MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ESIntersectionBound (C : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ S : Finset Label, S.card ≤ m^2 → Regular S m →
    ∀ P : Finset (Fin 3 → ℝ), OMA.RichOn P S 2 → P.card ≤ C*m^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ESIntersectionBound.intersection_bound {C : ℕ} (hC : ESIntersectionBound C) :
    IntersectionBound (C+1) := by
  classical
  intro m hm S hS hreg
  let M := motionList S false 2
  let U := M.filter (fun g => g.1 ≠ 1)
  let V := M.filter (fun g => g.1 = 1)
  let P := U.image position
  have hr (g : Motion) (hg : g ∈ M) : 2 ≤ (carried S false g).card := by
    exact_mod_cast (mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mp hg
  have hp : OMA.RichOn P S 2 := OMA.rich_on_of_height S P 2 (by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hg,hn⟩ := Finset.mem_filter.mp hg
    exact ⟨carried S false g,Finset.filter_subset ..,hr g hg,
      fun a ha => incident_of_carries hn (mem_carried.mp ha).2⟩)
  have hcardU : U.card ≤ C*m^3 := by
    have he : P.card = U.card := Finset.card_image_of_injOn (fun _ hg _ hf he =>
      position_inj (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hf).2 he)
    exact he ▸ hC m hm S hS hreg P hp
  have hcardV : V.card ≤ S.card := by
    have h := parallel_sum S false 1 V (fun _ hg => (Finset.mem_filter.mp hg).2)
    have he (g : Motion) (hg : g ∈ V) : 1 ≤ (carried S false g).card :=
      (by decide : 1 ≤ 2).trans (hr g (Finset.mem_filter.mp hg).1)
    have hV : V.card ≤ ∑ g ∈ V, (carried S false g).card := by
      simpa using Finset.sum_le_sum he
    exact hV.trans h
  have hsum : V.card+U.card = M.card := Finset.card_filter_add_card_filter_not (s:=M) (fun g => g.1 = 1)
  have hm' : m^2 ≤ m^3 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  calc
    _ = V.card+U.card := hsum.symm
    _ ≤ S.card+C*m^3 := Nat.add_le_add hcardV hcardU
    _ ≤ m^3+C*m^3 := Nat.add_le_add_right (hS.trans hm') _
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_affine_plane_cap_of_carried {S T : Finset Label} {m : ℕ}
    (hS : ∀ g, (carried S true g).card ≤ m) (hT : T ⊆ S)
    (a b c d : ℝ) (h : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0))
    (hplane : ∀ r ∈ T, ∀ t : ℝ, a*t+b*((OMA.esLine r.1 r.2).coords t 1)+
      c*((OMA.esLine r.1 r.2).coords t 2)+d=0) : T.card ≤ m := by
  classical
  rcases T.eq_empty_or_nonempty with rfl|⟨r₀,hr₀⟩
  · simp
  let u : ℂ := ⟨b,-c⟩
  let offset : ℂ := ⟨d,a⟩
  have hz (r : Label) (hr : r ∈ T) :
      b*(r.1 0+r.2 0)+c*(r.1 1+r.2 1)+d=0 := by
    simpa [OMA.ESLine.coords,OMA.esLine] using hplane r hr 0
  have hd (r : Label) (hr : r ∈ T) :
      a+b*(r.2 1-r.1 1)+c*(r.1 0-r.2 0)=0 := by
    have hh := hplane r hr 1
    change a*1+b*(r.1 0+r.2 0+1*(r.2 1-r.1 1))+
      c*(r.1 1+r.2 1+1*(r.1 0-r.2 0))+d=0 at hh
    nlinarith only [hh,hz r hr]
  have hu : u ≠ 0 := by
    intro he
    have hb : b=0 := congrArg Complex.re he
    have hc : -c=0 := congrArg Complex.im he
    have hc' : c=0 := by linarith
    have ha₀ := hd r₀ hr₀
    have hd₀ := hz r₀ hr₀
    rw [hb,hc',zero_mul,zero_mul,add_zero,add_zero] at ha₀
    rw [hb,hc',zero_mul,zero_mul,zero_add,zero_add] at hd₀
    exact h ⟨ha₀,hb,hc',hd₀⟩
  have hnorm : ‖-(conj u)/u‖=1 := by
    rw [norm_div,norm_neg,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hu)]
  let g : Motion := (asUnit (-(conj u)/u) hnorm,-offset/u)
  apply (Finset.card_le_card (t:=carried S true g) ?_).trans (hS g)
  intro r hr
  apply mem_carried.mpr
  refine ⟨hT hr,?_⟩
  have he : u*tgt r = -(conj (u*src r))-offset := by
    apply Complex.ext
    · simp only [u,offset,Complex.mul_re,Complex.sub_re,Complex.neg_re,Complex.conj_re,
        src,tgt,source_re,source_im]
      nlinarith only [hz r hr]
    simp only [u,offset,Complex.mul_im,Complex.sub_im,Complex.neg_im,Complex.conj_im,
      src,tgt,source_re,source_im]
    nlinarith only [hd r hr]
  change (-(conj u)/u)*conj (src r)+(-offset/u)=tgt r
  apply mul_left_cancel₀ hu
  calc
    _ = -(conj u*conj (src r))-offset := by
      field_simp
      ring
    _ = _ := by rw [he,map_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_affine_plane_cap {S T : Finset Label} {m : ℕ} (hS : Regular S m) (hT : T ⊆ S)
    (a b c d : ℝ) (h : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0))
    (hplane : ∀ r ∈ T, ∀ t : ℝ, a*t+b*((OMA.esLine r.1 r.2).coords t 1)+
      c*((OMA.esLine r.1 r.2).coords t 2)+d=0) : T.card ≤ m :=
  es_affine_plane_cap_of_carried hS.1 hT a b c d h hplane
end Diameter100.Klein
namespace Diameter100.Klein
open Module Submodule
open MotionIncidence
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_span_ruling {a b c : Label}
    (hab : form (point a) (point b) ≠ 0) (hac : form (point a) (point c) ≠ 0)
    (hbc : form (point b) (point c) ≠ 0) :
    Ruling (Submodule.span ℝ (Set.range (![point a,point b,point c] : Fin 3 → Space))) := by
  let v : Fin 3 → Space := ![point a,point b,point c]
  let W := Submodule.span ℝ (Set.range v)
  have hv : LinearIndependent ℝ v := triple_independent hab hac hbc
  have hdim : finrank ℝ W = 3 := by simpa only [Fintype.card_fin] using finrank_span_eq_card hv
  refine ⟨hdim,?_⟩
  let B := Basis.span hv
  have hrefl : (form.restrict W).IsRefl := fun x y h => (form_symm y x).trans h
  apply hrefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  let f := fun i => B.repr x i
  have hsum : ∑ i : Fin 3, f i • v i = (x:Space) := by
    have he := congrArg (fun z : W => (z:Space)) (B.sum_repr x)
    simpa only [Submodule.coe_sum,Submodule.coe_smul,B,Basis.coe_span_apply] using he
  have hform (i : Fin 3) : form (v i) (x:Space) = 0 := by
    have he := hx (B i)
    change form (x:Space) ((B i):Space) = 0 at he
    rw [show ((B i):Space) = v i from Basis.coe_span_apply hv i] at he
    exact (form_symm _ _).trans he
  let u := form (point a) (point b)
  let w := form (point a) (point c)
  let z := form (point b) (point c)
  have htail (i : Fin 3) : form (v i) (∑ j : Fin 3, f j • v j) = 0 := hsum.symm ▸ hform i
  have h₀ : f 1*u+f 2*w=0 := by simpa [v,u,w,Fin.sum_univ_three,null] using htail 0
  have h₁ : f 0*u+f 2*z=0 := by
    simpa [v,u,z,Fin.sum_univ_three,null,form_symm (point b) (point a)] using htail 1
  have h₂ : f 0*w+f 1*z=0 := by
    simpa [v,w,z,Fin.sum_univ_three,null,form_symm (point c) (point a),
      form_symm (point c) (point b)] using htail 2
  have he : f 0*(2*u*w)=0 := by linear_combination w*h₁+u*h₂-z*h₀
  have hf₀ := (mul_eq_zero.mp he).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) hab) hac)
  rw [hf₀,zero_mul,zero_add] at h₁ h₂
  have hf₁ := (mul_eq_zero.mp h₂).resolve_right hbc
  have hf₂ := (mul_eq_zero.mp h₁).resolve_right hbc
  apply Subtype.ext
  change (x:Space) = 0
  rw [← hsum]
  simp [Fin.sum_univ_three,hf₀,hf₁,hf₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_skew_of_finrank_le_three {S T : Finset Label} {m : ℕ}
    (hS : Regular S m) (hT : T ⊆ S) (hm : 2 ≤ m)
    (W : Submodule ℝ Space) (hd : finrank ℝ W ≤ 3) (hW : ∀ r ∈ T, point r ∈ W)
    (hskew : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → form (point r) (point s) ≠ 0) : T.card ≤ m := by
  by_cases hsmall : T.card ≤ 2
  · exact hsmall.trans hm
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (lt_of_not_ge hsmall)
  let V := Submodule.span ℝ (Set.range (![point a,point b,point c] : Fin 3 → Space))
  have hV : Ruling V := triple_span_ruling (hskew a ha b hb hab) (hskew a ha c hc hac) (hskew b hb c hc hbc)
  have hle : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hW a ha
    · exact hW b hb
    exact hW c hc
  have he : V = W := Submodule.eq_of_le_of_finrank_le hle (hd.trans_eq hV.dim.symm)
  exact hS.2 W (he ▸ hV) T hT hW
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def esPlucker (l : OMA.ESLine) : Space :=
  ![1,l.u,l.v,-l.x,-l.y,l.x*l.v-l.y*l.u]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fromESPlucker (x : Space) : Space :=
  ![x 0, (x 2-x 3)/2, -(x 1+x 4)/2, -(x 2+x 3)/2, (x 1-x 4)/2, x 5]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fromESPlucker_point (r : Label) :
    fromESPlucker (esPlucker (OMA.esLine r.1 r.2)) = point r := by
  funext j
  fin_cases j <;>
    simp [fromESPlucker,esPlucker,OMA.esLine,point,src,tgt,source_re,source_im,Complex.normSq_apply] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esPlucker_pair_form (x y : Space) :
    form (fromESPlucker x) (fromESPlucker y) =
      x 0*y 5 + x 5*y 0 - x 1*y 4 - x 4*y 1 + x 2*y 3 + x 3*y 2 := by
  simp [fromESPlucker,form_apply,pairValue]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bivector (v w : Fin 4 → ℝ) : Space :=
  ![v 0*w 1-v 1*w 0,v 0*w 2-v 2*w 0,v 0*w 3-v 3*w 0,
    v 1*w 2-v 2*w 1,v 1*w 3-v 3*w 1,v 2*w 3-v 3*w 2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esPlucker_bivector (l : OMA.ESLine) :
    esPlucker l = bivector (![1,0,l.x,l.y]) (![0,1,l.u,l.v]) := by
  funext i
  fin_cases i <;> simp [esPlucker,bivector]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fromESPluckerLinear : Space →ₗ[ℝ] Space where
  toFun := fromESPlucker
  map_add' x y := by
    funext i
    fin_cases i <;> simp [fromESPlucker] <;> ring
  map_smul' t x := by
    funext i
    fin_cases i <;> simp [fromESPlucker] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fromESPlucker_quadratic (a b c d : Fin 4 → ℝ) (s t : ℝ) :
    fromESPlucker (bivector (s • a+t • b) (s • c+t • d)) =
      s^2 • fromESPlucker (bivector a c)+
      (s*t) • fromESPlucker (bivector a d+bivector b c)+
      t^2 • fromESPlucker (bivector b d) := by
  funext i
  fin_cases i <;> simp [fromESPlucker,bivector] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_regulus_ruling_cap {S T : Finset Label} {m : ℕ}
    (hS : Regular S m) (hT : T ⊆ S) (hm : 2 ≤ m)
    (a b c d : Fin 4 → ℝ)
    (hparam : ∀ r ∈ T, ∃ s t scale : ℝ,
      esPlucker (OMA.esLine r.1 r.2) = scale • bivector (s • a+t • b) (s • c+t • d))
    (hskew : ∀ r ∈ T, ∀ q ∈ T, r ≠ q → form (point r) (point q) ≠ 0) :
    T.card ≤ m := by
  classical
  let u := fromESPlucker (bivector a c)
  let v := fromESPlucker (bivector a d+bivector b c)
  let w := fromESPlucker (bivector b d)
  let K : Finset Space := {u,v,w}
  let W := Submodule.span ℝ (K : Set Space)
  have hcard : K.card ≤ 3 := calc
    _ ≤ ({v,w} : Finset Space).card+1 := Finset.card_insert_le ..
    _ ≤ (({w} : Finset Space).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le ..) _
    _ = _ := by simp
  apply card_skew_of_finrank_le_three hS hT hm W ((finrank_span_finset_le_card K).trans hcard) ?_ hskew
  intro r hr
  obtain ⟨s,t,scale,he⟩ := hparam r hr
  rw [← fromESPlucker_point,he]
  change fromESPluckerLinear (scale • bivector (s • a+t • b) (s • c+t • d)) ∈ W
  rw [map_smul]
  apply W.smul_mem
  change fromESPlucker (bivector (s • a+t • b) (s • c+t • d)) ∈ W
  rw [fromESPlucker_quadratic]
  have hu : u ∈ W := Submodule.subset_span (by simp [K])
  have hv : v ∈ W := Submodule.subset_span (by simp [K])
  have hw : w ∈ W := Submodule.subset_span (by simp [K])
  exact W.add_mem (W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv)) (W.smul_mem _ hw)
end Diameter100.Klein
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frozen_weak_old_witnesses (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (N i b : ℕ) (hN : ∀ t ∈ J, t.1 ≤ N) (hi : i ≤ N) (I : Finset Motion) (r : Label)
    {δ : ℝ} (hδ : 0 < δ)
    (hoff : weight (LocalList.incidentFar (fun z => J.biUnion (fun t => F t z)) I ((2:ℝ)^(i+b)/8) r) < δ) :
    let C := ((A ×ˢ A) ×ˢ (A ×ˢ A)).image reflectionClass
    let w := frozenReflectionWeight J F N r
    let k := N-i+1
    3*δ ≤ total C w k →
    state C w δ k = state C w δ (k-b) →
    (∃ f ∈ I, Carries true f r) ∧
      ((¬ ∃ c, Coherent C w δ k c) → ∃ f ∈ I, ∃ g ∈ I, Carries true f r ∧
        Carries true g r ∧ f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ)) := by
  classical
  let C := ((A ×ˢ A) ×ˢ (A ×ˢ A)).image reflectionClass
  let w := frozenReflectionWeight J F N r
  let k := N-i+1
  change 3*δ ≤ total C w k → state C w δ k = state C w δ (k-b) → _
  intro hact hold
  have hnot : state C w δ k ≠ 0 := by
    unfold state
    rw [ite_eq_right (not_lt.mpr hact)]
    split_ifs <;> decide
  have hact' : 3*δ ≤ total C w (k-b) := by
    by_contra! hh
    exact hnot (hold.trans (by simp only [state,ite_eq_left hh]))
  have hi' : i+b ≤ N := by
    by_contra! hh
    have he : k-b = 0 := by dsimp [k]; omega
    rw [he] at hact'
    have hz : total C w 0 = 0 := by simp [total,w,frozenReflectionWeight,cumulative]
    rw [hz] at hact'
    linarith
  have hk : k-b = N-(i+b)+1 := by dsimp [k]; omega
  have ⟨hfound,hvaried⟩ := frozen_grid_motion_witnesses A hs E hE J F hF N (i+b) hN hi' I r
    hδ.le hoff (hk ▸ hact')
  refine ⟨hfound,fun hv => hvaried ?_⟩
  change ¬ ∃ c, Coherent C w δ k c at hv
  intro he'
  have he : ∃ c, Coherent C w δ (k-b) c := hk.symm ▸ he'
  have h₁ : state C w δ (k-b) = 1 := by simp [state,not_lt.mpr hact',he]
  have h₂ : state C w δ k = 2 := by simp [state,not_lt.mpr hact,hv]
  exact (by decide : (2:ℕ) ≠ 1) (h₂.symm.trans (hold.trans h₁))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frozen_strong_witnesses (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (N i : ℕ) (hN : ∀ t ∈ J, t.1 ≤ N) (hi : i ≤ N) (I : Finset Motion) (r : Label)
    {δ D : ℝ} (hδ : 0 ≤ δ)
    (hnear : ∀ z, ∀ e ∈ J.biUnion (fun t => F t z), Touch e r →
      (2:ℝ)^i/8 ≤ span e → span e < D → reflection r e ∈ I)
    (hoff : weight (LocalList.incidentFar (fun z => J.biUnion (fun t => F t z)) I D r) < δ) :
    let C := ((A ×ˢ A) ×ˢ (A ×ˢ A)).image reflectionClass
    let w := frozenReflectionWeight J F N r
    let k := N-i+1
    3*δ ≤ total C w k →
    (∃ f ∈ I, Carries true f r) ∧
      ((¬ ∃ c, Coherent C w δ k c) → ∃ f ∈ I, ∃ g ∈ I, Carries true f r ∧
        Carries true g r ∧ f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ)) := by
  classical
  let G := fun z => J.biUnion (fun t => F t z)
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  have hcap (z : Circle) : G z ⊆ Q := by
    intro e he
    obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
    exact (hE z).1.sub (gridPart_sub A E t z (hF t ht z he))
  have hmono (z : Circle) :
      LocalList.incidentFar G I ((2:ℝ)^i/8) r z ⊆ LocalList.incidentFar G I D r z := by
    intro e he
    obtain ⟨he,hr,hi,hn⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he,hr,le_of_not_gt (fun hh => hn (hnear z e he hr hi hh)),hn⟩
  have hbound (d : ℝ) (z : Circle) : LocalList.incidentFar G I d r z ⊆ Q :=
    (Finset.filter_subset ..).trans (hcap z)
  have hle : weight (LocalList.incidentFar G I ((2:ℝ)^i/8) r) ≤
      weight (LocalList.incidentFar G I D r) :=
    angleMean.mono (Bnd.count (hbound _)) (Bnd.count (hbound _)) (fun z =>
      Nat.cast_le.mpr (Finset.card_le_card (hmono z)))
  exact frozen_grid_motion_witnesses A hs E hE J F hF N i hN hi I r hδ (hle.trans_lt hoff)
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem densityGridBin_halves_of_before_cutoff {C K : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hs : Separated A) (hA : Maximal A) (hK : Contacts.ConicCap A K)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (G : Finset GridTag) (hG : G ⊆ gridTags A (graphLevels A))
    (i k q : ℕ) {L D a : ℝ} (hL : 1 ≤ L) (hlog : 1+Real.log A.card ≤ L)
    (hD : 128*(10*(8*(C:ℝ)+7)) ≤ D) (ha : 1 ≤ a)
    (hcap : ∀ t ∈ (densityGridBin A E G i k).cells,
      let d := Real.sqrt (((2*density A)*(1/2:ℝ)^i)*((2*density A)*(1/2:ℝ)^k))
      1 ≤ 2*d*(2:ℝ)^t.1 ∧ (K:ℝ) ≤ 2*d*(2:ℝ)^t.1) :
    let B := densityGridBin A E G i k
    let b := D*(A.card:ℝ)^2*density A*((7/8:ℝ)^i*(7/8:ℝ)^k)
    (∀ j, (2:ℝ)^j < L^2 → ∀ F, B.allowed F → CellSparse B.cells B.labels F j →
      ∃ F', B.allowed F' ∧ CellSparse B.cells B.labels F' (j+1) ∧
        familyWeight B.cells F ≤ familyWeight B.cells F'+b*(7/8:ℝ)^j*(a+j)^q) →
    B.Halves (7/8:ℝ) a b q := by
  classical
  let B := densityGridBin A E G i k
  let b := D*(A.card:ℝ)^2*density A*((7/8:ℝ)^i*(7/8:ℝ)^k)
  have hM := density_nonneg A
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ 128*(10*(8*(C:ℝ)+7))).trans hD
  have hb : 0 ≤ b := by dsimp [b]; positivity
  intro _ _ hstep j F hF hsp
  by_cases ht : (2:ℝ)^j < L^2
  · exact hstep j ht F hF hsp
  refine ⟨fun _ _ => ∅,fun _ _ => Finset.empty_subset _,?_,?_⟩
  · intro t _
    refine ⟨fun _ => Finset.empty_subset _,?_⟩
    simp [incidentLabels]
  have hem : B.cells.biUnion (fun _ => (∅ : Finset Link)) = ∅ := by
    ext e
    simp
  have hzero : familyWeight B.cells (fun _ _ => ∅) = 0 := by
    simp only [familyWeight,weight,hem,Finset.card_empty,Nat.cast_zero,angleMean.const]
  rw [hzero,zero_add]
  have hterm := densityGridBin_terminal hC A hs hA hK E hE G hG i k j F
    hF hsp hL hlog (le_of_not_gt ht) hcap
  have hpol : 1 ≤ (a+(j:ℝ))^q :=
    one_le_pow₀ (ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  apply hterm.trans
  calc
    _ = (128*(10*(8*(C:ℝ)+7)))*((A.card:ℝ)^2*density A*((7/8:ℝ)^i*(7/8:ℝ)^k))*(7/8:ℝ)^j := by ring
    _ ≤ b*(7/8:ℝ)^j := by
      let p := (A.card:ℝ)^2*density A*((7/8:ℝ)^i*(7/8:ℝ)^k)
      have hp : 0 ≤ p := by dsimp [p]; positivity
      have hb' : b = D*p := by dsimp [b,p]; ring
      rw [hb']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hp) (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hpol
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation Directions Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_prune_by_lists {C K : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hs : Separated A) (hK : Contacts.ConicCap A K)
    (E : Circle → Finset Link) {H B σ l₁ l₂ u v a δ : ℝ}
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hHB : H ≤ Real.sqrt σ*B) (hu : 0 ≤ u) (hv : 0 ≤ v) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a)
    (hE : ∀ z, Network (A ×ˢ A) z H (E z)) (J : Finset GridTag)
    (hJ : J ⊆ gridTags A (graphLevels A)) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (hsp : ∀ t ∈ J, ((incidentLabels (gridLabels t) (F t)).card:ℝ) ≤ σ*(gridLabels t).card)
    (g h : Shift) (hpair : ∀ t ∈ J, t.2.1 = (g,h)) (w N b : ℕ)
    (hN : ∀ t ∈ J, t.1 ≤ N) (I : GridTag → Finset Motion) (W : GridTag → Finset Label)
    (bound : GridTag → ℕ)
    (ha : ∀ t ∈ J, 1 ≤ a*(2:ℝ)^t.1)
    (hn : ∀ t ∈ J, ((incidentLabels (gridLabels t) (F t)).card:ℝ) ≤ (a*(2:ℝ)^t.1)^2)
    (hcap : ∀ t ∈ J, (K:ℝ) ≤ a*(2:ℝ)^t.1)
    (hbound : ∀ t ∈ J, (bound t:ℝ) ≤ a*(2:ℝ)^t.1)
    (hplane : ∀ t ∈ J, ∀ z, ∀ e ∈ F t z,
      (carried (incidentLabels (gridLabels t) (F t)) true (motion true e.1 e.2)).card ≤ bound t)
    (hcell : ∀ t ∈ J, depthStride w < t.1 ∧
      l₁*(2:ℝ)^t.1 ≤ t.2.2.1.card ∧ (t.2.2.1.card:ℝ) ≤ u*(2:ℝ)^t.1 ∧
      l₂*(2:ℝ)^t.1 ≤ t.2.2.2.card ∧ (t.2.2.2.card:ℝ) ≤ v*(2:ℝ)^t.1)
    (hangle : ∀ t ∈ J, ∀ r ∈ gridLabels t, r ∉ W t → (∃ f ∈ I t, Carries true f r) →
      LocalList.AngularGood t.2.2.1 g w (t.1-depthStride w) l₁ u B r.1 ∧
      LocalList.AngularGood t.2.2.2 h w (t.1-depthStride w) l₂ v B r.2)
    (hlevels : ∀ t ∈ J, ∀ r ∈ gridLabels t, r ∉ W t →
      (∃ f ∈ I t, ∃ k ∈ I t, Carries true f r ∧ Carries true k r ∧ f.1 ≠ k.1 ∧ (f.1:ℂ) ≠ -(k.1:ℂ)) →
      LocalList.LevelsGood t.2.2.1 g w t.1 l₁ r.1 ∧ LocalList.LevelsGood t.2.2.2 h w t.1 l₂ r.2)
    (hwitness : let classes := ((A ×ˢ A) ×ˢ (A ×ˢ A)).image reflectionClass
      let weights := frozenReflectionWeight J F N
      ∀ t ∈ J, ∀ r ∈ gridLabels t, r ∉ W t →
        let k := N-t.1+1
        3*δ ≤ total classes (weights r) k →
        state classes (weights r) δ (k-b) = state classes (weights r) δ k →
        (∃ f ∈ I t, Carries true f r) ∧
          ((¬ ∃ c, Coherent classes (weights r) δ k c) →
            ∃ f ∈ I t, ∃ d ∈ I t,
              Carries true f r ∧ Carries true d r ∧ f.1 ≠ d.1 ∧ (f.1:ℂ) ≠ -(d.1:ℂ))) :
    ∃ G : GridTag → Circle → Finset Link, (∀ t z, G t z ⊆ F t z) ∧
      (∀ t ∈ J, (incidentLabels (gridLabels t) (G t)).card ≤ 2*(W t).card) ∧
      familyWeight J F ≤ familyWeight J G+4*δ*(A.card:ℝ)^2+
        6*(A.card:ℝ)^2*(6000000*(1+Real.log w)^2)*Real.sqrt (u*v)*Real.sqrt (Real.sqrt σ)+
        (20*(8*(C:ℝ)+7))*a*((2:ℝ)*b*A.card^2+2*Real.sqrt σ*A.card^2*scaleLimit w) := by
  classical
  let labels := A ×ˢ A
  let classes := (labels ×ˢ labels).image reflectionClass
  let weights := frozenReflectionWeight J F N
  let f := fun r => state classes (weights r) δ
  let ix := fun t : GridTag => N-t.1+1
  let old := fun t r => f r (ix t-b) = f r (ix t)
  let coh := fun t r => ∃ c, Coherent classes (weights r) δ (ix t) c
  have hready (z : Circle) := (hE z).1
  have hcapF (t : GridTag) (ht : t ∈ J) (z : Circle) : F t z ⊆ labels ×ˢ labels :=
    (hF t ht z).trans ((gridPart_sub A E t z).trans (hready z).1.sub)
  obtain ⟨F',β,hF',hkeep,hprune⟩ := grid_prune_reflections labels J F hcapF N hδ
  let T := fun t => incidentLabels (gridLabels t) (F' t)
  let Y := fun t => (T t).filter (fun r => ¬ old t r)
  let U := fun t => (T t).filter (fun r => old t r ∧ r ∉ W t ∧ coh t r)
  let V := fun t => (T t).filter (fun r => old t r ∧ r ∉ W t ∧ ¬ coh t r)
  have hsubT (t : GridTag) : T t ⊆ gridLabels t := Finset.filter_subset ..
  have hspT (t : GridTag) (ht : t ∈ J) : ((T t).card:ℝ) ≤ σ*(gridLabels t).card :=
    (Nat.cast_le.mpr (Finset.card_le_card (incidentLabels_mono (hF' t)))).trans (hsp t ht)
  have hsubU (t : GridTag) : U t ⊆ T t := Finset.filter_subset ..
  have hsubV (t : GridTag) : V t ⊆ T t := Finset.filter_subset ..
  have hwit (t : GridTag) (ht : t ∈ J) (r : Label) (hr : r ∈ T t) (hnW : r ∉ W t) (hold : old t r) :
      (∃ f ∈ I t, Carries true f r) ∧ ((¬ coh t r) →
        ∃ f ∈ I t, ∃ d ∈ I t, Carries true f r ∧ Carries true d r ∧ f.1 ≠ d.1 ∧ (f.1:ℂ) ≠ -(d.1:ℂ)) := by
    obtain ⟨hlabel,z,e,he,hTouch⟩ := Finset.mem_filter.mp hr
    exact hwitness t ht r hlabel hnW (hkeep t ht z e he r
      (hTouch.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))).1 hold
  have hangular (t : GridTag) (ht : t ∈ J) (r : Label) (hr : r ∈ U t) :
      LocalList.AngularGood t.2.2.1 g w (t.1-depthStride w) l₁ u B r.1 ∧
      LocalList.AngularGood t.2.2.2 h w (t.1-depthStride w) l₂ v B r.2 := by
    obtain ⟨htR,hold,hnW,_⟩ := Finset.mem_filter.mp hr
    exact hangle t ht r (hsubT t htR) hnW (hwit t ht r htR hnW hold).1
  have hvaried (t : GridTag) (ht : t ∈ J) (r : Label) (hr : r ∈ V t) :
      LocalList.LevelsGood t.2.2.1 g w t.1 l₁ r.1 ∧ LocalList.LevelsGood t.2.2.2 h w t.1 l₂ r.2 := by
    obtain ⟨htR,hold,hnW,hvar⟩ := Finset.mem_filter.mp hr
    exact hlevels t ht r (hsubT t htR) hnW ((hwit t ht r htR hnW hold).2 hvar)
  have hcostU := grid_coherent_delete_of_cells A hs E hH hB hσ hσ₁ hHB hu hv hE J hJ F'
    (fun t ht z => (hF' t z).trans (hF t ht z)) U
    (fun t _ => (hsubU t).trans (hsubT t))
    (fun t ht => (Nat.cast_le.mpr (Finset.card_le_card (hsubU t))).trans (hspT t ht))
    β g h w hpair (fun t ht z e he r hr hTouch =>
      (hkeep t ht z e he r hTouch).2 (Finset.mem_filter.mp hr).2.2.2)
    (by
      intro side t ht r hr
      obtain ⟨hd,hl₁,hu₁,hl₂,hu₂⟩ := hcell t ht
      obtain ⟨hg,hh⟩ := hangular t ht r hr
      cases side
      · exact ⟨hd,hl₂,hu₂,hh⟩
      exact ⟨hd,hl₁,hu₁,hg⟩)
  have hy := grid_young_occurrences J Y hJ
    (fun t _ => (Finset.filter_subset _ _).trans (hsubT t)) g h hpair N b hN f
    (fun r => state_mono classes (weights r) δ (fun c _ => frozenReflectionWeight_mono J F N labels hcapF r c))
    (fun r k => by dsimp only [f,state]; split_ifs <;> decide)
    (fun _ _ _ hr => (Finset.mem_filter.mp hr).2)
  have hv' := grid_varied_occurrences J V hJ (fun t _ => (hsubV t).trans (hsubT t)) g h hpair hσ
    (fun t ht => (Nat.cast_le.mpr (Finset.card_le_card (hsubV t))).trans (hspT t ht)) w l₁ l₂
    (fun t ht r hr => ⟨(hcell t ht).2.1,(hvaried t ht r hr).1⟩)
    (fun t ht r hr => ⟨(hcell t ht).2.2.2.1,(hvaried t ht r hr).2⟩)
  obtain ⟨G,hG,hcard,hcost⟩ := finish_grid_after_coherent hC A hs hK E hready J hJ F'
    (fun t ht z => (hF' t z).trans (hF t ht z)) U Y V W bound ha
    (fun t ht => (Nat.cast_le.mpr (Finset.card_le_card (incidentLabels_mono (hF' t)))).trans (hn t ht))
    hbound hcap (fun t ht z e he => (Finset.card_le_card (carried_mono (incidentLabels_mono (hF' t)) ..)).trans
      (hplane t ht z e (hF' t z he))) (by
        intro t ht r hr
        change r ∈ T t at hr
        by_cases hold : old t r
        · by_cases hnW : r ∈ W t
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hnW)
          by_cases hc : coh t r
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hold,hnW,hc⟩)
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hr,hold,hnW,hc⟩)))
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hr,hold⟩)))) hcostU
  refine ⟨G,fun t z => (hG t z).trans (hF' t z),hcard,?_⟩
  have hy' : (∑ t ∈ J, ((Y t).card:ℝ)) ≤ (2:ℝ)*b*A.card^2 := by exact_mod_cast hy
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hy' hv') (show 0 ≤ (20*(8*(C:ℝ)+7))*a by positivity)
  change familyWeight J F ≤ familyWeight J F'+4*δ*((A ×ˢ A).card:ℝ) at hprune
  rw [Finset.card_product,Nat.cast_mul,← pow_two] at hprune
  linarith only [hprune,hcost,hsum]
end Diameter100.Iteration
namespace Diameter100.Propagation
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reflection_at {e : Link} {r : Label} (hm : Match e.1 e.2) (ht : Touch e r) :
    reflection r e = motion true e.1 e.2 := by
  have hsym : motion true e.2 e.1 = motion true e.1 e.2 := by
    obtain ⟨ha,hb⟩ := hm.carried_by true
    exact hb.motion ha (fun he => hm.1 (congrArg Prod.fst he.symm))
  change motion true (other e r) r = _
  rcases ht with rfl|rfl
  · simpa only [other,ite_true] using hsym
  simp [other,hm.ne.symm]
end Diameter100.Propagation
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation LocalList
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLabels_eq_block {A : Finset Plane} {t : GridTag} (ht : t ∈ gridTags A (graphLevels A))
    {g h : Shift} (hp : t.2.1 = (g,h)) {r : Label} (hr : r ∈ gridLabels t) :
    gridLabels t = block A g h r t.1 := by
  have hx := grid_coordinate_cell ht hp hr true
  have hy := grid_coordinate_cell ht hp hr false
  change cell A g t.1 (address g t.1 r.1) = t.2.2.1 at hx
  change cell A h t.1 (address h t.1 r.2) = t.2.2.2 at hy
  unfold gridLabels block
  rw [hx,hy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_recenter {A : Finset Plane} {g h : Shift} {r q : Label} {i : ℕ}
    (hr : r ∈ block A g h q i) : block A g h r i = block A g h q i := by
  have h := Finset.mem_product.mp hr
  have hg₁ := (Finset.mem_filter.mp h.1).2
  have hg₂ := (Finset.mem_filter.mp h.2).2
  unfold block
  rw [hg₁,hg₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_local_lists {C : ℕ} (hC : Klein.Balanced C) :
    ∃ P₀ : ℕ, ∀ (p K : ℕ), P₀ ≤ 2^p →
    ∀ (A : Finset Plane), Separated A → Maximal A → Contacts.ConicCap A K →
    ∀ (E : Circle → Finset Link) {H : ℝ}, 0 ≤ H → H ≤ (2:ℝ)^p →
    (∀ z, Network (A ×ˢ A) z H (E z)) → 4*density A ≤ (2:ℝ)^p →
    ∀ (J : Finset GridTag), J ⊆ gridTags A (graphLevels A) →
    ∀ (g h : Shift), (∀ t ∈ J, t.2.1 = (g,h)) →
    (∀ t ∈ J, 12*p ≤ t.1 ∧ K ≤ (2:ℕ)^p*2^t.1 ∧
      ((2:ℕ)^t.1)^2 ≤ ((2:ℕ)^p)^2*(gridLabels t).card) →
    ∃ (I : GridTag → Finset Motion) (W : GridTag → Finset Label),
      (∀ t ∈ J, (I t).card ≤ ((2:ℕ)^p)^16500*2^t.1 ∧ W t ⊆ gridLabels t ∧
        ((W t).card:ℝ) ≤ (gridLabels t).card/(2:ℝ)^p ∧
        ∀ r ∈ gridLabels t, r ∉ W t → weight (incidentFar E (I t) ((2:ℝ)^(t.1+4096*p)/8) r) ≤ 1/(2:ℝ)^p) ∧
      (∀ t ∈ J, ∀ r ∈ gridLabels t, ∀ j ∈ J, ∀ z, ∀ e ∈ gridPart A E j z, Touch e r →
        span e < (2:ℝ)^(t.1+4096*p)/8 →
        (2:ℕ)^(t.1-12*p) < (carried (gridLabels j) true (motion true e.1 e.2)).card → reflection r e ∈ I t) := by
  classical
  obtain ⟨P₀,hlist⟩ := LocalList.dyadic_list hC
  refine ⟨P₀,?_⟩
  intro p K hP A hs hA hK E H hH hHP hE hM J hJ g h hpair hcell
  have hone (t : GridTag) (ht : t ∈ J) :
      ∃ (I : Finset Motion) (W : Finset Label) (a : Label),
        a ∈ gridLabels t ∧ I.card ≤ ((2:ℕ)^p)^16500*2^t.1 ∧ W ⊆ gridLabels t ∧
        (W.card:ℝ) ≤ (gridLabels t).card/(2:ℝ)^p ∧
        (∀ r ∈ gridLabels t, r ∉ W → weight (incidentFar E I ((2:ℝ)^(t.1+4096*p)/8) r) ≤ 1/(2:ℝ)^p) ∧
        (∀ i ≤ t.1+4096*p, ∀ f, 2^(t.1-12*p) < (carried (block A g h a i) true f).card → f ∈ I) := by
    obtain ⟨hi,hKs,hcard⟩ := hcell t ht
    have hne : (gridLabels t).Nonempty := by
      apply Finset.card_pos.mp
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hcard
      exact (not_le_of_gt (by positivity : 0 < ((2:ℕ)^t.1)^2)) hcard
    obtain ⟨a,ha⟩ := hne
    have he := gridLabels_eq_block (hJ ht) (hpair t ht) ha
    obtain ⟨I,hI,hrich,W,hW,hWc,hw⟩ := hlist p t.1 K hP hi A g h a (gridLabels_sub (hJ ht) ha)
      hs hA hM (he ▸ hcard) hK hKs E H hH hHP hE
    exact ⟨I,W,a,ha,hI,he.symm ▸ hW,he.symm ▸ hWc,he.symm ▸ hw,hrich⟩
  choose I W a ha hI hW hWc hw hrich using hone
  let I' := fun t => if ht : t ∈ J then I t ht else ∅
  let W' := fun t => if ht : t ∈ J then W t ht else ∅
  refine ⟨I',W',?_,?_⟩
  · intro t ht
    simpa only [I',W',dite_eq_left ht] using And.intro (hI t ht) (And.intro (hW t ht) (And.intro (hWc t ht) (hw t ht)))
  intro t ht r hr j hj z e he hTouch hnear hstrong
  have hp : (2:ℝ)^j.1/8 ≤ span e := (gridTag_spec (Finset.mem_filter.mp he).2).2.1
  have hi : j.1 ≤ t.1+4096*p := by
    by_contra! hh
    have hle : (2:ℝ)^(t.1+4096*p) ≤ (2:ℝ)^j.1 :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh.le
    linarith only [hp,hnear,hle]
  let n := max t.1 j.1
  have hn : n ≤ t.1+4096*p := max_le (by omega) hi
  have h₁ : r ∈ block A g h (a t ht) n :=
    block_mono A g h (a t ht) (le_max_left ..) (gridLabels_eq_block (hJ ht) (hpair t ht) (ha t ht) ▸ hr)
  have hrj : r ∈ gridLabels j := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (gridPart_endpoints he)
    exact hTouch.elim (fun h => h.symm ▸ h₁) (fun h => h.symm ▸ h₂)
  have hsub : gridLabels j ⊆ block A g h (a t ht) n := calc
    _ = block A g h r j.1 := gridLabels_eq_block (hJ hj) (hpair j hj) hrj
    _ ⊆ block A g h r n := block_mono A g h r (le_max_right ..)
    _ = _ := block_recenter h₁
  have hm := (hE z).1.matches hs (gridPart_sub A E j z he)
  rw [reflection_at hm hTouch]
  simp only [I',dite_eq_left ht]
  exact hrich t ht n hn _ (hstrong.trans_le (Finset.card_le_card (carried_mono hsub ..)))
end Diameter100.Iteration
namespace Diameter100.LocalList
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidentFar_weight_mono {Q : Finset Link} {E F : Circle → Finset Link}
    (hE : ∀ z, E z ⊆ Q) (hF : ∀ z, F z ⊆ E z) (I : Finset Motion) (D : ℝ) (r : Label) :
    weight (incidentFar F I D r) ≤ weight (incidentFar E I D r) := by
  have hm (z : Circle) : incidentFar F I D r z ⊆ incidentFar E I D r z :=
    Finset.filter_subset_filter _ (hF z)
  exact angleMean.mono (Bnd.count (fun z => (hm z).trans ((Finset.filter_subset ..).trans (hE z))))
    (Bnd.count (fun z => (Finset.filter_subset ..).trans (hE z)))
    (fun z => Nat.cast_le.mpr (Finset.card_le_card (hm z)))
end Diameter100.LocalList

