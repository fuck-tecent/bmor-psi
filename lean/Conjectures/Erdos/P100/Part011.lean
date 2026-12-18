import Conjectures.Erdos.P100.Part010

namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_frozen_list_witnesses (A : Finset Plane) (hs : Separated A)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (J : Finset GridTag) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (N b : ℕ) (hN : ∀ t ∈ J, t.1 ≤ N) (I : GridTag → Finset Motion) (W : GridTag → Finset Label)
    (strong : Bool) {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ t ∈ J, ∀ r ∈ gridLabels t, r ∉ W t →
      weight (LocalList.incidentFar E (I t) ((2:ℝ)^(t.1+b)/8) r) < δ)
    (hnear : strong = true → ∀ t ∈ J, ∀ r ∈ gridLabels t, ∀ j ∈ J, ∀ z, ∀ e ∈ F j z,
      Touch e r → (2:ℝ)^t.1/8 ≤ span e → span e < (2:ℝ)^(t.1+b)/8 → reflection r e ∈ I t) :
    let classes := ((A ×ˢ A) ×ˢ (A ×ˢ A)).image reflectionClass
    let weights := frozenReflectionWeight J F N
    ∀ t ∈ J, ∀ r ∈ gridLabels t, r ∉ W t →
      let k := N-t.1+1
      3*δ ≤ total classes (weights r) k →
      state classes (weights r) δ (k-(if strong then 0 else b)) = state classes (weights r) δ k →
      (∃ f ∈ I t, Carries true f r) ∧
        ((¬ ∃ c, Coherent classes (weights r) δ k c) →
          ∃ f ∈ I t, ∃ d ∈ I t,
            Carries true f r ∧ Carries true d r ∧ f.1 ≠ d.1 ∧ (f.1:ℂ) ≠ -(d.1:ℂ)) := by
  classical
  let G := fun z => J.biUnion (fun j => F j z)
  have hsub (z : Circle) : G z ⊆ E z := by
    intro e he
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp he
    exact gridPart_sub A E j z (hF j hj z he)
  intro classes weights t ht r hr hW k hact hold
  have hf := (LocalList.incidentFar_weight_mono (fun z => (hE z).1.sub) hsub (I t)
    ((2:ℝ)^(t.1+b)/8) r).trans_lt (hfar t ht r hr hW)
  cases strong with
  | false =>
    exact frozen_weak_old_witnesses A hs E hE J F hF N t.1 b hN (hN t ht) (I t) r hδ hf hact hold.symm
  | true =>
    refine frozen_strong_witnesses A hs E hE J F hF N t.1 hN (hN t ht) (I t) r hδ.le ?_ hf hact
    intro z e he hTouch hlower hcut
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp he
    exact hnear rfl t ht r hr j hj z e he hTouch hlower hcut
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic Propagation Directions Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_halve_from_lists {C K : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hs : Separated A) (hK : Contacts.ConicCap A K)
    (E : Circle → Finset Link) {H B l₁ l₂ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hE : ∀ z, Network (A ×ˢ A) z H (E z))
    (J : Finset GridTag) (hJ : J ⊆ gridTags A (graphLevels A)) (F : GridTag → Circle → Finset Link)
    (hF : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (j : ℕ) (hsp : CellSparse J gridLabels F j)
    (g h : Shift) (hpair : ∀ t ∈ J, t.2.1 = (g,h)) (w N p : ℕ) (hN : ∀ t ∈ J, t.1 ≤ N)
    (I : GridTag → Finset Motion) (W : GridTag → Finset Label)
    (hW : ∀ t ∈ J, 8*(2^j*(W t).card) ≤ (gridLabels t).card)
    (hcell : ∀ t ∈ J, depthStride w < t.1 ∧
      l₁*(2:ℝ)^t.1 ≤ t.2.2.1.card ∧ (t.2.2.1.card:ℝ) ≤ (2*l₁)*(2:ℝ)^t.1 ∧
      l₂*(2:ℝ)^t.1 ≤ t.2.2.2.card ∧ (t.2.2.2.card:ℝ) ≤ (2*l₂)*(2:ℝ)^t.1)
    (hangle : ∀ t ∈ J, ∀ r ∈ gridLabels t, r ∉ W t → (∃ f ∈ I t, Carries true f r) →
      LocalList.AngularGood t.2.2.1 g w (t.1-depthStride w) l₁ (2*l₁) B r.1 ∧
      LocalList.AngularGood t.2.2.2 h w (t.1-depthStride w) l₂ (2*l₂) B r.2)
    (hlevels : ∀ t ∈ J, ∀ r ∈ gridLabels t, r ∉ W t →
      (∃ f ∈ I t, ∃ k ∈ I t, Carries true f r ∧ Carries true k r ∧ f.1 ≠ k.1 ∧ (f.1:ℂ) ≠ -(k.1:ℂ)) →
      LocalList.LevelsGood t.2.2.1 g w t.1 l₁ r.1 ∧ LocalList.LevelsGood t.2.2.2 h w t.1 l₂ r.2)
    (hnear : ∀ t ∈ J, ∀ r ∈ gridLabels t, ∀ t' ∈ J, ∀ z, ∀ e ∈ gridPart A E t' z, Touch e r →
      span e < (2:ℝ)^(t.1+4096*p)/8 →
      (2:ℕ)^(t.1-12*p) < (carried (gridLabels t') true (motion true e.1 e.2)).card → reflection r e ∈ I t) :
    let σ := (1/2:ℝ)^j
    let d := Real.sqrt (l₁*l₂)
    let b := 4096*p
    H ≤ Real.sqrt σ*B →
    (∀ t ∈ J, ∀ r ∈ gridLabels t, r ∉ W t →
      weight (LocalList.incidentFar E (I t) ((2:ℝ)^(t.1+b)/8) r) < d*σ) →
    (∀ t ∈ J, 1 ≤ 2*d*Real.sqrt σ*(2:ℝ)^t.1 ∧ (K:ℝ) ≤ 2*d*Real.sqrt σ*(2:ℝ)^t.1) →
    (∀ t ∈ J, ((2:ℕ)^(t.1-12*p):ℝ) < d*Real.sqrt σ*(2:ℝ)^t.1) →
    ∃ G : GridTag → Circle → Finset Link, (∀ t z, G t z ⊆ F t z) ∧
      CellSparse J gridLabels G (j+1) ∧
      familyWeight J F ≤ familyWeight J G+(A.card:ℝ)^2*d*Real.sqrt (Real.sqrt σ)*
        (8+24*(6000000*(1+Real.log w)^2)+(20*(8*(C:ℝ)+7))*(4*b+8*scaleLimit w)) := by
  classical
  let σ := (1/2:ℝ)^j
  let d := Real.sqrt (l₁*l₂)
  let b := 4096*p
  let rad := fun t : GridTag => (2:ℝ)^t.1
  let a := 2*d
  let a' := a*Real.sqrt σ
  let δ := d*σ
  let cap := fun (t : GridTag) (e : Link) => (carried (gridLabels t) true (motion true e.1 e.2)).card
  let rich := fun t e => d*Real.sqrt σ*rad t ≤ (cap t e:ℝ)
  let Weak := fun t z => (F t z).filter fun e => ¬ rich t e
  let Strong := fun t z => (F t z).filter (rich t)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd : 0 < d := Real.sqrt_pos.mpr (mul_pos hl₁ hl₂)
  have hδ : 0 < δ := mul_pos hd hσ
  have hrσ : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg _
  have hsr := Real.sq_sqrt hσ.le
  have hr₁ : Real.sqrt σ ≤ 1 := by simpa using Real.sqrt_le_sqrt hσ₁
  have hs₁ : σ ≤ Real.sqrt σ := by nlinarith only [hsr,mul_nonneg hrσ (sub_nonneg.mpr hr₁)]
  have hrq : Real.sqrt σ ≤ Real.sqrt (Real.sqrt σ) := Real.sqrt_le_sqrt hs₁
  have hsq := hs₁.trans hrq
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : 0 ≤ a' := mul_nonneg ha hrσ
  dsimp only
  intro hHB hfar hKcell hdepth
  have hWeak (t : GridTag) (z : Circle) : Weak t z ⊆ F t z := Finset.filter_subset ..
  have hStrong (t : GridTag) (z : Circle) : Strong t z ⊆ F t z := Finset.filter_subset ..
  have hsub (G : GridTag → Circle → Finset Link) (hG : ∀ t z, G t z ⊆ F t z) :
      ∀ t ∈ J, ∀ z, G t z ⊆ gridPart A E t z := fun t ht z => (hG t z).trans (hF t ht z)
  have hlabels (G : GridTag → Circle → Finset Link) (hG : ∀ t z, G t z ⊆ F t z) (t : GridTag) (ht : t ∈ J) :
      ((incidentLabels (gridLabels t) (G t)).card:ℝ) ≤ σ*(gridLabels t).card :=
    hsp.label_budget ht (incidentLabels_mono (hG t))
  have hnum (t : GridTag) (ht : t ∈ J) : ((gridLabels t).card:ℝ) ≤ (a*rad t)^2 := by
    obtain ⟨_,_,hu,_,hv⟩ := hcell t ht
    simp only [gridLabels,Finset.card_product,Nat.cast_mul]
    have hm := mul_le_mul hu hv (Nat.cast_nonneg _) (by positivity : 0 ≤ (2*l₁)*(2:ℝ)^t.1)
    refine hm.trans_eq ?_
    dsimp only [a,rad]
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hl₁.le hl₂.le)]
    ring
  have hsqWeak (t : GridTag) (ht : t ∈ J) :
      ((incidentLabels (gridLabels t) (Weak t)).card:ℝ) ≤ (a'*rad t)^2 := by
    apply (hlabels Weak hWeak t ht).trans
    calc
      _ ≤ σ*(a*rad t)^2 := mul_le_mul_of_nonneg_left (hnum t ht) hσ.le
      _ = _ := by simp only [a',mul_pow,Real.sq_sqrt hσ.le]; ring
  have hsqStrong (t : GridTag) (ht : t ∈ J) :
      ((incidentLabels (gridLabels t) (Strong t)).card:ℝ) ≤ (a*rad t)^2 :=
    (hlabels Strong hStrong t ht).trans ((mul_le_of_le_one_left (Nat.cast_nonneg _) hσ₁).trans (hnum t ht))
  have hc' (t : GridTag) : a'*rad t ≤ a*rad t := by
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hr₁) (by dsimp [rad]; positivity)
  let wc := fun t => ⌊a'*rad t⌋₊
  let sc := fun t : GridTag => min t.2.2.1.card t.2.2.2.card
  have hwc (t : GridTag) : (wc t:ℝ) ≤ a'*rad t := Nat.floor_le (by dsimp [rad]; positivity)
  have hsc (t : GridTag) (ht : t ∈ J) : (sc t:ℝ) ≤ a*rad t := by
    have h₁ : (sc t:ℝ) ≤ t.2.2.1.card := Nat.cast_le.mpr (min_le_left ..)
    have h₂ : (sc t:ℝ) ≤ t.2.2.2.card := Nat.cast_le.mpr (min_le_right ..)
    have hh : (sc t:ℝ)^2 ≤ (a*rad t)^2 := by
      rw [pow_two]
      apply (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      simpa only [gridLabels,Finset.card_product,Nat.cast_mul] using hnum t ht
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by dsimp [rad]; positivity) hh
  have hcarry (G : GridTag → Circle → Finset Link) (t : GridTag) (e : Link) :
      (carried (incidentLabels (gridLabels t) (G t)) true (motion true e.1 e.2)).card ≤ cap t e :=
    Finset.card_le_card (carried_mono (Finset.filter_subset ..) ..)
  have hpWeak (t : GridTag) (_ : t ∈ J) (z : Circle) (e : Link) (he : e ∈ Weak t z) :
      (carried (incidentLabels (gridLabels t) (Weak t)) true (motion true e.1 e.2)).card ≤ wc t := by
    apply (hcarry Weak t e).trans
    apply Nat.le_floor
    have hw := lt_of_not_ge (Finset.mem_filter.mp he).2
    change (cap t e:ℝ) < d*Real.sqrt σ*rad t at hw
    change (cap t e:ℝ) ≤ a'*rad t
    dsimp only [a',a]
    nlinarith only [hw,mul_nonneg (mul_nonneg hd.le hrσ) (show 0 ≤ rad t by dsimp [rad]; positivity)]
  have hpStrong (t : GridTag) (_ : t ∈ J) (z : Circle) (e : Link) (_ : e ∈ Strong t z) :
      (carried (incidentLabels (gridLabels t) (Strong t)) true (motion true e.1 e.2)).card ≤ sc t :=
    (hcarry Strong t e).trans (carried_card (Finset.Subset.refl (gridLabels t)) ..)
  have hWit := grid_frozen_list_witnesses A hs E (fun z => (hE z).1) J Weak (hsub Weak hWeak) N b hN I W
    false hδ hfar (fun hf => Bool.noConfusion hf)
  have hSit := grid_frozen_list_witnesses A hs E (fun z => (hE z).1) J Strong (hsub Strong hStrong) N b hN I W
    true hδ hfar (by
      intro _ t ht r hr t' ht' z e he hTouch hlower hcut
      have hrich : d*Real.sqrt σ*rad t' ≤ (cap t' e:ℝ) := (Finset.mem_filter.mp he).2
      have hg := hF t' ht' z (hStrong t' z he)
      have hi : t.1 ≤ t'.1 := by
        by_contra! hh
        have hup := (gridTag_spec (Finset.mem_filter.mp hg).2).2.2.1
        have hp : (2:ℝ)^(t'.1+1) ≤ (2:ℝ)^t.1 :=
          pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
        rw [pow_succ] at hp
        linarith only [hlower,hup,hp]
      have hle : rad t ≤ rad t' := pow_le_pow_right₀ (by norm_num) hi
      have hm := (hdepth t ht).trans_le (mul_le_mul_of_nonneg_left hle (mul_nonneg hd.le hrσ))
      exact hnear t ht r hr t' ht' z e hg hTouch hcut (by exact_mod_cast hm.trans_le hrich))
  obtain ⟨U,hU,hUcard,hUcost⟩ := grid_prune_by_lists hC A hs hK E hH hB hσ hσ₁ hHB (by positivity)
    (by positivity) hδ.le ha' hE J hJ Weak (hsub Weak hWeak) (hlabels Weak hWeak) g h hpair w N b hN I W wc
    (fun t ht => (hKcell t ht).1) hsqWeak (fun t ht => (hKcell t ht).2) (fun t _ => hwc t) hpWeak
    hcell hangle hlevels hWit
  obtain ⟨V,hV,hVcard,hVcost⟩ := grid_prune_by_lists hC A hs hK E hH hB hσ hσ₁ hHB (by positivity)
    (by positivity) hδ.le ha hE J hJ Strong (hsub Strong hStrong) (hlabels Strong hStrong) g h hpair w N 0 hN I W sc
    (fun t ht => (hKcell t ht).1.trans (hc' t)) hsqStrong (fun t ht => (hKcell t ht).2.trans (hc' t)) hsc hpStrong
    hcell hangle hlevels hSit
  have hjoin (t : GridTag) (z : Circle) : Weak t z ∪ Strong t z = F t z := by
    ext e
    simp only [Weak,Strong,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      by_cases hr : rich t e
      · exact Or.inr ⟨he, hr⟩
      · exact Or.inl ⟨he, hr⟩
  have hf' (G : GridTag → Circle → Finset Link) (hG : ∀ t z, G t z ⊆ F t z) (t : GridTag) (ht : t ∈ J)
      (z : Circle) : G t z ⊆ gridLabels t ×ˢ gridLabels t := (hG t z).trans ((hsp t ht).1 z)
  let cost (c : ℝ) (k : ℕ) := 4*δ*(A.card:ℝ)^2+
    6*(A.card:ℝ)^2*(6000000*(1+Real.log w)^2)*Real.sqrt ((2*l₁)*(2*l₂))*Real.sqrt (Real.sqrt σ)+
    (20*(8*(C:ℝ)+7))*c*((2:ℝ)*k*A.card^2+2*Real.sqrt σ*A.card^2*scaleLimit w)
  obtain ⟨hresult,hcost⟩ := finish_two_families J gridLabels Weak Strong U V W W j
    (hf' Weak hWeak) (hf' Strong hStrong) (fun t _ => hU t) (fun t _ => hV t) hUcard hVcard hW hW
    (show familyWeight J Weak ≤ familyWeight J U+cost a' b from by dsimp only [cost]; linarith only [hUcost])
    (show familyWeight J Strong ≤ familyWeight J V+cost a 0 from by dsimp only [cost]; linarith only [hVcost])
  refine ⟨fun t z => U t z ∪ V t z,fun t z => Finset.union_subset
    ((hU t z).trans (hWeak t z)) ((hV t z).trans (hStrong t z)),hresult,?_⟩
  have hroot : Real.sqrt ((2*l₁)*(2*l₂)) = 2*d := by
    have he : (2*l₁)*(2*l₂) = 4*(l₁*l₂) := by ring
    have h4 : Real.sqrt 4 = 2 := by norm_num
    rw [he,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),h4]
  simp_rw [hjoin] at hcost
  dsimp only [cost,δ,a',a] at hcost
  simp only [hroot,Nat.cast_zero,mul_zero] at hcost
  change familyWeight J F ≤ familyWeight J (fun t z => U t z ∪ V t z)+(A.card:ℝ)^2*d*Real.sqrt (Real.sqrt σ)*
    (8+24*(6000000*(1+Real.log w)^2)+(20*(8*(C:ℝ)+7))*(4*b+8*scaleLimit w))
  have hscale : 0 ≤ scaleLimit w := (by norm_num : (0:ℝ) ≤ 1).trans (scaleLimit_pos w)
  have hmass : 0 ≤ (A.card:ℝ)^2*d := mul_nonneg (sq_nonneg _) hd.le
  have hC' : 0 ≤ 20*(8*(C:ℝ)+7) := by positivity
  have hcharge : 0 ≤ (20*(8*(C:ℝ)+7))*(A.card:ℝ)^2*d := by
    rw [mul_assoc]
    exact mul_nonneg hC' hmass
  have hbudget₁ := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (A.card:ℝ))) hd.le)
  have hbudget₂ := mul_le_mul_of_nonneg_left hrq
    (mul_nonneg hcharge (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg b)))
  have hv' := mul_nonneg hcharge (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hscale)
  have hbudget₃ := mul_le_mul_of_nonneg_left hrq hv'
  have hbudget₄ := mul_le_mul_of_nonneg_left hsq hv'
  have hprod := congrArg (fun x : ℝ => (20*(8*(C:ℝ)+7))*(A.card:ℝ)^2*d*(4*scaleLimit w)*x) hsr
  nlinarith only [hcost,hbudget₁,hbudget₂,hbudget₃,hbudget₄,hprod]
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_list_cutoffs {p : ℕ} {d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hP : 1/(2:ℝ)^p < d*σ) (t : GridTag) (hi : 12*p ≤ t.1)
    (hpop : d^2*((2:ℝ)^t.1)^2 ≤ (gridLabels t).card) :
    ((2:ℕ)^t.1)^2 ≤ ((2:ℕ)^p)^2*(gridLabels t).card ∧
      ((2:ℕ)^(t.1-12*p):ℝ) < d*Real.sqrt σ*(2:ℝ)^t.1 := by
  have h₂ : (0:ℝ) < 2^p := by positivity
  have hPd : 1/(2:ℝ)^p < d := hP.trans_le (mul_le_of_le_one_right hd.le hσ₁)
  have hPd' := (div_lt_iff₀ h₂).mp hPd
  have hpsq : 1 ≤ ((2:ℝ)^p)^2*d^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hPd'.le 2
    rw [one_pow,mul_pow,mul_comm] at h
    exact h
  have hpop' : ((2:ℝ)^t.1)^2 ≤ ((2:ℝ)^p)^2*(gridLabels t).card := calc
    _ ≤ (((2:ℝ)^p)^2*d^2)*((2:ℝ)^t.1)^2 := le_mul_of_one_le_left (by positivity) hpsq
    _ = ((2:ℝ)^p)^2*(d^2*((2:ℝ)^t.1)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpop (by positivity)
  refine ⟨by exact_mod_cast hpop',?_⟩
  have hr₁ : Real.sqrt σ ≤ 1 := by simpa using Real.sqrt_le_sqrt hσ₁
  have hsr : σ ≤ Real.sqrt σ := by
    nlinarith only [Real.sq_sqrt hσ.le,mul_nonneg (Real.sqrt_nonneg σ) (sub_nonneg.mpr hr₁)]
  have hp' : p ≤ 12*p := by omega
  have hh : (2:ℝ)^p ≤ (2:ℝ)^(12*p) := pow_le_pow_right₀ (by norm_num) hp'
  have hfar : 1/(2:ℝ)^(12*p) < d*Real.sqrt σ :=
    (one_div_le_one_div_of_le h₂ hh).trans_lt (hP.trans_le (mul_le_mul_of_nonneg_left hsr hd.le))
  have he : (2:ℝ)^(t.1-12*p) = (1/(2:ℝ)^(12*p))*(2:ℝ)^t.1 := by
    conv_rhs => rw [show t.1 = (t.1-12*p)+12*p by omega,pow_add]
    field_simp
  norm_num only [Nat.cast_ofNat]
  rw [he]
  exact mul_lt_mul_of_pos_right hfar (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_list_exception_budget (L : Finset Label) (j : ℕ) (W : Fin 5 → Finset Label)
    (hW : ∀ k, ((W k).card:ℝ) ≤ (L.card:ℝ)/(40*(2:ℝ)^j)) :
    8*(2^j*((Finset.univ : Finset (Fin 5)).biUnion W).card) ≤ L.card := by
  let V := (Finset.univ : Finset (Fin 5)).biUnion W
  have hcap : (V.card:ℝ) ≤ 5*((L.card:ℝ)/(40*(2:ℝ)^j)) := calc
    _ ≤ ∑ k : Fin 5, ((W k).card:ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s:=Finset.univ) (t:=W))
    _ ≤ ∑ _k : Fin 5, (L.card:ℝ)/(40*(2:ℝ)^j) := Finset.sum_le_sum (fun _ _ => hW _)
    _ = _ := by simp [nsmul_eq_mul]
  have hn : 8*(2:ℝ)^j*(V.card:ℝ) ≤ L.card := calc
    _ ≤ 8*(2:ℝ)^j*(5*((L.card:ℝ)/(40*(2:ℝ)^j))) := mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = _ := by field_simp; ring
  exact_mod_cast (show (8:ℝ)*(2^j*(V.card:ℝ)) ≤ L.card by linarith only [hn])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_bin_decay {M : ℝ} (hM : 0 ≤ M) (i k j : ℕ) :
    Real.sqrt (((2*M)*(1/2:ℝ)^i)*((2*M)*(1/2:ℝ)^k))*Real.sqrt (Real.sqrt ((1/2:ℝ)^j)) ≤
      2*M*((7/8:ℝ)^i*(7/8:ℝ)^k)*(7/8:ℝ)^j := by
  have hp (m : ℕ) : (1/2:ℝ)^m ≤ ((7/8:ℝ)^m)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hd : Real.sqrt (((2*M)*(1/2:ℝ)^i)*((2*M)*(1/2:ℝ)^k)) ≤ 2*M*((7/8:ℝ)^i*(7/8:ℝ)^k) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ = (2*M)^2*((1/2:ℝ)^i*(1/2:ℝ)^k) := by ring
      _ ≤ (2*M)^2*(((7/8:ℝ)^i)^2*((7/8:ℝ)^k)^2) := by gcongr <;> exact hp _
      _ = _ := by ring
  exact mul_le_mul hd (fourth_root_dyadic_decay j) (Real.sqrt_nonneg _) (by positivity)
end Diameter100.Iteration
section
namespace OAI
namespace Erdos3
end Erdos3
open scoped BigOperators
namespace Erdos3
end Erdos3
namespace Erdos3
end Erdos3
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*}
variable [Fintype G] [DecidableEq G]
variable [AddCommGroup G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
namespace Erdos3
open scoped BigOperators
variable {ι : Type*}
end Erdos3
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3.LocalConvolution
namespace Erdos3
open scoped BigOperators
variable {ι : Type*}
end Erdos3
namespace Erdos3.LocalConvolution
open scoped BigOperators
end Erdos3.LocalConvolution
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G]
end Erdos3.LocalConvolution
namespace Erdos3
open scoped BigOperators
end Erdos3
end OAI
end
section
namespace OAI
section
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3.LocalConvolution
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos3.LocalConvolution
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3.LocalConvolution
end
end OAI
end
section
namespace OAI
namespace Erdos3
open scoped BigOperators
end Erdos3
namespace Erdos3.Peeling
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
end Erdos3.Peeling
namespace Erdos3
open scoped BigOperators
namespace Peeling
end Peeling
namespace CellRefinement
variable {G : Type*} [AddCommGroup G]
variable [Fintype G] [DecidableEq G]
end CellRefinement
end Erdos3
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3.LocalConvolution
namespace Erdos3.Peeling
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
namespace Chain
variable {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
  {f g : G → ℝ} {cs : List (Finset G)}
end Chain
end Erdos3.Peeling
namespace Erdos3.Peeling
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
end Erdos3.Peeling
namespace Erdos3.Peeling
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
end Erdos3.Peeling
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped NNReal
end Erdos3
end
section
open scoped NNReal BigOperators
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
open scoped NNReal
end Erdos3
end
section
namespace Erdos3
open scoped Classical BigOperators NNReal
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators NNReal
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators NNReal
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators NNReal
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators NNReal
variable {S T U D : Type*} [Fintype S] [Fintype T]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open MeasureTheory
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
open scoped BigOperators
variable {J : Type*} [Fintype J]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open MeasureTheory
variable {J : Type*} [Fintype J]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure FiniteProbabilityWeights (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1
namespace FiniteProbabilityWeights
variable {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
end FiniteProbabilityWeights
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
open scoped BigOperators
variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (law : C → FiniteProbabilityWeights Ω)
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped Classical BigOperators NNReal
end Erdos3.FiniteProbabilityWeights
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
omit [AddCommGroup H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expect_star (f : H → ℂ) : (𝔼 x, star (f x)) = star (𝔼 x, f x) := by
  simp [Fintype.expect_eq_sum_div_card]
omit [AddCommGroup H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expect_re (f : H → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  simp [Fintype.expect_eq_sum_div_card]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H]
variable [Fintype H]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
variable {Ω H : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
variable [Fintype H]
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
omit [Fintype H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_star_re_eq_norm_sq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : J → Type*} [∀ j, Fintype (Ω j)]
end Erdos3.FiniteProbabilityWeights
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
namespace FiniteProbabilityWeights
variable (p : FiniteProbabilityWeights Ω) (G : Finset Ω)
end FiniteProbabilityWeights
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
variable {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3
open scoped BigOperators Classical
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
variable {X R : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3.FiniteProbabilityWeights
open MeasureTheory
open scoped BigOperators
variable {X C : Type*} [Fintype X] [MeasurableSpace C] (p : FiniteProbabilityWeights X)
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators Classical
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators Classical
variable {I : Type*} [Fintype I] (law : FiniteProbabilityWeights I)
variable (P : I → Prop) (hP : ∀ i, P i ↔ 0 < law.weight i)
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3.FiniteProbabilityWeights
variable {Ω R : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω) (F : Ω → R)
end Erdos3.FiniteProbabilityWeights
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteFourierCoeff (f : H → ℂ) (χ : AddChar H ℂ) : ℂ :=
  𝔼 x, f x * star (χ x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem addChar_sub_star (χ : AddChar H ℂ) (x y : H) :
    χ (x - y) = χ x * star (χ y) := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem star_finiteFourierCoeff (f : H → ℂ) (χ : AddChar H ℂ) :
    star (finiteFourierCoeff f χ) = 𝔼 x, star (f x) * χ x := by
  rw [finiteFourierCoeff, ← expect_star]
  apply Finset.expect_congr rfl
  intro x _
  simp only [star_mul, star_star]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourier_inversion (f : H → ℂ) (x : H) :
    (∑ χ : AddChar H ℂ, finiteFourierCoeff f χ * χ x) = f x := by
  classical
  calc
    _ = 𝔼 y, f y * (∑ χ : AddChar H ℂ, χ (x - y)) := by
      simp only [finiteFourierCoeff, Finset.expect_mul]
      rw [← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [addChar_sub_star]
      ring
    _ = 𝔼 y, if x = y then (Fintype.card H : ℂ) * f x else 0 := by
      apply Finset.expect_congr rfl
      intro y _
      rw [AddChar.sum_apply_eq_ite]
      by_cases hxy : x = y
      · subst y
        simp [mul_comm]
      · simp [sub_eq_zero, hxy]
    _ = _ := by
      have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_single x]
      · simp [hc]
      · intro y _ hy
        simp only [ite_eq_right (Ne.symm hy)]
      · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourier_inner (f g : H → ℂ) :
    (∑ χ : AddChar H ℂ, finiteFourierCoeff f χ * star (finiteFourierCoeff g χ)) =
      𝔼 x, f x * star (g x) := by
  simp_rw [star_finiteFourierCoeff, Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  calc
    _ = (∑ χ : AddChar H ℂ, finiteFourierCoeff f χ * χ x) * star (g x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by rw [finiteFourier_inversion]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourier_parseval (f : H → ℂ) :
    (∑ χ : AddChar H ℂ, ‖finiteFourierCoeff f χ‖ ^ 2) = 𝔼 x, ‖f x‖ ^ 2 := by
  have h := congrArg Complex.re (finiteFourier_inner f f)
  simpa only [Complex.re_sum, expect_re, mul_star_re_eq_norm_sq] using h
end Erdos3
end
section
open Finset
open scoped BigOperators
namespace Erdos3
variable {G : Type*} [Fintype G] [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourierL1 (f : G → ℂ) : ℝ :=
  ∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sub_translate_le_fourier_sum (f : G → ℂ) (t x : G) :
    ‖f (x - t) - f x‖ ≤
      ∑ ψ : AddChar G ℂ,
        ‖finiteFourierCoeff f ψ‖ * ‖ψ (-t) - 1‖ := by
  classical
  rw [← finiteFourier_inversion f (x - t),
    ← finiteFourier_inversion f x, ← Finset.sum_sub_distrib]
  calc
    ‖∑ ψ : AddChar G ℂ,
        (finiteFourierCoeff f ψ * ψ (x - t) -
          finiteFourierCoeff f ψ * ψ x)‖
        ≤ ∑ ψ : AddChar G ℂ,
            ‖finiteFourierCoeff f ψ * ψ (x - t) -
              finiteFourierCoeff f ψ * ψ x‖ :=
          norm_sum_le _ _
    _ = ∑ ψ : AddChar G ℂ,
          ‖finiteFourierCoeff f ψ‖ * ‖ψ (-t) - 1‖ := by
      apply sum_congr rfl
      intro ψ _
      have hfactor :
          finiteFourierCoeff f ψ * ψ (x - t) -
              finiteFourierCoeff f ψ * ψ x =
            (finiteFourierCoeff f ψ * ψ x) * (ψ (-t) - 1) := by
        have hmap : ψ (x - t) = ψ x * ψ (-t) := by
          rw [sub_eq_add_neg, ψ.map_add_eq_mul]
        rw [hmap]
        ring
      rw [hfactor, norm_mul, norm_mul, AddChar.norm_apply, mul_one]
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_character_neg_sub_one [Finite G] (psi : AddChar G ℂ) (t : G) :
    ‖psi (-t) - 1‖ = ‖1 - psi t‖ := by
  rw [psi.map_neg_eq_inv]
  have hne : psi t ≠ 0 := by
    intro h
    have := AddChar.norm_apply psi t
    simp [h] at this
  calc
    ‖(psi t)⁻¹ - 1‖ = ‖(psi t)⁻¹ * (1 - psi t)‖ := by
      congr 1
      field_simp
    _ = ‖1 - psi t‖ := by
      rw [norm_mul, norm_inv, AddChar.norm_apply, inv_one, one_mul]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
open Finset Function Real
open scoped BigOperators ComplexConjugate NNReal
namespace Erdos3.Chang
variable {G : Type*} [Fintype G] [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def spectrumSum (A : Finset G) (psi : AddChar G ℂ) : ℂ :=
  ∑ x ∈ A, psi x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def largeSpectrum (A : Finset G) (eta : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun psi ↦ eta * A.card ≤ ‖spectrumSum A psi‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_largeSpectrum {A : Finset G} {eta : ℝ} {psi : AddChar G ℂ} :
    psi ∈ largeSpectrum A eta ↔ eta * A.card ≤ ‖spectrumSum A psi‖ := by
  simp [largeSpectrum]
end Erdos3.Chang
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G]
variable [Fintype G]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {G : Type*} [AddCommGroup G] [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteSetAverage (A : Finset G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 a ∈ A, f (x - a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def setFourierMultiplier (A : Finset G) (psi : AddChar G ℂ) : ℂ :=
  𝔼 a ∈ A, star (psi a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierCoeff_translate (f : G → ℂ) (a : G) (psi : AddChar G ℂ) :
    finiteFourierCoeff (fun x => f (x - a)) psi = star (psi a) * finiteFourierCoeff f psi := by
  unfold finiteFourierCoeff
  calc
    (𝔼 x, f (x - a) * star (psi x)) = 𝔼 x, f x * star (psi (x + a)) := by
      apply Fintype.expect_equiv (Equiv.subRight a)
      intro x
      simp
    _ = star (psi a) * 𝔼 x, f x * star (psi x) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      rw [AddChar.map_add_eq_mul, star_mul]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierCoeff_finiteSetAverage
    (A : Finset G) (f : G → ℂ) (psi : AddChar G ℂ) :
    finiteFourierCoeff (finiteSetAverage A f) psi =
      setFourierMultiplier A psi * finiteFourierCoeff f psi := by
  unfold finiteFourierCoeff finiteSetAverage
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]
  change (𝔼 a ∈ A, finiteFourierCoeff (fun x => f (x - a)) psi) = _
  simp_rw [finiteFourierCoeff_translate]
  rw [← Finset.expect_mul]
  rfl
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem setFourierMultiplier_eq (A : Finset G) (psi : AddChar G ℂ) :
    setFourierMultiplier A psi = star (Chang.spectrumSum A psi) / (A.card : ℂ) := by
  simp only [setFourierMultiplier, Finset.expect_eq_sum_div_card, Chang.spectrumSum, star_sum]
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_setFourierMultiplier (A : Finset G) (psi : AddChar G ℂ) :
    ‖setFourierMultiplier A psi‖ = ‖Chang.spectrumSum A psi‖ / A.card := by
  rw [setFourierMultiplier_eq, norm_div, norm_star, Complex.norm_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_setFourierMultiplier_le_one {A : Finset G} (hA : A.Nonempty)
    (psi : AddChar G ℂ) : ‖setFourierMultiplier A psi‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  simp only [norm_star, AddChar.norm_apply, Finset.expect_const hA]
  exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_largeSpectrum_iff_le_multiplier {A : Finset G} (hA : A.Nonempty)
    (eta : ℝ) (psi : AddChar G ℂ) :
    psi ∈ Chang.largeSpectrum A eta ↔ eta ≤ ‖setFourierMultiplier A psi‖ := by
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [Chang.mem_largeSpectrum, norm_setFourierMultiplier, le_div_iff₀ hcard]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def iteratedFiniteSetAverage (A : Finset G) (f : G → ℂ) : ℕ → G → ℂ
  | 0 => f
  | n + 1 => finiteSetAverage A (iteratedFiniteSetAverage A f n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierCoeff_iteratedFiniteSetAverage
    (A : Finset G) (f : G → ℂ) (psi : AddChar G ℂ) (n : ℕ) :
    finiteFourierCoeff (iteratedFiniteSetAverage A f n) psi =
      setFourierMultiplier A psi ^ n * finiteFourierCoeff f psi := by
  induction n with
  | zero => simp [iteratedFiniteSetAverage]
  | succ n ih =>
      rw [iteratedFiniteSetAverage, finiteFourierCoeff_finiteSetAverage, ih, pow_succ]
      ring
end Erdos3
end
section
noncomputable section
open Finset Function Real
open scoped BigOperators ComplexConjugate NNReal
namespace Erdos3.RelativeChangSanders
variable {G : Type*} [Fintype G] [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsWeightedDissociated (mu : G → ℝ) (K : ℝ)
    (Delta : Finset (AddChar G ℂ)) : Prop :=
  ∀ u : AddChar G ℂ → ℂ,
    (∀ psi ∈ Delta, ‖u psi‖ ≤ 1) →
      ∑ x : G, mu x *
        ∏ psi ∈ Delta, (1 + (u psi * psi x).re) ≤ exp K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def relativeLargeSpectrum (mu f : G → ℝ) (eta : ℝ) :
    Finset (AddChar G ℂ) :=
    Finset.univ.filter fun psi ↦
    eta * (∑ x : G, f x * mu x) ≤
      ‖∑ x : G, (f x * mu x : ℝ) * psi x‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_relativeLargeSpectrum {mu f : G → ℝ} {eta : ℝ}
    {psi : AddChar G ℂ} :
    psi ∈ relativeLargeSpectrum mu f eta ↔
      eta * (∑ x : G, f x * mu x) ≤
        ‖∑ x : G, (f x * mu x : ℝ) * psi x‖ := by
  simp [relativeLargeSpectrum]
end Erdos3.RelativeChangSanders
end
end
section
namespace Erdos3.Chang
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectrumSum_map_subRight (T : Finset G) (z : G) (psi : AddChar G ℂ) :
    spectrumSum (T.map (Equiv.subRight z).toEmbedding) psi =
      spectrumSum T psi * psi (-z) := by
  unfold spectrumSum
  rw [Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Equiv.subRight_apply,
    sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [Finset.sum_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_spectrumSum_map_subRight (T : Finset G) (z : G) (psi : AddChar G ℂ) :
    ‖spectrumSum (T.map (Equiv.subRight z).toEmbedding) psi‖ = ‖spectrumSum T psi‖ := by
  rw [spectrumSum_map_subRight, norm_mul, AddChar.norm_apply, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_largeSpectrum_map_subRight_iff
    (T : Finset G) (z : G) (eta : ℝ) (psi : AddChar G ℂ) :
    psi ∈ largeSpectrum (T.map (Equiv.subRight z).toEmbedding) eta ↔
      psi ∈ largeSpectrum T eta := by
  rw [mem_largeSpectrum, mem_largeSpectrum, Finset.card_map, norm_spectrumSum_map_subRight]
end Erdos3.Chang
end
section
open scoped BigOperators
namespace Erdos3
variable {G : Type*} [AddCommGroup G] [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iteratedFiniteSetAverage_translate_le
    {X : Finset G} (hX : X.Nonempty) (m : ℕ) (f : G → ℂ)
    {eta theta : ℝ} (heta : 0 ≤ eta) (htheta : 0 ≤ theta) (t x : G)
    (hphase : ∀ psi ∈ Chang.largeSpectrum X eta, ‖1 - psi t‖ ≤ theta) :
    ‖iteratedFiniteSetAverage X f m (x - t) - iteratedFiniteSetAverage X f m x‖ ≤
      (theta + 2 * eta ^ m) * fourierL1 f := by
  apply (norm_sub_translate_le_fourier_sum (iteratedFiniteSetAverage X f m) t x).trans
  calc
    (∑ psi : AddChar G ℂ,
        ‖finiteFourierCoeff (iteratedFiniteSetAverage X f m) psi‖ * ‖psi (-t) - 1‖) ≤
        ∑ psi : AddChar G ℂ, (theta + 2 * eta ^ m) * ‖finiteFourierCoeff f psi‖ := by
      apply Finset.sum_le_sum
      intro psi _
      rw [finiteFourierCoeff_iteratedFiniteSetAverage, norm_mul, norm_pow,
        norm_character_neg_sub_one]
      have hmu := norm_setFourierMultiplier_le_one hX psi
      by_cases hlarge : eta ≤ ‖setFourierMultiplier X psi‖
      · have hpow : ‖setFourierMultiplier X psi‖ ^ m ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) hmu
        have hp := hphase psi ((mem_largeSpectrum_iff_le_multiplier hX eta psi).2 hlarge)
        calc
          ‖setFourierMultiplier X psi‖ ^ m * ‖finiteFourierCoeff f psi‖ * ‖1 - psi t‖ ≤
              1 * ‖finiteFourierCoeff f psi‖ * theta := by gcongr
          _ ≤ (theta + 2 * eta ^ m) * ‖finiteFourierCoeff f psi‖ := by
            have hepow : 0 ≤ eta ^ m := pow_nonneg heta m
            have hf : 0 ≤ ‖finiteFourierCoeff f psi‖ := norm_nonneg _
            nlinarith
      · have htail : ‖setFourierMultiplier X psi‖ ^ m ≤ eta ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hlarge) m
        have hchord : ‖1 - psi t‖ ≤ 2 := by
          calc
            ‖1 - psi t‖ ≤ ‖(1 : ℂ)‖ + ‖psi t‖ := norm_sub_le _ _
            _ = 2 := by norm_num
        calc
          ‖setFourierMultiplier X psi‖ ^ m * ‖finiteFourierCoeff f psi‖ * ‖1 - psi t‖ ≤
              eta ^ m * ‖finiteFourierCoeff f psi‖ * 2 := by gcongr
          _ ≤ (theta + 2 * eta ^ m) * ‖finiteFourierCoeff f psi‖ := by
            have hf : 0 ≤ ‖finiteFourierCoeff f psi‖ := norm_nonneg _
            nlinarith
    _ = (theta + 2 * eta ^ m) * fourierL1 f := by rw [fourierL1, Finset.mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_le_of_iteratedFiniteSetAverage_approx
    {X : Finset G} (hX : X.Nonempty) (m : ℕ) (f : G → ℂ)
    {delta eta theta : ℝ} (heta : 0 ≤ eta) (htheta : 0 ≤ theta) (t x : G)
    (happrox : ∀ y, ‖iteratedFiniteSetAverage X f m y - f y‖ ≤ delta)
    (hphase : ∀ psi ∈ Chang.largeSpectrum X eta, ‖1 - psi t‖ ≤ theta) :
    ‖f (x - t) - f x‖ ≤ 2 * delta + (theta + 2 * eta ^ m) * fourierL1 f := by
  let p := iteratedFiniteSetAverage X f m
  have hdecomp : f (x - t) - f x =
      (f (x - t) - p (x - t)) + (p (x - t) - p x) + (p x - f x) := by ring
  rw [hdecomp]
  calc
    ‖(f (x - t) - p (x - t)) + (p (x - t) - p x) + (p x - f x)‖ ≤
        ‖f (x - t) - p (x - t)‖ + ‖p (x - t) - p x‖ + ‖p x - f x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ delta + ((theta + 2 * eta ^ m) * fourierL1 f) + delta := by
      apply add_le_add
      · apply add_le_add
        · simpa only [norm_sub_rev] using happrox (x - t)
        · exact iteratedFiniteSetAverage_translate_le hX m f heta htheta t x hphase
      · exact happrox x
    _ = 2 * delta + (theta + 2 * eta ^ m) * fourierL1 f := by ring
end Erdos3
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Finset Function Real
open scoped BigOperators ComplexConjugate NNReal
namespace Erdos3.RelativeChangSanders
variable {G : Type*} [Fintype G] [AddCommGroup G]
omit [AddCommGroup G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_weightedAverage_le_weightedAverage_exp
    (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : G, w x = 1)
    (f : G → ℝ) :
    exp (∑ x : G, w x * f x) ≤ ∑ x : G, w x * exp (f x) := by
  have h := convexOn_exp.map_sum_le (t := (Finset.univ : Finset G))
    (p := f) (fun x _ ↦ hw x) (by simpa using hw_sum)
    (fun x _ ↦ Set.mem_univ (f x))
  simpa using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_rudin_exp_ineq
    (mu : G → ℝ) (K : ℝ) (Delta : Finset (AddChar G ℂ))
    (hmu : ∀ x, 0 ≤ mu x)
    (hDelta : IsWeightedDissociated mu K Delta)
    (c : AddChar G ℂ → ℂ) :
    ∑ x : G, mu x * exp ((∑ psi ∈ Delta, c psi * psi x).re) ≤
      exp (K + (∑ psi ∈ Delta, ‖c psi‖ ^ 2) / 2) := by
  have hexp (z : ℂ) :
      exp z.re ≤ cosh ‖z‖ + (z / ‖z‖).re * sinh ‖z‖ := by
    calc
      _ = exp ((z / ‖z‖).re * ‖z‖) := by
        obtain rfl | hz := eq_or_ne z 0 <;> simp [*]
      _ ≤ _ := exp_mul_le_cosh_add_mul_sinh
        (by simpa using z.abs_re_div_norm_le_one) _
  choose u hu huc using fun psi ↦ Complex.exists_norm_mul_eq_self (c psi)
  have hu0 (psi : AddChar G ℂ) : u psi ≠ 0 := fun h ↦ by
    simpa [h] using hu psi
  have hpoint (x : G) :
      exp ((∑ psi ∈ Delta, c psi * psi x).re) ≤
        ∏ psi ∈ Delta,
          (cosh ‖c psi‖ + (u psi * sinh ‖c psi‖ * psi x).re) := by
    calc
      exp ((∑ psi ∈ Delta, c psi * psi x).re) =
          ∏ psi ∈ Delta, exp ((c psi * psi x).re) := by
            simp_rw [← exp_sum, ← Complex.re_sum]
      _ ≤ ∏ psi ∈ Delta,
          (cosh ‖c psi * psi x‖ +
            ((c psi * psi x) / ‖c psi * psi x‖).re *
              sinh ‖c psi * psi x‖) := by
        gcongr with psi hpsi
        exact hexp _
      _ = ∏ psi ∈ Delta,
          (cosh ‖c psi‖ +
            (u psi * (c psi * psi x) / (u psi * ↑‖c psi‖)).re *
              sinh ‖c psi‖) := by
        apply prod_congr rfl
        intro psi hpsi
        rw [norm_mul, AddChar.norm_apply, mul_one,
          mul_div_mul_left _ _ (hu0 psi)]
      _ = ∏ psi ∈ Delta,
          (cosh ‖c psi‖ + (u psi * sinh ‖c psi‖ * psi x).re) := by
        apply prod_congr rfl
        intro psi hpsi
        obtain hc | hc := eq_or_ne (c psi) 0
        · simp [hc]
        simp only [huc, mul_left_comm (u psi), mul_div_cancel_left₀ _ hc,
          ← Complex.re_mul_ofReal, mul_right_comm]
  let q : AddChar G ℂ → ℝ := fun psi ↦ sinh ‖c psi‖ / cosh ‖c psi‖
  let v : AddChar G ℂ → ℂ := fun psi ↦ (q psi : ℂ) * u psi
  have hfactor (x : G) :
      (∏ psi ∈ Delta,
          (cosh ‖c psi‖ + (u psi * sinh ‖c psi‖ * psi x).re)) =
        (∏ psi ∈ Delta, cosh ‖c psi‖) *
          (∏ psi ∈ Delta,
            (1 + (v psi * psi x).re)) := by
    rw [← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro psi hpsi
    have hcosh : cosh ‖c psi‖ ≠ 0 := ne_of_gt (cosh_pos _)
    have hsinh_re :
        (u psi * (sinh ‖c psi‖ : ℂ) * psi x).re =
          sinh ‖c psi‖ * (u psi * psi x).re := by
      rw [show u psi * (sinh ‖c psi‖ : ℂ) * psi x =
          (sinh ‖c psi‖ : ℂ) * (u psi * psi x) by ring]
      exact Complex.re_ofReal_mul _ _
    have hv_re : (v psi * psi x).re = q psi * (u psi * psi x).re := by
      rw [show v psi * psi x = (q psi : ℂ) * (u psi * psi x) by
        simp [v]; ring]
      exact Complex.re_ofReal_mul _ _
    rw [hsinh_re, hv_re]
    dsimp [q]
    field_simp
  calc
    ∑ x : G, mu x * exp ((∑ psi ∈ Delta, c psi * psi x).re) ≤
        ∑ x : G, mu x * ∏ psi ∈ Delta,
          (cosh ‖c psi‖ + (u psi * sinh ‖c psi‖ * psi x).re) := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (hpoint x) (hmu x)
    _ = (∏ psi ∈ Delta, cosh ‖c psi‖) *
        (∑ x : G, mu x *
          ∏ psi ∈ Delta,
            (1 + (v psi * psi x).re)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [hfactor]
      ring
    _ ≤ (∏ psi ∈ Delta, cosh ‖c psi‖) * exp K := by
      gcongr
      apply hDelta v
      intro psi hpsi
      have hq : |q psi| ≤ 1 := by
        simpa [q, Real.tanh_eq_sinh_div_cosh] using (Real.abs_tanh_lt_one ‖c psi‖).le
      simpa [v, norm_mul, hu psi, Complex.norm_real, Real.norm_eq_abs] using hq
    _ ≤ exp ((∑ psi ∈ Delta, ‖c psi‖ ^ 2) / 2) * exp K := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      calc
        ∏ psi ∈ Delta, cosh ‖c psi‖ ≤
            ∏ psi ∈ Delta, exp (‖c psi‖ ^ 2 / 2) := by
          gcongr with psi hpsi
          exact cosh_le_exp_half_sq _
        _ = exp ((∑ psi ∈ Delta, ‖c psi‖ ^ 2) / 2) := by
          simp_rw [← exp_sum, ← sum_div]
    _ = exp (K + (∑ psi ∈ Delta, ‖c psi‖ ^ 2) / 2) := by
      rw [← exp_add]
      congr 1
      ring
end Erdos3.RelativeChangSanders
end
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def realUniformMass (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (A.card : ℝ)⁻¹ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realUniformMass_nonneg (A : Finset G) (x : G) : 0 ≤ realUniformMass A x := by
  unfold realUniformMass
  split_ifs <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_realUniformMass [Fintype G] {A : Finset G} (hA : A.Nonempty) :
    ∑ x, realUniformMass A x = 1 := by
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp [realUniformMass, hcard]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniformMass_translation_le_shell [Fintype G] [AddCommGroup G]
    (A I O : Finset G) (t : G)
    (hinner : ∀ x ∈ I, x ∈ A ∧ x - t ∈ A)
    (houter : ∀ x, x ∈ A ∨ x - t ∈ A → x ∈ O) :
    ∑ x, |realUniformMass A (x - t) - realUniformMass A x| ≤
      ((O.card : ℝ) - I.card) / A.card := by
  have hpoint (x : G) :
      |realUniformMass A (x - t) - realUniformMass A x| ≤
        (if x ∈ O then (A.card : ℝ)⁻¹ else 0) -
          (if x ∈ I then (A.card : ℝ)⁻¹ else 0) := by
    by_cases hi : x ∈ I
    · obtain ⟨ha, ht⟩ := hinner x hi
      have ho := houter x (Or.inl ha)
      simp [realUniformMass, hi, ho, ha, ht]
    · by_cases ha : x ∈ A <;> by_cases ht : x - t ∈ A
      · have ho := houter x (Or.inl ha)
        simp [realUniformMass, hi, ho, ha, ht]
      · have ho := houter x (Or.inl ha)
        simp [realUniformMass, hi, ho, ha, ht]
      · have ho := houter x (Or.inr ht)
        simp [realUniformMass, hi, ho, ha, ht]
      · simp only [realUniformMass, ha, ht, hi, ite_false, sub_zero, abs_zero]
        split_ifs <;> positivity
  calc
    _ ≤ ∑ x, ((if x ∈ O then (A.card : ℝ)⁻¹ else 0) -
        (if x ∈ I then (A.card : ℝ)⁻¹ else 0)) := Finset.sum_le_sum (fun x _ => hpoint x)
    _ = _ := by simp [Finset.sum_sub_distrib, div_eq_mul_inv, sub_mul]
end Erdos3
end
section
open Finset
open scoped BigOperators
namespace Erdos3
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def massConvolution (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, f y * g (x - y)
omit [AddCommGroup G] [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realUniformMass_apply_mem {A : Finset G} {x : G} (hx : x ∈ A) :
    realUniformMass A x = ((A.card) : ℝ)⁻¹ := by
  simp [realUniformMass, hx]
omit [AddCommGroup G] [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realUniformMass_ne_zero_iff {A : Finset G} (hA : A.Nonempty) (x : G) :
    realUniformMass A x ≠ 0 ↔ x ∈ A := by
  unfold realUniformMass
  split_ifs with hx
  · simp [hx, hA.card_ne_zero]
  · simp [hx]
omit [DecidableEq G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem massConvolution_nonneg {f g : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (z : G) :
    0 ≤ massConvolution f g z := by
  exact sum_nonneg fun x _ ↦ mul_nonneg (hf x) (hg (z - x))
omit [DecidableEq G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem massConvolution_comm (f g : G → ℝ) :
    massConvolution f g = massConvolution g f := by
  funext x
  rw [massConvolution, massConvolution]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  simp [mul_comm]
omit [DecidableEq G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_massConvolution (f g : G → ℝ) :
    ∑ x : G, massConvolution f g x = (∑ x : G, f x) * ∑ x : G, g x := by
  simp_rw [massConvolution, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def convolutionPower (f : G → ℝ) : ℕ → G → ℝ
  | 0 => realUniformMass {0}
  | n + 1 => massConvolution (convolutionPower f n) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convolutionPower_zero (f : G → ℝ) :
    convolutionPower f 0 = realUniformMass {0} := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convolutionPower_succ (f : G → ℝ) (n : ℕ) :
    convolutionPower f (n + 1) =
      massConvolution (convolutionPower f n) f := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convolutionPower_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ n x, 0 ≤ convolutionPower f n x := by
  intro n
  induction n with
  | zero =>
      exact realUniformMass_nonneg {0}
  | succ n ihn =>
      exact massConvolution_nonneg ihn hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_convolutionPower {f : G → ℝ} (hf : ∑ x : G, f x = 1) :
    ∀ n, ∑ x : G, convolutionPower f n x = 1 := by
  intro n
  induction n with
  | zero =>
      exact sum_realUniformMass (singleton_nonempty 0)
  | succ n ihn =>
      rw [convolutionPower_succ, sum_massConvolution, ihn, hf, one_mul]
end
end Erdos3
end
end OAI
end
section
namespace OAI
section
open Finset
open scoped BigOperators
namespace Erdos3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def realFinsetIndicator {G : Type*} (A : Finset G) (x : G) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0
namespace RelativeSpectrumBridge
variable {G : Type*} [Fintype G] [AddCommGroup G]
omit [AddCommGroup G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_realFinsetIndicator_mul_eq_const_mul_card
    {B X : Finset G} (hXB : X ⊆ B) {w : G → ℝ} {c : ℝ}
    (hw : ∀ x ∈ B, w x = c) :
    ∑ x : G, realFinsetIndicator X x * w x = c * X.card := by
  classical
  calc
    ∑ x : G, realFinsetIndicator X x * w x = ∑ x ∈ X, c := by
      rw [← Finset.sum_subset (s₁ := X) (s₂ := Finset.univ)]
      · apply Finset.sum_congr rfl
        intro x hx
        simp [realFinsetIndicator, hx, hw x (hXB hx)]
      · simp
      · intro x hxU hxX
        simp [realFinsetIndicator, hxX]
    _ = c * X.card := by simp [mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_realFinsetIndicator_mul_character_eq_const_mul
    {B X : Finset G} (hXB : X ⊆ B) {w : G → ℝ} {c : ℝ}
    (hw : ∀ x ∈ B, w x = c) (psi : AddChar G ℂ) :
    ∑ x : G, ((realFinsetIndicator X x * w x : ℝ) : ℂ) * psi x =
      (c : ℂ) * Chang.spectrumSum X psi := by
  classical
  calc
    ∑ x : G, ((realFinsetIndicator X x * w x : ℝ) : ℂ) * psi x =
        ∑ x ∈ X, (c : ℂ) * psi x := by
      rw [← Finset.sum_subset (s₁ := X) (s₂ := Finset.univ)]
      · apply Finset.sum_congr rfl
        intro x hx
        simp [realFinsetIndicator, hx, hw x (hXB hx)]
      · simp
      · intro x hxU hxX
        simp [realFinsetIndicator, hxX]
    _ = (c : ℂ) * Chang.spectrumSum X psi := by
      rw [Chang.spectrumSum, Finset.mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_relativeLargeSpectrum_of_eq_const_iff
    {B X : Finset G} (hXB : X ⊆ B) {w : G → ℝ} {c : ℝ}
    (hw : ∀ x ∈ B, w x = c) (hc : 0 < c)
    (eta : ℝ) (psi : AddChar G ℂ) :
    psi ∈ RelativeChangSanders.relativeLargeSpectrum w (realFinsetIndicator X) eta ↔
      psi ∈ Chang.largeSpectrum X eta := by
  classical
  rw [RelativeChangSanders.mem_relativeLargeSpectrum, Chang.mem_largeSpectrum]
  rw [sum_realFinsetIndicator_mul_eq_const_mul_card hXB hw]
  rw [sum_realFinsetIndicator_mul_character_eq_const_mul hXB hw]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  constructor
  · intro h
    have hh : c * (eta * (X.card : ℝ)) ≤
        c * ‖Chang.spectrumSum X psi‖ := by
      calc
        c * (eta * (X.card : ℝ)) = eta * (c * (X.card : ℝ)) := by ring
        _ ≤ c * ‖Chang.spectrumSum X psi‖ := h
    nlinarith
  · intro h
    calc
      eta * (c * (X.card : ℝ)) = c * (eta * (X.card : ℝ)) := by ring
      _ ≤ c * ‖Chang.spectrumSum X psi‖ :=
        mul_le_mul_of_nonneg_left h hc.le
end RelativeSpectrumBridge
end Erdos3
end
section
noncomputable section
open Finset Function Real
open scoped BigOperators ComplexConjugate NNReal
namespace Erdos3.RelativeChangSanders
variable {G : Type*} [Fintype G] [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_weightedDissociated_relativeLargeSpectrum_le
    (mu f : G → ℝ) (K eta : ℝ) (Delta : Finset (AddChar G ℂ))
    (hmu : ∀ x, 0 ≤ mu x) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1)
    (heta : 0 < eta)
    (hDelta : IsWeightedDissociated mu K Delta)
    (hsub : Delta ⊆ relativeLargeSpectrum mu f eta)
    (hmass : 0 < ∑ x : G, f x * mu x) :
    (Delta.card : ℝ) ≤
      2 * (K + log ((∑ x : G, f x * mu x)⁻¹)) / eta ^ 2 := by
  let a : ℝ := ∑ x : G, f x * mu x
  have ha : 0 < a := by simpa [OAI.Erdos3.RelativeChangSanders.mem_relativeLargeSpectrum, a] using hmass
  let spec : AddChar G ℂ → ℂ := fun psi ↦
    ∑ x : G, (f x * mu x : ℝ) * psi x
  choose u hu huspec using fun psi : AddChar G ℂ ↦
    Complex.exists_norm_eq_mul_self (spec psi)
  let c : AddChar G ℂ → ℂ := fun psi ↦ (eta : ℂ) * u psi
  let P : G → ℝ := fun x ↦ (∑ psi ∈ Delta, c psi * psi x).re
  have hc_norm (psi : AddChar G ℂ) : ‖c psi‖ ^ 2 = eta ^ 2 := by
    simp [OAI.Erdos3.RelativeChangSanders.mem_relativeLargeSpectrum, c, hu, abs_of_pos heta]
  have hc_sq : ∑ psi ∈ Delta, ‖c psi‖ ^ 2 = eta ^ 2 * Delta.card := by
    simp_rw [hc_norm]
    simp [OAI.Erdos3.RelativeChangSanders.mem_relativeLargeSpectrum]
    ring
  have hcomplex :
      ∑ x : G, ((f x * mu x : ℝ) : ℂ) *
          (∑ psi ∈ Delta, c psi * psi x) =
        (eta : ℂ) * ∑ psi ∈ Delta, (‖spec psi‖ : ℂ) := by
    calc
      ∑ x : G, ((f x * mu x : ℝ) : ℂ) *
          (∑ psi ∈ Delta, c psi * psi x) =
          ∑ psi ∈ Delta,
            c psi * ∑ x : G, ((f x * mu x : ℝ) : ℂ) * psi x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro psi hpsi
        apply sum_congr rfl
        intro x hx
        ring
      _ = ∑ psi ∈ Delta, (eta : ℂ) * (‖spec psi‖ : ℂ) := by
        apply sum_congr rfl
        intro psi hpsi
        dsimp [c, spec]
        rw [mul_assoc, ← huspec]
      _ = (eta : ℂ) * ∑ psi ∈ Delta, (‖spec psi‖ : ℂ) := by
        rw [Finset.mul_sum]
  have hmeanP :
      ∑ x : G, f x * mu x * P x =
        eta * ∑ psi ∈ Delta, ‖spec psi‖ := by
    have hre := congrArg Complex.re hcomplex
    calc
      ∑ x : G, f x * mu x * P x =
          (∑ x : G, ((f x * mu x : ℝ) : ℂ) *
            (∑ psi ∈ Delta, c psi * psi x)).re := by
        simp [OAI.Erdos3.RelativeChangSanders.mem_relativeLargeSpectrum, P, Complex.re_sum, Complex.mul_re]
      _ = ((eta : ℂ) *
          ∑ psi ∈ Delta, (‖spec psi‖ : ℂ)).re := hre
      _ = eta * ∑ psi ∈ Delta, ‖spec psi‖ := by simp [OAI.Erdos3.RelativeChangSanders.mem_relativeLargeSpectrum]
  have hmean_lower :
      eta ^ 2 * a * Delta.card ≤ ∑ x : G, f x * mu x * P x := by
    rw [hmeanP]
    calc
      eta ^ 2 * a * (Delta.card : ℝ) =
          ∑ psi ∈ Delta, eta * (eta * a) := by
        simp [OAI.Erdos3.RelativeChangSanders.mem_relativeLargeSpectrum]
        ring
      _ ≤ ∑ psi ∈ Delta, eta * ‖spec psi‖ := by
        gcongr with psi hpsi
        have hs := mem_relativeLargeSpectrum.mp (hsub hpsi)
        simpa [OAI.Erdos3.RelativeChangSanders.mem_relativeLargeSpectrum, a, spec] using hs
      _ = eta * ∑ psi ∈ Delta, ‖spec psi‖ := by
        rw [Finset.mul_sum]
  let w : G → ℝ := fun x ↦ f x * mu x / a
  have hw0 : ∀ x, 0 ≤ w x := by
    intro x
    exact div_nonneg (mul_nonneg (hf0 x) (hmu x)) ha.le
  have hw_sum : ∑ x : G, w x = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    dsimp [a]
    exact div_self ha.ne'
  have hmean_w : eta ^ 2 * Delta.card ≤ ∑ x : G, w x * P x := by
    calc
      eta ^ 2 * (Delta.card : ℝ) ≤
          (∑ x : G, f x * mu x * P x) / a := by
        rw [le_div_iff₀ ha]
        calc
          eta ^ 2 * (Delta.card : ℝ) * a =
              eta ^ 2 * a * (Delta.card : ℝ) := by ring
          _ ≤ _ := hmean_lower
      _ = ∑ x : G, w x * P x := by
        dsimp [w]
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro x hx
        ring
  have hJensen :
      exp (eta ^ 2 * Delta.card) ≤
        ∑ x : G, w x * exp (P x) := by
    calc
      exp (eta ^ 2 * Delta.card) ≤ exp (∑ x : G, w x * P x) := by
        exact Real.exp_le_exp.mpr hmean_w
      _ ≤ _ := exp_weightedAverage_le_weightedAverage_exp w hw0 hw_sum P
  have hweighted_le :
      ∑ x : G, w x * exp (P x) ≤
        a⁻¹ * ∑ x : G, mu x * exp (P x) := by
    dsimp [w]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x hx
    rw [div_eq_inv_mul]
    calc
      a⁻¹ * (f x * mu x) * exp (P x) ≤
          a⁻¹ * (1 * mu x) * exp (P x) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
        exact mul_le_mul_of_nonneg_right (hf1 x) (hmu x)
      _ = a⁻¹ * (mu x * exp (P x)) := by ring
  have hRudin :
      ∑ x : G, mu x * exp (P x) ≤
        exp (K + eta ^ 2 * Delta.card / 2) := by
    have hr := weighted_rudin_exp_ineq mu K Delta hmu hDelta c
    simpa [OAI.Erdos3.RelativeChangSanders.mem_relativeLargeSpectrum, P, hc_sq] using hr
  have hchain :
      exp (eta ^ 2 * Delta.card) ≤
        a⁻¹ * exp (K + eta ^ 2 * Delta.card / 2) :=
    hJensen.trans (hweighted_le.trans
      (mul_le_mul_of_nonneg_left hRudin (inv_nonneg.mpr ha.le)))
  have hmul :
      a * exp (eta ^ 2 * Delta.card) ≤
        exp (K + eta ^ 2 * Delta.card / 2) := by
    calc
      a * exp (eta ^ 2 * Delta.card) ≤
          a * (a⁻¹ * exp (K + eta ^ 2 * Delta.card / 2)) := by
        gcongr
      _ = exp (K + eta ^ 2 * Delta.card / 2) := by
        field_simp
  have hlinear :
      log a + eta ^ 2 * Delta.card ≤
        K + eta ^ 2 * Delta.card / 2 := by
    rw [← exp_log ha, ← exp_add] at hmul
    exact Real.exp_le_exp.mp hmul
  have heta_sq : 0 < eta ^ 2 := sq_pos_of_pos heta
  rw [le_div_iff₀ heta_sq]
  rw [log_inv]
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_weightedDissociated_realFinsetIndicator_le
    (B X : Finset G) (hXB : X ⊆ B) (hX : X.Nonempty)
    (w : G → ℝ) (c R eta : ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x ∈ B, w x = c)
    (hc : 0 < c) (hR : (c * X.card)⁻¹ ≤ R)
    (heta : 0 < eta) (Delta : Finset (AddChar G ℂ))
    (hDelta : IsWeightedDissociated w 1 Delta)
    (hsub : Delta ⊆ Chang.largeSpectrum X eta) :
    (Delta.card : ℝ) ≤ 2 * (1 + log R) / eta ^ 2 := by
  classical
  have hmass_eq :
      ∑ x : G, realFinsetIndicator X x * w x = c * X.card :=
    RelativeSpectrumBridge.sum_realFinsetIndicator_mul_eq_const_mul_card hXB hw
  have hmass : 0 < ∑ x : G, realFinsetIndicator X x * w x := by
    rw [hmass_eq]
    have hXcard : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
    positivity
  have hsub' : Delta ⊆
      relativeLargeSpectrum w (realFinsetIndicator X) eta := by
    intro psi hpsi
    exact (RelativeSpectrumBridge.mem_relativeLargeSpectrum_of_eq_const_iff
      hXB hw hc eta psi).2 (hsub hpsi)
  have hdim := card_weightedDissociated_relativeLargeSpectrum_le
    w (realFinsetIndicator X) 1 eta Delta hw0
    (by intro x; unfold realFinsetIndicator; split <;> norm_num)
    (by intro x; unfold realFinsetIndicator; split <;> norm_num)
    heta hDelta hsub' hmass
  have hmassInv :
      ((∑ x : G, realFinsetIndicator X x * w x)⁻¹) ≤ R := by
    simpa [hmass_eq] using hR
  have hlog :
      log ((∑ x : G, realFinsetIndicator X x * w x)⁻¹) ≤ log R :=
    Real.log_le_log (inv_pos.mpr hmass) hmassInv
  calc
    (Delta.card : ℝ) ≤
        2 * (1 + log ((∑ x : G, realFinsetIndicator X x * w x)⁻¹)) /
          eta ^ 2 := by simpa using hdim
    _ ≤ 2 * (1 + log R) / eta ^ 2 := by
      gcongr
end Erdos3.RelativeChangSanders
end
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
namespace LocalConvolution
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable [DecidableEq G]
end LocalConvolution
end Erdos3
end
section
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable [DecidableEq G]
end Erdos3.LocalConvolution
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
variable [AddCommGroup G]
end Erdos3
end
section
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3.LocalConvolution
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos3
end
section
namespace Erdos3.CellRefinement
open scoped BigOperators
variable {G : Type*} [AddCommGroup G]
variable [DecidableEq G]
variable [Fintype G]
end Erdos3.CellRefinement
end
section
namespace Erdos3.LocalConvolution
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos3.LocalConvolution
end
section
namespace Erdos3.LocalConvolution
open scoped NNReal
end Erdos3.LocalConvolution
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [Fintype G] [DecidableEq G]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped NNReal
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Finset
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_regular_point_of_monotone
    (f : ℝ → ℝ) (hf : Monotone f)
    (hgrowth : f (5 / 4) - f (1 / 4) < 5) :
    ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ Set.Icc (1 / 4 : ℝ) (5 / 4),
        |f y - f x| ≤ 60 * |y - x| := by
  classical
  by_contra! hregular
  let Bad : Set (ℝ × ℝ) := {p |
    1 / 4 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 5 / 4 ∧
      60 * (p.2 - p.1) < f p.2 - f p.1}
  let center : (ℝ × ℝ) → ℝ := fun p ↦ (p.1 + p.2) / 2
  let radius : (ℝ × ℝ) → ℝ := fun p ↦ (p.2 - p.1) / 2
  have hradius_pos {p : ℝ × ℝ} (hp : p ∈ Bad) : 0 < radius p := by
    dsimp [Bad] at hp
    dsimp [radius]
    linarith
  have hradius_le (p : ℝ × ℝ) (hp : p ∈ Bad) : radius p ≤ 1 / 2 := by
    dsimp [Bad] at hp
    dsimp [radius]
    linarith
  obtain ⟨u, huBad, huDisjoint, huCover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      Bad center radius (1 / 2) hradius_le 5 (by norm_num)
  have hcentralCover : Set.Icc (1 / 2 : ℝ) 1 ⊆
      ⋃ b : ↥u, Metric.ball (center b.1) (6 * radius b.1) := by
    intro x hx
    obtain ⟨y, hybuf, hxy⟩ := hregular x hx
    let p : ℝ × ℝ := (min x y, max x y)
    have hpbuf : p ∈ Bad := by
      dsimp [Bad, p]
      have hxbuf : x ∈ Set.Icc (1 / 4 : ℝ) (5 / 4) := by
        constructor <;> linarith [hx.1, hx.2]
      rcases le_total x y with hle | hle
      · simp only [min_eq_left hle, max_eq_right hle]
        have habs : |f y - f x| = f y - f x :=
          abs_of_nonneg (sub_nonneg.mpr (hf hle))
        have hdist : |y - x| = y - x := abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs, hdist] at hxy
        exact ⟨hxbuf.1, lt_of_not_ge (fun heq ↦ by
          have : y = x := le_antisymm heq hle
          subst y
          norm_num at hxy), hybuf.2, hxy⟩
      · simp only [min_eq_right hle, max_eq_left hle]
        have habs : |f y - f x| = f x - f y := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr (hf hle))
        have hdist : |y - x| = x - y := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs, hdist] at hxy
        exact ⟨hybuf.1, lt_of_not_ge (fun heq ↦ by
          have : x = y := le_antisymm heq hle
          subst y
          norm_num at hxy), hxbuf.2, hxy⟩
    obtain ⟨b, hbu, hsub⟩ := huCover p hpbuf
    have hxp : x ∈ Metric.closedBall (center p) (radius p) := by
      rw [Real.closedBall_eq_Icc]
      dsimp [center, radius, p]
      constructor <;> rcases le_total x y with hle | hle <;>
        simp [hle] <;> linarith
    have hxb : x ∈ Metric.closedBall (center b) (5 * radius b) := hsub hxp
    rw [Metric.mem_closedBall] at hxb
    rw [Set.mem_iUnion]
    refine ⟨⟨b, hbu⟩, ?_⟩
    rw [Metric.mem_ball]
    have hbr : 0 < radius b := hradius_pos (huBad hbu)
    linarith
  obtain ⟨v, hvCover⟩ := isCompact_Icc.elim_finite_subcover
    (fun b : ↥u ↦ Metric.ball (center b.1) (6 * radius b.1))
    (fun _ ↦ Metric.isOpen_ball) hcentralCover
  have hv_nonempty : v.Nonempty := by
    by_contra hv
    rw [Finset.not_nonempty_iff_eq_empty] at hv
    simpa [hv] using hvCover (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 by norm_num)
  have hvolume : (1 / 2 : ℝ) ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
    have hm : MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) ≤
        MeasureTheory.volume (⋃ b ∈ v,
          Metric.ball (center b.1) (6 * radius b.1)) :=
      MeasureTheory.measure_mono hvCover
    have hright : 0 ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro b hb
      have := hradius_pos (huBad b.2)
      dsimp [radius] at this
      linarith
    rw [← ENNReal.ofReal_le_ofReal_iff hright]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) =
        MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) := by
      rw [Real.volume_Icc]
      norm_num
    rw [hhalf]
    calc
      MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) ≤
          MeasureTheory.volume (⋃ b ∈ v,
            Metric.ball (center b.1) (6 * radius b.1)) := hm
      _ ≤ ∑ b ∈ v, MeasureTheory.volume
          (Metric.ball (center b.1) (6 * radius b.1)) :=
        MeasureTheory.measure_biUnion_finset_le v _
      _ = ENNReal.ofReal (6 * ∑ b ∈ v, (b.1.2 - b.1.1)) := by
        simp only [Real.volume_ball]
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1
          simp only [radius]
          calc
            ∑ b ∈ v, 2 * (6 * ((b.1.2 - b.1.1) / 2)) =
                ∑ b ∈ v, 6 * (b.1.2 - b.1.1) := by
              apply Finset.sum_congr rfl
              intro b hb
              ring
            _ = 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
              rw [Finset.mul_sum]
        · intro b hb
          have := hradius_pos (huBad b.2)
          dsimp [radius] at this
          positivity
      _ = ENNReal.ofReal (6 * ∑ b ∈ v, (b.1.2 - b.1.1)) := rfl
  let e : ↥u ↪ (ℝ × ℝ) := ⟨Subtype.val, Subtype.val_injective⟩
  let F : Finset (ℝ × ℝ) := v.map e
  have hball (p : ℝ × ℝ) :
      Metric.closedBall (center p) (radius p) = Set.Icc p.1 p.2 := by
    rw [Real.closedBall_eq_Icc]
    dsimp [center, radius]
    congr <;> ring
  have hF_bounds : ∀ ⦃z⦄, z ∈ F →
      (1 / 4 : ℝ) ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 5 / 4 := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    have hbad := huBad b.2
    dsimp [Bad] at hbad
    exact ⟨hbad.1, hbad.2.1.le, hbad.2.2.1⟩
  have hF_disjoint : (SetLike.coe F).PairwiseDisjoint
      (fun z ↦ Set.Icc z.1 z.2) := by
    intro z hz w hw hzw
    obtain ⟨bz, hbz, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨bw, hbw, rfl⟩ := Finset.mem_map.mp hw
    have hne : (bz : ℝ × ℝ) ≠ bw := by
      simpa [e] using hzw
    have hd := huDisjoint bz.2 bw.2 hne
    change Disjoint (Metric.closedBall (center bz) (radius bz))
      (Metric.closedBall (center bw) (radius bw)) at hd
    rw [hball, hball] at hd
    simpa [e] using hd
  have hsum_le : ∑ z ∈ F, (f z.2 - f z.1) ≤ f (5 / 4) - f (1 / 4) := by
    have htel := F.sum_intervalGapsWithin_add_sum_eq_sub rfl
      (a := (1 / 4 : ℝ)) (b := (5 / 4 : ℝ)) f
    calc
      ∑ z ∈ F, (f z.2 - f z.1) ≤ _ := by
        rw [le_add_iff_nonneg_left]
        apply Finset.sum_nonneg
        intro i hi
        apply sub_nonneg.mpr
        apply hf
        exact F.intervalGapsWithin_fst_le_snd rfl _ (by norm_num)
          hF_bounds hF_disjoint
      _ = f (5 / 4) - f (1 / 4) := htel
  have hbad_sum : 60 * ∑ b ∈ v, (b.1.2 - b.1.1) <
      ∑ z ∈ F, (f z.2 - f z.1) := by
    rw [Finset.sum_map]
    simp only [e, Function.Embedding.coeFn_mk]
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hv_nonempty
      (fun b hb ↦ (huBad b.2).2.2.2)
  linarith
end Erdos3
end
end OAI
end

