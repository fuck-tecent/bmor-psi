import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.RealBound
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Wedge

/- Adapted from @zhengjieji, Seven, Part023 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/

open Seven
-- SelbergWalk
section
/-!
# Finite-support expansion of the walk moments

The support of a monomial is a set of pairs (position, prime ideal).
Repeated occurrences of the same pair merge. Two different positions with
the same large prime ideal remain distinct in the model and yield zero
in the true residue class problem.
-/

open NumberField CMGold Filter Finset
open scoped Classical BigOperators
noncomputable section
namespace Twenty

section Expand
variable {I X : Type*}

def hitAll (χ : I → X → Prop) (d : Finset I) (x : X) : ℝ :=
  if ∀ i ∈ d, χ i x then 1 else 0

def HitPoly (q : I → ℕ) (χ : I → X → Prop) (U : Finset I)
    (D : ℕ) (B C : ℝ) (f : X → ℝ) : Prop :=
  ∃ c : Finset I → ℝ,
    (∀ d ∈ U.powerset, |c d| ≤ C * B ^ d.card) ∧
    (∀ d ∈ U.powerset, c d ≠ 0 → (∏ i ∈ d, q i) ≤ D) ∧
    ∀ x, f x = ∑ d ∈ U.powerset, c d * hitAll χ d x

variable {q : I → ℕ} {χ : I → X → Prop} {U : Finset I}
  {D E : ℕ} {B C G H : ℝ} {f g : X → ℝ}

lemma hitAll_union (χ : I → X → Prop) (d e : Finset I) (x : X) :
    hitAll χ (d ∪ e) x = hitAll χ d x * hitAll χ e x := by
  have hh : (∀ i ∈ d ∪ e, χ i x) ↔ (∀ i ∈ d, χ i x) ∧ (∀ i ∈ e, χ i x) := by
    simp only [mem_union]
    grind
  unfold hitAll
  simp only [hh]
  split_ifs <;> simp_all

lemma HitPoly.one (q : I → ℕ) (χ : I → X → Prop) (U : Finset I) :
    HitPoly q χ U 1 1 1 (fun _ => 1) := by
  refine ⟨fun d => if d = ∅ then 1 else 0,?_,?_,?_⟩
  · intro d _
    dsimp only
    split <;> simp
  · intro d _ hd
    dsimp only at hd
    split at hd
    · subst d; simp
    · contradiction
  · intro x
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_powerset,empty_subset,ite_true]
    simp [hitAll]

lemma HitPoly.sub_const (hf : HitPoly q χ U D B C f) (hD : 1 ≤ D)
    (hB : 0 ≤ B) {c L : ℝ} (hc : |c| ≤ L) :
    HitPoly q χ U D B (C+L) (fun x => f x - c) := by
  obtain ⟨a,ha,hd,he⟩ := hf
  refine ⟨fun d => a d - if d = ∅ then c else 0,?_,?_,?_⟩
  · intro d h
    apply (abs_sub _ _).trans
    rw [add_mul]
    apply add_le_add (ha d h)
    split
    · subst d; simpa using hc
    · rw [abs_zero]
      exact mul_nonneg ((abs_nonneg _).trans hc) (pow_nonneg hB _)
  · intro d h hn
    dsimp only at hn
    split at hn
    · subst d; simpa using hD
    · rw [sub_zero] at hn
      exact hd d h hn
  · intro x
    dsimp only
    rw [he]
    simp only [sub_mul, sum_sub_distrib]
    congr 1
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_powerset,empty_subset,ite_true]
    simp [hitAll]

private lemma hit_degree_union (hq : ∀ i ∈ U, 1 ≤ q i)
    {d e : Finset I} (hd : d ⊆ U) (hd' : (∏ i ∈ d, q i) ≤ D)
    (he' : (∏ i ∈ e,q i) ≤ E) : (∏ i ∈ d ∪ e, q i) ≤ D*E := by
  have hint : 1 ≤ ∏ i ∈ d ∩ e, q i :=
    one_le_prod₀ fun i h => hq i (hd (mem_inter.mp h).1)
  apply (le_mul_of_one_le_right (Nat.zero_le _) hint).trans
  rw [prod_union_inter]
  exact Nat.mul_le_mul hd' he'

private lemma hit_fiber_bound (a b : Finset I → ℝ) (hB : 1 ≤ B) (hG : 1 ≤ G)
    (ha : ∀ d ∈ U.powerset, |a d| ≤ C * B ^ d.card)
    (hb : ∀ e ∈ U.powerset, |b e| ≤ H * G ^ e.card)
    (d : Finset I) :
    |∑ e ∈ (U.powerset ×ˢ U.powerset).filter (fun e => e.1 ∪ e.2 = d),
      a e.1 * b e.2| ≤ C * H * (4*B*G)^d.card := by
  have hC : 0 ≤ C := (abs_nonneg (a ∅)).trans (by simpa using ha ∅ (by simp))
  have hH : 0 ≤ H := (abs_nonneg (b ∅)).trans (by simpa using hb ∅ (by simp))
  let T := (U.powerset ×ˢ U.powerset).filter (fun e => e.1 ∪ e.2 = d)
  have hs : T ⊆ d.powerset ×ˢ d.powerset := by
    intro e h
    rw [← (mem_filter.mp h).2]
    exact mem_product.mpr ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _e ∈ T, (C*B^d.card)*(H*G^d.card))
  · refine sum_le_sum fun e he => ?_
    obtain ⟨he₁,he₂⟩ := mem_product.mp (mem_filter.mp he).1
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hs he)
    rw [abs_mul]
    apply mul_le_mul ((ha e.1 he₁).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hB (card_le_card (mem_powerset.mp h₁))) hC))
      ((hb e.2 he₂).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hG (card_le_card (mem_powerset.mp h₂))) hH)) (abs_nonneg _)
    exact mul_nonneg hC (pow_nonneg (zero_le_one.trans hB) _)
  · apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans_eq
    rw [sum_const,nsmul_eq_mul,card_product,card_powerset,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,← mul_pow,show (2:ℝ)*2=4 by norm_num,mul_pow,mul_pow]
    ring

lemma HitPoly.mul (hf : HitPoly q χ U D B C f) (hg : HitPoly q χ U E G H g)
    (hq : ∀ i ∈ U, 1 ≤ q i) (hB : 1 ≤ B) (hG : 1 ≤ G) :
    HitPoly q χ U (D*E) (4*B*G) (C*H) (fun x => f x * g x) := by
  obtain ⟨a,ha,hd,he⟩ := hf
  obtain ⟨b,hb,hd',he'⟩ := hg
  let T := U.powerset ×ˢ U.powerset
  let u (e : Finset I × Finset I) := e.1 ∪ e.2
  refine ⟨fun d => ∑ e ∈ T.filter (fun e => u e = d),a e.1 * b e.2,
    fun d _ => hit_fiber_bound a b hB hG ha hb d,?_,?_⟩
  · intro d _ hn
    obtain ⟨e,hE,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨he₁,he₂⟩ := mem_product.mp (mem_filter.mp hE).1
    rw [← (mem_filter.mp hE).2]
    exact hit_degree_union hq (mem_powerset.mp he₁)
      (hd e.1 he₁ (left_ne_zero_of_mul hne)) (hd' e.2 he₂ (right_ne_zero_of_mul hne))
  · intro x
    have hu (e) (h : e ∈ T) : u e ∈ U.powerset := by
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      exact mem_powerset.mpr (union_subset (mem_powerset.mp h₁) (mem_powerset.mp h₂))
    dsimp only
    rw [he,he',sum_mul_sum,← sum_product',← sum_fiberwise_of_maps_to hu]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun e h => ?_
    rw [← (mem_filter.mp h).2]
    unfold u
    rw [hitAll_union]
    ring

end Expand

section Coefficients

private def selDivisorCoeff (A : Finset (Ideal O)) (D : ℕ) (e : Finset (Ideal O)) :=
  (∏ P ∈ e, -(1 + selCost P)) *
    (∑ d ∈ (selPack A D).filter (fun d => e ⊆ d), ∏ P ∈ d \ e, selCost P) / selG A D

variable {A : Finset (Ideal O)} {D : ℕ}

private lemma selPack_down (hp : ∀ P ∈ A, Prime P) {d e : Finset (Ideal O)}
    (h : d ∈ selPack A D) (hs : e ⊆ d) : e ∈ selPack A D := by
  obtain ⟨h,h'⟩ := mem_filter.mp h
  have hd := mem_powerset.mp h
  refine mem_filter.mpr ⟨mem_powerset.mpr (hs.trans hd),?_⟩
  apply le_trans _ h'
  exact prod_le_prod_of_subset_of_one_le₀ hs (fun _ _ => Nat.zero_le _) fun P hP _ =>
    absNorm_pos (hp P (hd hP)).ne_zero

private lemma selDivisorCoeff_bound (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D)
    {e : Finset (Ideal O)} (he : e ⊆ A) : |selDivisorCoeff A D e| ≤ 2^e.card := by
  have hG := zero_lt_one.trans_le (selG_ge_one hp hD)
  let T := (selPack A D).filter (fun d => e ⊆ d)
  let u (d : Finset (Ideal O)) := d \ e
  have hu : T.image u ⊆ selPack A D := by
    intro s h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact selPack_down hp (mem_filter.mp hd).1 sdiff_subset
  have hi : Set.InjOn u (↑T) := by
    intro s hs t ht h
    rw [← sdiff_union_of_subset (mem_filter.mp hs).2,
      ← sdiff_union_of_subset (mem_filter.mp ht).2]
    exact congrArg (fun s => s ∪ e) h
  have hn (d) (h : d ∈ selPack A D) : 0 ≤ ∏ P ∈ d, selCost P :=
    prod_nonneg fun P hP => (selCost_pos (hp P (mem_powerset.mp (mem_filter.mp h).1 hP))).le
  have h₁ : |∏ P ∈ e, -(1+selCost P)| ≤ 2^e.card := by
    rw [abs_prod, ← prod_const]
    refine prod_le_prod₀ (fun P _ => abs_nonneg _) fun P hP => ?_
    have h := hp P (he hP)
    rw [abs_neg,abs_of_pos (add_pos zero_lt_one (selCost_pos h))]
    linarith [selCost_le_one h]
  have h₂ : |∑ d ∈ T, ∏ P ∈ u d,selCost P| ≤ selG A D := by
    rw [← sum_image (f := fun s => ∏ P ∈ s, selCost P) hi,
      abs_of_nonneg (sum_nonneg fun d h => hn d (hu h))]
    exact sum_le_sum_of_subset_of_nonneg hu (fun d h _ => hn d h)
  rw [selDivisorCoeff,abs_div,abs_of_pos hG,div_le_iff₀ hG,abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)

private lemma selBasis_expand (B d : Finset (Ideal O)) :
    selBasis d B = ∑ e ∈ d.powerset, (∏ P ∈ e, -(1+selCost P)) *
      (∏ P ∈ d \ e, selCost P) * hitAll (fun P B : _ => P ∈ B) e B := by
  have h (P : Ideal O) : selAtom P B =
      (-(1 + selCost P)) * (if P ∈ B then 1 else 0) + selCost P := by
    by_cases hP : P ∈ B <;> simp [selAtom,hP]
  unfold selBasis
  simp_rw [h]
  rw [prod_add]
  refine sum_congr rfl fun e _ => ?_
  have hi : (∏ P ∈ e, if P ∈ B then (1:ℝ) else 0) =
      hitAll (fun P B => P ∈ B) e B := by
    unfold hitAll
    split
    · rename_i hh
      exact prod_eq_one fun P hP => ite_eq_left (hh P hP)
    · rename_i hh
      push Not at hh
      obtain ⟨P,hP,h⟩ := hh
      exact prod_eq_zero hP (ite_eq_right h)
  rw [prod_mul_distrib,hi]
  ring

theorem selWeight_poly (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) :
    HitPoly Ideal.absNorm (fun (P : Ideal O) (B : Finset (Ideal O)) => P ∈ B) A D 2 1
      (selWeight A D) := by
  refine ⟨selDivisorCoeff A D,fun e he =>
    by simpa using selDivisorCoeff_bound hp hD (mem_powerset.mp he),?_,?_⟩
  · intro e _ hn
    have hh : ((selPack A D).filter (fun d => e ⊆ d)).Nonempty := by
      by_contra h
      simp [selDivisorCoeff,not_nonempty_iff_eq_empty.mp h] at hn
    obtain ⟨d,hd⟩ := hh
    exact (mem_filter.mp (selPack_down hp (mem_filter.mp hd).1 (mem_filter.mp hd).2)).2
  · intro B
    simp only [selDivisorCoeff,selWeight,div_mul_eq_mul_div,← sum_div]
    congr 1
    simp only [mul_sum,sum_mul,sum_filter,ite_mul,zero_mul,mul_ite,mul_zero]
    rw [sum_comm (s := A.powerset)]
    refine sum_congr rfl fun d hd => ?_
    have hs : d.powerset ⊆ A.powerset :=
      powerset_mono.mpr (mem_powerset.mp (mem_filter.mp hd).1)
    have hfil : A.powerset.filter (fun e => e ⊆ d) = d.powerset := by
      ext e
      exact mem_filter.trans (by
        rw [mem_powerset (s := e) (t := d)]
        exact ⟨And.right,fun h => ⟨hs (mem_powerset.mpr h),h⟩⟩)
    rw [selBasis_expand,← sum_filter,hfil]

end Coefficients

section Positions

open Twenty.WedgeWalk

variable {V : Type*} {A : Finset (Ideal O)} {T : Finset V} {D E n : ℕ}

def placeNorm (i : V × Ideal O) : ℕ := Ideal.absNorm i.2

def placeHit (i : V × Ideal O) (x : V → Finset (Ideal O)) : Prop := i.2 ∈ x i.1

lemma selWeight_lift (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) {v : V} (hv : v ∈ T) :
    HitPoly placeNorm placeHit (T ×ˢ A) D 2 1 (fun x => selWeight A D (x v)) := by
  obtain ⟨c,hc,hd,he⟩ := selWeight_poly hp hD
  let i (P : Ideal O) := (v,P)
  let u (d : Finset (Ideal O)) := d.image i
  let t (d : Finset (V × Ideal O)) := d.image Prod.snd
  have hi : Function.Injective i := by
    intro P Q h
    exact congrArg Prod.snd h
  have ht (d : Finset (Ideal O)) : t (u d) = d := by
    unfold t u i
    simp [image_image]
  have hinj : Function.Injective u := Function.LeftInverse.injective (g := t) ht
  let S := A.powerset.image u
  have hs : S ⊆ (T ×ˢ A).powerset := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    refine mem_powerset.mpr fun j hj => ?_
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hj
    exact mem_product.mpr ⟨hv,mem_powerset.mp hd hP⟩
  refine ⟨fun e => if e ∈ S then c (t e) else 0,?_,?_,?_⟩
  · intro e _
    dsimp only
    split
    · rename_i he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      rw [ht,show (u d).card = d.card from card_image_of_injective d hi]
      exact hc d hd
    · rw [abs_zero]
      positivity
  · intro e _ h
    dsimp only at h
    split at h
    · rename_i he
      obtain ⟨d,h₁,rfl⟩ := mem_image.mp he
      rw [ht] at h
      unfold u
      rw [prod_image hi.injOn]
      exact hd d h₁ h
    · contradiction
  · intro x
    simp only [ite_mul,zero_mul,← sum_filter]
    have h : (T ×ˢ A).powerset.filter (fun e => e ∈ S) = S := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
    rw [h,he]
    unfold S
    rw [sum_image hinj.injOn]
    refine sum_congr rfl fun d _ => ?_
    simp [ht,hitAll,u,t,placeHit,i]

lemma selCentered_lift (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (hE : 1 ≤ E)
    {v : V} (hv : v ∈ T) :
    HitPoly placeNorm placeHit (T ×ˢ A) (D*E) 16 2 (fun x => selCentered A D E (x v)) := by
  have h := (selWeight_lift hp hD hv).mul (selWeight_lift hp hE hv)
    (fun i hi => absNorm_pos (hp i.2 (mem_product.mp hi).2).ne_zero)
    (by norm_num) (by norm_num)
  have h' := h.sub_const (one_le_mul_of_one_le_of_one_le hD hE) (by norm_num)
    (selCov_abs_le_one hp hD hE)
  norm_num at h'
  exact h'

lemma HitPoly.prod {I X J : Type*} {q : I → ℕ} {χ : I → X → Prop} {U : Finset I}
    {B C : ℝ} {f : J → X → ℝ} (s : Finset J)
    (hq : ∀ i ∈ U, 1 ≤ q i) (hB : 1 ≤ B)
    (hf : ∀ j, HitPoly q χ U D B C (f j)) :
    HitPoly q χ U (D^s.card) ((4*B)^s.card) (C^s.card) (fun x => ∏ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using HitPoly.one q χ U
  | @insert j s hj ih =>
    have h := (hf j).mul ih hq hB (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (by norm_num) hB))
    simp only [card_insert_of_notMem hj,prod_insert hj,pow_succ']
    exact h

variable [DecidableEq V]

def selWalk (A : Finset (Ideal O)) (D E : ℕ) (b : Bool) (l : Slot n → V)
    (x : V → Finset (Ideal O)) :=
  model b (fun v => selCentered A D E (x v)) (fun _ => selVariance A D E) l

theorem selWalk_poly (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (b : Bool) (l : Slot n → V) :
    HitPoly placeNorm placeHit ((univ.image l) ×ˢ A) (((D*E)^2)^n) (4096^n)
      ((4+selVariance A D E)^n) (selWalk A D E b l) := by
  let U := (univ.image l) ×ˢ A
  have hq (i) (hi : i ∈ U) : 1 ≤ placeNorm i :=
    absNorm_pos (hp i.2 (mem_product.mp hi).2).ne_zero
  let c (i : Fin n) :=
    if b = true ∧ l (false,i) = l (true,i) then selVariance A D E else 0
  have hc (i) : |c i| ≤ selVariance A D E := by
    have h := selVariance_nonneg hp D E
    unfold c
    split <;> simp [abs_of_nonneg h,h]
  let f (i : Fin n) (x : V → Finset (Ideal O)) :=
    selCentered A D E (x (l (false,i))) * selCentered A D E (x (l (true,i))) - c i
  have h (e) := selCentered_lift hp hD hE (mem_image_of_mem l (mem_univ e))
  have hi (i : Fin n) :
      HitPoly placeNorm placeHit U ((D*E)^2) 1024 (4+selVariance A D E) (f i) := by
    have h₁ := (h (false,i)).mul (h (true,i)) hq (by norm_num) (by norm_num)
    have h₂ := h₁.sub_const (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
      (by norm_num) (hc i)
    norm_num at h₂
    rw [sq]
    exact h₂
  have hfinal := HitPoly.prod univ hq (by norm_num) hi
  rw [card_univ,Fintype.card_fin,show (4:ℝ)*1024=4096 by norm_num] at hfinal
  unfold selWalk model
  simpa only [U,f,c] using hfinal

end Positions

section Independent

open Twenty.WedgeWalk
variable {V : Type*} {A : Finset (Ideal O)} {D E n : ℕ}

private lemma selMean_hit {d : Finset (Ideal O)} (hd : d ⊆ A) :
    (selMean A fun B => if d ⊆ B then 1 else 0) =
      ∏ P ∈ d, 1 / (Ideal.absNorm P:ℝ) := by
  let f (_ : Ideal O) := (1:ℝ)
  let g (P : Ideal O) := if P ∈ d then (0:ℝ) else 1
  have h (B : Finset (Ideal O)) : (if d ⊆ B then (1:ℝ) else 0) =
      ∏ P ∈ A, if P ∈ B then f P else g P := by
    split
    · rename_i hB
      refine (prod_eq_one fun P _ => ?_).symm
      by_cases hp : P ∈ d
      · simp [hB hp, f]
      · simp [hp,g,f]
    · rename_i hB
      obtain ⟨P,hP,hP'⟩ := not_subset.mp hB
      exact (prod_eq_zero (hd hP) (by simp [hP,hP',g])).symm
  simp_rw [h]
  rw [selMean_local, ← inter_eq_right.mpr hd, ← prod_ite_mem]
  refine prod_congr rfl fun P _ => ?_
  by_cases hP : P ∈ d <;> simp [f,g,hP]

variable [Fintype V] [DecidableEq V]

def selIndependent (A : Finset (Ideal O)) (f : (V → Finset (Ideal O)) → ℝ) :=
  ∑ x : V → ↥A.powerset, (∏ v,selLaw A (x v).val) * f (fun v => (x v).val)

lemma selIndependent_product (A : Finset (Ideal O))
    (f : V → Finset (Ideal O) → ℝ) :
    (selIndependent A fun x => ∏ v, f v (x v)) =
      ∏ v, selMean A (f v) := by
  unfold selIndependent
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v (d : ↥A.powerset) => selLaw A d.val * f v d.val)]
  refine prod_congr rfl fun v _ => ?_
  exact sum_attach A.powerset (fun d => selLaw A d * f v d)

lemma selIndependent_hit {d : Finset (V × Ideal O)} (hd : ∀ i ∈ d, i.2 ∈ A) :
    selIndependent A (hitAll placeHit d) = ∏ i ∈ d, 1/(placeNorm i:ℝ) := by
  let t (v : V) := (d.filter (fun i => i.1 = v)).image Prod.snd
  have ht (v : V) : t v ⊆ A := by
    intro P hP
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hP
    exact hd i (mem_filter.mp hi).1
  let f (v : V) (B : Finset (Ideal O)) := if t v ⊆ B then (1:ℝ) else 0
  have h : hitAll placeHit d = fun x => ∏ v, f v (x v) := by
    ext x
    unfold hitAll
    split
    · rename_i hx
      refine (prod_eq_one fun v _ => ite_eq_left ?_).symm
      intro P hP
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hP
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      rw [← he]
      exact hx i hi
    · rename_i hx
      push Not at hx
      obtain ⟨i,hi,h⟩ := hx
      exact (prod_eq_zero (mem_univ i.1) (ite_eq_right (fun he =>
        h (he (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩))))).symm
  rw [h,selIndependent_product,← prod_fiberwise_of_maps_to
    (g := Prod.fst) (t := univ) (fun i _ => mem_univ i.1)]
  refine prod_congr rfl fun v _ => ?_
  apply (selMean_hit (ht v)).trans
  unfold t
  rw [prod_image]
  · rfl
  intro i hi j hj he
  exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he

private lemma selIndependent_update (A : Finset (Ideal O)) (v : V)
    (f : (V → Finset (Ideal O)) → ℝ) :
    selIndependent A f =
      selIndependent A (fun x => selMean A (fun B => f (Function.update x v B))) := by
  let X := ↥A.powerset
  let g (x : V → X) := ∏ j,selLaw A (x j).val
  let h (p : (V → X) × X) : ℝ :=
    g p.1 * selLaw A p.2.val * f (fun j => (p.1 j).val)
  let m (p : (V → X) × X) := (Function.update p.1 v p.2,p.1 v)
  have hm : Function.Involutive m := by
    rintro ⟨x,y⟩
    simp [m]
  have he : ∑ p, h p = ∑ p, h (m p) := (Equiv.sum_comp hm.toPerm h).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have hx (x : V → X) (y : X) :
      g (Function.update x v y) * selLaw A (x v).val = g x * selLaw A y.val := by
    unfold g
    rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun j => selLaw A (x j).val)
      (mem_univ v), Function.update_self]
    have hu : ∀ j ∈ univ.erase v, selLaw A ((Function.update x v y) j).val =
        selLaw A (x j).val := fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [prod_congr rfl hu]
    ring
  have he' (x : V → X) (y : X) :
      h (m (x,y)) = g x * (selLaw A y.val *
        f (Function.update (fun j => (x j).val) v y.val)) := by
    have he : (fun j => ((Function.update x v y) j).val) =
        Function.update (fun j => (x j).val) v y.val := by
      ext j
      by_cases hj : j = v <;> simp [hj]
    dsimp only [h,m]
    rw [hx,he,mul_assoc]
  have hh : ∑ y : X, selLaw A y.val = 1 := by
    rw [show (∑ y : X, selLaw A y.val) = ∑ y ∈ A.powerset,selLaw A y from
      sum_attach A.powerset (selLaw A)]
    simpa [selMean] using selMean_one A
  apply Eq.trans _ (he.trans _)
  · refine sum_congr rfl fun x _ => ?_
    dsimp only [h]
    rw [← sum_mul,← mul_sum,hh,mul_one]
  · refine sum_congr rfl fun x _ => ?_
    simp_rw [he']
    rw [← mul_sum]
    exact congrArg (fun z => g x * z) (sum_attach A.powerset
      (fun y => selLaw A y * f (Function.update (fun j => (x j).val) v y)))

omit [Fintype V] [DecidableEq V] in
private lemma selWalk_isolated {b : Bool} {l : Slot n → V} (h : ¬regular b l) :
    ∃ (i : Fin n) (v : V), (l (false,i) = v ∨ l (true,i) = v) ∧
      (l (false,i) = l (true,i) → b = true) ∧
      ∀ j : Fin n, j ≠ i → ∀ c : Bool, l (c,j) ≠ v := by
  unfold regular paired linked at h
  by_cases h₀ : paired l
  · have h' := not_imp.mp (fun h₁ => h ⟨h₀,h₁⟩)
    obtain ⟨hb,hb'⟩ := h'
    push Not at hb'
    obtain ⟨i,hi⟩ := hb'
    exact ⟨i,l (false,i),Or.inl rfl,fun _ => hb,fun j hj c =>
      (hi j hj.symm false c).symm⟩
  · unfold paired at h₀
    push Not at h₀
    obtain ⟨⟨c,i⟩,hi⟩ := h₀
    refine ⟨i,l (c,i),by cases c <;> simp,?_,?_⟩
    · intro he
      cases c
      · exact (hi (true,i) (by simp) he).elim
      · exact (hi (false,i) (by simp) he.symm).elim
    · intro j hj d
      exact (hi (d,j) (by simp [Ne.symm hj])).symm

omit [Fintype V] in
private lemma selWalk_one_place (A : Finset (Ideal O)) (D E : ℕ) (b : Bool)
    (x : V → Finset (Ideal O)) {s t v : V} (h : s = v ∨ t = v)
    (hc : s = t → b = true) :
    (selMean A fun B => selCentered A D E (Function.update x v B s) *
      selCentered A D E (Function.update x v B t) -
      (if b = true ∧ s = t then selVariance A D E else 0)) = 0 := by
  by_cases hs : s = t
  · have hb := hc hs
    subst t
    have h' := h.elim id id
    subst s
    have hone := selMean_one A
    simp only [selMean,mul_one] at hone
    simp only [hb,and_self,ite_true,Function.update_self,selMean,mul_sub,sum_sub_distrib,
      ← sum_mul,hone,one_mul,selVariance,sq,sub_self]
  · rcases h with rfl|rfl
    · simp only [hs,and_false,ite_false,sub_zero,Function.update_self,
        Function.update_of_ne (Ne.symm hs)]
      have he : (∑ B ∈ A.powerset, selLaw A B * selCentered A D E B) = 0 :=
        selMean_centered A D E
      rw [selMean]
      simp only [← mul_assoc, ← sum_mul,he,zero_mul]
    · simp only [hs,and_false,ite_false,sub_zero,Function.update_self,Function.update_of_ne hs]
      have he : (∑ B ∈ A.powerset, selLaw A B * selCentered A D E B) = 0 :=
        selMean_centered A D E
      rw [selMean]
      simp only [mul_comm (selCentered A D E (x s)), ← mul_assoc, ← sum_mul,he,zero_mul]

theorem selWalk_irregular (A : Finset (Ideal O)) (D E : ℕ) {b : Bool} {l : Slot n → V}
    (h : ¬regular b l) : selIndependent A (selWalk A D E b l) = 0 := by
  obtain ⟨i,v,hi,hc,hv⟩ := selWalk_isolated h
  rw [selIndependent_update A v]
  let f (x : V → Finset (Ideal O)) (j : Fin n) :=
    selCentered A D E (x (l (false,j))) * selCentered A D E (x (l (true,j))) -
      (if b = true ∧ l (false,j) = l (true,j) then selVariance A D E else 0)
  have h₁ (x : V → Finset (Ideal O)) (B : Finset (Ideal O)) :
      selWalk A D E b l (Function.update x v B) =
      f (Function.update x v B) i * ∏ j ∈ univ.erase i, f x j := by
    unfold selWalk model
    apply Eq.trans (b := ∏ j, f (Function.update x v B) j)
    · simp only [f]
    rw [← mul_prod_erase _ (f (Function.update x v B)) (mem_univ i)]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hne := hv j (mem_erase.mp hj).1
    simp [f,Function.update_of_ne (hne false),Function.update_of_ne (hne true)]
  have h₂ (x : V → Finset (Ideal O)) :
      (selMean A fun B => selWalk A D E b l (Function.update x v B)) = 0 := by
    have he : (∑ B ∈ A.powerset, selLaw A B * f (Function.update x v B) i) = 0 :=
      selWalk_one_place A D E b x hi hc
    simp only [selMean,h₁,← mul_assoc,← sum_mul,he,zero_mul]
  exact sum_eq_zero fun x _ => mul_eq_zero_of_right _ (h₂ (fun v => (x v).val))

end Independent

section Project
variable {V : Type*} [DecidableEq V]
  {A : Finset (Ideal O)} {T : Finset V} {d : Finset (V × Ideal O)}

def placeSupport (d : Finset (V × Ideal O)) : Finset (Ideal O) := d.image Prod.snd

def primeMass (t : Finset (Ideal O)) : ℝ := ∏ P ∈ t, 1/(Ideal.absNorm P:ℝ)

lemma primeMass_nonneg (t : Finset (Ideal O)) : 0 ≤ primeMass t :=
  prod_nonneg fun _ _ => by positivity

omit [DecidableEq V] in
lemma placeSupport_subset (h : d ⊆ T ×ˢ A) : placeSupport d ⊆ A := by
  intro P hP
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hP
  exact (mem_product.mp (h hi)).2

private lemma placeReps (d : Finset (V × Ideal O)) :
    ∃ e ⊆ d, e.image Prod.snd = d.image Prod.snd ∧ Set.InjOn (Prod.snd : V × Ideal O → Ideal O) (↑e) := by
  let t := d.image Prod.snd
  have h (P : ↥t) : ∃ i ∈ d, i.2 = P.val := mem_image.mp P.property
  choose i hi he using h
  refine ⟨univ.image i,?_,?_,?_⟩
  · intro j hj
    obtain ⟨P,_,rfl⟩ := mem_image.mp hj
    exact hi P
  · ext P
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨P,_,rfl⟩ := mem_image.mp hj
      exact mem_image_of_mem _ (hi P)
    · exact fun h => mem_image.mpr ⟨i ⟨P,h⟩,mem_image_of_mem _ (mem_univ _),he _⟩
  · intro j hj k hk he'
    obtain ⟨P,_,rfl⟩ := mem_image.mp hj
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hk
    exact congrArg i (Subtype.ext ((he P).symm.trans (he'.trans (he Q))))

lemma placeSupport_norm (hp : ∀ P ∈ A, Prime P) (h : d ⊆ T ×ˢ A) :
    (∏ P ∈ placeSupport d,Ideal.absNorm P) ≤ ∏ i ∈ d, placeNorm i := by
  obtain ⟨e,hed,he,hi⟩ := placeReps d
  rw [placeSupport, ← he, prod_image hi]
  exact prod_le_prod_of_subset_of_one_le₀ hed (fun _ _ => Nat.zero_le _) fun i h' _ =>
    absNorm_pos (hp i.2 (mem_product.mp (h h')).2).ne_zero

lemma placeSupport_loss (hp : ∀ P ∈ A, Prime P) (h : d ⊆ T ×ˢ A)
    {m : ℝ} (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m)
    (hb : ¬ Set.InjOn (Prod.snd : V × Ideal O → Ideal O) (↑d)) :
    (∏ i ∈ d, 1/(placeNorm i:ℝ)) ≤ m * primeMass (placeSupport d) := by
  obtain ⟨e,hed,he,hi⟩ := placeReps d
  have hs : ¬ d ⊆ e := fun h => hb (hi.mono h)
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hs
  have hsub : insert j e ⊆ d := insert_subset hj hed
  have hh : (∏ i ∈ d, 1/(placeNorm i:ℝ)) ≤ ∏ i ∈ insert j e, 1/(placeNorm i:ℝ) := by
    refine prod_le_prod_of_subset_of_le_one₀ hsub (fun _ _ => by positivity) ?_
    intro i hd _
    have h₁ : 1 ≤ placeNorm i := absNorm_pos (hp i.2 (mem_product.mp (h hd)).2).ne_zero
    exact div_le_one_of_le₀ (by exact_mod_cast h₁) (by positivity)
  apply hh.trans
  rw [prod_insert hj', primeMass, placeSupport, ← he,prod_image hi]
  exact mul_le_mul_of_nonneg_right (hm j.2 (mem_product.mp (h hj)).2)
    (prod_nonneg fun _ _ => by positivity)

omit [DecidableEq V] in
private lemma support_fiber {t : Finset (Ideal O)} {B : ℝ} (hB : 1 ≤ B) :
    (∑ d ∈ (T ×ˢ A).powerset.filter (fun d => placeSupport d = t),
      B^d.card) ≤ ((2*B)^T.card)^t.card := by
  let U := (T ×ˢ A).powerset.filter (fun d => placeSupport d = t)
  have hs : U ⊆ (T ×ˢ t).powerset := by
    intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    rw [← he]
    exact mem_powerset.mpr fun i hi => mem_product.mpr
      ⟨(mem_product.mp (mem_powerset.mp hd hi)).1,mem_image_of_mem Prod.snd hi⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
  apply le_trans (b := ∑ _d ∈ (T ×ˢ t).powerset,B^(T ×ˢ t).card)
  · exact sum_le_sum fun d hd => pow_le_pow_right₀ hB (card_le_card (mem_powerset.mp hd))
  · rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow,
      card_product,pow_mul]

omit [DecidableEq V] in
theorem placeSupport_sum {B : ℝ} (hB : 1 ≤ B) :
    (∑ d ∈ (T ×ˢ A).powerset, B^d.card * primeMass (placeSupport d)) ≤
      Real.exp ((2*B)^T.card * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) := by
  have h (d) (hd : d ∈ (T ×ˢ A).powerset) : placeSupport d ∈ A.powerset :=
    mem_powerset.mpr (placeSupport_subset (mem_powerset.mp hd))
  rw [← sum_fiberwise_of_maps_to h]
  let C := (2*B)^T.card
  apply le_trans (b := ∑ t ∈ A.powerset, C^t.card * primeMass t)
  · refine sum_le_sum fun t _ => ?_
    have h₁ : ∀ d ∈ (T ×ˢ A).powerset.filter (fun d => placeSupport d = t),
        B^d.card * primeMass (placeSupport d) = B^d.card * primeMass t :=
      fun d hd => by rw [(mem_filter.mp hd).2]
    rw [sum_congr rfl h₁,← sum_mul]
    exact mul_le_mul_of_nonneg_right (support_fiber (t := t) hB) (primeMass_nonneg t)
  · have hh (t : Finset (Ideal O)) :
        C^t.card * primeMass t = ∏ P ∈ t,C * (1/(Ideal.absNorm P:ℝ)) := by
      rw [prod_mul_distrib,prod_const,primeMass]
    simp_rw [hh]
    rw [← prod_add_one, mul_sum,Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => by unfold C; positivity) fun _ _ => Real.add_one_le_exp _

end Project

section Transfer
variable {V Ω : Type*} {A : Finset (Ideal O)} {T : Finset V} {d : Finset (V × Ideal O)}
  {S : Finset Ω} {w : Ω → ℝ} {H : Ω → V → Finset (Ideal O)}
  {D : ℕ} {α ε m : ℝ}

/-- A transfer estimate for monomials, before summing the divisor expansion.
The small-prime restriction can be included in the weights w. -/
def PlaceApprox (S : Finset Ω) (w : Ω → ℝ) (H : Ω → V → Finset (Ideal O))
    (T : Finset V) (A : Finset (Ideal O)) (D : ℕ) (α ε : ℝ) : Prop :=
  ∀ d ⊆ T ×ˢ A, (∏ i ∈ d, placeNorm i) ≤ D →
    |(∑ x ∈ S, w x * hitAll placeHit d (H x)) -
      (if Set.InjOn (Prod.snd : V × Ideal O → Ideal O) ↑d
        then α * primeMass (placeSupport d) else 0)| ≤ ε * primeMass (placeSupport d)

lemma PlaceApprox.forget (ha : PlaceApprox S w H T A D α ε) (hα : |α| ≤ 1) :
    PlaceApprox S w H T A D 0 (ε+1) := by
  intro d hd hD
  have h := ha d hd hD
  have hp := primeMass_nonneg (placeSupport d)
  split at h
  · simp only [zero_mul,ite_self,sub_zero,add_mul,one_mul]
    rw [← sub_zero (∑ x ∈ S, w x * hitAll placeHit d (H x))]
    apply (abs_sub_le _ (α * primeMass (placeSupport d)) 0).trans
    rw [sub_zero,abs_mul,abs_of_nonneg hp]
    exact add_le_add h (mul_le_of_le_one_left hp hα)
  · simp only [zero_mul,ite_self,add_mul,one_mul]
    exact h.trans (le_add_of_nonneg_right hp)

variable [Fintype V] [DecidableEq V]

lemma PlaceApprox.monomial (ha : PlaceApprox S w H T A D α ε) (hα : |α| ≤ 1)
    (hp : ∀ P ∈ A, Prime P) (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m) (hm₀ : 0 ≤ m)
    (hd : d ⊆ T ×ˢ A) (hD : (∏ i ∈ d, placeNorm i) ≤ D) :
    |(∑ x ∈ S, w x * hitAll placeHit d (H x)) - α * selIndependent A (hitAll placeHit d)| ≤
      (ε+m) * primeMass (placeSupport d) := by
  have h := ha d hd hD
  have ht (i) (hi : i ∈ d) := (mem_product.mp (hd hi)).2
  rw [selIndependent_hit ht,add_mul]
  split at h
  · rename_i hi
    have hp' := mul_nonneg hm₀ (primeMass_nonneg (placeSupport d))
    rw [primeMass,placeSupport,prod_image hi] at h hp' ⊢
    exact h.trans (le_add_of_nonneg_right hp')
  · rw [sub_zero] at h
    apply (abs_sub _ _).trans
    apply add_le_add h
    have hh : 0 ≤ ∏ i ∈ d, 1/(placeNorm i:ℝ) := prod_nonneg fun _ _ => by positivity
    rw [abs_mul,abs_of_nonneg hh]
    exact (mul_le_of_le_one_left hh hα).trans (placeSupport_loss hp hd hm ‹_›)

theorem HitPoly.transfer {B C : ℝ} {f : (V → Finset (Ideal O)) → ℝ}
    (hf : HitPoly placeNorm placeHit (T ×ˢ A) D B C f) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (ha : PlaceApprox S w H T A D α ε) (hα : |α| ≤ 1) (hε : 0 ≤ ε)
    (hp : ∀ P ∈ A, Prime P) (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m) (hm₀ : 0 ≤ m) :
    |(∑ x ∈ S, w x * f (H x)) - α * selIndependent A f| ≤
      C * (ε+m) * Real.exp ((2*B)^T.card * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) := by
  obtain ⟨c,hc,hd,he⟩ := hf
  let t (d : Finset (V × Ideal O)) :=
    (∑ x ∈ S, w x * hitAll placeHit d (H x)) - α * selIndependent A (hitAll placeHit d)
  have hsum : (∑ x ∈ S, w x * f (H x)) - α * selIndependent A f =
      ∑ d ∈ (T ×ˢ A).powerset, c d * t d := by
    simp only [t,selIndependent,he,mul_sub,sum_sub_distrib,mul_sum]
    rw [sum_comm,sum_comm (s := univ)]
    congr 1
    · exact sum_congr rfl fun d _ => sum_congr rfl fun x _ => by ring
    · exact sum_congr rfl fun d _ => sum_congr rfl fun x _ => by ring
  rw [hsum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (placeSupport_sum hB) (by positivity :
    0 ≤ C * (ε+m)))
  rw [mul_sum]
  refine sum_le_sum fun d hd' => ?_
  have hnon := primeMass_nonneg (placeSupport d)
  by_cases h : c d = 0
  · rw [h,zero_mul,abs_zero]
    positivity
  · rw [abs_mul]
    have hb := ha.monomial hα hp hm hm₀ (mem_powerset.mp hd') (hd d hd' h)
    exact (mul_le_mul (hc d hd') hb (abs_nonneg _) (by positivity)).trans_eq (by ring)

open Twenty.WedgeWalk

def selWalkError (A : Finset (Ideal O)) (D E n : ℕ) :=
  (4 + selVariance A D E)^n *
    Real.exp ((2 * (4096:ℝ)^n)^(2*n) * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ))

theorem selWalk_transfer {E n : ℕ} (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (b : Bool) (l : Slot n → V)
    (ha : PlaceApprox S w H (univ.image l) A (((D*E)^2)^n) α ε) (hα : |α| ≤ 1)
    (hε : 0 ≤ ε) (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m) (hm₀ : 0 ≤ m) :
    |(∑ x ∈ S, w x * selWalk A D E b l (H x))| ≤
      selWalkError A D E n * (if regular b l then ε + 1 + m else ε + m) := by
  have h₁ : (univ.image l).card ≤ 2*n :=
    card_image_le.trans (by simp [Slot])
  have h₂ : 1 ≤ (4096:ℝ)^n := one_le_pow₀ (by norm_num)
  have hc := selVariance_nonneg hp D E
  have h₃ : Real.exp ((2*(4096:ℝ)^n)^(univ.image l).card * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤
      Real.exp ((2*(4096:ℝ)^n)^(2*n) * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by norm_num) h₂) h₁) (sum_nonneg fun _ _ => by positivity))
  unfold selWalkError
  rw [mul_right_comm]
  split
  · have h := (selWalk_poly hp hD hE b l).transfer h₂ (by positivity)
      (ha.forget hα) (by norm_num) (by positivity) hp hm hm₀
    rw [zero_mul,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  · rename_i hl
    have h := (selWalk_poly hp hD hE b l).transfer h₂ (by positivity) ha hα hε hp hm hm₀
    rw [selWalk_irregular A D E hl,mul_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

end Transfer

section NoHit

variable {I Ω : Type*} {S : Finset Ω} {ε : ℝ}

/-- The inclusion-exclusion truncation in recursive form. At a hit the
remaining budget goes down by one. The factor 2 per selected coordinate
pays for all boundary branches by a single nonnegative product. -/
theorem weighted_nohit (T : Finset I) (a : I → Ω → ℝ) (p : I → ℝ)
    (ha : ∀ i ∈ T, ∀ x ∈ S, a i x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i ∈ T, p i ∈ Set.Icc (0:ℝ) 1)
    (hε : 0 ≤ ε) {M : ℝ} (hM : 0 ≤ M) {w : Ω → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x)
    {k : ℕ} (h : ∀ d ⊆ T, d.card ≤ k →
      |(∑ x ∈ S, w x * ∏ i ∈ d, a i x) - M * ∏ i ∈ d, p i| ≤
        ε * (M * ∏ i ∈ d, p i)) :
    |(∑ x ∈ S, w x * ∏ i ∈ T, (1-a i x)) - M * ∏ i ∈ T, (1-p i)| ≤
      M * (ε + 1/(2:ℝ)^k) * ∏ i ∈ T, (1 + 2*p i) := by
  induction T using Finset.induction_on generalizing k w M with
  | empty =>
    have he := h ∅ (by simp) (Nat.zero_le _)
    simp only [prod_empty,mul_one] at he ⊢
    apply he.trans
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM
  | @insert i T hi ih =>
    have hp' (j) (hj : j ∈ T) := hp j (mem_insert_of_mem hj)
    have ha' (j) (hj : j ∈ T) := ha j (mem_insert_of_mem hj)
    have hp₀ := (hp i (mem_insert_self _ _)).1
    have ha₀ (x) (hx : x ∈ S) := (ha i (mem_insert_self _ _) x hx).1
    cases k with
    | zero =>
      have he := h ∅ (by simp) (Nat.zero_le _)
      simp only [prod_empty,mul_one] at he
      have hl : 0 ≤ ∑ x ∈ S, w x * ∏ j ∈ insert i T, (1-a j x) :=
        sum_nonneg fun x hx => mul_nonneg (hw x hx) (prod_nonneg fun j hj =>
          sub_nonneg.mpr (ha j hj x hx).2)
      have hu : (∑ x ∈ S, w x * ∏ j ∈ insert i T, (1-a j x)) ≤ ∑ x ∈ S,w x :=
        sum_le_sum fun x hx => mul_le_of_le_one_right (hw x hx) (prod_le_one₀
          (fun j hj => sub_nonneg.mpr (ha j hj x hx).2) (fun j hj =>
            sub_le_self _ (ha j hj x hx).1))
      have hb : 0 ≤ M * ∏ j ∈ insert i T, (1-p j) :=
        mul_nonneg hM (prod_nonneg fun j hj => sub_nonneg.mpr (hp j hj).2)
      have hc : M * (∏ j ∈ insert i T, (1-p j)) ≤ M :=
        mul_le_of_le_one_right hM (prod_le_one₀ (fun j hj => sub_nonneg.mpr (hp j hj).2)
          (fun j hj => sub_le_self _ (hp j hj).1))
      rw [pow_zero,div_one]
      apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ M*(ε+1))
        (one_le_prod₀ (fun j hj => le_add_of_nonneg_right
          (mul_nonneg (by norm_num) (hp j hj).1))))
      exact abs_le.mpr ⟨by nlinarith,by nlinarith [(abs_le.mp he).2]⟩
    | succ k =>
      have h₁ := ih ha' hp' hM hw (k := k+1) (fun d hd => h d (hd.trans (subset_insert _ _)))
      have h₂ := ih ha' hp' (mul_nonneg hM hp₀)
        (w := fun x => w x * a i x) (fun x hx => mul_nonneg (hw x hx) (ha₀ x hx))
        (k := k) (by
          intro d hd hk
          have hni : i ∉ d := fun hh => hi (hd hh)
          have h' := h (insert i d) (insert_subset_insert i hd)
            (by rw [card_insert_of_notMem hni]; exact Nat.succ_le_succ hk)
          simpa only [prod_insert hni,← mul_assoc] using h')
      have he : (∑ x ∈ S,w x * ∏ j ∈ insert i T,(1-a j x)) -
          M * ∏ j ∈ insert i T, (1-p j) =
          ((∑ x ∈ S,w x * ∏ j ∈ T,(1-a j x)) - M * ∏ j ∈ T,(1-p j)) -
          ((∑ x ∈ S,w x * a i x * ∏ j ∈ T,(1-a j x)) - M*p i * ∏ j ∈ T,(1-p j)) := by
        simp only [prod_insert hi,sub_mul,one_mul,mul_sub,sum_sub_distrib,← mul_assoc]
        ring
      rw [he,prod_insert hi]
      apply ((abs_sub _ _).trans (add_le_add h₁ h₂)).trans
      have hg : 0 ≤ ∏ j ∈ T, (1 + 2*p j) := prod_nonneg fun j hj => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hp' j hj).1)
      have h₃ : 0 ≤ M*p i*ε*∏ j ∈ T, (1 + 2*p j) := by positivity
      rw [pow_succ]
      apply le_of_sub_nonneg
      convert h₃ using 1
      ring

end NoHit

section CRTEvents

variable {Ω P : Type*} {S : Finset Ω} {w : Ω → ℝ} {F : P → Type*}
  [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
  {a : Ω → ∀ p, F p} {T : Finset P} {ε : ℝ}

theorem CRTApprox.subsets (h : CRTApprox S w F a T ε) (R : ∀ p, Finset (F p)) :
    |(∑ x ∈ S, w x * ∏ p ∈ T, if a x p ∈ R p then (1:ℝ) else 0) -
      ∏ p ∈ T, ((R p).card:ℝ) / Fintype.card (F p)| ≤
      ε * ∏ p ∈ T, ((R p).card:ℝ) / Fintype.card (F p) := by
  let Y := T.pi R
  let W := ∏ p ∈ T, 1/(Fintype.card (F p):ℝ)
  let y (r : ∀ p ∈ T, F p) (p : P) : F p :=
    if hp : p ∈ T then r p hp else Classical.choice (inferInstance : Nonempty (F p))
  let g (x : Ω) (r : ∀ p ∈ T, F p) : ℝ :=
    if ∀ p ∈ T, a x p = y r p then 1 else 0
  have h₁ (x : Ω) : (∏ p ∈ T, if a x p ∈ R p then (1:ℝ) else 0) = ∑ r ∈ Y, g x r := by
    have hsum (p : P) : (if a x p ∈ R p then (1:ℝ) else 0) =
        ∑ b ∈ R p, if a x p = b then (1:ℝ) else 0 := by simp
    simp_rw [hsum]
    rw [prod_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold g
    split
    · rename_i hy
      refine prod_eq_one fun p _ => ite_eq_left ?_
      simpa [y,p.property] using hy p.val p.property
    · rename_i hy
      push Not at hy
      obtain ⟨p,hp,h⟩ := hy
      have hne : a x p ≠ r p hp := by simpa [y,hp] using h
      exact prod_eq_zero (mem_univ (⟨p,hp⟩ : ↥T)) (ite_eq_right hne)
  have h₂ : (∏ p ∈ T, ((R p).card:ℝ) / Fintype.card (F p)) = ∑ _r ∈ Y,W := by
    rw [sum_const,nsmul_eq_mul]
    unfold Y W
    rw [card_pi,Nat.cast_prod,← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by ring
  simp only [h₁,h₂,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun r _ => h (y r)

def noHitMass (F : P → Type*) [∀ i, Fintype (F i)] (R : ∀ p, Finset (F p))
    (J : Finset P) : ℝ :=
  ∏ p ∈ J, (1 - ((R p).card:ℝ)/Fintype.card (F p))

def noHitCost (F : P → Type*) [∀ i, Fintype (F i)] (R : ∀ p, Finset (F p))
    (J : Finset P) (ε : ℝ) (k : ℕ) : ℝ :=
  (ε + 1/(2:ℝ)^k) * ∏ p ∈ J, (1 + 2 * (((R p).card:ℝ)/Fintype.card (F p)))

def avoids (J : Finset P) (R : ∀ p, Finset (F p)) (a : Ω → ∀ p,F p) (x : Ω) : ℝ :=
  ∏ p ∈ J, (1 - if a x p ∈ R p then (1:ℝ) else 0)

lemma noHitMass_bounds (R : ∀ p, Finset (F p)) (J : Finset P) :
    noHitMass F R J ∈ Set.Icc (0:ℝ) 1 := by
  have h (p : P) : 0 ≤ 1 - ((R p).card:ℝ)/Fintype.card (F p) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast card_le_univ (R p)) (by positivity))
  exact ⟨prod_nonneg fun p _ => h p, prod_le_one₀ (fun p _ => h p)
    (fun p _ => sub_le_self _ (by positivity))⟩

lemma noHitCost_nonneg (R : ∀ p, Finset (F p)) (J : Finset P) (k : ℕ)
    (hε : 0 ≤ ε) : 0 ≤ noHitCost F R J ε k := by
  unfold noHitCost
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)

theorem CRTApprox.nohit {J : Finset P} {k : ℕ} (hε : 0 ≤ ε)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hd : Disjoint T J)
    (h : ∀ d ⊆ J, d.card ≤ k → CRTApprox S w F a (T ∪ d) ε)
    (y : ∀ p,F p) (R : ∀ p, Finset (F p)) :
    |(∑ x ∈ S, w x * (if ∀ p ∈ T, a x p = y p then 1 else 0) * avoids J R a x) -
      (∏ p ∈ T, 1/(Fintype.card (F p):ℝ)) * noHitMass F R J| ≤
      (∏ p ∈ T, 1/(Fintype.card (F p):ℝ)) * noHitCost F R J ε k := by
  let p (i : P) := ((R i).card:ℝ)/Fintype.card (F i)
  let χ (i : P) (x : Ω) : ℝ := if a x i ∈ R i then 1 else 0
  let g (x : Ω) : ℝ := if ∀ p ∈ T, a x p = y p then 1 else 0
  let M := ∏ i ∈ T, 1/(Fintype.card (F i):ℝ)
  have hp (i) (_ : i ∈ J) : p i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold p; positivity,
      div_le_one_of_le₀ (by exact_mod_cast card_le_univ (R i)) (by positivity)⟩
  have hχ (i) (_ : i ∈ J) (x) (_ : x ∈ S) : χ i x ∈ Set.Icc (0:ℝ) 1 := by
    unfold χ
    split <;> simp
  have hg (x) (hx : x ∈ S) : 0 ≤ w x * g x :=
    mul_nonneg (hw x hx) (by unfold g; split <;> simp)
  unfold noHitCost noHitMass
  rw [← mul_assoc M]
  apply weighted_nohit J χ p hχ hp hε (prod_nonneg fun _ _ => by positivity) hg
  intro d hd' hk
  let Q (i : P) := if i ∈ T then ({y i} : Finset (F i)) else R i
  have he₁ (x : Ω) :
      (∏ i ∈ T, if a x i ∈ Q i then (1:ℝ) else 0) = g x := by
    unfold g
    split
    · rename_i hy
      exact prod_eq_one fun i hi => by simp [Q,hi,hy i hi]
    · rename_i hy
      push Not at hy
      obtain ⟨i,hi,hne⟩ := hy
      exact prod_eq_zero hi (by simp [Q,hi,hne])
  have he₂ : (∏ i ∈ T, ((Q i).card:ℝ)/Fintype.card (F i)) = M :=
    prod_congr rfl fun i hi => by simp [Q,hi]
  have he₃ (i) (hi : i ∈ d) : Q i = R i :=
    ite_eq_right (disjoint_right.mp hd (hd' hi))
  have he₄ (x : Ω) :
      (∏ i ∈ d, if a x i ∈ Q i then (1:ℝ) else 0) = ∏ i ∈ d,χ i x :=
    prod_congr rfl fun i hi => by simp only [he₃ i hi,χ]
  have he₅ : (∏ i ∈ d, ((Q i).card:ℝ)/Fintype.card (F i)) = ∏ i ∈ d,p i :=
    prod_congr rfl fun i hi => by simp only [he₃ i hi,p]
  have h' := (h d hd' hk).subsets Q
  simpa only [prod_union (hd.mono_right hd'),he₁,he₂,he₄,he₅,← mul_assoc] using h'

end CRTEvents

section PlaceCRT

variable {Ω V : Type*} {S : Finset Ω} {w : Ω → ℝ} {F : Ideal O → Type*}
    [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
    {a : Ω → ∀ P, F P} {y : V → ∀ P,F P} {J A : Finset (Ideal O)}
    {T : Finset V} {D E k n : ℕ} {ε : ℝ}

def unitTargets (T : Finset V) (y : V → ∀ P,F P) (P : Ideal O) : Finset (F P) :=
  T.image (fun v => y v P)

def unitAvoids (J : Finset (Ideal O)) (a : Ω → ∀ P,F P) (y : V → ∀ P,F P)
    (x : Ω) (v : V) : ℝ :=
  ∏ P ∈ J, (1 - if a x P = y v P then (1:ℝ) else 0)

def largeHits (A : Finset (Ideal O)) (a : Ω → ∀ P,F P) (y : V → ∀ P,F P)
    (x : Ω) (v : V) :=
  A.filter fun P => a x P = y v P

def selPlaceX (J A : Finset (Ideal O)) (D E : ℕ) (a : Ω → ∀ P,F P) (y : V → ∀ P,F P)
    (x : Ω) (v : V) :=
  unitAvoids J a y x v * selCentered A D E (largeHits A a y x v)

def selPlaceY (J A : Finset (Ideal O)) (D E : ℕ) (a : Ω → ∀ P,F P) (y : V → ∀ P,F P)
    (x : Ω) (v : V) :=
  unitAvoids J a y x v * selVariance A D E

omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] in
private lemma largeHits_unique {d : Finset (V × Ideal O)} (hd : d ⊆ T ×ˢ A)
    (hy : ∀ P ∈ A, Set.InjOn (fun v => y v P) (↑T))
    {x : Ω} (hx : ∀ i ∈ d, placeHit i (largeHits A a y x)) :
    Set.InjOn (Prod.snd : V × Ideal O → Ideal O) ↑d := by
  rintro ⟨v,P⟩ hv ⟨u,Q⟩ hu he
  change P = Q at he
  subst Q
  have hv' := mem_product.mp (hd hv)
  have hu' := mem_product.mp (hd hu)
  exact Prod.ext (hy P hv'.2 hv'.1 hu'.1
    ((mem_filter.mp (hx _ hv)).2.symm.trans (mem_filter.mp (hx _ hu)).2)) rfl

omit [∀ P,Fintype (F P)] in
private lemma largeHits_class {d : Finset (V × Ideal O)} (hd : d ⊆ T ×ˢ A)
    (hi : Set.InjOn (Prod.snd : V × Ideal O → Ideal O) ↑d)
    (a : Ω → ∀ P,F P) (y : V → ∀ P,F P) :
    ∃ r : ∀ P,F P, ∀ x, hitAll placeHit d (largeHits A a y x) =
      if ∀ P ∈ placeSupport d, a x P = r P then (1:ℝ) else 0 := by
  have hh (P) (hP : P ∈ placeSupport d) : ∃ i ∈ d, i.2 = P := mem_image.mp hP
  choose i hi₁ hi₂ using hh
  let r (P) := if hP : P ∈ placeSupport d then y (i P hP).1 P
    else Classical.choice (inferInstance : Nonempty (F P))
  have h (j) (hj : j ∈ d) : r j.2 = y j.1 j.2 := by
    have hP : j.2 ∈ placeSupport d := mem_image_of_mem Prod.snd hj
    have he : i j.2 hP = j := hi (hi₁ _ hP) hj (hi₂ _ hP)
    unfold r
    rw [dite_eq_left hP,he]
  refine ⟨r,fun x => ?_⟩
  have he : (∀ j ∈ d, placeHit j (largeHits A a y x)) ↔
      ∀ P ∈ placeSupport d, a x P = r P := by
    constructor
    · intro hx P hP
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hP
      rw [h j hj]
      exact (mem_filter.mp (hx j hj)).2
    · intro hx j hj
      exact mem_filter.mpr ⟨(mem_product.mp (hd hj)).2,
        (hx j.2 (mem_image_of_mem _ hj)).trans (h j hj)⟩
  simp only [hitAll,he]

variable [DecidableEq V]

theorem placeApprox_of_CRT (hp : ∀ P ∈ A, Prime P) (hJ : Disjoint A J)
    (hF : ∀ P ∈ A, Fintype.card (F P) = Ideal.absNorm P)
    (hy : ∀ P ∈ A, Set.InjOn (fun v => y v P) (↑T))
    (hw : ∀ x ∈ S, 0 ≤ w x) (hε : 0 ≤ ε)
    (h : ∀ t ⊆ A, (∏ P ∈ t,Ideal.absNorm P) ≤ D →
      ∀ d ⊆ J, d.card ≤ k → CRTApprox S w F a (t ∪ d) ε) :
    PlaceApprox S (fun x => w x * avoids J (unitTargets T y) a x)
      (largeHits A a y) T A D (noHitMass F (unitTargets T y) J)
      (noHitCost F (unitTargets T y) J ε k) := by
  intro d hd hD
  have ht := placeSupport_subset hd
  split
  · rename_i hi
    obtain ⟨r,hr⟩ := largeHits_class hd hi a y
    have h' := CRTApprox.nohit hε hw (hJ.mono_left ht)
      (h _ ht ((placeSupport_norm hp hd).trans hD)) r (unitTargets T y)
    have he : (∏ P ∈ placeSupport d, 1/(Fintype.card (F P):ℝ)) =
        primeMass (placeSupport d) :=
      prod_congr rfl fun P hP => by rw [hF P (ht hP)]
    rw [he, mul_comm (primeMass _),mul_comm (primeMass _)] at h'
    simp only [hr]
    simpa only [mul_right_comm (w _)] using h'
  · rename_i hi
    have he (x : Ω) : hitAll placeHit d (largeHits A a y x) = 0 :=
      ite_eq_right (fun h => hi (largeHits_unique hd hy h))
    simp only [he,mul_zero,sum_const_zero,sub_zero,abs_zero]
    exact mul_nonneg (noHitCost_nonneg _ _ _ hε) (primeMass_nonneg _)

open Twenty.WedgeWalk

omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] in
theorem selWalk_places (J A : Finset (Ideal O)) (D E : ℕ)
    (a : Ω → ∀ P,F P) (y : V → ∀ P,F P) (x : Ω) (b : Bool) (l : Slot n → V) :
    model b (selPlaceX J A D E a y x) (selPlaceY J A D E a y x) l =
      avoids J (unitTargets (univ.image l) y) a x * selWalk A D E b l (largeHits A a y x) := by
  by_cases h : ∀ P ∈ J, a x P ∉ unitTargets (univ.image l) y P
  · have hu (e : Slot n) : unitAvoids J a y x (l e) = 1 := by
      refine prod_eq_one fun P hP => ?_
      have hn : a x P ≠ y (l e) P := fun he =>
        h P hP (mem_image.mpr ⟨l e,mem_image_of_mem _ (mem_univ _),he.symm⟩)
      simp [hn]
    have hv : avoids J (unitTargets (univ.image l) y) a x = 1 :=
      prod_eq_one fun P hP => by simp [h P hP]
    simp only [hv,one_mul,selWalk,model,selPlaceX,selPlaceY,hu]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : b = true ∧ l (false,i) = l (true,i)
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  · push Not at h
    obtain ⟨P,hP,h⟩ := h
    have hv : avoids J (unitTargets (univ.image l) y) a x = 0 :=
      prod_eq_zero hP (by simp [h])
    obtain ⟨v,hv',he⟩ := mem_image.mp h
    obtain ⟨⟨c,j⟩,_,rfl⟩ := mem_image.mp hv'
    have hu : unitAvoids J a y x (l (c,j)) = 0 :=
      prod_eq_zero hP (by simp [he.symm])
    rw [hv,zero_mul]
    refine prod_eq_zero (mem_univ j) ?_
    cases c
    · simp [selPlaceX,selPlaceY,hu]
    · by_cases h : l (false,j) = l (true,j)
      · simp [selPlaceX,selPlaceY,hu,h]
      · simp [selPlaceX,hu,h]

end PlaceCRT

section Growth

def selWalkPower (n : ℕ) : ℕ := 67*n + 2*(2*4096^n)^(2*n)

def selWalkGap (L : ℝ) (n k : ℕ) (ε m : ℝ) :=
  (ε + 1/(2:ℝ)^k) * L^(8*n) + m

def SelScale (L : ℝ) : Prop :=
  2 ≤ L ∧ ∀ A : Finset (Ideal O), (∀ P ∈ A, Prime P) →
    (∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L) →
    (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ 2 * Real.log L ∧
    (selMean A fun B => selEnvelope A B ^ 4) ≤ L^64

theorem selScale_eventually : ∀ᶠ L : ℝ in atTop, SelScale L := by
  filter_upwards [prime_reciprocal_le,selEnvelope_moment,eventually_ge_atTop (2:ℝ)]
    with L h₁ h₂ h₃
  exact ⟨h₃, fun A hp hA => ⟨h₁ A hp hA,h₂ A hp hA 4⟩⟩

open Twenty.WedgeWalk
variable {Ω V : Type*} {S : Finset Ω} {w : Ω → ℝ} {F : Ideal O → Type*}
    [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
    {a : Ω → ∀ P, F P} {y : V → ∀ P,F P} {J A : Finset (Ideal O)}
    {D E k n : ℕ} {L ε m : ℝ}

lemma SelScale.variance (hs : SelScale L) (hp : ∀ P ∈ A, Prime P)
    (hA : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    4 + selVariance A D E ≤ L^67 := by
  have h₁ := (hs.2 A hp hA).2
  have h₂ : 1 ≤ L := by linarith [hs.1]
  have h₃ : 1 ≤ L^64 := one_le_pow₀ h₂
  rw [show (67:ℕ) = 3+64 by rfl,pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs.1 3)
    (by positivity : 0 ≤ L^64))
  linarith [selVariance_le hp hD hE]

omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] in
lemma SelScale.placeY (hs : SelScale L) (hp : ∀ P ∈ A, Prime P)
    (hA : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (x : Ω) (v : V) : |selPlaceY J A D E a y x v| ≤ L^67 := by
  have h : |unitAvoids J a y x v| ≤ 1 := by
    unfold unitAvoids
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => by split <;> norm_num
  have hn := selVariance_nonneg hp D E
  rw [selPlaceY,abs_mul,abs_of_nonneg hn]
  exact (mul_le_of_le_one_left hn h).trans (by linarith [hs.variance hp hA hD hE])

lemma SelScale.walk (hs : SelScale L) (hp : ∀ P ∈ A, Prime P)
    (hA : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (n : ℕ) : selWalkError A D E n ≤ L^selWalkPower n := by
  have h₁ := (hs.2 A hp hA).1
  have h₂ : 0 < L := by linarith [hs.1]
  have h₃ := selVariance_nonneg hp D E
  rw [selWalkError,selWalkPower,pow_add,pow_mul L 67 n]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (hs.variance hp hA hD hE) n) _
    (Real.exp_pos _).le (by positivity)
  rw [← Real.exp_log h₂, ← Real.exp_nat_mul,Real.exp_le_exp]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ (2*(4096:ℝ)^n)^(2*n))).trans_eq (by ring)

omit [∀ P,Nonempty (F P)] in
lemma SelScale.nohit (hs : SelScale L) (hp : ∀ P ∈ J, Prime P)
    (hJ : ∀ P ∈ J, (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hF : ∀ P ∈ J, Fintype.card (F P) = Ideal.absNorm P) (hε : 0 ≤ ε)
    (T : Finset V) (hT : T.card ≤ 2*n) (y : V → ∀ P,F P) (k : ℕ) :
    noHitCost F (unitTargets T y) J ε k ≤ (ε + 1/(2:ℝ)^k)*L^(8*n) := by
  have h₁ := (hs.2 J hp hJ).1
  have h₂ : 0 < L := by linarith [hs.1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (b := Real.exp ((4*n:ℝ) * ∑ P ∈ J, 1/(Ideal.absNorm P:ℝ)))
  · rw [mul_sum,Real.exp_sum]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro P hP
    have ht : ((unitTargets T y P).card:ℝ) ≤ 2*n := by
      exact_mod_cast (show (unitTargets T y P).card ≤ 2*n from card_image_le.trans hT)
    rw [hF P hP,add_comm]
    apply le_trans _ (Real.add_one_le_exp _)
    apply add_le_add_left
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [← Real.exp_log h₂, ← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (4*n:ℝ))).trans_eq (by ring)

variable [DecidableEq V] [Fintype V]

/-- Moments of the true residue model. Only the level, the number of
small-prime intersections, and the two displayed relative errors enter. -/
theorem selWalk_models (hs : SelScale L)
    (hp : ∀ P ∈ A, Prime P) (hA : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hp' : ∀ P ∈ J, Prime P) (hJ : ∀ P ∈ J, (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hd : Disjoint A J) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (hF : ∀ P ∈ A ∪ J, Fintype.card (F P) = Ideal.absNorm P)
    (hy : ∀ P ∈ A, Function.Injective (fun v => y v P))
    (hw : ∀ x ∈ S, 0 ≤ w x) (hε : 0 ≤ ε)
    (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m) (hm₀ : 0 ≤ m)
    (h : ∀ t ⊆ A, (∏ P ∈ t,Ideal.absNorm P) ≤ ((D*E)^2)^n →
      ∀ d ⊆ J, d.card ≤ k → CRTApprox S w F a (t ∪ d) ε)
    (b : Bool) (l : Slot n → V) :
    models b S w (selPlaceX J A D E a y) (selPlaceY J A D E a y) l ≤
      L^selWalkPower n * (selWalkGap L n k ε m + if regular b l then 1 else 0) := by
  let T := univ.image l
  have hT : T.card ≤ 2*n := card_image_le.trans (by simp [Slot])
  have h₁ := placeApprox_of_CRT hp hd (fun P hP => hF P (mem_union_left _ hP))
    (T := T) (fun P hP => (hy P hP).injOn) hw hε h
  have ha := noHitMass_bounds (unitTargets T y) J
  have ha' := noHitCost_nonneg (unitTargets T y) J k hε
  have h₂ := selWalk_transfer hp hD hE b l h₁ (by rw [abs_of_nonneg ha.1]; exact ha.2)
    ha' hm hm₀
  rw [models]
  simp only [selWalk_places,← mul_assoc]
  apply (le_abs_self _).trans (h₂.trans _)
  have h₃ := hs.nohit hp' hJ (fun P hP => hF P (mem_union_right _ hP)) hε T hT y k
  have h₄ : 0 < L := by linarith [hs.1]
  apply mul_le_mul (hs.walk hp hA hD hE n) _ _ (by positivity)
  · unfold selWalkGap T at *
    split <;> linarith
  · unfold T at ha'
    split <;> positivity

end Growth
end Twenty
end
end

