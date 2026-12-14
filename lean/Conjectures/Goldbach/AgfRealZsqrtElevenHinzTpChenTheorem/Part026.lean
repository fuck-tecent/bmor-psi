import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part025
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part024
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part015
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part022

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part026.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzDirectIdealWeight
open Zsqrt3Chen.HinzDirectWeightLogic
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI GoldenDirectSieve
open UniqueFactorizationMonoid
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private noncomputable def realIdealNorm : Id →* ℝ where
  toFun := normI
  map_one' := by simp [normI,← Ideal.absNorm_eq_natCard]
  map_mul' := normI_mul

theorem sorted_prime_factors (q : Id) (hq : q≠⊥) :
    ∃ L : List Id, (L : Multiset Id)=normalizedFactors q ∧
      L.Pairwise (fun p t => normI p≤ normI t) ∧
      L.prod=q ∧ ∀ p∈L,Prime p := by
  obtain ⟨B,hB⟩ : ∃ B : List Id, (B : Multiset Id)=normalizedFactors q := by
    induction normalizedFactors q using Multiset.induction_on with
    | empty => exact ⟨[],rfl⟩
    | cons a s ih =>
      obtain ⟨B,rfl⟩ := ih
      exact ⟨a::B,rfl⟩
  let R (p t : Id) := normI p≤ normI t
  letI : IsTrans Id R := ⟨fun _ _ _ h h' => le_trans h h'⟩
  letI : Std.Total R := ⟨fun p t => le_total (normI p) (normI t)⟩
  let L := B.mergeSort (fun a b => decide (R a b))
  have hperm : L.Perm B := List.mergeSort_perm _ _
  have hL : (L : Multiset Id)=normalizedFactors q :=
    (Quot.sound hperm).trans hB
  refine ⟨L,hL,List.pairwise_mergeSort' R B,?_,?_⟩
  · simpa using (congrArg Multiset.prod hL).trans (Ideal.prod_normalizedFactors_eq_self hq)
  · intro p hp
    apply prime_of_normalized_factor p
    rw [←hL]
    exact hp


theorem actual_ideal_correction {q : Id} (hq : q≠⊥) (hsf : (normalizedFactors q).Nodup)
    {x U z : ℝ} (hU : 1≤ U) (hUx : U^3=x) (hbudget : normI q< x)
    (hrough : ∀ p : Id, Prime p → p∣q → z< normI p)
    (hcount : 2<(normalizedFactors q).card) :
    (∃ p t : Id, Prime p ∧ Prime t ∧ p≠t ∧ p∣q ∧ t∣q ∧
      z< normI p ∧ z< normI t ∧ normI p< U ∧ normI t< U) ∨
    (∃ p t u : Id, Prime p ∧ Prime t ∧ Prime u ∧ q=p*t*u ∧
      z< normI p ∧ normI p< U ∧ U≤ normI t ∧ normI t≤ normI u ∧ (normI t)^2< x/normI p) := by
  obtain ⟨L,hL,hord,hprod,hp⟩ := sorted_prime_factors q hq
  have hc : 2< L.length := by simpa only [←hL,Multiset.coe_card] using hcount
  match L with
  | [] => simp at hc
  | [_] => simp at hc
  | [_,_] => simp at hc
  | p::t::u::T =>
    obtain ⟨hpAll,htail⟩ := List.pairwise_cons.mp hord
    obtain ⟨htAll,hut⟩ := List.pairwise_cons.mp htail
    have pP := hp p (by simp)
    have tP := hp t (by simp)
    have uP := hp u (by simp)
    have hdp : p∣q := hprod ▸ List.dvd_prod (by simp : p∈p::t::u::T)
    have hdt : t∣q := hprod ▸ List.dvd_prod (by simp : t∈p::t::u::T)
    have hN : (((p::t::u::T).map normI).prod)< x := by
      have h := map_list_prod realIdealNorm (p::t::u::T)
      change _ = ((List.map normI (p::t::u::T)).prod) at h
      rw [hprod] at h
      rw [←h]
      exact hbudget
    have htU : normI t≤ normI u := htAll _ (by simp)
    have hz := corrected_three_or_more hU hUx (normI_ge_one pP.ne_zero) (hpAll _ (by simp))
      htU (R := T.map normI) (fun v hv => by
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
        exact (List.pairwise_cons.mp hut).1 _ hw) hN
    rcases hz with hh | ⟨hT,hpU,hUt,htx⟩
    · have hn : (p::t::u::T).Nodup := by simpa only [←hL,Multiset.coe_nodup] using hsf
      have hpne : p≠t := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
      exact Or.inl ⟨p,t,pP,tP,hpne,hdp,hdt,hrough p pP hdp,hrough t tP hdt,hh.1,hh.2⟩
    · have hnil : T=[] := List.map_eq_nil_iff.mp hT
      have hqeq : q=p*t*u := by simpa [hnil,mul_assoc] using hprod.symm
      exact Or.inr ⟨p,t,u,pP,tP,uP,hqeq,hrough p pP hdp,hpU,hUt,htU,htx⟩

end Zsqrt3Chen.HinzDirectIdealWeight

end

section
namespace Zsqrt3Chen.HinzDirectChenWeight
open HinzDirectIdealWeight HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def smallRow (ξ : GZ) (x : ℝ) (q : Id) : Finset Id :=
  (lemma2PaperPrimes ξ x).filter (fun p => p∣q)

noncomputable def tripleRow (ξ : GZ) (x : ℝ) (q : Id) : Finset Pair :=
  (paperPairs ξ x).filter (fun m => ¬m.1∣prin ξ ∧ ∃ p : Id, Prime p ∧ q=pairIdeal m*p)

noncomputable def pointWeight (ξ : GZ) (x : ℝ) (q : Id) : ℝ :=
  1-((smallRow ξ x q).card:ℝ)/2-((tripleRow ξ x q).card:ℝ)/2

theorem pointWeight_le_indicator {ξ : GZ} {x : ℝ} (hx : 1< x) {q : Id} (hq : q≠⊥)
    (hbudget : normI q< x) (hsf : (normalizedFactors q).Nodup)
    (hrough : ∀ p : Id, Prime p → p∣q → lemma2PaperZ x< normI p)
    (hcop : ∀ p : Id, Prime p → p∣q → normI p< x^(1/3:ℝ) → ¬p∣prin ξ) :
    pointWeight ξ x q ≤ if (normalizedFactors q).card ≤ 2 then 1 else 0 := by
  have h1 : 0≤((smallRow ξ x q).card:ℝ) := Nat.cast_nonneg _
  have h2 : 0≤((tripleRow ξ x q).card:ℝ) := Nat.cast_nonneg _
  by_cases hcard : (normalizedFactors q).card≤2
  · rw [if_pos hcard,pointWeight]; linarith
  rw [if_neg hcard,pointWeight]
  let U := x^(1/3:ℝ)
  have hU : 1≤ U := Real.one_le_rpow hx.le (by norm_num)
  have hUx : U^3=x := by
    rw [show U^3=U^(3:ℝ) by norm_num]
    unfold U
    rw [←Real.rpow_mul (zero_le_one.trans hx.le)]
    norm_num
  have hsmall {p : Id} (hp : Prime p) (hd : p∣q) (hN : normI p< U) :
      p∈smallRow ξ x q := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
      (mem_bounded (zero_le_one.trans hU)).mpr ⟨hp.ne_zero,hN.le⟩,
      hp,hrough p hp hd,hN,hcop p hp hd hN⟩,hd⟩
  rcases actual_ideal_correction hq hsf hU hUx hbudget hrough (lt_of_not_ge hcard) with
    ⟨p,t,hp,ht,hne,hdp,hdt,_,_,hpN,htN⟩ | ⟨p,t,u,hp,ht,hu,hQ,hpz,hpN,htN,_,hb⟩
  · have hh : 2≤(smallRow ξ x q).card := by
      apply Finset.one_lt_card.mpr
      exact ⟨p,hsmall hp hdp hpN,t,hsmall ht hdt htN,hne⟩
    have hh' : (2:ℝ)≤(smallRow ξ x q).card := by exact_mod_cast hh
    linarith
  · have hpQ : p∣q := ⟨t*u,by simpa [mul_assoc] using hQ⟩
    have hpC := hcop p hp hpQ hpN
    have hS : normI t< Real.sqrt (x/normI p) :=
      (Real.lt_sqrt (zero_le_one.trans (normI_ge_one ht.ne_zero))).mpr hb
    have hm : (p,t)∈paperPairs ξ x := (mem_paperPairs hx).mpr ⟨hp,ht,hpz.le,hpN,htN,hS⟩
    have hh : 1≤(tripleRow ξ x q).card := Finset.card_pos.mpr
      ⟨(p,t),Finset.mem_filter.mpr ⟨hm,hpC,u,hu,hQ⟩⟩
    by_cases hs : 1≤(smallRow ξ x q).card
    · have hh' : (1:ℝ)≤(tripleRow ξ x q).card := by exact_mod_cast hh
      have hs' : (1:ℝ)≤(smallRow ξ x q).card := by exact_mod_cast hs
      linarith
    · exact False.elim (hs (Finset.card_pos.mpr ⟨p,hsmall hp hpQ hpN⟩))

theorem avoiding_xi_of_large_omega {ξ β : GZ} {U : ℝ}
    (hω : Prime (prin (ξ-β))) (hU : U≤ normI (prin (ξ-β)))
    {p : Id} (hp : Prime p) (hb : p∣prin β) (hN : normI p< U) : ¬p∣prin ξ := by
  intro hξ
  have hb' : β∈p := (Ideal.dvd_iff_le.mp hb) (Ideal.subset_span (Set.mem_singleton β))
  have hξ' : ξ∈p := (Ideal.dvd_iff_le.mp hξ) (Ideal.subset_span (Set.mem_singleton ξ))
  have hd : p∣prin (ξ-β) :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (by simpa using p.sub_mem hξ' hb'))
  have hr := ((hp.dvd_prime_iff_associated hω).mp hd).dvd_dvd.2
  exact (not_lt_of_ge (hU.trans (normI_le_of_dvd hp.ne_zero hr))) hN


theorem direct_weight_sum_box {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (B : Finset GZ) (hB : B ⊆ strictBox ht hn hr hs)
    (hx : 1<σ r ξ*σ s ξ)
    (hω : ∀ β∈B, Prime (prin (ξ-β)) ∧
      (σ r ξ*σ s ξ)^(1/3:ℝ)≤ normI (prin (ξ-β)))
    (hrgh : ∀ β∈B, ∀ p : Id, Prime p → p∣prin β → lemma2PaperZ (σ r ξ*σ s ξ)< normI p)
    (hsf : ∀ β∈B, (normalizedFactors (prin β)).Nodup) :
    (B.card:ℝ) - (∑ β∈B,((smallRow ξ (σ r ξ*σ s ξ) (prin β)).card:ℝ))/2
      - (∑ β∈B,((tripleRow ξ (σ r ξ*σ s ξ) (prin β)).card:ℝ))/2 ≤
      ((B.filter fun β => (normalizedFactors (prin β)).card≤2).card:ℝ) := by
  let x := σ r ξ*σ s ξ
  have hpt (β : GZ) (hβ : β∈B) : pointWeight ξ x (prin β) ≤
      if (normalizedFactors (prin β)).card≤2 then 1 else 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hr hs).mp (hB hβ)
    have hne : β≠0 := by rintro rfl; simp [σ] at h1
    have hN : normI (prin β)< x := by
      rw [norm_prin ht hn h1.le h3.le]
      exact (mul_lt_mul_of_pos_right h2 h3).trans_le (mul_le_mul_of_nonneg_left h4.le hr.le)
    exact pointWeight_le_indicator hx (prin_ne hne) hN (hsf β hβ) (hrgh β hβ)
      (fun p hp hd hN => avoiding_xi_of_large_omega (hω β hβ).1 (hω β hβ).2 hp hd hN)
  have hsum := Finset.sum_le_sum hpt
  simp only [pointWeight,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  rw [← Finset.sum_div,← Finset.sum_div] at hsum
  rw [← Finset.sum_filter] at hsum
  simpa [x] using hsum

end Zsqrt3Chen.HinzDirectChenWeight

end

section
namespace Zsqrt3Chen.HinzIdealRosser
open HinzRosserPruning HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def idealSize : Id→*ℝ where
  toFun := normI
  map_one' := by simp [normI,← Ideal.absNorm_eq_natCard]
  map_mul' := normI_mul

theorem idealSize_nonneg (p : Id) : 0 ≤ idealSize p := Nat.cast_nonneg _

theorem list_prime_product {P : List Id} (hp : ∀ p∈P,Prime p) :
    P.prod≠0 ∧ normalizedFactors P.prod = (P : Multiset Id) := by
  induction P with
  | nil => simpa only [List.prod_nil, Multiset.coe_nil, normalizedFactors_one] using (show (1:Id)≠0 ∧ (0:Multiset Id)=0 from ⟨one_ne_zero,rfl⟩)
  | cons p P ih =>
    have hP := ih (fun a ha => hp a (by simp [ha]))
    have hp' := hp p (by simp)
    simp only [List.prod_cons]
    refine ⟨mul_ne_zero hp'.ne_zero hP.1,?_⟩
    rw [normalizedFactors_mul hp'.ne_zero hP.1,normalizedFactors_irreducible hp'.irreducible,hP.2]
    simp

theorem prime_product_unique_on_sublists {L P Q : List Id} (hL : L.Nodup)
    (hprime : ∀ p∈L,Prime p) (hp : P.Sublist L) (hq : Q.Sublist L)
    (he : P.prod=Q.prod) : P=Q := by
  have ha := (list_prime_product (fun p hp' => hprime p (hp.subset hp'))).2
  have hb := (list_prime_product (fun p hq' => hprime p (hq.subset hq'))).2
  apply sublist_eq_of_mem_iff hL hp hq
  intro i
  have h : (P : Multiset Id)=(Q : Multiset Id) := ha.symm.trans ((congrArg normalizedFactors he).trans hb)
  change i ∈ (P : Multiset Id) ↔ i ∈ (Q : Multiset Id)
  rw [h]

theorem all_prime_hits_iff_product_dvd {P : List Id} (hn : P.Nodup)
    (hp : ∀ p∈P,Prime p) {q : Id} (hq : q≠⊥) :
    (P.all (fun p => decide (p∣q))) = true ↔ P.prod∣q := by
  rw [List.all_eq_true]
  constructor
  · intro h
    have hF := list_prime_product hp
    apply (dvd_iff_normalizedFactors_le_normalizedFactors hF.1 hq).mpr
    rw [hF.2]
    refine Multiset.le_iff_subset (by simpa using hn) |>.2 ?_
    intro p hp'
    exact (Ideal.mem_normalizedFactors_iff hq).mpr
      ⟨Ideal.isPrime_of_prime (hp p hp'), Ideal.dvd_iff_le.mp (of_decide_eq_true (h p hp'))⟩
  · intro h p hp'
    exact decide_eq_true (dvd_trans (List.dvd_prod hp') h)


open HinzMobius

noncomputable def idealSupport (D : ℝ) (L : List Id) : Finset Id :=
  ((retainedPaths (normStop idealSize D) true 1 L).toFinset).image List.prod

theorem idealSupport_level {D : ℝ} {L : List Id}
    (hD : 1≤ D) (hord : L.Pairwise (fun p q => normI q≤ normI p))
    (hlarge : ∀ p∈L,1≤ normI p) (hL : ∀ p∈L,normI p≤ D) {d : Id} (hd : d∈idealSupport D L) : normI d≤ D := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hd
  have hOne : idealSize (1:Id)=1 := map_one _
  have hh := retained_level idealSize D idealSize_nonneg L hord hlarge true 1 (hOne.symm ▸ hD)
    (fun _ p hp => by rw [hOne,one_mul]; exact hL p hp) (List.mem_toFinset.mp hP)
  rwa [one_mul] at hh

private theorem real_signedHit_eq {q : Id} (hq : q≠⊥) {P : List Id}
    (hP : P.Nodup) (hp : ∀ p∈P,Prime p) :
    (signedHit (fun p => decide (p∣q)) P:ℝ) =
      if P.prod∣q then muI P.prod else 0 := by
  unfold signedHit muI
  rw [(list_prime_product hp).2]
  have he : (normalizedFactors P.prod).Nodup := by rw [(list_prime_product hp).2]; simpa
  have hco : (P : Multiset Id).Nodup := by simpa using hP
  by_cases h : P.prod∣q
  · have htrue := (all_prime_hits_iff_product_dvd hP hp hq).mpr h
    simp [h,htrue,hco]
  · have hf : ¬P.all (fun p => decide (p∣q))=true :=
      fun hh => h ((all_prime_hits_iff_product_dvd hP hp hq).mp hh)
    simp [h,hf]

theorem actual_ideal_rosser {D : ℝ} {L : List Id} (hL : L.Nodup)
    (hprime : ∀ p∈L,Prime p) {q : Id} (hq : q≠⊥) :
    (∑ d∈idealSupport D L, if d∣q then muI d else 0) ≤
      (exactIndicator (fun p => decide (p∣q)) L:ℝ) := by
  let P := retainedPaths (normStop idealSize D) true (1:Id) L
  let hits (p : Id) := decide (p∣q)
  have hnd : P.Nodup := nodup_retained _ _ _ hL
  have heq := pruned_eq_path_sum hits (normStop idealSize D) true 1 L
  have hprod : Set.InjOn List.prod (P.toFinset : Set (List Id)) := by
    intro X hX Y hY he
    exact prime_product_unique_on_sublists hL hprime
      (retained_sublist _ _ _ (List.mem_toFinset.mp hX))
      (retained_sublist _ _ _ (List.mem_toFinset.mp hY)) he
  have hrow : (∑ d∈idealSupport D L, if d∣q then muI d else 0) =
      (prunedLower hits (normStop idealSize D) true 1 L:ℝ) := by
    rw [heq]
    change (∑ d∈P.toFinset.image List.prod, if d∣q then muI d else 0)=((P.map (signedHit hits)).sum:ℝ)
    rw [Finset.sum_image hprod,List.sum_toFinset _ hnd,Int.cast_list_sum]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro R hR
    have hsub : R.Sublist L := retained_sublist _ _ _ hR
    exact (real_signedHit_eq hq (hL.sublist hsub) (fun p hp=> hprime p (hsub.subset hp))).symm
  rw [hrow]
  exact_mod_cast lower_at_root hits (normStop idealSize D) L

noncomputable def divisorRow {α : Type*} (A : Finset α) (q : α→Id) (d : Id) : Finset α :=
  A.filter (fun a => d∣q a)

theorem exact_ideal_indicator (q : Id) (L : List Id) :
    exactIndicator (fun p => decide (p∣q)) L = if ∀ p∈L, ¬p∣q then 1 else 0 := by
  induction L with
  | nil => simp [exactIndicator]
  | cons p L ih =>
    by_cases h : p∣q <;> simp [exactIndicator,h,ih,List.mem_cons,forall_eq_or_imp]


theorem ideal_rosser_lower_bound {α : Type*} {D X : ℝ} {L : List Id}
    (hL : L.Nodup) (hprime : ∀ p∈L,Prime p) (A : Finset α) (q : α→Id)
    (hq : ∀ a∈A,q a≠⊥) (density : Id→ℝ) :
    X*(∑ d∈idealSupport D L,muI d*density d) -
      (∑ d∈idealSupport D L,|((divisorRow A q d).card:ℝ)-X*density d|) ≤
      ((A.filter fun a => ∀ p∈L, ¬p∣q a).card:ℝ) := by
  let S := idealSupport D L
  have hsum : (∑ a∈A,∑ d∈S,if d∣q a then muI d else 0) ≤
      ((A.filter fun a => ∀ p∈L,¬p∣q a).card:ℝ) := by
    have hh := Finset.sum_le_sum (s:=A) (fun a ha =>
      actual_ideal_rosser (D:=D) hL hprime (hq a ha))
    simpa only [exact_ideal_indicator,Int.cast_ite,Int.cast_one,Int.cast_zero,
      ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] using hh
  rw [Finset.sum_comm] at hsum
  have hswap (d : Id) : (∑ a∈A, if d∣q a then muI d else 0)=
      muI d*((divisorRow A q d).card:ℝ) := by
    rw [←Finset.sum_filter]
    simp [divisorRow,mul_comm]
  simp_rw [hswap] at hsum
  let R (d : Id) := ((divisorRow A q d).card:ℝ)-X*density d
  have herr (d : Id) : muI d*(X*density d)-|R d| ≤ muI d*((divisorRow A q d).card:ℝ) := by
    have hh : -( |R d| ) ≤ muI d*R d := by
      have habs : |muI d*R d|≤|R d| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_muI_le _)
      exact (neg_le_neg habs).trans (neg_abs_le _)
    dsimp [R] at *
    rw [mul_sub] at hh
    linarith only [hh]
  refine le_trans ?_ hsum
  calc
    _ = ∑ d∈S,(muI d*(X*density d)-|R d|) := by
      rw [Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := Finset.sum_le_sum (fun d _ => herr d)

end Zsqrt3Chen.HinzIdealRosser

end

section
namespace Zsqrt3Chen.HinzRosserPrimeBox
open HinzIdealRosser HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenTypeI GoldenDirectSieve HinzSwitch
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def primeBox {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) : Finset GZ :=
  (strictBox ht hn hr hs).filter (fun p => Prime (prin p))

theorem divisorRow_primeBox {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) (d : Id) :
    divisorRow (primeBox ht hn ξ hr hs) (fun p => prin (ξ-p)) d =
      primeResidueSet ht hn ξ hr hs d := by
  have he (p : GZ) : d∣prin (ξ-p) ↔ Ideal.Quotient.mk d p = Ideal.Quotient.mk d ξ := by
    change d ∣ Ideal.span ({ξ-p}:Set GZ) ↔ _
    rw [Ideal.Quotient.eq,Ideal.dvd_iff_le,Ideal.span_le]
    simp only [Set.singleton_subset_iff,SetLike.mem_coe]
    rw [show ξ-p= -(p-ξ) by ring, Ideal.neg_mem_iff]
  ext p
  simp only [divisorRow,primeBox,strictBox,primeResidueSet,Finset.mem_filter]
  rw [he]
  simp only [prin]
  tauto

noncomputable def rosserPrimes (ξ : GZ) (z : ℝ) : List Id :=
  ((paperSmallPrimes ξ z).toList).mergeSort (fun p q=> decide (normI q≤ normI p))

theorem mem_rosserPrimes {ξ : GZ} {z : ℝ} {p : Id} :
    p∈rosserPrimes ξ z ↔ p∈paperSmallPrimes ξ z := by
  unfold rosserPrimes
  rw [(List.mergeSort_perm _ _).mem_iff,Finset.mem_toList]

theorem rosserPrimes_order (ξ : GZ) (z : ℝ) :
    (rosserPrimes ξ z).Pairwise (fun p q => normI q≤ normI p) := by
  let R (p q : Id) := normI q≤ normI p
  letI : IsTrans Id R := ⟨fun _ _ _ h h' => le_trans h' h⟩
  letI : Std.Total R := ⟨fun p q => le_total (normI q) (normI p)⟩
  exact List.pairwise_mergeSort' R _


theorem direct_rosser_box {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z D M : ℝ} (hz : 0≤ z) :
    let L := rosserPrimes ξ z
    let S := idealSupport D L
    M*(∑ d∈S,muI d*(if coprimeResidue ξ d then (phi d:ℝ)⁻¹ else 0))-
      (∑ d∈S,directError ht hn ξ hr hs M d) ≤
      (((primeBox ht hn ξ hr hs).filter (fun p =>
        ∀ d∈paperSmallPrimes ξ z, ¬d∣prin (ξ-p))).card:ℝ) := by
  dsimp
  have hnd : (rosserPrimes ξ z).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hp : ∀ p∈rosserPrimes ξ z,Prime p := by
    intro p h
    exact ((mem_lemma2SmallPrimes hz).mp (Finset.mem_filter.mp (mem_rosserPrimes.mp h)).1).1
  have hq (p : GZ) (hp' : p∈primeBox ht hn ξ hr hs) : prin (ξ-p)≠⊥ := by
    have hb := (complement_mem_strictBox ht hn hr hs).2 (Finset.mem_filter.mp hp').1
    have hh := (mem_strictBox ht hn hr hs).mp hb
    apply prin_ne
    rintro he
    rw [he] at hh
    simp [σ] at hh
  have h := ideal_rosser_lower_bound (D:=D) (X:=M) hnd hp
    (primeBox ht hn ξ hr hs) (fun p => prin (ξ-p)) hq
    (fun d => if coprimeResidue ξ d then (phi d:ℝ)⁻¹ else 0)
  simpa only [mem_rosserPrimes,divisorRow_primeBox,directError,mul_ite,mul_zero,div_eq_mul_inv] using h

open UniqueFactorizationMonoid

theorem support_ne_and_sf {L : List Id} {D : ℝ} (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p) {d : Id} (hd : d∈idealSupport D L) : d≠⊥ ∧ sf d := by
  obtain ⟨P,hP',rfl⟩ := Finset.mem_image.mp hd
  have hsub : P.Sublist L := HinzRosserPruning.retained_sublist _ _ _ (List.mem_toFinset.mp hP')
  obtain ⟨hne,he⟩ := list_prime_product (fun p hp => hP p (hsub.subset hp))
  refine ⟨hne,?_⟩
  unfold sf
  rw [he]
  simpa using hL.sublist hsub


theorem direct_rosser_error_bound {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z D M : ℝ}
    (hz : 0≤ z) (hD : 1≤ D) (hzD : z≤ D) :
    (∑ d∈idealSupport D (rosserPrimes ξ z),directError ht hn ξ hr hs M d) ≤
      ∑ d∈bounded D,(muI d)^2*weight 3 d*directError ht hn ξ hr hs M d := by
  let S := idealSupport D (rosserPrimes ξ z)
  have hnd : (rosserPrimes ξ z).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hp (p : Id) (h : p∈rosserPrimes ξ z) : Prime p ∧ normI p< z :=
    (mem_lemma2SmallPrimes hz).mp (Finset.mem_filter.mp (mem_rosserPrimes.mp h)).1
  have hS (d : Id) (hd : d∈S) : d≠⊥ ∧ sf d :=
    support_ne_and_sf hnd (fun p h=>(hp p h).1) hd
  have herr (d : Id) : 0≤ directError ht hn ξ hr hs M d := abs_nonneg _
  have hweight (d : Id) : 1≤ weight 3 d := one_le_pow₀ (by norm_num : (1:ℝ)≤3)
  calc
    _ ≤ ∑ d∈S,(muI d)^2*weight 3 d*directError ht hn ξ hr hs M d := by
      apply Finset.sum_le_sum
      intro d hd
      have hm : (muI d)^2=1 := by
        have hh : |muI d|=1 := by simp [muI,show (normalizedFactors d).Nodup from (hS d hd).2,abs_pow]
        rw [←sq_abs,hh,one_pow]
      rw [hm,one_mul]
      exact le_mul_of_one_le_left (herr d) (hweight d)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro d hd
      apply (mem_bounded (zero_le_one.trans hD)).mpr
      exact ⟨(hS d hd).1,idealSupport_level hD (rosserPrimes_order ξ z)
        (fun p h => normI_ge_one (hp p h).1.ne_zero)
        (fun p h => (hp p h).2.le.trans hzD) hd⟩)
      (fun d _ _ => mul_nonneg
        (mul_nonneg (sq_nonneg _) (zero_le_one.trans (hweight d))) (herr d))

end Zsqrt3Chen.HinzRosserPrimeBox

end

section
namespace Zsqrt3Chen.HinzMertensSecond
open HinzIdealMertens HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiNormGrouping HinzMitsuiUnweightedSector
open GoldenTypeI GoldenDirectSieve HinzSwitch MeasureTheory
open scoped Classical BigOperators Interval
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def primeHarmonicCoeff (n : ℕ) : ℝ :=
  ∑ d∈normFiber n,if Prime d then Real.log (normI d)/normI d else 0

theorem primeHarmonicCoeff_zero : primeHarmonicCoeff 0=0 := by
  have h : normFiber 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (mem_normFiber.mp hq).1 (Ideal.absNorm_eq_zero_iff.mp (mem_normFiber.mp hq).2)
  simp [primeHarmonicCoeff,h]

theorem primeHarmonicCoeff_group {x : ℝ} (hx : 0≤ x) (f : ℝ→ℝ) :
    (∑ n∈Finset.Icc 1 ⌊x⌋₊, f n*primeHarmonicCoeff n) =
      ∑ q∈bounded x with Prime q,f (normI q)*(Real.log (normI q)/normI q) := by
  have hh := group_by_norm hx (fun q => (((if Prime q then f (normI q)*
    (Real.log (normI q)/normI q) else 0):ℝ):ℂ))
  simp only [←Complex.ofReal_sum] at hh
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (Complex.ofReal_injective hh)
  refine Finset.sum_congr rfl (fun n hn=>?_ )
  rw [primeHarmonicCoeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [normI_eq_absNorm,(mem_normFiber.mp hq).2]
  by_cases h : Prime q <;> simp [h]

theorem primeHarmonicCoeff_prefix {x : ℝ} (hx : 0≤ x) :
    realPrefix primeHarmonicCoeff x=primeLambdaHarmonic x := by
  have hcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [realPrefix,hcc,Finset.sum_insert (by simp),primeHarmonicCoeff_zero,zero_add]
  simpa [primeLambdaHarmonic] using primeHarmonicCoeff_group hx (fun _ => 1)

noncomputable def primeReciprocal (x : ℝ) : ℝ :=
  ∑ q∈bounded x with Prime q,(normI q)⁻¹

theorem primeReciprocal_group {x : ℝ} (hx : 0≤ x) :
    (∑ n∈Finset.Icc 1 ⌊x⌋₊,(Real.log n)⁻¹ * primeHarmonicCoeff n) = primeReciprocal x := by
  rw [primeHarmonicCoeff_group hx (fun n => (Real.log n)⁻¹),primeReciprocal]
  refine Finset.sum_congr rfl (fun d hd=>?_ )
  have hp := (Finset.mem_filter.mp hd).2
  have hN : 1< normI d :=
    lt_of_lt_of_le (by norm_num) (HinzBadPrimePowers.two_le_prime_norm hp)
  rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ (Real.log_pos hN).ne',one_mul]

theorem primeReciprocal_abel {y x : ℝ} (hy : 1< y) (hyx : y≤ x) :
    primeReciprocal x-primeReciprocal y =
      primeLambdaHarmonic x/Real.log x-primeLambdaHarmonic y/Real.log y+
        ∫ t in y..x,primeLambdaHarmonic t/(t*(Real.log t)^2) := by
  let f (t : ℝ) := (Real.log t)⁻¹
  have h1 (t : ℝ) (ht : t∈Set.Icc y x) : 1< t := hy.trans_le ht.1
  have h0 (t : ℝ) (ht : t∈Set.Icc y x) : 0< t := zero_lt_one.trans (h1 t ht)
  have hd (t : ℝ) (ht : t∈Set.Icc y x) :
      HasDerivAt f (-(1/(t*(Real.log t)^2))) t := by
    convert (Real.hasDerivAt_log (h0 t ht).ne').inv (Real.log_pos (h1 t ht)).ne' using 1
    ring
  have hc : ContinuousOn (deriv f) (Set.Icc y x) := by
    have hg : ContinuousOn (fun t : ℝ=>-(1/(t*(Real.log t)^2))) (Set.Icc y x) := by
      intro t ht
      have hh : ContinuousAt (fun v : ℝ=> v*(Real.log v)^2) t := continuousAt_id.mul ((Real.continuousAt_log (h0 t ht).ne').pow 2)
      exact (continuousAt_const.div hh (mul_ne_zero (h0 t ht).ne'
        (pow_ne_zero _ (Real.log_pos (h1 t ht)).ne'))).neg.continuousWithinAt
    exact hg.congr (fun t ht => (hd t ht).deriv)
  have hab := sum_mul_eq_sub_sub_integral_mul (f:=f) primeHarmonicCoeff
    (zero_lt_one.trans hy).le hyx (fun t ht=>(hd t ht).differentiableAt) hc.integrableOn_Icc
  rw [←intervalIntegral.integral_of_le hyx] at hab
  change (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,f n*primeHarmonicCoeff n) =
    f x*realPrefix primeHarmonicCoeff x-f y*realPrefix primeHarmonicCoeff y-
      (∫ t in y..x, deriv f t*realPrefix primeHarmonicCoeff t) at hab
  have hsplit : Finset.Icc 1 ⌊x⌋₊ = (Finset.Icc 1 ⌊y⌋₊) ∪ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊ := by
    have ht : (1:ℕ)≤⌊y⌋₊ := Nat.le_floor hy.le
    have hx : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hyx
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_union]
    omega
  have hdis : Disjoint (Finset.Icc 1 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊) := by
    refine Finset.disjoint_left.mpr (fun _ h₁ h₂ => ?_)
    exact (not_lt_of_ge (Finset.mem_Icc.mp h₁).2) (Finset.mem_Ioc.mp h₂).1
  rw [←primeReciprocal_group (zero_lt_one.trans (hy.trans_le hyx)).le,
    ←primeReciprocal_group (zero_lt_one.trans hy).le,hsplit,Finset.sum_union hdis,add_sub_cancel_left]
  change (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,f n*primeHarmonicCoeff n)=_
  rw [hab,primeHarmonicCoeff_prefix (zero_lt_one.trans (hy.trans_le hyx)).le,
    primeHarmonicCoeff_prefix (zero_lt_one.trans hy).le]
  have hI : (∫ t in y..x,deriv f t*realPrefix primeHarmonicCoeff t)=
      -(∫ t in y..x,primeLambdaHarmonic t/(t*(Real.log t)^2)) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hyx] at ht
    change deriv f t * realPrefix primeHarmonicCoeff t = _
    rw [(hd t ht).deriv,primeHarmonicCoeff_prefix (h0 t ht).le]
    ring
  rw [hI]
  unfold f
  ring

noncomputable def mertensC (r s : ℝ) : ℝ :=
  (|idealDensity r s|+306+408*(Real.log 4+4))/idealDensity r s+80

theorem mertensC_nonneg {r s : ℝ} (ht : r+s=6) (hr : 3<r) : 0≤ mertensC r s := by
  have hp : 0 < idealDensity r s := by
    unfold idealDensity
    exact div_pos (Real.log_pos (by nlinarith)) (by linarith)
  have hl := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
  unfold mertensC
  positivity


theorem reciprocal_interval_mertens {r s x y : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hy : 1< y) (hyx : y≤ x) :
    |(primeReciprocal x-primeReciprocal y)-(Real.log (Real.log x)-Real.log (Real.log y))|
      ≤ 2*mertensC r s/Real.log y := by
  let C := mertensC r s
  let E (t : ℝ) := primeLambdaHarmonic t-Real.log t
  let w (t : ℝ) := 1/(t*(Real.log t)^2)
  let g (t : ℝ) := E t*w t
  have hC : 0≤ C := mertensC_nonneg ht hr
  have hx := hy.trans_le hyx
  have herr (t : ℝ) (ht' : 1< t) : |E t|≤ C := primeLambdaHarmonic_mertens ht hn hr ht'.le
  have hpos (t : ℝ) (ht' : t∈Set.Icc y x) : 0< t ∧ 0< Real.log t :=
    ⟨zero_lt_one.trans (hy.trans_le ht'.1), Real.log_pos (hy.trans_le ht'.1)⟩
  have hw : ContinuousOn w (Set.Icc y x) := by
    intro t ht'
    have h := hpos t ht'
    have hh : ContinuousAt (fun t : ℝ=> t*(Real.log t)^2) t :=
      continuousAt_id.mul ((Real.continuousAt_log h.1.ne').pow 2)
    exact (continuousAt_const.div hh (mul_ne_zero h.1.ne' (pow_ne_zero _ h.2.ne'))).continuousWithinAt
  have hW : IntervalIntegrable w volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hw.integrableOn_Icc
  have hL : IntervalIntegrable (fun t => Real.log t*w t) volume y x := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr
    have hh : ContinuousOn Real.log (Set.Icc y x) :=
      fun t ht' => (Real.continuousAt_log (hpos t ht').1.ne').continuousWithinAt
    exact (hh.mul hw).integrableOn_Icc
  have hP : IntervalIntegrable (fun t => primeLambdaHarmonic t*w t) volume y x := by
    have hi := integrableOn_mul_sum_Icc (m:=0) primeHarmonicCoeff (zero_lt_one.trans hy).le hw.integrableOn_Icc
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr
    refine hi.congr_fun (fun t ht'=>?_ ) measurableSet_Icc
    change w t*realPrefix primeHarmonicCoeff t=_
    rw [primeHarmonicCoeff_prefix (hpos t ht').1.le,mul_comm]
  have hg : IntervalIntegrable g volume y x := by
    simpa only [g,E,sub_mul] using hP.sub hL
  have hMon (t : ℝ) (ht' : t∈Set.Icc y x) : |g t|≤ C*w t := by
    have h := hpos t ht'
    have hw₀ : 0≤ w t := div_nonneg zero_le_one (mul_nonneg h.1.le (sq_nonneg _))
    change |E t*w t|≤_
    rw [abs_mul,abs_of_nonneg hw₀]
    exact mul_le_mul_of_nonneg_right (herr t (hy.trans_le ht'.1)) hw₀
  have hWI : (∫ t in y..x,w t)=(Real.log y)⁻¹-(Real.log x)⁻¹ := by
    convert integral_inv_div_log_sq hy hx using 1
    apply intervalIntegral.integral_congr
    intro t _
    unfold w
    ring
  have hI : |∫ t in y..x,g t|≤ C*((Real.log y)⁻¹-(Real.log x)⁻¹) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hyx).trans ?_
    have he := intervalIntegral.integral_mono_on hyx hg.abs (hW.const_mul C) hMon
    simpa only [intervalIntegral.integral_const_mul,hWI] using he
  have hLI : (∫ t in y..x,Real.log t*w t)=Real.log (Real.log x)-Real.log (Real.log y) := by
    rw [←integral_inv_div_log hy hx]
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [Set.uIcc_of_le hyx] at ht'
    unfold w
    field_simp [(hpos t ht').1.ne',(hpos t ht').2.ne']
  have hPI : (∫ t in y..x,primeLambdaHarmonic t/(t*(Real.log t)^2)) =
      (∫ t in y..x,Real.log t*w t)+(∫ t in y..x,g t) := by
    rw [←intervalIntegral.integral_add hL hg]
    apply intervalIntegral.integral_congr
    intro t _
    unfold g E w
    ring
  have hxE : |E x/Real.log x|≤ C/Real.log x := by
    rw [abs_div,abs_of_pos (Real.log_pos hx)]
    exact div_le_div_of_nonneg_right (herr x hx) (Real.log_pos hx).le
  have hyE : |E y/Real.log y|≤ C/Real.log y := by
    rw [abs_div,abs_of_pos (Real.log_pos hy)]
    exact div_le_div_of_nonneg_right (herr y hy) (Real.log_pos hy).le
  rw [primeReciprocal_abel hy hyx,hPI,hLI]
  have he : primeLambdaHarmonic x/Real.log x-primeLambdaHarmonic y/Real.log y+
      (Real.log (Real.log x)-Real.log (Real.log y)+∫ t in y..x,g t)-
      (Real.log (Real.log x)-Real.log (Real.log y)) =
      E x/Real.log x-E y/Real.log y+∫ t in y..x,g t := by
    unfold E
    field_simp [(Real.log_pos hx).ne',(Real.log_pos hy).ne']
    <;> ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hxE hyE)) hI) |>.trans_eq ?_
  change C/Real.log x+C/Real.log y+C*((Real.log y)⁻¹-(Real.log x)⁻¹)=2*C/Real.log y
  ring

end Zsqrt3Chen.HinzMertensSecond

end

section
namespace Zsqrt3Chen.HinzGeneralTotient
open HinzVaughan HinzDivisorEnergy HinzBadPrimePowers GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators

theorem phi_prime_power_density {p : Ideal GI} (hp : Prime p) {k : ℕ} (hk : k≠0) :
    (phi (p^k):ℝ)/normI (p^k)=1-(normI p)⁻¹ := by
  let A:=GI ⧸ p^k
  let B:=GI ⧸ p
  let red : A →+* B :=Ideal.Quotient.factor (Ideal.pow_le_self hk)
  letI : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  letI : Finite A := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero k hp.ne_zero)
  letI : Finite B := Ring.HasFiniteQuotients.finiteQuotient hp.ne_zero
  have hunit (a : A) : IsUnit a ↔ red a≠0 := by
    obtain ⟨n,rfl⟩:=Ideal.Quotient.mk_surjective a
    exact (Ideal.Quotient.isUnit_mk_pow_iff_notMem p hk).trans Ideal.Quotient.eq_zero_iff_mem.not.symm
  let e : Aˣ ≃ {a:A // red a≠0} := Equiv.ofBijective
    (fun u=>⟨(u:A),(hunit u).mp u.isUnit⟩) ⟨fun _ _ he=> Units.ext (congrArg Subtype.val he),
    fun a=> by obtain ⟨u,hu⟩:=(hunit a).mpr a.2; exact ⟨u,Subtype.ext hu⟩⟩
  let M:=red.toAddMonoidHom.ker
  have hf : Nat.card M * Nat.card B=Nat.card A :=
    AddSubgroup.card_ker_mul_card_of_surjective (f:=red.toAddMonoidHom) (Ideal.Quotient.factor_surjective (Ideal.pow_le_self hk))
  have htt := Nat.card_congr (Equiv.sumCompl (fun a : A=> red a=0))
  rw [Nat.card_sum,←Nat.card_congr e] at htt
  change Nat.card M+phi (p^k)=Nat.card A at htt
  have H1 : (Nat.card M:ℝ)*normI p=normI (p^k) := by unfold normI; exact_mod_cast hf
  have H2 : (Nat.card M:ℝ)+(phi (p^k):ℝ)=normI (p^k) := by unfold normI; exact_mod_cast htt
  have hN := zero_lt_one.trans_le (normI_ge_one (pow_ne_zero k hp.ne_zero))
  have hpN:=zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
  field_simp [hN.ne',hpN.ne']
  linear_combination (normI p)*H2-H1

noncomputable def support (I : Ideal GI) := (normalizedFactors I).toFinset
theorem support_prime {p I : Ideal GI} (h : p∈support I) : Prime p :=
  prime_of_normalized_factor p (Multiset.mem_toFinset.mp h)

theorem phi_density (I : Ideal GI) (hi : I≠⊥) :
    (phi I:ℝ)/normI I=∏ p∈support I,(1-(normI p)⁻¹) := by
  let m:=normalizedFactors I
  let S:=support I
  let k (p : S):=m.count p.val
  have he : ∏ p:S,p.val^k p=I := by
    rw [Finset.prod_coe_sort S (fun p=> p^m.count p)]
    exact (Finset.prod_multiset_count m).symm.trans (Ideal.prod_normalizedFactors_eq_self hi)
  let F := IsDedekindDomain.quotientEquivPiOfProdEq I (fun p:S=> p.val) k (fun p=> support_prime p.2)
    (fun _ _ h=> Subtype.coe_injective.ne h) he
  let E := (Units.mapEquiv F.toMulEquiv).trans
    (@MulEquiv.piUnits S (fun p=> GI ⧸ p.val^(k p)) (fun _=> inferInstance))
  have h1 : phi I=∏ p:S,phi (p.val^k p) := (Nat.card_congr E.toEquiv).trans Nat.card_pi
  have h2 : Nat.card (GI ⧸ I)=∏ p:S,Nat.card (GI ⧸ p.val^k p) := (Nat.card_congr F.toEquiv).trans Nat.card_pi
  dsimp only [normI]
  rw [h1,h2,Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
  rw [←Finset.prod_coe_sort S (fun p=>1-(Nat.card (GI ⧸ p):ℝ)⁻¹)]
  apply Finset.prod_congr rfl; intro p _
  exact phi_prime_power_density (support_prime p.2) (Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp p.2)))

theorem phi_supermultiplicative {d h : Ideal GI} (hd : d≠⊥) (hh : h≠⊥) :
    (phi d:ℝ)*(phi h:ℝ)≤(phi (d*h):ℝ) := by
  let f (p : Ideal GI):=1-(normI p)⁻¹
  have hs : support (d*h)=support d ∪ support h := by
    simp only [support,normalizedFactors_mul hd hh,Multiset.toFinset_add]
  have h0 (p : Ideal GI) (hp : Prime p) : 0≤ f p := sub_nonneg.mpr (inv_le_one_of_one_le₀ (normI_ge_one hp.ne_zero))
  have hi0 : 0≤∏ p∈support (d*h),f p := Finset.prod_nonneg (fun p hm=> h0 p (support_prime hm))
  have hi1 : ∏ p∈support d∩support h,f p ≤ 1 := by
    have H := Finset.prod_le_prod₀ (s:=support d∩support h) (fun p hm=> h0 p
      (support_prime (Finset.mem_inter.mp hm).1)) (g:=fun _=>1) (fun p hm=> sub_le_self _ (inv_nonneg.mpr
      (zero_le_one.trans (normI_ge_one (support_prime (Finset.mem_inter.mp hm).1).ne_zero))))
    simpa using H
  have he:=(Finset.prod_union_inter (s₁:=support d) (s₂:=support h) (f:=f))
  have hprod : (∏ p∈support d,f p)*(∏ p∈support h,f p)≤∏ p∈support (d*h),f p := by
    rw [←he,←hs]; exact mul_le_of_le_one_right hi0 hi1
  change (∏ p∈support d,(1-(normI p)⁻¹))*(∏ p∈support h,(1-(normI p)⁻¹))≤∏ p∈support (d*h),(1-(normI p)⁻¹) at hprod
  rw [←phi_density d hd,←phi_density h hh,←phi_density (d*h) (mul_ne_zero hd hh),normI_mul,div_mul_div_comm] at hprod
  exact (div_le_div_iff_of_pos_right (mul_pos (zero_lt_one.trans_le (normI_ge_one hd))
    (zero_lt_one.trans_le (normI_ge_one hh)))).mp hprod
end Zsqrt3Chen.HinzGeneralTotient

end

section
namespace Zsqrt3Chen.HinzTotientCharge
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzBadPrimePowers HinzGeneralTotient GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators

noncomputable def w (I : Ideal GI) := (Real.sqrt (normI I))⁻¹
theorem w_nonneg (I : Ideal GI) : 0≤ w I := inv_nonneg.mpr (Real.sqrt_nonneg _)
theorem w_mul (I J : Ideal GI) : w (I*J)=w I*w J := by
  rw [w,normI_mul,Real.sqrt_mul (by unfold normI; positivity),mul_inv]; rfl
theorem w_prod (U : Finset (Ideal GI)) : w U.val.prod = ∏ p∈U,w p := by
  induction U using Finset.induction_on with
  | empty => simp [w,normI,←Ideal.absNorm_eq_natCard]
  | insert a U h ih => simp only [Finset.insert_val_of_notMem h, Multiset.prod_cons, Finset.prod_insert h,w_mul,ih]
theorem local_charge {p : Ideal GI} (hp : Prime p) (he : normI p ≠ 2) : (1-(normI p)⁻¹)⁻¹≤1+w p := by
  let n:=normI p
  have hn : 3≤ n := ge_three_norm hp he
  have hn' : 0< n := by linarith
  have hsu : Real.sqrt n≤ n-1 := by
    apply (Real.sqrt_le_iff).mpr ⟨by linarith,?_⟩
    nlinarith [mul_nonneg (by linarith : 0≤ n-3) (by linarith : 0≤ n)]
  have e : (1-n⁻¹)⁻¹=1+(n-1)⁻¹ := by field_simp [(by linarith : n-1≠0),hn'.ne']; ring
  change (1-n⁻¹)⁻¹≤1+(Real.sqrt n)⁻¹
  rw [e]
  exact add_le_add le_rfl (inv_anti₀ (Real.sqrt_pos.mpr hn') hsu)


theorem totient_charge (I : Ideal GI) (hi : I≠⊥) : normI I/(phi I:ℝ) ≤ 2 * ∑ d∈divs I,w d := by
  let P:=support I
  let F (U : Finset (Ideal GI)):=U.val.prod
  have spec (U : Finset (Ideal GI)) (hu : U∈P.powerset) : normalizedFactors (F U)=U.val := by
    apply normalizedFactors_prod_eq_self_of_subset (a:=I); intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hu (show p∈U from hp))
  have inj : Set.InjOn F (P.powerset : Finset (Finset (Ideal GI))) := by
    intro u hu v hv he; apply Finset.val_inj.mp; rw [←spec u hu,←spec v hv,he]
  have hsub : P.powerset.image F ⊆ divs I := by
    intro j hj; obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hj
    apply (mem_divs hi).mpr
    have hnon : F U≠0 := by
      apply Multiset.prod_ne_zero
      intro hzero
      exact (support_prime (Finset.mem_powerset.mp hU (show (0:Ideal GI)∈U from hzero))).ne_zero rfl
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hnon hi,spec U hU]
    exact (Multiset.le_iff_subset U.nodup).mpr (fun p hp=> Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp)))
  calc
    _ = (∏ p∈P,(1-(normI p)⁻¹))⁻¹ := by rw [←phi_density I hi,inv_div]
    _ = ∏ p∈P,(1-(normI p)⁻¹)⁻¹ := by rw [Finset.prod_inv_distrib]
    _ ≤ 2 * ∏ p∈P,(1+w p) := by
      rw [←Finset.prod_coe_sort P (fun p => (1-(normI p)⁻¹)⁻¹),
          ←Finset.prod_coe_sort P (fun p => 1+w p)]
      apply prod_charge_two P (fun p h => support_prime h)
        (fun p => (1-(normI p)⁻¹)⁻¹) (fun p => 1+w p)
        (fun p h => inv_nonneg.mpr (sub_nonneg.mpr
          (inv_le_one_of_one_le₀ (normI_ge_one (support_prime h).ne_zero))))
        (fun p _ => add_nonneg zero_le_one (w_nonneg _))
      intro p h
      split
      · rename_i he
        rw [he]
        norm_num
        linarith [w_nonneg p]
      · rename_i he
        rw [one_mul]
        exact local_charge (support_prime h) he
    _ = 2 * ∑ U∈P.powerset,w (F U) := by
      rw [Finset.prod_one_add]
      exact congrArg (fun x : ℝ => 2*x) (Finset.sum_congr rfl (fun U _ => (w_prod U).symm))
    _ = 2 * ∑ d∈P.powerset.image F,w d := by rw [Finset.sum_image inj]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _=> w_nonneg d)) (by norm_num)
end Zsqrt3Chen.HinzTotientCharge

end

section
namespace Zsqrt3Chen.HinzIdealConvergence
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzTotientCharge GoldenTypeI
open scoped Classical BigOperators

noncomputable def v (I : Ideal GI) := w I / normI I
theorem v_nonneg (I : Ideal GI) : 0≤ v I := div_nonneg (w_nonneg _) (by unfold normI; positivity)


theorem geometric_shell {r s : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3<r) (k : ℕ)
    (S : Finset (Ideal GI)) (hS : ∀ I∈S,I≠⊥ ∧ normI I≤((2:ℝ)^k)^2) :
    ∑ I∈S,v I ≤ 30-26/(2:ℝ)^k := by
  induction k generalizing S with
  | zero =>
    have hc:=card_real tr nm hr (by norm_num : (0:ℝ)<1) S (by simpa using hS)
    have hb (i) (hi : i∈S) : v i≤1 := by
      have hN:=normI_ge_one (hS i hi).1
      have h1 : 1≤ Real.sqrt (normI i) := by simpa using Real.sqrt_le_sqrt hN
      apply (div_le_iff₀ (zero_lt_one.trans_le hN)).mpr
      exact (inv_le_one_of_one_le₀ h1).trans (by simpa using hN)
    calc
      _ ≤ ∑ _i∈S,(1:ℝ) := Finset.sum_le_sum hb
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one,pow_zero,div_one]; linarith
  | succ k ih =>
    let m:=(2:ℝ)^k
    have hm : 1≤ m := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have hmp:=zero_lt_one.trans_le hm
    let P (i : Ideal GI):=normI i≤ m^2
    let T:=S.filter (fun i=>¬P i)
    have hc:=(card_real tr nm hr (by positivity : 0<(m*2)^2) T (by
      intro i hi; simpa only [m,pow_succ (2:ℝ) k] using hS i (Finset.mem_filter.mp hi).1))
    have hc' : (T.card:ℝ)≤13*m^2 := by nlinarith [one_le_pow₀ (n:=2) hm]
    have hv (i) (hi : i∈T) : v i≤1/(m^2*m) := by
      have hN : m^2≤ normI i := le_of_not_ge (Finset.mem_filter.mp hi).2
      have hn : 0< normI i := (sq_pos_of_pos hmp).trans_le hN
      have hs : m≤ Real.sqrt (normI i) := Real.le_sqrt_of_sq_le hN
      have hsp:=Real.sqrt_pos.mpr hn
      change (Real.sqrt (normI i))⁻¹/normI i≤_
      rw [div_eq_mul_inv,←mul_inv,one_div]
      exact inv_anti₀ (by positivity) (by simpa [mul_comm] using mul_le_mul hN hs hmp.le hn.le)
    have htail : ∑ i∈T,v i≤13/m := by
      calc
        _ ≤ ∑ _i∈T,1/(m^2*m) := Finset.sum_le_sum hv
        _ = (T.card:ℝ)/(m^2*m) := by simp [div_eq_mul_inv]
        _ ≤ (13*m^2)/(m^2*m) := div_le_div_of_nonneg_right hc' (by positivity)
        _ = _ := by field_simp [hmp.ne']
    have hhead:=ih (S.filter P) (fun i hi=>⟨(hS i (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)
    rw [←Finset.sum_filter_add_sum_filter_not S P]
    calc
      _ ≤ (30-26/m)+13/m := add_le_add hhead htail
      _ = _ := by rw [pow_succ]; change _=30-26/(m*2); field_simp [hmp.ne']; ring

theorem sum_le_thirty {r s X : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3<r)
    (hX : 1≤ X) (S : Finset (Ideal GI)) (hS : ∀ I∈S,I≠⊥ ∧ normI I≤ X) :
    ∑ I∈S,v I ≤ 30 := by
  obtain ⟨k,hk,_⟩:=choose_dyadic_depth X hX
  have hp : 1≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
  have he:=geometric_shell tr nm hr k S (by
    intro i hi; exact ⟨(hS i hi).1,((hS i hi).2.trans hk.le).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by positivity : 0≤(2:ℝ)^k)])⟩)
  exact he.trans (sub_le_self _ (by positivity))
end Zsqrt3Chen.HinzIdealConvergence

end

section
namespace Zsqrt3Chen.HinzSieveDimensionOne
open HinzMertensSecond HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch
open Filter
open scoped Classical BigOperators Topology
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def localRatio (q : Id) : ℝ := (1-(sieveN q-1)⁻¹)⁻¹

theorem local_log_bound {p : Id} (hp : Prime p) :
    0≤ Real.log (localRatio p) ∧ Real.log (localRatio p)≤(normI p)⁻¹+6/(normI p)^2 := by
  let n := normI p
  by_cases hev : normI p = 2
  · have he : localRatio p = 2 := by norm_num [localRatio,sieveN_at_two hev]
    rw [he,hev]
    exact ⟨Real.log_nonneg (by norm_num),
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)⟩
  have hn3 : 3≤ n := ge_three_norm hp hev
  have h0 : 0< n := by linarith
  have h2 : 0< n-2 := by linarith
  have h1 : 0< n-1 := by linarith
  have he : localRatio p=1+(n-2)⁻¹ := by
    rw [localRatio,sieveN_eq hp hev]
    change (1-(n-1)⁻¹)⁻¹=_
    have hd : 1-(n-1)⁻¹=(n-2)/(n-1) := by field_simp; ring
    rw [hd,inv_div]
    field_simp; ring
  rw [he]
  refine ⟨Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr h2.le)),?_⟩
  change Real.log (1+(n-2)⁻¹)≤ n⁻¹+6/n^2
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  have hh : n^2≤3*(n*(n-2)) := by nlinarith [mul_nonneg h0.le (show 0≤ n-3 by linarith)]
  have hj : 1/(n*(n-2))≤3/n^2 := by
    exact (div_le_div_iff₀ (mul_pos h0 h2) (sq_pos_of_pos h0)).mpr (by linarith)
  have he' : (n-2)⁻¹=n⁻¹+2*(1/(n*(n-2))) := by field_simp; ring
  rw [add_sub_cancel_left,he']
  calc
    _ ≤ n⁻¹+2*(3/n^2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hj (by norm_num))
    _ = _ := by ring

theorem localRatio_pos {p : Id} (hp : Prime p) : 0< localRatio p := by
  have h := sieveN_ge p
  unfold localRatio
  apply inv_pos.mpr
  apply sub_pos.mpr
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem window_reciprocal_sum {x y : ℝ} (hy : 0≤ y) (hyx : y≤ x) :
    (∑ q∈bounded x with Prime q ∧ y< normI q,(normI q)⁻¹) =
      primeReciprocal x-primeReciprocal y := by
  unfold primeReciprocal
  let P := (bounded x).filter Prime
  have h : P.filter (fun q => normI q≤ y)=(bounded y).filter Prime := by
    ext q
    simp only [P,Finset.mem_filter,mem_bounded hy,mem_bounded (hy.trans hyx)]
    constructor
    · rintro ⟨⟨⟨h0,_⟩,hP⟩,hN⟩; exact ⟨⟨h0,hN⟩,hP⟩
    · rintro ⟨⟨h0,hN⟩,hP⟩; exact ⟨⟨⟨h0,hN.trans hyx⟩,hP⟩,hN⟩
  have he : P.filter (fun q => ¬normI q≤ y)=(bounded x).filter (fun q => Prime q ∧ y< normI q) := by
    ext q
    simp [P,and_assoc]
  change _ = (∑ q∈P,(normI q)⁻¹)-_
  rw [←h,←he,←Finset.sum_filter_add_sum_filter_not P (fun q => normI q≤ y),add_sub_cancel_left]

theorem reciprocal_sq_tail {r s y x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hy : 1< y) (hyx : y≤ x) (S : Finset Id)
    (hS : ∀ p∈S, Prime p ∧ y< normI p ∧ normI p≤ x) :
    (∑ p∈S,1/(normI p)^2)≤60/Real.log y := by
  have hy₀ := zero_lt_one.trans hy
  have hlog := Real.log_pos hy
  have hlogS : Real.log y≤2*Real.sqrt y := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy₀)
    rw [Real.log_sqrt hy₀.le] at h
    linarith
  have hrow (p : Id) (hp : p∈S) : 1/(normI p)^2≤(2/Real.log y)*HinzIdealConvergence.v p := by
    let n := normI p
    have hn : 0< n := hy₀.trans (hS p hp).2.1
    have hSqrt : 0< Real.sqrt n := Real.sqrt_pos.mpr hn
    unfold HinzIdealConvergence.v HinzTotientCharge.w
    change 1/n^2≤(2/Real.log y)*((Real.sqrt n)⁻¹/n)
    have hh : Real.log y≤2*Real.sqrt n :=
      hlogS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS p hp).2.1.le) (by norm_num))
    field_simp [hn.ne',hSqrt.ne',hlog.ne']
    have hh' := mul_le_mul_of_nonneg_right hh hSqrt.le
    calc
      _ ≤ (2*Real.sqrt n)*Real.sqrt n := hh'
      _ = _ := by nlinarith only [Real.sq_sqrt hn.le]
  calc
    _ ≤ ∑ p∈S,(2/Real.log y)*HinzIdealConvergence.v p := Finset.sum_le_sum hrow
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := HinzIdealConvergence.sum_le_thirty ht hn hr (hy.le.trans hyx) S
        (fun p hp=>⟨(hS p hp).1.ne_zero,(hS p hp).2.2⟩)
      have hh := mul_le_mul_of_nonneg_left h (show 0≤2/Real.log y by positivity)
      calc
        _ ≤ (2/Real.log y)*30 := hh
        _ = 60/Real.log y := by ring

theorem sieve_dimension_log_bound {r s y x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hy : 1< y) (hyx : y≤ x) (S : Finset Id)
    (hS : ∀ p∈S,Prime p ∧ y< normI p ∧ normI p≤ x) :
    Real.log (∏ p∈S,localRatio p) ≤
      Real.log (Real.log x)-Real.log (Real.log y)+(2*mertensC r s+360)/Real.log y := by
  rw [Real.log_prod (fun p hp => (localRatio_pos (hS p hp).1).ne')]
  have hrec : (∑ p∈S,(normI p)⁻¹)≤ primeReciprocal x-primeReciprocal y := by
    rw [←window_reciprocal_sum (zero_lt_one.trans hy).le hyx]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _=> inv_nonneg.mpr (Nat.cast_nonneg _))
    intro p hp
    exact Finset.mem_filter.mpr ⟨(mem_bounded ((zero_lt_one.trans hy).le.trans hyx)).mpr
      ⟨(hS p hp).1.ne_zero,(hS p hp).2.2⟩,(hS p hp).1,(hS p hp).2.1⟩
  have hE := (abs_le.mp (reciprocal_interval_mertens ht hn hr hy hyx)).2
  have hs := reciprocal_sq_tail ht hn hr hy hyx S hS
  calc
    _ ≤ ∑ p∈S,((normI p)⁻¹+6/(normI p)^2) :=
      Finset.sum_le_sum (fun p hp=>(local_log_bound (hS p hp).1).2)
    _ = (∑ p∈S,(normI p)⁻¹)+6*(∑ p∈S,1/(normI p)^2) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      simp only [mul_one_div,mul_one]
    _ ≤ _ := by
      have hs' : 6*(∑ p∈S,1/(normI p)^2)≤360/Real.log y :=
        (mul_le_mul_of_nonneg_left hs (by norm_num : 0≤(6:ℝ))).trans_eq (by ring)
      rw [add_div]
      linarith only [hrec,hE,hs']

theorem sieve_dimension_ratio_bound {r s y x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hy : 1< y) (hyx : y≤ x)
    (hybig : 2*(2*mertensC r s+360)≤ Real.log y)
    (S : Finset Id) (hS : ∀ p∈S,Prime p ∧ y< normI p ∧ normI p≤ x) :
    (∏ p∈S,localRatio p)≤(Real.log x/Real.log y)*
      (1+(4*mertensC r s+720)/Real.log y) := by
  let u := (2*mertensC r s+360)/Real.log y
  have h0 : 0≤ u := div_nonneg (by linarith [mertensC_nonneg ht hr]) (Real.log_pos hy).le
  have hu : u≤1/2 := (div_le_iff₀ (Real.log_pos hy)).mpr (by linarith)
  have hpos : 0<1+2*u := by linarith
  have hlog : u≤ Real.log (1+2*u) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
    have hh : u*(1+2*u)≤2*u := by nlinarith [mul_le_mul_of_nonneg_left hu h0]
    refine le_trans ((le_div_iff₀ hpos).mpr hh) ?_
    field_simp; ring_nf; linarith
  have hL := sieve_dimension_log_bound ht hn hr hy hyx S hS
  have hp := Finset.prod_pos (fun p hp=> localRatio_pos (hS p hp).1)
  have hx := hy.trans_le hyx
  have hR : 0< Real.log x/Real.log y := div_pos (Real.log_pos hx) (Real.log_pos hy)
  have hh : Real.log (∏ p∈S,localRatio p) ≤
      Real.log ((Real.log x/Real.log y)*(1+2*u)) := by
    rw [Real.log_mul hR.ne' hpos.ne',Real.log_div (Real.log_pos hx).ne' (Real.log_pos hy).ne']
    linarith only [hL,hlog,show u=(2*mertensC r s+360)/Real.log y from rfl]
  refine ((Real.log_le_log_iff hp (mul_pos hR hpos)).mp hh).trans_eq ?_
  unfold u
  ring

noncomputable def sieveDensityConstant (r s : ℝ) : ℝ :=
  Real.log 2*(Real.exp ((2*mertensC r s+360)/Real.log 2)-1)

theorem sieve_dimension_ratio_all_sizes {r s y x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hy : 2≤ y) (hyx : y≤ x)
    (S : Finset Id) (hS : ∀ p∈S,Prime p ∧ y< normI p ∧ normI p≤ x) :
    (∏ p∈S,localRatio p)≤(Real.log x/Real.log y)*
      (1+sieveDensityConstant r s/Real.log y) := by
  let A := 2*mertensC r s+360
  let u := A/Real.log y
  let U := A/Real.log 2
  let t := Real.log 2/Real.log y
  have hy1 : 1< y := (by norm_num : (1:ℝ)<2).trans_le hy
  have hx := hy1.trans_le hyx
  have hyL := Real.log_pos hy1
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hA : 0< A := by unfold A; linarith [mertensC_nonneg ht hr]
  have hU : 0< U := div_pos hA h2
  have ht0 : 0≤ t := (div_pos h2 hyL).le
  have ht1 : t≤1 := (div_le_one hyL).mpr (Real.log_le_log (by norm_num) hy)
  have hlin : (1-t)*(0:ℝ)+t*U=u := by
    unfold t U u
    field_simp; ring
  have hs := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ U)
    (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1)
  have hExp : Real.exp u≤1+sieveDensityConstant r s/Real.log y := by
    rw [smul_eq_mul,smul_eq_mul,hlin,Real.exp_zero] at hs
    refine hs.trans_eq ?_
    unfold sieveDensityConstant t U A
    ring
  have hL := sieve_dimension_log_bound ht hn hr hy1 hyx S hS
  change Real.log (∏ p∈S,localRatio p)≤ Real.log (Real.log x)-Real.log (Real.log y)+u at hL
  have hprod := Finset.prod_pos (fun p hp=> localRatio_pos (hS p hp).1)
  calc
    _ ≤ Real.exp (Real.log (Real.log x)-Real.log (Real.log y)+u) := by
      rw [←Real.exp_log hprod]; exact Real.exp_le_exp.mpr hL
    _ = (Real.log x/Real.log y)*Real.exp u := by
      rw [Real.exp_add,Real.exp_sub,Real.exp_log (Real.log_pos hx),Real.exp_log hyL]
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (div_nonneg (Real.log_pos hx).le hyL.le)


theorem sieve_dimension_ratio_inclusive {r s y x : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) (hy : 2< y) (hyx : y≤ x)
    (S : Finset Id) (hS : ∀ p∈S,Prime p ∧ y≤ normI p ∧ normI p≤ x) :
    (∏ p∈S,localRatio p)≤(Real.log x/Real.log y)*
      (1+sieveDensityConstant r s/Real.log y) := by
  let C := sieveDensityConstant r s
  let F (b : ℝ) := (Real.log x/Real.log b)*(1+C/Real.log b)
  have hLog := Real.log_pos ((by norm_num : (1:ℝ)<2).trans hy)
  have hLc := Real.continuousAt_log (zero_lt_one.trans ((by norm_num : (1:ℝ)<2).trans hy)).ne'
  have hF : ContinuousAt F y :=
    (continuousAt_const.div hLc hLog.ne').mul
      (continuousAt_const.add (continuousAt_const.div hLc hLog.ne'))
  change (∏ p∈S,localRatio p)≤ F y
  have hL : Tendsto F (𝓝[<] y) (𝓝 (F y)) := hF.continuousWithinAt
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
  have hlt : ∀ᶠ b : ℝ in 𝓝[<] y,b< y := self_mem_nhdsWithin
  have hgt : ∀ᶠ b : ℝ in 𝓝[<] y,2< b := nhdsWithin_le_nhds (lt_mem_nhds hy)
  filter_upwards [hlt,hgt] with b hbl hbg
  exact sieve_dimension_ratio_all_sizes ht hn hr hbg.le (hbl.le.trans hyx) S
    (fun p hp=>⟨(hS p hp).1,hbl.trans_le (hS p hp).2.1,(hS p hp).2.2⟩)

end Zsqrt3Chen.HinzSieveDimensionOne

end

section
namespace Zsqrt3Chen.HinzRosserFirstBreach
open HinzRosserPruning
variable {M : Type*} [Monoid M]


def firstBreaches (stop : M→M→Bool) (even : Bool) (d : M) : List M→List (List M × List M)
  | [] => []
  | p::rest =>
    firstBreaches stop even d rest ++
      if even || !(stop (d*p) p) then
        (firstBreaches stop (!even) (d*p) rest).map (fun s => (p::s.1,s.2))
      else [([p],rest)]

def breachTerm (hits : M→Bool) (P : List M × List M) : ℤ :=
  signedHit hits P.1 * exactIndicator hits P.2

private theorem signed_cons (hits : M→Bool) (p : M) (P : List M) :
    signedHit hits (p::P) = if hits p then -signedHit hits P else 0 := by
  cases h : hits p <;> cases hp : P.all hits <;> simp [signedHit,h,hp,pow_succ]

private theorem sum_neg {α : Type*} (f : α→ℤ) (L : List α) :
    (L.map (fun t=>-f t)).sum=-(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih,add_comm]


theorem first_breach_identity (hits : M→Bool) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M) :
    exactIndicator hits L-prunedLower hits stop even d L =
      ((firstBreaches stop even d L).map (breachTerm hits)).sum := by
  induction L generalizing even d with
  | nil => simp [exactIndicator,prunedLower,firstBreaches]
  | cons p L ih =>
    simp only [exactIndicator,prunedLower,firstBreaches,List.map_append,List.sum_append]
    cases he : even || !(stop (d*p) p) <;> cases hh : hits p
    · simp [he,hh,ih,breachTerm,signedHit]
    · simp [he,hh,←ih,breachTerm,signedHit,sub_eq_add_neg]
    · simp [he,hh,ih,breachTerm,List.map_map,Function.comp_def,signed_cons]
    · simp [he,hh,breachTerm,List.map_map,Function.comp_def,signed_cons,neg_mul,sum_neg,←ih]
      have hchild := ih (!even) (d*p)
      unfold breachTerm at hchild
      omega

end Zsqrt3Chen.HinzRosserFirstBreach

end
