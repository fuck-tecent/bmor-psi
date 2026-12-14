import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part025
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part024

section
namespace GoldbachDot.HinzDirectIdealWeight
open GoldbachDot.HinzDirectWeightLogic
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
      L.Pairwise (fun p t => normI p≤normI t) ∧
      L.prod=q ∧ ∀ p∈L,Prime p := by
  obtain ⟨B,hB⟩ : ∃ B : List Id, (B : Multiset Id)=normalizedFactors q := by
    induction normalizedFactors q using Multiset.induction_on with
    | empty => exact ⟨[],rfl⟩
    | cons a s ih =>
      obtain ⟨B,rfl⟩ := ih
      exact ⟨a::B,rfl⟩
  let R (p t : Id) := normI p≤normI t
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
    {x U z : ℝ} (hU : 1≤U) (hUx : U^3=x) (hbudget : normI q<x)
    (hrough : ∀ p : Id, Prime p → p∣q → z<normI p)
    (hcount : 2<(normalizedFactors q).card) :
    (∃ p t : Id, Prime p ∧ Prime t ∧ p≠t ∧ p∣q ∧ t∣q ∧
      z<normI p ∧ z<normI t ∧ normI p<U ∧ normI t<U) ∨
    (∃ p t u : Id, Prime p ∧ Prime t ∧ Prime u ∧ q=p*t*u ∧
      z<normI p ∧ normI p<U ∧ U≤normI t ∧ normI t≤normI u ∧ (normI t)^2<x/normI p) := by
  obtain ⟨L,hL,hord,hprod,hp⟩ := sorted_prime_factors q hq
  have hc : 2<L.length := by simpa only [←hL,Multiset.coe_card] using hcount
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
    have hN : (((p::t::u::T).map normI).prod)<x := by
      have h := map_list_prod realIdealNorm (p::t::u::T)
      change _ = ((List.map normI (p::t::u::T)).prod) at h
      rw [hprod] at h
      rw [←h]
      exact hbudget
    have htU : normI t≤normI u := htAll _ (by simp)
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

end GoldbachDot.HinzDirectIdealWeight

end

section
namespace GoldbachDot.HinzDirectChenWeight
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

theorem pointWeight_le_indicator {ξ : GZ} {x : ℝ} (hx : 1<x) {q : Id} (hq : q≠⊥)
    (hbudget : normI q<x) (hsf : (normalizedFactors q).Nodup)
    (hrough : ∀ p : Id, Prime p → p∣q → lemma2PaperZ x<normI p)
    (hcop : ∀ p : Id, Prime p → p∣q → normI p<x^(1/3:ℝ) → ¬p∣prin ξ) :
    pointWeight ξ x q ≤ if (normalizedFactors q).card ≤ 2 then 1 else 0 := by
  have h1 : 0≤((smallRow ξ x q).card:ℝ) := Nat.cast_nonneg _
  have h2 : 0≤((tripleRow ξ x q).card:ℝ) := Nat.cast_nonneg _
  by_cases hcard : (normalizedFactors q).card≤2
  · rw [if_pos hcard,pointWeight]; linarith
  rw [if_neg hcard,pointWeight]
  let U := x^(1/3:ℝ)
  have hU : 1≤U := Real.one_le_rpow hx.le (by norm_num)
  have hUx : U^3=x := by
    rw [show U^3=U^(3:ℝ) by norm_num]
    unfold U
    rw [←Real.rpow_mul (zero_le_one.trans hx.le)]
    norm_num
  have hsmall {p : Id} (hp : Prime p) (hd : p∣q) (hN : normI p<U) :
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
    have hS : normI t<Real.sqrt (x/normI p) :=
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
    (hω : Prime (prin (ξ-β))) (hU : U≤normI (prin (ξ-β)))
    {p : Id} (hp : Prime p) (hb : p∣prin β) (hN : normI p<U) : ¬p∣prin ξ := by
  intro hξ
  have hb' : β∈p := (Ideal.dvd_iff_le.mp hb) (Ideal.subset_span (Set.mem_singleton β))
  have hξ' : ξ∈p := (Ideal.dvd_iff_le.mp hξ) (Ideal.subset_span (Set.mem_singleton ξ))
  have hd : p∣prin (ξ-β) :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (by simpa using p.sub_mem hξ' hb'))
  have hr := ((hp.dvd_prime_iff_associated hω).mp hd).dvd_dvd.2
  exact (not_lt_of_ge (hU.trans (normI_le_of_dvd hp.ne_zero hr))) hN

 


theorem direct_weight_sum_box {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (B : Finset GZ) (hB : B ⊆ strictBox ht hn hr hs)
    (hx : 1<σ r ξ*σ s ξ)
    (hω : ∀ β∈B, Prime (prin (ξ-β)) ∧
      (σ r ξ*σ s ξ)^(1/3:ℝ)≤normI (prin (ξ-β)))
    (hrgh : ∀ β∈B, ∀ p : Id, Prime p → p∣prin β → lemma2PaperZ (σ r ξ*σ s ξ)<normI p)
    (hsf : ∀ β∈B, (normalizedFactors (prin β)).Nodup) :
    (B.card:ℝ) - (∑ β∈B,((smallRow ξ (σ r ξ*σ s ξ) (prin β)).card:ℝ))/2
      - (∑ β∈B,((tripleRow ξ (σ r ξ*σ s ξ) (prin β)).card:ℝ))/2 ≤
      ((B.filter fun β => (normalizedFactors (prin β)).card≤2).card:ℝ) := by
  let x := σ r ξ*σ s ξ
  have hpt (β : GZ) (hβ : β∈B) : pointWeight ξ x (prin β) ≤
      if (normalizedFactors (prin β)).card≤2 then 1 else 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hr hs).mp (hB hβ)
    have hne : β≠0 := by rintro rfl; simp [σ] at h1
    have hN : normI (prin β)<x := by
      rw [norm_prin ht hn h1.le h3.le]
      exact (mul_lt_mul_of_pos_right h2 h3).trans_le (mul_le_mul_of_nonneg_left h4.le hr.le)
    exact pointWeight_le_indicator hx (prin_ne hne) hN (hsf β hβ) (hrgh β hβ)
      (fun p hp hd hN => avoiding_xi_of_large_omega (hω β hβ).1 (hω β hβ).2 hp hd hN)
  have hsum := Finset.sum_le_sum hpt
  simp only [pointWeight,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  rw [← Finset.sum_div,← Finset.sum_div] at hsum
  rw [← Finset.sum_filter] at hsum
  simpa [x] using hsum

end GoldbachDot.HinzDirectChenWeight

end

section
namespace GoldbachDot.HinzIdealRosser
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
    (hD : 1≤D) (hord : L.Pairwise (fun p q => normI q≤normI p))
    (hlarge : ∀ p∈L,1≤normI p) (hL : ∀ p∈L,normI p≤D) {d : Id} (hd : d∈idealSupport D L) : normI d≤D := by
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
    exact (real_signedHit_eq hq (hL.sublist hsub) (fun p hp=>hprime p (hsub.subset hp))).symm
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

end GoldbachDot.HinzIdealRosser

end

section
namespace GoldbachDot.HinzRosserPrimeBox
open HinzIdealRosser HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenTypeI GoldenDirectSieve HinzSwitch
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def primeBox {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) : Finset GZ :=
  (strictBox ht hn hr hs).filter (fun p => Prime (prin p))

theorem divisorRow_primeBox {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (ξ : GZ)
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
  ((paperSmallPrimes ξ z).toList).mergeSort (fun p q=>decide (normI q≤normI p))

theorem mem_rosserPrimes {ξ : GZ} {z : ℝ} {p : Id} :
    p∈rosserPrimes ξ z ↔ p∈paperSmallPrimes ξ z := by
  unfold rosserPrimes
  rw [(List.mergeSort_perm _ _).mem_iff,Finset.mem_toList]

theorem rosserPrimes_order (ξ : GZ) (z : ℝ) :
    (rosserPrimes ξ z).Pairwise (fun p q => normI q≤normI p) := by
  let R (p q : Id) := normI q≤normI p
  letI : IsTrans Id R := ⟨fun _ _ _ h h' => le_trans h' h⟩
  letI : Std.Total R := ⟨fun p q => le_total (normI q) (normI p)⟩
  exact List.pairwise_mergeSort' R _

 


theorem direct_rosser_box {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z D M : ℝ} (hz : 0≤z) :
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

 

theorem direct_rosser_error_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z D M : ℝ}
    (hz : 0≤z) (hD : 1≤D) (hzD : z≤D) :
    (∑ d∈idealSupport D (rosserPrimes ξ z),directError ht hn ξ hr hs M d) ≤
      ∑ d∈bounded D,(muI d)^2*weight 3 d*directError ht hn ξ hr hs M d := by
  let S := idealSupport D (rosserPrimes ξ z)
  have hnd : (rosserPrimes ξ z).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hp (p : Id) (h : p∈rosserPrimes ξ z) : Prime p ∧ normI p<z :=
    (mem_lemma2SmallPrimes hz).mp (Finset.mem_filter.mp (mem_rosserPrimes.mp h)).1
  have hS (d : Id) (hd : d∈S) : d≠⊥ ∧ sf d :=
    support_ne_and_sf hnd (fun p h=>(hp p h).1) hd
  have herr (d : Id) : 0≤directError ht hn ξ hr hs M d := abs_nonneg _
  have hweight (d : Id) : 1≤weight 3 d := one_le_pow₀ (by norm_num : (1:ℝ)≤3)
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

end GoldbachDot.HinzRosserPrimeBox

end

section
namespace GoldbachDot.HinzMertensSecond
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

theorem primeHarmonicCoeff_group {x : ℝ} (hx : 0≤x) (f : ℝ→ℝ) :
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

theorem primeHarmonicCoeff_prefix {x : ℝ} (hx : 0≤x) :
    realPrefix primeHarmonicCoeff x=primeLambdaHarmonic x := by
  have hcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [realPrefix,hcc,Finset.sum_insert (by simp),primeHarmonicCoeff_zero,zero_add]
  simpa [primeLambdaHarmonic] using primeHarmonicCoeff_group hx (fun _ => 1)

noncomputable def primeReciprocal (x : ℝ) : ℝ :=
  ∑ q∈bounded x with Prime q,(normI q)⁻¹

theorem primeReciprocal_group {x : ℝ} (hx : 0≤x) :
    (∑ n∈Finset.Icc 1 ⌊x⌋₊,(Real.log n)⁻¹ * primeHarmonicCoeff n) = primeReciprocal x := by
  rw [primeHarmonicCoeff_group hx (fun n => (Real.log n)⁻¹),primeReciprocal]
  refine Finset.sum_congr rfl (fun d hd=>?_ )
  have hp := (Finset.mem_filter.mp hd).2
  have hN : 1<normI d :=
    lt_of_lt_of_le (by norm_num) (HinzBadPrimePowers.two_le_prime_norm hp)
  rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ (Real.log_pos hN).ne',one_mul]

theorem primeReciprocal_abel {y x : ℝ} (hy : 1<y) (hyx : y≤x) :
    primeReciprocal x-primeReciprocal y =
      primeLambdaHarmonic x/Real.log x-primeLambdaHarmonic y/Real.log y+
        ∫ t in y..x,primeLambdaHarmonic t/(t*(Real.log t)^2) := by
  let f (t : ℝ) := (Real.log t)⁻¹
  have h1 (t : ℝ) (ht : t∈Set.Icc y x) : 1<t := hy.trans_le ht.1
  have h0 (t : ℝ) (ht : t∈Set.Icc y x) : 0<t := zero_lt_one.trans (h1 t ht)
  have hd (t : ℝ) (ht : t∈Set.Icc y x) :
      HasDerivAt f (-(1/(t*(Real.log t)^2))) t := by
    convert (Real.hasDerivAt_log (h0 t ht).ne').inv (Real.log_pos (h1 t ht)).ne' using 1
    ring
  have hc : ContinuousOn (deriv f) (Set.Icc y x) := by
    have hg : ContinuousOn (fun t : ℝ=>-(1/(t*(Real.log t)^2))) (Set.Icc y x) := by
      intro t ht
      have hh : ContinuousAt (fun v : ℝ=>v*(Real.log v)^2) t := continuousAt_id.mul ((Real.continuousAt_log (h0 t ht).ne').pow 2)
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
  (|idealDensity r s|+51+68*(Real.log 4+4))/idealDensity r s+80

theorem mertensC_nonneg {r s : ℝ} (ht : r+s=1) (hr : 1<r) : 0≤mertensC r s := by
  have hp : 0 < idealDensity r s := by
    unfold idealDensity
    exact div_pos (Real.log_pos (by nlinarith)) (by linarith)
  have hl := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
  unfold mertensC
  positivity

 

theorem reciprocal_interval_mertens {r s x y : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hy : 1<y) (hyx : y≤x) :
    |(primeReciprocal x-primeReciprocal y)-(Real.log (Real.log x)-Real.log (Real.log y))|
      ≤ 2*mertensC r s/Real.log y := by
  let C := mertensC r s
  let E (t : ℝ) := primeLambdaHarmonic t-Real.log t
  let w (t : ℝ) := 1/(t*(Real.log t)^2)
  let g (t : ℝ) := E t*w t
  have hC : 0≤C := mertensC_nonneg ht hr
  have hx := hy.trans_le hyx
  have herr (t : ℝ) (ht' : 1<t) : |E t|≤C := primeLambdaHarmonic_mertens ht hn hr ht'.le
  have hpos (t : ℝ) (ht' : t∈Set.Icc y x) : 0<t ∧ 0<Real.log t :=
    ⟨zero_lt_one.trans (hy.trans_le ht'.1), Real.log_pos (hy.trans_le ht'.1)⟩
  have hw : ContinuousOn w (Set.Icc y x) := by
    intro t ht'
    have h := hpos t ht'
    have hh : ContinuousAt (fun t : ℝ=>t*(Real.log t)^2) t :=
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
  have hMon (t : ℝ) (ht' : t∈Set.Icc y x) : |g t|≤C*w t := by
    have h := hpos t ht'
    have hw₀ : 0≤w t := div_nonneg zero_le_one (mul_nonneg h.1.le (sq_nonneg _))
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
  have hxE : |E x/Real.log x|≤C/Real.log x := by
    rw [abs_div,abs_of_pos (Real.log_pos hx)]
    exact div_le_div_of_nonneg_right (herr x hx) (Real.log_pos hx).le
  have hyE : |E y/Real.log y|≤C/Real.log y := by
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

end GoldbachDot.HinzMertensSecond

end
