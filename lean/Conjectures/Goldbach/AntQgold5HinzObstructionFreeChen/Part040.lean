import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part039
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part021
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part014

section
namespace GoldbachDot.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open HinzVaughan HinzMobius IncidenceAlgebra
open scoped Classical BigOperators

noncomputable def pointTypeI (U : ℝ) (t : GZ) : ℝ :=
  if h : t≠0 then
    letI : NeZero t := ⟨h⟩
    letI : DecidableEq (DivWindow t) := fun a b => Classical.propDecidable (a=b)
    letI : DecidableLE (DivWindow t) := fun a b => Classical.propDecidable (a≤b)
    let a := botDivWindow t
    let b := topDivWindow t
    let Λ := mangoldt (windowNorm t)
    let G := low (windowNorm t) U (mu ℝ)
    let L := low (windowNorm t) U Λ
    (L - G*zeta ℝ*L + G*logKernel (windowNorm t) : IA (DivWindow t)) a b
  else 0

private theorem zeta_window_canonical (t : GZ)
    (h : DecidableLE (DivWindow t)) :
    @IncidenceAlgebra.zeta ℝ (DivWindow t) _ _ _ h =
      @IncidenceAlgebra.zeta ℝ (DivWindow t) _ _ _
        (fun a b => Classical.propDecidable (a≤b)) := by
  congr 1
  exact Subsingleton.elim _ _

private theorem mu_window_canonical (t : GZ) [NeZero t]
    (h : DecidableEq (DivWindow t)) :
    @IncidenceAlgebra.mu ℝ (DivWindow t) _ _ _ _ h =
      @IncidenceAlgebra.mu ℝ (DivWindow t) _ _ _ _
        (fun a b => Classical.propDecidable (a=b)) := by
  congr 1
  exact Subsingleton.elim _ _

theorem pointTypeI_eval (U : ℝ) {t : GZ} (ht : t≠0)
    (I : Finset (Ideal GZ)) (hI : ∀ a, a∈I ↔ a≠⊥ ∧ normI a≤U) :
    pointTypeI U t =
      (if normI (Ideal.span {t})≤U then lambdaI (Ideal.span {t}) else 0) -
      (∑ p ∈ I.product I with t∈p.1*p.2, lambdaI p.1*muI p.2) +
      (∑ a ∈ I with t∈a, muI a*(Real.log (normI (Ideal.span {t}))-Real.log (normI a))) := by
  let : NeZero t := ⟨ht⟩
  unfold pointTypeI
  rw [dite_eq_left ht]
  dsimp only
  have h2 := s2_point_incidence t U I hI
  rw [zeta_window_canonical t,mu_window_canonical t] at h2
  have h3 := s3_point_incidence t U I hI
  rw [mu_window_canonical t] at h3
  rw [IncidenceAlgebra.add_apply,IncidenceAlgebra.sub_apply]
  exact congrArg₂ (fun a b : ℝ => a+b)
    (congrArg₂ (fun a b : ℝ => a-b) (s1_point_incidence t U) h2)
    h3

private theorem sum_filtered_swap {M α β : Type*} [AddCommMonoid M]
    (A : Finset α) (B : Finset β) (p : α→β→Prop) (f : α→β→M) :
    (∑ a ∈ A, ∑ b ∈ B with p a b, f a b) = ∑ b ∈ B, ∑ a ∈ A with p a b, f a b := by
  simp_rw [Finset.sum_filter]; exact Finset.sum_comm

set_option maxHeartbeats 1500000 in
 

theorem pointTypeI_box_reindex {r s W H X Y : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d : GZ} (χ : MulChar (GMod d) ℂ)
    (U : ℝ) (I : Finset (Ideal GZ)) (hI : ∀ a, a∈I ↔ a≠⊥ ∧ normI a≤U) :
    (∑ n ∈ cutoffPoints htr hnm 0 0 hW hH X Y, (pointTypeI U n : ℂ)*χ (reduce d n)) =
      actualS1 htr hnm hW hH U X Y χ+actualS2 htr hnm hW hH I X Y χ+
      actualS3 htr hnm hW hH I X Y χ := by
  let S := cutoffPoints htr hnm 0 0 hW hH X Y
  let A (n : GZ) := if σ r n*σ s n≤U then lambdaI (Ideal.span {n}) else 0
  let B (n : GZ) := ∑ p ∈ I.product I with n∈p.1*p.2, lambdaI p.1*muI p.2
  let C (n : GZ) := ∑ a ∈ I with n∈a, muI a*(Real.log (σ r n*σ s n)-Real.log (normI a))
  let f (n : GZ) := χ (reduce d n)
  have hs (n : GZ) (hn : n∈S) : pointTypeI U n = A n-B n+C n := by
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨hr,_,hs,_⟩ := (mem_cellPoints ..).mp hp
    have hn0 : n≠0 := by rintro rfl; simp [σ] at hr
    have hN : normI (Ideal.span {n}) = σ r n*σ s n := by
      unfold normI
      rw [GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
        abs_of_pos (mul_pos hr hs)]
    rw [pointTypeI_eval U hn0 I hI,hN]
  have h1 : (∑ n ∈ S, (A n : ℂ)*f n) = actualS1 htr hnm hW hH U X Y χ := by
    unfold actualS1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hn : σ r n*σ s n≤U <;> simp [A,hn,f]
  have h2 : (∑ n ∈ S, -((B n : ℝ):ℂ)*f n) = actualS2 htr hnm hW hH I X Y χ := by
    unfold actualS2 charCellSum
    calc
      _ = ∑ n ∈ S, ∑ p ∈ I.product I with n∈p.1*p.2,
            ((-(lambdaI p.1*muI p.2) : ℝ):ℂ)*f n := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          simp [B,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_neg_distrib,neg_mul]
      _ = ∑ p ∈ I.product I, ∑ n ∈ S with n∈p.1*p.2,
          ((-(lambdaI p.1*muI p.2) : ℝ):ℂ)*f n := sum_filtered_swap _ _ _ _
      _ = _ := Finset.sum_congr rfl (fun p _ => by rw [Finset.mul_sum]; rfl)
  have h3 : (∑ n ∈ S, (C n : ℂ)*f n) = actualS3 htr hnm hW hH I X Y χ := by
    unfold actualS3
    calc
      _ = ∑ n ∈ S, ∑ a ∈ I with n∈a,
          (muI a : ℂ)*(((Real.log (σ r n*σ s n)-Real.log (normI a) : ℝ):ℂ)*f n) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp [C,Complex.ofReal_sum,Finset.sum_mul,mul_assoc]
      _ = ∑ a ∈ I, ∑ n ∈ S with n∈a,
          (muI a : ℂ)*(((Real.log (σ r n*σ s n)-Real.log (normI a) : ℝ):ℂ)*f n) :=
        sum_filtered_swap _ _ _ _
      _ = _ := Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum]; rfl)
  change (∑ n ∈ S, (pointTypeI U n : ℂ)*f n) = _
  calc
    _ = ∑ n ∈ S, (((A n : ℂ)*f n + -((B n : ℝ):ℂ)*f n) + (C n : ℂ)*f n) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [hs n hn]; push_cast; ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h1,h2,h3]

 

noncomputable def pointTypeIIRemainder (U : ℝ) (t : GZ) : ℝ :=
  if h : t≠0 then
    letI : NeZero t := ⟨h⟩
    letI : DecidableEq (DivWindow t) := fun a b => Classical.propDecidable (a=b)
    letI : DecidableLE (DivWindow t) := fun a b => Classical.propDecidable (a≤b)
    let a := botDivWindow t
    let b := topDivWindow t
    let Λ := mangoldt (windowNorm t)
    let G := low (windowNorm t) U (mu ℝ)
    let L := low (windowNorm t) U Λ
    let R : IA (DivWindow t) := (G*zeta ℝ-1)*(Λ-L)
    (Neg.neg R : IA (DivWindow t)) a b
  else 0

theorem vaughan_point_typeI_typeII (U : ℝ) {t : GZ} (ht : t≠0) :
    lambdaI (Ideal.span {t}) = pointTypeI U t + pointTypeIIRemainder U t := by
  let : NeZero t := ⟨ht⟩
  have h := golden_ideal_vaughan t U
  unfold FourTermsStatement at h
  dsimp only at h
  have he := congrArg (fun f : IA (DivWindow t) => f (botDivWindow t) (topDivWindow t)) h
  have hh := standard_mangoldt_apply t (botDivWindow_le t (topDivWindow t))
  change mangoldt (windowNorm t) (botDivWindow t) (topDivWindow t) =
    lambdaI (quotI (Ideal.span {t}) ⊤) at hh
  rw [quotI_top] at hh
  unfold pointTypeI pointTypeIIRemainder
  simp only [dite_eq_left ht]
  rw [←hh,he,←IncidenceAlgebra.add_apply,←sub_eq_add_neg (G:=IA (DivWindow t))]

 

theorem vaughan_box_typeI_typeII {r s W H X Y : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d : GZ} (χ : MulChar (GMod d) ℂ)
    (U : ℝ) (I : Finset (Ideal GZ)) (hI : ∀ a, a∈I ↔ a≠⊥ ∧ normI a≤U) :
    (∑ n ∈ cutoffPoints htr hnm 0 0 hW hH X Y, (lambdaI (Ideal.span {n}) : ℂ)*χ (reduce d n)) =
      (actualS1 htr hnm hW hH U X Y χ+actualS2 htr hnm hW hH I X Y χ+
        actualS3 htr hnm hW hH I X Y χ) +
      (∑ n ∈ cutoffPoints htr hnm 0 0 hW hH X Y,
        (pointTypeIIRemainder U n : ℂ)*χ (reduce d n)) := by
  rw [←pointTypeI_box_reindex htr hnm hW hH χ U I hI,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  obtain ⟨hp,_⟩ := Finset.mem_filter.mp hn
  obtain ⟨hr,_,_,_⟩ := (mem_cellPoints ..).mp hp
  have hn0 : n≠0 := by rintro rfl; simp [σ] at hr
  rw [vaughan_point_typeI_typeII U hn0]
  push_cast
  ring


end GoldbachDot.GoldenTypeI

end

section
namespace GoldbachDot.HinzTypeIIConductors
open HinzVaughan HinzTypeIIReindex HinzTypeIIPoint HinzTypeIILogSaving HinzTypeIIShells HinzTypeIIBlock
open GoldenTypeI HinzBilinearIdeal IncidenceAlgebra
open scoped Classical BigOperators

 

theorem signed_point (U : ℝ) {n : GI} (hn : n≠0) :
    pointTypeIIRemainder U n = -mass n U := by
  let : NeZero n := ⟨hn⟩
  have H := vaughan_at_element n U
  unfold pointTypeIIRemainder
  rw [dite_eq_left hn]
  dsimp only
  rw [IncidenceAlgebra.neg_apply]
  apply congrArg Neg.neg
  convert H using 9 <;> try exact Subsingleton.elim _ _
  unfold mass; rfl

variable {ι : Type*} [Fintype ι]
noncomputable def qNat (F : Family ι) (i : ι) := (QuadraticAlgebra.norm (F.D i)).natAbs
noncomputable def qSet (F : Family ι) (k : ℕ) := Finset.univ.filter (fun i=> (qNat F i).log2=k)

theorem qspec (F : Family ι) (k : ℕ) {i : ι} (hi : i∈qSet F k) :
    2^k ≤ qNat F i ∧ qNat F i < 2^(k+1) := by
  have hn : qNat F i≠0 := Int.natAbs_ne_zero.mpr (HinzBridge.norm_ne_zero (F.hd i))
  exact (Nat.log2_eq_iff hn).mp (Finset.mem_filter.mp hi).2

noncomputable def subFamily (F : Family ι) (k : ℕ) : Family ↥(qSet F k) where
  D i := F.D i.1
  hd i := F.hd i.1
  hdis i j h := F.hdis _ _ (fun he=>h (Subtype.ext he))
  Q := (2:ℚ)^(k+1)
  hQ := one_le_pow₀ (by norm_num)
  hN i := by
    have he : (qNat F i.1:ℚ) ≤ (2:ℚ)^(k+1) := by exact_mod_cast (qspec F k i.2).2.le
    simpa only [qNat,Nat.cast_natAbs,Int.cast_abs] using he
  J i := F.J i.1
  hJ i := F.hJ i.1

abbrev liftIdx (F : Family ι) (k : ℕ) (p : Index (subFamily F k)) : Index F := ⟨p.1.1,p.2⟩

noncomputable def value {r s W H : ℝ} (F : Family ι) (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (U : ℝ) (ξ η : Index F→ℝ) (p : Index F) :=
    (phi F p.1)⁻¹ * ‖∑ n∈cutoffPoints htr hnm 0 0 hW hH (ξ p) (η p), (mass n U:ℂ)*char F p n‖

theorem conductor_sum {r s W H U T : ℝ} (F : Family ι) (htr : r+s=1) (hnm : r*s= -1)
    (hr : 1<r) (hW : 0<W) (hH : 0<H) (hX : 1≤W*H) (hU : 2≤U) (hT : 1≤T) (hTU : T^2≤U)
    (hrng : ∀ i, 2*T≤absNorm F i ∧ absNorm F i≤Real.sqrt (W*H)/T)
    (ξ η : Index F→ℝ) (hξ : ∀ p,ξ p≤W) (hη : ∀ p,η p≤H) :
    (∑ p : Index F,value F htr hnm hW hH U ξ η p) ≤
    (3+1/Real.log 2)^2*6*C^6*(1+Real.log (W*H))^7*(W*H)/T := by
  let x:=W*H
  let L:=1+Real.log x
  have hT0 := zero_lt_one.trans_le hT
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hX]
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  let cost:=(3+1/Real.log 2)*6*C^6*L^6*x/T
  have hx : 0<x := mul_pos hW hH
  have hcost : 0≤cost := by dsimp [cost]; have hc := const_bounds.1; positivity
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hX
  let S (i:ι) := ∑ χ : ↥(F.J i),value F htr hnm hW hH U ξ η ⟨i,χ⟩
  have hsub (k : ℕ) : (∑ i∈qSet F k,S i) ≤ cost := by
    by_cases hh : (qSet F k).Nonempty
    · obtain ⟨i,hi⟩ := hh
      let P := (2:ℝ)^k
      have hq {i : ι} (hi : i∈qSet F k) : P≤absNorm F i ∧ absNorm F i<2*P := by
        obtain ⟨h1,h2⟩ := qspec F k hi
        have h1' : (2:ℝ)^k ≤ (qNat F i:ℝ) := by exact_mod_cast h1
        have h2' : (qNat F i:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast h2
        rw [pow_succ,mul_comm] at h2'; exact ⟨h1',h2'⟩
      have hp1 : T≤P := by linarith [(hrng i).1,(hq hi).2]
      have hp2 : P≤Real.sqrt x/T := (hq hi).1.trans (hrng i).2
      let G:=subFamily F k
      have hb (i:↥(qSet F k)) : P ≤ absNorm G i := (hq i.2).1
      have hQ : (G.Q:ℝ)≤2*P := by dsimp [G,subFamily,P]; push_cast; rw [pow_succ]; linarith
      let f:=liftIdx F k
      have H := summed_s4_modulus_block G htr hnm hr hW hH hX hU hT0 hTU hp1 hp2 hQ hb
        (fun p=>ξ (f p)) (fun p=>η (f p)) (fun p=>hξ _) (fun p=>hη _)
      change (∑ p : Index G,value F htr hnm hW hH U ξ η (f p)) ≤ cost at H
      rw [Fintype.sum_sigma] at H
      exact (Finset.sum_coe_sort (qSet F k) S).symm.le.trans H
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]; exact hcost
  have hcover (i : ι) (_hi : i∈(Finset.univ : Finset ι)) : (qNat F i).log2∈Finset.range K := by
    have h0 : qNat F i≠0 := Int.natAbs_ne_zero.mpr (HinzBridge.norm_ne_zero (F.hd i))
    have hNt : (qNat F i:ℝ)≤x := (hrng i).2.trans ((div_le_self (Real.sqrt_nonneg _) hT).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hX)))
    apply Finset.mem_range.mpr; apply (Nat.log2_lt h0).mpr
    exact_mod_cast hNt.trans_lt hK
  rw [Fintype.sum_sigma]
  change (∑ i,S i) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hcover S]
  calc
    _ ≤ ∑ _k∈Finset.range K,cost := Finset.sum_le_sum (fun k _=>hsub k)
    _ = (K:ℝ)*cost := by simp
    _ ≤ ((3+1/Real.log 2)*L)*cost := mul_le_mul_of_nonneg_right (by linarith) hcost
    _ = _ := by dsimp [L,cost,x]; ring

end GoldbachDot.HinzTypeIIConductors

end

section
namespace GoldbachDot.HinzTypeIIComplete
open HinzVaughan HinzTypeIIPoint HinzTypeIILogSaving HinzTypeIIShells HinzTypeIIConductors
open GoldenTypeI HinzBilinearIdeal
open scoped Classical BigOperators
variable {ι : Type*} [Fintype ι]

noncomputable def signedSum {r s W H : ℝ} (F : Family ι) (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (U : ℝ) (p : Index F) (z : ℝ×ℝ) : ℂ :=
  ∑ n∈cutoffPoints htr hnm 0 0 hW hH z.1 z.2, (pointTypeIIRemainder U n:ℂ)*char F p n

theorem clipped {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H) (a b : ℝ) :
    cutoffPoints htr hnm 0 0 hW hH (min a W) (min b H)=cutoffPoints htr hnm 0 0 hW hH a b := by
  ext n
  simp only [cutoffPoints,Finset.mem_filter,le_min_iff]
  constructor
  · rintro ⟨h1,⟨ha,_⟩,hb,_⟩; exact ⟨h1,ha,hb⟩
  · rintro ⟨h1,ha,hb⟩
    have hcell := (mem_cellPoints ..).mp h1
    simp only [inCell,zero_add] at hcell
    exact ⟨h1,⟨ha,hcell.2.1⟩,hb,hcell.2.2.2⟩

theorem signed_abs {r s W H : ℝ} (F : Family ι) (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (U : ℝ) (p : Index F) (z : ℝ×ℝ) :
    ‖signedSum F htr hnm hW hH U p z‖ =
      ‖∑ n∈cutoffPoints htr hnm 0 0 hW hH z.1 z.2,(mass n U:ℂ)*char F p n‖ := by
  let S:=cutoffPoints htr hnm 0 0 hW hH z.1 z.2
  have he : signedSum F htr hnm hW hH U p z = -(∑ n∈S,(mass n U:ℂ)*char F p n) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hcell := (mem_cellPoints ..).mp (Finset.mem_filter.mp hn).1
    have hpos := hcell.1
    have hn0 : n≠0 := by rintro rfl; simp [σ] at hpos
    rw [signed_point U hn0,Complex.ofReal_neg,neg_mul]
  rw [he,norm_neg]

theorem finite_signed {r s W H : ℝ} (F : Family ι) (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (U : ℝ) (p : Index F) :
    (Set.range (fun z : ℝ×ℝ=>‖signedSum F htr hnm hW hH U p z‖)).Finite := by
  let S:=cellPoints htr hnm 0 0 hW hH
  let v (B : Finset GI):=‖∑ n∈B,(pointTypeIIRemainder U n:ℂ)*char F p n‖
  apply (S.powerset.finite_toSet.image v).subset
  rintro _ ⟨z,rfl⟩
  exact ⟨cutoffPoints htr hnm 0 0 hW hH z.1 z.2,Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

noncomputable def K : ℝ := (3+1/Real.log 2)^2*6*C^6

 


theorem high_conductor_typeII {r s W H U : ℝ} (F : Family ι) (htr : r+s=1) (hnm : r*s= -1)
    (hr : 1<r) (hW : 0<W) (hH : 0<H) (hX : 1≤W*H) (A : ℕ)
    (hU : 2≤U) (hUL : (1+Real.log (W*H))^(2*(A+7))≤U)
    (hrng : ∀ i, 2*(1+Real.log (W*H))^(A+7)≤absNorm F i ∧
      absNorm F i≤Real.sqrt (W*H)/(1+Real.log (W*H))^(A+7)) :
    (∑ p : Index F,(phi F p.1)⁻¹*(⨆ z : ℝ×ℝ,‖signedSum F htr hnm hW hH U p z‖)) ≤
    K*(W*H)/(1+Real.log (W*H))^A := by
  let x:=W*H
  let L:=1+Real.log x
  let T:=L^(A+7)
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hX]
  have hp : 0<L := zero_lt_one.trans_le hl
  have ht : 1≤T := one_le_pow₀ hl
  have hTU : T^2≤U := by dsimp [T]; rw [←pow_mul,mul_comm]; exact hUL
  have him (p : Index F) :
      (⨆ z : ℝ×ℝ,‖signedSum F htr hnm hW hH U p z‖) ∈
        Set.range (fun z : ℝ×ℝ=>‖signedSum F htr hnm hW hH U p z‖) :=
    (Set.range_nonempty _).csSup_mem (finite_signed F htr hnm hW hH U p)
  choose z hz using him
  let ξ (p:Index F):= min (z p).1 W
  let η (p:Index F):= min (z p).2 H
  have hh:=conductor_sum F htr hnm hr hW hH hX hU ht hTU hrng ξ η (fun _=>min_le_right ..) (fun _=>min_le_right ..)
  have he (p:Index F) : value F htr hnm hW hH U ξ η p =
      (phi F p.1)⁻¹*(⨆ z : ℝ×ℝ,‖signedSum F htr hnm hW hH U p z‖) := by
    unfold value
    rw [←hz p]
    change (phi F p.1)⁻¹*‖∑ n∈cutoffPoints htr hnm 0 0 hW hH (min (z p).1 W) (min (z p).2 H),
        (mass n U:ℂ)*char F p n‖ = _
    rw [clipped]
    exact congrArg ((phi F p.1)⁻¹*·) (signed_abs F htr hnm hW hH U p (z p)).symm
  simp_rw [he] at hh
  apply hh.trans_eq
  change K*L^7*x/L^(A+7) = K*x/L^A
  rw [pow_add]
  field_simp
end GoldbachDot.HinzTypeIIComplete

end

section
namespace GoldbachDot.HinzHighConductor
open HinzVaughan HinzTypeIIComplete GoldenTypeI HinzBilinearIdeal
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open scoped Classical BigOperators

noncomputable def boxΛ {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H)
    {d : GI} (χ : MulChar (GMod d) ℂ) (z : ℝ×ℝ) : ℂ :=
  ∑ n∈cutoffPoints htr hnm 0 0 hW hH z.1 z.2, (lambdaI (Ideal.span {n}):ℂ)*χ (reduce d n)

theorem finite_boxΛ {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H)
    {d : GI} (χ : MulChar (GMod d) ℂ) :
    (Set.range fun z : ℝ×ℝ=>‖boxΛ htr hnm hW hH χ z‖).Finite := by
  let S:=cellPoints htr hnm 0 0 hW hH
  let f (B : Finset GI):=‖∑ n∈B,(lambdaI (Ideal.span {n}):ℂ)*χ (reduce d n)‖
  apply (S.powerset.finite_toSet.image f).subset
  rintro _ ⟨z,rfl⟩
  exact ⟨cutoffPoints htr hnm 0 0 hW hH z.1 z.2,Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

noncomputable def actualFamily (D : Finset GI) {Q : ℝ} (hQ : 1≤Q)
    (hd : ∀ d∈D,d≠0 ∧ (Nat.card (GMod d):ℝ)≤Q)
    (hdist : (D : Set GI).InjOn fun d=>Ideal.span ({d}:Set GI))
    (J : ∀ d : GI,Finset (MulChar (GMod d) ℂ))
    (hJ : ∀ d∈D,∀ χ∈J d,GoldenGauss.PrimitiveOnCongruenceKernels χ) : Family ↥D where
  D i := i.1
  hd i := (hd i i.2).1
  hdis i j hij hass := hij (Subtype.ext (hdist i.2 j.2 (Ideal.span_singleton_eq_span_singleton.mpr hass)))
  Q := ⌈Q⌉₊
  hQ := by exact_mod_cast Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hQ)
  hN i := by
    have h : Nat.card (GMod i.1) ≤ ⌈Q⌉₊ := by exact_mod_cast ((hd i i.2).2.trans (Nat.le_ceil Q))
    rw [GoldenModulus.golden_quotient_card] at h
    have he : ((QuadraticAlgebra.norm i.1).natAbs:ℚ) ≤ (⌈Q⌉₊:ℚ) := by exact_mod_cast h
    simpa only [Nat.cast_natAbs,Int.cast_abs] using he
  J i := J i
  hJ i := hJ i i.2

theorem finset_index_sum (D : Finset GI) {Q : ℝ} (hQ : 1≤Q)
    (hd : ∀ d∈D,d≠0 ∧ (Nat.card (GMod d):ℝ)≤Q)
    (hdist : (D : Set GI).InjOn fun d=>Ideal.span ({d}:Set GI))
    (J : ∀ d : GI,Finset (MulChar (GMod d) ℂ))
    (hJ : ∀ d∈D,∀ χ∈J d,GoldenGauss.PrimitiveOnCongruenceKernels χ)
    (f : ∀ d : GI,MulChar (GMod d) ℂ → ℝ) :
    let F:=actualFamily D hQ hd hdist J hJ
    (∑ p : Index F,(phi F p.1)⁻¹*f p.1 p.2.1) =
    ∑ d∈D,(∑ χ∈J d,f d χ)/(Nat.card (GMod d)ˣ:ℝ) := by
  dsimp only
  rw [Fintype.sum_sigma,← Finset.sum_coe_sort D]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_inv_mul,Finset.mul_sum]
  exact Finset.sum_coe_sort (J i) (fun χ=> (Nat.card (GMod (i:GI))ˣ:ℝ)⁻¹*f i χ)

noncomputable def highConstant (A : ℕ) := typeIConstant (2*(A+7))+HinzTypeIIComplete.K

 


theorem high_conductor_lambda {r s W H Q : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr : 1<r) (hW : 0<W) (hH : 0<H) (hX : 1≤W*H) (hL : 2≤1+Real.log (W*H))
    (hQ : 1≤Q) (A : ℕ) (hQ' : Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+37))
    (D : Finset GI) (hd : ∀ d∈D,d≠0 ∧
        2*(1+Real.log (W*H))^(A+7)≤(Nat.card (GMod d):ℝ) ∧ (Nat.card (GMod d):ℝ)≤Q)
    (hdist : (D : Set GI).InjOn fun d=>Ideal.span ({d}:Set GI))
    (J : ∀ d : GI,Finset (MulChar (GMod d) ℂ))
    (hJ : ∀ d∈D,∀ χ∈J d,GoldenGauss.PrimitiveOnCongruenceKernels χ) :
    (∑ d∈D,(∑ χ∈J d,⨆ z : ℝ×ℝ,‖boxΛ htr hnm hW hH χ z‖)/(Nat.card (GMod d)ˣ:ℝ)) ≤
      highConstant A*(W*H)/(1+Real.log (W*H))^A := by
  let x:=W*H
  let L:=1+Real.log x
  let E := 2*(A+7)
  let U:=L^E
  have hl : 1≤L := by linarith
  have hp : 0<L := zero_lt_one.trans_le hl
  have hu : 2≤U := by
    have h := pow_le_pow_right₀ hl (show 1≤E by dsimp [E]; omega)
    simpa only [pow_one] using hL.trans (by simpa only [pow_one] using h)
  have hd0 (d : GI) (h : d∈D) := And.intro (hd d h).1 (hd d h).2.2
  let F:=actualFamily D hQ hd0 hdist J hJ
  have hcard (i : ↥D) : absNorm F i=(Nat.card (GMod i.1):ℝ) := by
    rw [GoldenModulus.golden_quotient_card]; rfl
  have hpow := one_le_pow₀ (n:=A+7) hl
  have hhd (d) (h : d∈D) : d≠0 ∧ 1<Nat.card (GMod d) ∧ normI (Ideal.span {d})≤Q := by
    have hlt : (1:ℝ)<Nat.card (GMod d) := by linarith [(hd d h).2.1]
    exact ⟨(hd d h).1,by exact_mod_cast hlt,(hd d h).2.2⟩
  have hB : 2*E+A+9 ≤ 5*A+37 := by dsimp [E]; omega
  obtain ⟨I,hI,X,Y,hmax,hEstI⟩ := hinz_typeI_quadratic htr hnm hr hW hH hX
    (by linarith : 1≤U) hQ A (5*A+37) E hB (le_refl _) hQ' D hhd hdist J hJ
  let bnd (d : GI) (χ : MulChar (GMod d) ℂ) := ‖actualS1 htr hnm hW hH U (X d χ) (Y d χ) χ+
    actualS2 htr hnm hW hH I (X d χ) (Y d χ) χ+actualS3 htr hnm hW hH I (X d χ) (Y d χ) χ‖
  have hEstI' : (∑ p : Index F,(phi F p.1)⁻¹*bnd p.1 p.2.1) ≤ typeIConstant E*x/L^(A+3) := by
    rw [finset_index_sum D hQ hd0 hdist J hJ bnd]
    exact hEstI
  have hmQ : Q≤Real.sqrt x/L^(A+7) := hQ'.trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos hp _) (pow_le_pow_right₀ hl (by omega)))
  have hR (i) : 2*L^(A+7)≤absNorm F i ∧ absNorm F i≤Real.sqrt x/L^(A+7) := by
    rw [hcard]; exact ⟨(hd i i.2).2.1,(hd i i.2).2.2.trans hmQ⟩
  have hEstII := high_conductor_typeII F htr hnm hr hW hH hX A hu (le_refl _) hR
  let f (d : GI) (χ : MulChar (GMod d) ℂ) := ⨆ z : ℝ×ℝ,‖boxΛ htr hnm hW hH χ z‖
  have hpoint (p : Index F) : f p.1 p.2.1 ≤ bnd p.1 p.2.1+
      (⨆ z : ℝ×ℝ,‖signedSum F htr hnm hW hH U p z‖) := by
    apply ciSup_le
    rintro ⟨α,β⟩
    let c : MulChar (GMod (p.1:GI)) ℂ := p.2.1
    change ‖boxΛ htr hnm hW hH (d:=(p.1:GI)) c (α,β)‖ ≤ bnd p.1 c + _
    have h := vaughan_box_typeI_typeII htr hnm hW hH c U I hI (X:=α) (Y:=β)
    change boxΛ htr hnm hW hH (d:=(p.1:GI)) c (α,β) = _ at h
    rw [h]
    apply (norm_add_le _ _).trans
    apply add_le_add (hmax p.1 c α β)
    exact le_ciSup (f:=fun z : ℝ×ℝ=>‖signedSum F htr hnm hW hH U p z‖)
      (finite_signed F htr hnm hW hH U p).bddAbove (α,β)
  change (∑ d∈D,(∑ χ∈J d,f d χ)/(Nat.card (GMod d)ˣ:ℝ)) ≤ _
  rw [←finset_index_sum D hQ hd0 hdist J hJ f]
  calc
    _ ≤ ∑ p : Index F,((phi F p.1)⁻¹*bnd p.1 p.2.1 + (phi F p.1)⁻¹*
        (⨆ z : ℝ×ℝ,‖signedSum F htr hnm hW hH U p z‖)) := by
      apply Finset.sum_le_sum; intro p _; rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (hpoint p) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ typeIConstant E*x/L^(A+3)+HinzTypeIIComplete.K*x/L^A := by
      rw [Finset.sum_add_distrib]; exact add_le_add hEstI' hEstII
    _ ≤ (typeIConstant E+HinzTypeIIComplete.K)*x/L^A := by
      have h0 : 0≤typeIConstant E := by
        unfold typeIConstant
        have h2 := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
      rw [add_mul,add_div]
      apply add_le_add_left
      apply div_le_div_of_nonneg_left (mul_nonneg h0 (mul_pos hW hH).le) (pow_pos hp _)
      exact pow_le_pow_right₀ hl (by omega)
end GoldbachDot.HinzHighConductor

end

section
namespace GoldbachDot.HinzScalarPrimeInputs
open HinzVaughan HinzDivisorMoment GoldenTypeI
open scoped Classical BigOperators

noncomputable def primeWeight (n : GI) : ℝ := if Prime n then Real.log (normI (prin n)) else 0

noncomputable def clippedArea (W H : ℝ) (z : ℝ × ℝ) : ℝ :=
  max 0 (min W z.1) * max 0 (min H z.2)

noncomputable def primeSum {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1)
    (hw : 0<W) (hh : 0<H) (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ) (z : ℝ×ℝ) : ℂ :=
  ∑ n∈cutoffPoints tr nm 0 0 hw hh z.1 z.2,(primeWeight n:ℂ)*ψ (Ideal.Quotient.mk d n)

 

def NonprincipalPrimeSW : Prop :=
  ∀ B C : ℕ, ∃ K X₀ : ℝ, 0<K ∧ 1≤X₀ ∧
    ∀ {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1), 1<r →
      ∀ (hw : 0<W) (hh : 0<H), X₀≤W*H →
      ∀ (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ), d≠⊥ → 1<normI d →
        normI d≤(1+Real.log (W*H))^B → ψ≠1 → GoldenGauss.PrimitiveOnCongruenceKernels ψ →
        ∀ z : ℝ×ℝ, ‖primeSum tr nm hw hh d ψ z‖≤K*(W*H)/(1+Real.log (W*H))^C

 

def UnitPrimePNT : Prop :=
  ∀ C : ℕ, ∃ K X₀ : ℝ, 0<K ∧ 1≤X₀ ∧
    ∀ {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1), 1<r →
      ∀ (hw : 0<W) (hh : 0<H), X₀≤W*H → ∀ z : ℝ×ℝ,
        ‖primeSum tr nm hw hh ⊤ 1 z-(clippedArea W H z/(2*Real.log r):ℝ)‖≤
          K*(W*H)/(1+Real.log (W*H))^C

end GoldbachDot.HinzScalarPrimeInputs

end
