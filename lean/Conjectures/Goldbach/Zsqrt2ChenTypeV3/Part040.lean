import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part039
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part015

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open HinzVaughan (normI)
open scoped Classical BigOperators

noncomputable def typeIConstant (D : ℕ) : ℝ :=
  let F := 3+1/Real.log 2
  8*(2*(D:ℝ)*F+336*(D:ℝ)*F^2+84*(3+(D:ℝ))*F^2)




theorem hinz_typeI_quadratic {r s W H U Q : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H)
    (hU : 1≤U) (hQ : 1≤Q) (A B E : ℕ) (hB : 2*E+A+9≤B)
    (hU' : U≤(1+Real.log (W*H))^E) (hQ' : Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^B)
    (D : Finset GZ) (hd : ∀ d∈D, d≠0 ∧ 1 < Nat.card (GMod d) ∧ normI (Ideal.span {d})≤Q)
    (hdist : (D : Set GZ).InjOn fun d => Ideal.span ({d} : Set GZ))
    (J : ∀ d : GZ, Finset (MulChar (GMod d) ℂ))
    (hJ : ∀ d∈D, ∀ χ∈J d, GoldenGauss.PrimitiveOnCongruenceKernels χ) :
    ∃ I : Finset (Ideal GZ),
      (∀ a, a∈I ↔ a≠⊥ ∧ normI a≤U) ∧
      let T (d : GZ) (χ : MulChar (GMod d) ℂ) (x y : ℝ) : ℂ :=
        actualS1 htr hnm hW hH U x y χ+actualS2 htr hnm hW hH I x y χ+
        actualS3 htr hnm hW hH I x y χ
      ∃ X Y : ∀ d : GZ, MulChar (GMod d) ℂ → ℝ,
        (∀ d χ x y, ‖T d χ x y‖ ≤ ‖T d χ (X d χ) (Y d χ)‖) ∧
        (∑ d ∈ D, charMean (J d) (fun χ => T d χ (X d χ) (Y d χ))) ≤
          typeIConstant E*(W*H)/(1+Real.log (W*H))^(A+3) := by
  obtain ⟨I,hI⟩ := exists_all_small_ideals htr hnm hr1 (zero_lt_one.trans_le hU)
  obtain ⟨K,hK,hbudget⟩ := actual_typeI_choose_range hWH hU hQ A B E hB hU' hQ'
  obtain ⟨X,Y,hXY,hM⟩ := actualS123_max_moduli htr hnm hr1 hW hH hWH hU hQ K hK D
    (fun d h => ⟨(hd d h).1,(hd d h).2.2⟩) hdist J
    (fun d h χ hc => genuine_primitive_ne_one (hd d h).1 (hd d h).2.1 (hJ d h χ hc))
    I (fun a ha => (hI a).mp ha)
  exact ⟨I,hI,X,Y,hXY,hM.trans hbudget⟩

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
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


theorem pointTypeI_box_reindex {r s W H X Y : ℝ} (htr : r+s=2) (hnm : r*s= -1)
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



theorem vaughan_box_typeI_typeII {r s W H X Y : ℝ} (htr : r+s=2) (hnm : r*s= -1)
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


end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.HinzTypeIIConductors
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
  convert H using 9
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

noncomputable def value {r s W H : ℝ} (F : Family ι) (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (U : ℝ) (ξ η : Index F→ℝ) (p : Index F) :=
    (phi F p.1)⁻¹ * ‖∑ n∈cutoffPoints htr hnm 0 0 hW hH (ξ p) (η p), (mass n U:ℂ)*char F p n‖

theorem conductor_sum {r s W H U T : ℝ} (F : Family ι) (htr : r+s=2) (hnm : r*s= -1)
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

end RootTwoDot.HinzTypeIIConductors

end

section
namespace RootTwoDot.HinzTypeIIComplete
open HinzVaughan HinzTypeIIPoint HinzTypeIILogSaving HinzTypeIIShells HinzTypeIIConductors
open GoldenTypeI HinzBilinearIdeal
open scoped Classical BigOperators
variable {ι : Type*} [Fintype ι]

noncomputable def signedSum {r s W H : ℝ} (F : Family ι) (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (U : ℝ) (p : Index F) (z : ℝ×ℝ) : ℂ :=
  ∑ n∈cutoffPoints htr hnm 0 0 hW hH z.1 z.2, (pointTypeIIRemainder U n:ℂ)*char F p n

theorem clipped {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H) (a b : ℝ) :
    cutoffPoints htr hnm 0 0 hW hH (min a W) (min b H)=cutoffPoints htr hnm 0 0 hW hH a b := by
  ext n
  simp only [cutoffPoints,Finset.mem_filter,le_min_iff]
  constructor
  · rintro ⟨h1,⟨ha,_⟩,hb,_⟩; exact ⟨h1,ha,hb⟩
  · rintro ⟨h1,ha,hb⟩
    have hcell := (mem_cellPoints ..).mp h1
    simp only [inCell,zero_add] at hcell
    exact ⟨h1,⟨ha,hcell.2.1⟩,hb,hcell.2.2.2⟩

theorem signed_abs {r s W H : ℝ} (F : Family ι) (htr : r+s=2) (hnm : r*s= -1)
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

theorem finite_signed {r s W H : ℝ} (F : Family ι) (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (U : ℝ) (p : Index F) :
    (Set.range (fun z : ℝ×ℝ=>‖signedSum F htr hnm hW hH U p z‖)).Finite := by
  let S:=cellPoints htr hnm 0 0 hW hH
  let v (B : Finset GI):=‖∑ n∈B,(pointTypeIIRemainder U n:ℂ)*char F p n‖
  apply (S.powerset.finite_toSet.image v).subset
  rintro _ ⟨z,rfl⟩
  exact ⟨cutoffPoints htr hnm 0 0 hW hH z.1 z.2,Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

noncomputable def K : ℝ := (3+1/Real.log 2)^2*6*C^6




theorem high_conductor_typeII {r s W H U : ℝ} (F : Family ι) (htr : r+s=2) (hnm : r*s= -1)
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
end RootTwoDot.HinzTypeIIComplete

end

section
namespace RootTwoDot.HinzHighConductor
open HinzVaughan HinzTypeIIComplete GoldenTypeI HinzBilinearIdeal
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open scoped Classical BigOperators

noncomputable def boxΛ {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H)
    {d : GI} (χ : MulChar (GMod d) ℂ) (z : ℝ×ℝ) : ℂ :=
  ∑ n∈cutoffPoints htr hnm 0 0 hW hH z.1 z.2, (lambdaI (Ideal.span {n}):ℂ)*χ (reduce d n)

theorem finite_boxΛ {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H)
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




theorem high_conductor_lambda {r s W H Q : ℝ} (htr : r+s=2) (hnm : r*s= -1)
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
end RootTwoDot.HinzHighConductor

end

section
namespace RootTwoDot.HinzScalarPrimeInputs
open HinzVaughan HinzDivisorMoment GoldenTypeI
open scoped Classical BigOperators

noncomputable def primeWeight (n : GI) : ℝ := if Prime n then Real.log (normI (prin n)) else 0

noncomputable def clippedArea (W H : ℝ) (z : ℝ × ℝ) : ℝ :=
  max 0 (min W z.1) * max 0 (min H z.2)

noncomputable def primeSum {r s W H : ℝ} (tr : r+s=2) (nm : r*s= -1)
    (hw : 0<W) (hh : 0<H) (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ) (z : ℝ×ℝ) : ℂ :=
  ∑ n∈cutoffPoints tr nm 0 0 hw hh z.1 z.2,(primeWeight n:ℂ)*ψ (Ideal.Quotient.mk d n)



def NonprincipalPrimeSW : Prop :=
  ∀ B C : ℕ, ∃ K X₀ : ℝ, 0<K ∧ 1≤X₀ ∧
    ∀ {r s W H : ℝ} (tr : r+s=2) (nm : r*s= -1), 1<r →
      ∀ (hw : 0<W) (hh : 0<H), X₀≤W*H →
      ∀ (d : Ideal GI) (ψ : MulChar (GI ⧸ d) ℂ), d≠⊥ → 1<normI d →
        normI d≤(1+Real.log (W*H))^B → ψ≠1 → GoldenGauss.PrimitiveOnCongruenceKernels ψ →
        ∀ z : ℝ×ℝ, ‖primeSum tr nm hw hh d ψ z‖≤K*(W*H)/(1+Real.log (W*H))^C



def UnitPrimePNT : Prop :=
  ∀ C : ℕ, ∃ K X₀ : ℝ, 0<K ∧ 1≤X₀ ∧
    ∀ {r s W H : ℝ} (tr : r+s=2) (nm : r*s= -1), 1<r →
      ∀ (hw : 0<W) (hh : 0<H), X₀≤W*H → ∀ z : ℝ×ℝ,
        ‖primeSum tr nm hw hh ⊤ 1 z-(clippedArea W H z/(2*Real.log r):ℝ)‖≤
          K*(W*H)/(1+Real.log (W*H))^C

end RootTwoDot.HinzScalarPrimeInputs

end

section
namespace RootTwoDot.HinzImprimitiveError
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzBadPrimePowers HinzFiniteConductor GoldenTypeI
open UniqueFactorizationMonoid
open scoped Classical BigOperators

noncomputable def powers (A : Finset GI) (p : Ideal GI) :=
  A.filter fun n=> ∃ k : ℕ, prin n=p^(k+1)

theorem prime_log_sum {q : Ideal GI} (hq : q≠⊥) :
    ∑ p∈(normalizedFactors q).toFinset,Real.log (normI p) ≤ Real.log (normI q) := by
  rw [log_norm_prime_powers q hq]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Multiset.mem_toFinset.mp hp
  have hlog:=Real.log_nonneg (normI_ge_one (prime_of_normalized_factor p hp').ne_zero)
  have hc : 1≤(normalizedFactors q).count p := Multiset.count_pos.mpr hp'
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_mul_of_one_le_left hlog (by exact_mod_cast hc)

theorem norm_char_le_one {R : Type*} [CommRing R] [Finite R] (χ : MulChar R ℂ) (x : R) :
    ‖χ x‖≤1 := by
  let : Fintype R := Fintype.ofFinite R
  by_cases h : IsUnit x
  · obtain ⟨v,hv⟩ := h
    have hh := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v)
    rw [MulChar.coe_equivToUnitHom,hv] at hh
    exact hh.le
  · simp [MulChar.map_nonunit χ h]




theorem imprimitive_error {r s W H : ℝ} (tr : r+s=2) (nm : r*s= -1) (hH : 0<H)
    (K : ℕ) (hK : W*H<(2:ℝ)^K) (A : Finset GI)
    (hA : ∀ n∈A,0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H)
    {q d : Ideal GI} (hq : q≠⊥) (h : q≤d) {χ : MulChar (GI ⧸ q) ℂ}
    {ψ : MulChar (GI ⧸ d) ℂ} (hc : Induces h χ ψ) :
    ‖(∑ n∈A,(lambdaI (prin n):ℂ)*χ (Ideal.Quotient.mk q n))-
      (∑ n∈A,(lambdaI (prin n):ℂ)*ψ (Ideal.Quotient.mk d n))‖ ≤ (K:ℝ)^2*Real.log (normI q) := by
  let P:=(normalizedFactors q).toFinset
  have hp {p : Ideal GI} (hm : p∈P) : Prime p := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hm)
  have hl {p : Ideal GI} (hm : p∈P) := Real.log_nonneg (normI_ge_one (hp hm).ne_zero)
  have hd : d≠⊥ := by rintro rfl; exact hq (le_bot_iff.mp h)
  let : Finite (GI ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let cost (n : GI) (p : Ideal GI) := if n∈powers A p then Real.log (normI p) else 0
  have hcost (n : GI) {p : Ideal GI} (hm : p∈P) : 0≤cost n p := by dsimp [cost]; split <;> simp [hl hm]
  let diff (n : GI) : ℂ := (lambdaI (prin n):ℂ)*χ (Ideal.Quotient.mk q n)-
    (lambdaI (prin n):ℂ)*ψ (Ideal.Quotient.mk d n)
  have hpoint (n : GI) (hn : n∈A) : ‖diff n‖ ≤ ∑ p∈P,cost n p := by
    by_cases hu : IsUnit (Ideal.Quotient.mk q n)
    · simp [diff,induces_apply_unit h hc n hu,Finset.sum_nonneg (fun p hm=>hcost n hm)]
    by_cases hpow : ∃ p : Ideal GI, Prime p ∧ ∃ k : ℕ, prin n=p^(k+1)
    · obtain ⟨p,hp',k,he⟩:=hpow
      have hdvd := nonunit_prime_support hq hp' he hu
      have hmem : p∈P := Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hq).mpr
        ⟨(Ideal.prime_iff_isPrime hp'.ne_zero).mp hp', Ideal.dvd_iff_le.mp hdvd⟩)
      have hpow' : n∈powers A p := Finset.mem_filter.mpr ⟨hn,k,he⟩
      have H:=Finset.single_le_sum (f:=cost n) (fun p hm=>hcost n hm) hmem
      simp only [cost,ite_eq_left hpow'] at H
      dsimp only [diff]
      rw [he,lambdaI_power p hp' k,MulChar.map_nonunit χ hu,mul_zero,zero_sub,norm_neg,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hl hmem)]
      exact (mul_le_of_le_one_right (hl hmem) (norm_char_le_one ψ _)).trans H
    · have hv : lambdaI (prin n)=0 := by rw [lambdaI,dite_eq_right hpow]
      simp [diff,hv,Finset.sum_nonneg (fun p hm=>hcost n hm)]
  have hrow (p) (hm : p∈P) : ∑ n∈A,cost n p ≤ (K:ℝ)^2*Real.log (normI p) := by
    have hsub : powers A p ⊆ A := Finset.filter_subset _ _
    have hh:=fixed_prime_box_count tr nm hH K hK (powers A p) p (hp hm) (by
      intro n hn; obtain ⟨ha,he⟩:= Finset.mem_filter.mp hn; exact ⟨he,hA n ha⟩)
    have heq : ∑ n∈A,cost n p=∑ n∈powers A p,cost n p := (Finset.sum_subset hsub (by
      intro n hn hno; simp [cost,hno])).symm
    rw [heq]
    calc
      _ = ∑ _n∈powers A p,Real.log (normI p) := Finset.sum_congr rfl (fun n hn=>ite_eq_left hn)
      _ = ((powers A p).card:ℝ)*Real.log (normI p) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show (powers A p).card ≤ K^2 by simpa [pow_two] using hh)) (hl hm)
  rw [←Finset.sum_sub_distrib]
  calc
    ‖∑ n∈A,diff n‖ ≤ ∑ n∈A,‖diff n‖ := norm_sum_le _ _
    _ ≤ ∑ n∈A,∑ p∈P,cost n p := Finset.sum_le_sum hpoint
    _ = ∑ p∈P,∑ n∈A,cost n p := Finset.sum_comm
    _ ≤ ∑ p∈P,(K:ℝ)^2*Real.log (normI p) := Finset.sum_le_sum hrow
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (prime_log_sum hq) (sq_nonneg _)
end RootTwoDot.HinzImprimitiveError

end

section
namespace RootTwoDot.HinzHigherPrimePowers
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzBadPrimePowers HinzFiniteConductor
open HinzImprimitiveError HinzScalarPrimeInputs GoldenTypeI
open scoped Classical BigOperators

theorem prime_iff_prin {n : GI} (hn : n≠0) : Prime n ↔ Prime (prin n) :=
  (Ideal.span_singleton_prime hn).symm.trans (Ideal.prime_iff_isPrime (prin_ne hn)).symm

theorem lambdaI_prime {n : GI} (h : Prime n) : lambdaI (prin n)=primeWeight n := by
  rw [primeWeight,ite_eq_left h]
  simpa using (lambdaI_power (prin n) ((prime_iff_prin h.ne_zero).mp h) 0)

theorem higher_power_remainder {n : GI} (hn : n≠0) (he : lambdaI (prin n)≠primeWeight n) :
    ¬Prime n ∧ ∃ (p : Ideal GI) (k : ℕ),Prime p ∧ prin n=p^(k+2) := by
  have hnp : ¬Prime n := fun hp=>he (lambdaI_prime hp)
  refine ⟨hnp,?_⟩
  have hz : lambdaI (prin n)≠0 := by simpa [primeWeight,hnp] using he
  by_cases hs : ∃ p : Ideal GI,Prime p ∧ ∃ j : ℕ,prin n=p^(j+1)
  · obtain ⟨p,hp,j,hj⟩:=hs
    cases j with
    | zero => simp only [zero_add,pow_one] at hj; exact (hnp ((prime_iff_prin hn).mpr (hj ▸ hp))).elim
    | succ j => exact ⟨p,j,hp,hj⟩
  · exact (hz (by rw [lambdaI,dite_eq_right hs])).elim



theorem remove_higher_powers {r s W H : ℝ} (tr : r+s=2) (nm : r*s= -1) (hr : 1<r)
    (hw : 0<W) (hh : 0<H) (hx : 1≤W*H) (K : ℕ) (hK : W*H<(2:ℝ)^K) (A : Finset GI)
    (hA : ∀ n∈A,0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H)
    (c : GI→ℂ) (hc : ∀ n∈A,‖c n‖≤1) :
    ‖(∑ n∈A,(lambdaI (prin n):ℂ)*c n)-(∑ n∈A,(primeWeight n:ℂ)*c n)‖ ≤
      (3*Real.sqrt (W*H)+1)*(K:ℝ)^2*Real.log (W*H) := by
  let x:=W*H
  let S:=(bounded (Real.sqrt x)).filter Prime
  let E:=A.filter (fun n=>lambdaI (prin n)≠primeWeight n)
  let D (n : GI):=(lambdaI (prin n):ℂ)*c n-(primeWeight n:ℂ)*c n
  have hp {p} (hm : p∈S) : Prime p := (Finset.mem_filter.mp hm).2
  have h0 {n} (hn : n∈A) : n≠0 := by rintro rfl; simpa [σ] using (hA 0 hn).1
  have hN {n} (hn : n∈A) : normI (prin n)≤x := by
    obtain ⟨hr',hW,hs',hH⟩:=hA n hn
    exact (norm_prin tr nm hr'.le hs'.le) ▸ mul_le_mul hW hH hs'.le hw.le
  have hsub : E⊆ S.biUnion (powers A) := by
    intro n hn
    obtain ⟨ha,he⟩:=Finset.mem_filter.mp hn
    obtain ⟨hnp,p,k,hpp,he⟩:=higher_power_remainder (h0 ha) he
    have hle:=hN ha
    rw [he,normI_pow] at hle
    have hh' : normI p ^2 ≤ normI p^(k+2) := pow_le_pow_right₀ (normI_ge_one hpp.ne_zero) (by omega)
    have hmax : normI p≤Real.sqrt x := (Real.le_sqrt_of_sq_le (hh'.trans hle))
    have hmem : p∈S := Finset.mem_filter.mpr ⟨(mem_bounded (Real.sqrt_nonneg _)).mpr ⟨hpp.ne_zero,hmax⟩,hpp⟩
    exact Finset.mem_biUnion.mpr ⟨p,hmem,Finset.mem_filter.mpr ⟨ha,k+1,he⟩⟩
  have hnum (p) (hm : p∈S) : (powers A p).card≤K*K :=
    fixed_prime_box_count tr nm hh K hK (powers A p) p (hp hm) (by
      intro n hn; obtain ⟨ha,he⟩:= Finset.mem_filter.mp hn; exact ⟨he,hA n ha⟩)
  have hE : E.card ≤ S.card*(K*K) := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul S (powers A) _ hnum)
  have hs': (S.card:ℝ)≤3*Real.sqrt x+1 :=
    card_real tr nm hr (Real.sqrt_pos.mpr (mul_pos hw hh)) S (fun p hp=>
      (mem_bounded (Real.sqrt_nonneg _)).mp (Finset.mem_filter.mp hp).1)
  have hEr : (E.card:ℝ) ≤ (3*Real.sqrt x+1)*(K:ℝ)^2 := by
    have hEr' : (E.card:ℝ)≤(S.card:ℝ)*((K:ℝ)*(K:ℝ)) := by exact_mod_cast hE
    rw [←pow_two] at hEr'; exact hEr'.trans (mul_le_mul_of_nonneg_right hs' (sq_nonneg _))
  have hsum : ∑ n∈A,D n=∑ n∈E,D n := (Finset.sum_subset (Finset.filter_subset _ _) (by
    intro n ha hno
    have he : lambdaI (prin n)=primeWeight n := by simpa [E,ha] using hno
    simp [D,he])).symm
  have hval (n) (hn : n∈E) : ‖D n‖≤Real.log x := by
    obtain ⟨ha,he⟩:=Finset.mem_filter.mp hn
    have hnp:=(higher_power_remainder (h0 ha) he).1
    simp only [D,primeWeight,ite_eq_right hnp,Complex.ofReal_zero,zero_mul,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc n ha)).trans ((abs_lambdaI_le_log (prin_ne (h0 ha))).trans
      (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (prin_ne (h0 ha)))) (hN ha)))
  rw [←Finset.sum_sub_distrib]
  change ‖∑ n∈A,D n‖≤_
  rw [hsum]
  calc
    _ ≤ ∑ n∈E,‖D n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈E,Real.log x := Finset.sum_le_sum hval
    _ = (E.card:ℝ)*Real.log x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hEr (Real.log_nonneg hx)
end RootTwoDot.HinzHigherPrimePowers

end

section
namespace RootTwoDot.HinzHighPrimeMean
open HinzHighConductor HinzVaughan HinzDivisorMoment HinzHigherPrimePowers HinzScalarPrimeInputs GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

theorem mean_bounded {d : GI} (hd : d≠0) (J : Finset (MulChar (GMod d) ℂ)) (f : MulChar (GMod d) ℂ→ℝ)
    {C : ℝ} (h0 : 0≤C) (h : ∀ χ∈J,f χ≤C) :
    (∑ χ∈J,f χ)/(Nat.card (GMod d)ˣ:ℝ)≤C := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  have hcard : J.card≤Nat.card (GMod d)ˣ := by
    rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
    exact Finset.card_le_univ J
  have hp : 0<(Nat.card (GMod d)ˣ:ℝ) := by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ _χ∈J,C := Finset.sum_le_sum h
    _ = (J.card:ℝ)*C := by simp
    _ ≤ _ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h0

theorem count_moduli {r s T : ℝ} (tr : r+s=2) (nm : r*s= -1) (hr : 1<r) (hT : 0<T)
    (D : Finset GI) (hd : ∀ d∈D,d≠0 ∧ normI (prin d)≤T) (hi : (D:Set GI).InjOn prin) :
    (D.card:ℝ)≤3*T+1 := by
  have hh:=card_real tr nm hr hT (D.image prin) (by
    intro I hI; obtain ⟨d,hd',rfl⟩:=Finset.mem_image.mp hI; exact ⟨prin_ne (hd d hd').1,(hd d hd').2⟩)
  rwa [Finset.card_image_of_injOn hi] at hh

noncomputable def c₀ : ℝ := (3+1/Real.log 2)^2

theorem error_budget {x Q : ℝ} (hx : 1≤x) (hQ : 1≤Q) (K A : ℕ)
    (hK : (K:ℝ)+1 ≤ (3+1/Real.log 2)*(1+Real.log x))
    (hQ' : Q≤Real.sqrt x/(1+Real.log x)^(A+3)) :
    (3*Q+1)*((3*Real.sqrt x+1)*(K:ℝ)^2*Real.log x) ≤ 16*c₀*x/(1+Real.log x)^A := by
  let L:=1+Real.log x
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hl0:=zero_lt_one.trans_le hl
  have hs : 1≤Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hs0:=Real.sqrt_nonneg x
  have hk': (K:ℝ)^2≤c₀*L^2 := by
    rw [c₀,←mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (K:ℝ)≤(3+1/Real.log 2)*L) 2
  have he : (3*Real.sqrt x+1)*(K:ℝ)^2*Real.log x ≤ 4*Real.sqrt x*(c₀*L^2)*L :=
    mul_le_mul (mul_le_mul (by linarith) hk' (sq_nonneg _) (by positivity)) (by dsimp [L]; linarith)
      (Real.log_nonneg hx) (by have h:=sq_nonneg (3+1/Real.log 2); dsimp [c₀]; positivity)
  calc
    _ ≤ (4*Q)*(4*Real.sqrt x*(c₀*L^2)*L) := mul_le_mul (by linarith) he (by
      have h:=Real.log_nonneg hx; positivity) (by linarith)
    _ ≤ (4*(Real.sqrt x/L^(A+3)))*(4*Real.sqrt x*(c₀*L^2)*L) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ' (by norm_num))
      dsimp [c₀]; positivity
    _ = _ := by
      change _ = 16*c₀*x/L^A
      rw [pow_add]; field_simp [hl0.ne']; rw [Real.sq_sqrt (zero_le_one.trans hx)]; ring

noncomputable def pmax {r s W H : ℝ} (tr : r+s=2) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    {d : GI} (χ : MulChar (GMod d) ℂ) := ⨆ z : ℝ×ℝ, ‖primeSum tr nm hw hh (prin d) χ z‖



theorem high_prime_mean {r s W H Q : ℝ} (tr : r+s=2) (nm : r*s= -1) (hr : 1<r)
    (hw : 0<W) (hh : 0<H) (hx : 1≤W*H) (hL : 2≤1+Real.log (W*H)) (hQ : 1≤Q) (A : ℕ)
    (hQ' : Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+37)) (D : Finset GI)
    (hd : ∀ d∈D,d≠0 ∧ 2*(1+Real.log (W*H))^(A+7)≤normI (prin d) ∧ normI (prin d)≤Q)
    (hi : (D:Set GI).InjOn prin) (J : ∀ d : GI,Finset (MulChar (GMod d) ℂ))
    (hJ : ∀ d∈D,∀ χ∈J d,GoldenGauss.PrimitiveOnCongruenceKernels χ) :
    (∑ d∈D,(∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ)) ≤
      (highConstant A+16*c₀)*(W*H)/(1+Real.log (W*H))^A := by
  let x:=W*H
  let L:=1+Real.log x
  let lm (d : GI) (χ : MulChar (GMod d) ℂ) := ⨆ z : ℝ×ℝ,‖boxΛ tr nm hw hh χ z‖
  obtain ⟨K,hK,hK'⟩:=choose_dyadic_depth x hx
  let E:=(3*Real.sqrt x+1)*(K:ℝ)^2*Real.log x
  have hE : 0≤E := by dsimp [E]; have h:=Real.log_nonneg hx; positivity
  have hpt (d) (hm : d∈D) (χ : MulChar (GMod d) ℂ) : pmax tr nm hw hh χ ≤ lm d χ+E := by
    apply ciSup_le; intro z
    let S:=cutoffPoints tr nm 0 0 hw hh z.1 z.2
    have hc:=remove_higher_powers tr nm hr hw hh hx K hK S (by
      intro n hn; have ht:=(mem_cellPoints tr nm hw hh n).mp (Finset.mem_filter.mp hn).1
      simpa only [inCell,zero_add] using ht) (fun n=>χ (GoldenMultiplicativeSieve.reduce d n))
      (fun n _=>GoldenMultiplicativeSieve.norm_reduced_char_le_one (hd d hm).1 χ n)
    change ‖boxΛ tr nm hw hh χ z-primeSum tr nm hw hh (prin d) χ z‖≤E at hc
    have hm' := le_ciSup (f:=fun z : ℝ×ℝ=>‖boxΛ tr nm hw hh χ z‖) (finite_boxΛ tr nm hw hh χ).bddAbove z
    calc
      _ = ‖boxΛ tr nm hw hh χ z-(boxΛ tr nm hw hh χ z-primeSum tr nm hw hh (prin d) χ z)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hm' hc)
  have hmean (d) (hm : d∈D) : (∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ) ≤
      (∑ χ∈J d,lm d χ)/(Nat.card (GMod d)ˣ:ℝ)+E := by
    have hNo := mean_bounded (hd d hm).1 (J d) (fun _=>E) hE (fun _ _=>le_refl _)
    calc
      _ ≤ (∑ χ∈J d,(lm d χ+E))/(Nat.card (GMod d)ˣ:ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun χ _=>hpt d hm χ)) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [Finset.sum_add_distrib,add_div]; exact add_le_add le_rfl hNo
  have hc:=count_moduli tr nm hr (zero_lt_one.trans_le hQ) D (fun d hm=>⟨(hd d hm).1,(hd d hm).2.2⟩) hi
  have hHl : 1≤L := by linarith
  have hql := hQ'.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos (zero_lt_one.trans_le hHl) _)
    (pow_le_pow_right₀ hHl (by omega : A+3≤5*A+37)))
  have heB := (mul_le_mul_of_nonneg_right hc hE).trans (error_budget hx hQ K A hK' hql)
  have hhigh:=high_conductor_lambda tr nm hr hw hh hx hL hQ A hQ' D hd hi J hJ
  calc
    _ ≤ ∑ d∈D,((∑ χ∈J d,lm d χ)/(Nat.card (GMod d)ˣ:ℝ)+E) := Finset.sum_le_sum hmean
    _ ≤ highConstant A*x/L^A+16*c₀*x/L^A := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]; exact add_le_add hhigh heB
    _ = _ := by dsimp [x,L]; ring
end RootTwoDot.HinzHighPrimeMean

end

section
namespace RootTwoDot.HinzAPOrthogonality
open scoped Classical BigOperators
variable {R : Type*} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]


private lemma enoughRoots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

private theorem sum_character_values (x : R) :
    ∑ χ : MulChar R ℂ, χ x = if x = 1 then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  classical
  have : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Rˣ) := enoughRoots _
  by_cases hx : x=1
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hx
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ (fun _ => rfl)

theorem sum_character_cross {a : R} (ha : IsUnit a) (b : R) :
    ∑ χ : MulChar R ℂ, χ⁻¹ a * χ b =
      if a=b then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  classical
  rcases ha with ⟨u,rfl⟩
  have hr (χ : MulChar R ℂ) : χ⁻¹ (u:R) * χ b = χ (((u⁻¹ : Rˣ):R)*b) := by
    rw [map_mul]
    congr 1
    have h₁ : χ (u:R) * χ ((u⁻¹ : Rˣ):R) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h₂ : χ (u:R) * χ⁻¹ (u:R) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact mul_left_cancel₀ ((MulChar.apply_ne_zero_iff).mpr u.isUnit) (h₂.trans h₁.symm)
  simp_rw [hr,sum_character_values]
  have hiff : (((u⁻¹ : Rˣ):R)*b=1) ↔ (u:R)=b := by
    constructor
    · intro h
      have h' := congrArg (fun t : R => (u:R)*t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at h'
      exact h'.symm
    · rintro rfl
      rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  simp [hiff]


theorem ap_inversion {α : Type*} (S : Finset α) (a : Rˣ) (f : α→R) (w : α→ℂ) :
    (Fintype.card Rˣ:ℂ) * (∑ n∈S with f n=(a:R),w n) =
      ∑ χ : MulChar R ℂ,χ⁻¹ (a:R)*(∑ n∈S,w n*χ (f n)) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    _ = w n*(if (a:R)=f n then (Fintype.card (MulChar R ℂ):ℂ) else 0) := by
      rw [GoldenModulus.card_mulchar_eq_card_units]; by_cases h : f n=(a:R)
      · simp [h,mul_comm]
      · simp [h,Ne.symm h]
    _ = _ := by rw [←sum_character_cross a.isUnit (f n),Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ _; ring

theorem ap_centered {α : Type*} (S : Finset α) (a : Rˣ) (f : α→R) (w : α→ℂ) (M : ℂ) :
    ‖(∑ n∈S with f n=(a:R),w n)-M/(Fintype.card Rˣ:ℂ)‖ ≤
      (‖(∑ n∈S,w n*(1:MulChar R ℂ) (f n))-M‖ +
        ∑ χ∈(Finset.univ.erase (1:MulChar R ℂ)),‖∑ n∈S,w n*χ (f n)‖)/(Fintype.card Rˣ:ℝ) := by
  classical
  let T (χ : MulChar R ℂ):=∑ n∈S,w n*χ (f n)
  let V:=(∑ n∈S with f n=(a:R),w n)
  let D:=(Fintype.card Rˣ:ℝ)
  have hd : 0<D := by dsimp [D]; exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Rˣ))
  have hd' : (D:ℂ)≠0 := by exact_mod_cast hd.ne'
  have H:=ap_inversion S a f w
  change (D:ℂ)*V=∑ χ : MulChar R ℂ,χ⁻¹ (a:R)*T χ at H
  let U:=Finset.univ.erase (1:MulChar R ℂ)
  have he : (D:ℂ)*V=T 1+∑ χ∈U,χ⁻¹ (a:R)*T χ := by
    rw [H,←Finset.sum_erase_add _ _ (Finset.mem_univ (1:MulChar R ℂ))]
    simp only [inv_one,MulChar.one_apply a.isUnit,one_mul]; rw [add_comm]
  have he' : V-M/(D:ℂ)=((T 1-M)+(∑ χ∈U,χ⁻¹ (a:R)*T χ))/(D:ℂ) := by
    apply (eq_div_iff hd').mpr; rw [sub_mul,div_mul_cancel₀ _ hd',mul_comm V,he]; ring
  change ‖V-M/(D:ℂ)‖ ≤ (‖T 1-M‖+∑ χ∈U,‖T χ‖)/D
  rw [he',norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro χ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (HinzImprimitiveError.norm_char_le_one (χ⁻¹) _)
end RootTwoDot.HinzAPOrthogonality

end
