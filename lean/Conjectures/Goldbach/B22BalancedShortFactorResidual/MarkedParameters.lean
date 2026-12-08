import Conjectures.Goldbach.B22BalancedShortFactorResidual.MarkedForward

section

open Finset
open scoped Classical

namespace B22BalancedMarkedBackward

noncomputable section

open B22BalancedMarkChoices B22BalancedMarkReading B22BalancedActiveSelection
open B22BalancedMarkSelectionReading B22BalancedMarkedLeftExpansion B22BalancedMarkedLeftRecords
open B22BalancedMarkedRightExpansion B22BalancedMarkedRecordInverse B22BalancedMarkedCoefficients
open B22BalancedMarkedRecordPool B22BalancedMarkedRanges B22BalancedMarkedOriginalRecords
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem reconstruct_prime_productRow {n a p : ℕ}
    (hshort : a∈Ioc (shortLower n) (shortUpper n))
    (hp : p.Prime) (hCut : cutoff n< p) (hTarget : a*p≤ n) :
    (⟨a,p⟩ : ProductRow)∈primeProducts n := by
  have ha : 0< a := (Nat.zero_le _).trans_lt (mem_Ioc.mp hshort).1
  exact mem_filter.mpr ⟨mem_sigma.mpr ⟨hshort, mem_Ioc.mpr
    ⟨hCut,(Nat.le_div_iff_mul_le ha).mpr (by simpa only [mul_comm] using hTarget)⟩⟩,hp⟩

set_option maxHeartbeats 1900000 in
theorem decodeLeft_surjective_on_good {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (u : ℕ) (l : LeftFactors) (hU : 0< u)
    (hAct : containsMarkProduct ε n J.active u) (hPool : l∈markedLeftPool J)
    (hShort : leftShortProduct u l∈Ioc (shortLower n) (shortUpper n))
    (hTarget : u*leftKey l≤ n) (hsq : noLargePrimeSquare ε n (leftShortProduct u l)) :
    ∃ x ∈ originalLeftRecords J, decodeOriginalLeft J x=(u,l) := by
  obtain ⟨hs,_,hp,hCut,hI,hD,hh,hRead⟩ := mem_filter.mp hPool
  obtain ⟨ha₀,_,hP₀,hH⟩ := (boundedLeftFactors_iff n l).mp hs
  have ha₀' := (mem_Ioc.mp ha₀).1
  let a := leftShortProduct u l
  let p : ProductRow := ⟨a,l.longPrime⟩
  have hpOrig : p∈primeProducts n := reconstruct_prime_productRow hShort hp hCut
    (by simpa only [a,leftShortProduct,leftKey,mul_assoc] using hTarget)
  have hK := J.active_valid.1
  obtain ⟨f,hA,hP⟩ := reconstruct_mark_choice ha₀' hK hD hAct hI
  obtain ⟨z,hz,hProd⟩ := hAct
  have hzN (j : ℕ) (hj : j∈J.active) : ¬z j∣l.shortRemainder := by
    intro h
    have hU' : z j∣u := hProd.symm ▸ Finset.dvd_prod_of_mem z hj
    have hd : z j^2∣a := by
      rw [pow_two]
      exact mul_dvd_mul hU' h
    have hE : Real.exp ((Real.log (n:ℝ))^(ε/8))<(z j:ℝ) := by
      have h := Real.exp_le_exp.mpr (le_mul_of_one_le_left
        (Real.rpow_nonneg (Real.log_natCast_nonneg n) (ε/8)) (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := j)))
      exact h.trans_lt (hz j hj).2.2.1
    exact hsq _ (hz j hj).1 hE hd
  have hIndex : J.active⊆ range (markIndexCount (Real.log (n:ℝ)) ε) := hK.trans J.in_intervals
  have hRead' : shortMarkIndices ε n a=shortMarkIndices ε n l.shortRemainder ∪ J.active := by
    unfold a leftShortProduct
    rw [hProd]
    exact markIndex_reads_on_remainder ha₀' J.active hIndex z hz hzN
  have hChosen : chosenMarkGroup (shortMarkIndices ε n a) k=J.selected := hRead'.symm ▸ hRead
  have hMark : ¬shortUnmarked ε k n a := by
    intro h
    apply h
    have hEmpty : chosenMarkGroup (shortMarkIndices ε n a) k=∅ := by
      unfold chosenMarkGroup
      rw [dite_eq_right (by simpa only [admissibleMarkGroup,shortUnmarked] using h)]
    have hJ0 : J.selected=∅ := hChosen.symm.trans hEmpty
    have hk0 : k=0 := by
      have h := J.set_size
      rw [hJ0,card_empty] at h
      omega
    refine ⟨∅,empty_subset _,?_,by simp⟩
    simp [hk0]
  have hTotal : markIndexProduct f J.selected=u*l.inactiveProduct := by
    calc
      _ = markIndexProduct f (J.selected \ J.active)*markIndexProduct f J.active :=
        (prod_sdiff (f := markAt f) hK).symm
      _ = _ := by rw [hP,hA,mul_comm]
  have hPosP := (mem_Ioc.mp hP₀).1
  have hDivPos : 0< l.shortRemainder/l.inactiveProduct :=
    Nat.div_pos (Nat.le_of_dvd ha₀' hD) hPosP
  have hQ : a/markIndexProduct f J.selected=l.shortRemainder/l.inactiveProduct := by
    rw [hTotal,← Nat.div_div_eq_div_mul]
    have he : a/u=l.shortRemainder := by
      dsimp only [a,leftShortProduct]
      exact Nat.mul_div_cancel_left _ hU
    rw [he]
  let x : OriginalLeftRecord ε n J.selected := ⟨p,f,l.cutoffDivisor⟩
  refine ⟨x, mem_sigma.mpr ⟨mem_filter.mpr ⟨hpOrig,hMark,hChosen⟩,
    mem_sigma.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
  · change l.cutoffDivisor∈(a/markIndexProduct f J.selected).divisors
    rw [hQ]
    exact Nat.mem_divisors.mpr ⟨hh,hDivPos.ne'⟩
  · change (markIndexProduct f J.active,
        (⟨a/markIndexProduct f J.active,l.longPrime,markIndexProduct f (J.selected \ J.active),l.cutoffDivisor⟩:LeftFactors))=(u,l)
    rw [hA,hP]
    have he : a/u=l.shortRemainder := Nat.mul_div_cancel_left _ hU
    rw [he]

theorem decodeRight_surjective {ε : ℝ} {k n : ℕ} {side : Bool}
    (m : ℕ) (r : RightFactors) (hm : 0< m)
    (hR : roughPart ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊ m)
    (hPool : r∈markedRightPool ε k n side)
    (hShort : rightShortProduct m r∈Ioc (shortLower n) (shortUpper n))
    (hTarget : m*rightKey r≤ n)
    (hCut : cutoff n< rightComplementDivisor m r) :
    ∃ x ∈ originalRightRecords n, decodeOriginalRight x=(m,r) := by
  obtain ⟨hBound,_,hp,hpCut,hSmooth,_⟩ := mem_filter.mp hPool
  obtain ⟨hs,hb₀,_⟩ := (boundedRightFactors_iff n r).mp hBound
  let b := rightShortProduct m r
  let p : ProductRow := ⟨b,r.longPrime⟩
  have heB : b=r.smoothDivisor*m*r.complementaryRemainder := by dsimp only [b,rightShortProduct]; ring
  have hb : 0< b := (Nat.zero_le _).trans_lt (mem_Ioc.mp hShort).1
  have hpOrig : p∈primeProducts n := reconstruct_prime_productRow hShort hp hpCut
    (by
      have he : b*r.longPrime=m*rightKey r := by dsimp only [b,rightShortProduct,rightKey]; ring
      exact he.symm ▸ hTarget)
  have hd : r.smoothDivisor*m∣b := ⟨r.complementaryRemainder,heB⟩
  let x : OriginalRightRecord := ⟨p,(r.smoothDivisor,m)⟩
  refine ⟨x, mem_sigma.mpr ⟨hpOrig, mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hSmooth,hR,hd,hCut⟩⟩,?_⟩
  · exact Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,hb.ne'⟩
  · exact Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hb.ne'⟩
  · have hProd : 0< r.smoothDivisor*m := Nat.mul_pos (mem_Ioc.mp hs).1 hm
    have hQ : b/(r.smoothDivisor*m)=r.complementaryRemainder := by
      rw [heB,Nat.mul_div_cancel_left _ hProd]
    change (m,(⟨r.smoothDivisor,b/(r.smoothDivisor*m),r.longPrime⟩:RightFactors))=(m,r)
    rw [hQ]

end
end B22BalancedMarkedBackward

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedReindex

noncomputable section

open B22BalancedMarkedLeftExpansion B22BalancedMarkedLeftRecords B22BalancedMarkedRightExpansion
open B22BalancedMarkedRecordInverse B22BalancedMarkedCoefficients B22BalancedMarkedRecordPool
open B22BalancedMarkedRanges B22BalancedMarkedOriginalRecords B22BalancedMarkedForward B22BalancedMarkedBackward
open B22BalancedMarkReading
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def originalRecordCondition {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (x : OriginalLeftRecord ε n J.selected) (y : OriginalRightRecord) : Prop :=
  physical x.1+physical y.1=n ∧
  x.1.1∈markedShortWindow n i.1 ∧ y.1.1∈markedShortWindow n i.2 ∧ comparable n x.1.1 y.1.1 ∧
    markIndexProduct x.2.1 J.cutoffPart*x.2.2≤ cutoff n ∧ noLargePrimeSquare ε n x.1.1 ∧
      (side=true → shortUnmarked ε k n y.1.1)

def originalExpandedBin {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool) :=
  (originalLeftRecords J ×ˢ originalRightRecords n).filter
    (fun r => originalRecordCondition J i side r.1 r.2)

def activeRecordChoices {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) : Finset ℕ :=
  (Ioc 0 n).filter (containsMarkProduct ε n J.active)

def roughRecordChoices (n : ℕ) : Finset ℕ :=
  (Ioc 0 n).filter (roughPart ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊)

def rewrittenRecordCondition {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (l : ℕ × LeftFactors) (r : ℕ × RightFactors) : Prop :=
  l.1*leftKey l.2+r.1*rightKey r.2=n ∧ recordSharp J i l.1 r.1 l.2 r.2 ∧
    noLargePrimeSquare ε n (leftShortProduct l.1 l.2)

def separatedExpandedBin {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool) :=
  ((activeRecordChoices J ×ˢ markedLeftPool J) ×ˢ (roughRecordChoices n ×ˢ markedRightPool ε k n side)).filter
    (fun r => rewrittenRecordCondition J i r.1 r.2)

def decodeMarkedPair {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (r : OriginalLeftRecord ε n J.selected × OriginalRightRecord) :
    (ℕ × LeftFactors) × (ℕ × RightFactors) :=
  (decodeOriginalLeft J r.1,decodeOriginalRight r.2)

theorem decodeMarkedPair_maps {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (hL : 1≤ Real.log (n:ℝ)) (hε : 0< ε) (hε' : ε<1)
    {z : OriginalLeftRecord ε n J.selected × OriginalRightRecord}
    (hz : z∈originalExpandedBin J i side) : decodeMarkedPair J z∈separatedExpandedBin J i side := by
  obtain ⟨⟨hx,hy⟩,hN,ha,hb,hRat,hCut,hSq,hOpp⟩ := (mem_filter.mp hz).imp_left mem_product.mp
  obtain ⟨hu,hAct,hl⟩ := decodeLeft_mem_pool J hx hSq
  obtain ⟨hm,hR,hr⟩ := decodeRight_mem_pool side hL hε hε' hy hOpp
  obtain ⟨hx₁,_,hx₂⟩ := decodeLeft_reconstructs_original J z.1
  obtain ⟨hy₁,_,hy₂⟩ := decodeRight_reconstructs_original n hy
  have hCut' := (decodeLeft_preserves_original_cutoff_and_weight J z.1 hx hSq).1
  have hCutR := (rightComplementFactors_description (mem_sigma.mp hy).2).2.2.2.2.2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hu,hAct⟩,hl⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨hm,hR⟩,hr⟩⟩,?_⟩
  unfold rewrittenRecordCondition
  dsimp only [decodeMarkedPair]
  unfold recordSharp
  rw [hx₁,hy₁,hx₂,hy₂,hCut']
  exact ⟨hN,⟨ha,hb,hRat,hCut,hCutR⟩,hSq⟩

theorem decodeMarkedPair_injective_on {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (i : ℕ × ℕ) (side : Bool) :
    Set.InjOn (decodeMarkedPair J) (originalExpandedBin J i side) := by
  intro z hz y hy he
  exact Prod.ext (decodeLeft_injective J (congrArg Prod.fst he))
    (decodeRight_injective_on n (mem_product.mp (mem_filter.mp hz).1).2
      (mem_product.mp (mem_filter.mp hy).1).2 (congrArg Prod.snd he))

set_option maxHeartbeats 2400000 in
theorem decodeMarkedPair_surjective {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (hL : 1≤ Real.log (n:ℝ)) (hε : 0< ε) (hε' : ε<1)
    {z : (ℕ × LeftFactors) × (ℕ × RightFactors)}
    (hz : z∈separatedExpandedBin J i side) :
    ∃ x ∈ originalExpandedBin J i side, decodeMarkedPair J x=z := by
  rcases z with ⟨⟨u,l⟩,⟨m,r⟩⟩
  obtain ⟨⟨hLM,hRM⟩,hN,hSharp,hSq⟩ := (mem_filter.mp hz).imp_left mem_product.mp
  obtain ⟨hu,hAct⟩ := mem_filter.mp (mem_product.mp hLM).1
  obtain ⟨hm,hR⟩ := mem_filter.mp (mem_product.mp hRM).1
  have hl := (mem_product.mp hLM).2
  have hr := (mem_product.mp hRM).2
  obtain ⟨ha,hb,hRatio,hCut,hCutR⟩ := hSharp
  have ha₀ : 0< leftShortProduct u l := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
  have hb₀ : 0< rightShortProduct m r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hb).1
  have ha' := ((markedShortWindow_iff ha₀).mp ha).1
  have hb' := ((markedShortWindow_iff hb₀).mp hb).1
  have hN' : u*leftKey l+m*rightKey r=n := hN
  obtain ⟨x,hx,hxEq⟩ := decodeLeft_surjective_on_good J u l (mem_Ioc.mp hu).1 hAct hl ha'
    (by omega) hSq
  obtain ⟨y,hy,hyEq⟩ := decodeRight_surjective m r (mem_Ioc.mp hm).1 hR hr hb'
    (by omega) hCutR
  have hPair : decodeMarkedPair J (x,y)=((u,l),(m,r)) := Prod.ext hxEq hyEq
  refine ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩,hPair⟩
  obtain ⟨hx₁,_,hx₂⟩ := decodeLeft_reconstructs_original J x
  obtain ⟨hy₁,_,hy₂⟩ := decodeRight_reconstructs_original n hy
  rw [hxEq] at hx₁ hx₂
  rw [hyEq] at hy₁ hy₂
  have hOpp (h : side=true) : shortUnmarked ε k n y.1.1 := by
    have hRead := (mem_filter.mp hr).2.2.2.2.2 h
    have hR' (p : ℕ) (hp : p.Prime) (hpD : p∣m) :
        Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))<(p:ℝ) := by
      have hp₀ := hR p (Nat.mem_primeFactors.mpr ⟨hp,hpD,(mem_Ioc.mp hm).1.ne'⟩)
      exact (Nat.floor_lt (Real.exp_nonneg _)).mp hp₀
    change rightShortProduct m r=y.1.1 at hy₁
    rw [← hy₁]
    exact (opposite_unmarked_reads_on_remainder hL hε hε' hR').mpr hRead
  have hsq : noLargePrimeSquare ε n x.1.1 := by
    change leftShortProduct u l=x.1.1 at hx₁
    exact hx₁ ▸ hSq
  have hCutEq := (decodeLeft_preserves_original_cutoff_and_weight J x hx hsq).1
  rw [hxEq] at hCutEq
  exact ⟨by simpa only [hx₂,hy₂] using hN',hx₁ ▸ ha,hy₁ ▸ hb,hx₁ ▸ hy₁ ▸ hRatio,hCutEq ▸ hCut,hsq,hOpp⟩

theorem original_expanded_sum_eq_separated {ε : ℝ} {k n : ℕ}
    (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (hL : 1≤ Real.log (n:ℝ)) (hε : 0< ε) (hε' : ε<1) :
    (∑ z ∈ originalExpandedBin J i side, originalLeftRecordWeight J z.1 * originalRightRecordWeight z.2) =
    ∑ z ∈ separatedExpandedBin J i side,
      markedLeftCoefficient J z.1.2 * ((ArithmeticFunction.moebius z.2.1:ℂ)*markedRightCoefficient z.2.2) := by
  apply sum_nbij (decodeMarkedPair J)
  · exact fun _ hz => decodeMarkedPair_maps J i side hL hε hε' hz
  · exact decodeMarkedPair_injective_on J i side
  · exact fun _ hz => decodeMarkedPair_surjective J i side hL hε hε' hz
  · intro z hz
    let x := z.1
    let y := z.2
    have hx := (mem_product.mp (mem_filter.mp hz).1).1
    have hSq := (mem_filter.mp hz).2.2.2.2.2.2.1
    have he := (decodeLeft_preserves_original_cutoff_and_weight J x hx hSq).2
    dsimp only [x] at he
    simp only [decodeMarkedPair,← decodeRight_preserves_weight,he]

end
end B22BalancedMarkedReindex

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedFrozenRecords

noncomputable section

open B22BalancedMarkedCoefficients B22BalancedMarkedRecordPool B22BalancedMarkedLeftRecords
open B22BalancedMarkedCutoffGuards B22BalancedMarkedFreeze B22BalancedMarkedGrid B22BalancedMarkedRanges
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

structure MarkGridLabel where
  mCell : ℕ
  vCell : ℕ
  qCell : ℕ
  leftCell : ℕ
  cutMarkCell : ℕ
  cutDivCell : ℕ
  smoothCell : ℕ
  rightCell : ℕ

def recordGridLabel {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (η : ℝ)
    (m : ℕ) (l : LeftFactors) (r : RightFactors) : MarkGridLabel :=
  ⟨logCell η m, logCell η (rightKey r), logCell η (leftKey l), logCell η l.shortRemainder,
    logCell η (inactiveCutoffProduct ε n l.inactiveProduct (J.cutoffPart \ J.active)),
    logCell η l.cutoffDivisor, logCell η r.smoothDivisor, logCell η r.complementaryRemainder⟩

def gridRepresentative (η : ℝ) (i : ℕ) : ℝ := (i:ℝ)*η

def frozenRecordReadings {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (η : ℝ)
    (p : MarkGridLabel) : MarkedReadings :=
  let M := logCellEndpoint η p.mCell
  let V := logCellEndpoint η p.vCell
  let A := Real.log ((n:ℝ)-(M:ℝ)*(V:ℝ))-gridRepresentative η p.qCell
  ⟨gridRepresentative η p.leftCell+A,
    gridRepresentative η p.smoothCell+gridRepresentative η p.rightCell+gridRepresentative η p.mCell,
    (if J.active⊆ J.cutoffPart then A else 0)+gridRepresentative η p.cutMarkCell+gridRepresentative η p.cutDivCell,
    gridRepresentative η p.smoothCell+gridRepresentative η p.mCell⟩

private theorem inactiveCutoffProduct_pos (ε : ℝ) (n P : ℕ) (I : Finset ℕ) :
    0< inactiveCutoffProduct ε n P I :=
  prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

/-- Freezing by the eight recorded coordinates retains the sharp left and
right conditions off the original threshold strips. The active product
uses only the determinant and the three physical cells. -/
theorem frozen_record_guard {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (u m : ℕ) (l : LeftFactors) (r : RightFactors) {η δ σ E : ℝ}
    (hn : 0< n) (hη : 0< η) (hδ : 0< δ) (hσ : 0≤ σ) (hE : 5*η+6*σ/δ≤ E)
    (hu : 0< u) (hm : 0< m) (hq : 0< leftKey l) (hv : 0< rightKey r)
    (hl : 0< l.shortRemainder) (hd : 0< l.cutoffDivisor)
    (hs : 0< r.smoothDivisor) (hr : 0< r.complementaryRemainder)
    (hl₀ : 0< markShortLo n i.1) (hl₁ : 0< markShortHi n i.1)
    (hr₀ : 0< markShortLo n i.2) (hr₁ : 0< markShortHi n i.2) (hU : 0< cutoff n)
    (hEq : u*leftKey l+m*rightKey r=n)
    (hx₀ : δ*(n:ℝ)/2≤(n:ℝ)-(logCellEndpoint η (logCell η m):ℝ)*
      (logCellEndpoint η (logCell η (rightKey r)):ℝ))
    (hx : δ*(n:ℝ)/2≤(n:ℝ)-(m:ℝ)*(rightKey r:ℝ))
    (hMove : |(m:ℝ)*(rightKey r:ℝ)-(logCellEndpoint η (logCell η m):ℝ)*
      (logCellEndpoint η (logCell η (rightKey r)):ℝ)|≤3*σ*(n:ℝ)) :
    let p := recordGridLabel J η m l r
    let good := frozenMarkedComparisons (recordBoundaries n i) (frozenRecordReadings J η p) E
    (good → recordSharp J i u m l r) ∧
    (recordSharp J i u m l r → ¬good →
      markedThresholdStrip (recordBoundaries n i) (exactRecordReadings J u m l r) (2*E)) := by
  intro p good
  let A := Real.log ((n:ℝ)-(logCellEndpoint η p.mCell:ℝ)*(logCellEndpoint η p.vCell:ℝ))-
    gridRepresentative η p.qCell
  let P := inactiveCutoffProduct ε n l.inactiveProduct (J.cutoffPart \ J.active)
  let B := 6*σ/δ+η
  have hB : 0≤ B := by dsimp only [B]; positivity
  have hp : 0< P := inactiveCutoffProduct_pos _ _ _ _
  have hA : |Real.log (u:ℝ)-A|≤ B :=
    frozen_active_log hn hu hq hη hδ hEq _ _ hx₀ hx hMove
  let b : Bool := decide (J.active⊆ J.cutoffPart)
  have h := frozen_readings (a₀ := l.shortRemainder) (u := u) (dₛ := r.smoothDivisor)
    (b₀ := r.complementaryRemainder) (m := m) (h := l.cutoffDivisor) (P := P)
    hη hB hl hu hs hr hm hd hp hA b
  let R := exactRecordReadings J u m l r
  let F := frozenRecordReadings J η p
  have heL : |R.leftShort-F.leftShort|≤ η+B := by
    have h := h.1
    change |Real.log ((l.shortRemainder*u:ℕ):ℝ)-(frozenLog η l.shortRemainder+A)|≤ η+B at h
    change |Real.log ((u*l.shortRemainder:ℕ):ℝ)-(frozenLog η l.shortRemainder+A)|≤ η+B
    rwa [mul_comm u]
  have heR : |R.rightShort-F.rightShort|≤3*η := h.2.1
  have heRat : |(R.leftShort-R.rightShort)-(F.leftShort-F.rightShort)|≤4*η+B := by
    have h := h.2.2.1
    change |(Real.log ((l.shortRemainder*u:ℕ):ℝ)-R.rightShort)-(F.leftShort-F.rightShort)|≤4*η+B at h
    change |(Real.log ((u*l.shortRemainder:ℕ):ℝ)-R.rightShort)-(F.leftShort-F.rightShort)|≤4*η+B
    rwa [mul_comm u]
  have heD : |R.truncatedDivisor-F.truncatedDivisor|≤2*η+B := by
    have h := h.2.2.2.1
    simpa only [R,F,exactRecordReadings,frozenRecordReadings,leftTruncatedDivisor,p,recordGridLabel,
      A,P,gridRepresentative,frozenLog,b,decide_eq_true_eq] using h
  have heC : |R.oppositeDivisor-F.oppositeDivisor|≤2*η := h.2.2.2.2
  have hDpos : 0< leftTruncatedDivisor J u l := by
    unfold leftTruncatedDivisor
    have h' : 0<(if J.active⊆ J.cutoffPart then u else 1) := by split_ifs <;> positivity
    exact Nat.mul_pos (Nat.mul_pos h' hp) hd
  rw [recordSharp_log_iff J i u m l r hl₀ hl₁ hr₀ hr₁ hU (Nat.mul_pos hu hl)
    (Nat.mul_pos (Nat.mul_pos hs hr) hm) hDpos (Nat.mul_pos hs hm)]
  exact frozenMarkedComparisons_correct (recordBoundaries n i) R F E
    (heL.trans (by dsimp only [B]; linarith only [hη,hE]))
    (heR.trans (by dsimp only [B] at hB; linarith only [hη,hB,hE]))
    (heRat.trans (by dsimp only [B]; linarith only [hE]))
    (heD.trans (by dsimp only [B]; linarith only [hη,hE]))
    (heC.trans (by dsimp only [B] at hB; linarith only [hη,hB,hE]))

end
end B22BalancedMarkedFrozenRecords

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedExpandedPositionMass

noncomputable section

open B22BalancedMarkedCoefficients B22BalancedDivisorMoments
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def expandedLeftPhysical (r : ℕ × LeftFactors) : ℕ := r.1*leftKey r.2
def expandedRightPhysical (r : ℕ × RightFactors) : ℕ := r.1*rightKey r.2

/-- At a fixed physical position, left records have only four divisor
choices. The bound is independent of the number of marking intervals. -/
theorem left_expanded_fibre_le {s : Finset (ℕ × LeftFactors)} {x : ℕ} (hx : 0<x)
    (hs : ∀ r ∈ s, 0<r.1 ∧ 0<r.2.longPrime ∧ r.2.inactiveProduct∣r.2.shortRemainder ∧
      r.2.cutoffDivisor∣r.2.shortRemainder) :
    (s.filter (fun r => expandedLeftPhysical r=x)).card≤ x.divisors.card^4 := by
  let F := s.filter (fun r => expandedLeftPhysical r=x)
  let D := x.divisors
  have hcard : F.card≤(D ×ˢ (D ×ˢ (D ×ˢ D))).card := by
    apply card_le_card_of_injOn (fun r : ℕ × LeftFactors =>
      (r.1,r.2.longPrime,r.2.inactiveProduct,r.2.cutoffDivisor))
    · intro r hr
      obtain ⟨hr,hX⟩ := mem_filter.mp hr
      have hEq : r.1*(r.2.shortRemainder*r.2.longPrime)=x := hX
      have ha : r.2.shortRemainder∣x := hEq ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have hp : r.2.longPrime∣x := hEq ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      have hu : r.1∣x := hEq ▸ dvd_mul_right _ _
      obtain ⟨_,_,hF,hD⟩ := hs r hr
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hx.ne'⟩,mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hp,hx.ne'⟩,mem_product.mpr ⟨?_,?_⟩⟩⟩
      · exact Nat.mem_divisors.mpr ⟨hF.trans ha,hx.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨hD.trans ha,hx.ne'⟩
    · rintro ⟨u,r⟩ hr ⟨v,t⟩ ht he
      obtain ⟨hU,hP,hI,hD⟩ : u=v ∧ r.longPrime=t.longPrime ∧
          r.inactiveProduct=t.inactiveProduct ∧ r.cutoffDivisor=t.cutoffDivisor := by simpa only [Prod.mk.injEq] using he
      have hx₁ : u*(r.shortRemainder*r.longPrime)=x := (mem_filter.mp hr).2
      have hx₂ : v*(t.shortRemainder*t.longPrime)=x := (mem_filter.mp ht).2
      obtain ⟨hv,htp,_,_⟩ := hs (v,t) (mem_filter.mp ht).1
      rw [hU,hP] at hx₁
      have hA := Nat.eq_of_mul_eq_mul_right htp (Nat.eq_of_mul_eq_mul_left hv (hx₁.trans hx₂.symm))
      refine Prod.ext hU ?_
      cases r
      cases t
      simp_all
  exact hcard.trans_eq (by simp only [card_product,D]; ring)

theorem right_expanded_fibre_le {s : Finset (ℕ × RightFactors)} {x : ℕ} (hx : 0<x)
    (hs : ∀ r ∈ s, 0<r.1 ∧ 0<r.2.smoothDivisor ∧ 0<r.2.complementaryRemainder) :
    (s.filter (fun r => expandedRightPhysical r=x)).card≤ x.divisors.card^3 := by
  let F := s.filter (fun r => expandedRightPhysical r=x)
  let D := x.divisors
  have hcard : F.card≤(D ×ˢ (D ×ˢ D)).card := by
    apply card_le_card_of_injOn (fun r : ℕ × RightFactors =>
      (r.1,r.2.smoothDivisor,r.2.complementaryRemainder))
    · intro r hr
      have hEq : r.1*(r.2.smoothDivisor*r.2.complementaryRemainder*r.2.longPrime)=x := (mem_filter.mp hr).2
      have hd : r.2.smoothDivisor∣x := hEq ▸ dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      have hb : r.2.complementaryRemainder∣x := hEq ▸ dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      have hm : r.1∣x := hEq ▸ dvd_mul_right _ _
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hm,hx.ne'⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hx.ne'⟩,Nat.mem_divisors.mpr ⟨hb,hx.ne'⟩⟩⟩
    · rintro ⟨u,r⟩ hr ⟨v,t⟩ ht he
      obtain ⟨hU,hD,hB⟩ : u=v ∧ r.smoothDivisor=t.smoothDivisor ∧
          r.complementaryRemainder=t.complementaryRemainder := by simpa only [Prod.mk.injEq] using he
      have hx₁ : u*(r.smoothDivisor*r.complementaryRemainder*r.longPrime)=x := (mem_filter.mp hr).2
      have hx₂ : v*(t.smoothDivisor*t.complementaryRemainder*t.longPrime)=x := (mem_filter.mp ht).2
      obtain ⟨hv,htD,htB⟩ := hs (v,t) (mem_filter.mp ht).1
      rw [hU,hD,hB] at hx₁
      have hP := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos htD htB)
        (Nat.eq_of_mul_eq_mul_left hv (hx₁.trans hx₂.symm))
      refine Prod.ext hU ?_
      cases r
      cases t
      simp_all
  exact hcard.trans_eq (by simp only [card_product,D]; ring)

def largeCoefficientPositions (n : ℕ) (B : ℝ) : Finset ℕ :=
  (Ioo 0 n).filter (fun x => (logScale n)^B<(x.divisors.card:ℝ))

theorem largeCoefficientPositions_any_saving (J : ℝ) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ, 2≤ n →
      ((largeCoefficientPositions n B).card:ℝ)≤ C*(n:ℝ)*(logScale n)^(-J) := by
  obtain ⟨C,hC,K,hDiv⟩ := divisor_moment_bound 1
  let B := max (1:ℝ) ((K:ℝ)+J)
  refine ⟨B,zero_lt_one.trans_le (le_max_left _ _),C,hC,fun n hn => ?_⟩
  let L := logScale n
  let S := largeCoefficientPositions n B
  have hL : 0<L := zero_lt_one.trans_le (one_le_logScale n)
  have hc := hDiv n (by omega)
  simp only [pow_one] at hc
  have h : (S.card:ℝ)*L^B ≤ C*(n:ℝ)*L^K := by
    calc
      _ = ∑ x ∈ S, L^B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (x.divisors.card:ℝ) := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ ∑ x ∈ Ioc 0 n, (x.divisors.card:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (fun x hx => mem_Ioc.mpr
          ⟨(mem_Ioo.mp (mem_filter.mp hx).1).1,(mem_Ioo.mp (mem_filter.mp hx).1).2.le⟩)
          (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := hc
  have hB : (K:ℝ)+J≤ B := le_max_right _ _
  have he : (S.card:ℝ)≤ (C*(n:ℝ)*L^K)/L^B := (le_div_iff₀ (by positivity)).mpr h
  refine he.trans ?_
  rw [mul_div_assoc,← Real.rpow_natCast L K,← Real.rpow_sub hL]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_logScale n) (by linarith only [hB])) (by positivity)

end
end B22BalancedExpandedPositionMass

end

section

open Finset
open scoped Classical

namespace B22BalancedCertifiedRectangle

noncomputable section

open B22BalancedMarked B22BalancedMarkedGrouping B22BalancedMarkedBudget B22BalancedMarkedCoefficients
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

structure ChowlaBox (ε : ℝ) (k n : ℕ) where
  active : Finset ℕ
  Y : ℕ
  M : ℕ
  maxM : ℕ
  V : ℕ
  maxV : ℕ
  activeSize : active ∈ (range (markIndexCount (Real.log (n:ℝ)) ε)).powersetCard k
  activeSpacing : ∀ i ∈ active, ∀ j ∈ active, i< j → i+3≤ j
  minM : (n:ℝ)^(1/100 : ℝ)≤(M:ℝ)
  minV : (n:ℝ)^(1/100 : ℝ)≤(V:ℝ)
  M_lower : M≤ maxM
  M_upper : maxM≤2*M
  V_lower : V≤ maxV
  V_upper : maxV≤2*V
  product_lt : maxM*maxV< n
  Y_pos : 0< Y
  Y_lower : Real.exp ((Real.log (n:ℝ))^(ε/8))/4≤(Y:ℝ)
  Y_upper : (Y:ℝ)≤ Real.exp (2*(Real.log (n:ℝ))^(1/2-ε/8))
  product_ge : (n:ℝ)≤(Y:ℝ)*(M:ℝ)*(V:ℝ)

def separatedMarkedValue {ε : ℝ} {k n : ℕ} (W : ChowlaBox ε k n)
    (s : Finset LeftFactors) (t : Finset RightFactors) (w : LeftFactors → ℂ) (g : RightFactors → ℂ) : ℂ :=
  ∑ l ∈ s, ∑ u ∈ boxActive n W.Y ε W.active, ∑ m ∈ boxRough n W.M W.maxM,
    ∑ r ∈ t, if u*leftKey l+m*rightKey r=n then
      w l*((markBump ((u:ℝ)/W.Y)*(ArithmeticFunction.moebius m:ℝ):ℝ):ℂ)*g r
    else 0

set_option maxHeartbeats 2200000 in
/-- A rectangle with the actual two factor pools satisfies any fixed desired
logarithmic bound. The left and right weights retain their original signs. -/
theorem marked_rectangle_uniform {ε Cβ G : ℝ} (hε : 0< ε) (hε' : ε<1) (hβ : 0< Cβ) (hG : 0< G) :
    ∃ k : ℕ, 1≤ k ∧ ∃ D > (0:ℝ), ∃ N : ℕ,
      ∀ n ≥ N, Even n → ∀ (W : ChowlaBox ε k n)
      (s : Finset LeftFactors) (t : Finset RightFactors) (w : LeftFactors → ℂ) (g : RightFactors → ℂ),
      (∀ l ∈ s, leftKey l∈Icc 1 n ∧ leftKey l≤ n/W.Y) →
      (∀ r ∈ t, rightKey r∈Ioc W.V W.maxV) →
      (∀ l ∈ s, 0< l.longPrime ∧ l.inactiveProduct∣l.shortRemainder ∧ l.cutoffDivisor∣l.shortRemainder) →
      (∀ r ∈ t, 0< r.smoothDivisor ∧ 0< r.complementaryRemainder) →
      (∀ l ∈ s, ‖w l‖≤ Real.log (n:ℝ)) →
      (∀ r ∈ t, ‖g r‖≤ Real.log (n:ℝ)) →
      (∀ r ∈ t, Real.log (n:ℝ)*((rightKey r).divisors.card:ℝ)^2≤(Real.log (n:ℝ))^Cβ) →
      ‖separatedMarkedValue W s t w g‖ ≤ D*(n:ℝ)*(Real.log (n:ℝ))^(-G) := by
  obtain ⟨K,hK,J,hLeft⟩ := short_support_coefficient_l2
  let A := max 1 (J+2*G)
  have hA : 0< A := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨k,hk,C,hC,N,hN,hMain⟩ := marked_row_pairing_verified ε Cβ A hε hε' hβ hA
  refine ⟨k,hk,Real.sqrt (K*C),by positivity,N,?_⟩
  intro n hn hEven W s t w g hq hv hs ht hw hg hCap
  let L := Real.log (n:ℝ)
  let B := combinedCoefficient s leftKey w
  let γ := combinedCoefficient t rightKey g
  let F := markedRow n W.Y W.M W.maxM W.V W.maxV ε W.active γ
  have hn4 := hN.trans hn
  have hL : 1≤ L := by
    have hs := Real.log_le_log (show (0:ℝ)<4 by norm_num) (by exact_mod_cast hn4 : (4:ℝ)≤ n)
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hs
    dsimp only [L]
    linarith only [hs,Real.log_two_gt_d9]
  have hL₀ := zero_lt_one.trans_le hL
  have hBzero (q : ℕ) (_ : q∈Icc 1 n) (hq' : n/W.Y< q) : B q=0 := by
    dsimp only [B,combinedCoefficient]
    refine sum_eq_zero fun l hl => ?_
    obtain ⟨hl,he⟩ := mem_filter.mp hl
    exact ((not_lt_of_ge (he ▸ (hq l hl).2)) hq').elim
  have hB (q : ℕ) (hq' : q∈Icc 1 n) : ‖B q‖≤ L*(q.divisors.card:ℝ)^3 :=
    left_coefficient_bound hs w hL₀.le hw q (Nat.ne_of_gt (show 0<q from (mem_Icc.mp hq').1))
  have hB2 := hLeft n W.Y hn4 W.Y_pos B hBzero hB
  have hγ (v : ℕ) : ‖γ v‖≤ L^Cβ := by
    by_cases h : (t.filter (fun r => rightKey r=v)).Nonempty
    · obtain ⟨r,hr⟩ := h
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      have hv₀ : 0< v := (Nat.zero_le _).trans_lt (he ▸ (mem_Ioc.mp (hv r hr)).1)
      exact (right_coefficient_bound ht g hL₀.le hg v hv₀.ne').trans (he ▸ hCap r hr)
    · dsimp only [γ,combinedCoefficient]
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero]
      positivity
  have he : separatedMarkedValue W s t w g = ∑ q ∈ Icc 1 n, B q*F q := by
    have hGroup := marked_box_grouping n W.Y W.M W.maxM W.V W.maxV ε W.active W.product_lt
      s t leftKey rightKey w g (fun l hl => (hq l hl).1) hv
    change (∑ l ∈ s, ∑ u ∈ boxActive n W.Y ε W.active, ∑ m ∈ boxRough n W.M W.maxM,
      ∑ r ∈ t, if u*leftKey l+m*rightKey r=n then
        w l*((markBump ((u:ℝ)/W.Y):ℂ)*((ArithmeticFunction.moebius m:ℝ):ℂ))*g r
      else 0) = _ at hGroup
    simpa only [separatedMarkedValue,Complex.ofReal_mul,B,F,γ] using hGroup
  rw [he]
  have h := hMain n hn hEven W.active W.activeSize W.activeSpacing W.M W.V W.M W.maxM W.V W.maxV W.Y
    W.minM W.minV le_rfl W.M_lower W.M_upper le_rfl W.V_lower W.V_upper W.product_lt W.Y_pos
    W.Y_lower W.Y_upper W.product_ge γ hγ B K J hK.le hB2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤Real.sqrt (K*C)*(n:ℝ)*L^(-G))).mp
  refine h.trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hL₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hL
  have hAG : J+2*G≤ A := le_max_right _ _
  push_cast
  linarith only [hAG]

end
end B22BalancedCertifiedRectangle

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedRectangularCover

noncomputable section

open B22BalancedMarked B22BalancedMarkedGrouping B22BalancedMarkedCoefficients B22BalancedCertifiedRectangle
open B22BalancedMarkedReindex B22BalancedMarkedFrozenRecords B22BalancedMarkedGrid B22BalancedMarkedBulkCells
open B22BalancedMarkedRecordPool B22BalancedMarkedRanges B22BalancedMarkedRightExpansion B22BalancedMarkedRecordInverse
open B22BalancedMarkedLeftRecords B22BalancedMarkReading
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

abbrev PairRecord := (ℕ × LeftFactors) × (ℕ × RightFactors)

def rightPhysical (p : PairRecord) : ℕ := p.2.1*rightKey p.2.2
def leftPhysical (p : PairRecord) : ℕ := p.1.1*leftKey p.1.2

def bulkRecord (n : ℕ) (δ : ℝ) (p : PairRecord) : Prop :=
  δ*(n:ℝ)≤(rightPhysical p:ℝ) ∧ (rightPhysical p:ℝ)≤(1-δ)*(n:ℝ)

def allowedSmoothRecord (n : ℕ) (r : RightFactors) : Prop :=
  (r.smoothDivisor:ℝ)≤ Real.exp ((Real.log (n:ℝ))^(9/10 : ℝ))

def allowedCoefficientRecord (n : ℕ) (Cβ : ℝ) (r : RightFactors) : Prop :=
  Real.log (n:ℝ)*((rightKey r).divisors.card:ℝ)^2≤(Real.log (n:ℝ))^Cβ

def usableExpandedBin {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (δ Cβ : ℝ) : Finset PairRecord :=
  (separatedExpandedBin J i side).filter fun p =>
    bulkRecord n δ p ∧ allowedSmoothRecord n p.2.2 ∧ p.2.1.Coprime n ∧
      allowedCoefficientRecord n Cβ p.2.2

abbrev MarkRectangleLabel := ℕ × MarkGridLabel

def recordRectangleLabel {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (η : ℝ)
    (p : PairRecord) (j : ℕ) : MarkRectangleLabel :=
  (j,recordGridLabel J η p.2.1 p.1.2 p.2.2)

def usableRectangleLabels {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (η δ Cβ : ℝ) : Finset MarkRectangleLabel :=
  (((usableExpandedBin J i side δ Cβ) ×ˢ range (Nat.log 2 n+1)).filter
    (fun z => z.1.1.1∈Icc (2^z.2) (4*2^z.2))).image
    (fun z => recordRectangleLabel J η z.1 z.2)

def rectangleLowerM (η : ℝ) (p : MarkRectangleLabel) : ℕ := logCellEndpoint η p.2.mCell
def rectangleUpperM (η : ℝ) (p : MarkRectangleLabel) : ℕ := logCellEndpoint η (p.2.mCell+1)
def rectangleLowerV (η : ℝ) (p : MarkRectangleLabel) : ℕ := logCellEndpoint η p.2.vCell
def rectangleUpperV (η : ℝ) (p : MarkRectangleLabel) : ℕ := logCellEndpoint η (p.2.vCell+1)

def leftInGrid {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (η : ℝ) (p : MarkRectangleLabel) (l : LeftFactors) :
    Prop :=
  logCell η (leftKey l)=p.2.qCell ∧ logCell η l.shortRemainder=p.2.leftCell ∧
    logCell η (inactiveCutoffProduct ε n l.inactiveProduct (J.cutoffPart \ J.active))=p.2.cutMarkCell ∧
      logCell η l.cutoffDivisor=p.2.cutDivCell

def rightInGrid (η : ℝ) (p : MarkRectangleLabel) (r : RightFactors) : Prop :=
  logCell η (rightKey r)=p.2.vCell ∧ logCell η r.smoothDivisor=p.2.smoothCell ∧
    logCell η r.complementaryRemainder=p.2.rightCell

def leftRectanglePool {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (η : ℝ) (p : MarkRectangleLabel) :
    Finset LeftFactors :=
  (markedLeftPool J).filter fun l => leftKey l≤ n/2^p.1 ∧ leftInGrid J η p l

def rightRectanglePool (ε : ℝ) (k n : ℕ) (side : Bool) (η Cβ : ℝ) (p : MarkRectangleLabel) :
    Finset RightFactors :=
  (markedRightPool ε k n side).filter fun r =>
    allowedSmoothRecord n r ∧ allowedCoefficientRecord n Cβ r ∧ rightInGrid η p r

theorem record_grid_identity {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (η : ℝ) (p : MarkRectangleLabel)
    (m : ℕ) (l : LeftFactors) (r : RightFactors)
    (hm : logCell η m=p.2.mCell) (hl : leftInGrid J η p l) (hr : rightInGrid η p r) :
    recordGridLabel J η m l r=p.2 := by
  unfold recordGridLabel
  cases p with
  | mk j p =>
    cases p
    obtain ⟨hQ,hA,hP,hD⟩ := hl
    obtain ⟨hV,hS,hB⟩ := hr
    simp only [Prod.snd] at hm hQ hA hP hD hV hS hB
    rw [hm,hV,hQ,hA,hP,hD,hS,hB]

theorem active_record_scale {ε : ℝ} {k n u j : ℕ} (J : MarkPattern ε k n)
    (hL : 1≤ Real.log (n:ℝ)) (hε : 0< ε) (hε' : ε<1) (hk : 1≤ k)
    (hu : u∈activeRecordChoices J) (hY : u∈Icc (2^j) (4*2^j)) :
    Real.exp ((Real.log (n:ℝ))^(ε/8))/4≤((2^j:ℕ):ℝ) ∧
      ((2^j:ℕ):ℝ)≤ Real.exp (2*(Real.log (n:ℝ))^(1/2-ε/8)) := by
  obtain ⟨_,f,hf,hu'⟩ := mem_filter.mp hu
  obtain ⟨hK,hc,_⟩ := J.active_valid
  have hNE : J.active.Nonempty := card_pos.mp (hc.symm ▸ hk)
  have hR := activeProduct_range hL hε hε' (hK.trans J.in_intervals) hNE
    (fun ii hii => ⟨(hf ii hii).1,(hf ii hii).2.2.1,(hf ii hii).2.2.2⟩)
  have hY' := mem_Icc.mp hY
  have hl : Real.exp ((Real.log (n:ℝ))^(ε/8))<(u:ℝ) := by
    rw [hu',Nat.cast_prod]
    exact hR.1
  have hr : (u:ℝ)≤ Real.exp (2*(Real.log (n:ℝ))^(1/2-ε/8)) := by
    rw [hu',Nat.cast_prod]
    exact hR.2
  exact ⟨(div_le_iff₀ (by norm_num)).mpr (hl.le.trans (by simpa only [mul_comm (4:ℝ)] using (show (u:ℝ) ≤ 4*((2^j:ℕ):ℝ) by exact_mod_cast hY'.2))),
    (by exact_mod_cast hY'.1 : ((2^j:ℕ):ℝ)≤ u).trans hr⟩

/-- Each label witnessed by an original bulk record determines a valid
station rectangle. The whole rectangle has the geometric margin needed to
check the frozen comparisons, uniformly over its other coordinates. -/
theorem usable_rectangle_geometry {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    {η δ σ Cβ : ℝ} (hn : 0< n) (hk : 1≤ k) (hε : 0< ε) (hε' : ε<1)
    (hL : 1≤ Real.log (n:ℝ)) (hη : 0< η) (hδ : 0< δ) (hδ' : δ≤1)
    (hσ : 0≤ σ) (hσ' : σ≤ δ/20) (he : Real.exp η≤1+σ/2)
    (hy : 2/δ≤ Real.exp ((Real.log (n:ℝ))^(ε/8))/4)
    (hHeight : ∀ z ∈ usableExpandedBin J i side δ Cβ,
      (n:ℝ)^(1/100 : ℝ)≤(logCellEndpoint η (logCell η z.2.1):ℝ) ∧
      (n:ℝ)^(1/100 : ℝ)≤(logCellEndpoint η (logCell η (rightKey z.2.2)):ℝ) ∧
      4≤ σ*(logCellEndpoint η (logCell η z.2.1):ℝ) ∧
      4≤ σ*(logCellEndpoint η (logCell η (rightKey z.2.2)):ℝ))
    (p : MarkRectangleLabel) (hp : p∈usableRectangleLabels J i side η δ Cβ) :
    ∃ W : ChowlaBox ε k n, W.active=J.active ∧ W.Y=2^p.1 ∧
      W.M=rectangleLowerM η p ∧ W.maxM=rectangleUpperM η p ∧
      W.V=rectangleLowerV η p ∧ W.maxV=rectangleUpperV η p ∧
      (∀ m ∈ Ioc W.M W.maxM, ∀ v ∈ Ioc W.V W.maxV,
        δ*(n:ℝ)/2≤(n:ℝ)-(m:ℝ)*v ∧ |(m:ℝ)*v-(W.M:ℝ)*(W.V:ℝ)|≤3*σ*(n:ℝ)) := by
  obtain ⟨⟨z,j⟩,hz,rfl⟩ := mem_image.mp hp
  obtain ⟨⟨hz,jmem⟩,hyz⟩ := (mem_filter.mp hz).imp_left mem_product.mp
  obtain ⟨hOld,hBulk,_,_,_⟩ := mem_filter.mp hz
  obtain ⟨⟨hLpool,hRpool⟩,_,_,_⟩ := (mem_filter.mp hOld).imp_left mem_product.mp
  have hU := (mem_product.mp hLpool).1
  have hm := (mem_Ioc.mp (mem_filter.mp (mem_product.mp hRpool).1).1).1
  have hv : 0< rightKey z.2.2 :=
    (mem_Icc.mp (mem_filter.mp (mem_product.mp hRpool).2).2.1).1
  have hScale := active_record_scale J hL hε hε' hk hU hyz
  have hSmall := hy.trans hScale.1
  obtain ⟨hM,hV,hM',hV'⟩ := hHeight z hz
  have hBulk₁ : δ*(n:ℝ)≤(z.2.1:ℝ)*(rightKey z.2.2:ℝ) := by
    simpa only [bulkRecord,rightPhysical,Nat.cast_mul] using hBulk.1
  have hBulk₂ : (z.2.1:ℝ)*(rightKey z.2.2:ℝ)≤(1-δ)*(n:ℝ) := by
    simpa only [bulkRecord,rightPhysical,Nat.cast_mul] using hBulk.2
  have hgeo := bulk_cells_target_geometry hn hm hv hη hδ hδ' hσ hσ' he hM' hV' hBulk₁ hBulk₂ hSmall
  obtain ⟨hmI,hvI,hM₂,hV₂,hTarget,hLow,hMove⟩ := hgeo
  obtain ⟨hK,hKc,_⟩ := J.active_valid
  let p := recordRectangleLabel J η z j
  let W : ChowlaBox ε k n :=
    ⟨J.active,2^j,rectangleLowerM η p,rectangleUpperM η p,
      rectangleLowerV η p,rectangleUpperV η p,
      mem_powersetCard.mpr ⟨hK.trans J.in_intervals,hKc⟩,
      fun a ha b hb hab => J.separated a (hK ha) b (hK hb) hab,
      hM,hV,(mem_Ioc.mp hmI).1.le.trans (mem_Ioc.mp hmI).2,
      hM₂,(mem_Ioc.mp hvI).1.le.trans (mem_Ioc.mp hvI).2,hV₂,hTarget,
      by positivity,hScale.1,hScale.2,hLow⟩
  exact ⟨W,rfl,rfl,rfl,rfl,rfl,rfl,hMove⟩

end
end B22BalancedMarkedRectangularCover

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedRectangleTerms

noncomputable section

open B22BalancedMarked B22BalancedMarkedGrouping B22BalancedMarkedCoefficients B22BalancedCertifiedRectangle
open B22BalancedMarkedRectangularCover B22BalancedMarkedReindex B22BalancedMarkedFrozenRecords
open B22BalancedMarkedGrid B22BalancedMarkedRecordPool B22BalancedMarkedRightExpansion B22BalancedMarkedRecordInverse
open B22BalancedMarkedLeftRecords
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def allCandidateRecords {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (side : Bool) : Finset PairRecord :=
  (activeRecordChoices J ×ˢ markedLeftPool J) ×ˢ (roughRecordChoices n ×ˢ markedRightPool ε k n side)

def labelCandidateRecords {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (side : Bool)
    (η Cβ : ℝ) (p : MarkRectangleLabel) : Finset PairRecord :=
  (allCandidateRecords J side).filter fun z =>
    recordRectangleLabel J η z p.1=p ∧ z.1.1∈Icc (2^p.1) (4*2^p.1) ∧
      allowedSmoothRecord n z.2.2 ∧ z.2.1.Coprime n ∧ allowedCoefficientRecord n Cβ z.2.2 ∧
      leftPhysical z+rightPhysical z=n

def rectangleTermRecords {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (side : Bool)
    (η Cβ : ℝ) (p : MarkRectangleLabel) (W : ChowlaBox ε k n) : Finset PairRecord :=
  ((boxActive n W.Y ε W.active ×ˢ leftRectanglePool J η p) ×ˢ
    (boxRough n W.M W.maxM ×ˢ rightRectanglePool ε k n side η Cβ p)).filter
    (fun z => leftPhysical z+rightPhysical z=n)

def oneLabelRecordWeight {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (Y : ℕ) (z : PairRecord) : ℂ :=
  markedLeftCoefficient J z.1.2*
    ((markBump ((z.1.1:ℝ)/Y)*(ArithmeticFunction.moebius z.2.1:ℝ):ℝ):ℂ)*markedRightCoefficient z.2.2

theorem logCell_right_membership {η : ℝ} (hη : 0< η) {x j : ℕ} (hx : 0< x) :
    x∈Ioc (logCellEndpoint η j) (logCellEndpoint η (j+1)) ↔ logCell η x=j :=
  (logCell_spec hη hx).symm

theorem active_choice_mem_box {ε : ℝ} {n u Y : ℕ} {K : Finset ℕ} :
    u∈boxActive n Y ε K ↔ u∈Icc Y (4*Y) ∧ containsMarkProduct ε n K u := by
  rw [boxActive,mem_filter]
  rfl

set_option maxHeartbeats 2300000 in
theorem rectangle_term_records_eq {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (side : Bool)
    {η Cβ : ℝ} (hη : 0< η) (p : MarkRectangleLabel) (W : ChowlaBox ε k n)
    (hAct : W.active=J.active) (hY : W.Y=2^p.1)
    (hM : W.M=rectangleLowerM η p) (hM₂ : W.maxM=rectangleUpperM η p)
    (hV : W.V=rectangleLowerV η p) (hV₂ : W.maxV=rectangleUpperV η p) :
    rectangleTermRecords J side η Cβ p W=labelCandidateRecords J side η Cβ p := by
  ext z
  rcases z with ⟨⟨u,l⟩,⟨m,r⟩⟩
  constructor
  · intro hz
    obtain ⟨⟨⟨hu,hl⟩,⟨hm,hr⟩⟩,hTarget⟩ :=
      (mem_filter.mp hz).imp_left (fun h => (mem_product.mp h).imp (mem_product.mp) (mem_product.mp))
    obtain ⟨huI,huK⟩ := active_choice_mem_box.mp hu
    obtain ⟨hl,_,hlG⟩ := mem_filter.mp hl
    obtain ⟨hr,hD,hCap,hrG⟩ := mem_filter.mp hr
    obtain ⟨hmI,hmR,hmC⟩ := mem_filter.mp hm
    have hU₀ : 0< u := W.Y_pos.trans_le (mem_Icc.mp huI).1
    have hM₀ : 0< m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hmI).1
    have hL₀ : 0< leftKey l := (mem_Icc.mp (mem_filter.mp hl).2.1).1
    have hR₀ : 0< rightKey r := (mem_Icc.mp (mem_filter.mp hr).2.1).1
    have hT : u*leftKey l+m*rightKey r=n := hTarget
    have hUn : u≤ n := (Nat.le_mul_of_pos_right _ hL₀).trans (by omega)
    have hMn : m≤ n := (Nat.le_mul_of_pos_right _ hR₀).trans (by omega)
    have hmI' : m∈Ioc (logCellEndpoint η p.2.mCell) (logCellEndpoint η (p.2.mCell+1)) := by
      simpa only [hM,hM₂,rectangleLowerM,rectangleUpperM] using hmI
    have hmG := (logCell_right_membership hη hM₀).mp hmI'
    have he := record_grid_identity J η p m l r hmG hlG hrG
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨?_,hl⟩,mem_product.mpr ⟨?_,hr⟩⟩,
      ?_,?_,hD,hmC,hCap,hTarget⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hU₀,hUn⟩,by simpa only [hAct] using huK⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hM₀,hMn⟩,(roughPart_minFac_iff hM₀).mpr hmR⟩
    · exact Prod.ext rfl he
    · simpa only [hY] using huI
  · intro hz
    obtain ⟨⟨⟨hu,hl⟩,⟨hm,hr⟩⟩,hGrid,huI,hD,hMcop,hCap,hTarget⟩ :=
      (mem_filter.mp hz).imp_left (fun h => (mem_product.mp h).imp (mem_product.mp) (mem_product.mp))
    obtain ⟨hu₁,hAct'⟩ := mem_filter.mp hu
    obtain ⟨hm₁,hmR⟩ := mem_filter.mp hm
    have hM₀ := (mem_Ioc.mp hm₁).1
    have hv₀ : 0< rightKey r := (mem_Icc.mp (mem_filter.mp hr).2.1).1
    have hpG := congrArg Prod.snd hGrid
    change recordGridLabel J η m l r=p.2 at hpG
    have hmG := congrArg MarkGridLabel.mCell hpG
    have hvG := congrArg MarkGridLabel.vCell hpG
    have hlG : leftInGrid J η p l :=
      ⟨congrArg MarkGridLabel.qCell hpG,congrArg MarkGridLabel.leftCell hpG,
        congrArg MarkGridLabel.cutMarkCell hpG,congrArg MarkGridLabel.cutDivCell hpG⟩
    have hrG : rightInGrid η p r :=
      ⟨hvG,congrArg MarkGridLabel.smoothCell hpG,congrArg MarkGridLabel.rightCell hpG⟩
    have hmI := (logCell_right_membership hη hM₀).mpr hmG
    have hmI' : m∈Ioc W.M W.maxM := by simpa only [hM,hM₂,rectangleLowerM,rectangleUpperM] using hmI
    have htarget : u*leftKey l+m*rightKey r=n := hTarget
    have huN : leftKey l≤ n/2^p.1 := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have hh := Nat.mul_le_mul_right (leftKey l) (mem_Icc.mp huI).1
      rw [mul_comm] at hh
      exact hh.trans (htarget ▸ Nat.le_add_right (u*leftKey l) (m*rightKey r))
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨?_,mem_filter.mpr ⟨hl,huN,hlG⟩⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hmI',(roughPart_minFac_iff hM₀).mp hmR,hMcop⟩,
        mem_filter.mpr ⟨hr,hD,hCap,hrG⟩⟩⟩,hTarget⟩
    exact active_choice_mem_box.mpr (by rw [hY,hAct]; exact ⟨huI,hAct'⟩)

set_option maxHeartbeats 2000000 in
theorem separatedMarkedValue_as_label_records {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (side : Bool)
    {η Cβ : ℝ} (hη : 0< η) (p : MarkRectangleLabel) (W : ChowlaBox ε k n)
    (hAct : W.active=J.active) (hY : W.Y=2^p.1)
    (hM : W.M=rectangleLowerM η p) (hM₂ : W.maxM=rectangleUpperM η p)
    (hV : W.V=rectangleLowerV η p) (hV₂ : W.maxV=rectangleUpperV η p) :
    separatedMarkedValue W (leftRectanglePool J η p) (rightRectanglePool ε k n side η Cβ p)
      (markedLeftCoefficient J) markedRightCoefficient =
      ∑ z ∈ labelCandidateRecords J side η Cβ p, oneLabelRecordWeight J (2^p.1) z := by
  rw [← rectangle_term_records_eq J side hη p W hAct hY hM hM₂ hV hV₂]
  unfold rectangleTermRecords separatedMarkedValue
  rw [sum_filter,sum_product]
  simp only [sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun l _ => sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
  simp only [leftPhysical,rightPhysical,oneLabelRecordWeight,hY]
  by_cases h : u*leftKey l+m*rightKey r=n <;> simp only [h,ite_true,ite_false]

end
end B22BalancedMarkedRectangleTerms

end

/-! ## The rectangle cover and its discrepancy on physical positions -/

section

open Finset
open scoped Classical

namespace B22BalancedMarkedCoverBalance

noncomputable section

open B22BalancedMarked B22BalancedMarkedReindex B22BalancedMarkedRectangularCover
open B22BalancedMarkedRectangleTerms B22BalancedMarkedFrozenRecords B22BalancedMarkedCutoffGuards
open B22BalancedMarkedOriginalRecords B22BalancedMarkedRecordPool B22BalancedMarkedLeftRecords
open B22BalancedMarkReading
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def goodRectangleLabels {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (η δ Cβ E : ℝ) : Finset MarkRectangleLabel :=
  (usableRectangleLabels J i side η δ Cβ).filter
    (fun p => frozenMarkedComparisons (recordBoundaries n i) (frozenRecordReadings J η p.2) E)

def markAllocation {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (η δ Cβ E : ℝ) (z : PairRecord) : ℝ :=
  ∑ j ∈ range (Nat.log 2 n+1),
    if recordRectangleLabel J η z j∈goodRectangleLabels J i side η δ Cβ E ∧
      z∈labelCandidateRecords J side η Cβ (recordRectangleLabel J η z j)
    then markBump ((z.1.1:ℝ)/(2:ℝ)^j) else 0

def rawMarkedRecordWeight {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (z : PairRecord) : ℂ :=
  markedLeftCoefficient J z.1.2 * ((ArithmeticFunction.moebius z.2.1:ℂ)*markedRightCoefficient z.2.2)

def exceptionalRecord {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (δ Cβ E : ℝ) (z : PairRecord) : Prop :=
  ¬bulkRecord n δ z ∨ ¬allowedSmoothRecord n z.2.2 ∨ ¬z.2.1.Coprime n ∨
  ¬allowedCoefficientRecord n Cβ z.2.2 ∨ ¬noLargePrimeSquare ε n (leftShortProduct z.1.1 z.1.2) ∨
  (recordSharp J i z.1.1 z.2.1 z.1.2 z.2.2 ∧
    markedThresholdStrip (recordBoundaries n i) (exactRecordReadings J z.1.1 z.2.1 z.1.2 z.2.2) (2*E))

theorem activeRecord_two_le {ε : ℝ} {k n u : ℕ} (J : MarkPattern ε k n)
    (hk : 1≤ k) (hu : u∈activeRecordChoices J) : 2≤ u := by
  obtain ⟨_,p,hp,he⟩ := mem_filter.mp hu
  have hNE : J.active.Nonempty := card_pos.mp (J.active_valid.2.1.symm ▸ hk)
  obtain ⟨j,hj⟩ := hNE
  have hle : p j≤∏ i ∈ J.active, p i := Finset.single_le_prod (fun i hi => (hp i hi).1.one_le) hj
  exact ((hp j hj).1.two_le.trans hle).trans_eq he.symm

theorem record_bump_partition {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (hk : 1≤ k) (z : PairRecord) (hu : z.1.1∈activeRecordChoices J) :
    (∑ j ∈ range (Nat.log 2 n+1), markBump ((z.1.1:ℝ)/(2:ℝ)^j))=1 := by
  have hu₂ : (2:ℝ)≤ z.1.1 := by exact_mod_cast activeRecord_two_le J hk hu
  have huN : z.1.1≤ n := (mem_Ioc.mp (mem_filter.mp hu).1).2
  have huP : (z.1.1:ℝ)≤(2:ℝ)^(Nat.log 2 n+1) :=
    by exact_mod_cast huN.trans (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) n).le
  exact markBump_partition _ _ hu₂ huP

theorem allocation_bounds {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (hk : 1≤ k) (side : Bool) (η δ Cβ E : ℝ) (z : PairRecord) (hu : z.1.1∈activeRecordChoices J) :
    0≤ markAllocation J i side η δ Cβ E z ∧ markAllocation J i side η δ Cβ E z≤1 := by
  unfold markAllocation
  constructor
  · refine sum_nonneg fun j _ => ?_
    split_ifs
    · exact (markBump_bounds _).1
    · rfl
  · rw [← record_bump_partition J hk z hu]
    refine sum_le_sum fun j _ => ?_
    split_ifs
    · rfl
    · exact (markBump_bounds _).1

theorem record_bump_nonzero_support {u j : ℕ} (h : markBump ((u:ℝ)/(2:ℝ)^j)≠0) :
    u∈Icc (2^j) (4*2^j) := by
  have hY : 0<(2:ℝ)^j := by positivity
  have h₁ : 1≤(u:ℝ)/(2:ℝ)^j := by by_contra! hh; exact h (markBump_support _ (Or.inl hh.le))
  have h₂ : (u:ℝ)/(2:ℝ)^j≤4 := by by_contra! hh; exact h (markBump_support _ (Or.inr hh.le))
  exact mem_Icc.mpr ⟨by
    have hh : (2:ℝ)^j≤(u:ℝ) := by simpa only [one_mul] using (le_div_iff₀ hY).mp h₁
    exact_mod_cast hh,by exact_mod_cast (div_le_iff₀ hY).mp h₂⟩

/-- Off the certified exceptional set, the frozen rectangles carry exactly
the original unit mass, or zero when the original record is absent. -/
theorem allocation_agrees_on_good {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (hk : 1≤ k) (side : Bool) (η δ Cβ E : ℝ) (z : PairRecord)
    (hz : z∈allCandidateRecords J side) (hTarget : leftPhysical z+rightPhysical z=n)
    (hExc : ¬exceptionalRecord J i δ Cβ E z)
    (hGuard : ∀ p∈usableRectangleLabels J i side η δ Cβ,
      z∈labelCandidateRecords J side η Cβ p →
      let keep := frozenMarkedComparisons (recordBoundaries n i) (frozenRecordReadings J η p.2) E
      (keep → recordSharp J i z.1.1 z.2.1 z.1.2 z.2.2) ∧
      (recordSharp J i z.1.1 z.2.1 z.1.2 z.2.2 → ¬keep →
        markedThresholdStrip (recordBoundaries n i) (exactRecordReadings J z.1.1 z.2.1 z.1.2 z.2.2) (2*E))) :
    markAllocation J i side η δ Cβ E z=(if z∈separatedExpandedBin J i side then 1 else 0) := by
  unfold exceptionalRecord at hExc
  have hBulk : bulkRecord n δ z := by by_contra h; exact hExc (Or.inl h)
  have hS : allowedSmoothRecord n z.2.2 := by by_contra h; exact hExc (Or.inr (Or.inl h))
  have hC : z.2.1.Coprime n := by by_contra h; exact hExc (Or.inr (Or.inr (Or.inl h)))
  have hB : allowedCoefficientRecord n Cβ z.2.2 := by
    by_contra h
    exact hExc (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hSq : noLargePrimeSquare ε n (leftShortProduct z.1.1 z.1.2) := by
    by_contra h
    exact hExc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hStrip : ¬(recordSharp J i z.1.1 z.2.1 z.1.2 z.2.2 ∧
      markedThresholdStrip (recordBoundaries n i) (exactRecordReadings J z.1.1 z.2.1 z.1.2 z.2.2) (2*E)) :=
    fun h => hExc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hu := (mem_product.mp (mem_product.mp hz).1).1
  by_cases h : z∈separatedExpandedBin J i side
  · rw [ite_eq_left h,← record_bump_partition J hk z hu]
    unfold markAllocation
    refine sum_congr rfl fun j hj => ?_
    by_cases hnon : markBump ((z.1.1:ℝ)/(2:ℝ)^j)=0
    · simp [hnon]
    · let p := recordRectangleLabel J η z j
      have hUI := record_bump_nonzero_support hnon
      have hUse : z∈usableExpandedBin J i side δ Cβ := mem_filter.mpr ⟨h,hBulk,hS,hC,hB⟩
      have hLabel : p∈usableRectangleLabels J i side η δ Cβ :=
        mem_image.mpr ⟨(z,j),mem_filter.mpr ⟨mem_product.mpr ⟨hUse,hj⟩,hUI⟩,rfl⟩
      have hCand : z∈labelCandidateRecords J side η Cβ p :=
        mem_filter.mpr ⟨hz,rfl,hUI,hS,hC,hB,hTarget⟩
      have hSharp := (mem_filter.mp h).2.2.1
      have hKeep : frozenMarkedComparisons (recordBoundaries n i) (frozenRecordReadings J η p.2) E := by
        by_contra hn
        exact hStrip ⟨hSharp,(hGuard p hLabel hCand).2 hSharp hn⟩
      exact ite_eq_left ⟨mem_filter.mpr ⟨hLabel,hKeep⟩,hCand⟩
  · rw [ite_eq_right h]
    unfold markAllocation
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    intro hh
    obtain ⟨⟨hLabel,hKeep⟩,hCand⟩ := hh.imp_left mem_filter.mp
    have hSharp := (hGuard _ hLabel hCand).1 hKeep
    exact h (mem_filter.mpr ⟨hz,hTarget,hSharp,hSq⟩)

end
end B22BalancedMarkedCoverBalance

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedPositionCuts

noncomputable section

open B22BalancedMarkedSquareError B22BalancedRoughEuler B22BalancedRoughTarget
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def divisorPositions (n : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Ioo 0 n).filter (fun x => (∃ d ∈ F, d ∣ x) ∨ (∃ d ∈ F, d ∣ n-x))

/-- Removing positions with a divisor in any finite family costs its harmonic
mass. Both sides of the fixed target can be removed simultaneously. -/
theorem divisorPositions_card (n : ℕ) (F : Finset ℕ) (hF : ∀ d ∈ F, 0 < d) :
    ((divisorPositions n F).card : ℝ) ≤ 2*(n : ℝ)*∑ d ∈ F, (1 : ℝ)/(d : ℝ) := by
  let A := (Ioo 0 n).filter (fun x => ∃ d ∈ F, d ∣ x)
  let B := (Ioo 0 n).filter (fun x => ∃ d ∈ F, d ∣ n-x)
  let multiples (d : ℕ) := (Ioc 0 n).filter (fun x => d ∣ x)
  have hEq : divisorPositions n F = A ∪ B := by
    ext x
    simp only [divisorPositions,A,B,mem_filter,mem_union,and_or_left]
  have hBA : B.card ≤ A.card := by
    apply card_le_card_of_injOn (fun x : ℕ => n-x)
    · intro x hx
      change x ∈ B at hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      obtain ⟨hx₀,hxn⟩ := mem_Ioo.mp hx
      change n-x ∈ A
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,h⟩
    · intro x hx y hy h
      have hx' := (mem_Ioo.mp (mem_filter.mp (show x ∈ B from hx)).1).2
      have hy' := (mem_Ioo.mp (mem_filter.mp (show y ∈ B from hy)).1).2
      change n-x=n-y at h
      omega
  have hsub : A ⊆ F.biUnion multiples := by
    intro x hx
    obtain ⟨hx,d,hd,hxD⟩ := mem_filter.mp hx
    obtain ⟨hx₀,hxn⟩ := mem_Ioo.mp hx
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx₀,hxn.le⟩,hxD⟩⟩
  have hA : (A.card : ℝ) ≤ (n : ℝ)*∑ d ∈ F, (1 : ℝ)/(d : ℝ) := by
    calc
      _ ≤ ((F.biUnion multiples).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ ∑ d ∈ F, ((multiples d).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast (card_biUnion_le (s := F) (t := multiples))
      _ ≤ (n : ℝ)*∑ d ∈ F, (1 : ℝ)/(d : ℝ) := by
        rw [mul_sum]
        refine sum_le_sum fun d hd => ?_
        have hdR : (0 : ℝ) < d := by exact_mod_cast hF d hd
        dsimp [multiples]
        rw [Nat.Ioc_filter_dvd_card_eq_div,mul_one_div,le_div_iff₀ hdR]
        exact_mod_cast Nat.div_mul_le_self n d
  have hAB : ((divisorPositions n F).card : ℝ) ≤ (A.card : ℝ)+(A.card : ℝ) := by
    rw [hEq]
    exact_mod_cast (card_union_le (s := A) (t := B)).trans (Nat.add_le_add_left hBA _)
  exact hAB.trans ((add_le_add hA hA).trans_eq (by ring))

def posDivisorStrip (n : ℕ) (d δ : ℝ) : Finset ℕ :=
  (Ioc 0 n).filter (fun a => |(a : ℝ)-d| ≤ δ*d)

/-- The short-factor and short-cutoff transition strips have reciprocal mass
proportional to their physical thickness, with the explicit integer endpoint
cost. -/
theorem posDivisorStrip_mass (n : ℕ) {d δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/2) :
    (∑ a ∈ posDivisorStrip n d δ, (1 : ℝ)/(a : ℝ)) ≤ 4*δ+2/d := by
  let S := posDivisorStrip n d δ
  let lo := ⌈(1-δ)*d⌉₊
  let hi := ⌊(1+δ)*d⌋₊
  have hlo : (1-δ)*d ≤ (lo : ℝ) := Nat.le_ceil _
  have hhi : (hi : ℝ) ≤ (1+δ)*d := Nat.floor_le (by positivity)
  have hsub : S ⊆ Icc lo hi := by
    intro a ha
    have ha' := (abs_le.mp (mem_filter.mp ha).2)
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith),
      Nat.le_floor (by linarith)⟩
  have hcard : (S.card : ℝ) ≤ 2*δ*d+1 := by
    by_cases hI : lo ≤ hi
    · have h := card_le_card hsub
      rw [Nat.card_Icc] at h
      have hc : (S.card : ℝ) ≤ ((hi+1-lo : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub (hI.trans (Nat.le_succ _)),Nat.cast_succ] at hc
      linarith
    · have hz : Icc lo hi = ∅ := Icc_eq_empty hI
      have hSN : S.card ≤ 0 := by simpa [hz] using card_le_card hsub
      rw [Nat.eq_zero_of_le_zero hSN,Nat.cast_zero]
      positivity
  have hm (a : ℕ) (ha : a ∈ S) : d/2 ≤ (a : ℝ) := by
    have h1 := (abs_le.mp (mem_filter.mp ha).2).1
    nlinarith [mul_le_mul_of_nonneg_right hδ₁ hd.le]
  calc
    _ ≤ ∑ _a ∈ S, (2 : ℝ)/d := by
      refine sum_le_sum fun a ha => ?_
      exact (one_div_le_one_div_of_le (by positivity : 0 < d/2) (hm a ha)).trans_eq (by ring)
    _ = (S.card : ℝ)*(2/d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*δ*d+1)*(2/d) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp; ring

def largeSmoothDivisors (n : ℕ) (W V : ℝ) : Finset ℕ :=
  (Ioc 0 n).filter (fun d => Real.exp V < (d : ℝ) ∧ d ∈ Nat.factoredNumbers (forbiddenPrimes W 1))

/-- The discarded large smooth part of a complementary divisor has the
required Rankin saving on actual physical positions. -/
theorem large_smooth_position_count :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ∀ W V : ℝ, 2 ≤ W →
      ((divisorPositions n (largeSmoothDivisors n W V)).card : ℝ) ≤
        C * (n : ℝ) * W^(4*Real.exp 1) * Real.exp (-V/W) := by
  obtain ⟨C,hC,hM⟩ := forbidden_rankin_mass
  refine ⟨2*C,by positivity,fun n W V hW => ?_⟩
  let F := largeSmoothDivisors n W V
  let S := forbiddenPrimes W 1
  have hW₀ : 0 < W := by linarith
  have hβ : 0 ≤ 1/W := by positivity
  have hβ1 : 1/W ≤ (1/2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hW
  have hF (d : ℕ) (hd : d ∈ F) : 0 < d := (mem_Ioc.mp (mem_filter.mp hd).1).1
  have hSmall : (∑ d ∈ F, (1 : ℝ)/(d : ℝ)) ≤
      Real.exp (-V/W)* (C*W^(4*Real.exp 1)) := by
    calc
      _ ≤ ∑ d ∈ F, Real.exp (-V/W)*(d : ℝ)^(-1+1/W) := by
        refine sum_le_sum fun d hd => ?_
        have hR : (0 : ℝ) < d := by exact_mod_cast hF d hd
        have hHd : V ≤ Real.log (d : ℝ) := by
          have hD : Real.exp V ≤ (d : ℝ) := (mem_filter.mp hd).2.1.le
          simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD
        have h1 : 1 ≤ Real.exp (-V/W)*(d : ℝ)^(1/W) := by
          rw [Real.rpow_def_of_pos hR, ← Real.exp_add, Real.one_le_exp_iff]
          rw [mul_one_div,← add_div]
          exact div_nonneg (by linarith) hW₀.le
        rw [Real.rpow_add hR,Real.rpow_neg_one,← mul_left_comm,one_div]
        exact le_mul_of_one_le_right (inv_nonneg.mpr hR.le) h1
      _ ≤ _ := by
        rw [← mul_sum]
        have hE := rankin_support_euler hβ1 S F (fun _ => forbiddenPrimes_prime)
          (fun d hd => (mem_filter.mp hd).2.2)
        have hh := hM W hW 1 (by decide) (by simpa using Real.exp_nonneg (W-1))
        exact mul_le_mul_of_nonneg_left (hE.trans hh) (Real.exp_nonneg _)
  exact (divisorPositions_card n F hF).trans
    ((mul_le_mul_of_nonneg_left hSmall (by positivity)).trans_eq (by ring))

/-- A large prime dividing both the target and a physical addend lies in a
sparse set of positions. -/
theorem target_large_prime_position_count {n : ℕ} (hn : 0 < n) (W : ℝ) :
    let F := n.primeFactors.filter (fun p : ℕ => Real.exp W < (p : ℝ))
    ((divisorPositions n F).card : ℝ) ≤
      2*(n : ℝ)*(Real.log (n : ℝ)/Real.log 2)*Real.exp (-W) := by
  intro F
  have hF (p : ℕ) (hp : p ∈ F) : 0 < p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have hCard : (F.card : ℝ) ≤ Real.log (n : ℝ)/Real.log 2 := by
    have h := B22BalancedAffineDensity.prime_factor_divisor_card_log hn
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    apply (le_div_iff₀ hlog2).mpr
    have hc : (F.card : ℝ) ≤ n.primeFactors.card := by exact_mod_cast card_filter_le _ _
    exact (mul_le_mul_of_nonneg_right hc hlog2.le).trans h
  have hsum : (∑ p ∈ F, (1 : ℝ)/(p : ℝ)) ≤ (Real.log (n : ℝ)/Real.log 2)*Real.exp (-W) := by
    calc
      _ ≤ ∑ _p ∈ F, Real.exp (-W) := by
        refine sum_le_sum fun p hp => ?_
        rw [Real.exp_neg,← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (mem_filter.mp hp).2.le
      _ = (F.card : ℝ)*Real.exp (-W) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard (Real.exp_nonneg _)
  exact (divisorPositions_card n F hF).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

end
end B22BalancedMarkedPositionCuts

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedRatioStrip

noncomputable section

/-- For a fixed left short factor the right short factors in a logarithmic
transition strip occupy a real interval of length at most (4\nu B). Counting
the multiples of the genuine common divisor retains the factor (1/g). -/
theorem ratio_strip_multiples_card (s : Finset ℕ) {g a : ℕ} {B ν t : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hs : ∀ b ∈ s, 0 < b ∧ (b : ℝ) ≤ 2*B ∧ g ∣ b ∧
      |Real.log ((a : ℝ)/(b : ℝ))-t| ≤ ν) :
    (s.card : ℝ) ≤ 4*ν*B/(g : ℝ)+1 := by
  by_cases h : s.Nonempty
  · let l := s.min' h
    let r := s.max' h
    have hl := hs l (min'_mem _ _)
    have hr := hs r (max'_mem _ _)
    have hlr : l ≤ r := min'_le _ _ (max'_mem _ _)
    have he : Real.log (r : ℝ)-Real.log (l : ℝ) ≤ 2*ν := by
      have h1 := (abs_le.mp hl.2.2.2).2
      have h2 := (abs_le.mp hr.2.2.2).1
      rw [Real.log_div (by positivity) (by exact_mod_cast hl.1.ne')] at h1
      rw [Real.log_div (by positivity) (by exact_mod_cast hr.1.ne')] at h2
      linarith
    have hlp : 0 < (l : ℝ) := by exact_mod_cast hl.1
    have hrp : 0 < (r : ℝ) := by exact_mod_cast hr.1
    have hquot := Real.log_le_sub_one_of_pos (div_pos hlp hrp)
    rw [Real.log_div hlp.ne' hrp.ne'] at hquot
    have hd : (r : ℝ)-(l : ℝ) ≤ 4*ν*B := by
      have hmid : (r : ℝ)-(l : ℝ) ≤ (2*ν)*(r : ℝ) := by
        have hmid' : (-(2*ν) : ℝ) ≤ (l : ℝ)/(r : ℝ)-1 := by linarith
        have hprod := (le_div_iff₀ hrp).mp (show 1-2*ν ≤ (l : ℝ)/(r : ℝ) by linarith)
        linarith
      exact hmid.trans (by simpa [show (2*ν)*(2*B) = 4*ν*B by ring] using
        mul_le_mul_of_nonneg_left hr.2.1 (by positivity : 0 ≤ 2*ν))
    let idx (b : ℕ) := b/g
    have hrep (b : ℕ) (hb : b ∈ s) : idx b*g=b := Nat.div_mul_cancel (hs b hb).2.2.1
    have himage : s.image idx ⊆ Icc (idx l) (idx r) := by
      intro q hq
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le _ _ hb),
        Nat.div_le_div_right (le_max' _ _ hb)⟩
    have hinj : Set.InjOn idx s := by
      intro b hb c hc hbc
      rw [← hrep b hb,← hrep c hc,hbc]
    have hCard := card_le_card himage
    rw [card_image_of_injOn hinj,Nat.card_Icc] at hCard
    have hidx : idx l ≤ idx r := Nat.div_le_div_right hlr
    have hc : (s.card : ℝ) ≤ (idx r : ℝ)+1-(idx l : ℝ) := by
      have hcast : (s.card : ℝ) + (idx l : ℝ) ≤ (idx r : ℝ) + (1 : ℝ) := by
        exact_mod_cast (show s.card + idx l ≤ idx r + 1 by omega)
      linarith
    have hgp : 0 < (g : ℝ) := by exact_mod_cast hg
    have hrep' (b : ℕ) (hb : b ∈ s) : (idx b : ℝ)*(g : ℝ) = (b : ℝ) := by
      exact_mod_cast hrep b hb
    have h := (le_div_iff₀ hgp).mpr (show ((idx r : ℝ)-(idx l : ℝ))*(g : ℝ) ≤
        4*ν*B from by
      rw [sub_mul,hrep' _ (max'_mem _ _),hrep' _ (min'_mem _ _)]
      exact hd)
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

/-- The unweighted bound for each actual affine prime line, without discarding
the gcd and valid for either side of the marked deletion. -/
theorem prime_line_card {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (s t : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime) :
    ((B22BalancedOriginalAffine.affinePrimes a b n s t).card : ℝ) ≤
      (n : ℝ)*(a.gcd b : ℝ)/((a : ℝ)*(b : ℝ))+2 := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hA : a/g*g = a := Nat.div_mul_cancel hga
  have hB : b/g*g = b := Nat.div_mul_cancel hgb
  have hpA : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hpB : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb hgb) hg
  have hcop : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  by_cases hn : g ∣ n
  · have he : B22BalancedOriginalAffine.affinePrimes a b n s t =
        B22BalancedOriginalAffine.affinePrimes (a/g) (b/g) (n/g) s t := by
      unfold B22BalancedOriginalAffine.affinePrimes
      apply filter_congr
      intro z _
      have hn' : n/g*g = n := Nat.div_mul_cancel hn
      have hmul : ((a/g)*z.1+(b/g)*z.2)*g = a*z.1+b*z.2 := by
        rw [add_mul,mul_right_comm _ z.1,mul_right_comm _ z.2,hA,hB]
      constructor
      · intro h
        have h' : ((a/g)*z.1+(b/g)*z.2)*g = (n/g)*g :=
          hmul.trans (h.trans hn'.symm)
        exact Nat.eq_of_mul_eq_mul_right hg h'
      · intro h
        rw [← hmul,h,hn']
    rw [he]
    have h0 := B22BalancedOriginalAffine.affine_prime_pairs_le_sieve (N := n/g) (U := 0)
      hpA hpB hcop s t ∅ (fun p hp => ⟨hs p hp,(hs p hp).pos⟩)
      (fun p hp => ⟨ht p hp,(ht p hp).pos⟩)
      (fun p hp => (notMem_empty p hp).elim) 0
    have h1 : (((n/g)/((a/g)*(b/g)) : ℕ) : ℝ) ≤
        ((n/g : ℕ) : ℝ)/(((a/g : ℕ) : ℝ)*((b/g : ℕ) : ℝ)) := by
      rw [← Nat.cast_mul]
      apply (le_div_iff₀ (by exact_mod_cast Nat.mul_pos hpA hpB)).mpr
      exact_mod_cast Nat.div_mul_le_self (n/g) ((a/g)*(b/g))
    have h2 : (((n/g : ℕ) : ℝ)/(((a/g : ℕ) : ℝ)*((b/g : ℕ) : ℝ))) =
        (n : ℝ)*(g : ℝ)/((a : ℝ)*(b : ℝ)) := by
      have hg' : (g : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_div hn hg',Nat.cast_div hga hg',Nat.cast_div hgb hg']
      field_simp
    have he' : (powersetCard 1 (∅ : Finset ℕ)) = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp [B22BalancedOriginalAffine.affineSieveBudget,he',filter_singleton] at h0
    rw [h2] at h1
    change _ ≤ (n : ℝ)*(g : ℝ)/((a : ℝ)*(b : ℝ))+2
    linarith only [h0,h1]
  · have he : B22BalancedOriginalAffine.affinePrimes a b n s t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hz' := (mem_filter.mp hz).2
      exact hn (hz' ▸ Nat.dvd_add (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_left hgb _))
    rw [he,card_empty,Nat.cast_zero]
    positivity

end
end B22BalancedMarkedRatioStrip

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedRatioPositions

noncomputable section

open B22BalancedOriginalAffine B22BalancedMarkedRatioStrip

def ratioPositions (n g : ℕ) (A B s t : Finset ℕ) (ν κ : ℝ) : Finset ℕ :=
  (A.filter (fun a => g ∣ a)).biUnion fun a =>
    (B.filter (fun b => a.gcd b = g ∧
      |Real.log ((a : ℝ)/(b : ℝ))-κ| ≤ ν)).biUnion fun b =>
        (affinePrimes a b n s t).image fun r => a*r.1

private theorem multiples_card_to_real {g : ℕ} (hg : 0 < g) (S : Finset ℕ)
    (hDiv : ∀ a ∈ S, g ∣ a) (X : ℝ) (hX : 0 ≤ X)
    (hScale : ∀ a ∈ S, (a : ℝ) ≤ X) : (S.card : ℝ) ≤ X/(g : ℝ)+1 := by
  let T := range (⌊X/(g : ℝ)⌋₊+1)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hrep (a : ℕ) (ha : a ∈ S) : (a/g)*g = a := Nat.div_mul_cancel (hDiv a ha)
  have hle : S.card ≤ T.card := by
    refine card_le_card_of_injOn (fun a => a/g) ?_ ?_
    · intro a ha
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (le_div_iff₀ hg').mpr
      have he : ((a/g : ℕ) : ℝ)*(g : ℝ) = a := by exact_mod_cast hrep a ha
      rw [he]
      exact hScale a ha
    · intro a ha b hb h
      change a/g=b/g at h
      rw [← hrep a ha, ← hrep b hb,h]
  have hc : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hle
  have hT : (T.card : ℝ) ≤ X/(g : ℝ)+1 := by
    dsimp only [T]
    rw [card_range,Nat.cast_succ]
    exact add_le_add_left (Nat.floor_le (div_nonneg hX hg'.le)) 1
  exact hc.trans hT

/-- Actual distinct positions on a dyadic scale pair in a ratio transition
strip. The gcd is the true one from the exact target equation. -/
theorem ratio_positions_gcd_bound {n g : ℕ} (hg : 0 < g)
    (A B s t : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    {X Z ν κ : ℝ} (hX : 0 < X) (hZ : 0 < Z) (hν : 0 ≤ ν) (hXZ : X*Z ≤ n)
    (hgX : (g : ℝ) ≤ 2*X)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2*X)
    (hB : ∀ b ∈ B, Z ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2*Z) :
    ((ratioPositions n g A B s t ν κ).card : ℝ) ≤
      48*ν*(n : ℝ)/(g : ℝ)+12*(n : ℝ)/Z := by
  let A₀ := A.filter (fun a => g ∣ a)
  let B₀ (a : ℕ) := B.filter (fun b => a.gcd b = g ∧ |Real.log ((a : ℝ)/(b : ℝ))-κ| ≤ ν)
  let C (a b : ℕ) := (affinePrimes a b n s t).image fun r => a*r.1
  let M := (n : ℝ)*(g : ℝ)/(X*Z)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hM : 1 ≤ M := by
    apply (le_div_iff₀ (mul_pos hX hZ)).mpr
    have hgn : (1 : ℝ) ≤ g := by exact_mod_cast hg
    exact (one_mul (X*Z)).trans_le (hXZ.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hgn))
  have hAc : (A₀.card : ℝ) ≤ 4*X/(g : ℝ) := by
    refine (multiples_card_to_real hg A₀ (fun a ha => (mem_filter.mp ha).2)
      (2*X) (by positivity) (fun a ha => (hA a (mem_filter.mp ha).1).2)).trans ?_
    have h : 1 ≤ (2*X)/(g : ℝ) := (le_div_iff₀ hg').mpr (by simpa using hgX)
    rw [show 4*X/(g : ℝ) = 2*(2*X/(g : ℝ)) by ring]
    linarith
  have hBc (a : ℕ) (ha : a ∈ A₀) : ((B₀ a).card : ℝ) ≤ 4*ν*Z/(g : ℝ)+1 := by
    have ha₀ : 0 < a := by exact_mod_cast hX.trans_le (hA a (mem_filter.mp ha).1).1
    refine ratio_strip_multiples_card (t := κ) (B₀ a) hg ha₀ hZ.le hν fun b hb => ?_
    obtain ⟨hb,hbg,hbν⟩ := mem_filter.mp hb
    have hbp : 0 < b := by exact_mod_cast hZ.trans_le (hB b hb).1
    exact ⟨hbp,(hB b hb).2,hbg ▸ Nat.gcd_dvd_right a b,hbν⟩
  have hC (a : ℕ) (ha : a ∈ A₀) (b : ℕ) (hb : b ∈ B₀ a) : ((C a b).card : ℝ) ≤ 3*M := by
    obtain ⟨hb,hbg,_⟩ := mem_filter.mp hb
    have ha' := (hA a (mem_filter.mp ha).1).1
    have hb' := (hB b hb).1
    have hapos : 0 < a := by exact_mod_cast hX.trans_le ha'
    have hbpos : 0 < b := by exact_mod_cast hZ.trans_le hb'
    have h := prime_line_card (n := n) hapos hbpos s t hs ht
    rw [hbg] at h
    have hdiv : (n : ℝ)*(g : ℝ)/((a : ℝ)*(b : ℝ)) ≤ M :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hX hZ)
        (mul_le_mul ha' hb' hZ.le (Nat.cast_nonneg _))
    have hcard : ((C a b).card : ℝ) ≤ ((affinePrimes a b n s t).card : ℝ) := by
      exact_mod_cast (card_image_le (s := affinePrimes a b n s t) (f := fun r => a*r.1))
    exact hcard.trans (h.trans (by linarith))
  have hsum (a : ℕ) (ha : a ∈ A₀) :
      (((B₀ a).biUnion (C a)).card : ℝ) ≤ (4*ν*Z/(g : ℝ)+1)*(3*M) := by
    calc
      _ ≤ ∑ b ∈ B₀ a, ((C a b).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ b ∈ B₀ a, 3*M := sum_le_sum (hC a ha)
      _ = ((B₀ a).card : ℝ)*(3*M) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hBc a ha) (by positivity)
  change ((A₀.biUnion (fun a => (B₀ a).biUnion (C a))).card : ℝ) ≤ _
  calc
    _ ≤ ∑ a ∈ A₀, (((B₀ a).biUnion (C a)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ a ∈ A₀, (4*ν*Z/(g : ℝ)+1)*(3*M) := sum_le_sum hsum
    _ = (A₀.card : ℝ)*((4*ν*Z/(g : ℝ)+1)*(3*M)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (4*X/(g : ℝ))*((4*ν*Z/(g : ℝ)+1)*(3*M)) :=
      mul_le_mul_of_nonneg_right hAc (by positivity)
    _ = _ := by dsimp only [M]; field_simp <;> ring

end
end B22BalancedMarkedRatioPositions

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedBoundaryMass

noncomputable section

open B22BalancedMarkedPositionCuts B22BalancedMarkedRanges B22BalancedMarkedCutoffGuards
open B22BalancedMarkedRecordPool B22BalancedMarkedLeftRecords B22BalancedMarkedCoefficients
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem log_strip_to_divisor_strip {a d ν : ℝ} (ha : 0< a) (hd : 0< d) (hν : ν≤1)
    (h : |Real.log a-Real.log d|≤ ν) : |a-d|≤(2*ν)*d := by
  let t := Real.log a-Real.log d
  have ht : ‖(t:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact h.trans hν
  have ht' := Complex.norm_exp_sub_one_le ht
  rw [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at ht'
  have hexp : Real.exp t=a/d := by
    dsimp only [t]
    rw [← Real.log_div ha.ne' hd.ne',Real.exp_log (div_pos ha hd)]
  rw [hexp,show a/d-1=(a-d)/d by field_simp,abs_div,abs_of_pos hd] at ht'
  exact (div_le_iff₀ hd).mp (ht'.trans (mul_le_mul_of_nonneg_left h (by norm_num)))

def logDivisorPositions (n d : ℕ) (ν : ℝ) : Finset ℕ :=
  divisorPositions n (posDivisorStrip n (d:ℝ) (2*ν))

theorem logDivisorPositions_card (n d : ℕ) (hd : 0< d) {ν : ℝ}
    (hν : 0≤ ν) (hν' : ν≤1/4) :
    ((logDivisorPositions n d ν).card:ℝ)≤2*(n:ℝ)*(8*ν+2/(d:ℝ)) := by
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hF := divisorPositions_card n (posDivisorStrip n (d:ℝ) (2*ν))
    (fun a ha => (mem_Ioc.mp (mem_filter.mp ha).1).1)
  have h := posDivisorStrip_mass n hd' (by positivity : 0≤2*ν) (by linarith : 2*ν≤1/2)
  exact hF.trans (mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (by positivity))

theorem mem_logDivisorPositions_of_boundary {n a d x : ℕ} {ν : ℝ}
    (ha : 0< a) (hd : 0< d) (haN : a≤ n) (hν : ν≤1/4)
    (hx : x∈Ioo 0 n) (hD : a∣x ∨ a∣n-x)
    (h : |Real.log (a:ℝ)-Real.log (d:ℝ)|≤ ν) :
    x∈logDivisorPositions n d ν := by
  have ha' : (0:ℝ)< a := by exact_mod_cast ha
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hF : a∈posDivisorStrip n (d:ℝ) (2*ν) :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,haN⟩,log_strip_to_divisor_strip ha' hd' (by linarith) h⟩
  exact mem_filter.mpr ⟨hx,hD.imp (fun h => ⟨a,hF,h⟩) (fun h => ⟨a,hF,h⟩)⟩

theorem two_ratio_thresholds {t κ ν : ℝ} (h : |(|t|)-κ|≤ ν) :
    |t-κ|≤ ν ∨ |t+κ|≤ ν := by
  by_cases ht : 0≤ t
  · rw [abs_of_nonneg ht] at h
    exact Or.inl h
  · rw [abs_of_nonpos (le_of_not_ge ht),show -t-κ=-(t+κ) by ring,abs_neg] at h
    exact Or.inr h

theorem inactive_cutoff_dvd {ε : ℝ} {n P : ℕ} {I : Finset ℕ} :
    inactiveCutoffProduct ε n P I ∣ P :=
  (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd P)

theorem truncated_record_divides_left {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (u : ℕ) {l : LeftFactors} (hP : l.inactiveProduct∣l.shortRemainder)
    (hh : l.cutoffDivisor∣l.shortRemainder/l.inactiveProduct) :
    leftTruncatedDivisor J u l∣leftShortProduct u l := by
  have hD : inactiveCutoffProduct ε n l.inactiveProduct (J.cutoffPart \ J.active)*l.cutoffDivisor ∣ l.shortRemainder := by
    have he := mul_dvd_mul (inactive_cutoff_dvd (ε := ε) (n := n) (P := l.inactiveProduct)
      (I := J.cutoffPart \ J.active)) hh
    exact (Nat.mul_div_cancel' hP) ▸ he
  have hU : (if J.active⊆ J.cutoffPart then u else 1)∣u := by split_ifs <;> simp
  unfold leftTruncatedDivisor leftShortProduct
  rw [mul_assoc]
  exact mul_dvd_mul hU hD

theorem complement_record_divides_right (m : ℕ) (r : RightFactors) :
    rightComplementDivisor m r∣rightShortProduct m r := by
  unfold rightComplementDivisor rightShortProduct
  rw [mul_right_comm]
  exact dvd_mul_right _ _

end
end B22BalancedMarkedBoundaryMass

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedFullRatioStrip

noncomputable section

open B22BalancedMarkedRatioPositions B22BalancedMarkedBoundaryMass B22BalancedMarkedRanges
open B22BalancedOriginalAffine B22BalancedWideSumScales
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def targetPrimeRange (n : ℕ) : Finset ℕ := (Ioc 0 n).filter Nat.Prime

def fullRatioStrip (n : ℕ) (i : ℕ × ℕ) (ν κ : ℝ) : Finset ℕ :=
  (n.divisors.filter (fun g => g≤2*(2:ℕ)^i.1)).biUnion fun g =>
    ratioPositions n g (markedShortWindow n i.1) (markedShortWindow n i.2)
      (targetPrimeRange n) (targetPrimeRange n) ν κ

theorem markedShortWindow_scale {n i a : ℕ} (ha : a∈markedShortWindow n i) :
    (2:ℕ)^i≤ a ∧ a≤2*(2:ℕ)^i ∧ a≤ shortUpper n := by
  have ha₀ : 0< a := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
  obtain ⟨hI,hlog⟩ := (markedShortWindow_iff ha₀).mp ha
  have h := (logIndex_eq_pow_window ha₀ i).mp hlog
  exact ⟨h.1,by simpa only [pow_succ,mul_comm (2:ℕ)] using h.2.le,(mem_Ioc.mp hI).2⟩

theorem mem_fullRatioStrip {n a b p q : ℕ} {i : ℕ × ℕ} {ν κ : ℝ}
    (ha : a∈markedShortWindow n i.1) (hb : b∈markedShortWindow n i.2)
    (hp : p∈targetPrimeRange n) (hq : q∈targetPrimeRange n)
    (h : a*p+b*q=n) (hn : 0< n)
    (hRatio : |Real.log ((a:ℝ)/(b:ℝ))-κ|≤ ν) : a*p∈fullRatioStrip n i ν κ := by
  let g := a.gcd b
  have hd₁ : g∣a := Nat.gcd_dvd_left _ _
  have hd₂ : g∣b := Nat.gcd_dvd_right _ _
  have hd : g∣n := h ▸ dvd_add (hd₁.trans (dvd_mul_right _ _)) (hd₂.trans (dvd_mul_right _ _))
  have ha₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
  have hg : g≤2*(2:ℕ)^i.1 := (Nat.le_of_dvd ha₀ hd₁).trans (markedShortWindow_scale ha).2.1
  exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,hg⟩,
    mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hd₁⟩,mem_biUnion.mpr
      ⟨b,mem_filter.mpr ⟨hb,rfl,hRatio⟩,mem_image.mpr
        ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,h⟩,rfl⟩⟩⟩⟩

private theorem reciprocal_divisor_sum_le_logScale {n : ℕ} (hn : 0< n) :
    (∑ d ∈ n.divisors, (1:ℝ)/(d:ℝ))≤ logScale n := by
  have hSub : n.divisors⊆ Icc 1 n := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  simp_rw [one_div]
  exact (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)).trans h

theorem fullRatioStrip_card :
    ∃ C > (0:ℝ), ∀ n : ℕ, 1≤ n → ∀ i : ℕ × ℕ, ∀ ν κ : ℝ, 0≤ ν →
      (markedShortWindow n i.1).Nonempty → (markedShortWindow n i.2).Nonempty →
      ((fullRatioStrip n i ν κ).card:ℝ)≤48*ν*(n:ℝ)*logScale n+C*(n:ℝ)^(4/5 : ℝ) := by
  obtain ⟨C,hC,hτ⟩ := card_divisors_le_rpow (show (0:ℝ)<1/100 by norm_num)
  refine ⟨24*C,by positivity,fun n hn i ν κ hν hA hB => ?_⟩
  let A := (2:ℕ)^i.1
  let B := (2:ℕ)^i.2
  let S := markedShortWindow n i.1
  let T := markedShortWindow n i.2
  let U := n.divisors.filter (fun g => g≤2*A)
  let x : ℝ := n
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx₀ := zero_lt_one.trans_le hx
  have hA₀ : (0:ℝ)< A := by dsimp only [A]; positivity
  have hB₀ : (0:ℝ)< B := by dsimp only [B]; positivity
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  have hQa : (A:ℝ)≤ x^(1/3 : ℝ) := by
    have h := markedShortWindow_scale ha
    exact (show (A:ℝ)≤ shortUpper n by exact_mod_cast h.1.trans h.2.2).trans (shortUpper_le_power n)
  have hQb : (B:ℝ)≤ x^(1/3 : ℝ) := by
    have h := markedShortWindow_scale hb
    exact (show (B:ℝ)≤ shortUpper n by exact_mod_cast h.1.trans h.2.2).trans (shortUpper_le_power n)
  have hAB : (A:ℝ)*(B:ℝ)≤ x := by
    refine (mul_le_mul hQa hQb hB₀.le (by positivity)).trans ?_
    rw [← Real.rpow_add hx₀]
    exact Real.rpow_le_self_of_one_le hx (by norm_num)
  have hb₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp hb).1
  have hbL := (mem_Ioc.mp ((markedShortWindow_iff hb₀).mp hb).1).1
  have hbPow : x^(1/4 : ℝ)<(b:ℝ) := (Nat.floor_lt (by positivity)).mp hbL
  have hBlo : x^(1/4 : ℝ)≤2*(B:ℝ) := hbPow.le.trans
    (by exact_mod_cast (markedShortWindow_scale hb).2.1)
  have hBiv : (B:ℝ)⁻¹≤2*x^(-1/4 : ℝ) := by
    have h' : x^(1/4 : ℝ)/2≤(B:ℝ) := (div_le_iff₀ (by norm_num)).mpr (by linarith only [hBlo])
    exact (inv_anti₀ (by positivity) h').trans_eq (by
      rw [show (-1/4 : ℝ)=-(1/4) by ring,Real.rpow_neg hx₀.le,inv_div,div_eq_mul_inv])
  have hPoint (g : ℕ) (hg : g∈U) :
      ((ratioPositions n g S T (targetPrimeRange n) (targetPrimeRange n) ν κ).card:ℝ)≤
        48*ν*x/(g:ℝ)+12*x/(B:ℝ) :=
    ratio_positions_gcd_bound (Nat.pos_of_mem_divisors (mem_filter.mp hg).1) _ _ _ _
      (fun p hp => (mem_filter.mp hp).2) (fun p hp => (mem_filter.mp hp).2)
      hA₀ hB₀ hν hAB (by exact_mod_cast (mem_filter.mp hg).2)
      (fun a ha => ⟨by exact_mod_cast (markedShortWindow_scale ha).1,by exact_mod_cast (markedShortWindow_scale ha).2.1⟩)
      (fun b hb => ⟨by exact_mod_cast (markedShortWindow_scale hb).1,by exact_mod_cast (markedShortWindow_scale hb).2.1⟩)
  have hR : (∑ g ∈ U, 1/(g:ℝ))≤ logScale n :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (reciprocal_divisor_sum_le_logScale hn)
  calc
    _ ≤ ∑ g ∈ U, ((ratioPositions n g S T (targetPrimeRange n) (targetPrimeRange n) ν κ).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ g ∈ U, (48*ν*x/(g:ℝ)+12*x/(B:ℝ)) := sum_le_sum hPoint
    _ = (48*ν*x)*(∑ g ∈ U, 1/(g:ℝ))+(U.card:ℝ)*(12*x/(B:ℝ)) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun g _ => by ring
    _ ≤ 48*ν*x*logScale n+(C*x^(1/100 : ℝ))*(12*x*(2*x^(-1/4 : ℝ))) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hR (by positivity))
      rw [div_eq_mul_inv]
      exact mul_le_mul
        ((show (U.card:ℝ)≤ n.divisors.card by exact_mod_cast card_filter_le _ _).trans (hτ n (by omega)))
        (mul_le_mul_of_nonneg_left hBiv (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by
      apply add_le_add_right
      rw [show (C*x^(1/100 : ℝ))*(12*x*(2*x^(-1/4 : ℝ))) =
        (24*C)*(x^(1/100 : ℝ)*x*x^(-1/4 : ℝ)) by ring]
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)

end
end B22BalancedMarkedFullRatioStrip

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedExceptions

noncomputable section

open B22BalancedMarkedRectangularCover B22BalancedMarkedReindex B22BalancedMarkedRectangleTerms
open B22BalancedMarkedCoverBalance B22BalancedMarkedOriginalRecords B22BalancedMarkedRecordPool
open B22BalancedMarkedCoefficients B22BalancedMarkedRightExpansion B22BalancedMarkedRanges
open B22BalancedMarkedPositionCuts B22BalancedMarkedBoundaryMass B22BalancedMarkedSquareError
open B22BalancedMarkedFullRatioStrip B22BalancedMarkedCutoffGuards B22BalancedExpandedPositionMass
open B22BalancedRoughTarget ErdosStraus.PrimeEstimates.Mertens
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def endpointPositions (n : ℕ) (δ : ℝ) : Finset ℕ :=
  (Ioo 0 n).filter (fun x => (x:ℝ)< δ*(n:ℝ) ∨ (n-x:ℕ)< δ*(n:ℝ))

def commonLargePrimePositions (n : ℕ) : Finset ℕ :=
  divisorPositions n (n.primeFactors.filter (fun p => Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))<(p:ℝ)))

def markedComparisonCenters (n : ℕ) (i : ℕ × ℕ) : Finset ℕ :=
  {markShortLo n i.1,markShortHi n i.1,markShortLo n i.2,markShortHi n i.2,cutoff n}

def allMarkedDivisorStrips (n : ℕ) (i : ℕ × ℕ) (ν : ℝ) : Finset ℕ :=
  (markedComparisonCenters n i).biUnion (fun d => logDivisorPositions n d ν)

def markedBadPositions (ε : ℝ) (n : ℕ) (i : ℕ × ℕ) (δ E B : ℝ) : Finset ℕ :=
  let L := Real.log (n:ℝ)
  let κ := (logScale n)^(3/50 : ℝ)
  (Ioo 0 n) ∩
    (endpointPositions n δ ∪
      divisorPositions n (largeSmoothDivisors n (L^(3/4 : ℝ)) (L^(9/10 : ℝ))) ∪
      commonLargePrimePositions n ∪
      (largeCoefficientPositions n B).image (fun x => n-x) ∪
      squarePositions n ⌊Real.exp (L^(ε/8))⌋₊ ∪
      allMarkedDivisorStrips n i (2*E) ∪ fullRatioStrip n i (2*E) κ ∪ fullRatioStrip n i (2*E) (-κ))

theorem badSquare_covers_original {ε : ℝ} {n a x : ℕ}
    (hx : x∈Ioo 0 n) (hA : a∣x) (h : ¬noLargePrimeSquare ε n a) :
    x∈squarePositions n ⌊Real.exp ((Real.log (n:ℝ))^(ε/8))⌋₊ := by
  by_contra hh
  apply h
  intro p _ hp hpD
  exact hh (mem_filter.mpr ⟨hx,p,(Nat.floor_lt (Real.exp_nonneg _)).mpr hp,hpD.trans hA⟩)

private theorem smooth_outlier_covers_position {ε : ℝ} {k n : ℕ} {side : Bool}
    {r : RightFactors} (hr : r∈markedRightPool ε k n side)
    {x : ℕ} (hx : x∈Ioo 0 n) (hD : r.smoothDivisor∣n-x) (h : ¬allowedSmoothRecord n r) :
    x∈divisorPositions n (largeSmoothDivisors n ((Real.log (n:ℝ))^(3/4 : ℝ)) ((Real.log (n:ℝ))^(9/10 : ℝ))) := by
  obtain ⟨hBound,_,_,_,hS,_⟩ := mem_filter.mp hr
  have hd := (boundedRightFactors_iff n r).mp hBound
  have hd₀ := (mem_Ioc.mp hd.1).1
  have hg : r.smoothDivisor∈Nat.factoredNumbers (forbiddenPrimes ((Real.log (n:ℝ))^(3/4 : ℝ)) 1) := by
    apply Nat.mem_factoredNumbers.mpr
    refine ⟨hd₀.ne',?_⟩
    intro p hp
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hdp := Nat.dvd_of_mem_primeFactorsList hp
    exact mem_union.mpr (Or.inl (mem_primesUpTo.mpr
      ⟨hPrime,hS p (Nat.mem_primeFactors.mpr ⟨hPrime,hdp,hd₀.ne'⟩)⟩))
  have hLarge : Real.exp ((Real.log (n:ℝ))^(9/10 : ℝ))<(r.smoothDivisor:ℝ) := lt_of_not_ge h
  exact mem_filter.mpr ⟨hx,Or.inr ⟨r.smoothDivisor,mem_filter.mpr ⟨hd.1,hLarge,hg⟩,hD⟩⟩

private theorem common_prime_covers_position {n m x : ℕ} (hn : 0< n) (hm : 0< m)
    (hx : x∈Ioo 0 n) (hd : m∣n-x)
    (hR : roughPart ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊ m) (hc : ¬m.Coprime n) :
    x∈commonLargePrimePositions n := by
  by_contra h
  apply hc
  apply Nat.coprime_of_dvd
  intro p hp hm' hn'
  have hp' : Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))<(p:ℝ) :=
    (Nat.floor_lt (Real.exp_nonneg _)).mp (hR p (Nat.mem_primeFactors.mpr ⟨hp,hm',hm.ne'⟩))
  have hF : p∈n.primeFactors.filter (fun p : ℕ => Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))<(p:ℝ)) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hn',hn.ne'⟩,hp'⟩
  exact h (mem_filter.mpr ⟨hx,Or.inr ⟨p,hF,hm'.trans hd⟩⟩)

private theorem envelope_outlier_covers_position {n x v : ℕ} {B Cβ : ℝ}
    (hn : 0< n) (hx : x∈Ioo 0 n) (hd : v∣n-x)
    (hCap : Real.log (n:ℝ)*((logScale n)^B)^2≤(Real.log (n:ℝ))^Cβ)
    (h : (Real.log (n:ℝ))^Cβ< Real.log (n:ℝ)*(v.divisors.card:ℝ)^2) :
    x∈(largeCoefficientPositions n B).image (fun x => n-x) := by
  obtain ⟨hx₀,hxN⟩ := mem_Ioo.mp hx
  have hy₀ : 0< n-x := Nat.sub_pos_of_lt hxN
  have hyv : (v.divisors.card:ℝ)≤((n-x).divisors.card:ℝ) := by
    exact_mod_cast card_le_card (show v.divisors⊆(n-x).divisors from
      fun d hd' => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd').trans hd,hy₀.ne'⟩)
  have hgt : (logScale n)^B<((n-x).divisors.card:ℝ) := by
    by_contra! hh
    have hb : Real.log (n:ℝ)*(v.divisors.card:ℝ)^2≤(Real.log (n:ℝ))^Cβ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hyv.trans hh) _)
        (Real.log_natCast_nonneg _)).trans hCap
    exact not_lt_of_ge hb h
  exact mem_image.mpr ⟨n-x,mem_filter.mpr ⟨mem_Ioo.mpr ⟨hy₀,by omega⟩,hgt⟩,by omega⟩

set_option maxHeartbeats 6400000 in
theorem exceptionalRecord_mem_badPositions {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (i : ℕ × ℕ) (side : Bool) {δ Cβ E B : ℝ} (z : PairRecord)
    (hn : 0< n) (hE : 2*E≤1/4) (hCap : Real.log (n:ℝ)*((logScale n)^B)^2≤(Real.log (n:ℝ))^Cβ)
    (hl₀ : 0< markShortLo n i.1) (hl₁ : 0< markShortHi n i.1)
    (hr₀ : 0< markShortLo n i.2) (hr₁ : 0< markShortHi n i.2) (hU : 0< cutoff n)
    (hz : z∈allCandidateRecords J side) (hT : leftPhysical z+rightPhysical z=n)
    (hBad : exceptionalRecord J i δ Cβ E z) :
    leftPhysical z∈markedBadPositions ε n i δ E B := by
  rcases z with ⟨⟨u,l⟩,⟨m,r⟩⟩
  let x := leftPhysical ((u,l),(m,r))
  let a := leftShortProduct u l
  let b := rightShortProduct m r
  let d := leftTruncatedDivisor J u l
  let c := rightComplementDivisor m r
  obtain ⟨⟨hu,hl⟩,⟨hm,hr⟩⟩ := (mem_product.mp hz).imp mem_product.mp mem_product.mp
  have hLpool := mem_filter.mp hl
  have hRpool := mem_filter.mp hr
  have hU₀ := (mem_Ioc.mp (mem_filter.mp hu).1).1
  have hM₀ := (mem_Ioc.mp (mem_filter.mp hm).1).1
  have hP := (boundedLeftFactors_iff n l).mp hLpool.1
  have hR := (boundedRightFactors_iff n r).mp hRpool.1
  have ha₀ : 0< a := Nat.mul_pos hU₀ (mem_Ioc.mp hP.1).1
  have hb₀ : 0< b := Nat.mul_pos (Nat.mul_pos (mem_Ioc.mp hR.1).1 (mem_Ioc.mp hR.2.1).1) hM₀
  have hLeft : x=a*l.longPrime := by dsimp only [x,a,leftPhysical,leftKey,leftShortProduct]; ring
  have hRight : rightPhysical ((u,l),(m,r))=b*r.longPrime := by dsimp only [b,rightPhysical,rightKey,rightShortProduct]; ring
  have hx₀ : 0< x := by rw [hLeft]; exact Nat.mul_pos ha₀ (mem_Ioc.mp hP.2.1).1
  have hy₀ : 0< rightPhysical ((u,l),(m,r)) := by rw [hRight]; exact Nat.mul_pos hb₀ (mem_Ioc.mp hR.2.2).1
  have hT' : x+rightPhysical ((u,l),(m,r))=n := hT
  have hxN : x< n := by omega
  have hY : rightPhysical ((u,l),(m,r))=n-x := by omega
  have hx : x∈Ioo 0 n := mem_Ioo.mpr ⟨hx₀,hxN⟩
  have hAX : a∣x := hLeft.symm ▸ dvd_mul_right _ _
  have hBY : b∣n-x := (hRight.symm.trans hY) ▸ dvd_mul_right _ _
  have hmY : m∣n-x := hY ▸ dvd_mul_right _ _
  have hvY : rightKey r∣n-x := hY ▸ dvd_mul_left _ _
  have hdY : r.smoothDivisor∣n-x := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans hBY
  obtain ⟨_,_,_,_,hD,hH,_⟩ := hLpool.2
  have hDX : d∣x := (truncated_record_divides_left J u hD hH).trans hAX
  have hcY : c∣n-x := (complement_record_divides_right m r).trans hBY
  have hd₀ : 0< d := by
    dsimp only [d,leftTruncatedDivisor]
    have hh : 0<(if J.active⊆J.cutoffPart then u else 1) := by split_ifs <;> positivity
    exact Nat.mul_pos (Nat.mul_pos hh (prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)) (mem_Ioc.mp hP.2.2.2).1
  have hc₀ : 0< c := Nat.mul_pos (mem_Ioc.mp hR.1).1 hM₀
  let L := Real.log (n:ℝ)
  let κ := (logScale n)^(3/50 : ℝ)
  have goodUnion : x∈Ioo 0 n := hx
  change x∈markedBadPositions ε n i δ E B
  unfold markedBadPositions
  refine mem_inter.mpr ⟨hx,?_⟩
  simp only [mem_union]
  rcases hBad with hBulk | hSmooth | hCommon | hCoef | hSq | ⟨hSharp,hThin⟩
  · have hEnd : x∈endpointPositions n δ := by
      apply mem_filter.mpr
      refine ⟨hx,?_⟩
      unfold bulkRecord at hBulk
      rw [hY] at hBulk
      by_cases h : δ*(n:ℝ)≤(n-x:ℕ)
      · have h' := lt_of_not_ge (fun h' => hBulk ⟨h,h'⟩)
        left
        have hC : (x:ℝ)+(n-x:ℕ)=n := by exact_mod_cast Nat.add_sub_of_le hxN.le
        linarith only [h',hC]
      · exact Or.inr (lt_of_not_ge h)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hEnd))))))
  · have h := smooth_outlier_covers_position hr hx hdY hSmooth
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · have h := common_prime_covers_position hn hM₀ hx hmY (mem_filter.mp hm).2 hCommon
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · have hneg : L^Cβ< L*((rightKey r).divisors.card:ℝ)^2 := lt_of_not_ge hCoef
    have h := envelope_outlier_covers_position hn hx hvY hCap hneg
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · have h := badSquare_covers_original hx hAX hSq
    exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · have haN := (Nat.le_of_dvd hx₀ hAX).trans hxN.le
    have hy' : 0< n-x := hY ▸ hy₀
    have hbN := (Nat.le_of_dvd hy' hBY).trans (Nat.sub_le _ _)
    have hdN := (Nat.le_of_dvd hx₀ hDX).trans hxN.le
    have hcN := (Nat.le_of_dvd hy' hcY).trans (Nat.sub_le _ _)
    have haWin : a∈markedShortWindow n i.1 := hSharp.1
    have hbWin : b∈markedShortWindow n i.2 := hSharp.2.1
    have hpL : l.longPrime∈targetPrimeRange n := mem_filter.mpr ⟨hP.2.1,hLpool.2.2.1⟩
    have hpR : r.longPrime∈targetPrimeRange n := mem_filter.mpr ⟨hR.2.2,hRpool.2.2.1⟩
    have hEq : a*l.longPrime+b*r.longPrime=n := by rw [← hLeft,← hRight]; exact hT'
    unfold markedThresholdStrip recordBoundaries exactRecordReadings at hThin
    rcases hThin with h | h | h | h | h | h | h
    · have hF := mem_logDivisorPositions_of_boundary ha₀ hl₀ haN hE hx (Or.inl hAX) h
      have hh : x∈allMarkedDivisorStrips n i (2*E) := mem_biUnion.mpr ⟨_,by simp [markedComparisonCenters],hF⟩
      exact Or.inl (Or.inl (Or.inr hh))
    · have hF := mem_logDivisorPositions_of_boundary ha₀ hl₁ haN hE hx (Or.inl hAX) h
      have hh : x∈allMarkedDivisorStrips n i (2*E) := mem_biUnion.mpr ⟨_,by simp [markedComparisonCenters],hF⟩
      exact Or.inl (Or.inl (Or.inr hh))
    · have hF := mem_logDivisorPositions_of_boundary hb₀ hr₀ hbN hE hx (Or.inr hBY) h
      have hh : x∈allMarkedDivisorStrips n i (2*E) := mem_biUnion.mpr ⟨_,by simp [markedComparisonCenters],hF⟩
      exact Or.inl (Or.inl (Or.inr hh))
    · have hF := mem_logDivisorPositions_of_boundary hb₀ hr₁ hbN hE hx (Or.inr hBY) h
      have hh : x∈allMarkedDivisorStrips n i (2*E) := mem_biUnion.mpr ⟨_,by simp [markedComparisonCenters],hF⟩
      exact Or.inl (Or.inl (Or.inr hh))
    · have ha' : (0:ℝ)< a := by exact_mod_cast ha₀
      have hb' : (0:ℝ)< b := by exact_mod_cast hb₀
      have h' := two_ratio_thresholds h
      rw [← Real.log_div ha'.ne' hb'.ne'] at h'
      rcases h' with hh | hh
      · have hh' : x∈fullRatioStrip n i (2*E) κ := hLeft.symm ▸
          mem_fullRatioStrip haWin hbWin hpL hpR hEq hn hh
        exact Or.inl (Or.inr hh')
      · rw [← sub_neg_eq_add] at hh
        have hh' : x∈fullRatioStrip n i (2*E) (-κ) := hLeft.symm ▸
          mem_fullRatioStrip haWin hbWin hpL hpR hEq hn hh
        exact Or.inr hh'
    · have hF := mem_logDivisorPositions_of_boundary hd₀ hU hdN hE hx (Or.inl hDX) h
      have hh : x∈allMarkedDivisorStrips n i (2*E) := mem_biUnion.mpr ⟨_,by simp [markedComparisonCenters],hF⟩
      exact Or.inl (Or.inl (Or.inr hh))
    · have hF := mem_logDivisorPositions_of_boundary hc₀ hU hcN hE hx (Or.inr hcY) h
      have hh : x∈allMarkedDivisorStrips n i (2*E) := mem_biUnion.mpr ⟨_,by simp [markedComparisonCenters],hF⟩
      exact Or.inl (Or.inl (Or.inr hh))

end
end B22BalancedMarkedExceptions

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedMarkedScaleBudgets

noncomputable section

open B22BalancedMarkedRectangularCover B22BalancedMarkedReindex
open B22BalancedMarkedRecordPool B22BalancedMarkedRanges B22BalancedMarkedCoefficients
open B22BalancedMarkedGrid B22BalancedWideSumScales
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem log_power_eventually_below_rpow {a : ℝ} (ha : 0< a) (b C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(Real.log (n:ℝ))^b≤(n:ℝ)^a := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hT := (tendsto_exp_mul_div_rpow_atTop b a ha).comp hL
  filter_upwards [hT.eventually (eventually_ge_atTop C),eventually_ge_atTop (2:ℕ)] with n h hn
  have hn' : (1:ℝ)< n := by exact_mod_cast (show 1< n by omega)
  have hL' := Real.log_pos hn'
  change C≤ Real.exp (a*Real.log (n:ℝ))/(Real.log (n:ℝ))^b at h
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hn')]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hL' _)).mp (by simpa only [mul_comm a] using h)

theorem log_power_eventually_below_stretched_exp {ρ : ℝ} (hρ : 0< ρ) (b C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(Real.log (n:ℝ))^b≤ Real.exp ((Real.log (n:ℝ))^ρ) := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hT := (tendsto_exp_div_rpow_atTop (b/ρ)).comp ((tendsto_rpow_atTop hρ).comp hL)
  filter_upwards [hT.eventually (eventually_ge_atTop C),eventually_ge_atTop (2:ℕ)] with n h hn
  have hL' := Real.log_pos (by exact_mod_cast (show 1< n by omega) : (1:ℝ)< n)
  change C≤ Real.exp ((Real.log (n:ℝ))^ρ)/((Real.log (n:ℝ))^ρ)^(b/ρ) at h
  rw [← Real.rpow_mul hL'.le,show ρ*(b/ρ)=b by field_simp] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hL' _)).mp h

theorem stretched_exp_inverse_beats_logs {ρ : ℝ} (hρ : 0< ρ) (b c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (n:ℝ))^b*Real.exp (-((Real.log (n:ℝ))^ρ))≤(Real.log (n:ℝ))^(-c) := by
  filter_upwards [log_power_eventually_below_stretched_exp hρ (b+c) 1,eventually_ge_atTop (2:ℕ)] with n h hn
  let L := Real.log (n:ℝ)
  have hL := Real.log_pos (by exact_mod_cast (show 1< n by omega) : (1:ℝ)< n)
  have hh : L^(b+c)≤ Real.exp (L^ρ) := by simpa only [one_mul] using h
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hL.le (-c))
  rw [← Real.rpow_add hL,show -c+(b+c)=b by ring] at h
  exact h

theorem usable_records_eventual_rectangle_height {ε E ρ Cβ : ℝ} (hE : 0< E) (hρ : 0< ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool),
      let η := (Real.log (n:ℝ))^(-ρ)
      let δ := (Real.log (n:ℝ))^(-E)
      let σ := 8*η
      Real.exp η≤2 →
      ∀ z ∈ usableExpandedBin J i side δ Cβ,
        (n:ℝ)^(1/100 : ℝ)≤(logCellEndpoint η (logCell η z.2.1):ℝ) ∧
        (n:ℝ)^(1/100 : ℝ)≤(logCellEndpoint η (logCell η (rightKey z.2.2)):ℝ) ∧
        4≤ σ*(logCellEndpoint η (logCell η z.2.1):ℝ) ∧
        4≤ σ*(logCellEndpoint η (logCell η (rightKey z.2.2)):ℝ) := by
  have h₁ := log_power_eventually_below_rpow (show (0:ℝ)<1/32 by norm_num) ρ 4
  have h₂ := log_power_eventually_below_rpow (show (0:ℝ)<1-1/3-1/32 by norm_num) E 1
  have h₃ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32-1/100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (4:ℝ))
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h₁,h₂,h₃,hL.eventually (eventually_ge_atTop (1:ℝ)),
    complement_rough_power_margin,eventually_ge_atTop (2:ℕ)] with n h₁ h₂ h₃ hL hR hn
  intro k J i side η δ σ he z hz
  let x : ℝ := n
  let L := Real.log x
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast (show 1≤ n by omega)
  have hx' := zero_lt_one.trans_le hx
  have hL₀ : 0< L := zero_lt_one.trans_le hL
  have hη : 0< η := by dsimp only [η]; positivity
  have hσ : 0< σ := by dsimp only [σ]; positivity
  obtain ⟨hOld,hBulk,hS,_,_⟩ := mem_filter.mp hz
  obtain ⟨_,_,hSharp,_⟩ := mem_filter.mp hOld
  have hRight := (mem_product.mp (mem_product.mp (mem_filter.mp hOld).1).2).2
  obtain ⟨hr,_,_,_,_⟩ := mem_filter.mp hRight
  obtain ⟨hs,hb,_⟩ := (boundedRightFactors_iff n z.2.2).mp hr
  have hm := hR z.2.2.smoothDivisor z.2.1 hS hSharp.2.2.2.2
  have hm₀ : (0:ℝ)< z.2.1 := (Real.rpow_pos_of_pos hx' _).trans hm
  have hmN : (z.2.1:ℝ)≤ x^(1/3 : ℝ) := by
    have hsm : 0< z.2.2.smoothDivisor*z.2.2.complementaryRemainder := Nat.mul_pos (mem_Ioc.mp hs).1 (mem_Ioc.mp hb).1
    have hb : rightShortProduct z.2.1 z.2.2≤ shortUpper n :=
      (mem_Ioc.mp hSharp.2.1).2.trans (min_le_left _ _)
    have hmD : z.2.1≤ rightShortProduct z.2.1 z.2.2 := Nat.le_mul_of_pos_left _ hsm
    exact (show (z.2.1:ℝ)≤ shortUpper n by exact_mod_cast hmD.trans hb).trans (shortUpper_le_power n)
  have hVX : x^(1/32 : ℝ)≤(rightKey z.2.2:ℝ) := by
    have hB : δ*x≤(z.2.1:ℝ)*(rightKey z.2.2:ℝ) := by
      simpa only [rightPhysical,Nat.cast_mul,x] using hBulk.1
    have hV : x^(1/3 : ℝ)*x^(1/32 : ℝ)≤ δ*x := by
      have hh : L^E≤ x^(1-1/3-1/32 : ℝ) := by simpa only [one_mul] using h₂
      have heq : δ*x=x/L^E := by
        dsimp only [δ]
        rw [Real.rpow_neg hL₀.le,div_eq_mul_inv,mul_comm]
      rw [heq,← Real.rpow_add hx',le_div_iff₀ (Real.rpow_pos_of_pos hL₀ _)]
      calc
        _ ≤ x^((1/3 : ℝ)+1/32)*x^(1-1/3-1/32 : ℝ) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = x := by rw [← Real.rpow_add hx']; norm_num
    have hcast : (0:ℝ)≤ rightKey z.2.2 := Nat.cast_nonneg _
    exact (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hx' (1/3 : ℝ))).mp
      (hV.trans (hB.trans (mul_le_mul_of_nonneg_right hmN hcast)))
  have hHeight {a : ℕ} (ha : x^(1/32 : ℝ)≤(a:ℝ)) :
      x^(1/100 : ℝ)≤(logCellEndpoint η (logCell η a):ℝ) ∧ 4≤ σ*(logCellEndpoint η (logCell η a):ℝ) := by
    have ha₀ : 0< a := by exact_mod_cast (Real.rpow_pos_of_pos hx' _).trans_le ha
    have hA' : 4*x^(1/100 : ℝ)≤ x^(1/32 : ℝ) := by
      have h₃' : 4≤ x^(1/32-1/100 : ℝ) := h₃
      refine (mul_le_mul_of_nonneg_right h₃' (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hx']
      norm_num
    have hL' : 1≤ L^ρ := Real.one_le_rpow hL hρ.le
    have hExp : 1≤ x^(1/100 : ℝ) := Real.one_le_rpow hx (by norm_num)
    have h₁' : 4*L^ρ≤ x^(1/32 : ℝ) := h₁
    have hLowA := logarithmicCell_lower_height hη he ha₀
      (show 2*(x^(1/100 : ℝ)+1)≤(a:ℝ) from (by linarith only [hExp] :
        2*(x^(1/100 : ℝ)+1)≤4*x^(1/100 : ℝ)).trans (hA'.trans ha))
    have hLowL := logarithmicCell_lower_height hη he ha₀
      (show 2*(L^ρ+1)≤(a:ℝ) from (by linarith only [hL'] : 2*(L^ρ+1)≤4*L^ρ).trans (h₁'.trans ha))
    refine ⟨hLowA,?_⟩
    have heq : σ*L^ρ=8 := by
      dsimp only [σ,η]
      rw [mul_assoc,← Real.rpow_add hL₀,neg_add_cancel,Real.rpow_zero,mul_one]
    have hBound := mul_le_mul_of_nonneg_left hLowL hσ.le
    linarith only [hBound,heq]
  have hM' := hHeight hm.le
  have hV' := hHeight hVX
  exact ⟨hM'.1,hV'.1,hM'.2,hV'.2⟩

end
end B22BalancedMarkedScaleBudgets

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedMarkedParameters

noncomputable section

open B22BalancedMarkedScaleBudgets B22BalancedMarkedRanges
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def meshExponent (D : ℝ) : ℝ := 2*D+10
def bulkWidth (D : ℝ) (n : ℕ) : ℝ := (Real.log (n:ℝ))^(-D)
def meshWidth (D : ℝ) (n : ℕ) : ℝ := (Real.log (n:ℝ))^(-meshExponent D)
def motionWidth (D : ℝ) (n : ℕ) : ℝ := 8*meshWidth D n
def guardWidth (D : ℝ) (n : ℕ) : ℝ := 5*meshWidth D n+6*motionWidth D n/bulkWidth D n

structure MarkedScaleBounds (ε D : ℝ) (n : ℕ) : Prop where
  log_large : 2≤ Real.log (n:ℝ)
  δ_pos : 0< bulkWidth D n
  δ_le_one : bulkWidth D n≤1
  η_pos : 0< meshWidth D n
  σ_nonneg : 0≤ motionWidth D n
  σ_small : motionWidth D n≤bulkWidth D n/20
  η_exp_small : Real.exp (meshWidth D n)≤1+motionWidth D n/2
  η_exp_two : Real.exp (meshWidth D n)≤2
  active_lower : 2/bulkWidth D n≤Real.exp ((Real.log (n:ℝ))^(ε/8))/4
  E_nonneg : 0≤ guardWidth D n
  E_small : 2*guardWidth D n≤1/4
  E_mul_log : guardWidth D n*logScale n≤106*bulkWidth D n

theorem marked_scale_bounds_eventually {ε D : ℝ} (hε : 0< ε) (hD : 1≤ D) :
    ∀ᶠ n : ℕ in atTop, MarkedScaleBounds ε D n := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hS := log_power_eventually_below_stretched_exp (show 0< ε/8 by positivity) D 8
  filter_upwards [hL.eventually (eventually_ge_atTop (1000:ℝ)),hS] with n hL hS
  let L := Real.log (n:ℝ)
  let δ := bulkWidth D n
  let η := meshWidth D n
  let σ := motionWidth D n
  let E := guardWidth D n
  have hLarge : 1000≤ L := hL
  have hL₁ : 1≤ L := (by norm_num : (1:ℝ)≤1000).trans hLarge
  have hL₂ : 2≤ L := (by norm_num : (2:ℝ)≤1000).trans hLarge
  have hL₀ : 0< L := zero_lt_one.trans_le hL₁
  have hδ : 0< δ := Real.rpow_pos_of_pos hL₀ _
  have hη : 0< η := Real.rpow_pos_of_pos hL₀ _
  have hδ₁ : δ≤1 := by
    change L^(-D)≤1
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hL₁ (show -D≤0 by linarith))
  have hηδ : η/δ=L^(-D-10) := by
    change L^(-meshExponent D)/L^(-D)=_
    rw [← Real.rpow_sub hL₀]
    congr 1
    unfold meshExponent
    ring
  have hTiny : η/δ≤1/1000 := by
    rw [hηδ]
    calc
      _ ≤ L^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith)
      _ = 1/L := by rw [Real.rpow_neg_one,one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hL
  have hηle : η≤η/δ := (le_div_iff₀ hδ).mpr
    (mul_le_of_le_one_right hη.le hδ₁)
  have hη₁ : η≤1 := hηle.trans (hTiny.trans (by norm_num))
  have hσ : 0≤ σ := by dsimp only [σ,motionWidth]; positivity
  have hσδ : σ≤δ/20 := by
    have h : σ/δ≤1/20 := by
      change (8*η)/δ≤_
      rw [mul_div_assoc]
      linarith only [hTiny]
    linarith only [(div_le_iff₀ hδ).mp h]
  have hExp : Real.exp η≤1+σ/2 := by
    have hNorm : ‖(η:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]; exact hη₁
    have h := Complex.norm_exp_sub_one_le hNorm
    rw [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη] at h
    have h' := (abs_le.mp h).2
    change Real.exp η≤1+(8*η)/2
    linarith only [h',hη]
  have hExp' : Real.exp η≤2 := by linarith only [hExp,hσδ,hδ₁]
  have hActive : 2/δ≤Real.exp (L^(ε/8))/4 := by
    change 2/(L^(-D))≤_
    rw [Real.rpow_neg hL₀.le,div_inv_eq_mul,le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    nlinarith only [hS]
  have hEe : E=5*η+48*(η/δ) := by change 5*η+6*(8*η)/δ=_; ring
  have hE₀ : 0≤ E := by rw [hEe]; positivity
  have hE : E≤53*(η/δ) := by rw [hEe]; linarith only [hηle]
  have hEe' : 2*E≤1/4 := by linarith only [hE,hTiny]
  have hEg : E*logScale n≤106*δ := by
    have hQ : (η/δ)*L≤δ := by
      rw [hηδ]
      change L^(-D-10)*L≤L^(-D)
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀]
      exact Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith)
    have hLog : logScale n≤2*L := by unfold logScale; change 1+L≤2*L; linarith only [hL₁]
    calc
      _ ≤ (53*(η/δ))*(2*L) := mul_le_mul hE hLog (zero_le_one.trans (one_le_logScale n)) (by positivity)
      _ = 106*((η/δ)*L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by norm_num)
  exact ⟨hL₂,hδ,hδ₁,hη,hσ,hσδ,hExp,hExp',hActive,hE₀,hEe',hEg⟩

theorem logScale_le_twice_log {n : ℕ} (hL : 1≤ Real.log (n:ℝ)) :
    logScale n≤2*Real.log (n:ℝ) := by unfold logScale; linarith only [hL]

theorem left_right_coefficient_envelope {n : ℕ} {B : ℝ} (hB : 0≤ B) (hL : 2≤ Real.log (n:ℝ)) :
    Real.log (n:ℝ)*((logScale n)^B)^2 ≤ (Real.log (n:ℝ))^(1+4*B) := by
  let L := Real.log (n:ℝ)
  have hL₀ : 0< L := by linarith only [hL]
  have hLog : logScale n≤L^(2:ℝ) := by
    rw [Real.rpow_two]
    have hL₁ : 1≤ L := by linarith only [hL]
    exact (logScale_le_twice_log hL₁).trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hL hL₀.le)
  have hLog₀ : 0≤ logScale n := zero_le_one.trans (one_le_logScale _)
  have ht := Real.rpow_le_rpow hLog₀ hLog hB
  calc
    _ ≤ L*((L^(2:ℝ))^B)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hLog₀ _) ht _) hL₀.le
    _ = _ := by
      rw [← Real.rpow_mul hL₀.le,← Real.rpow_mul_natCast hL₀.le]
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀]
      push_cast
      congr 1
      ring

theorem floor_at_least_half {x : ℝ} (hx : 2≤ x) : x/2≤ (⌊x⌋₊:ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

theorem comparison_center_within {n : ℕ} (hn : 1≤ n) (hn₁ : 2≤(n:ℝ)^(1/16:ℝ))
    {i : ℕ} (hi : (markedShortWindow n i).Nonempty) :
    (n:ℝ)^(1/16:ℝ)/2≤ (markShortLo n i:ℝ) ∧ (n:ℝ)^(1/16:ℝ)/2≤ (markShortHi n i:ℝ) := by
  obtain ⟨a,ha⟩ := hi
  have hlo := (le_max_left (shortLower n) (2^i-1))
  have hlo' : cutoff n≤ shortLower n := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤ n) (by norm_num))
  have hcut : (n:ℝ)^(1/16:ℝ)/2≤ (cutoff n:ℝ) := floor_at_least_half hn₁
  have hc := hcut.trans (show (cutoff n:ℝ)≤ markShortLo n i by exact_mod_cast hlo'.trans hlo)
  have ha' := mem_Ioc.mp ha
  exact ⟨hc,hc.trans (by exact_mod_cast ha'.1.le.trans ha'.2)⟩

end
end B22BalancedMarkedParameters

end
