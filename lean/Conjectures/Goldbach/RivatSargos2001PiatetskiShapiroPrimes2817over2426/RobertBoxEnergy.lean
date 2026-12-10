import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SixthShared
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.CompensationTransfer

namespace RivatSargos2001
open Finset
noncomputable section

def rsPairProduct (p : ℕ × ℕ) : ℤ := (p.1:ℤ)*p.2

def rsPairDifference (p : ℕ × ℕ) : ℤ := (p.1:ℤ)-p.2

private theorem pair_size {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairBox N) :
    2*(N:ℤ) ≤ pairSum p ∧ (N:ℤ)^2 ≤ rsPairProduct p ∧ 0 ≤ pairPower 2 p ∧ pairPower 2 p ≤ 8*(N:ℤ)^2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
  obtain ⟨h3,h4⟩ := mem_Ioc.mp hb
  dsimp [pairSum,rsPairProduct,pairPower]
  refine ⟨by omega,?_,by positivity,?_⟩
  · rw [sq]
    exact_mod_cast Nat.mul_le_mul h1.le h3.le
  · have h5 := Nat.pow_le_pow_left h2 2
    have h6 := Nat.pow_le_pow_left h4 2
    zify at h5 h6
    nlinarith only [h5,h6]

/-- Simultaneous quadratic and quartic proximity bounds constrain the sum
    of a pair to seven consecutive integers and its squared difference to
    a window of radius eleven times the dyadic scale. -/
theorem rs_fourth_pair_geometry {N : ℕ} (hN : 0 < N) {p q : ℕ × ℕ}
    (hp : p ∈ pairBox N) (hq : q ∈ pairBox N)
    (h2 : |pairPower 2 p-pairPower 2 q| ≤ (N:ℤ))
    (h4 : |pairPower 4 p-pairPower 4 q| ≤ (N:ℤ)^3) :
    |pairSum p-pairSum q| ≤ 3 ∧ |(rsPairDifference p)^2-(rsPairDifference q)^2| ≤ 11*(N:ℤ) := by
  obtain ⟨ps,pp,pz,pu⟩ := pair_size hp
  obtain ⟨qs,qp,qz,qu⟩ := pair_size hq
  have hN' : 0 < (N:ℤ) := by exact_mod_cast hN
  have hprod : 2*((rsPairProduct p)^2-(rsPairProduct q)^2) =
      (pairPower 2 p-pairPower 2 q)*(pairPower 2 p+pairPower 2 q)-(pairPower 4 p-pairPower 4 q) := by
    unfold rsPairProduct pairPower; ring
  have hbis := abs_sub_le ((pairPower 2 p-pairPower 2 q)*(pairPower 2 p+pairPower 2 q)) (0:ℤ) (pairPower 4 p-pairPower 4 q)
  rw [← hprod,sub_zero,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_nonneg (add_nonneg pz qz)] at hbis
  have hlim := mul_le_mul h2 (show pairPower 2 p+pairPower 2 q ≤ 16*(N:ℤ)^2 by linarith)
    (add_nonneg pz qz) hN'.le
  have hlim2 : 2*|(rsPairProduct p)^2-(rsPairProduct q)^2| ≤ 17*(N:ℤ)^3 := by
    norm_num at hbis
    nlinarith only [hbis,hlim,h4]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ rsPairProduct p+rsPairProduct q by nlinarith only [pp,qp,sq_nonneg (N:ℤ)])] at hlim2
  have hcancel : |rsPairProduct p-rsPairProduct q| ≤ 5*(N:ℤ) := by
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_left (add_le_add pp qp) (abs_nonneg (rsPairProduct p-rsPairProduct q))
    have hh' := mul_lt_mul_of_pos_right hh (sq_pos_of_pos hN')
    nlinarith only [ht,hlim2,hh',show 0 ≤ (N:ℤ)^3 by positivity]
  have add_id : (pairSum p)^2-(pairSum q)^2 =
      (pairPower 2 p-pairPower 2 q)+2*(rsPairProduct p-rsPairProduct q) := by
    unfold pairSum pairPower rsPairProduct; ring
  have sub_id : (rsPairDifference p)^2-(rsPairDifference q)^2 =
      (pairPower 2 p-pairPower 2 q)-2*(rsPairProduct p-rsPairProduct q) := by
    unfold rsPairDifference pairPower rsPairProduct; ring
  have ha := abs_add_le (pairPower 2 p-pairPower 2 q) (2*(rsPairProduct p-rsPairProduct q))
  have hb := abs_sub (pairPower 2 p-pairPower 2 q) (2*(rsPairProduct p-rsPairProduct q))
  rw [← add_id,abs_mul] at ha
  rw [← sub_id,abs_mul] at hb
  norm_num at ha hb
  refine ⟨?_,by linarith only [hb,h2,hcancel]⟩
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ pairSum p+pairSum q by linarith)] at ha
  by_contra! hh
  have ht := mul_le_mul_of_nonneg_left (add_le_add ps qs) (abs_nonneg (pairSum p-pairSum q))
  have hh' := mul_lt_mul_of_pos_right hh hN'
  nlinarith only [ht,ha,h2,hcancel,hh',hN']

def rsFourthPartners (N : ℕ) (p : ℕ × ℕ) := (pairBox N).filter fun q =>
  |pairPower 2 p-pairPower 2 q| ≤ (N:ℤ) ∧ |pairPower 4 p-pairPower 4 q| ≤ (N:ℤ)^3

private theorem difference_window {c d N : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hN : 0 ≤ N)
    (h : |c^2-d^2| ≤ 11*N) : |c-d| ≤ (22*N)/(c+1) := by
  apply (Int.le_ediv_iff_mul_le (by omega : 0 < c+1)).mpr
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hc hd)] at h
  rcases eq_or_lt_of_le (add_nonneg hc hd) with hz | hz
  · have he : c = d := by omega
    rw [he,sub_self,abs_zero,zero_mul]
    omega
  · have ht := mul_le_mul_of_nonneg_left (show c+1 ≤ 2*(c+d) by omega) (abs_nonneg (c-d))
    linarith only [ht,h]

private def diffSize (p : ℕ × ℕ) := (rsPairDifference p).natAbs

theorem rs_fourth_partners_card {N : ℕ} (hN : 0 < N) {p : ℕ × ℕ} (hp : p ∈ pairBox N) :
    #(rsFourthPartners N p) ≤ 14*(2*(22*N/(diffSize p+1))+1) := by
  let c := diffSize p
  let r := 22*N/(c+1)
  let A := Icc (pairSum p - 3) (pairSum p + 3)
  let B := Icc ((c:ℤ)-r) ((c:ℤ)+r)
  let E := B ∪ B.image (fun z => -z)
  let code (q : ℕ × ℕ) := (pairSum q,rsPairDifference q)
  have hcod : Set.MapsTo code (rsFourthPartners N p) (↑(A ×ˢ E) : Set (ℤ × ℤ)) := by
    intro q hq
    obtain ⟨hbox,h2,h4⟩ := mem_filter.mp hq
    obtain ⟨hs,hd⟩ := rs_fourth_pair_geometry hN hp hbox h2 h4
    have hd' : abs (|rsPairDifference p|^2-|rsPairDifference q|^2) ≤ 11*(N:ℤ) := by simpa only [sq_abs] using hd
    have hw := difference_window (abs_nonneg _) (abs_nonneg _) (Int.natCast_nonneg N) hd'
    have he : (c:ℤ) = |rsPairDifference p| := Int.natCast_natAbs _
    have hr : (r:ℤ) = (22*(N:ℤ))/((c:ℤ)+1) := by dsimp only [r]; push_cast; rfl
    have hw' : abs ((c:ℤ)-|rsPairDifference q|) ≤ (r:ℤ) := by rw [hr,he]; exact hw
    have hqm : |rsPairDifference q| ∈ B := by
      apply mem_Icc.mpr
      have := abs_le.mp hw'
      omega
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ?_,?_⟩
    · have := abs_le.mp hs
      dsimp [code]; omega
    · change rsPairDifference q ∈ E
      rcases le_total 0 (rsPairDifference q) with h | h
      · exact mem_union_left _ (by simpa only [abs_of_nonneg h] using hqm)
      · apply mem_union_right _
        exact mem_image.mpr ⟨|rsPairDifference q|,hqm,by simp [abs_of_nonpos h]⟩
  have hin : Set.InjOn code (rsFourthPartners N p) := by
    intro q _ t _ he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [code,pairSum,rsPairDifference] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hA : #A=7 := by simp only [A,Int.card_Icc]; omega
  have hB : #B=2*r+1 := by simp only [B,Int.card_Icc]; omega
  have hE : #E ≤ 2*#B := by
    exact (card_union_le _ _).trans (by have h := card_image_le (s := B) (f := fun z => -z); omega)
  calc
    _ ≤ #(A ×ˢ E) := card_le_card_of_injOn code hcod hin
    _ ≤ 7*(2*(2*r+1)) := by rw [card_product,hA]; rw [hB] at hE; omega
    _ = _ := by dsimp only [r,c]; ring

private theorem diff_size_fiber (N c : ℕ) : #((pairBox N).filter fun p => diffSize p=c) ≤ 2*N := by
  let J := Ioc N (2*N)
  let B : Finset ℤ := {(c:ℤ),-(c:ℤ)}
  let code (p : ℕ × ℕ) := (p.1,rsPairDifference p)
  have hm : Set.MapsTo code ((pairBox N).filter fun p => diffSize p=c) (↑(J ×ˢ B) : Set (ℕ × ℤ)) := by
    intro p hp
    obtain ⟨hb,hc⟩ := mem_filter.mp hp
    have he : |rsPairDifference p| = (c:ℤ) := by rw [← hc]; exact (Int.natCast_natAbs _).symm
    apply mem_product.mpr
    refine ⟨(mem_product.mp hb).1,?_⟩
    change rsPairDifference p ∈ B
    simp only [B,mem_insert,mem_singleton]
    rcases le_total 0 (rsPairDifference p) with h | h
    · exact Or.inl (by simpa [abs_of_nonneg h] using he)
    · exact Or.inr (by rw [abs_of_nonpos h] at he; omega)
  have hi : Set.InjOn code ((pairBox N).filter fun p => diffSize p=c) := by
    intro p _ q _ he
    have h1 := congrArg (fun z : ℕ × ℤ => z.1) he
    change p.1=q.1 at h1
    have h2 := congrArg Prod.snd he
    dsimp [code,rsPairDifference] at h2
    exact Prod.ext h1 (by omega)
  have hJ : #J=N := by simp [J]; omega
  have hB : #B ≤ 2 := card_le_two
  calc
    _ ≤ #(J ×ˢ B) := card_le_card_of_injOn code hm hi
    _ ≤ _ := by rw [card_product,hJ,mul_comm]; exact Nat.mul_le_mul_right _ hB

/-- The number of four-tuples with the two natural frequency tolerances
    in the quadratic and quartic sums is bounded by N squared times a logarithm. -/
theorem rs_fourth_near_count {N : ℕ} (hN : 0 < N) :
    (∑ p ∈ pairBox N, (#(rsFourthPartners N p) : ℝ)) ≤
      1300*(N:ℝ)^2*(1+Real.log ((N:ℝ)+1)) := by
  let T := range (N+1)
  let W (c : ℕ) : ℝ := 14*(2*(22*(N:ℝ)/((c:ℝ)+1))+1)
  have hmap : Set.MapsTo diffSize (pairBox N) T := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨ha1,ha2⟩ := mem_Ioc.mp ha
    obtain ⟨hb1,hb2⟩ := mem_Ioc.mp hb
    apply mem_range.mpr
    dsimp [diffSize,rsPairDifference]
    omega
  have each (p : ℕ × ℕ) (hp : p ∈ pairBox N) : (#(rsFourthPartners N p):ℝ) ≤ W (diffSize p) := by
    have hh : (#(rsFourthPartners N p):ℝ) ≤ (14*(2*(22*N/(diffSize p+1))+1):ℕ) := by
      exact_mod_cast rs_fourth_partners_card hN hp
    apply hh.trans
    dsimp only [W]
    push_cast
    have hd : (( (22*N)/(diffSize p+1) : ℕ) : ℝ) ≤ ((22*N:ℕ):ℝ)/((diffSize p+1:ℕ):ℝ) := Nat.cast_div_le
    push_cast at hd
    linarith only [hd]
  have hw (c : ℕ) : 0 ≤ W c := by dsimp [W]; positivity
  have hs : ∑ c ∈ T, (1:ℝ)/((c:ℝ)+1) ≤ 1+Real.log ((N:ℝ)+1) := by
    simpa [T,harmonic,Rat.cast_sum,Rat.cast_inv,one_div] using harmonic_le_one_add_log (N+1)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith)
  calc
    _ ≤ ∑ p ∈ pairBox N, W (diffSize p) := sum_le_sum each
    _ = ∑ c ∈ T, ∑ p ∈ (pairBox N).filter (fun p => diffSize p=c), W (diffSize p) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ c ∈ T, (2*(N:ℝ))*W c := by
      apply sum_le_sum
      intro c _
      rw [sum_congr rfl (fun p hp => congrArg W (mem_filter.mp hp).2),sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast diff_size_fiber N c) (hw c)
    _ = 1232*(N:ℝ)^2 * (∑ c ∈ T, (1:ℝ)/((c:ℝ)+1)) + 28*(N:ℝ)*(N+1) := by
      simp_rw [show ∀ c, 2*(N:ℝ)*W c = 1232*(N:ℝ)^2*(1/((c:ℝ)+1))+28*N by intro c; dsimp [W]; ring]
      rw [sum_add_distrib,← mul_sum]
      simp [T]; ring
    _ ≤ _ := by
      have hmain := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1232*(N:ℝ)^2 by positivity)
      have hnn := mul_le_mul_of_nonneg_right hN' (show 0 ≤ (N:ℝ) by positivity)
      nlinarith only [hmain,hnn,mul_nonneg (sq_nonneg (N:ℝ)) hlog,sq_nonneg (N:ℝ)]

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
noncomputable section

/-- The quadratic form of a symmetric nonnegative interaction is bounded
    by its largest row sum times the sum of the squared occupancies. -/
theorem rs_box_interaction {ι β : Type*} [DecidableEq β]
    (S : Finset ι) (T : Finset β) (box : ι → β) (hm : ∀ p ∈ S, box p ∈ T)
    (w : β → β → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j=w j i)
    {B : ℝ} (hB : ∀ i ∈ T, ∑ j ∈ T, w i j ≤ B) :
    (∑ p ∈ S, ∑ q ∈ S, w (box p) (box q)) ≤
      B * ∑ p ∈ S, (#(S.filter (fun q => box q = box p)):ℝ) := by
  classical
  let c (i : β) := (#(S.filter fun p => box p=i):ℝ)
  have regroup (f : β → ℝ) : (∑ p ∈ S, f (box p))=∑ i ∈ T, c i*f i := by
    rw [← sum_fiberwise_of_maps_to hm (fun p => f (box p))]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (fun p hp => congrArg f (mem_filter.mp hp).2),sum_const,nsmul_eq_mul]
  have raw : (∑ p ∈ S, ∑ q ∈ S, w (box p) (box q)) =
      ∑ i ∈ T, ∑ j ∈ T, w i j*c i*c j := by
    simp_rw [regroup (w (box _))]
    rw [regroup (fun i => ∑ j ∈ T, c j*w i j)]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have flip : (∑ i ∈ T, ∑ j ∈ T, w i j*(c j)^2) =
      ∑ i ∈ T, ∑ j ∈ T, w i j*(c i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have ht : 2*(∑ i ∈ T, ∑ j ∈ T, w i j*c i*c j) ≤
      (∑ i ∈ T, ∑ j ∈ T, w i j*(c i)^2)+(∑ i ∈ T, ∑ j ∈ T, w i j*(c j)^2) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => by nlinarith only [mul_nonneg (hw i j) (sq_nonneg (c i-c j))]
  rw [flip] at ht
  have hsum : (∑ i ∈ T, ∑ j ∈ T, w i j*(c i)^2) ≤ B*(∑ i ∈ T, (c i)^2) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hB i hi) (sq_nonneg _)
  have henergy := regroup c
  simp only [← sq] at henergy
  change _ ≤ B*(∑ p ∈ S, c (box p))
  rw [raw,henergy]
  linarith only [hsum,ht]

def rsCellWeight (a b : ℕ) : ℝ := 1/((Nat.dist a b:ℝ)+1)

theorem rs_cell_weight_row {B i : ℕ} (hi : i ∈ range B) :
    ∑ j ∈ range B, rsCellWeight i j ≤ 2*(1+Real.log B) := by
  let d := Nat.dist i
  have hm (j : ℕ) (hj : j ∈ range B) : d j ∈ range B := by
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    apply mem_range.mpr
    dsimp only [d,Nat.dist]
    omega
  have small (k : ℕ) : #((range B).filter fun j => d j=k) ≤ 2 := by
    apply (card_le_card (t := {i+k,i-k}) ?_).trans card_le_two
    intro j hj
    have h := (mem_filter.mp hj).2
    dsimp [d,Nat.dist] at h
    simp only [mem_insert,mem_singleton]
    omega
  have hh : (∑ k ∈ range B, 1/((k:ℝ)+1)) ≤ 1+Real.log B := by
    simpa [harmonic,Rat.cast_sum,Rat.cast_inv,one_div] using harmonic_le_one_add_log B
  calc
    _ = ∑ k ∈ range B, ∑ j ∈ (range B).filter (fun j => d j=k), rsCellWeight i j :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ k ∈ range B, 2*(1/((k:ℝ)+1)) := by
      apply sum_le_sum
      intro k _
      have eqw (j : ℕ) (hj : j ∈ (range B).filter fun j => d j=k) : rsCellWeight i j=1/((k:ℝ)+1) := by
        change 1/((d j:ℝ)+1)=_
        rw [(mem_filter.mp hj).2]
      rw [sum_congr rfl eqw,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast small k) (by positivity)
    _ ≤ _ := by rw [← mul_sum]; linarith only [hh]

theorem rs_cell_weight_rectangle {B : ℕ} {i : ℕ × ℕ} (hi : i ∈ range B ×ˢ range B) :
    ∑ j ∈ range B ×ˢ range B, rsCellWeight i.1 j.1*rsCellWeight i.2 j.2 ≤
      (2*(1+Real.log B))^2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  simp only [sum_product,← mul_sum,← sum_mul,sq]
  exact mul_le_mul (rs_cell_weight_row h1) (rs_cell_weight_row h2)
    (sum_nonneg fun _ _ => by dsimp [rsCellWeight]; positivity)
    (by have := Real.log_natCast_nonneg B; linarith)

end
end RivatSargos2001
