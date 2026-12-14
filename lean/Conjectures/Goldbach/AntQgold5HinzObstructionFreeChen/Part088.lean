import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part087
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part028
import Mathlib.Data.Nat.Factorial.Basic

section
namespace GoldbachDot.HinzColemanFineContraction
open HinzColemanGridCertificate HinzColemanGridContraction
open scoped Classical BigOperators

set_option maxHeartbeats 850000 in
theorem six_cell_group (a N : ℕ) (F G : ℕ→ℝ)
    (hG : ∀ j,0≤G j) (hF : ∀ j∈Finset.Ico a N,F j≤G (j/6)) :
    (1/24:ℝ)*(∑ j∈Finset.Ico a N,F j)≤
       (1/4:ℝ)*(∑ j∈Finset.Ico (a/6) ((N+5)/6),G j) := by
  let A := Finset.Ico a N
  let B := Finset.Ico (a/6) ((N+5)/6)
  let E (k : ℕ) := (k/6,k % 6)
  have hE : Function.Injective E := by
    intro i j he
    have hh : i/6=j/6 := congrArg Prod.fst he
    have hm : i % 6=j % 6 := congrArg Prod.snd he
    omega
  have hSub : A.image E⊆B.product (Finset.range 6) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    have hm := Finset.mem_Ico.mp hk
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨Nat.div_le_div_right hm.1,by change k/6<(N+5)/6; omega⟩,
      Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  have hL := Finset.sum_le_sum_of_injOn E hE.injOn hSub hF (fun z _ _=>hG z.1)
  refine (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤1/24)).trans_eq ?_
  change (1/24:ℝ)*(∑ z∈B ×ˢ Finset.range 6,G z.1)=_
  rw [Finset.sum_product B (Finset.range 6) (fun z : ℕ×ℕ=>G z.1)]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum]
  ring

set_option maxHeartbeats 850000 in
noncomputable def fineUpper (N k : ℕ) : ℝ :=
  (1/24:ℝ)*∑ j∈Finset.Ico (k-48) N,q^(j/6)/(2+(j:ℝ)/24)

set_option maxHeartbeats 850000 in
noncomputable def fineLower (N i : ℕ) : ℝ :=
  (1/24:ℝ)*∑ k∈Finset.Ico i N,fineUpper N k/(1+(k:ℝ)/24)

set_option maxHeartbeats 850000 in
theorem fineUpper_nonneg (N k : ℕ) : 0≤fineUpper N k := by
  have hq : 0≤q := by norm_num [q,ratio]
  unfold fineUpper
  positivity

set_option maxHeartbeats 850000 in
theorem fineUpper_le_coarse (N k : ℕ) :
    fineUpper N k≤upperRows ((N+5)/6) (k/6) := by
  have hq : 0≤q := by norm_num [q,ratio]
  have he : (k-48)/6=k/6-8 := by omega
  have h := six_cell_group (k-48) N (fun j=>q^(j/6)/(2+(j:ℝ)/24))
    (fun j=>q^j/(2+h*j)) (fun j=>by unfold h step; positivity) (fun j _=>by
      apply div_le_div_of_nonneg_left (pow_nonneg hq _) (by unfold h step; positivity)
      have hJ : (((j/6:ℕ):ℝ)*6)≤(j:ℝ) := by exact_mod_cast Nat.div_mul_le_self j 6
      norm_num [h,step] at *
      linarith)
  rw [he] at h
  simpa only [fineUpper,upperRows,HinzColemanGridContraction.h,step,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

set_option maxHeartbeats 850000 in
theorem fineLower_le_coarse (N i : ℕ) :
    fineLower N i≤lowerRows ((N+5)/6) (i/6) := by
  have hϕ (j : ℕ) : 0≤upperRows ((N+5)/6) j := by
    have hq : 0≤q := by norm_num [q,ratio]
    unfold upperRows h step
    positivity
  have h := six_cell_group i N (fun k=>fineUpper N k/(1+(k:ℝ)/24))
    (fun k=>upperRows ((N+5)/6) k/(1+h*k)) (fun k=>div_nonneg (hϕ k) (by unfold h step; positivity)) (fun k _=>by
      refine (div_le_div_of_nonneg_right (fineUpper_le_coarse N k) (by positivity)).trans ?_
      apply div_le_div_of_nonneg_left (hϕ _) (by unfold h step; positivity)
      have hK : (((k/6:ℕ):ℝ)*6)≤(k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k 6
      norm_num [h,step] at *
      linarith)
  simpa only [fineLower,lowerRows,HinzColemanGridContraction.h,step,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

set_option maxHeartbeats 850000 in
theorem fineLower_contractive (N i : ℕ) (hN : 192≤N) :
    fineLower N i≤(4/5:ℝ)*q^(i/6) :=
  (fineLower_le_coarse N i).trans (lowerRows_contractive _ _ (by omega))

end GoldbachDot.HinzColemanFineContraction

end

section
namespace GoldbachDot.HinzColemanProfile
open HinzColemanDirectWitness HinzColemanDirectCertificate
open HinzColemanFineContraction HinzColemanGridContraction HinzColemanGridCertificate
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def tilt : ℝ := 101/100

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem tilt0 : 0<tilt := by norm_num [tilt]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hh : 0<h := by norm_num [h,step]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hq : 0<q := by norm_num [q,ratio]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hq' : q<1 := by norm_num [q,ratio]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def lProfile (i : ℕ) : ℝ :=
  if i<tableSize then lReal i else 8*q^(i/6)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def uTail (j : ℕ) : ℝ :=
  tilt*8*h*q^(j-8)/((1-q)*(2+h*((j - 8 : ℕ):ℝ)))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def uProfile (k : ℕ) : ℝ :=
  if k<tableSize then uReal k else uTail (k/6)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem lProfile_upper (i : ℕ) : lProfile i≤8*q^(i/6) := by
  unfold lProfile
  split
  · rename_i hi
    have hr := lower_under_tail ⟨i,hi⟩
    change Lq i≤8*(5/6:ℚ)^(i/6) at hr
    have hh : (Lq i:ℝ)≤((8*(5/6:ℚ)^(i/6):ℚ):ℝ) := Rat.cast_le.mpr hr
    simpa only [Lq,lReal,q,ratio,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow,
      Rat.cast_div,Rat.cast_mul] using hh
  · rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem geom_shift (N i : ℕ) (hi : 8 ≤ i) :
    (∑ k∈Finset.Ico i N,q^(k-8))≤ q^(i-8)/(1-q) := by
  have hh : ∀ n : ℕ,i+n-8=(i-8)+n := by omega
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [hh,pow_add,←Finset.mul_sum,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
  rw [←tsum_geometric_of_lt_one hq.le hq']
  exact (summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun n _=>pow_nonneg hq.le _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem upperTail_bound (N k : ℕ) :
    tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,lProfile j/(2+(j:ℝ)/24)) ≤ uTail (k/6) := by
  have ht := tilt0
  have h1 : tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,lProfile j/(2+(j:ℝ)/24))≤
      tilt*8*fineUpper N k := by
    calc
      _ ≤ tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,(8*q^(j/6))/(2+(j:ℝ)/24)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro j hj
        exact div_le_div_of_nonneg_right (lProfile_upper j) (by positivity)
      _ = _ := by
        unfold fineUpper
        simp_rw [mul_div_assoc,←Finset.mul_sum]
        ring
  exact h1.trans ((mul_le_mul_of_nonneg_left
    ((fineUpper_le_coarse N k).trans (upperRows_geometric _ _)) (by positivity)).trans_eq (by
      unfold uTail; ring))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem lowerTail_bound (N a : ℕ) (ha : tableSize≤ a) :
    tilt*(1/24)*(∑ k∈Finset.Ico a N,uProfile k/(1+(k:ℝ)/24))≤
      tilt^2*8*h^2*q^(a/6-8)/((1-q)^2*(1+h*((a/6:ℕ):ℝ))*(2+h*((a/6-8 : ℕ):ℝ))) := by
  have ht := tilt0
  have hh0 := hh
  have hq0 := hq
  have hq1 := sub_pos.mpr hq'
  let I := a/6
  let B := (N+5)/6
  have hi8 : 8 ≤ I := by dsimp [I]; unfold tableSize at ha; omega
  let E := (1-q)*(1+h*(I:ℝ))*(2+h*((I - 8 : ℕ):ℝ))
  have hE : 0<E := by dsimp [E]; positivity
  have hF (k : ℕ) (hk : k∈Finset.Ico a N) :
      uProfile k/(1+(k:ℝ)/24) ≤ uTail (k/6)/(1+h*((k/6:ℕ):ℝ)) := by
    have hK := ha.trans (Finset.mem_Ico.mp hk).1
    rw [uProfile,ite_eq_right (not_lt.mpr hK)]
    apply div_le_div_of_nonneg_left (by unfold uTail; positivity) (by positivity)
    have hG : (((k/6:ℕ):ℝ)*6)≤(k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k 6
    norm_num [h,step] at *
    linarith
  have h6 := six_cell_group a N (fun k=>uProfile k/(1+(k:ℝ)/24))
    (fun k=>uTail k/(1+h*k)) (fun k=>by unfold uTail; positivity) hF
  have h4 : tilt*((1/4:ℝ)*(∑ k∈Finset.Ico I B,uTail k/(1+h*k)))≤
      tilt*h*(∑ k∈Finset.Ico I B,tilt*8*h*q^(k-8)/E) := by
    rw [show (1/4:ℝ)=h by norm_num [h,step],←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro k hk
    have hik := (Finset.mem_Ico.mp hk).1
    have h1 : (I:ℝ)≤ k := by exact_mod_cast hik
    have h2 : ((I - 8 : ℕ):ℝ)≤((k - 8 : ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hik 8
    unfold uTail
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) hE
    dsimp [E]
    rw [mul_right_comm]
    gcongr
  refine ((by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h6 ht.le :
    _≤ tilt*((1/4:ℝ)*(∑ k∈Finset.Ico I B,uTail k/(1+h*k)))).trans h4).trans ?_
  calc
    _ = tilt*h*(tilt*8*h*((∑ k∈Finset.Ico I B,q^(k-8))/E)) := by
      rw [←Finset.sum_div,←Finset.mul_sum,mul_div_assoc]
    _ ≤ tilt*h*(tilt*8*h*((q^(I-8)/(1-q))/E)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (geom_shift B I hi8) hE.le)
          (by positivity)) (by positivity)
    _ = _ := by
      dsimp [E,I]
      field_simp [hq1.ne']


set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem upperTailCost_real : uTail 56≤(upperTailCost:ℝ)/massScale := by
  have ht : (((101/100:ℚ)*8*(1/4)*(5/6)^48/((1-5/6)*(2+12)):ℚ):ℝ)≤
      (((upperTailCost:ℚ)/massScale:ℚ):ℝ) := Rat.cast_le.mpr upperTailCost_valid
  push_cast at ht
  norm_num [uTail,tilt,h,q,step,ratio] at ht ⊢
  exact ht

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem lowerTailCost_real (N : ℕ) :
    tilt*(1/24)*(∑ k∈Finset.Ico tableSize N,uProfile k/(1+(k:ℝ)/24))≤
      (lowerTailCost:ℝ)/massScale := by
  refine (lowerTail_bound N tableSize le_rfl).trans ?_
  have ht : (((101/100:ℚ)^2*8*(1/4)^2*(5/6)^40/
      ((1-5/6)^2*(1+12)*(2+10)):ℚ):ℝ)≤
      (((lowerTailCost:ℚ)/massScale:ℚ):ℝ) := Rat.cast_le.mpr lowerTailCost_valid
  push_cast at ht
  norm_num [tilt,h,q,step,ratio,tableSize] at ht ⊢
  exact ht

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem upperProfile_verified (N k : ℕ) (hN : tableSize≤ N) :
    seed k+(if k<tableSize then 1/100000 else 0)+tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,lProfile j/(2+(j:ℝ)/24)) ≤
      uProfile k := by
  by_cases hk : k<tableSize
  · rw [uProfile,ite_eq_left hk,ite_eq_left hk]
    have hT : k-48≤ tableSize := by omega
    rw [←Finset.sum_Ico_consecutive _ hT hN,mul_add]
    have hmain :
        (∑ j∈Finset.Ico (k-48) tableSize,lProfile j/(2+(j:ℝ)/24)) =
        ∑ j∈Finset.Ico (k-48) tableSize,lReal j/(2+(j:ℝ)/24) := by
      refine Finset.sum_congr rfl fun j hj=>?_
      rw [lProfile,ite_eq_left (Finset.mem_Ico.mp hj).2]
    rw [hmain]
    have htail := (upperTail_bound N 336).trans upperTailCost_real
    have hv := witness_upper_real ⟨k,hk⟩
    change tilt*(1/24)*(∑ j∈Finset.Ico tableSize N,lProfile j/(2+(j:ℝ)/24))≤_ at htail
    change seed k + 1 / 100000 + ↑upperTailCost / ↑massScale +
      (101/100:ℝ)*(1/24)*(∑ j∈Finset.Ico (k-48) tableSize,lReal j/(2+(j:ℝ)/24))
       ≤ uReal k at hv
    unfold tilt at htail ⊢
    linarith only [htail,hv]
  · rw [uProfile,ite_eq_right hk,ite_eq_right hk,seed,max_eq_left (by
      have hh : (48:ℝ)≤ k := by exact_mod_cast (show 48≤ k by unfold tableSize at hk; omega)
      linarith),zero_add,zero_add]
    exact upperTail_bound N k

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem lowerProfile_verified (N i : ℕ) (hN : tableSize≤ N) :
    tilt*(1/24)*(∑ k∈Finset.Ico i N,uProfile k/(1+(k:ℝ)/24)) ≤ lProfile i := by
  by_cases hi : i<tableSize
  · rw [lProfile,ite_eq_left hi,←Finset.sum_Ico_consecutive _ hi.le hN,mul_add]
    have hmain :
        (∑ k∈Finset.Ico i tableSize,uProfile k/(1+(k:ℝ)/24)) =
        ∑ k∈Finset.Ico i tableSize,uReal k/(1+(k:ℝ)/24) := by
      refine Finset.sum_congr rfl fun j hj=>?_
      rw [uProfile,ite_eq_left (Finset.mem_Ico.mp hj).2]
    rw [hmain]
    have htail := lowerTailCost_real N
    have hv := witness_lower_real ⟨i,hi⟩
    change ↑lowerTailCost / ↑massScale +
      (101/100:ℝ)*(1/24)*(∑ k∈Finset.Ico i tableSize,uReal k/(1+(k:ℝ)/24))
      ≤ lReal i at hv
    unfold tilt at htail ⊢
    linarith only [htail,hv]
  · rw [lProfile,ite_eq_right hi]
    have hi' := le_of_not_gt hi
    refine (lowerTail_bound N i hi').trans ?_
    let a := i/6
    have ha : 48≤ a := by unfold tableSize at hi'; dsimp [a]; omega
    have ha8 : 8≤ a := (by decide : (8:ℕ)≤48).trans ha
    have ha1 : (48:ℝ)≤ a := by exact_mod_cast ha
    have ha2 : (40:ℝ)≤((a - 8 : ℕ):ℝ) := by exact_mod_cast (show 40≤ a-8 by omega)
    have hh0 := hh
    have hq0 := hq
    have ht := tilt0
    have hd := sub_pos.mpr hq'
    have he : q^a=q^(a-8)*q^8 := by rw [←pow_add,Nat.sub_add_cancel ha8]
    change tilt^2*8*h^2*q^(a-8)/((1-q)^2*(1+h*a)*(2+h*((a - 8 : ℕ):ℝ)))≤8*q^a
    apply (div_le_iff₀ (by positivity)).mpr
    rw [he]
    have hc : tilt^2*h^2≤ q^8*((1-q)^2*(1+h*(a:ℝ))*(2+h*((a - 8 : ℕ):ℝ))) := by
      have he : tilt^2*h^2≤ q^8*((1-q)^2*(1+h*48)*(2+h*40)) := by norm_num [tilt,h,q,step,ratio]
      refine he.trans ?_
      gcongr
    convert mul_le_mul_of_nonneg_left hc (show 0≤8*q^(a-8) by positivity) using 1 <;> ring

end GoldbachDot.HinzColemanProfile

end

section
namespace GoldbachDot.HinzSieveFactorialMass

variable {α : Type*}

 
noncomputable def elementaryMass (w : α→ℝ) : List α→ℕ→ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | a::L, k+1 => elementaryMass w L (k+1) + w a*elementaryMass w L k

private theorem linear_term_le_pow_add {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (k : ℕ) :
    b^(k+1)+(k+1:ℕ)*a*b^k≤(a+b)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    push_cast at ih ⊢
    have h : 0≤((k:ℝ)+1)*a^2*b^k := by positivity
    calc
      _ ≤ (b^(k+1)+((k:ℝ)+1)*a*b^k)*(a+b) := by
        simp only [pow_succ]
        nlinarith only [h]
      _ ≤ (a+b)^(k+1)*(a+b) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = _ := by simp only [pow_succ]

 

theorem factorial_elementary_le_pow_sum (w : α→ℝ) (L : List α) (hw : ∀ p∈L,0≤w p) (k : ℕ) :
    (k.factorial:ℝ)*elementaryMass w L k≤(L.map w).sum^k := by
  induction L generalizing k with
  | nil => cases k <;> simp [elementaryMass]
  | cons p L ih =>
    have ha : 0≤w p := hw p (by simp)
    have hw' : ∀ q∈L,0≤w q := fun q hq=>hw q (by simp [hq])
    let b := (L.map w).sum
    have hb : 0≤b := List.sum_nonneg fun a ha' => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
      exact hw' q hq
    cases k with
    | zero => simp [elementaryMass]
    | succ k =>
      have h₀ : (k.factorial:ℝ)*elementaryMass w L k≤b^k := ih hw' k
      have h₁ : ((k+1).factorial:ℝ)*elementaryMass w L (k+1)≤b^(k+1) := ih hw' (k+1)
      have h₂ : ((k+1):ℕ)*(w p)*((k.factorial:ℝ)*elementaryMass w L k)≤
          ((k+1):ℕ)*(w p)*b^k :=
        mul_le_mul_of_nonneg_left h₀ (by positivity)
      change ((k+1).factorial:ℝ)*(elementaryMass w L (k+1)+w p*elementaryMass w L k)
        ≤ (w p+b)^(k+1)
      have he : ((k+1).factorial:ℝ)*(elementaryMass w L (k+1)+w p*elementaryMass w L k) =
        ((k+1).factorial:ℝ)*elementaryMass w L (k+1)
          + ((k+1):ℕ)*(w p)*((k.factorial:ℝ)*elementaryMass w L k) := by
        simp only [Nat.factorial_succ,Nat.cast_mul]
        ring
      rw [he]
      exact (add_le_add h₁ h₂).trans (linear_term_le_pow_add ha hb k)

open HinzRosserPruning HinzRosserFirstBreach HinzRosserPositiveLoss HinzRosserMainRecurrence

variable {M : Type*} [Monoid M]

noncomputable def lossAtLength (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) :
    List M→ℕ→ℝ
  | [], _ => 0
  | _::_, 0 => 0
  | p::L, k+1 => lossAtLength w stop even d L (k+1) +
    if even || !(stop (d*p) p) then w p*lossAtLength w stop (!even) (d*p) L k
    else if k=0 then w p*exactMass w L else 0

theorem exactMass_mem_unit {w : M→ℝ} {L : List M} (hw : ∀ p∈L,0≤w p ∧ w p≤1) :
    0≤exactMass w L ∧ exactMass w L≤1 := by
  induction L with
  | nil => simp [exactMass]
  | cons p L ih =>
    obtain ⟨h0,h1⟩ := ih (fun q hq=>hw q (by simp [hq]))
    obtain ⟨hp0,hp1⟩ := hw p (by simp)
    have he : exactMass w (p::L)=(1-w p)*exactMass w L := by simp [exactMass]
    rw [he]
    exact ⟨mul_nonneg (sub_nonneg.mpr hp1) h0,
      (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1)).trans (by linarith)⟩

theorem elementaryMass_nonneg (w : M→ℝ) (L : List M) (hw : ∀ p∈L,0≤w p) (k : ℕ) :
    0≤elementaryMass w L k := by
  induction L generalizing k with
  | nil => cases k <;> simp [elementaryMass]
  | cons p L ih =>
    have hw' : ∀ q∈L,0≤w q := fun q hq=>hw q (by simp [hq])
    cases k with
    | zero => simp [elementaryMass]
    | succ k =>
      exact add_nonneg (ih hw' (k+1)) (mul_nonneg (hw p (by simp)) (ih hw' k))

theorem lossAtLength_le_elementary (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤w p ∧ w p≤1) (k : ℕ) :
    lossAtLength w stop even d L k≤elementaryMass w L k := by
  induction L generalizing even d k with
  | nil => cases k <;> simp [lossAtLength,elementaryMass]
  | cons p L ih =>
    have hw' : ∀ q∈L,0≤w q ∧ w q≤1 := fun q hq=>hw q (by simp [hq])
    have hp₀ := (hw p (by simp)).1
    cases k with
    | zero => simp [lossAtLength,elementaryMass]
    | succ k =>
      simp only [lossAtLength,elementaryMass]
      apply add_le_add (ih even d hw' (k+1))
      split
      · exact mul_le_mul_of_nonneg_left (ih (!even) (d*p) hw' k) hp₀
      · split
        · rename_i he
          subst k
          have h := (exactMass_mem_unit hw').2
          refine (mul_le_mul_of_nonneg_left h hp₀).trans_eq ?_
          cases L <;> simp [elementaryMass]
        · exact mul_nonneg hp₀ (elementaryMass_nonneg w L (fun q hq=>(hw' q hq).1) k)

theorem factorial_lossAtLength_le (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤w p ∧ w p≤1) (k : ℕ) :
    (k.factorial:ℝ)*lossAtLength w stop even d L k≤(L.map w).sum^k :=
  (mul_le_mul_of_nonneg_left (lossAtLength_le_elementary w stop even d L hw k)
    (Nat.cast_nonneg _)).trans (factorial_elementary_le_pow_sum w L (fun p hp=>(hw p hp).1) k)

end GoldbachDot.HinzSieveFactorialMass

end

section
namespace GoldbachDot.HinzRosserLevelRecursion
open HinzRosserPruning HinzRosserFirstBreach HinzSieveFactorialMass
variable {M : Type*} [Monoid M]

 

theorem stop_scale (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0<size a) (q p : M) :
    normStop size D (a*(q*p)) p=normStop size (D/size a) (q*p) p := by
  unfold normStop
  congr 1
  apply propext
  rw [div_lt_iff₀ ha,map_mul]
  ring_nf

theorem breaches_scale (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0<size a)
    (even : Bool) (q : M) (L : List M) :
    firstBreaches (normStop size D) even (a*q) L =
      firstBreaches (normStop size (D/size a)) even q L := by
  induction L generalizing even q with
  | nil => simp [firstBreaches]
  | cons p L ih =>
    simp only [firstBreaches,mul_assoc,stop_scale size D ha]
    rw [ih even q,ih (!even) (q*p)]

theorem lossAtLength_scale (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0<size a)
    (even : Bool) (q : M) (L : List M) (k : ℕ) :
    lossAtLength w (normStop size D) even (a*q) L k =
      lossAtLength w (normStop size (D/size a)) even q L k := by
  induction L generalizing even q k with
  | nil => simp [lossAtLength]
  | cons p L ih =>
    cases k with
    | zero => simp [lossAtLength]
    | succ k =>
      simp only [lossAtLength,mul_assoc,stop_scale size D ha]
      rw [ih even q (k+1),ih (!even) (q*p) k]

 

theorem lower_loss_peel (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {p : M} (hp : 0<size p)
    (L : List M) (k : ℕ) :
    lossAtLength w (normStop size D) true 1 (p::L) (k+1) =
      lossAtLength w (normStop size D) true 1 L (k+1) +
        w p*lossAtLength w (normStop size (D/size p)) false 1 L k := by
  simp only [lossAtLength,Bool.true_or,ite_true,Bool.not_true,one_mul]
  have h := lossAtLength_scale w size D hp false 1 L k
  rw [mul_one] at h
  rw [h]

end GoldbachDot.HinzRosserLevelRecursion

end

section
namespace GoldbachDot.HinzRosserFixedLength
open HinzRosserPruning HinzRosserFirstBreach HinzRosserPositiveLoss HinzRosserBreachSupport
open HinzRosserMainRecurrence HinzSieveFactorialMass
variable {M : Type*} [Monoid M]

private theorem scale_sum {α : Type*} (c : ℝ) (f : α→ℝ) (L : List α) :
    (L.map (fun t => c*f t)).sum = c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,mul_add]

theorem lossAtLength_eq_filter (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M)
    (L : List M) (k : ℕ) :
    lossAtLength w stop even d L k =
      (((firstBreaches stop even d L).filter (fun s => decide (s.1.length=k))).map (positiveLoss w)).sum := by
  induction L generalizing even d k with
  | nil => simp [lossAtLength,firstBreaches]
  | cons p L ih =>
    cases k with
    | zero =>
      have hnil : ((firstBreaches stop even d (p::L)).filter (fun s => decide (s.1.length=0)))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro s hs
        have hne := breach_nonempty_of_mem (P:=s.1) (T:=s.2) (by simpa using hs)
        exact fun h=>hne (List.length_eq_zero_iff.mp (of_decide_eq_true h))
      rw [hnil]
      simp [lossAtLength]
    | succ k =>
      simp only [lossAtLength,firstBreaches,List.filter_append,List.map_append,List.sum_append,←ih]
      congr 1
      cases h : even || !(stop (d*p) p)
      · by_cases hk : k=0
        · subst k; simp [h,positiveLoss]
        · simp [h,hk,positiveLoss]
      · simp only [h,if_pos rfl,if_true,List.filter_map,Function.comp_def,List.length_cons,Nat.add_right_cancel_iff]
        rw [ih (!even) (d*p) k,List.map_map]
        simp only [Function.comp_def,positiveLoss,List.map_cons,List.prod_cons]
        simp_rw [mul_assoc]
        rw [scale_sum]; rfl

theorem actual_breach_length_factorial_bound (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M)
    (L : List M) (hw : ∀ p∈L,0≤w p ∧ w p≤1) (k : ℕ) :
    (k.factorial:ℝ)*(((firstBreaches stop even d L).filter (fun s => decide (s.1.length=k))).map
      (positiveLoss w)).sum ≤ (L.map w).sum^k := by
  rw [←lossAtLength_eq_filter]
  exact factorial_lossAtLength_le w stop even d L hw k

end GoldbachDot.HinzRosserFixedLength

end
