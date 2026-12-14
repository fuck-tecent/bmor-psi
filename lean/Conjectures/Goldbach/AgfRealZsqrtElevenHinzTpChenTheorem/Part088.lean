import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part086
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part028
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part026
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part071

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part088.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzColemanFineContraction
open HinzColemanGridCertificate HinzColemanGridContraction
open scoped Classical BigOperators

set_option maxHeartbeats 850000 in
theorem six_cell_group (a N : ℕ) (F G : ℕ→ℝ)
    (hG : ∀ j,0≤ G j) (hF : ∀ j∈Finset.Ico a N,F j≤ G (j/6)) :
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
  have hL := Finset.sum_le_sum_of_injOn E hE.injOn hSub hF (fun z _ _=> hG z.1)
  refine (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤1/24)).trans_eq ?_
  change (1/24:ℝ)*(∑ z∈B ×ˢ Finset.range 6,G z.1)=_
  rw [Finset.sum_product B (Finset.range 6) (fun z : ℕ×ℕ=> G z.1)]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum]
  ring

set_option maxHeartbeats 850000 in
noncomputable def fineUpper (N k : ℕ) : ℝ :=
  (1/24:ℝ)*∑ j∈Finset.Ico (k-48) N,q^(j/6)/(2+(j:ℝ)/24)

set_option maxHeartbeats 850000 in
noncomputable def fineLower (N i : ℕ) : ℝ :=
  (1/24:ℝ)*∑ k∈Finset.Ico i N,fineUpper N k/(1+(k:ℝ)/24)

set_option maxHeartbeats 850000 in
theorem fineUpper_nonneg (N k : ℕ) : 0≤ fineUpper N k := by
  have hq : 0≤ q := by norm_num [q,ratio]
  unfold fineUpper
  positivity

set_option maxHeartbeats 850000 in
theorem fineUpper_le_coarse (N k : ℕ) :
    fineUpper N k≤ upperRows ((N+5)/6) (k/6) := by
  have hq : 0≤ q := by norm_num [q,ratio]
  have he : (k-48)/6=k/6-8 := by omega
  have h := six_cell_group (k-48) N (fun j=> q^(j/6)/(2+(j:ℝ)/24))
    (fun j=> q^j/(2+h*j)) (fun j=> by unfold h step; positivity) (fun j _=> by
      apply div_le_div_of_nonneg_left (pow_nonneg hq _) (by unfold h step; positivity)
      have hJ : (((j/6:ℕ):ℝ)*6)≤(j:ℝ) := by exact_mod_cast Nat.div_mul_le_self j 6
      norm_num [h,step] at *
      linarith)
  rw [he] at h
  simpa only [fineUpper,upperRows,HinzColemanGridContraction.h,step,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

set_option maxHeartbeats 850000 in
theorem fineLower_le_coarse (N i : ℕ) :
    fineLower N i≤ lowerRows ((N+5)/6) (i/6) := by
  have hϕ (j : ℕ) : 0≤ upperRows ((N+5)/6) j := by
    have hq : 0≤ q := by norm_num [q,ratio]
    unfold upperRows h step
    positivity
  have h := six_cell_group i N (fun k=> fineUpper N k/(1+(k:ℝ)/24))
    (fun k=> upperRows ((N+5)/6) k/(1+h*k)) (fun k=> div_nonneg (hϕ k) (by unfold h step; positivity)) (fun k _=> by
      refine (div_le_div_of_nonneg_right (fineUpper_le_coarse N k) (by positivity)).trans ?_
      apply div_le_div_of_nonneg_left (hϕ _) (by unfold h step; positivity)
      have hK : (((k/6:ℕ):ℝ)*6)≤(k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k 6
      norm_num [h,step] at *
      linarith)
  simpa only [fineLower,lowerRows,HinzColemanGridContraction.h,step,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

set_option maxHeartbeats 850000 in
theorem fineLower_contractive (N i : ℕ) (hN : 192≤ N) :
    fineLower N i≤(4/5:ℝ)*q^(i/6) :=
  (fineLower_le_coarse N i).trans (lowerRows_contractive _ _ (by omega))

end Zsqrt3Chen.HinzColemanFineContraction

end

section
namespace Zsqrt3Chen.HinzColemanProfile
open HinzColemanDirectWitness HinzColemanDirectCertificate
open HinzColemanFineContraction HinzColemanGridContraction HinzColemanGridCertificate
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def tilt : ℝ := 101/100

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem tilt0 : 0< tilt := by norm_num [tilt]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hh : 0< h := by norm_num [h,step]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hq : 0< q := by norm_num [q,ratio]
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
private theorem hq' : q<1 := by norm_num [q,ratio]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def lProfile (i : ℕ) : ℝ :=
  if i< tableSize then lReal i else 8*q^(i/6)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def uTail (j : ℕ) : ℝ :=
  tilt*8*h*q^(j-8)/((1-q)*(2+h*((j - 8 : ℕ):ℝ)))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
noncomputable def uProfile (k : ℕ) : ℝ :=
  if k< tableSize then uReal k else uTail (k/6)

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
  exact (summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun n _=> pow_nonneg hq.le _)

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
  have hE : 0< E := by dsimp [E]; positivity
  have hF (k : ℕ) (hk : k∈Finset.Ico a N) :
      uProfile k/(1+(k:ℝ)/24) ≤ uTail (k/6)/(1+h*((k/6:ℕ):ℝ)) := by
    have hK := ha.trans (Finset.mem_Ico.mp hk).1
    rw [uProfile,ite_eq_right (not_lt.mpr hK)]
    apply div_le_div_of_nonneg_left (by unfold uTail; positivity) (by positivity)
    have hG : (((k/6:ℕ):ℝ)*6)≤(k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k 6
    norm_num [h,step] at *
    linarith
  have h6 := six_cell_group a N (fun k=> uProfile k/(1+(k:ℝ)/24))
    (fun k=> uTail k/(1+h*k)) (fun k=> by unfold uTail; positivity) hF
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
    seed k+(if k< tableSize then 1/100000 else 0)+tilt*(1/24)*(∑ j∈Finset.Ico (k-48) N,lProfile j/(2+(j:ℝ)/24)) ≤
      uProfile k := by
  by_cases hk : k< tableSize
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
  by_cases hi : i< tableSize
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

end Zsqrt3Chen.HinzColemanProfile

end

section
namespace Zsqrt3Chen.HinzSieveFactorialMass

variable {α : Type*}


noncomputable def elementaryMass (w : α→ℝ) : List α→ℕ→ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | a::L, k+1 => elementaryMass w L (k+1) + w a*elementaryMass w L k

private theorem linear_term_le_pow_add {a b : ℝ} (ha : 0≤ a) (hb : 0≤ b) (k : ℕ) :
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


theorem factorial_elementary_le_pow_sum (w : α→ℝ) (L : List α) (hw : ∀ p∈L,0≤ w p) (k : ℕ) :
    (k.factorial:ℝ)*elementaryMass w L k≤(L.map w).sum^k := by
  induction L generalizing k with
  | nil => cases k <;> simp [elementaryMass]
  | cons p L ih =>
    have ha : 0≤ w p := hw p (by simp)
    have hw' : ∀ q∈L,0≤ w q := fun q hq=> hw q (by simp [hq])
    let b := (L.map w).sum
    have hb : 0≤ b := List.sum_nonneg fun a ha' => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
      exact hw' q hq
    cases k with
    | zero => simp [elementaryMass]
    | succ k =>
      have h₀ : (k.factorial:ℝ)*elementaryMass w L k≤ b^k := ih hw' k
      have h₁ : ((k+1).factorial:ℝ)*elementaryMass w L (k+1)≤ b^(k+1) := ih hw' (k+1)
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

theorem exactMass_mem_unit {w : M→ℝ} {L : List M} (hw : ∀ p∈L,0≤ w p ∧ w p≤1) :
    0≤ exactMass w L ∧ exactMass w L≤1 := by
  induction L with
  | nil => simp [exactMass]
  | cons p L ih =>
    obtain ⟨h0,h1⟩ := ih (fun q hq=> hw q (by simp [hq]))
    obtain ⟨hp0,hp1⟩ := hw p (by simp)
    have he : exactMass w (p::L)=(1-w p)*exactMass w L := by simp [exactMass]
    rw [he]
    exact ⟨mul_nonneg (sub_nonneg.mpr hp1) h0,
      (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1)).trans (by linarith)⟩

theorem elementaryMass_nonneg (w : M→ℝ) (L : List M) (hw : ∀ p∈L,0≤ w p) (k : ℕ) :
    0≤ elementaryMass w L k := by
  induction L generalizing k with
  | nil => cases k <;> simp [elementaryMass]
  | cons p L ih =>
    have hw' : ∀ q∈L,0≤ w q := fun q hq=> hw q (by simp [hq])
    cases k with
    | zero => simp [elementaryMass]
    | succ k =>
      exact add_nonneg (ih hw' (k+1)) (mul_nonneg (hw p (by simp)) (ih hw' k))

theorem lossAtLength_le_elementary (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M)
    (hw : ∀ p∈L,0≤ w p ∧ w p≤1) (k : ℕ) :
    lossAtLength w stop even d L k≤ elementaryMass w L k := by
  induction L generalizing even d k with
  | nil => cases k <;> simp [lossAtLength,elementaryMass]
  | cons p L ih =>
    have hw' : ∀ q∈L,0≤ w q ∧ w q≤1 := fun q hq=> hw q (by simp [hq])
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
    (hw : ∀ p∈L,0≤ w p ∧ w p≤1) (k : ℕ) :
    (k.factorial:ℝ)*lossAtLength w stop even d L k≤(L.map w).sum^k :=
  (mul_le_mul_of_nonneg_left (lossAtLength_le_elementary w stop even d L hw k)
    (Nat.cast_nonneg _)).trans (factorial_elementary_le_pow_sum w L (fun p hp=>(hw p hp).1) k)

end Zsqrt3Chen.HinzSieveFactorialMass

end

section
namespace Zsqrt3Chen.HinzRosserLevelRecursion
open HinzRosserPruning HinzRosserFirstBreach HinzSieveFactorialMass
variable {M : Type*} [Monoid M]


theorem stop_scale (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0< size a) (q p : M) :
    normStop size D (a*(q*p)) p=normStop size (D/size a) (q*p) p := by
  unfold normStop
  congr 1
  apply propext
  rw [div_lt_iff₀ ha,map_mul]
  ring_nf

theorem breaches_scale (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0< size a)
    (even : Bool) (q : M) (L : List M) :
    firstBreaches (normStop size D) even (a*q) L =
      firstBreaches (normStop size (D/size a)) even q L := by
  induction L generalizing even q with
  | nil => simp [firstBreaches]
  | cons p L ih =>
    simp only [firstBreaches,mul_assoc,stop_scale size D ha]
    rw [ih even q,ih (!even) (q*p)]

theorem lossAtLength_scale (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {a : M} (ha : 0< size a)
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


theorem lower_loss_peel (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {p : M} (hp : 0< size p)
    (L : List M) (k : ℕ) :
    lossAtLength w (normStop size D) true 1 (p::L) (k+1) =
      lossAtLength w (normStop size D) true 1 L (k+1) +
        w p*lossAtLength w (normStop size (D/size p)) false 1 L k := by
  simp only [lossAtLength,Bool.true_or,ite_true,Bool.not_true,one_mul]
  have h := lossAtLength_scale w size D hp false 1 L k
  rw [mul_one] at h
  rw [h]

end Zsqrt3Chen.HinzRosserLevelRecursion

end

section
namespace Zsqrt3Chen.HinzRosserFixedLength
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
        exact fun h=> hne (List.length_eq_zero_iff.mp (of_decide_eq_true h))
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
    (L : List M) (hw : ∀ p∈L,0≤ w p ∧ w p≤1) (k : ℕ) :
    (k.factorial:ℝ)*(((firstBreaches stop even d L).filter (fun s => decide (s.1.length=k))).map
      (positiveLoss w)).sum ≤ (L.map w).sum^k := by
  rw [←lossAtLength_eq_filter]
  exact factorial_lossAtLength_le w stop even d L hw k

end Zsqrt3Chen.HinzRosserFixedLength

end

section
namespace Zsqrt3Chen.HinzRosserTotalRecurrence
open HinzRosserPruning HinzRosserFirstBreach HinzRosserPositiveLoss HinzRosserMainRecurrence
open HinzRosserLevelRecursion
open scoped Classical
variable {M : Type*} [Monoid M]

noncomputable def totalLoss (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M) : ℝ :=
  ((firstBreaches stop even d L).map (positiveLoss w)).sum

private theorem scale_sum {α : Type*} (c : ℝ) (f : α→ℝ) (L : List α) :
    (L.map (fun t => c*f t)).sum = c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,mul_add]

theorem totalLoss_cons (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d p : M) (L : List M) :
    totalLoss w stop even d (p::L) =
      totalLoss w stop even d L +
        if even || !(stop (d*p) p) then w p*totalLoss w stop (!even) (d*p) L
        else w p*exactMass w L := by
  unfold totalLoss
  simp only [firstBreaches,List.map_append,List.sum_append]
  congr 1
  cases h : even || !(stop (d*p) p)
  · simp [h,positiveLoss]
  · simp only [h,if_pos rfl,if_true,List.map_map,Function.comp_def,positiveLoss,List.map_cons,List.prod_cons]
    simp_rw [mul_assoc]
    rw [scale_sum]; rfl


theorem lower_totalLoss_cons (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {p : M} (hp : 0< size p)
    (L : List M) :
    totalLoss w (normStop size D) true 1 (p::L) =
      totalLoss w (normStop size D) true 1 L +
        w p*totalLoss w (normStop size (D/size p)) false 1 L := by
  rw [totalLoss_cons]
  simp only [Bool.true_or,ite_true,Bool.not_true,one_mul]
  unfold totalLoss
  have h := breaches_scale size D hp false 1 L
  rw [mul_one] at h
  rw [h]

theorem upper_totalLoss_cons_of_cube_le (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {p : M}
    (hp : 0< size p) (hD : (size p)^3≤ D) (L : List M) :
    totalLoss w (normStop size D) false 1 (p::L) =
      totalLoss w (normStop size D) false 1 L +
        w p*totalLoss w (normStop size (D/size p)) true 1 L := by
  rw [totalLoss_cons]
  have he : ¬ D < size p*(size p)^2 := not_lt_of_ge (by convert hD using 1 <;> ring)
  simp only [Bool.false_or,one_mul,normStop,he,decide_false,Bool.not_false,ite_true]
  unfold totalLoss
  have h := breaches_scale size D hp true 1 L
  rw [mul_one] at h
  rw [h]

end Zsqrt3Chen.HinzRosserTotalRecurrence

end

section
namespace Zsqrt3Chen.HinzColemanExactStep
open HinzRosserPruning HinzRosserFirstBreach HinzRosserMainRecurrence
open HinzRosserPositiveLoss HinzRosserTotalRecurrence HinzRosserLevelRecursion
open HinzColemanRecursionIntegral HinzColemanPrimeMeasure HinzColemanGrid HinzIdealRosser
open HinzSieveTailMass HinzVaughan HinzDivisorMoment HinzSwitch HinzIdealMertens
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def suffixRows {α : Type*} : List α→List (α×List α)
  | [] => []
  | p::L => (p,L)::suffixRows L

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem suffixRow_mem {α : Type*} {L : List α} {z : α×List α}
    (hz : z∈suffixRows L) : z.1∈L ∧ z.2.Sublist L := by
  induction L with
  | nil => simp [suffixRows] at hz
  | cons p L ih =>
    rw [suffixRows,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact ⟨List.mem_cons_self,(List.Sublist.refl _).cons _⟩
    · obtain ⟨hp,hs⟩ := ih hz
      exact ⟨List.mem_cons_of_mem _ hp,hs.cons _⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem suffixRow_order {α : Type*} {R : α→α→Prop} {L : List α}
    (hL : L.Pairwise R) {z : α×List α} (hz : z∈suffixRows L) :
    ∀ p∈z.2,R z.1 p := by
  induction L with
  | nil => simp [suffixRows] at hz
  | cons p L ih =>
    rw [suffixRows,List.mem_cons] at hz
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hL
    rcases hz with rfl|hz
    · exact h1
    · exact ih h2 hz

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def rawChild (D : ℝ) (even : Bool) (p : Id) (L : List Id) : ℝ :=
  if even || !(normStop idealSize D p p) then
    totalLoss directDensity (normStop idealSize (D/normI p)) (!even) 1 L
  else exactMass directDensity L

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem rawChild_eq_divided (D : ℝ) (even : Bool) (p : Id) (L : List Id) (hp : Prime p) :
    rawChild D even p L =
      (if even || !(normStop idealSize D p p) then
        totalLoss directDensity (normStop idealSize D) (!even) p L
       else exactMass directDensity L) := by
  have h3 := GoldenDirectSieve.ge_two_norm hp
  unfold rawChild
  split
  · unfold totalLoss
    have h := breaches_scale idealSize D (show 0 < idealSize p by change 0 < normI p; linarith)
      (!even) (1:Id) L
    rw [mul_one] at h
    rw [h]
    rfl
  · rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem totalLoss_eq_suffix_rows (D : ℝ) (even : Bool) (L : List Id) (hP : ∀ p∈L,Prime p) :
    totalLoss directDensity (normStop idealSize D) even 1 L =
      ((suffixRows L).map (fun z=> directDensity z.1*rawChild D even z.1 z.2)).sum := by
  induction L with
  | nil => simp [totalLoss,firstBreaches,suffixRows]
  | cons p L ih =>
    rw [totalLoss_cons,one_mul,ih (fun q hq=> hP q (List.mem_cons_of_mem _ hq))]
    simp only [suffixRows,List.map_cons,List.sum_cons]
    rw [add_comm]
    have hp := hP p List.mem_cons_self
    rw [rawChild_eq_divided D even p L hp]
    split <;> simp_all

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def normalizedLoss (D x : ℝ) (even : Bool) (L : List Id) : ℝ :=
  sieveParam D x*(totalLoss directDensity (normStop idealSize D) even 1 L/exactMass directDensity L)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def childNormalized (D : ℝ) (even : Bool) (p : Id) (L : List Id) : ℝ :=
  rawChild D even p L / exactMass directDensity L

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def suffixMeasure (L : List Id) (z : Id×List Id) : ℝ :=
  directDensity z.1 * exactMass directDensity z.2 / exactMass directDensity L

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem normalizedLoss_exact_step (D x : ℝ) (even : Bool) (L : List Id) (hP : ∀ p∈L,Prime p) :
    normalizedLoss D x even L =
      ((suffixRows L).map (fun z=> sieveParam D x*suffixMeasure L z*childNormalized D even z.1 z.2)).sum := by
  unfold normalizedLoss
  rw [totalLoss_eq_suffix_rows D even L hP]
  have h0 := (positive_exactMass L hP).ne'
  let f (z : Id×List Id) := directDensity z.1*rawChild D even z.1 z.2
  let c := sieveParam D x/exactMass directDensity L
  have he : ∀ z∈suffixRows L,
      sieveParam D x*suffixMeasure L z*childNormalized D even z.1 z.2 = c*f z := by
    intro z hz
    have hz0 := (positive_exactMass z.2 (fun p hp=> hP p ((suffixRow_mem hz).2.subset hp))).ne'
    dsimp [suffixMeasure,childNormalized,c,f]
    field_simp [h0,hz0]
  rw [List.map_congr_left he]
  have hh : ∀ A : List (Id×List Id), (A.map (fun z=> c*f z)).sum=c*(A.map f).sum := by
    intro A
    induction A with
    | nil => simp
    | cons z A ih => simp [ih,mul_add]
  rw [hh]
  dsimp only [c,f]
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem childNormalized_breach (D : ℝ) (p : Id) (L : List Id)
    (hP : ∀ q∈L,Prime q) (hb : normStop idealSize D p p=true) :
    childNormalized D false p L=1 := by
  simp [childNormalized,rawChild,hb,(positive_exactMass L hP).ne']

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem childNormalized_continue (D : ℝ) (even : Bool) (p : Id) (L : List Id)
    (ha : (even || !(normStop idealSize D p p))=true)
    (h : sieveParam (D/normI p) (normI p)≠0) :
    childNormalized D even p L =
      normalizedLoss (D/normI p) (normI p) (!even) L / sieveParam (D/normI p) (normI p) := by
  simp only [childNormalized,rawChild,ha,ite_true,normalizedLoss]
  rw [mul_comm, mul_div_cancel_right₀ _ h]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem suffixCoeff_exact (L : List Id) (n : ℕ) :
    normalizedPrimeCoeff L n =
      ((suffixRows L).map (fun z=> if idealNatNorm z.1=n then suffixMeasure L z else 0)).sum := by
  let V := exactMass directDensity L
  have he (A : List Id) :
      normCoeff idealNatNorm directDensity A n/V =
      ((suffixRows A).map (fun z=> if idealNatNorm z.1=n then
        directDensity z.1*exactMass directDensity z.2/V else 0)).sum := by
    induction A with
    | nil => simp [normCoeff,suffixRows]
    | cons p A ih =>
      simp only [normCoeff,suffixRows,List.map_cons,List.sum_cons,add_div,ih]
      split <;> simp_all
  exact he L

end Zsqrt3Chen.HinzColemanExactStep

end

section
namespace Zsqrt3Chen.HinzColemanCell
open HinzColemanExactStep HinzColemanGrid HinzColemanRecursionIntegral
open HinzColemanPrimeMeasure HinzIdealMertens HinzSieveTailMass HinzSieveDimensionOne
open HinzRosserMainRecurrence HinzVaughan HinzDivisorMoment HinzSwitch
open Filter
open scoped Classical BigOperators Topology

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
theorem prefix_eq_suffix_measure (L : List Id) {t : ℝ} (ht : 0≤ t) :
    realPrefix (normalizedPrimeCoeff L) t =
      ((suffixRows L).map (fun z=> if normI z.1≤ t then suffixMeasure L z else 0)).sum := by
  let V := exactMass directDensity L
  have he (A : List Id) :
      realPrefix (normCoeff idealNatNorm directDensity A) t/V =
      ((suffixRows A).map (fun z=> if normI z.1≤ t then directDensity z.1*exactMass directDensity z.2/V else 0)).sum := by
    induction A with
    | nil => simp [realPrefix,normCoeff,suffixRows]
    | cons p A ih =>
      rw [realPrefix_normCoeff_cons idealNatNorm directDensity ht]
      simp only [add_div,ih,suffixRows,List.map_cons,List.sum_cons]
      change (if normI p≤ t then directDensity p*exactMass directDensity A else 0)/V + _ = _
      split <;> simp_all
  rw [normalized_prefix_def]
  exact he L

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
theorem prefix_diff_eq_suffix_cell (L : List Id) {a b : ℝ} (ha : 0≤ a) (hab : a≤ b) :
    realPrefix (normalizedPrimeCoeff L) b-realPrefix (normalizedPrimeCoeff L) a =
      ((suffixRows L).map (fun z=> if a< normI z.1 ∧ normI z.1≤ b then suffixMeasure L z else 0)).sum := by
  rw [prefix_eq_suffix_measure L (ha.trans hab),prefix_eq_suffix_measure L ha]
  let f (z : Id×List Id) := if normI z.1≤ b then suffixMeasure L z else 0
  let g (z : Id×List Id) := if normI z.1≤ a then suffixMeasure L z else 0
  have he (z : Id×List Id) :
      f z-g z=(if a< normI z.1 ∧ normI z.1≤ b then suffixMeasure L z else 0) := by
    dsimp [f,g]
    by_cases ha' : normI z.1≤ a
    · simp [ha',ha'.trans hab,not_lt_of_ge ha']
    · by_cases hb' : normI z.1≤ b <;> simp [ha',hb',lt_of_not_ge ha']
  have hh (A : List (Id×List Id)) :
      (A.map f).sum-(A.map g).sum=(A.map (fun z=> f z-g z)).sum := by
    induction A with
    | nil => simp
    | cons z A ih =>
      simp only [List.map_cons,List.sum_cons,←ih]
      ring
  rw [hh]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun z _=> he z

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
private theorem suffixMeasure_nonneg (L : List Id) (hP : ∀ p∈L,Prime p)
    {z : Id×List Id} (hz : z∈suffixRows L) : 0≤ suffixMeasure L z := by
  obtain ⟨h1,h2⟩ := suffixRow_mem hz
  have hN := GoldenDirectSieve.ge_two_norm (hP z.1 h1)
  have hCap := GoldenDirectSieve.sieveN_ge z.1
  have hPos := positive_exactMass z.2 (fun p hp=> hP p (h2.subset hp))
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith : 0≤ GoldenDirectSieve.sieveN z.1-1)) hPos.le)
    (positive_exactMass L hP).le


set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
theorem actual_child_cell_bound {r s D x b a C : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x)
    (ha : 2< a) (hab : a≤ b) (hbx : b≤ x) (hD : 1< D) (hC : 0≤ C)
    (F : Id×List Id→ℝ)
    (hF : ∀ z∈suffixRows L, a< normI z.1 → normI z.1≤ b → F z≤ C) :
    let K := sieveDensityConstant r s
    let u := sieveParam D b
    let v := sieveParam D a
    sieveParam D x *
      ((suffixRows L).map (fun z=> if a< normI z.1 ∧ normI z.1≤ b then suffixMeasure L z*F z else 0)).sum≤
        C*((1+K*u/Real.log D)*(v-u+K*v^2/Real.log D)) := by
  have hx1 : 1< x := by linarith [ha,hab,hbx]
  have hs := (sieveParam_pos hD hx1).le
  let RR := suffixRows L
  let B (z : Id×List Id) := if a< normI z.1 ∧ normI z.1≤ b then suffixMeasure L z else 0
  let Q (z : Id×List Id) := if a< normI z.1 ∧ normI z.1≤ b then suffixMeasure L z*F z else 0
  have hB : ∀ z∈RR,Q z≤ C*B z := by
    intro z hz
    by_cases hi : a< normI z.1 ∧ normI z.1≤ b
    · simp only [Q,B,ite_eq_left hi]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hF z hz hi.1 hi.2) (suffixMeasure_nonneg L hP hz)
    · simp [Q,B,hi]
  have hSum : (RR.map Q).sum≤ C*(RR.map B).sum := by
    have hh (T : List (Id×List Id)) (hd : T.Sublist RR) : (T.map Q).sum≤ C*(T.map B).sum := by
      induction T with
      | nil => simp
      | cons z T ih =>
        simp only [List.map_cons,List.sum_cons,mul_add]
        exact add_le_add (hB z (hd.subset List.mem_cons_self)) (ih ((List.sublist_cons_self _ _).trans hd))
    exact hh RR (List.Sublist.refl _)
  have hN := normalizedPrimeCoeff_scaled_bin ht hn hr L hL hord hP hNx ha hab hbx hD
  rw [prefix_diff_eq_suffix_cell L (by linarith) hab] at hN
  refine (mul_le_mul_of_nonneg_left hSum hs).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hN hC


set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
theorem grid_slack_sliding {K h S : ℝ} (hK : 0≤ K) (hh : 0< h) (hh1 : h≤1) (_hS : 0< S) :
    ∃ D₀ : ℝ, 1< D₀ ∧ ∀ D≥ D₀, ∀ {u v : ℝ},
      1≤ u → u≤ v → v-u≤ h → v≤ S*(1+Real.log (Real.log D)) →
      (1+K*u/Real.log D)*(v-u+K*v^2/Real.log D)≤(101/100:ℝ)*h := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (switch_eventually_log_pow_le 2 (by norm_num : (0:ℝ)<1/2))
  let R := max 1 (300*K*S^2/h)
  let D₀ := Real.exp (max X (R^2))
  have hR : 1≤ R := le_max_left _ _
  have hD₀ : 1< D₀ := by
    unfold D₀
    apply Real.one_lt_exp_iff.mpr
    exact (pow_pos (zero_lt_one.trans_le hR) 2).trans_le (le_max_right _ _)
  refine ⟨D₀,hD₀,?_⟩
  intro D hD u v hu huv hw hv
  let T := Real.log D
  have hT : max X (R^2)≤ T := by
    simpa only [D₀,Real.log_exp,T] using Real.log_le_log (Real.exp_pos (max X (R^2))) hD
  have hTR : R^2≤ T := (le_max_right _ _).trans hT
  have hR0 := zero_lt_one.trans_le hR
  have hT0 := (sq_pos_of_pos hR0).trans_le hTR
  have hTv : (1+Real.log T)^2≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact hX T ((le_max_left _ _).trans hT)
  have hRS : R≤ Real.sqrt T := Real.le_sqrt_of_sq_le hTR
  have hv1 := hu.trans huv
  have hvc : v^2≤ S^2*Real.sqrt T := by
    exact (pow_le_pow_left₀ (zero_le_one.trans hv1) hv 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hTv (sq_nonneg _))
  have hPc : K*S^2≤(h/300)*Real.sqrt T := by
    have hk := (div_le_iff₀ hh).mp ((le_max_right 1 (300*K*S^2/h)).trans hRS)
    nlinarith only [hk]
  have he : K*v^2/T≤ h/300 := by
    apply (div_le_iff₀ hT0).mpr
    calc
      _ ≤ K*(S^2*Real.sqrt T) := mul_le_mul_of_nonneg_left hvc hK
      _ = (K*S^2)*Real.sqrt T := by ring
      _ ≤ (h/300)*Real.sqrt T*Real.sqrt T := mul_le_mul_of_nonneg_right hPc (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc,←pow_two,Real.sq_sqrt hT0.le]
  have h1 : K*u/T≤ h/300 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (huv.trans ?_) hK) hT0.le).trans he
    exact le_self_pow₀ hv1 (by decide : (2:ℕ)≠0)
  calc
    _ ≤ (1+h/300)*(h+h/300) := mul_le_mul (add_le_add le_rfl h1) (add_le_add hw he)
      (by positivity [sub_nonneg.mpr huv]) (by positivity)
    _ ≤ _ := by
      have hh2 : h*h≤ h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh1 hh.le
      nlinarith only [hh2,hh]

end Zsqrt3Chen.HinzColemanCell

end

section
namespace Zsqrt3Chen.HinzColemanGridGeometry
open HinzColemanRecursionIntegral

set_option maxHeartbeats 500000 in
theorem sieveParam_antitone {D y x : ℝ} (hD : 1< D) (hy : 1< y) (hyx : y≤ x) :
    sieveParam D x≤ sieveParam D y := by
  unfold sieveParam
  exact div_le_div_of_nonneg_left (Real.log_pos hD).le (Real.log_pos hy)
    (Real.log_le_log (zero_lt_one.trans hy) hyx)

set_option maxHeartbeats 500000 in
theorem sieveParam_power_exact {D u : ℝ} (hD : 1< D) (hu : 0< u) :
    sieveParam D (D^(u⁻¹)) = u := by
  unfold sieveParam
  rw [Real.log_rpow (zero_lt_one.trans hD)]
  field_simp [(Real.log_pos hD).ne',hu.ne']

set_option maxHeartbeats 500000 in
theorem child_level_bounds {D p k : ℝ} (hD : 1< D) (hp : 1< p) (hk : 1< k)
    (hs : k≤ sieveParam D p) :
    k-1≤ sieveParam (D/p) p ∧ (1-k⁻¹)*Real.log D≤ Real.log (D/p) ∧ 1< D/p := by
  have hD0 := zero_lt_one.trans hD
  have hp0 := zero_lt_one.trans hp
  have hpL := Real.log_pos hp
  have hDL := Real.log_pos hD
  have hk0 := zero_lt_one.trans hk
  have hle : Real.log p ≤ Real.log D/k :=
    (le_div_iff₀ hk0).mpr ((mul_comm _ _).trans_le ((le_div_iff₀ hpL).mp hs))
  have he := sieveParam_child hD0 hp
  refine ⟨he ▸ sub_le_sub_right hs 1,?_ ,?_⟩
  · rw [Real.log_div hD0.ne' hp0.ne']
    rw [sub_mul,one_mul,←div_eq_inv_mul]
    linarith only [hle]
  · have hK : Real.log D/k < Real.log D := by
      apply (div_lt_iff₀ hk0).mpr
      exact (by simpa only [mul_one] using mul_lt_mul_of_pos_left hk hDL :
        Real.log D < Real.log D*k)
    have hLp : Real.log p< Real.log D := hle.trans_lt hK
    have hlog : 0< Real.log (D/p) := by rw [Real.log_div hD0.ne' hp0.ne']; linarith
    exact (Real.log_pos_iff (div_pos hD0 hp0).le).mp hlog


set_option maxHeartbeats 500000 in
theorem reciprocal_norm_cell {D u v p : ℝ} (hD : 1< D) (hu : 0< u) (huv : u< v)
    (ha : D^(v⁻¹)< p) (hb : p≤ D^(u⁻¹)) :
    u≤ sieveParam D p ∧ sieveParam D p< v := by
  have hv := hu.trans huv
  have ha1 : 1< D^(v⁻¹) := Real.one_lt_rpow hD (inv_pos.mpr hv)
  have hp := ha1.trans ha
  refine ⟨?_ ,?_⟩
  · rw [←sieveParam_power_exact hD hu]
    exact sieveParam_antitone hD hp hb
  · rw [←sieveParam_power_exact hD hv]
    unfold sieveParam
    have hLog := Real.log_lt_log (zero_lt_one.trans ha1) ha
    exact div_lt_div_of_pos_left (Real.log_pos hD) (Real.log_pos ha1) hLog

end Zsqrt3Chen.HinzColemanGridGeometry

end

section
namespace Zsqrt3Chen.HinzRosserUpperBase
open HinzColemanPrimeMeasure HinzSieveTailMass HinzRosserPruning HinzRosserMainRecurrence HinzIdealRosser
open HinzSieveFactorialMass HinzSieveDimensionOne
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI HinzSwitch
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


theorem upper_one_loss_eq_upperMass (w : Id→ℝ) (L : List Id) {y : ℝ} (hy : 0≤ y) :
    lossAtLength w (normStop idealSize (y^3)) false 1 L 1 =
      upperMass idealNatNorm w y L := by
  induction L with
  | nil => simp [lossAtLength,upperMass]
  | cons p L ih =>
    have hp : 0≤ normI p := Nat.cast_nonneg _
    have he : (y^3 < idealSize (1*p)*(idealSize p)^2) ↔ y < normI p := by
      change y^3 < normI (1*p)*(normI p)^2 ↔ _
      rw [one_mul,show normI p*(normI p)^2=(normI p)^3 by ring]
      simpa [pow_lt_pow_iff_left₀ hy hp] using (pow_lt_pow_iff_left₀ hy hp (by norm_num : (3:ℕ)≠0))
    rw [one_mul] at he
    have hz : lossAtLength w (normStop idealSize (y^3)) true p L 0=0 := by cases L <;> rfl
    rw [lossAtLength,ih,upperMass]
    by_cases h : y < normI p
    · have hh := not_le_of_gt (he.mpr h)
      simp [normStop,hh,add_comm,show y<(idealNatNorm p:ℝ) from h]
    · have hh : idealSize p*(idealSize p)^2≤ y^3 := le_of_not_gt (fun g=> h (he.mp g))
      simp [normStop,hh,hz,add_comm,show ¬y<(idealNatNorm p:ℝ) from h]

theorem upper_one_normalized_bound {r s x y : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hy : 2< y) (hyx : y≤ x) (L : List Id) (hL : L.Nodup)
    (hord : L.Pairwise (fun p q=> normI q≤ normI p)) (hP : ∀ p∈L,Prime p)
    (hx : ∀ p∈L,normI p≤ x) :
    lossAtLength directDensity (normStop idealSize (y^3)) false 1 L 1 /
      exactMass directDensity L ≤
      (Real.log x/Real.log y)*(1+sieveDensityConstant r s/Real.log y)-1 := by
  rw [upper_one_loss_eq_upperMass _ _ (by linarith)]
  have ho : L.Pairwise (fun p q=> idealNatNorm q ≤ idealNatNorm p) := by
    apply hord.imp
    intro p q h
    change (idealNatNorm q:ℝ) ≤ (idealNatNorm p:ℝ) at h
    exact_mod_cast h
  obtain ⟨A,B,he,ha,hb⟩ := norm_window_split idealNatNorm L y ho
  rw [he,upperMass_eq_window idealNatNorm directDensity A B y ha hb]
  apply primeWindow_normalized_upper ht hn hr hy hyx A B (he ▸ hL).of_append_left (he ▸ hP)
  intro p hp
  exact ⟨(ha p hp).le,hx p (he.symm ▸ List.mem_append.mpr (Or.inl hp))⟩

end Zsqrt3Chen.HinzRosserUpperBase

end
