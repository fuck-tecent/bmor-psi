import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series18
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series21
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series41
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series48

-- Adapted for this bundle from SuperPolyChar2.Part63S94Ch3CRTBox. See entry for licenses and changes.
section Part63S94Ch3CRTBox
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite51x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def rowCell (n : ℕ) (h : K[X]) (i j : ℕ) : ℝ :=
  movingGatedBracket n h (movingMuRow i) (movingMuRow j)

set_option maxHeartbeats 4000000 in
def errorCell (n : ℕ) (h : K[X]) (i j : ℕ) : ℝ :=
  rowCell n h i j/(qK K:ℝ)^n-fullMean h*pairMean h i j

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem q_gt_zero : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem one_le_q : 1≤(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))

set_option maxHeartbeats 4000000 in
theorem cell_error_exp {η : ℝ} (hp : 0<η) :
    ∃ C : ℝ, 0< C ∧ ∀ {n i j t : ℕ} {h : K[X]}, h ≠ 0 → h.degree< n →
      i+j+t≤ n → |errorCell n h i j| ≤ C*(qK K:ℝ)^(3*η*n-t:ℝ) := by
  obtain ⟨C,c0,HC⟩ := tauK_le_const_mul_rpow (K:=K) hp
  obtain ⟨D,d0,HD⟩ := compactLow_shift_divisor_bound (K:=K) hp
  let q : ℝ := qK K
  have q0 : 0< q := q_gt_zero
  have q1 : 1≤ q := one_le_q
  refine ⟨(C^2+1)*D,by positivity,?_⟩
  intro n i j t h h0 hd hb
  let p := q^(η*(n:ℝ))
  have p0 : 0< p := Real.rpow_pos_of_pos q0 _
  have p1 : 1≤ p := Real.one_le_rpow q1 (by positivity)
  have hf (F : MonicDegK K n) : |legalRows h i j F.val|≤(C*p)^2 := by
    have fm := mem_monic_layer.mpr F.prop
    have gm := mem_monic_layer.mp (MovingPrimePower.shift_mem hd fm)
    have h1 := HC F.val F.prop.1
    have h2 := HC (F.val+h) gm.1
    rw [F.prop.2] at h1
    rw [gm.2] at h2
    apply (legalRows_tau h i j F.prop.1.ne_zero gm.1.ne_zero).trans
    rw [pow_two]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have h_n : h.natDegree≤ n := ((natDegree_lt_iff_degree_lt h0).mpr hd).le
  have hcap : ((monicDivisorsK h).card:ℝ)≤ D*p :=
    (HD h h0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_left (by exact_mod_cast h_n) hp.le)) d0.le)
  have bcap : (C*p)^2+1≤(C^2+1)*p^2 := by
    have p2 : 1≤ p^2 := one_le_pow₀ p1
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add (le_refl _) p2
  have pc : p^3 = q^(3*η*n:ℝ) := by
    unfold p
    rw [←Real.rpow_mul_natCast q0.le]
    congr 1
    norm_num
    ring
  have exp_eq : p^3/q^t = q^(3*η*n-t:ℝ) := by
    rw [pc,Real.rpow_sub q0,Real.rpow_natCast]
  change |errorCell n h i j|≤(C^2+1)*D*q^(3*η*n-t:ℝ)
  calc
    _ ≤ ((C*p)^2+1)*((monicDivisorsK h).card:ℝ)/q^t :=
      actual_cell_compare hb h0 (by positivity) hf
    _ ≤ ((C^2+1)*p^2)*(D*p)/q^t :=
      div_le_div_of_nonneg_right (mul_le_mul bcap hcap
        (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (C^2+1)*D*(p^3/q^t) := by ring
    _ = _ := by rw [exp_eq]

set_option maxHeartbeats 4000000 in
theorem s94_pure_cell_exp :
    ∃ C : ℝ, 0< C ∧ ∀ {n i j : ℕ} {h : K[X]}, h≠0 → h.degree< n →
      i+j+n/2500≤ n → |errorCell n h i j|≤ C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  obtain ⟨C,c0,HC⟩ := cell_error_exp (K:=K) (η:=(1/200000:ℝ)) (by norm_num)
  let q : ℝ := qK K
  have q0 : 0< q := q_gt_zero
  have q1 : 1≤ q := one_le_q
  refine ⟨C*q,mul_pos c0 q0,?_⟩
  intro n i j h h0 hd hb
  have nr : (n:ℝ)<2500*((n/2500:ℕ)+1:ℝ) := by exact_mod_cast
    (show n<2500*(n/2500+1) by omega)
  have ex : 3*(1/200000:ℝ)*n-(n/2500:ℕ)≤1-(77/200000:ℝ)*n := by linarith only [nr]
  calc
    _ ≤ C*q^(3*(1/200000:ℝ)*n-(n/2500:ℕ):ℝ) := HC h0 hd hb
    _ ≤ C*q^(1-(77/200000:ℝ)*n) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 ex) c0.le
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q0,Real.rpow_one,←neg_mul,mul_assoc]

set_option maxHeartbeats 4000000 in
def fullBox (n : ℕ) : Finset (ℕ×ℕ) := (range (n+1)) ×ˢ (range (n+1))
set_option maxHeartbeats 4000000 in
def pureBox (n t : ℕ) : Finset (ℕ×ℕ) := (fullBox n).filter (fun p => p.1+p.2+t≤ n)
set_option maxHeartbeats 4000000 in
def cornerBox (n t : ℕ) : Finset (ℕ×ℕ) := (fullBox n).filter (fun p => n< p.1+p.2+t)

set_option maxHeartbeats 4000000 in
def idealWeighted (n : ℕ) (h : K[X]) (w v : ℕ→ℝ) : ℝ :=
  ∑ p∈ fullBox n,w p.1*v p.2*(fullMean h*pairMean h p.1 p.2)

set_option maxHeartbeats 4000000 in
def weightedBoxError (B : Finset (ℕ×ℕ)) (n : ℕ) (h : K[X]) (w v : ℕ→ℝ) : ℝ :=
  ∑ p∈ B,w p.1*v p.2*errorCell n h p.1 p.2

set_option maxHeartbeats 4000000 in
theorem actual_divisor_expansion {n : ℕ} {h : K[X]} (hh : h.degree< n) (w v : ℕ→ℝ) :
    movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n v) =
      ∑ p∈ fullBox n,w p.1*v p.2*rowCell n h p.1 p.2 := by
  unfold movingSmoothDivisor fullBox rowCell
  rw [movingGatedBracket_linear_left,sum_product]
  apply sum_congr rfl
  intro i _
  rw [movingGatedBracket_linear_right n hh]
  simp only [mul_sum,mul_assoc]

set_option maxHeartbeats 4000000 in
theorem actual_divisor_error_split {n : ℕ} {h : K[X]} (hd : h.degree< n) (t : ℕ) (w v : ℕ→ℝ) :
    movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n v)/(qK K:ℝ)^n -
      idealWeighted n h w v =
        weightedBoxError (pureBox n t) n h w v + weightedBoxError (cornerBox n t) n h w v := by
  rw [actual_divisor_expansion hd,sum_div]
  unfold idealWeighted weightedBoxError
  have sides : (fullBox n).filter (fun p=>¬ p.1+p.2+t≤ n) = cornerBox n t := by simp [cornerBox,not_le]
  rw [pureBox,←sides,sum_filter_add_sum_filter_not,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  unfold errorCell
  ring

set_option maxHeartbeats 4000000 in
theorem s94_pure_box_exp :
    ∃ C : ℝ, 0< C ∧ ∀ {n : ℕ} {h : K[X]}, h≠0 → h.degree< n →
      ∀ (w v : ℕ→ℝ) {A B : ℝ}, 0≤ A → 0≤ B →
       (∀ i, i≤ n → |w i|≤ A) → (∀ j, j≤ n → |v j|≤ B) →
        |weightedBoxError (pureBox n (n/2500)) n h w v| ≤
          ((n:ℝ)+1)^2*A*B*C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  obtain ⟨C,c0,HC⟩ := s94_pure_cell_exp (K:=K)
  refine ⟨C,c0,?_⟩
  intro n h h0 hd w v A B a0 b0 WA WB
  let q : ℝ := qK K
  let F := pureBox n (n/2500)
  let U := A*B*(C*q^(-(77/200000:ℝ)*n))
  have pU : 0≤ U := by unfold U q; positivity
  have sizeN : F.card≤(n+1)^2 := by
    calc
      _ ≤ (fullBox n).card := card_le_card (filter_subset ..)
      _ = _ := by simp [fullBox,pow_two]
  have size : (F.card:ℝ)≤((n:ℝ)+1)^2 := by exact_mod_cast sizeN
  change |∑ p∈ F,w p.1*v p.2*errorCell n h p.1 p.2|≤_
  calc
    _ ≤ ∑ p∈ F,|w p.1*v p.2*errorCell n h p.1 p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p∈ F,U := by
      apply sum_le_sum
      intro p hp
      have hf := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_product.mp hf.1
      have iN := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have jN := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have z := HC h0 hd hf.2
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (WA _ iN) (WB _ jN) (abs_nonneg _) a0) z
        (abs_nonneg _) (mul_nonneg a0 b0)
    _ = (F.card:ℝ)*U := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((n:ℝ)+1)^2*U := mul_le_mul_of_nonneg_right size pU
    _ = _ := by unfold U q; ring

end
end SuperPolyChar2.Part63.S94Ch3

end Part63S94Ch3CRTBox

-- Adapted for this bundle from SuperPolyChar2.Part63S94Ch3GateLayer. See entry for licenses and changes.
section Part63S94Ch3GateLayer
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite51x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def physicalTagMass (n : ℕ) (h : K[X]) (i j : ℕ) (C : K[X]) : ℝ :=
  ∑ D∈ monics K i,∑ E∈ monics K j,legalWeight h D E * (compactCRTLayer n (D*C) E h).card

set_option maxHeartbeats 4000000 in
theorem gate_layer_reindex {n i j : ℕ} {h C : K[X]} (hc : C∣h) :
    (∑ F : MonicDegK K n,(if C∣F.val then (muK C:ℝ) else 0)*legalRows h i j F.val) =
      (muK C:ℝ)*physicalTagMass n h i j C := by
  unfold legalRows physicalTagMass
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  by_cases H : Legal h D E
  · have dC : IsCoprime D C := H.1.of_isCoprime_of_dvd_right hc
    have heq :
        (∑ F : MonicDegK K n,(if C∣F.val then (muK C:ℝ) else 0)*
          (if D∣F.val ∧ E∣F.val+h then legalWeight h D E else 0)) =
          ∑ _F∈ compactCRTLayer n (D*C) E h, (muK C:ℝ)*legalWeight h D E := by
      unfold compactCRTLayer
      rw [sum_filter]
      apply sum_congr rfl
      intro F _
      have e : D*C∣F.val ↔ D∣F.val ∧ C∣F.val :=
        ⟨fun g => ⟨(dvd_mul_right D C).trans g,(dvd_mul_left C D).trans g⟩,
         fun p => dC.mul_dvd p.1 p.2⟩
      rw [e]
      by_cases fD : D∣F.val <;> by_cases fC : C∣F.val <;> by_cases fE : E∣F.val+h <;>
        simp [fD,fC,fE]
    rw [heq,sum_const,nsmul_eq_mul]
    ring
  · simp [legalWeight,H]

set_option maxHeartbeats 4000000 in
theorem cut_physical_tags (n : ℕ) {h : K[X]} (h0 : h≠0) (i j t : ℕ) :
    (∑ F : MonicDegK K n,compactLowShortGate h t F.val * legalRows h i j F.val) =
      ∑ C∈ compactLowShortTags h t,(muK C:ℝ)*physicalTagMass n h i j C := by
  unfold compactLowShortGate
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro C cC
  exact gate_layer_reindex ((mem_monicDivisorsK h0).mp (mem_filter.mp (mem_filter.mp cC).1).1).2

set_option maxHeartbeats 4000000 in
theorem physical_tag_in_crt {n i j : ℕ} {h C : K[X]}
    (cm : C.Monic) (ch : C∣h) (hn : i+j+C.natDegree≤ n) :
    physicalTagMass n h i j C/(qK K:ℝ)^n = pairMean h i j/(qK K:ℝ)^C.natDegree := by
  have q0 : (qK K:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  unfold physicalTagMass pairMean
  simp only [sum_div]
  apply sum_congr rfl
  intro D hD
  apply sum_congr rfl
  intro E hE
  by_cases H : Legal h D E
  · obtain ⟨dm,dd⟩ := mem_monic_layer.mp hD
    obtain ⟨em,ed⟩ := mem_monic_layer.mp hE
    have cc : IsCoprime (D*C) E := H.2.2.mul_left ((H.2.1.of_isCoprime_of_dvd_right ch).symm)
    have d' : (D*C).natDegree+E.natDegree = (i+j)+C.natDegree := by
      rw [dm.natDegree_mul cm,dd,ed]
      omega
    have card := card_compactCRTLayer_coprime h (dm.mul cm) em cc (d'.trans_le hn)
    rw [card,d',Nat.cast_pow]
    have p : (qK K:ℝ)^n = (qK K:ℝ)^(n-(i+j+C.natDegree)) *
      ((qK K:ℝ)^(i+j)*(qK K:ℝ)^C.natDegree) := by
      rw [←pow_add,←pow_add,Nat.sub_add_cancel hn]
    nth_rw 1 [p]
    field_simp
  · simp [legalWeight,H]

set_option maxHeartbeats 4000000 in
def shortTagError (n : ℕ) (h : K[X]) (i j t : ℕ) : ℝ :=
  ∑ C∈ compactLowShortTags h t,(muK C:ℝ)*
    (physicalTagMass n h i j C/(qK K:ℝ)^n - pairMean h i j/(qK K:ℝ)^C.natDegree)

set_option maxHeartbeats 4000000 in
theorem cut_physical_minus_ideal (n : ℕ) {h : K[X]} (h0 : h≠0) (i j t : ℕ) :
    (∑ F : MonicDegK K n,compactLowShortGate h t F.val * legalRows h i j F.val)/(qK K:ℝ)^n -
      shortMean h t*pairMean h i j = shortTagError n h i j t := by
  rw [cut_physical_tags n h0,shortMean,sum_mul,sum_div,←sum_sub_distrib]
  unfold shortTagError
  exact sum_congr rfl (fun C _=> by ring)

set_option maxHeartbeats 4000000 in
theorem actual_error_minus_short_tags {n i j t : ℕ} (ht : t≤ n) {h : K[X]} (h0 : h≠0)
    {B : ℝ} (b0 : 0≤ B) (WB : ∀ F : MonicDegK K n, |legalRows h i j F.val|≤ B) :
    |errorCell n h i j-shortTagError n h i j t|≤
      (B+1)*((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^t := by
  let q : ℝ := qK K
  let p := pairMean h i j
  let a := rowCell n h i j/q^n
  let c := (∑ F : MonicDegK K n,compactLowShortGate h t F.val*legalRows h i j F.val)/q^n
  let U := ((monicDivisorsK h).card:ℝ)/q^t
  let s := shortMean h t
  let f := fullMean h
  have q0 : 0< q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have cut : shortTagError n h i j t = c-s*p := (cut_physical_minus_ideal n h0 i j t).symm
  have real : |a-c|≤ B*U := by
    unfold a c U rowCell
    rw [←sub_div, abs_div,abs_of_pos (pow_pos q0 _),true_cell_eq_legal,←sum_sub_distrib]
    have rt := compactLow_weighted_gate_error (D:=(1:K[X])) (M:=(1:K[X])) (b:=0)
      h0 isCoprime_one_right isCoprime_one_left ht
      (fun F : MonicDegK K n => legalRows h i j F.val) b0 WB
    simpa only [one_mul,add_zero] using rt.trans_eq (by ring)
  have ideal : |s*p-f*p|≤ U := by
    rw [←sub_mul,abs_mul]
    exact (mul_le_mul (ideal_long_gate h t) (pairMean_abs_le_one h i j)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [cut]
  change |(a-f*p)-(c-s*p)|≤(B+1)*((monicDivisorsK h).card:ℝ)/q^t
  rw [show (a-f*p)-(c-s*p) = (a-c)+(s*p-f*p) by ring]
  exact ((abs_add_le _ _).trans (add_le_add real ideal)).trans_eq (by unfold U; ring)

end
end SuperPolyChar2.Part63.S94Ch3

end Part63S94Ch3GateLayer

-- Adapted for this bundle from SuperPolyChar2.Part63S94Ch3TagToCell. See entry for licenses and changes.
section Part63S94Ch3TagToCell
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite51x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def tagDeviation (n : ℕ) (h : K[X]) (i j : ℕ) (C : K[X]) : ℝ :=
  physicalTagMass n h i j C/(qK K:ℝ)^n-pairMean h i j/(qK K:ℝ)^C.natDegree

set_option maxHeartbeats 4000000 in
theorem shortTagError_le {n i j t : ℕ} {h : K[X]} (h0 : h≠0) {V : ℝ} (v0 : 0≤ V)
    (H : ∀ C∈ compactLowShortTags h t, n < i + j + C.natDegree → |tagDeviation n h i j C|≤ V) :
    |shortTagError n h i j t|≤((monicDivisorsK h).card:ℝ)*V := by
  let U := compactLowShortTags h t
  have sub : U⊆ monicDivisorsK h := (filter_subset ..).trans (filter_subset ..)
  change |∑ C∈ U,(muK C:ℝ)*tagDeviation n h i j C|≤_
  calc
    _ ≤ ∑ C∈ U,|(muK C:ℝ)*tagDeviation n h i j C| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _C∈ U,V := by
      apply sum_le_sum
      intro C HC
      by_cases cut : i+j+C.natDegree≤ n
      · obtain ⟨cm,cd⟩ := (mem_monicDivisorsK h0).mp (sub HC)
        unfold tagDeviation
        rw [physical_tag_in_crt cm cd cut,sub_self,mul_zero,abs_zero]
        exact v0
      · rw [abs_mul,←one_mul V]
        exact mul_le_mul (by exact_mod_cast abs_muK_le_one C) (H C HC (lt_of_not_ge cut))
          (abs_nonneg _) (by norm_num)
    _ = (U.card:ℝ)*V := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) v0

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem s94_gate_truncation_exp :
    ∃ C : ℝ, 0< C ∧ ∀ {n i j : ℕ} {h : K[X]}, h≠0 → h.degree< n →
      |errorCell n h i j-shortTagError n h i j (n/2500)| ≤ C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  let η : ℝ := 1/200000
  have hη : 0<η := by unfold η; norm_num
  obtain ⟨C,c0,HC⟩ := tauK_le_const_mul_rpow (K:=K) hη
  obtain ⟨D,d0,HD⟩ := compactLow_shift_divisor_bound (K:=K) hη
  let q : ℝ := qK K
  have q0 : 0< q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have q1 : 1≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  refine ⟨(C^2+1)*D*q,by positivity,?_⟩
  intro n i j h h0 hd
  let p := q^(η*(n:ℝ))
  have p0 : 0< p := Real.rpow_pos_of_pos q0 _
  have p1 : 1≤ p := Real.one_le_rpow q1 (by positivity)
  have W (F : MonicDegK K n) : |legalRows h i j F.val|≤(C*p)^2 := by
    have GM := mem_monic_layer.mp (MovingPrimePower.shift_mem hd (mem_monic_layer.mpr F.prop))
    have h1 := HC F.val F.prop.1
    have h2 := HC (F.val+h) GM.1
    rw [F.prop.2] at h1
    rw [GM.2] at h2
    apply (legalRows_tau h i j F.prop.1.ne_zero GM.1.ne_zero).trans
    rw [pow_two]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have hn_h : h.natDegree≤ n := ((natDegree_lt_iff_degree_lt h0).mpr hd).le
  have Hh : ((monicDivisorsK h).card:ℝ)≤ D*p :=
    (HD h h0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hn_h) hη.le)) d0.le)
  have bound : (C*p)^2+1≤(C^2+1)*p^2 := by
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add (le_refl _) (one_le_pow₀ p1)
  have pc : p^3=q^(3*η*n:ℝ) := by
    unfold p
    rw [←Real.rpow_mul_natCast q0.le]
    congr 1
    norm_num
    ring
  have nr : (n:ℝ)<2500*((n/2500:ℕ)+1:ℝ) := by exact_mod_cast
    (show n<2500*(n/2500+1) by omega)
  have el : 3*η*n-(n/2500:ℕ)≤1-(77/200000:ℝ)*n := by
    dsimp [η]
    linarith only [nr]
  change _ ≤ (C^2+1)*D*q*q^(-(77/200000:ℝ)*n)
  calc
    _ ≤ ((C*p)^2+1)*((monicDivisorsK h).card:ℝ)/q^(n/2500) :=
      actual_error_minus_short_tags (by omega) h0 (by positivity) W
    _ ≤ ((C^2+1)*p^2)*(D*p)/q^(n/2500) :=
      div_le_div_of_nonneg_right (mul_le_mul bound Hh (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (C^2+1)*D*(p^3/q^(n/2500)) := by ring
    _ = (C^2+1)*D*q^(3*η*n-(n/2500:ℕ):ℝ) := by
      rw [pc,Real.rpow_sub q0,Real.rpow_natCast]
    _ ≤ (C^2+1)*D*q^(1-(77/200000:ℝ)*n) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 el) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q0,Real.rpow_one,←neg_mul,←mul_assoc]

set_option maxHeartbeats 4000000 in
theorem s94_cell_of_tag_exp :
    ∃ D : ℝ, 0< D ∧ ∀ {n i j : ℕ} {h : K[X]}, h≠0 → h.degree< n →
      ∀ {κ C : ℝ}, (71:ℝ)/200000≤κ → 0≤ C →
        (∀ R∈ compactLowShortTags h (n/2500), n < i + j + R.natDegree →
          |tagDeviation n h i j R|≤ C*(qK K:ℝ)^(-κ*n:ℝ)) →
          |errorCell n h i j|≤ D*(1+C)*(qK K:ℝ)^(-(7/20000:ℝ)*n) := by
  obtain ⟨D,d0,HD⟩ := s94_gate_truncation_exp (K:=K)
  obtain ⟨A,a0,HA⟩ := compactLow_shift_divisor_bound (K:=K) (η:=(1/200000:ℝ)) (by norm_num)
  let q : ℝ := qK K
  have q0 : 0< q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have q1 : 1≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  refine ⟨D+A,add_pos d0 a0,?_⟩
  intro n i j h h0 hd κ C kc c0 H
  have nn : (0:ℝ)≤ n := Nat.cast_nonneg _
  let d := q^(-(7/20000:ℝ)*n)
  have d0' : 0≤ d := Real.rpow_nonneg q0.le _
  have tail : |errorCell n h i j-shortTagError n h i j (n/2500)|≤ D*d :=
    (HD h0 hd).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q1 (by nlinarith only [nn])) d0.le)
  have hh : h.natDegree≤ n := ((natDegree_lt_iff_degree_lt h0).mpr hd).le
  have hcap : ((monicDivisorsK h).card:ℝ)≤ A*q^((1/200000:ℝ)*n) :=
    (HA h h0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))) a0.le)
  have ee : (1/200000:ℝ)*n+(-κ*n)≤-(7/20000:ℝ)*n :=
    by linarith [mul_le_mul_of_nonneg_right kc nn]
  have ht : |shortTagError n h i j (n/2500)|≤ A*C*d := calc
    _ ≤ ((monicDivisorsK h).card:ℝ)*(C*q^(-κ*n:ℝ)) :=
      shortTagError_le h0 (by positivity) H
    _ ≤ (A*q^((1/200000:ℝ)*n))*(C*q^(-κ*n:ℝ)) :=
      mul_le_mul_of_nonneg_right hcap (by positivity)
    _ = A*C*q^((1/200000:ℝ)*n+(-κ*n)) := by rw [Real.rpow_add q0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 ee) (by positivity)
  let P := errorCell n h i j
  let Q := shortTagError n h i j (n/2500)
  change |P|≤(D+A)*(1+C)*d
  rw [show P=(P-Q)+Q by ring]
  calc
    _ ≤ D*d+A*C*d := (abs_add_le _ _).trans (add_le_add tail ht)
    _ = (D+A*C)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [a0,mul_nonneg d0.le c0]) d0'

end
end SuperPolyChar2.Part63.S94Ch3

end Part63S94Ch3TagToCell

-- Adapted for this bundle from SuperPolyChar2.Part63CompactBrunReindex. See entry for licenses and changes.
section Part63CompactBrunReindex
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def compactBrunDivs (i : ℕ) (F : K[X]) : Finset K[X] :=
  (monics K i).filter (fun D => D ∣ F)

set_option maxHeartbeats 4000000 in
@[simp] theorem mem_compactBrunDivs {i : ℕ} {D F : K[X]} :
    D ∈ compactBrunDivs i F ↔ D.Monic ∧ D.natDegree = i ∧ D ∣ F := by
  rw [compactBrunDivs, mem_filter, mem_monic_layer]
  exact and_assoc

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrun_quotient {F D : K[X]} (hF : F.Monic)
    (hD : D.Monic) (hd : D ∣ F) :
    (F /ₘ D).Monic ∧ D * (F /ₘ D) = F ∧
      D.natDegree + (F /ₘ D).natDegree = F.natDegree := by
  obtain ⟨A,rfl⟩ := hd
  rw [mul_divByMonic_cancel_left _ hD]
  have hm := Monic.of_mul_monic_left hD hF
  exact ⟨hm,rfl,(hD.natDegree_mul hm).symm⟩

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrun_product_quotient {E D C : K[X]} (hE : E.Monic) (hD : D.Monic) :
    D * (E*C) /ₘ (E*D) = C := by
  rw [show D*(E*C) = (E*D)*C by ring, mul_divByMonic_cancel_left _ (hE.mul hD)]

set_option maxHeartbeats 4000000 in
theorem compactBrun_complement_sum {M : Type*} [AddCommMonoid M] {F : K[X]} {n i : ℕ}
    (hF : F.Monic) (hn : F.natDegree = n) (hi : i ≤ n)
    (a : K[X] → M) :
    (∑ A ∈ compactBrunDivs (n-i) F, a A) =
      ∑ D ∈ compactBrunDivs i F, a (F /ₘ D) := by
  symm
  apply sum_bij (fun D _ => F /ₘ D)
  · intro D h
    obtain ⟨dm,di,dd⟩ := mem_compactBrunDivs.mp h
    obtain ⟨am,he,hd⟩ := compactBrun_quotient hF dm dd
    exact mem_compactBrunDivs.mpr ⟨am, by omega, ⟨D, by rw [mul_comm,he]⟩⟩
  · intro D h E h' he
    obtain ⟨dm,_,dd⟩ := mem_compactBrunDivs.mp h
    obtain ⟨em,_,ed⟩ := mem_compactBrunDivs.mp h'
    obtain ⟨am,hd,_⟩ := compactBrun_quotient hF dm dd
    have hE := (compactBrun_quotient hF em ed).2.1
    exact mul_right_cancel₀ am.ne_zero (by rw [hd, he, hE])
  · intro A h
    obtain ⟨am,ad,aa⟩ := mem_compactBrunDivs.mp h
    obtain ⟨dm,he,hd⟩ := compactBrun_quotient hF am aa
    have hrev : (F /ₘ A)*A = F := by rwa [mul_comm]
    exact ⟨F /ₘ A, mem_compactBrunDivs.mpr ⟨dm, by omega, ⟨A,hrev.symm⟩⟩,
      by
        calc F /ₘ (F /ₘ A) = ((F /ₘ A)*A) /ₘ (F /ₘ A) := congrArg (· /ₘ (F /ₘ A)) hrev.symm
           _ = A := mul_divByMonic_cancel_left _ dm⟩
  · intro D _
    rfl

set_option maxHeartbeats 4000000 in
theorem compactBrun_tag_migrate {M : Type*} [AddCommMonoid M] {i e : ℕ}
    {E F : K[X]} (hE : E.Monic) (he : E.natDegree = e) (hF : F.Monic)
    (a : K[X] → K[X] → M) :
    (∑ D ∈ compactBrunDivs i F,
      if E ∣ F /ₘ D then a D ((F /ₘ D) /ₘ E) else 0) =
    ∑ D ∈ compactBrunDivs (i+e) F,
      if E ∣ D then a (D /ₘ E) (F /ₘ D) else 0 := by
  simp only [← sum_filter]
  apply sum_bij (fun D _ => E*D)
  · intro D hd
    obtain ⟨hd,hcd⟩ := mem_filter.mp hd
    obtain ⟨hm,di,hdiv⟩ := mem_compactBrunDivs.mp hd
    obtain ⟨A,hA⟩ := hcd
    have hF' := (compactBrun_quotient hF hm hdiv).2.1
    rw [hA,show D*(E*A)=E*D*A by ring] at hF'
    exact mem_filter.mpr ⟨mem_compactBrunDivs.mpr
      ⟨hE.mul hm, by rw [hE.natDegree_mul hm,he,di]; omega, ⟨A,hF'.symm⟩⟩, dvd_mul_right ..⟩
  · intro D _ D' _ h
    exact mul_left_cancel₀ hE.ne_zero h
  · intro D' hd'
    obtain ⟨hd',hed'⟩ := mem_filter.mp hd'
    obtain ⟨hm,di,hdiv⟩ := mem_compactBrunDivs.mp hd'
    obtain ⟨D,rfl⟩ := hed'
    have hD := Monic.of_mul_monic_left hE hm
    have hi : D.natDegree = i := by rw [hE.natDegree_mul hD,he] at di; omega
    obtain ⟨A,hA⟩ := hdiv
    have hF' : F = D * (E*A) := hA.trans (by ring)
    refine ⟨D, mem_filter.mpr ⟨mem_compactBrunDivs.mpr ⟨hD,hi,⟨_,hF'⟩⟩,?_⟩, rfl⟩
    rw [hF',mul_divByMonic_cancel_left _ hD]
    exact dvd_mul_right ..
  · intro D h
    obtain ⟨hd,hcd⟩ := mem_filter.mp h
    obtain ⟨hm,_,hdiv⟩ := mem_compactBrunDivs.mp hd
    obtain ⟨A,hA⟩ := hcd
    have hF' : F = D*(E*A) := ((compactBrun_quotient hF hm hdiv).2.1).symm.trans
      (congrArg (D * ·) hA)
    rw [hA,mul_divByMonic_cancel_left _ hE, mul_divByMonic_cancel_left _ hE]
    conv_rhs => rw [hF',compactBrun_product_quotient hE hm]

set_option maxHeartbeats 4000000 in
def compactBrunTags (I : Finset K[X]) (R e : ℕ) : Finset (Finset K[X]) :=
  I.powerset.filter fun S => S ≠ ∅ ∧ S.card ≤ R ∧ (∏ P ∈ S, P).natDegree = e

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
@[simp] theorem mem_compactBrunTags {I S : Finset K[X]} {R e : ℕ} :
    S ∈ compactBrunTags I R e ↔
      S ⊆ I ∧ S ≠ ∅ ∧ S.card ≤ R ∧ (∏ P ∈ S, P).natDegree = e := by
  simp [compactBrunTags]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrun_tag_squarefree (I : Finset K[X])
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    {S : Finset K[X]} (hS : S ⊆ I) :
      (∏ P ∈ S, P).Monic ∧ Squarefree (∏ P ∈ S, P) ∧
        muK (∏ P ∈ S, P) = (-1:ℤ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hp ih =>
    have hPi := hI P (hS (mem_insert_self _ _))
    have hSi : S ⊆ I := fun p h => hS (mem_insert_of_mem h)
    obtain ⟨hm,hs,hμ⟩ := ih hSi
    have hc : IsCoprime P (∏ Q ∈ S, Q) := by
      apply IsCoprime.prod_right
      intro Q hQ
      apply hPi.2.coprime_iff_not_dvd.mpr
      intro hd
      exact hp ((eq_of_monic_of_associated hPi.1 (hI Q (hSi hQ)).1
        (hPi.2.associated_of_dvd (hI Q (hSi hQ)).2 hd)) ▸ hQ)
    rw [prod_insert hp,card_insert_of_notMem hp]
    refine ⟨hPi.1.mul hm,squarefree_mul_of_isCoprime hc hPi.2.squarefree hs,?_⟩
    rw [muK_mul_coprime hc,muK_irreducible hPi.2,hμ,pow_succ']

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_prime_dvd_tag {P : K[X]} (hp : Prime P) (S : Finset K[X]) :
    P ∣ ∏ Q ∈ S,Q → ∃ Q ∈ S, P ∣ Q := by
  induction S using Finset.induction_on with
  | empty =>
    intro h
    exact (hp.not_isUnit (isUnit_of_dvd_one (by simpa using h))).elim
  | @insert Q S hQ ih =>
    rw [prod_insert hQ]
    intro h
    rcases hp.dvd_or_dvd h with hd | hd
    · exact ⟨Q,mem_insert_self _ _,hd⟩
    · obtain ⟨R,hR,hd'⟩ := ih hd
      exact ⟨R,mem_insert_of_mem hR,hd'⟩

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrun_tag_injective (I : Finset K[X])
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    {S T : Finset K[X]} (hS : S ⊆ I) (hT : T ⊆ I)
    (h : (∏ P ∈ S,P) = ∏ P ∈ T,P) : S = T := by
  have subset (S T : Finset K[X]) (hS : S ⊆ I) (hT : T ⊆ I)
      (h : (∏ P ∈ S,P) = ∏ P ∈ T,P) : S ⊆ T := by
    intro P hP
    have hd := dvd_prod_of_mem (fun Q : K[X] => Q) hP
    rw [h] at hd
    obtain ⟨Q,hQ,hPQ⟩ := compactBrun_prime_dvd_tag (hI P (hS hP)).2.prime T hd
    exact (eq_of_monic_of_associated (hI P (hS hP)).1 (hI Q (hT hQ)).1
      ((hI P (hS hP)).2.associated_of_dvd (hI Q (hT hQ)).2 hPQ)) ▸ hQ
  exact subset_antisymm (subset S T hS hT h) (subset T S hT hS h.symm)

set_option maxHeartbeats 4000000 in
def compactBrunGood (I : Finset K[X]) (F : K[X]) : Prop :=
  ∀ P ∈ I, ¬ P^2 ∣ F

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrun_tag_coprime_of_good {I S : Finset K[X]} {F A : K[X]}
    (hI : ∀ P ∈ I, Irreducible P) (hS : S ⊆ I)
    (hg : compactBrunGood I F) (hA : (∏ P ∈ S,P)*A ∣ F) :
    IsCoprime (∏ P ∈ S,P) A := by
  apply IsCoprime.prod_left
  intro P hP
  exact (hI P (hS hP)).coprime_iff_not_dvd.mpr fun hd =>
    hg P (hS hP) ((show P^2 ∣ (∏ Q ∈ S,Q)*A from by
      rw [pow_two]
      exact mul_dvd_mul (dvd_prod_of_mem (fun Q : K[X] => Q) hP) hd).trans hA)

set_option maxHeartbeats 4000000 in
abbrev compactBrunU (I : Finset K[X]) (R : ℕ) (F : K[X]) : ℝ :=
  compactBrunWeight I R 1 F

set_option maxHeartbeats 4000000 in
abbrev compactBrunMu (F : K[X]) : ℝ := (muK F : ℝ)

set_option maxHeartbeats 4000000 in
def compactBrunRow (i : ℕ) (a b : K[X] → ℝ) (F : K[X]) : ℝ :=
  ∑ D ∈ compactBrunDivs i F, a D * b (F /ₘ D)

set_option maxHeartbeats 4000000 in
theorem compactBrunRow_mu {F : K[X]} {n i : ℕ} (hF : F.Monic)
    (hn : F.natDegree = n) (hi : i ≤ n) :
    movingMuRow (n-i) F = compactBrunRow i (fun _ => 1) compactBrunMu F := by
  rw [movingMuRow, ← sum_filter]
  simp_rw [compactBrunRow,one_mul]
  exact compactBrun_complement_sum hF hn hi compactBrunMu

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrun_tag_degree {I S : Finset K[X]} {R y z e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ y ≤ P.natDegree ∧ P.natDegree ≤ z)
    (hS : S ∈ compactBrunTags I R e) :
    y ≤ e ∧ e ≤ R*z := by
  obtain ⟨hs,hn,hc,he⟩ := mem_compactBrunTags.mp hS
  have hm (P : K[X]) (hp : P ∈ S) := (hI P (hs hp)).1
  obtain ⟨P,hP⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  refine ⟨(hI P (hs hP)).2.1.trans ?_,?_⟩
  · rw [← he]
    exact natDegree_le_of_dvd (dvd_prod_of_mem (fun Q : K[X] => Q) hP)
      (monic_prod_of_monic S id hm).ne_zero
  · rw [← he,natDegree_prod_of_monic _ _ hm]
    calc
      _ ≤ ∑ _ ∈ S,z := sum_le_sum (fun P hP => (hI P (hs hP)).2.2)
      _ = S.card*z := by simp
      _ ≤ R*z := Nat.mul_le_mul_right _ hc

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrun_one_sub_tags {I : Finset K[X]} {z : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (R : ℕ) (F : K[X]) :
    1 - compactBrunU I R F =
      -(∑ e ∈ range (R*z+1), ∑ S ∈ compactBrunTags I R e,
        if (∏ P ∈ S,P) ∣ F then compactBrunMu (∏ P ∈ S,P) else 0) := by
  let W := I.powerset.filter (fun S => S.card ≤ R)
  let f : Finset K[X] → ℝ := fun S =>
    if (∏ P ∈ S,P) ∣ F then compactBrunMu (∏ P ∈ S,P) else 0
  have hW : ∅ ∈ W := by simp [W]
  have heq : compactBrunU I R F = ∑ S ∈ W, f S := by
    unfold compactBrunU compactBrunWeight
    simp only [W, sum_filter,one_mul]
    apply sum_congr rfl
    intro S hs
    by_cases hc : S.card ≤ R
    · have h := (compactBrun_tag_squarefree I (fun P hP => ⟨(hI P hP).1,(hI P hP).2.1⟩)
        (mem_powerset.mp hs)).2.2
      simp [f,compactBrunMu,h,hc]
    · simp [hc]
  have hf0 : f ∅ = 1 := by simp [f]
  rw [heq, ← sum_erase_add W f hW, hf0]
  have hs (S : Finset K[X]) (hm : S ∈ W.erase ∅) :
      (∏ P ∈ S,P).natDegree ∈ range (R*z+1) := by
    obtain ⟨hne,hS⟩ := mem_erase.mp hm
    obtain ⟨hS,hR⟩ := mem_filter.mp hS
    have hb : S ∈ compactBrunTags I R (∏ P ∈ S,P).natDegree :=
      mem_compactBrunTags.mpr ⟨mem_powerset.mp hS,hne,hR,rfl⟩
    exact mem_range.mpr (Nat.lt_succ_of_le
      (compactBrun_tag_degree (y := 0)
        (fun P hP => ⟨(hI P hP).1,Nat.zero_le _,(hI P hP).2.2⟩) hb).2)
  rw [← sum_fiberwise_of_maps_to hs]
  have h : ∀ e : ℕ, (W.erase ∅).filter (fun S => (∏ P ∈ S,P).natDegree = e) =
      compactBrunTags I R e := by
    intro e
    ext S
    simp only [mem_filter,mem_erase,mem_powerset,mem_compactBrunTags,W]
    tauto
  simp only [h]
  ring

set_option maxHeartbeats 4000000 in
def compactBrunTagsOn (I : Finset K[X]) (R e : ℕ) (a : K[X] → ℝ) (F : K[X]) : ℝ :=
  ∑ S ∈ compactBrunTags I R e,
    if (∏ P ∈ S,P) ∣ F then a (F /ₘ (∏ P ∈ S,P)) else 0

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_tag_mu {I S : Finset K[X]} {F V : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hS : S ⊆ I)
    (hg : compactBrunGood I F) (hm : V.Monic) (hv : V ∣ F)
    (hd : (∏ P ∈ S,P) ∣ V) :
    compactBrunMu (∏ P ∈ S,P) * compactBrunMu (V /ₘ (∏ P ∈ S,P)) = compactBrunMu V := by
  have hE := (compactBrun_tag_squarefree I hI hS).1
  have hV := (compactBrun_quotient hm hE hd).2.1
  have h := compactBrun_tag_coprime_of_good (fun P hP => (hI P hP).2) hS hg
    ((congrArg (· ∣ F) hV).mpr hv)
  exact_mod_cast ((muK_mul_coprime h).symm.trans (congrArg muK hV))

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactBrun_tag_mu_sq {I S : Finset K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hS : S ⊆ I) :
    compactBrunMu (∏ P ∈ S,P)^2 = 1 := by
  rw [compactBrunMu, (compactBrun_tag_squarefree I hI hS).2.2, Int.cast_pow,
    Int.cast_neg,Int.cast_one, ← pow_mul,mul_comm,pow_mul]
  norm_num

set_option maxHeartbeats 4000000 in
theorem compactBrun_tag_down {I S : Finset K[X]} {F : K[X]} {i e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hS : S ⊆ I)
    (he : (∏ P ∈ S,P).natDegree = e) (hi : e ≤ i)
    (hF : F.Monic) (hg : compactBrunGood I F) :
    let E := ∏ P ∈ S,P
    (∑ D ∈ compactBrunDivs i F,
      if E ∣ D then compactBrunMu E * compactBrunMu (F /ₘ D) else 0) =
    ∑ D ∈ compactBrunDivs (i-e) F,
      if E ∣ F /ₘ D then compactBrunMu (F /ₘ D) else 0 := by
  intro E
  have hE : E.Monic := (compactBrun_tag_squarefree I hI hS).1
  have ht := (compactBrun_tag_migrate (i := i-e) hE he hF
    (fun _ C => compactBrunMu E * compactBrunMu C)).symm
  rw [Nat.sub_add_cancel hi] at ht
  refine ht.trans (sum_congr rfl ?_)
  intro D hD
  split_ifs with hd
  · obtain ⟨hm,_,hdd⟩ := mem_compactBrunDivs.mp hD
    obtain ⟨hm',hx,_⟩ := compactBrun_quotient hF hm hdd
    exact compactBrun_tag_mu hI hS hg hm' ⟨D,by rw [mul_comm,hx]⟩ hd
  · rfl

set_option maxHeartbeats 4000000 in
theorem compactBrun_tag_up {I S : Finset K[X]} {F : K[X]} {i e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hS : S ⊆ I)
    (he : (∏ P ∈ S,P).natDegree = e) (hF : F.Monic)
    (hg : compactBrunGood I F) (a : K[X] → ℝ) :
    let E := ∏ P ∈ S,P
    (∑ D ∈ compactBrunDivs i F,
      if E ∣ F /ₘ D then a D * (compactBrunMu E * compactBrunMu (F /ₘ D)) else 0) =
    ∑ D ∈ compactBrunDivs (i+e) F,
      if E ∣ D then a (D /ₘ E) * compactBrunMu (F /ₘ D) else 0 := by
  intro E
  have hE : E.Monic := (compactBrun_tag_squarefree I hI hS).1
  refine (sum_congr rfl ?_).trans (compactBrun_tag_migrate hE he hF
    (fun D C => a D * compactBrunMu C))
  intro D hD
  split_ifs with hd
  · obtain ⟨hm,_,hdd⟩ := mem_compactBrunDivs.mp hD
    obtain ⟨hm',hx,_⟩ := compactBrun_quotient hF hm hdd
    dsimp only [E] at hd ⊢
    rw [← compactBrun_tag_mu hI hS hg hm' ⟨D,by rw [mul_comm,hx]⟩ hd]
    calc
      _ = a D * (compactBrunMu (∏ P ∈ S,P)^2 *
          compactBrunMu (F /ₘ D /ₘ (∏ P ∈ S,P))) := by ring
      _ = _ := by rw [compactBrun_tag_mu_sq hI hS,one_mul]
  · rfl

set_option maxHeartbeats 4000000 in
theorem compactBrun_move_down_row {I : Finset K[X]} {i R z : ℕ} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hg : compactBrunGood I F) (hfit : R*z ≤ i) :
    compactBrunRow i (fun D => 1 - compactBrunU I R D) compactBrunMu F =
      -(∑ e ∈ range (R*z+1), compactBrunRow (i-e) (fun _ => 1)
        (fun A => compactBrunMu A * compactBrunTagsOn I R e (fun _ => 1) A) F) := by
  let E (S : Finset K[X]) := ∏ P ∈ S,P
  calc
    _ = -(∑ D ∈ compactBrunDivs i F, ∑ e ∈ range (R*z+1),
          ∑ S ∈ compactBrunTags I R e,
            if E S ∣ D then compactBrunMu (E S) * compactBrunMu (F /ₘ D) else 0) := by
      unfold compactBrunRow
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro D _
      dsimp only
      rw [compactBrun_one_sub_tags hI,neg_mul,sum_mul]
      congr 1
      apply sum_congr rfl
      intro e _
      rw [sum_mul]
      apply sum_congr rfl
      intro S _
      by_cases hd : E S ∣ D
      · simp [E] at hd; simp [E,hd]
      · simp [E] at hd; simp [E,hd]
    _ = _ := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [sum_comm]
      calc
        _ = ∑ S ∈ compactBrunTags I R e, ∑ D ∈ compactBrunDivs (i-e) F,
          if E S ∣ F /ₘ D then compactBrunMu (F /ₘ D) else 0 := by
          apply sum_congr rfl
          intro S hS
          have hs := mem_compactBrunTags.mp hS
          exact compactBrun_tag_down (fun P hP => ⟨(hI P hP).1,(hI P hP).2.1⟩)
            hs.1 hs.2.2.2 ((Nat.le_of_lt_succ (mem_range.mp he)).trans hfit) hF hg
        _ = _ := by
          rw [sum_comm]
          simp only [compactBrunRow,one_mul,compactBrunTagsOn,mul_sum]
          apply sum_congr rfl
          intro D _
          apply sum_congr rfl
          intro S _
          by_cases hd : E S ∣ F /ₘ D
          · simp [E] at hd; simp [E,hd]
          · simp [E] at hd; simp [E,hd]

set_option maxHeartbeats 4000000 in
theorem compactBrun_move_up_row {I : Finset K[X]} {i R z : ℕ} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hg : compactBrunGood I F) (a : K[X] → ℝ) :
    compactBrunRow i a (fun A => compactBrunMu A * (1 - compactBrunU I R A)) F =
      -(∑ e ∈ range (R*z+1), compactBrunRow (i+e)
        (compactBrunTagsOn I R e a) compactBrunMu F) := by
  let E (S : Finset K[X]) := ∏ P ∈ S,P
  calc
    _ = -(∑ D ∈ compactBrunDivs i F, ∑ e ∈ range (R*z+1),
          ∑ S ∈ compactBrunTags I R e,
            if E S ∣ F /ₘ D then a D * (compactBrunMu (E S) * compactBrunMu (F /ₘ D)) else 0) := by
      unfold compactBrunRow
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro D _
      dsimp only
      rw [compactBrun_one_sub_tags hI,mul_neg,mul_neg,mul_sum]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [mul_sum]
      apply sum_congr rfl
      intro S _
      by_cases hd : E S ∣ F /ₘ D
      · simp only [E,ite_eq_left hd]
        ring
      · simp only [E,ite_eq_right hd,mul_zero]
    _ = _ := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_comm]
      calc
        _ = ∑ S ∈ compactBrunTags I R e, ∑ D ∈ compactBrunDivs (i+e) F,
          if E S ∣ D then a (D /ₘ (E S)) * compactBrunMu (F /ₘ D) else 0 := by
          apply sum_congr rfl
          intro S hS
          have hs := mem_compactBrunTags.mp hS
          exact compactBrun_tag_up (fun P hP => ⟨(hI P hP).1,(hI P hP).2.1⟩)
            hs.1 hs.2.2.2 hF hg a
        _ = _ := by
          rw [sum_comm]
          simp only [compactBrunRow,compactBrunTagsOn,sum_mul]
          apply sum_congr rfl
          intro D _
          apply sum_congr rfl
          intro S _
          by_cases hd : E S ∣ D
          · simp [E] at hd; simp [E,hd]
          · simp [E] at hd; simp [E,hd]

noncomputable local instance localFinite51x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
abbrev compactBrunPlain (i : ℕ) : K[X] → ℝ :=
  compactBrunRow i (fun _ => 1) compactBrunMu

set_option maxHeartbeats 4000000 in
abbrev compactBrunShort (I : Finset K[X]) (R i : ℕ) : K[X] → ℝ :=
  compactBrunRow i (compactBrunU I R) compactBrunMu

set_option maxHeartbeats 4000000 in
abbrev compactBrunDouble (I : Finset K[X]) (R i : ℕ) : K[X] → ℝ :=
  compactBrunRow i (compactBrunU I R) (fun A => compactBrunMu A * compactBrunU I R A)

set_option maxHeartbeats 4000000 in
abbrev compactBrunDown (I : Finset K[X]) (R i e : ℕ) : K[X] → ℝ :=
  compactBrunRow (i-e) (fun _ => 1)
    (fun A => compactBrunMu A * compactBrunTagsOn I R e (fun _ => 1) A)

set_option maxHeartbeats 4000000 in
abbrev compactBrunUp (I : Finset K[X]) (R i e : ℕ) : K[X] → ℝ :=
  compactBrunRow (i+e) (compactBrunTagsOn I R e (compactBrunU I R)) compactBrunMu

set_option maxHeartbeats 4000000 in
private theorem compactBrun_gap_down {I : Finset K[X]} {i R z : ℕ} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hg : compactBrunGood I F) (hfit : R*z ≤ i) :
    (∑ e ∈ range (R*z+1), compactBrunDown I R i e F) =
      compactBrunShort I R i F - compactBrunPlain i F := by
  have h := compactBrun_move_down_row hI hF hg hfit
  have hsplit : compactBrunRow i (fun D => 1 - compactBrunU I R D) compactBrunMu F =
      compactBrunPlain i F - compactBrunShort I R i F := by
    simp only [compactBrunRow,sub_mul,sum_sub_distrib]
  rw [hsplit] at h
  linarith

set_option maxHeartbeats 4000000 in
private theorem compactBrun_gap_up {I : Finset K[X]} {i R z : ℕ} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hg : compactBrunGood I F) :
    (∑ e ∈ range (R*z+1), compactBrunUp I R i e F) =
      compactBrunDouble I R i F - compactBrunShort I R i F := by
  have h := compactBrun_move_up_row (R := R) (i := i) hI hF hg (compactBrunU I R)
  have hsplit : compactBrunRow i (compactBrunU I R)
      (fun A => compactBrunMu A * (1 - compactBrunU I R A)) F =
      compactBrunShort I R i F - compactBrunDouble I R i F := by
    simp only [compactBrunRow,mul_sub,mul_one,sum_sub_distrib]
  rw [hsplit] at h
  linarith

set_option maxHeartbeats 4000000 in
def compactBrunFourAt (I : Finset K[X]) (R z i j : ℕ) (F G : K[X]) : ℝ :=
  ∑ e ∈ range (R*z+1),
    (compactBrunDown I R i e F * compactBrunPlain j G +
      compactBrunShort I R i F * compactBrunDown I R j e G +
      compactBrunUp I R i e F * compactBrunShort I R j G +
      compactBrunDouble I R i F * compactBrunUp I R j e G)

set_option maxHeartbeats 4000000 in
def compactBrunCorrection (I : Finset K[X]) (R z i j : ℕ) (F G : K[X]) : ℝ :=
  if compactBrunGood I F ∧ compactBrunGood I G then 0 else
    compactBrunPlain i F * compactBrunPlain j G +
      compactBrunFourAt I R z i j F G -
        compactBrunDouble I R i F * compactBrunDouble I R j G

set_option maxHeartbeats 4000000 in
theorem compactBrun_pointwise {I : Finset K[X]} {R z i j : ℕ} {F G : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hF : F.Monic) (hG : G.Monic) (hi : R*z ≤ i) (hj : R*z ≤ j) :
    compactBrunPlain i F * compactBrunPlain j G =
      compactBrunDouble I R i F * compactBrunDouble I R j G -
        compactBrunFourAt I R z i j F G + compactBrunCorrection I R z i j F G := by
  unfold compactBrunCorrection
  split_ifs with hg
  · simp only [add_zero,compactBrunFourAt,sum_add_distrib,← sum_mul,← mul_sum,
      compactBrun_gap_down hI hF hg.1 hi,compactBrun_gap_down hI hG hg.2 hj,
      compactBrun_gap_up (i := i) hI hF hg.1,compactBrun_gap_up (i := j) hI hG hg.2]
    ring
  · ring

set_option maxHeartbeats 4000000 in
theorem compactBrunRow_univ (i : ℕ) (a b : K[X] → ℝ) (F : K[X]) :
    compactBrunRow i a b F = ∑ D : MonicDegK K i,
      if D.val ∣ F then a D.val * b (F /ₘ D.val) else 0 := by
  rw [compactBrunRow,compactBrunDivs,sum_filter]
  apply sum_bij (fun D hd => (⟨D,mem_monic_layer.mp hd⟩ : MonicDegK K i))
  · intro D hD
    exact mem_univ _
  · intro D hd M hm he
    exact congrArg Subtype.val he
  · intro D _
    exact ⟨D.val,mem_monic_layer.mpr D.property,rfl⟩
  · intros
    rfl

set_option maxHeartbeats 4000000 in
theorem compactBrun_fifth_eq_bracket (n i j u y z : ℕ) (h : K[X]) :
    compactBrunFifth n i j u y z h =
      movingGatedBracket n h (compactBrunDouble (compactBrunBand K y z) (24*u) i)
        (compactBrunDouble (compactBrunBand K y z) (24*u) j) := by
  rw [compactBrunFifth_as_cofactor_sum]
  unfold movingGatedBracket
  simp only [compactCRTLayer,sum_filter,compactBrunRow_univ]
  simp_rw [sum_comm (s := (univ : Finset (MonicDegK K j)))
    (t := (univ : Finset (MonicDegK K n)))]
  rw [sum_comm (s := (univ : Finset (MonicDegK K i))) (t := (univ : Finset (MonicDegK K n)))]
  apply sum_congr rfl
  intro F _
  by_cases hg : IsCoprime h F.val
  · simp only [ite_true,hg,sum_mul,mul_sum]
    rw [sum_comm (s := (univ : Finset (MonicDegK K j)))
      (t := (univ : Finset (MonicDegK K i)))]
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro M _
    by_cases hd : D.val ∣ F.val <;> by_cases hm : M.val ∣ F.val + h
    · simp only [hd,hm,and_true,ite_true]
      ring
    · simp [hm]
    · simp [hd]
    · simp [hd]
  · simp [hg]

set_option maxHeartbeats 4000000 in
def compactBrunFourCells (I : Finset K[X]) (R z n i j : ℕ) (h : K[X]) : ℝ :=
  ∑ e ∈ range (R*z+1),
    (movingGatedBracket n h (compactBrunPlain j) (compactBrunDown I R i e) +
     movingGatedBracket n h (compactBrunShort I R i) (compactBrunDown I R j e) +
     movingGatedBracket n h (compactBrunUp I R i e) (compactBrunShort I R j) +
     movingGatedBracket n h (compactBrunUp I R j e) (compactBrunDouble I R i))

set_option maxHeartbeats 4000000 in
theorem compactBrun_fourCells_eq [CharP K 2] {n : ℕ} {h : K[X]} (hd : h.degree < n)
    (I : Finset K[X]) (R z i j : ℕ) :
    compactBrunFourCells I R z n i j h =
      ∑ F : MonicDegK K n, if IsCoprime h F.val then
        compactBrunFourAt I R z i j F.val (F.val+h) else 0 := by
  unfold compactBrunFourCells
  simp_rw [movingGatedBracket_comm hd (compactBrunPlain j) (compactBrunDown I R i _),
    movingGatedBracket_comm hd (compactBrunUp I R j _) (compactBrunDouble I R i)]
  simp only [movingGatedBracket,← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  by_cases hc : IsCoprime h F.val <;> simp [hc,compactBrunFourAt]

set_option maxHeartbeats 4000000 in
theorem compactBrun_cell_reindex [CharP K 2] {n i j u y z : ℕ} {h : K[X]}
    (hd : h.degree < n) (hi : i ≤ n) (hj : j ≤ n) (hfit : (24*u)*z ≤ min i j) :
    moveCofactorCell n h i j =
      compactBrunFifth n i j u y z h -
      compactBrunFourCells (compactBrunBand K y z) (24*u) z n i j h +
      ∑ F : MonicDegK K n, if IsCoprime h F.val then
        compactBrunCorrection (compactBrunBand K y z) (24*u) z i j F.val (F.val+h) else 0 := by
  let I := compactBrunBand K y z
  have hI (P : K[X]) (hp : P ∈ I) : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
    obtain ⟨hm,hp',_,hz⟩ := mem_compactBrunBand.mp hp
    exact ⟨hm,hp',hz⟩
  rw [compactBrun_fifth_eq_bracket,compactBrun_fourCells_eq hd,
    moveCofactorCell,movingGatedBracket,movingGatedBracket,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  have hF := F.property
  have hG : (F.val+h).Monic ∧ (F.val+h).natDegree = n := (monicMovingShift hd F).property
  by_cases hc : IsCoprime h F.val
  · simp only [ite_true,hc,
      compactBrunRow_mu hF.1 hF.2 hi,compactBrunRow_mu hG.1 hG.2 hj]
    exact compactBrun_pointwise hI hF.1 hG.1 (hfit.trans (min_le_left ..))
      (hfit.trans (min_le_right ..))
  · simp [hc]

set_option maxHeartbeats 4000000 in
def compactBrunTagPolys (I : Finset K[X]) (R e : ℕ) : Finset K[X] :=
  (compactBrunTags I R e).image fun S => ∏ P ∈ S,P

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrunTagPolys_spec {I : Finset K[X]} {R e : ℕ} {E : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (he : E ∈ compactBrunTagPolys I R e) :
    E.Monic ∧ Squarefree E ∧ E.natDegree = e := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp he
  have hs := mem_compactBrunTags.mp hS
  have hprod := compactBrun_tag_squarefree I hI hs.1
  exact ⟨hprod.1,hprod.2.1,hs.2.2.2⟩

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem compactBrunTagsOn_poly_sum {I : Finset K[X]} (R e : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (a : K[X] → ℝ) (F : K[X]) :
    compactBrunTagsOn I R e a F =
      ∑ E ∈ compactBrunTagPolys I R e, if E ∣ F then a (F /ₘ E) else 0 := by
  unfold compactBrunTagsOn compactBrunTagPolys
  rw [sum_image (fun S hS T hT h => compactBrun_tag_injective I hI
    (mem_compactBrunTags.mp hS).1 (mem_compactBrunTags.mp hT).1 h)]

set_option maxHeartbeats 4000000 in
theorem compactBrunTagsOn_abs_le {I : Finset K[X]} {F : K[X]} (hF : F.Monic)
    (R e : ℕ) (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (a : K[X] → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ A : K[X], A.Monic → A ∣ F → |a A| ≤ C) :
    |compactBrunTagsOn I R e a F| ≤
      ((Part36b1b.monicDivisorsK F).card:ℝ) * C := by
  rw [compactBrunTagsOn_poly_sum R e hI,← sum_filter]
  let S := (compactBrunTagPolys I R e).filter (· ∣ F)
  change |∑ E ∈ S,a (F /ₘ E)| ≤ _
  have hS : S ⊆ Part36b1b.monicDivisorsK F := by
    intro E he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    exact (Part36b1b.mem_monicDivisorsK hF.ne_zero).mpr ⟨(compactBrunTagPolys_spec hI he).1,hd⟩
  calc
    _ ≤ ∑ E ∈ S, |a (F /ₘ E)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, C := by
      apply sum_le_sum
      intro E he
      obtain ⟨he,hd⟩ := mem_filter.mp he
      have hm := compactBrunTagPolys_spec hI he
      obtain ⟨hFm,hq,_⟩ := compactBrun_quotient hF hm.1 hd
      exact ha _ hFm ⟨E,by rw [mul_comm,hq]⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hS) hC

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem compactBrun_migration_window {n i j u y z e s : ℕ} {I : Finset K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ y ≤ P.natDegree ∧ P.natDegree ≤ z)
    (he : (compactBrunTags I (24*u) e).Nonempty)
    (hy : 30*u^4 ≤ y)
    (hc : (24*u)*z ≤ min i j) (hs : 2*((24*u)*z) ≤ s)
    (hi : 2*i+2*s ≤ n) (hj : 2*j+2*s ≤ n)
    (hij : i ≤ j+6*u^4) (hji : j ≤ i+6*u^4) :
    i-e + 24*u^4 ≤ j ∧ j-e + 24*u^4 ≤ i ∧
    j + 24*u^4 ≤ i+e ∧ i + 24*u^4 ≤ j+e ∧
    2*(i+e)+s ≤ n ∧ 2*(j+e)+s ≤ n ∧ i+j+2*e ≤ n := by
  obtain ⟨S,hS⟩ := he
  obtain ⟨hye,hez⟩ := compactBrun_tag_degree hI hS
  exact compactBrun_reindex_slack hij hji (hy.trans hye) hi hj
    ((Nat.mul_le_mul_left 2 hez).trans hs)
      (hez.trans (hc.trans (min_le_left ..))) (hez.trans (hc.trans (min_le_right ..)))

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem compactBrun_crt_gate {F D M h : K[X]}
    (hmF : F.Monic) (hmD : D.Monic) (hd : D ∣ F) (hm : M ∣ F+h) :
    IsCoprime h F ↔ (IsCoprime D M ∧ IsCoprime (D*M) h) ∧
      IsCoprime h (F /ₘ D) := by
  constructor
  · intro H
    obtain ⟨a,b,hh⟩ := H
    have hXY : IsCoprime F (F+h) := ⟨b-a,a,by linear_combination hh⟩
    have hYh : IsCoprime (F+h) h := ⟨b,a-b,by linear_combination hh⟩
    have hXh : IsCoprime F h := IsCoprime.symm ⟨a,b,hh⟩
    have he := (compactBrun_quotient hmF hmD hd).2.1
    refine ⟨⟨(hXY.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right hm,
      (hXh.of_isCoprime_of_dvd_left hd).mul_left (hYh.of_isCoprime_of_dvd_left hm)⟩,?_⟩
    exact hXh.symm.of_isCoprime_of_dvd_right ⟨D, by rw [mul_comm,he]⟩
  · rintro ⟨⟨_,hh⟩,hq⟩
    have hD : IsCoprime h D := hh.symm.of_isCoprime_of_dvd_right (dvd_mul_right D M)
    have he := (compactBrun_quotient hmF hmD hd).2.1
    exact he ▸ hD.mul_right hq

set_option maxHeartbeats 4000000 in
private theorem compactBrun_ite_sum {ι : Type*} (s : Finset ι) (p : Prop) [Decidable p]
    (f : ι → ℝ) :
    (if p then ∑ x ∈ s,f x else 0) = ∑ x ∈ s, if p then f x else 0 := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 4000000 in
theorem compactBrun_bracket_CRT (n i j : ℕ) (h : K[X]) (β α γ κ : K[X] → ℝ) :
    movingGatedBracket n h (compactBrunRow i β α) (compactBrunRow j γ κ) =
      ∑ D : MonicDegK K i, ∑ M : MonicDegK K j,
        if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
          ∑ F ∈ compactCRTLayer n D.val M.val h,
            if IsCoprime h (F.val /ₘ D.val) then
              β D.val * α (F.val /ₘ D.val) * (γ M.val * κ ((F.val+h) /ₘ M.val)) else 0
        else 0 := by
  unfold movingGatedBracket
  simp only [compactBrunRow_univ,compactCRTLayer,sum_filter,compactBrun_ite_sum]
  simp_rw [sum_comm (s := (univ : Finset (MonicDegK K j)))
    (t := (univ : Finset (MonicDegK K n)))]
  rw [sum_comm (s := (univ : Finset (MonicDegK K i))) (t := (univ : Finset (MonicDegK K n)))]
  apply sum_congr rfl
  intro F _
  have hprod (f : MonicDegK K i → ℝ) (g : MonicDegK K j → ℝ) :
      (∑ D,f D)*(∑ M,g M) = ∑ D,∑ M,f D*g M := by
    rw [sum_mul]
    simp_rw [mul_sum]
  simp only [hprod,compactBrun_ite_sum]
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro M _
  by_cases hd : D.val ∣ F.val <;> by_cases hm : M.val ∣ F.val+h
  · have he := compactBrun_crt_gate F.property.1 D.property.1 hd hm
    simp only [hd,hm,ite_true,true_and]
    rw [he]
    by_cases hA : IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h <;>
      by_cases hB : IsCoprime h (F.val /ₘ D.val) <;> simp [hA,hB]
  · simp [hm]
  · simp [hd]
  · simp [hd]

end
end SuperPolyChar2.Part63

end Part63CompactBrunReindex

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalOuter. See entry for licenses and changes.
section Part63LowDiagonalOuter
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite51x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_mul_offset_degree {D e : K[X]} {j : ℕ} (hh : D.Monic)
    (he : e.degree < (j:WithBot ℕ)) :
    (D*e).degree < ((D.natDegree+j:ℕ):WithBot ℕ) := by
  by_cases h0 : e = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at he
    have ht : e.natDegree < j := by exact_mod_cast he
    rw [degree_eq_natDegree (mul_ne_zero hh.ne_zero h0),natDegree_mul hh.ne_zero h0]
    exact_mod_cast (by omega : D.natDegree+e.natDegree < D.natDegree+j)

set_option maxHeartbeats 4000000 in
theorem compactLow_CRT_lift {n a : ℕ} {D M h : K[X]}
    (hD : D.Monic) (hM : M.Monic) (hDM : IsCoprime D M)
    (hn : D.natDegree+M.natDegree+a=n) (hh : h.degree < (n:WithBot ℕ)) :
    ∃ e f : K[X], M*f=D*e+h ∧
      e.degree < ((M.natDegree+a:ℕ):WithBot ℕ) ∧
      f.degree < ((D.natDegree+a:ℕ):WithBot ℕ) ∧
      ∀ g : K[X] → K[X] → ℝ,
        (∑ F ∈ compactCRTLayer n D M h, g (F.val /ₘ D) ((F.val+h) /ₘ M)) / (qK K:ℝ)^a =
          𝔼 Z : MonicDegK K a, g (M*Z.val+e) (D*Z.val+f) := by
  have hc := hDM
  obtain ⟨u,v,huv⟩ := hc
  let e := (u*h) %ₘ M
  let f := D*((u*h) /ₘ M)+v*h
  have hef₁ : D*e+M*f = h := by
    calc
      _ = D*(e+M*((u*h) /ₘ M))+M*(v*h) := by unfold f; ring
      _ = D*(u*h)+M*(v*h) := by rw [show e+M*((u*h) /ₘ M)=u*h from modByMonic_add_div _ _]
      _ = _ := by linear_combination h*huv
  have hef : M*f = D*e+h := by
    rw [← hef₁, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have he : e.degree < (M.natDegree:WithBot ℕ) :=
    (degree_modByMonic_lt _ hM).trans_le degree_le_natDegree
  have he' : e.degree < ((M.natDegree+a:ℕ):WithBot ℕ) :=
    he.trans_le (by exact_mod_cast Nat.le_add_right _ _)
  have heg : (D*e).degree < (n:WithBot ℕ) :=
    (compactLow_mul_offset_degree hD he).trans_le (by exact_mod_cast (by omega : D.natDegree+M.natDegree ≤ n))
  have hfg : (M*f).degree < (n:WithBot ℕ) := by
    rw [hef]
    exact (degree_add_le _ _).trans_lt (max_lt heg hh)
  have hf' : f.degree < ((D.natDegree+a:ℕ):WithBot ℕ) := by
    by_cases h0 : f = 0
    · simp [h0]
    · rw [degree_eq_natDegree (mul_ne_zero hM.ne_zero h0), natDegree_mul hM.ne_zero h0] at hfg
      have ht : M.natDegree+f.natDegree < n := by exact_mod_cast hfg
      rw [degree_eq_natDegree h0]
      exact_mod_cast (by omega : f.natDegree < D.natDegree+a)
  refine ⟨e,f,hef,he',hf',?_⟩
  have hmdeg (Z : MonicDegK K a) : ((D*M)*Z.val).natDegree = n := by
    rw [(hD.mul hM).natDegree_mul Z.property.1,hD.natDegree_mul hM,Z.property.2,hn]
  have hlt (Z : MonicDegK K a) : (D*e).degree < ((D*M)*Z.val).degree := by
    rw [degree_eq_natDegree ((hD.mul hM).mul Z.property.1).ne_zero,hmdeg]
    exact heg
  let lift (Z : MonicDegK K a) : MonicDegK K n :=
    ⟨(D*M)*Z.val+D*e, ((hD.mul hM).mul Z.property.1).add_of_left (hlt Z),
      by rw [natDegree_add_eq_left_of_degree_lt (hlt Z),hmdeg]⟩
  let E : MonicDegK K a ↪ MonicDegK K n :=
    ⟨lift, fun X Y hxy => by
      have hE : D*M*X.val+D*e = D*M*Y.val+D*e := congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel₀ (hD.mul hM).ne_zero (add_right_cancel hE))⟩
  have hFx (Z : MonicDegK K a) : (lift Z).val = D*(M*Z.val+e) := by
    change D*M*Z.val+D*e = D*(M*Z.val+e)
    ring
  have hFy (Z : MonicDegK K a) : (lift Z).val+h = M*(D*Z.val+f) := by
    change D*M*Z.val+D*e+h = M*(D*Z.val+f)
    rw [mul_add,hef]
    ring
  let T := compactCRTLayer n D M h
  have hs : univ.map E ⊆ T := by
    intro F hF
    obtain ⟨Z,_,rfl⟩ := mem_map.mp hF
    change lift Z ∈ compactCRTLayer n D M h
    exact mem_compactCRTLayer.mpr ⟨⟨_,hFx Z⟩,⟨_,hFy Z⟩⟩
  have hT : univ.map E = T := by
    apply eq_of_subset_of_card_le hs
    rw [card_map,card_univ,card_monicDegK]
    have hv := card_compactCRTLayer_coprime h hD hM hDM (by omega : D.natDegree+M.natDegree ≤ n)
    change (compactCRTLayer n D M h).card ≤ qK K^a
    rw [hv,← hn,show D.natDegree+M.natDegree+a-(D.natDegree+M.natDegree)=a by omega]
  intro g
  change (∑ F ∈ T, g (F.val /ₘ D) ((F.val+h) /ₘ M)) / (qK K:ℝ)^a = _
  rw [compactLow_full_expect,←hT,sum_map]
  congr 1
  apply sum_congr rfl
  intro Z _
  change g ((lift Z).val /ₘ D) (((lift Z).val+h) /ₘ M) = _
  rw [hFy Z,hFx Z,mul_divByMonic_cancel_left _ hD,mul_divByMonic_cancel_left _ hM]

set_option maxHeartbeats 4000000 in
theorem compactLow_cell_normalized_bound {n i j : ℕ} {h : K[X]}
    (hij : i+j ≤ n) (hh : h.degree < (n:WithBot ℕ)) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) h →
      |∑ F ∈ compactCRTLayer n D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0|
        / (qK K:ℝ)^(n-i-j) ≤ R) :
    |moveCofactorCell n h i j|/(qK K:ℝ)^n ≤ R := by
  have hEq : moveCofactorCell n h i j =
      movingGatedBracket n h (compactBrunRow i (fun _ => 1) compactBrunMu)
        (compactBrunRow j (fun _ => 1) compactBrunMu) := by
    unfold moveCofactorCell movingGatedBracket
    apply sum_congr rfl
    intro F _
    have G : (F.val+h).Monic ∧ (F.val+h).natDegree=n := (monicMovingShift hh F).property
    rw [compactBrunRow_mu F.property.1 F.property.2 (by omega : i ≤ n),
      compactBrunRow_mu G.1 G.2 (by omega : j ≤ n)]
  rw [hEq,compactBrun_bracket_CRT]
  simp only [one_mul]
  let S := fun D : MonicDegK K i => fun M : MonicDegK K j =>
    if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
      ∑ F ∈ compactCRTLayer n D.val M.val h,
        if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0
    else 0
  change |∑ D,∑ M, S D M| / (qK K:ℝ)^n ≤ R
  have hq (a : ℕ) : 0 < (qK K:ℝ)^a := by exact pow_pos (qK_cast_pos (K := K)) _
  rw [div_le_iff₀ (hq n)]
  calc
    _ ≤ ∑ D,∑ M, |S D M| := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _D : MonicDegK K i, ∑ _M : MonicDegK K j,R*(qK K:ℝ)^(n-i-j) := by
      apply sum_le_sum
      intro D _
      apply sum_le_sum
      intro M _
      unfold S
      split_ifs with h
      · exact (div_le_iff₀ (hq _)).mp (hlocal D M h.1 h.2)
      · rw [abs_zero]
        exact mul_nonneg hR (hq _).le
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_univ,card_monicDegK,Nat.cast_pow]
      have hp : (qK K:ℝ)^n = (qK K:ℝ)^i*(qK K:ℝ)^j*(qK K:ℝ)^(n-i-j) := by
        rw [← pow_add,← pow_add,show i+j+(n-i-j)=n by omega]
      rw [hp]
      ring

end
end SuperPolyChar2.Part63

end Part63LowDiagonalOuter

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalSquareTail. See entry for licenses and changes.
section Part63LowDiagonalSquareTail
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite51x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def compactLowSquareBad (b : ℕ) (D : K[X]) : Prop :=
  ∃ R : K[X], R.Monic ∧ b < R.natDegree ∧ R^2 ∣ D

set_option maxHeartbeats 4000000 in
theorem compactLow_outer_square_tail {b i : ℕ} :
    (𝔼 D : MonicDegK K i, if compactLowSquareBad b D.val then (1:ℝ) else 0) ≤
      ((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  let T := (univ : Finset (MonicDegK K i)).filter (fun D => compactLowSquareBad b D.val)
  have eq : (𝔼 D : MonicDegK K i, if compactLowSquareBad b D.val then (1:ℝ) else 0) =
      (T.card:ℝ)/(qK K:ℝ)^i := by
    rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ,
      card_monicDegK,Nat.cast_pow]
  have hi (D : MonicDegK K i) {R : K[X]} (hd : R^2 ∣ D.val) : 2*R.natDegree ≤ i := by
    have hb := natDegree_le_of_dvd hd D.property.1.ne_zero
    rwa [natDegree_pow,D.property.2] at hb
  rw [eq]
  by_cases hbi : b+1 ≤ i
  · let W (d : ℕ) (S : MonicDegK K d) :=
      (univ : Finset (MonicDegK K i)).filter (fun D => S.val^2 ∣ D.val)
    let A (d : ℕ) := (univ : Finset (MonicDegK K d)).biUnion (W d)
    have hCov : T ⊆ (Icc (b+1) (i/2)).biUnion A := by
      intro D hd
      obtain ⟨R,hr,hR,hd⟩ := (mem_filter.mp hd).2
      exact mem_biUnion.mpr ⟨R.natDegree,mem_Icc.mpr ⟨by omega,by have h := hi D hd; omega⟩,
        mem_biUnion.mpr ⟨⟨R,hr,rfl⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hd⟩⟩⟩
    have hA (d : ℕ) (hd : d ∈ Icc (b+1) (i/2)) : (A d).card ≤ qK K^(i-(b+1)) := by
      have hd' := mem_Icc.mp hd
      have h2d : 2*d ≤ i := by omega
      unfold A
      refine card_biUnion_le.trans ?_
      have hW (S : MonicDegK K d) : (W d S).card = qK K^(i-2*d) := by
        have ht : (S.val^2).natDegree = 2*d := by rw [natDegree_pow,S.property.2]
        have h := Part33a.card_monicDegK_ap_dvd (N := i) (Q := 1) (C := (0:K[X]))
          (S.property.1.pow 2) isCoprime_one_left (by rwa [ht])
        simp only [one_mul,add_zero,ht] at h
        exact h
      simp only [hW,sum_const,card_univ,card_monicDegK,nsmul_eq_mul]
      change qK K^d*qK K^(i-2*d) ≤ qK K^(i-(b+1))
      rw [←pow_add]
      exact pow_le_pow_right₀ ((by decide : 1 ≤ 2).trans (two_le_qK (K := K))) (by omega)
    have hCard : T.card ≤ (i+1)*qK K^(i-(b+1)) := by
      refine ((card_le_card hCov).trans card_biUnion_le).trans ?_
      refine (sum_le_sum hA).trans ?_
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc]
      change (i/2+1-(b+1))*qK K^(i-(b+1)) ≤ (i+1)*qK K^(i-(b+1))
      exact Nat.mul_le_mul_right _ (by omega)
    have hr : (0:ℝ) < (qK K:ℝ)^i := by exact pow_pos (qK_cast_pos (K := K)) _
    rw [div_le_iff₀ hr]
    have he : ((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)*(qK K:ℝ)^i =
        ((i+1:ℕ):ℝ)*(qK K:ℝ)^(i-(b+1)) := by
      rw [show (qK K:ℝ)^i=(qK K:ℝ)^(i-(b+1))*(qK K:ℝ)^(b+1) by
        rw [← pow_add,Nat.sub_add_cancel hbi]]
      field_simp [ne_of_gt (qK_cast_pos (K := K))]
    rw [he]
    exact_mod_cast hCard
  · have hT : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro D hD
      obtain ⟨R,_,hR,hDR⟩ := (mem_filter.mp hD).2
      have hh := hi D hDR
      omega
    rw [hT,card_empty,Nat.cast_zero,zero_div]
    positivity

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_crt_unit_abs {n i j : ℕ} {h : K[X]}
    (hij : i+j ≤ n) (D : MonicDegK K i) (M : MonicDegK K j) (hc : IsCoprime D.val M.val) :
    |∑ F ∈ compactCRTLayer n D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
        (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0| ≤
      (qK K:ℝ)^(n-i-j) := by
  calc
    _ ≤ ∑ F ∈ compactCRTLayer n D.val M.val h,
        |if IsCoprime h (F.val /ₘ D.val) then (muK (F.val /ₘ D.val):ℝ)*
          (muK ((F.val+h) /ₘ M.val):ℝ) else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F ∈ compactCRTLayer n D.val M.val h,(1:ℝ) := by
      apply sum_le_sum
      intro F _
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (by exact_mod_cast abs_muK_le_one (F.val /ₘ D.val))
          (by exact_mod_cast abs_muK_le_one ((F.val+h) /ₘ M.val)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · norm_num
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have he := card_compactCRTLayer_coprime (n := n) h D.property.1 M.property.1 hc
        (by rwa [D.property.2,M.property.2])
      rw [he,D.property.2,M.property.2,Nat.cast_pow,show n-(i+j)=n-i-j by omega]

set_option maxHeartbeats 4000000 in
theorem compactLow_cell_remove_outer_square {n i j b : ℕ} {h : K[X]}
    (hij : i+j ≤ n) (hh : h.degree < (n:WithBot ℕ)) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) h →
      ¬ compactLowSquareBad b D.val → ¬ compactLowSquareBad b M.val →
      |∑ F ∈ compactCRTLayer n D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0|
        / (qK K:ℝ)^(n-i-j) ≤ R) :
    |moveCofactorCell n h i j|/(qK K:ℝ)^n ≤
      R+((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)+((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  have hEq : moveCofactorCell n h i j =
      movingGatedBracket n h (compactBrunRow i (fun _ => 1) compactBrunMu)
        (compactBrunRow j (fun _ => 1) compactBrunMu) := by
    unfold moveCofactorCell movingGatedBracket
    apply sum_congr rfl
    intro F _
    have G : (F.val+h).Monic ∧ (F.val+h).natDegree=n := (monicMovingShift hh F).property
    rw [compactBrunRow_mu F.property.1 F.property.2 (by omega : i ≤ n),
      compactBrunRow_mu G.1 G.2 (by omega : j ≤ n)]
  rw [hEq,compactBrun_bracket_CRT]
  simp only [one_mul]
  let S := fun D : MonicDegK K i => fun M : MonicDegK K j =>
    if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
      ∑ F ∈ compactCRTLayer n D.val M.val h,
        if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0
    else 0
  let R₁ (D : MonicDegK K i) : ℝ := if compactLowSquareBad b D.val then 1 else 0
  let R₂ (M : MonicDegK K j) : ℝ := if compactLowSquareBad b M.val then 1 else 0
  let a := n-i-j
  change |∑ D,∑ M, S D M| / (qK K:ℝ)^n ≤ _
  have hq (a : ℕ) : 0 < (qK K:ℝ)^a := pow_pos (qK_cast_pos (K := K)) _
  have hBound (D : MonicDegK K i) (M : MonicDegK K j) :
      |S D M| ≤ (R+R₁ D+R₂ M)*(qK K:ℝ)^a := by
    have hR₁ : 0 ≤ R₁ D := by unfold R₁; split_ifs <;> norm_num
    have hR₂ : 0 ≤ R₂ M := by unfold R₂; split_ifs <;> norm_num
    unfold S
    split_ifs with h
    · by_cases hD : compactLowSquareBad b D.val
      · exact (compactLow_crt_unit_abs hij D M h.1).trans
          (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
            (by simp only [R₁,hD,ite_true]; linarith) (hq _).le))
      · by_cases hM : compactLowSquareBad b M.val
        · exact (compactLow_crt_unit_abs hij D M h.1).trans
            (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
              (by simp only [R₂,hM,ite_true]; linarith) (hq _).le))
        · rw [show R₁ D=0 by simp [R₁,hD],show R₂ M=0 by simp [R₂,hM],add_zero,add_zero]
          exact (div_le_iff₀ (hq a)).mp (hlocal D M h.1 h.2 hD hM)
    · rw [abs_zero]
      exact mul_nonneg (by linarith) (hq a).le
  calc
    _ ≤ (∑ D,∑ M, |S D M|)/(qK K:ℝ)^n := by
      apply div_le_div_of_nonneg_right _ (hq n).le
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ (∑ D : MonicDegK K i,∑ M : MonicDegK K j,(R+R₁ D+R₂ M)*(qK K:ℝ)^a)/(qK K:ℝ)^n :=
      div_le_div_of_nonneg_right (sum_le_sum fun D _ => sum_le_sum fun M _ => hBound D M) (hq n).le
    _ = (𝔼 D : MonicDegK K i, (𝔼 M : MonicDegK K j,(R+R₁ D+R₂ M))) := by
      simp_rw [← sum_mul,expect_eq_sum_div_card,card_univ,card_monicDegK,Nat.cast_pow,←sum_div]
      rw [show (qK K:ℝ)^n = (qK K:ℝ)^i*(qK K:ℝ)^j*(qK K:ℝ)^a by
        rw [←pow_add,←pow_add,show i+j+a=n by unfold a; omega]]
      field_simp [ne_of_gt (qK_cast_pos (K := K))]
    _ ≤ _ := by
      have hi : (univ : Finset (MonicDegK K i)).Nonempty :=
        ⟨⟨Polynomial.X^i,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      have hj : (univ : Finset (MonicDegK K j)).Nonempty :=
        ⟨⟨Polynomial.X^j,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hi,expect_const hj]
      exact add_le_add (add_le_add le_rfl (compactLow_outer_square_tail (b:=b) (i:=i)))
        (compactLow_outer_square_tail (b:=b) (i:=j))

end
end SuperPolyChar2.Part63

end Part63LowDiagonalSquareTail

