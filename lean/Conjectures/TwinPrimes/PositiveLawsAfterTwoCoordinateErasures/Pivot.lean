import Conjectures.TwinPrimes.PositiveLawsAfterTwoCoordinateErasures.Projection

namespace Erased
open Finset
noncomputable section
open scoped Classical

variable {m : ℕ} {q : Fin m → ℕ}
abbrev ep_Code (r : ℕ) := Fin r → Fin 4

def ep_sign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

def ep_M (i x : Fin 4) : ℝ := (if i=x then -1 else 1) * ep_sign i

def ep_col (i j x : Fin 4) : ℝ := ep_M i x * ep_M j x

lemma ep_absSign (i : Fin 4) : |ep_sign i| = 1 := by
  unfold ep_sign
  split <;> norm_num

lemma ep_absM (i x : Fin 4) : |ep_M i x| = 1 := by
  rw [ep_M,abs_mul,ep_absSign]
  split <;> norm_num

lemma ep_absCol (i j x : Fin 4) : |ep_col i j x| = 1 := by
  rw [ep_col,abs_mul,ep_absM,ep_absM,mul_one]

lemma ep_diag (i x : Fin 4) : ep_col i i x = 1 := by
  rw [ep_col,← sq,← sq_abs,ep_absM,one_pow]

lemma ep_orth (i j : Fin 4) (h : i ≠ j) : ∑ x, ep_col i j x = 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num at h <;> norm_num [ep_col,ep_M,ep_sign,Fin.sum_univ_four]

lemma ep_parity (j x : Fin 4) : ∏ i, ep_col i j x = 1 := by
  have h : ∏ i, ep_M i x = 1 := by
    fin_cases x <;> norm_num [Fin.prod_univ_four,ep_M,ep_sign]
  unfold ep_col
  rw [prod_mul_distrib,h,prod_const,card_univ,Fintype.card_fin,one_mul]
  have he := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (ep_absM j x)
  rcases he with he|he <;> rw [he] <;> norm_num

lemma ep_four (a : Fin 4 → ℝ) (ha : ∀ i, |a i| = 1) (hp : ∏ i, a i = -1) :
    |∑ i, a i| = 2 := by
  have h (i) := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (ha i)
  rw [Fin.prod_univ_four] at hp
  rw [Fin.sum_univ_four]
  rcases h 0 with h0|h0 <;> rcases h 1 with h1|h1 <;>
    rcases h 2 with h2|h2 <;> rcases h 3 with h3|h3 <;>
    norm_num [h0,h1,h2,h3] at hp <;> norm_num [h0,h1,h2,h3]

variable {r d : ℕ}

def ep_pair (u v x : ep_Code r) : ℝ := ∏ j, ep_col (u j) (v j) (x j)

lemma ep_pairAbs (u v x : ep_Code r) : |ep_pair u v x| = 1 := by
  simp [ep_pair,Finset.abs_prod,ep_absCol]

lemma ep_pairDiag (u x : ep_Code r) : ep_pair u u x = 1 := by
  simp [ep_pair,ep_diag]

lemma ep_pairZero (u v : ep_Code r) (hu : u ≠ v) : ∑ x, ep_pair u v x = 0 := by
  have h : ∃ j, u j ≠ v j := Function.ne_iff.mp hu
  obtain ⟨j,hj⟩ := h
  unfold ep_pair
  rw [← Fintype.prod_sum (fun i x => ep_col (u i) (v i) x)]
  exact prod_eq_zero (mem_univ j) (ep_orth _ _ hj)

abbrev ep_q (d : ℕ) : Fin (d+1) → ℕ := fun _ => d

def ep_factor (e : Fin d ≃ ep_Code r) (u : Fin d) : Fin (d+1) → Fin d → ℝ :=
  Fin.cases (fun _ => 1) (fun i x => ep_pair (e u) (e i) (e x))

def ep_row (e : Fin d ≃ ep_Code r) (u : Fin d) (x : Pt (ep_q d)) : ℝ :=
  (∏ j, ep_sign (e u j)) * ∏ v, ep_factor e u v (x v)

lemma ep_rabs (e : Fin d ≃ ep_Code r) (u : Fin d) (x : Pt (ep_q d)) :
    |ep_row e u x| = 1 := by
  rw [ep_row,Fin.prod_univ_succ (fun v => ep_factor e u v (x v))]
  simp [ep_factor,abs_mul,Finset.abs_prod,ep_absSign,ep_pairAbs]

lemma ep_bent (e : Fin d ≃ ep_Code r) (x : Pt (ep_q d)) :
    |∑ u, ep_row e u x| = (2:ℝ)^r := by
  let B := fun j : Fin r => fun b : Fin 4 =>
    ep_sign b * ∏ v : Fin d, ep_col b (e v j) (e (x v.succ) j)
  have hB (j) : |∑ b, B j b| = 2 := by
    apply ep_four
    · intro b
      simp [B,abs_mul,Finset.abs_prod,ep_absSign,ep_absCol]
    · unfold B
      rw [prod_mul_distrib, prod_comm (f := fun b v => ep_col b (e v j) (e (x v.succ) j))]
      simp only [ep_parity,prod_const_one,mul_one]
      norm_num [Fin.prod_univ_four,ep_sign]
  have hsum : (∑ u, ep_row e u x) = ∏ j, ∑ b, B j b := by
    rw [Fintype.prod_sum B]
    refine Fintype.sum_equiv e _ _ fun u => ?_
    rw [ep_row,Fin.prod_univ_succ (fun v => ep_factor e u v (x v))]
    simp only [ep_factor,Fin.cases_zero,Fin.cases_succ,one_mul,ep_pair,B,prod_mul_distrib]
    rw [prod_comm (f := fun v j => ep_col (e u j) (e v j) (e (x v.succ) j))]
  rw [hsum,Finset.abs_prod]
  simp [hB]

def ep_mix (S : Finset (Fin (d+1))) (x y : Pt (ep_q d)) : Pt (ep_q d) :=
  fun i => if i ∈ S then y i else x i

lemma ep_drop (e : Fin d ≃ ep_Code r) (S : Finset (Fin (d+1))) (x : Pt (ep_q d))
    (u v : Fin d) (hv : v.succ ∈ S) (hne : v ≠ u) :
    (∑ y, ep_row e u (ep_mix S x y)) = 0 := by
  let F := fun i : Fin (d+1) => fun b : Fin d =>
    ep_factor e u i (if i ∈ S then b else x i)
  have hz : (∑ b, F v.succ b) = 0 := by
    have h : ∑ b, ep_pair (e u) (e v) (e b) = 0 :=
      (Fintype.sum_equiv e (fun b => ep_pair (e u) (e v) (e b))
        (ep_pair (e u) (e v)) (fun _ => rfl)).trans
        (ep_pairZero (e u) (e v) (e.injective.ne hne.symm))
    simpa only [F,ep_factor,Fin.cases_succ,ite_eq_left hv] using h
  unfold ep_row
  rw [← mul_sum]
  change (∏ j, ep_sign (e u j)) * (∑ y : Fin (d+1) → Fin d, ∏ i, F i (y i)) = 0
  rw [← Fintype.prod_sum F,prod_eq_zero (mem_univ v.succ) hz,mul_zero]

lemma ep_keep (e : Fin d ≃ ep_Code r) (S : Finset (Fin (d+1))) (x y : Pt (ep_q d))
    (u : Fin d) (h : S ⊆ {0,u.succ}) :
    ep_row e u (ep_mix S x y) = ep_row e u x := by
  unfold ep_row
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · have h' := h hi
    simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl
    · simp [ep_factor]
    · simp [ep_factor,ep_pairDiag]
  · simp [ep_mix,hi]

lemma ep_card (d : ℕ) : Fintype.card (Pt (ep_q d)) = ∏ i, ep_q d i := by
  simp [Pt,Fintype.card_pi]

lemma ep_rs (e : Fin d ≃ ep_Code r) (S : Finset (Fin (d+1))) (x : Pt (ep_q d))
    (u : Fin d) : (∑ y, ep_row e u (ep_mix S x y)) =
      ((∏ i, ep_q d i : ℕ):ℝ) * (if S ⊆ {0,u.succ} then ep_row e u x else 0) := by
  by_cases h : S ⊆ {0,u.succ}
  · simp only [ite_eq_left h, ep_keep e S x _ u h, sum_const,card_univ,ep_card,nsmul_eq_mul]
  · rw [ite_eq_right h,mul_zero]
    obtain ⟨i,hi,hi'⟩ := not_subset.mp h
    obtain ⟨v,rfl⟩ := Fin.exists_succ_eq.mpr (show i ≠ 0 from fun h0 => hi' (by rw [h0]; simp))
    exact ep_drop e S x u v hi (fun he => hi' (by rw [he]; simp))

def ep_set (e : Fin d ≃ ep_Code r) :=
  univ.filter fun x : Pt (ep_q d) => (∑ u, ep_row e u x) = (2:ℝ)^r

lemma ep_binary (e : Fin d ≃ ep_Code r) (x : Pt (ep_q d)) :
    (if x ∈ ep_set e then (2:ℝ) else 0) - 1 = (∑ u, ep_row e u x) / (2:ℝ)^r := by
  have hp : 0 < (2:ℝ)^r := by positivity
  rcases (abs_eq hp.le).mp (ep_bent e x) with h|h
  · rw [ite_eq_left (show x ∈ ep_set e from mem_filter.mpr ⟨mem_univ _,h⟩),h,div_self hp.ne']
    norm_num
  · have h' : x ∉ ep_set e := fun he => by
      have h'' := (mem_filter.mp he).2
      linarith only [h,h'',hp]
    rw [ite_eq_right h',h,neg_div,div_self hp.ne',zero_sub]

lemma ep_sum (e : Fin d ≃ ep_Code r) (S : Finset (Fin (d+1))) (x : Pt (ep_q d)) :
    (∑ y, ((if ep_mix S x y ∈ ep_set e then (2:ℝ) else 0)-1)) =
      ((∏ i, ep_q d i : ℕ):ℝ) *
        (∑ u : Fin d, if S ⊆ {0,u.succ} then ep_row e u x else 0) / (2:ℝ)^r := by
  simp only [ep_binary,← sum_div]
  rw [sum_comm]
  simp only [ep_rs,← mul_sum]

lemma ep_large (S : Finset (Fin (d+1))) (hS : 3 ≤ S.card) (u : Fin d) :
    ¬ S ⊆ {0,u.succ} := by
  intro h
  have h' := card_le_card h
  rw [card_pair (Fin.succ_ne_zero u).symm] at h'
  omega

lemma ep_half (e : Fin d ≃ ep_Code r) (hd : 2 ≤ d) :
    2*(ep_set e).card = ∏ i, ep_q d i := by
  let x : Pt (ep_q d) := fun _ => e.symm (fun _ => 0)
  have hm : ∀ y, ep_mix univ x y = y := by intro y; funext i; simp [ep_mix]
  have hc : 3 ≤ (univ : Finset (Fin (d+1))).card := by simp; omega
  have hf : univ.filter (fun y => y ∈ ep_set e) = ep_set e := by ext; simp
  have he := ep_sum e univ x
  simp only [hm,ep_large univ hc,↓reduceIte,sum_const_zero,mul_zero,zero_div,
    sum_sub_distrib,← sum_filter,hf,sum_const,card_univ,ep_card,nsmul_eq_mul,mul_one] at he
  have he' : ((ep_set e).card:ℝ) * 2 = ((∏ i, ep_q d i : ℕ) : ℝ) := sub_eq_zero.mp he
  rw [mul_comm]
  exact_mod_cast he'

lemma ep_pos (d : ℕ) (hd : 2 ≤ d) : 0 < ((∏ i, ep_q d i : ℕ):ℝ) := by
  exact_mod_cast (prod_pos (s := univ) (f := ep_q d) (fun _ _ => show 0 < d by omega))

lemma ep_ne (e : Fin d ≃ ep_Code r) (hd : 2 ≤ d) : (ep_set e).Nonempty := by
  have hp : 0 < ∏ i, ep_q d i := by exact_mod_cast ep_pos d hd
  rw [← ep_half e hd] at hp
  exact card_pos.mp (by omega)

lemma ep_P (e : Fin d ≃ ep_Code r) (hd : 2 ≤ d)
    (S : Finset (Fin (d+1))) (x : Pt (ep_q d)) :
    P (ep_set e) S x =
      (∑ u : Fin d, if S ⊆ {0,u.succ} then ep_row e u x else 0) / (2:ℝ)^r := by
  have hp := ep_pos d hd
  have hn : 0 < ((ep_set e).card:ℝ) := by exact_mod_cast card_pos.mpr (ep_ne e hd)
  have hdiv : ((∏ i, ep_q d i : ℕ):ℝ) / (ep_set e).card = 2 := by
    apply (div_eq_iff hn.ne').mpr
    exact_mod_cast (ep_half e hd).symm
  have he := ep_sum e S x
  rw [sum_sub_distrib,sum_const,card_univ,ep_card,nsmul_eq_mul,mul_one] at he
  unfold P E
  rw [hdiv,div_sub_one hp.ne']
  change ((∑ y, if ep_mix S x y ∈ ep_set e then (2:ℝ) else 0) -
    ((∏ i, ep_q d i : ℕ):ℝ)) / ((∏ i, ep_q d i : ℕ):ℝ) = _
  rw [he,mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']

lemma ep_P0 (e : Fin d ≃ ep_Code r) (hd : 2 ≤ d) (x : Pt (ep_q d)) :
    P (ep_set e) {0} x = (∑ u, ep_row e u x) / (2:ℝ)^r := by
  simp [ep_P e hd]

lemma ep_P1 (e : Fin d ≃ ep_Code r) (hd : 2 ≤ d) (u : Fin d) (x : Pt (ep_q d)) :
    P (ep_set e) {u.succ} x = ep_row e u x / (2:ℝ)^r := by
  simp [ep_P e hd]

lemma ep_P2 (e : Fin d ≃ ep_Code r) (hd : 2 ≤ d) (u : Fin d) (x : Pt (ep_q d)) :
    P (ep_set e) {0,u.succ} x = ep_row e u x / (2:ℝ)^r := by
  simp [ep_P e hd,insert_subset_iff]

lemma ep_bound (e : Fin d ≃ ep_Code r) (hd : 2 ≤ d) (i : Fin (d+1))
    (x : Pt (ep_q d)) : P (ep_set e) {i} x ^ 2 ≤ 1 := by
  have hp : 0 < (2:ℝ)^r := by positivity
  have h : |P (ep_set e) {i} x| ≤ 1 := by
    cases i using Fin.cases with
    | zero => rw [ep_P0 e hd,abs_div,ep_bent,abs_of_pos hp,div_self hp.ne']
    | succ u =>
      rw [ep_P1 e hd,abs_div,ep_rabs,abs_of_pos hp]
      exact div_le_self zero_le_one (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h

lemma ep_good (e : Fin d ≃ ep_Code r) (hd : 2 ≤ d) : good (ep_set e) := by
  refine ⟨ep_ne e hd,?_,?_⟩
  · intro S hs x
    simp [ep_P e hd,ep_large S hs.ge]
  · intro i
    unfold E
    apply (div_le_iff₀ (ep_pos d hd)).mpr
    calc
      _ ≤ ∑ _x : Pt (ep_q d), (1:ℝ) := sum_le_sum fun x _ => ep_bound e hd i x
      _ = _ := by rw [sum_const,card_univ,ep_card,nsmul_eq_mul,mul_one,one_mul]

lemma ep_rad (r : ℕ) : rad (4^r+1) = (2:ℝ)^r := by
  unfold rad
  push_cast
  rw [add_sub_cancel_right,show (4:ℝ)^r = ((2:ℝ)^r)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num,
    Real.sqrt_sq (by positivity)]

lemma ep_tight (e : Fin (4^r) ≃ ep_Code r) (hd : 2 ≤ 4^r) :
    tight (ep_set e) 0 := by
  constructor
  · intro x
    rw [ep_P0 e hd,sum_div]
    refine sum_bij (fun u _ => u.succ) ?_ ?_ ?_ ?_
    · intro u _
      exact mem_erase.mpr ⟨Fin.succ_ne_zero _,mem_univ _⟩
    · intro u _ v _ he
      exact Fin.succ_injective _ he
    · intro v hv
      obtain ⟨u,rfl⟩ := Fin.exists_succ_eq.mpr (mem_erase.mp hv).1
      exact ⟨u,mem_univ _,rfl⟩
    · intro u _
      exact (ep_P2 e hd u x).symm
  · intro v hv x
    obtain ⟨u,rfl⟩ := Fin.exists_succ_eq.mpr (mem_erase.mp hv).1
    rw [ep_P2 e hd,abs_div,ep_rabs,abs_of_pos (by positivity : 0 < (2:ℝ)^r),ep_rad]

theorem pivot (r : ℕ) (hr : 1 ≤ r) :
    ∃ (q : Fin (4^r+1) → ℕ) (A : Finset (Pt q)), good A ∧
      2*A.card = (∏ i, q i) ∧ ∃ i, tight A i := by
  have hd : 2 ≤ 4^r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [pow_succ]
    have hpos : 0 < 4^s := by positivity
    omega
  let e : Fin (4^r) ≃ ep_Code r := Fintype.equivOfCardEq (by simp [ep_Code])
  exact ⟨ep_q (4^r),ep_set e,ep_good e hd,ep_half e hd,0,ep_tight e hd⟩

end
end Erased
