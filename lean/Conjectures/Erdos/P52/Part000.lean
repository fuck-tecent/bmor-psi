import Mathlib

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

def ctr (i : Fin (d+1)) : ℝ := 4 * (i.val : ℝ)

def testPoly (d : ℕ) (x : ℝ) := ∏ j : Fin (d+1), (x - ctr j)

set_option maxHeartbeats 4000000 in
lemma gap {i j : Fin (d+1)} (h : i ≠ j) : ctr i + 4 ≤ ctr j ∨ ctr j + 4 ≤ ctr i := by
  unfold ctr
  rcases lt_or_gt_of_ne h with hi|hi
  · have l : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hi)
    left; linarith
  have l : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hi)
  right; linarith

set_option maxHeartbeats 4000000 in
lemma sides (i : Fin (d+1)) :
    testPoly d (ctr i+1) * testPoly d (ctr i-1) ≤ -1 := by
  rw [testPoly,testPoly,← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [add_sub_cancel_left,sub_right_comm (ctr i) (1:ℝ) (ctr i),sub_self,zero_sub,one_mul,neg_mul]
  apply neg_le_neg
  apply Finset.one_le_prod₀
  intro j hj
  have h : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases gap h with g|g
  · nlinarith [sq_nonneg (ctr i-ctr j-4)]
  nlinarith [sq_nonneg (ctr j-ctr i-4)]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

set_option maxHeartbeats 4000000 in
lemma others (i : Fin (d+1)) (x : ℝ) (e : |x - ctr i| ≤ 1) :
    |x - ctr i| * 2^d ≤ |testPoly d x| := by
  rw [testPoly,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),abs_mul,Finset.abs_prod]
  have k : (Finset.univ.erase i).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  conv_lhs => rw [← k,← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
  intro j hj
  rw [abs_le] at e
  rcases gap (Finset.mem_erase.mp hj).1 with h|h
  · exact le_trans (by linarith : 2 ≤ x - ctr j) (le_abs_self _)
  exact le_trans (by linarith : 2 ≤ -(x - ctr j)) (neg_le_abs _)

set_option maxHeartbeats 4000000 in
lemma end_large (i : Fin (d+1)) (x : ℝ) (e : |x - ctr i| = 1)
    (h : 0 ≤ testPoly d x) : 1 ≤ testPoly d x := by
  have t := others i x e.le
  rw [e,one_mul,abs_of_nonneg h] at t
  exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans t

set_option maxHeartbeats 4000000 in
lemma root_exists (i : Fin (d+1)) : ∃ x, testPoly d x = 1 ∧ |x - ctr i| ≤ 1 := by
  have z : testPoly d (ctr i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have c : Continuous (testPoly d) := by unfold testPoly; fun_prop
  by_cases h : 0 ≤ testPoly d (ctr i+1)
  · have h' := end_large i (ctr i+1) (by simp) h
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show ctr i ≤ ctr i+1 by linarith)
      c.continuousOn (show (1:ℝ) ∈ Set.Icc (testPoly d (ctr i)) (testPoly d (ctr i+1)) from ⟨by rw [z];norm_num,h'⟩)
    exact ⟨x,e,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  have a : 0 ≤ testPoly d (ctr i-1) := by
    by_contra! hu
    linarith [sides i,mul_pos_of_neg_of_neg (lt_of_not_ge h) hu]
  have a' := end_large i (ctr i-1) (by rw [sub_right_comm,sub_self];norm_num) a
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' (show ctr i-1 ≤ ctr i by linarith)
    c.continuousOn (show (1:ℝ) ∈ Set.Icc (testPoly d (ctr i)) (testPoly d (ctr i-1)) from ⟨by rw [z]; norm_num,a'⟩)
  exact ⟨x,e,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

def pt (d : ℕ) (i : Fin (d+1)) := (root_exists i).choose

set_option maxHeartbeats 4000000 in
lemma eq_one (i : Fin (d+1)) : testPoly d (pt d i) = 1 := (root_exists i).choose_spec.1
set_option maxHeartbeats 4000000 in
lemma near (i : Fin (d+1)) : |pt d i - ctr i| ≤ 1 := (root_exists i).choose_spec.2

set_option maxHeartbeats 4000000 in
lemma distinct (d : ℕ) : Function.Injective (pt d) := by
  intro i j e
  by_contra ht
  have a := abs_le.mp (near i)
  have b := abs_le.mp (near j)
  rcases gap ht with h|h <;> linarith

set_option maxHeartbeats 4000000 in
lemma nonzero (i : Fin (d+1)) : pt d i ≠ 0 := by
  intro h
  have z := eq_one i
  rw [h,testPoly,Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d+1))) (by simp [ctr])] at z
  norm_num at z

set_option maxHeartbeats 4000000 in
lemma tiny (d : ℕ) : |pt d 0| ≤ ((2:ℝ)^d)⁻¹ := by
  have h := others _ _ (near (0 : Fin (d+1)))
  rw [eq_one,abs_one,show ctr (0 : Fin (d+1)) = 0 by simp [ctr],sub_zero] at h
  rwa [← one_div,le_div_iff₀ (by positivity)]

set_option maxHeartbeats 4000000 in
lemma size (i : Fin (d+1)) : |pt d i| ≤ 4*((d:ℝ)+1) := by
  have e := abs_le.mp (near i)
  unfold ctr at e
  have h : (i.val:ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Polynomial

set_option maxHeartbeats 4000000 in
lemma highest (d : ℕ) :
    ∃ a : Fin (d+1) → ℤ, ∀ i, pt d i ^ (d+1) = ∑ j, pt d i ^ j.val * (a j:ℝ) := by
  let b (j : Fin (d+1)) : ℤ := 4*j.val
  let P : ℤ[X] := ∏ j, (X - C (b j))
  have m : P.Monic := monic_prod_X_sub_C b _
  have e : P.natDegree = d + 1 := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have k : P.coeff (d+1) = 1 := e ▸ m.coeff_natDegree
  refine ⟨fun j => (if j = 0 then 1 else 0) - P.coeff j.val,fun i => ?_⟩
  have t : P.eval₂ (Int.castRingHom ℝ) (pt d i) = 1 := by
    unfold P
    rw [eval₂_finsetProd]
    simpa [b,ctr,testPoly] using eq_one i
  rw [eval₂_eq_sum_range,e,Finset.sum_range_succ,k,map_one,one_mul,
    ← Fin.sum_univ_eq_sum_range] at t
  simp only [Int.cast_sub,apply_ite,Int.cast_one,Int.cast_zero,mul_sub,mul_one,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Fin.val_zero,pow_zero]
  rw [eq_sub_iff_add_eq'.mpr t]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm ..

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Matrix

abbrev Row (d : ℕ) := Fin (d+1) → ℝ
abbrev V (d : ℕ) := vandermonde (pt d)

def alg (d : ℕ) : Subring (Row d) :=
  { add_mem' := by
      rintro x y ⟨M,hm⟩ ⟨N,hn⟩
      refine ⟨M+N,?_⟩
      rw [show diagonal (x+y) = diagonal x + diagonal y from (diagonal_add x y).symm,add_mul,hm,hn,Matrix.map_add,mul_add]
      exact map_add _
    carrier := {x | ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ,
      diagonal x * V d = V d * M.map (Int.castRingHom ℝ)}
    zero_mem' := ⟨0,by simp⟩
    one_mem' := ⟨1,by simp⟩
    neg_mem' := by
      rintro x ⟨M,h⟩
      refine ⟨-M,?_⟩
      rw [show diagonal (-x) = -diagonal x from (diagonal_neg x).symm,neg_mul,h,Matrix.map_neg,mul_neg]
      exact map_neg _
    mul_mem' := by
      rintro x y ⟨M,hm⟩ ⟨N,hn⟩
      refine ⟨M*N,?_⟩
      rw [show diagonal (x*y) = diagonal x * diagonal y from (diagonal_mul_diagonal x y).symm,
        mul_assoc,hn,← mul_assoc,hm,mul_assoc,Matrix.map_mul] }

set_option maxHeartbeats 4000000 in
lemma unitV (d : ℕ) : IsUnit (V d).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (distinct d))

set_option maxHeartbeats 4000000 in
lemma integral {x : Row d} (h : x ∈ alg d) : ∃ z : ℤ, ∑ i, x i = (z:ℝ) := by
  obtain ⟨M,e⟩ := h
  refine ⟨M.trace,?_⟩
  have a := congrArg (fun X => trace (X * (V d)⁻¹)) e
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (unitV d),mul_one,trace_diagonal,
    trace_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (unitV d),one_mul] at a
  rw [a]
  simp [Matrix.trace]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Matrix

set_option maxHeartbeats 4000000 in
lemma column (j : Fin (d+1)) :
    ∃ c : Fin (d+1) → ℤ, ∀ i, pt d i * pt d i ^ j.val = ∑ k, pt d i ^ k.val * (c k:ℝ) := by
  by_cases h : j.val + 1 < d + 1
  · let l : Fin (d+1) := ⟨j.val+1,h⟩
    exact ⟨fun k => if k = l then 1 else 0,fun i => by simp [l,pow_succ',mul_ite]⟩
  obtain ⟨a,ha⟩ := highest d
  refine ⟨a, fun i => ?_⟩
  rw [← pow_succ',show j.val+1 = d+1 by omega,ha]

set_option maxHeartbeats 4000000 in
lemma pt_mem (d : ℕ) : pt d ∈ alg d := by
  choose c hc using fun j : Fin (d+1) => column j
  refine ⟨Matrix.of fun i j => c j i,?_⟩
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_apply]
  exact hc j i

def basis (m : ℕ) (j : Fin (d+1)) (i : Fin (d+1)) : ℝ := pt d i ^ m * pt d i ^ j.val

set_option maxHeartbeats 4000000 in
lemma basis_mem (m : ℕ) (j : Fin (d+1)) : basis m j ∈ alg d :=
  (alg d).mul_mem ((alg d).pow_mem (pt_mem d) m) ((alg d).pow_mem (pt_mem d) j.val)

def evalZ (m : ℕ) (c : Fin (d+1) → ℤ) (i : Fin (d+1)) := ∑ j, basis m j i * (c j:ℝ)

set_option maxHeartbeats 4000000 in
lemma evalZ_mem (m : ℕ) (c : Fin (d+1) → ℤ) : evalZ m c ∈ alg d := by
  have h (j : Fin (d+1)) : basis m j * (c j:Row d) ∈ alg d :=
    (alg d).mul_mem (basis_mem m j) (by simp)
  have e : evalZ m c = ∑ j, basis m j * (c j:Row d) := by
    ext
    simp [evalZ,Finset.sum_apply]
  rw [e]
  exact (alg d).sum_mem fun i _ => h i

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Matrix

set_option maxHeartbeats 4000000 in
lemma coordinates (m : ℕ) (v : Row d) :
    ∃ c : Row d, ∀ i, ∑ j, basis m j i * c j = v i := by
  let w : Row d := fun i => v i / pt d i ^ m
  refine ⟨(V d)⁻¹.mulVec w, fun i => ?_⟩
  have e : (V d).mulVec ((V d)⁻¹.mulVec w) = w := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (unitV d),one_mulVec]
  simp only [basis,mul_assoc,← Finset.mul_sum]
  change pt d i ^ m * ((V d).mulVec ((V d)⁻¹.mulVec w)) i = v i
  rw [e]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (nonzero _))

set_option maxHeartbeats 4000000 in
lemma signed_round (x a : ℝ) :
    ∃ z : ℤ, |(z:ℝ)-x| ≤ 1 ∧ a*((z:ℝ)-x) ≤ 0 := by
  rcases le_total 0 a with h|h
  · exact ⟨⌊x⌋,abs_le.mpr (by constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]),
      mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (Int.floor_le _))⟩
  exact ⟨⌈x⌉,abs_le.mpr (by constructor <;> linarith [Int.le_ceil x,Int.ceil_lt_add_one x]),
    mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (Int.le_ceil _))⟩

set_option maxHeartbeats 4000000 in
lemma directed {J : Type} [Fintype J] (σ : J → Fin (d+1)) (w : J → ℝ)
    (m : ℕ) (v : Row d) :
    ∃ c : Fin (d+1) → ℤ,
      (∀ i, |evalZ m c i - v i| ≤ ∑ j, |basis m j i|) ∧
      ∑ t, w t * (evalZ m c (σ t) - v (σ t)) ≤ 0 := by
  obtain ⟨b,hb⟩ := coordinates m v
  choose c he hs using fun j => signed_round (b j) (∑ t, w t * basis m j (σ t))
  have e (i) : evalZ m c i - v i = ∑ j, basis m j i * ((c j:ℝ) - b j) := by
    simp only [evalZ,mul_sub,Finset.sum_sub_distrib,hb]
  refine ⟨c,fun i => ?_,?_⟩
  · rw [e]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (he j)
  simp only [e,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  exact Finset.sum_nonpos (fun j _ => hs j)

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

set_option maxHeartbeats 4000000 in
lemma rate_points (B δ : ℝ) (hδ : 0 < δ) :
    ∃ (d : ℕ) (r a b : ℝ), 0 < r ∧ 0 < a ∧ 0 < b ∧
    B+1 ≤ r*a ∧ r*b ≤ δ/2 ∧ |pt d 0| ≤ exp (-a) ∧
    ∀ i, |pt d i| ≤ exp b := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1:ℝ) ((B+1)*32/δ))
  obtain ⟨hk,h⟩ := max_lt_iff.mp hk
  let u : ℝ := k
  have hu : 1 < u := hk
  have hp : 0 < u := by linarith
  let r := δ/(16*u)
  have hr : 0 < r := by unfold r; positivity
  have e : r*(16*u) = δ := div_mul_cancel₀ _ (by positivity)
  have t : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨k*k,r,u*u*log 2,8*u,hr,by positivity,by positivity,?_,?_,?_,?_⟩
  · have a : (B+1)*32 < u*δ := (div_lt_iff₀ hδ).mp h
    have m := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9])
      (show 0 ≤ r*u*u by positivity)
    linarith only [m,congrArg (u * ·) e,a]
  · linarith only [e]
  · refine (tiny _).trans ?_
    rw [Real.exp_neg,← Real.exp_log (show (0:ℝ) < 2^(k*k) by positivity),Real.log_pow,
      Nat.cast_mul]
  intro i
  refine (size i).trans ?_
  rw [Nat.cast_mul]
  change 4*(u*u+1) ≤ exp (8*u)
  have l := Real.add_one_le_exp (4*u)
  have z := pow_le_pow_left₀ (by positivity) l 2
  rw [show 8*u = 4*u+4*u by ring, Real.exp_add]
  nlinarith [sq_nonneg (u-1)]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

set_option maxHeartbeats 4000000 in
lemma fixed_loss {δ : ℝ} (h : 0 < δ) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, C ≤ δ*l := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C/δ)
  filter_upwards [eventually_ge_atTop N] with l hl
  rw [mul_comm]
  exact (div_le_iff₀ h).mp (hN.le.trans (Nat.cast_le.mpr hl))

set_option maxHeartbeats 4000000 in
lemma columns (d : ℕ) : ∃ K : ℝ, ∀ (i : Fin (d+1)) (m : ℕ) (a : ℝ),
    |pt d i| ≤ exp a → ∑ j, |basis m j i| ≤ exp (m*a+K) := by
  let f (i : Fin (d+1)) := ∑ j : Fin (d+1), |pt d i ^ j.val|
  obtain ⟨K,hK⟩ := (Set.finite_range f).bddAbove
  refine ⟨K,fun i m a h => ?_⟩
  simp only [basis,abs_mul,← Finset.mul_sum,abs_pow,Real.exp_add,Real.exp_nat_mul]
  apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) _ (by positivity) (by positivity)
  simp only [← abs_pow]
  exact (hK (Set.mem_range_self i)).trans (by linarith [Real.add_one_le_exp K])

def Errors (d l m : ℕ) (B δ : ℝ) : Prop :=
  (∑ j : Fin (d+1), |basis m j 0|) ≤ exp (-B*l) ∧
    ∀ i : Fin (d+1), ∑ j, |basis m j i| ≤ exp (δ*l)

set_option maxHeartbeats 4000000 in
theorem shifts (B δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∀ᶠ l : ℕ in atTop, ∃ m, Errors d l m B δ := by
  obtain ⟨d,r,a,b,hr,ha,hb,ha',hb',u,v⟩ := rate_points B δ hδ
  obtain ⟨K,k⟩ := columns d
  refine ⟨d,?_⟩
  filter_upwards [fixed_loss (by norm_num : (0:ℝ) < 1) K, fixed_loss (half_pos hδ) (b+K)]
    with l hl ht
  let m := ⌈r*l⌉₊
  have q : r*l ≤ (m:ℝ) := Nat.le_ceil _
  have t : (m:ℝ) < r*l+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨m,(k 0 m _ u).trans (Real.exp_le_exp.mpr ?_),
    fun i => (k i m _ (v i)).trans (Real.exp_le_exp.mpr ?_)⟩
  · linarith only [hl, mul_le_mul_of_nonneg_right q ha.le,
      mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) l)]
  linarith only [ht,mul_le_mul_of_nonneg_right t.le hb.le,
    mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) l)]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]

abbrev Coef (d : ℕ) := Fin (d+1) → ℤ

def Good (m l : ℕ) (B δ u : ℝ) (a : Coef d) : Prop :=
  |evalZ m a 0 - u| ≤ exp (-B*l) ∧ ∀ i : Fin d, |evalZ m a i.succ| ≤ exp (δ*l)

set_option maxHeartbeats 4000000 in
lemma Errors.round (h : Errors d l m B δ) (u : ℝ) (σ : T → Fin d) (w : T → ℝ) :
    ∃ a : Coef d, Good m l B δ u a ∧ ∑ t, w t * evalZ m a (σ t).succ ≤ 0 := by
  let v : Row d := fun i => if i = 0 then u else 0
  obtain ⟨a,he,hw⟩ := directed (fun t => (σ t).succ) w m v
  refine ⟨a,⟨?_,fun i => ?_⟩,?_⟩
  · simpa [v] using (he 0).trans h.1
  · simpa [v] using (he i.succ).trans (h.2 _)
  simpa [v] using hw

set_option maxHeartbeats 4000000 in
lemma Errors.entry (h : Errors d l m B δ) (u : ℝ) : ∃ a : Coef d, Good m l B δ u a := by
  obtain ⟨a,g,_⟩ := h.round u (fun t : Empty => t.elim) 0
  exact ⟨a,g⟩

set_option maxHeartbeats 4000000 in
lemma Errors.row (h : Errors d l m B δ) (u : ℝ) (σ : T → Fin d) (f g : T → ℝ) :
    ∃ a : Coef d, Good m l B δ u a ∧
      ∑ t, (f t * evalZ m a (σ t).succ + g t)^2 ≤
        exp (δ*l)^2 * (∑ t, (f t)^2) + ∑ t, (g t)^2 := by
  obtain ⟨a,ha,hs⟩ := h.round u σ (fun t => f t * g t)
  refine ⟨a,ha,?_⟩
  refine le_trans ?_ (add_le_of_nonpos_right (show 2 * ∑ t, f t*g t*evalZ m a (σ t).succ ≤ 0 by linarith))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have ht := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
    rw [abs_of_pos (Real.exp_pos _)]; exact ha.2 (σ t) :
      |evalZ m a (σ t).succ| ≤ |exp (δ*l)|)) (sq_nonneg (f t))
  linarith only [ht]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]

set_option maxHeartbeats 4000000 in
lemma Errors.family (h : Errors d l m B δ) (u : I → ℝ) (σ : T → Fin d)
    (f : T → I → ℝ) (K : Finset I) :
    ∃ a : I → Coef d, (∀ i, Good m l B δ (u i) (a i)) ∧
      ∑ t, (∑ i ∈ K, f t i * evalZ m (a i) (σ t).succ)^2 ≤
        exp (δ*l)^2 * ∑ t, ∑ i ∈ K, (f t i)^2 := by
  induction K using Finset.induction_on with
  | empty =>
    choose a ha using fun i => h.entry (u i)
    exact ⟨a,ha,by simp⟩
  | @insert j K hj ih =>
    obtain ⟨a,ha,e⟩ := ih
    let g (t : T) := ∑ i ∈ K, f t i * evalZ m (a i) (σ t).succ
    obtain ⟨b,hb,q⟩ := h.row (u j) σ (fun t => f t j) g
    let A := Function.update a j b
    have t : A j = b := Function.update_self ..
    refine ⟨A, fun i => ?_,?_⟩
    · by_cases h : i = j
      · rw [h,t]; exact hb
      rw [show A i = a i from Function.update_of_ne h ..]
      exact ha _
    have k (v : T) : ∑ i ∈ K, f v i * evalZ m (A i) (σ v).succ = g v := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show A i = a i from Function.update_of_ne (show i ≠ j by rintro rfl; contradiction) ..]
    simp only [Finset.sum_insert hj,t,k,Finset.sum_add_distrib,mul_add]
    exact q.trans (add_le_add le_rfl e)

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]
variable {S : Type} [Fintype X] [Fintype I]

def Separates (D : Finset S) (p : S → T → X → I) (f : T → X → ℝ) : Prop :=
  ∀ t x y, f t x ≠ 0 → f t y ≠ 0 → (∀ s ∈ D, p s t x = p s t y) → x = y

def splitRow (p : T → X → I) (f : T → X → ℝ) (v : T × I) (x : X) :=
  if p v.1 x = v.2 then f v.1 x else 0

omit [Fintype X] [Fintype T] [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma Separates.split {s : S} {D : Finset S} {p : S → T → X → I} {f : T → X → ℝ}
    (h : Separates (insert s D) p f) :
    Separates D (fun r v => p r v.1) (splitRow (p s) f) := by
  rintro ⟨t,i⟩ x y hx hy g
  simp only [splitRow,ne_eq,ite_eq_right_iff,not_imp] at hx hy
  refine h t x y hx.2 hy.2 (fun r hr => ?_)
  rcases Finset.mem_insert.mp hr with rfl|a
  · exact hx.1.trans hy.1.symm
  exact g r a

set_option maxHeartbeats 4000000 in
lemma splits_energy (p : T → X → I) (f : T → X → ℝ) :
    ∑ v, ∑ x, (splitRow p f v x)^2 = ∑ t, ∑ x, (f t x)^2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  simp [splitRow,ite_pow]

omit [Fintype I] [Fintype T] in
set_option maxHeartbeats 4000000 in
lemma Separates.empty {p : S → T → X → I} {f : T → X → ℝ} (h : Separates ∅ p f) (t : T) :
    (∑ x, f t x)^2 = ∑ x, (f t x)^2 := by
  rw [sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f t x = 0
  · simp [hx]
  rw [Finset.sum_eq_single x, sq]
  · exact fun y _ hy => Classical.byContradiction fun a => hy (h t y x a hx (by simp))
  simp

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]
variable {S : Type} [Fintype X] [Fintype I]

def form (m : ℕ) (D : Finset S) (σ : T → Fin d) (p : S → T → X → I)
    (f : T → X → ℝ) (a : S → I → Coef d) (t : T) :=
  ∑ x, f t x * ∏ s ∈ D, evalZ m (a s (p s t x)) (σ t).succ

omit [Fintype T] in
set_option maxHeartbeats 4000000 in
lemma add_form {s : S} {D : Finset S} (hs : s ∉ D) (σ : T → Fin d)
    (p : S → T → X → I) (f : T → X → ℝ) (a : S → I → Coef d) (b : I → Coef d) (t : T) :
    form m (insert s D) σ p f (Function.update a s b) t =
    ∑ i, form m D (fun u => σ u.1) (fun r u => p r u.1) (splitRow (p s) f) a (t,i) *
      evalZ m (b i) (σ t).succ := by
  simp only [form,Finset.prod_insert hs,Function.update_self,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=I))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∏ r ∈ D, evalZ m (Function.update a s b r (p r t x)) (σ t).succ =
      ∏ r ∈ D, evalZ m (a r (p r t x)) (σ t).succ := by
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Function.update_of_ne (show r ≠ s by rintro rfl;contradiction)]
  rw [e]
  simp [splitRow,ite_mul]
  ring

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]
variable {S : Type} [Fintype X] [Fintype I]

set_option maxHeartbeats 4000000 in
theorem Errors.maps (h : Errors d l m B δ) (u : S → I → ℝ) (D : Finset S)
    (σ : T → Fin d) (p : S → T → X → I) (f : T → X → ℝ) (hf : Separates D p f) :
    ∃ a : S → I → Coef d, (∀ s i, Good m l B δ (u s i) (a s i)) ∧
      ∑ t, (form m D σ p f a t)^2 ≤
        (exp (δ*l)^2)^D.card * ∑ t, ∑ x, (f t x)^2 := by
  induction D using Finset.induction_on generalizing T with
  | empty =>
    choose a ha using fun s i => h.entry (u s i)
    refine ⟨a,ha,?_⟩
    simp [form,hf.empty]
  | @insert s D hs ih =>
    obtain ⟨a,ha,e⟩ := ih (fun t : T × I => σ t.1) _ _ hf.split
    let g := form m D (fun v : T × I => σ v.1) (fun r v => p r v.1)
      (splitRow (p s) f) a
    obtain ⟨b,hb,q⟩ := h.family (u s) σ (fun t i => g (t,i)) Finset.univ
    refine ⟨Function.update a s b,fun r i => ?_,?_⟩
    · by_cases hr : r = s
      · rw [hr,Function.update_self]; exact hb _
      rw [Function.update_of_ne hr]; exact ha _ _
    simp only [add_form hs, Finset.card_insert_of_notMem hs,pow_succ' _ D.card,mul_assoc]
    refine q.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [splits_energy,Fintype.sum_prod_type] at e
    exact e

end Ledger.Lift

end
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y Z J K : Type}

 
structure Board (S X : Type) where
  rel : S → X → X → Prop
  laws : ∀ s, Equivalence (rel s)
  detect : ∀ {x y}, (∀ s, rel s x y) → x = y
  choose : X → ∀ u : S → X, ∃ x, ∀ s, rel s x (u s)
  bounded : ∃ D : Finset S, ∀ s, s ∉ D → ∀ x y, rel s x y

namespace Board
variable (B : Board S X) (C : Board S Y)

set_option maxHeartbeats 4000000 in
theorem ext {B C : Board S X} (h : ∀ s x y, B.rel s x y ↔ C.rel s x y) : B = C := by
  have eq : B.rel = C.rel := by funext s x y; exact propext (h s x y)
  cases B; cases C; congr

@[simp] theorem refl (s : S) (x : X) : B.rel s x x := (B.laws s).refl _
set_option maxHeartbeats 4000000 in
theorem symm {s : S} {x y : X} : B.rel s x y → B.rel s y x := (B.laws s).symm
set_option maxHeartbeats 4000000 in
theorem trans {s : S} {x y z : X} : B.rel s x y → B.rel s y z → B.rel s x z :=
  (B.laws s).trans

def supp := {s | ∃ x y, ¬B.rel s x y}

set_option maxHeartbeats 4000000 in
theorem finite_supp : B.supp.Finite := by
  obtain ⟨D,hD⟩ := B.bounded
  exact D.finite_toSet.subset fun s ⟨x,y,h⟩ => Classical.byContradiction fun hs => h (hD s hs x y)

set_option maxHeartbeats 4000000 in
theorem outside {s : S} (hs : s ∉ B.supp) (x y : X) : B.rel s x y :=
  Classical.byContradiction fun h => hs ⟨x,y,h⟩

def Local (f : X → Y) := ∀ s, ∀ ⦃x y⦄, B.rel s x y → C.rel s (f x) (f y)
def At (s : S) (u : X → Y) := ∀ x y, B.rel s x y → u x = u y

def atom (s : S) (X : Type) : Board S X where
  rel t x y := t = s → x = y
  laws _ := ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h k e => (h e).trans (k e)⟩
  detect h := h s rfl
  choose _ u := ⟨u s,by rintro t rfl; rfl⟩
  bounded := ⟨{s},by intro t ht _ _ h; exact (ht (Finset.mem_singleton.mpr h)).elim⟩

def prod : Board S (X × Y) where
  rel s x y := B.rel s x.1 y.1 ∧ C.rel s x.2 y.2
  laws s := ⟨fun _ => ⟨B.refl s _,C.refl s _⟩,fun h => ⟨B.symm h.1,C.symm h.2⟩,
    fun h k => ⟨B.trans h.1 k.1,C.trans h.2 k.2⟩⟩
  detect h := Prod.ext (B.detect fun s => (h s).left) (C.detect fun s => (h s).right)
  choose x u := by
    obtain ⟨a,ha⟩ := B.choose x.1 (Prod.fst ∘ u)
    obtain ⟨b,hb⟩ := C.choose x.2 (Prod.snd ∘ u)
    exact ⟨(a,b),fun s => ⟨ha s,hb s⟩⟩
  bounded := by
    obtain ⟨D,hD⟩ := B.bounded
    obtain ⟨E,hE⟩ := C.bounded
    exact ⟨D ∪ E,fun s h x y =>
      ⟨hD s (mt (Finset.mem_union_left E) h) _ _,hE s (mt (Finset.mem_union_right D) h) _ _⟩⟩

def many (J : Type) [Finite J] (B : J → Board S X) : Board S (J → X) where
  rel s x y := ∀ i, (B i).rel s (x i) (y i)
  laws s := ⟨fun _ i => (B i).refl s _,fun h i => (B i).symm (h i),
    fun h k i => (B i).trans (h i) (k i)⟩
  detect h := funext fun i => (B i).detect fun s => h s i
  choose x u := by
    choose a ha using fun i => (B i).choose (x i) (fun s => u s i)
    exact ⟨a,fun s i => ha i s⟩
  bounded := by
    let _ := Fintype.ofFinite J
    choose D hD using fun i => (B i).bounded
    exact ⟨Finset.univ.biUnion D,fun s hs x y i =>
      hD i s (fun h => hs (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)) _ _⟩

abbrev pow (n : ℕ) := many (Fin n) fun _ => B
abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)
abbrev shared [Finite J] (u : J → S) (X : Type) := many J fun i => atom (u i) X

def map (f : S → R) : Board R X where
  rel t x y := ∀ s, f s = t → B.rel s x y
  laws _ := ⟨fun x s _ => B.refl s x,fun h s e => B.symm (h s e),
    fun h k s e => B.trans (h s e) (k s e)⟩
  detect h := B.detect fun s => h (f s) s rfl
  choose x u := by
    obtain ⟨a,ha⟩ := B.choose x (u ∘ f)
    exact ⟨a,by rintro t s rfl; exact ha s⟩
  bounded := by
    obtain ⟨D,hD⟩ := B.bounded
    exact ⟨D.image f,fun _ ht x y s h => hD s (fun hs =>
      ht (Finset.mem_image.mpr ⟨s,hs,h⟩)) x y⟩

@[simp] lemma rel_atom (s t : S) (x y : X) : (atom s X).rel t x y ↔ (t = s → x = y) :=
  Iff.rfl
@[simp] lemma rel_prod (s : S) (x y : X × Y) : (B.prod C).rel s x y ↔
    B.rel s x.1 y.1 ∧ C.rel s x.2 y.2 := Iff.rfl
@[simp] lemma rel_many [Finite J] (D : J → Board S X) (s : S) (x y : J → X) :
    (many J D).rel s x y ↔ ∀ i, (D i).rel s (x i) (y i) := Iff.rfl
@[simp] lemma rel_map (f : S → R) (t : R) (x y : X) :
    (B.map f).rel t x y ↔ ∀ s, f s = t → B.rel s x y := Iff.rfl

set_option maxHeartbeats 4000000 in
lemma supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  exact (not_imp.mp h).1

set_option maxHeartbeats 4000000 in
lemma supp_prod : (B.prod C).supp ⊆ B.supp ∪ C.supp := by
  rintro s ⟨x,y,h⟩
  by_contra hs
  exact h ⟨B.outside (fun i => hs (.inl i)) _ _,C.outside (fun i => hs (.inr i)) _ _⟩

set_option maxHeartbeats 4000000 in
lemma supp_pow (n : ℕ) : (B.pow n).supp ⊆ B.supp := by
  rintro s ⟨f,g,h⟩
  exact Classical.byContradiction fun hs => h fun i => B.outside hs _ _

end Board
def tmul [Mul K] (u : X → K) (v : Y → K) (x : X × Y) := u x.1 * v x.2
def tpow [CommMonoid K] (u : X → K) (n : ℕ) (x : Fin n → X) := ∏ i, u (x i)

@[simp] lemma tmul_apply [Mul K] (u : X → K) (v : Y → K) (x : X × Y) :
    tmul u v x = u x.1 * v x.2 := rfl
@[simp] lemma tpow_apply [CommMonoid K] (u : X → K) (n : ℕ) (x : Fin n → X) :
    tpow u n x = ∏ i, u (x i) := rfl

def wire (X K : Type) [Zero K] [One K] (x : X × X) : K := if x.1 = x.2 then 1 else 0
def shared (J X K : Type) [Zero K] [One K] (x : J → X) : K :=
  if ∀ i j, x i = x j then 1 else 0

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X Y I : Type} {f : X → ℤ} {g : Y → ℤ} {a b : ℝ}

def weight (f : X → ℤ) : ℝ := ∑ᶠ x, (f x : ℝ)^2
def Arch (f : X → ℤ) (r : ℝ) := weight f ≤ exp (2*r)

set_option maxHeartbeats 4000000 in
lemma weight_eq [Fintype X] (f : X → ℤ) :
    weight f = ∑ x, (f x : ℝ)^2 := finsum_eq_sum_of_fintype _

set_option maxHeartbeats 4000000 in
lemma weight_nn (f : X → ℤ) : 0 ≤ weight f := finsum_nonneg (fun _ => sq_nonneg _)

set_option maxHeartbeats 4000000 in
lemma Arch.mono (h : Arch f a) (he : a ≤ b) : Arch f b :=
  le_trans h (Real.exp_le_exp.mpr (by linarith))

set_option maxHeartbeats 4000000 in
lemma Arch.exists_rate (f : X → ℤ) : ∃ r : ℝ, 0 ≤ r ∧ Arch f r := by
  refine ⟨weight f,weight_nn _,?_⟩
  exact le_trans (by linarith [weight_nn f] : weight f ≤ 2*weight f + 1)
    (Real.add_one_le_exp _)

set_option maxHeartbeats 4000000 in
lemma weight_tmul [Finite X] [Finite Y] (f : X → ℤ) (g : Y → ℤ) :
    weight (tmul f g) = weight f * weight g := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  simp only [weight_eq,Fintype.sum_prod_type,tmul_apply,Int.cast_mul,mul_pow,Finset.sum_mul_sum]

set_option maxHeartbeats 4000000 in
lemma weight_tpow [Finite X] (f : X → ℤ) (n : ℕ) :
    weight (tpow f n) = weight f ^ n := by
  let _ := Fintype.ofFinite X
  have he : weight f ^ n = ∏ _ : Fin n, ∑ x, (f x:ℝ)^2 := by simp [weight_eq]
  rw [he,weight_eq]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => X) (fun _ x => (f x:ℝ)^2)]
  simp only [tpow_apply,Int.cast_prod,Finset.prod_pow]

set_option maxHeartbeats 4000000 in
lemma Arch.tmul [Finite X] [Finite Y] (h : Arch f a) (k : Arch g b) :
    Arch (tmul f g) (a+b) := by
  rw [Arch,weight_tmul,mul_add,Real.exp_add]
  exact mul_le_mul h k (weight_nn _) (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
lemma Arch.tpow [Finite X] (h : Arch f a) (n : ℕ) : Arch (tpow f n) (n*a) := by
  rw [Arch,weight_tpow,mul_left_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (weight_nn _) h _

set_option maxHeartbeats 4000000 in
lemma weight_neg (f : X → ℤ) : weight (-f) = weight f := by
  simp [weight]

set_option maxHeartbeats 4000000 in
lemma weight_scale (f : X → ℤ) (c : ℤ) : weight (c • f) = (c:ℝ)^2 * weight f := by
  simp only [weight,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_pow,mul_finsum]

set_option maxHeartbeats 4000000 in
lemma Arch.neg (h : Arch f a) : Arch (-f) a := by rw [Arch,weight_neg]; exact h

set_option maxHeartbeats 4000000 in
lemma Arch.zero (a : ℝ) : Arch (0 : X → ℤ) a := by
  simp [Arch,weight,(Real.exp_pos _).le]

set_option maxHeartbeats 4000000 in
lemma Arch.sum [Finite X] {J : Finset I} {v : I → X → ℤ}
    (h : ∀ i ∈ J, Arch (v i) a) (hj : (J.card:ℝ) ≤ exp b) :
    Arch (∑ i ∈ J, v i) (a+b) := by
  let _ := Fintype.ofFinite X
  have he (x : X) : ((∑ i ∈ J, v i) x : ℝ)^2 ≤
      J.card * ∑ i ∈ J, (v i x:ℝ)^2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_apply,
      Int.cast_sum] using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun i => (v i x:ℝ))
  rw [Arch,weight_eq]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) fun x _ => he x)
  rw [← Finset.mul_sum,Finset.sum_comm,mul_add,Real.exp_add,two_mul b,Real.exp_add,← sq]
  have hJ := Finset.sum_le_card_nsmul J (fun i => ∑ x, (v i x : ℝ)^2) (exp (2*a))
    (by intro i hi; rw [← weight_eq]; exact h i hi)
  rw [nsmul_eq_mul] at hJ
  exact (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _)).trans
    (by
      rw [← mul_assoc,← sq,mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
        (Real.exp_pos _).le)

end
end Ledger
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]
variable {S : Type} [Fintype X] [Fintype I]

def normed (f : T → X → ℤ) (r : T → ℝ) (t : T) (x : X) := (f t x:ℝ) / exp (r t)

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma energy {f : T → X → ℤ} {r : T → ℝ} (h : ∀ t, Arch (f t) (r t)) :
    ∑ t, ∑ x, (normed f r t x)^2 ≤ (Fintype.card T:ℝ) := by
  have k (t : T) : ∑ x, (normed f r t x)^2 ≤ 1 := by
    simp only [normed,div_pow,← Finset.sum_div,← weight_eq]
    rw [div_le_iff₀ (by positivity),one_mul,← Real.exp_nat_mul]
    norm_num
    exact h t
  exact (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => k t).trans (by simp)

omit [Fintype T] [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma rescale {f : X → ℤ} {g : X → ℝ} {r a : ℝ}
    (h : |∑ x, ((f x:ℝ) / exp r) * g x| ≤ a) :
    |∑ x, (f x:ℝ) * g x| ≤ a * exp r := by
  simp only [div_mul_eq_mul_div,← Finset.sum_div,abs_div,abs_of_pos (Real.exp_pos _)] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

set_option maxHeartbeats 4000000 in
lemma Errors.rows (h : Errors d l m B δ) (u : S → I → ℝ) (D : Finset S)
    (σ : T → Fin d) (p : S → T → X → I) (f : T → X → ℤ) (r : T → ℝ)
    (hf : ∀ t, Arch (f t) (r t)) (hs : Separates D p (normed f r)) :
    ∃ a : S → I → Coef d, (∀ s i, Good m l B δ (u s i) (a s i)) ∧
      ∀ t, |∑ x, (f t x:ℝ) * ∏ s ∈ D, evalZ m (a s (p s t x)) (σ t).succ| ≤
        exp (δ*l)^D.card * (Fintype.card T:ℝ) * exp (r t) := by
  obtain ⟨a,ha,e⟩ := h.maps u D σ p _ hs
  refine ⟨a,ha,fun t => rescale ?_⟩
  have c : (1:ℝ) ≤ Fintype.card T := by
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr ⟨t⟩)
  have q : (Fintype.card T:ℝ) ≤ (Fintype.card T:ℝ)^2 := by nlinarith
  rw [← abs_of_nonneg (by positivity : 0 ≤ exp (δ*l)^D.card * (Fintype.card T:ℝ)),← sq_le_sq]
  rw [mul_pow,← pow_mul,mul_comm D.card,pow_mul]
  exact (Finset.single_le_sum (f:=fun t => form m D σ p (normed f r) a t ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ t)).trans
      (e.trans (mul_le_mul_of_nonneg_left ((energy hf).trans q) (by positivity)))

end Ledger.Lift

end
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z K K' J : Type} (B : Board S X) (C : Board S Y)

def replace (s : S) (x y : X) :=
  (B.choose x (fun t => if t = s then y else x)).choose

set_option maxHeartbeats 4000000 in
lemma part (s : S) (x y : X) : B.rel s (B.replace s x y) y := by
  have h := (B.choose x (fun t => if t = s then y else x)).choose_spec s
  simpa [replace] using h

set_option maxHeartbeats 4000000 in
lemma rest {s t : S} (h : t ≠ s) (x y : X) : B.rel t (B.replace s x y) x := by
  have hx := (B.choose x (fun b => if b = s then y else x)).choose_spec t
  simpa [replace,h] using hx

set_option maxHeartbeats 4000000 in
lemma reverse (s : S) (x y : X) : B.replace s (B.replace s x y) (B.replace s y x) = x := by
  apply B.detect
  intro t
  by_cases ht : t = s
  · subst t
    exact B.trans (B.part ..) (B.part ..)
  exact B.trans (B.rest ht ..) (B.rest ht ..)

def swap (s : S) : X × X ≃ X × X where
  toFun z := (B.replace s z.1 z.2,B.replace s z.2 z.1)
  invFun z := (B.replace s z.1 z.2,B.replace s z.2 z.1)
  left_inv _ := Prod.ext (B.reverse ..) (B.reverse ..)
  right_inv _ := Prod.ext (B.reverse ..) (B.reverse ..)

set_option maxHeartbeats 4000000 in
lemma replace_prod (s : S) (x y : X × Y) : (B.prod C).replace s x y =
    (B.replace s x.1 y.1,C.replace s x.2 y.2) := by
  apply (B.prod C).detect
  intro t
  by_cases ht : t = s
  · subst t
    exact (B.prod C).trans ((B.prod C).part ..) ((B.prod C).symm ⟨B.part ..,C.part ..⟩)
  exact (B.prod C).trans ((B.prod C).rest ht ..)
    ((B.prod C).symm ⟨B.rest ht ..,C.rest ht ..⟩)

def Pure [Mul K] (f : X → K) :=
  ∀ s x y, f x * f y = f (B.replace s x y) * f (B.replace s y x)

set_option maxHeartbeats 4000000 in
lemma pure_const [Mul K] (c : K) : B.Pure (fun _ => c) := fun _ _ _ => rfl

variable {B C}

set_option maxHeartbeats 4000000 in
lemma Local.rep {f : X → Y} (hf : B.Local C f) (s : S) (x y : X) :
    f (B.replace s x y) = C.replace s (f x) (f y) := by
  apply C.detect
  intro t
  by_cases h : t = s
  · subst t
    exact C.trans (hf _ (B.part ..)) (C.symm (C.part ..))
  exact C.trans (hf _ (B.rest h ..)) (C.symm (C.rest h ..))

set_option maxHeartbeats 4000000 in
lemma Pure.pull [Mul K] {f : X → K} (h : B.Pure f) {u : Y → X} (hu : C.Local B u) :
    C.Pure (fun y => f (u y)) := by
  intro s x y
  simpa only [hu.rep] using h s (u x) (u y)

set_option maxHeartbeats 4000000 in
lemma At.pure [CommMonoid K] {s : S} {f : X → K} (h : B.At s f) : B.Pure f := by
  intro t x y
  by_cases e : s = t
  · subst t
    rw [h _ _ (B.part s x y),h _ _ (B.part s y x),mul_comm]
  rw [h _ _ (B.rest e x y),h _ _ (B.rest e y x)]

set_option maxHeartbeats 4000000 in
lemma Pure.mul [CommMonoid K] {f g : X → K} (h : B.Pure f) (hg : B.Pure g) :
    B.Pure (fun x => f x * g x) := by
  intro s x y
  rw [mul_mul_mul_comm,h s x y,hg s x y,mul_mul_mul_comm]

set_option maxHeartbeats 4000000 in
lemma Pure.prod [CommMonoid K] {D : Finset J} {f : J → X → K}
    (h : ∀ i ∈ D, B.Pure (f i)) : B.Pure (fun x => ∏ i ∈ D, f i x) := by
  intro s x y
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => h i hi s x y

set_option maxHeartbeats 4000000 in
lemma Pure.map [CommMonoid K] [CommMonoid K'] {f : X → K} (h : B.Pure f)
    {F : Type*} [FunLike F K K'] [MonoidHomClass F K K'] (g : F) :
    B.Pure (g ∘ f) := by
  intro s x y
  simp only [Function.comp_apply,← map_mul,h s x y]

set_option maxHeartbeats 4000000 in
lemma Pure.one [CommMonoidWithZero K] [DecidableEq X] {x : X} (B : Board S X) :
    B.Pure (fun a => if a = x then (1 : K) else 0) := by
  intro s y z
  have hx : y = x ∧ z = x ↔ B.replace s y z = x ∧ B.replace s z y = x := by
    have hh : B.replace s x x = x := by
      apply B.detect
      intro t
      by_cases e : t = s
      · subst t; exact B.part .. 
      exact B.rest e ..
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨hh,hh⟩
    rintro ⟨hy,hz⟩
    have a := B.reverse s y z
    have b := B.reverse s z y
    rw [hy,hz,hh] at a b
    exact ⟨a.symm,b.symm⟩
  simp only [ite_mul,one_mul,zero_mul,← ite_and,hx]

set_option maxHeartbeats 4000000 in
lemma Pure.contract [CommSemiring K] [Fintype Y] {f : X × Y → K}
    (h : (B.prod C).Pure f) : B.Pure (fun x => ∑ y, f (x,y)) := by
  intro s x y
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (C.swap s) _ _ fun z => ?_
  simpa only [swap, Equiv.coe_fn_mk, replace_prod] using h s (x,z.1) (y,z.2)

end
end Ledger.Board
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X K : Type} {B : Board S X} {u : X → K}

set_option maxHeartbeats 4000000 in
lemma replace_eq {x y : X} {s : S} (h : B.rel s x y) : B.replace s x y = x := by
  apply B.detect
  intro t
  by_cases e : t = s
  · subst t; exact B.trans (B.part ..) (B.symm h)
  exact B.rest e ..

set_option maxHeartbeats 4000000 in
lemma get_eq (B : Board S X) (s : S) (z : X) :
    B.At s (fun x => B.replace s z x) := by
  intro x y h
  apply B.detect
  intro t
  by_cases e : t = s
  · subst t
    exact B.trans (B.part ..) (B.trans h (B.symm (B.part ..)))
  exact B.trans (B.rest e ..) (B.symm (B.rest e ..))

set_option maxHeartbeats 4000000 in
lemma Pure.pieces [Field K] (h : B.Pure u) {z : X} (hz : u z ≠ 0)
    (D : Finset S) (x : X) (hd : ∀ t, t ∉ D → B.rel t x z) :
    u x = u z * ∏ s ∈ D, (u (B.replace s z x) / u z) := by
  induction D using Finset.induction_on generalizing x with
  | empty =>
    have e := B.detect (x:=x) (y:=z) (fun s => hd s (Finset.notMem_empty _))
    simp [e]
  | @insert s D hs ih =>
    have hD (t : S) (ht : t ∉ D) : B.rel t (B.replace s x z) z := by
      by_cases he : t = s
      · subst t; exact B.part ..
      exact B.trans (B.rest he ..) (hd t (by simp [he,ht]))
    have hx := ih (B.replace s x z) hD
    have eq : (∏ t ∈ D, (u (B.replace t z (B.replace s x z)) / u z)) =
        ∏ t ∈ D, (u (B.replace t z x) / u z) :=
      Finset.prod_congr rfl fun t ht =>
        congrArg (fun a => u a / u z) (B.get_eq t z _ _ (B.rest (fun e : t = s => hs (e ▸ ht)) x z))
    rw [eq] at hx
    rw [Finset.prod_insert hs,mul_left_comm,← hx,div_mul_eq_mul_div,eq_div_iff hz]
    exact (h s x z).trans (mul_comm ..)

set_option maxHeartbeats 4000000 in
theorem Pure.factors [Field K] (h : B.Pure u) :
    ∃ (D : Finset S) (c : K) (v : S → X → K),
      (∀ s, B.At s (v s)) ∧ ∀ x, u x = c * ∏ s ∈ D, v s x := by
  by_cases hu : u = 0
  · exact ⟨∅,0,fun _ _ => 1,fun _ _ _ _ => rfl,fun _ => by simp [hu]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hu
  obtain ⟨D,hD⟩ := B.bounded
  refine ⟨D,u z,fun s x => u (B.replace s z x) / u z,?_,fun x =>
    h.pieces hz D x (fun t ht => hD t ht _ _)⟩
  intro s x y he
  exact congrArg (fun a => u a / u z) (B.get_eq s z _ _ he)

set_option maxHeartbeats 4000000 in
theorem Pure.lift {p : ℕ} [Fact p.Prime] {w : X → ZMod p} (h : B.Pure w) :
    ∃ t : X → ℤ, B.Pure t ∧ Int.cast ∘ t = w := by
  obtain ⟨D,c,v,hv,he⟩ := h.factors
  refine ⟨fun x => (c.val:ℤ) * ∏ s ∈ D, ((v s x).val:ℤ),?_,?_⟩
  · refine (B.pure_const _).mul <| Pure.prod (f:=fun s x => ((v s x).val:ℤ)) ?_
    intro s _
    exact At.pure (s:=s) (fun x y eq => by rw [hv s _ _ eq])
  funext x
  simpa only [Function.comp_apply,Int.cast_mul,Int.cast_prod,Int.cast_natCast,
    ZMod.natCast_zmod_val] using (he x).symm

end
end Ledger.Board
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {S X Y J : Type} {P : Board S X} {Q : Board S Y} {D : Finset S}
    {m l : ℕ} {B δ : ℝ}

def Covers (P : Board S X) (D : Finset S) : Prop :=
  ∀ s, s ∉ D → ∀ x y, P.rel s x y

set_option maxHeartbeats 4000000 in
lemma Covers.pow (h : Covers P D) (n : ℕ) : Covers (P.pow n) D :=
  fun s hs x y i => h s hs (x i) (y i)

def realMap (a : S → X → Coef d) (m : ℕ) (D : Finset S) (i : Fin (d+1)) (x : X) : ℝ :=
  ∏ s ∈ D, evalZ m (a s x) i

variable [Fintype X] [Fintype Y] [Fintype J]

set_option maxHeartbeats 4000000 in
lemma Errors.localMap (h : Errors d l m B δ) (p : Covers P D) (z : X × Y)
    {u : S → X × Y → ℝ} (v : ∀ s, (P.prod Q).At s (u s))
    (f : J → X → ℤ) (r : J → ℝ) (hf : ∀ j, Arch (f j) (r j)) :
    ∃ a : S → X × Y → Coef d, (∀ s, (P.prod Q).At s (a s)) ∧
      (∀ s i, Good m l B δ (u s i) (a s i)) ∧
      ∀ (i : Fin d) j y,
        |∑ x, (f j x:ℝ) * realMap a m D i.succ (x,y)| ≤
          exp (δ*l)^D.card * ((d:ℝ) * (Fintype.card J * (Fintype.card Y:ℝ))) * exp (r j) := by
  let T := Fin d × J × Y
  let k (s : S) (w : X × Y) := (P.prod Q).replace s z w
  let q (s : S) (t : T) (x : X) := k s (x,t.2.2)
  have kt (s : S) (w) : (P.prod Q).rel s (k s w) w := (P.prod Q).part ..
  obtain ⟨a,ha,e⟩ := h.rows u D (fun t : T => t.1) q (fun t => f t.2.1)
    (fun t => r t.2.1) (fun t => hf _) (by
      intro t x y _ _ g
      apply P.detect
      intro s
      by_cases hs : s ∈ D
      · have a := kt s (x,t.2.2)
        rw [show k s (x,t.2.2) = k s (y,t.2.2) from g s hs] at a
        exact P.trans (P.symm a.1) (kt s (y,t.2.2)).1
      exact p s hs _ _)
  refine ⟨fun s w => a s (k s w),fun s x y g => congrArg (a s) ((P.prod Q).get_eq s z _ _ g),
    fun s w => ?_,fun i j y => ?_⟩
  · rw [← v s _ _ (kt s w)]
    exact ha _ _
  simpa only [q,realMap,T,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using e (i,j,y)

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {S X Y J : Type} {P : Board S X} {Q : Board S Y} {D : Finset S}
    {m l : ℕ} {B δ : ℝ}

set_option maxHeartbeats 4000000 in
lemma add_slack {x y r : ℝ} (a : |x| ≤ exp r) (b : |y| ≤ exp r) : |x+y| ≤ exp (r+1) := by
  rw [Real.exp_add]
  refine (abs_add_le ..).trans ((add_le_add a b).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le]

set_option maxHeartbeats 4000000 in
lemma bound_prod {u : S → ℝ} {A : ℝ} (h : ∀ s ∈ D, |u s| ≤ exp A) :
    |∏ s ∈ D, u s| ≤ exp (D.card*A) := by
  rw [Finset.abs_prod,Real.exp_nat_mul,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h

set_option maxHeartbeats 4000000 in
lemma prod_error {u v : S → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (hu : ∀ s ∈ D, |u s| ≤ exp r) (hv : ∀ s ∈ D, |v s| ≤ exp r)
    (he : ∀ s ∈ D, |u s - v s| ≤ exp t) :
    |(∏ s ∈ D, u s) - ∏ s ∈ D, v s| ≤ exp (D.card*(r+1)+t) := by
  induction D using Finset.induction_on with
  | empty => simp [Real.exp_nonneg]
  | @insert a K hk ih =>
    have f := Finset.subset_insert a K
    have g := Finset.mem_insert_self a K
    have q := ih (fun _ h => hu _ (f h)) (fun _ h => hv _ (f h)) (fun _ h => he _ (f h))
    rw [Finset.prod_insert hk,Finset.prod_insert hk,Finset.card_insert_of_notMem hk,Nat.cast_add,
      Nat.cast_one,show ((K.card:ℝ)+1)*(r+1)+t = (r + (K.card*(r+1)+t))+1 by ring]
    rw [show u a * (∏ s ∈ K, u s) - v a * (∏ s ∈ K, v s) =
      u a * ((∏ s ∈ K, u s) - ∏ s ∈ K, v s) + (u a - v a) * ∏ s ∈ K, v s by ring]
    apply add_slack
    · rw [abs_mul,Real.exp_add]
      exact mul_le_mul (hu _ g) q (abs_nonneg _) (Real.exp_pos _).le
    rw [abs_mul]
    refine (mul_le_mul (he _ g) (bound_prod (D:=K) (u:=v) fun s h => hv _ (f h))
      (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α:=ℝ) K.card]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {S X Y J : Type} {P : Board S X} {Q : Board S Y} {D : Finset S}
    {m l : ℕ} {B δ : ℝ}

def intMap (v : S → X → ℤ) (D : Finset S) (x : X) : ℤ := ∏ s ∈ D, v s x

def rate (D : Finset S) (A : ℝ) := D.card*(A+2)

set_option maxHeartbeats 4000000 in
lemma map_bound {v : S → X → ℤ} {A : ℝ} (hu : ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp (A*l))
    (x : X) : |(intMap v D x:ℝ)| ≤ exp (rate D A * l) := by
  rw [intMap,Int.cast_prod]
  refine (bound_prod (D:=D) (u:=fun s => (v s x:ℝ)) (fun s hs => hu s hs x)).trans
    (Real.exp_le_exp.mpr ?_)
  unfold rate
  linarith only [show 0 ≤ (D.card:ℝ)*l by positivity]

set_option maxHeartbeats 4000000 in
lemma map_close {v : S → X → ℤ} {a : S → X → Coef d} {A : ℝ}
    (h : ∀ s x, Good m l B δ (v s x) (a s x))
    (hu : ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp (A*l))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 < l) (x : X) :
    |(intMap v D x:ℝ) - realMap a m D 0 x| ≤ exp (rate D A * l - B*l) ∧
    |realMap a m D 0 x| ≤ exp (rate D A * l) := by
  let f (s : S) := evalZ m (a s x) 0
  have c (s) (hs : s ∈ D) : |f s| ≤ exp (A*l+1) := by
    rw [← sub_add_cancel (f s) (v s x:ℝ)]
    exact add_slack ((h _ _).1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith : -B ≤ A) (Nat.cast_nonneg _)))) (hu _ hs x)
  have w : 0 ≤ (D.card:ℝ) := by positivity
  have z := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ l by exact_mod_cast hl) w
  constructor
  · rw [intMap,Int.cast_prod]
    refine (prod_error (u:=fun s => (v s x:ℝ)) (by positivity : 0 ≤ A*l+1)
      (fun s hs => (hu s hs x).trans (Real.exp_le_exp.mpr (by linarith))) c
      (t:=-B*l) (fun s _ => ?_)).trans (Real.exp_le_exp.mpr ?_)
    · rw [abs_sub_comm]; exact (h s x).1
    unfold rate
    linarith
  refine (bound_prod c).trans (Real.exp_le_exp.mpr ?_)
  unfold rate
  linarith

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {S X Y J : Type} {P : Board S X} {Q : Board S Y} {D : Finset S}
    {m l : ℕ} {B δ : ℝ}

variable [Fintype X]

def act (f : X → ℤ) (u : X × Y → ℝ) (y : Y) := ∑ x, (f x:ℝ) * u (x,y)

set_option maxHeartbeats 4000000 in
lemma act_sub (f : X → ℤ) (u v : X × Y → ℝ) (y : Y) :
    act f (u-v) y = act f u y - act f v y := by
  simp only [act,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

set_option maxHeartbeats 4000000 in
lemma arch_entry {f : X → ℤ} {r : ℝ} (h : Arch f r) (x : X) : |(f x:ℝ)| ≤ exp r := by
  rw [← abs_of_pos (Real.exp_pos r),← sq_le_sq]
  have e : (f x:ℝ)^2 ≤ weight f := by
    rw [weight_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (f i:ℝ)) (Finset.mem_univ x)
  refine e.trans (h.trans ?_)
  rw [two_mul,Real.exp_add,sq]

set_option maxHeartbeats 4000000 in
lemma act_bound {f : X → ℤ} {u : X × Y → ℝ} {r c t : ℝ} (h : Arch f r)
    (hc : (Fintype.card X:ℝ) ≤ exp c) (hv : ∀ z, |u z| ≤ exp t) (y : Y) :
    |act f u y| ≤ exp (c+r+t) := by
  rw [Real.exp_add,Real.exp_add,mul_assoc]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => exp r * exp t) fun x _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (arch_entry h x) (hv _) (abs_nonneg _) (Real.exp_pos _).le
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

set_option maxHeartbeats 4000000 in
lemma act_signed {f : X → ℤ} {u v : X × Y → ℝ} {r c t : ℝ} (h : Arch f r)
    (hc : (Fintype.card X:ℝ) ≤ exp c) (hv : ∀ z, |u z - v z| ≤ exp t) (y : Y) :
    |act f u y - act f v y| ≤ exp (c+r+t) := by
  rw [← act_sub]
  exact act_bound h hc hv y

end Ledger.Lift

end
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z I K F : Type} {B : Board S X} {C : Board S Y} {D : Board S Z}
variable [CommSemiring K]

def Res (B : Board S X) (T : X → K) (C : Board S Y) (U : Y → K) :=
  ∃ f : X × Y → K, (B.prod C).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)

set_option maxHeartbeats 4000000 in
lemma res_iff [Fintype X] (B : Board S X) (C : Board S Y) (T : X → K) (U : Y → K) :
    B.Res T C U ↔ ∃ f : X × Y → K, (B.prod C).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res,finsum_eq_sum_of_fintype]

set_option maxHeartbeats 4000000 in
lemma pure_eq [DecidableEq Y] {a b : X → Y} (ha : B.Local C a) (hb : B.Local C b) :
    B.Pure (fun x => if a x = b x then (1 : K) else 0) := by
  have step (s : S) (x y : X) (hx : a x = b x) (hy : a y = b y) :
      a (B.replace s x y) = b (B.replace s x y) := by rw [ha.rep,hb.rep,hx,hy]
  intro s x y
  have he : a x = b x ∧ a y = b y ↔ a (B.replace s x y) = b (B.replace s x y) ∧
      a (B.replace s y x) = b (B.replace s y x) := by
    constructor
    · exact fun h => ⟨step s _ _ h.1 h.2, step s _ _ h.2 h.1⟩
    rintro ⟨h,k⟩
    simpa only [B.reverse] using And.intro (step s _ _ h k) (step s _ _ k h)
  simp only [ite_mul,one_mul,zero_mul,← ite_and,he]

set_option maxHeartbeats 4000000 in
lemma res_pull_contract [Finite X] [Fintype Z] (t : X → K) {f : Y × Z → X} {g : Y × Z → K}
    (hf : (C.prod D).Local B f) (hg : (C.prod D).Pure g) :
    B.Res t C (fun y => ∑ z, t (f (y,z)) * g (y,z)) := by
  let _ := Fintype.ofFinite X
  let a : (X × Y) × Z → Y × Z := fun w => (w.1.2,w.2)
  have ha : ((B.prod C).prod D).Local (C.prod D) a :=
    fun _ _ _ h => ⟨h.1.2,h.2⟩
  rw [res_iff]
  refine ⟨_,((pure_eq (K:=K) (B:=(B.prod C).prod D) (C:=B) (a:=fun w : (X × Y) × Z => w.1.1) (b:=f ∘ a)
    (fun _ _ _ h => h.1.1) (fun s _ _ h => hf s (ha s h))).mul (hg.pull ha)).contract,?_⟩
  intro y
  simp only [Finset.mul_sum,Function.comp_apply,a,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp

set_option maxHeartbeats 4000000 in
lemma res_pull_mul [Finite X] (t : X → K) {f : Y → X} {g : Y → K}
    (hf : C.Local B f) (hg : C.Pure g) :
    B.Res t C (fun y => t (f y) * g y) := by
  let _ := Fintype.ofFinite X
  rw [res_iff]
  refine ⟨_, (pure_eq (K:=K) (B:=B.prod C) (C:=B) (a:=Prod.fst) (b:=fun w => f w.2)
    (fun _ _ _ h => h.1) (fun s _ _ h => hf s h.2)).mul
      (hg.pull (u:=Prod.snd) fun _ _ _ h => h.2),?_⟩
  intro y
  simp [ite_mul,mul_ite]

set_option maxHeartbeats 4000000 in
lemma res_pull [Finite X] (t : X → K) {f : Y → X} (hf : C.Local B f) :
    B.Res t C (fun y => t (f y)) := by
  simpa using res_pull_mul t hf (C.pure_const (1:K))

set_option maxHeartbeats 4000000 in
lemma res_refl [Finite X] (B : Board S X) (t : X → K) : B.Res t B t :=
  res_pull t (f:=id) (fun _ _ _ h => h)

end
end Ledger.Board
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

 
structure Book (S : Type) where
  width : Finset S → ℝ
  positive (D : Finset S) : 0 ≤ width D
  val {X : Type} [Finite X] (B : Board S X) (x : X → ℤ) : WithBot ℝ
  dead {X : Type} [Finite X] (B : Board S X) (x : X → ℤ) : val B x = ⊥ ↔ x = 0
  live {X : Type} [Finite X] (B : Board S X) {x : X → ℤ} (h : x ≠ 0) : 0 ≤ val B x
  scale {X : Type} [Finite X] (B : Board S X) (x : X → ℤ)
    {c : ℤ} (hc : c ≠ 0) : val B (c • x) = val B x
  contract {X Y : Type} [Finite X] [Finite Y] {B : Board S X} {C : Board S Y}
    {x : X → ℤ} {y : Y → ℤ} (h : B.Res x C y) : val C y ≤ val B x
  pair {X Y : Type} [Finite X] [Finite Y] (B : Board S X) (C : Board S Y)
    (x : X → ℤ) (y : Y → ℤ) :
    val (B.prod C) (tmul x y) = val B x + val C y
  single {X : Type} [Finite X] [Subsingleton X] [Nonempty X] (B : Board S X) :
    val B 1 = 0
  total {X : Type} [Finite X] {B : Board S X} {D : Finset S} (hD : D.Nonempty)
    (hs : B.supp ⊆ D) {I : Type} (A : Finset I) (v : I → X → ℤ) {b : ℝ}
    (h : ∀ i ∈ A, val B (v i) ≤ ↑b) :
    val B (∑ i ∈ A, v i) ≤ ↑(b + width D * log A.card)

namespace Book
variable {S X Y I : Type} [Finite X] [Finite Y] (H : Book S)
variable {B : Board S X} {C : Board S Y} {x : X → ℤ} {y : Y → ℤ}
    {a b : ℝ} {D : Finset S}

@[simp] lemma zero (B : Board S X) : H.val B 0 = ⊥ := (H.dead ..).mpr rfl
@[simp] lemma neg (B : Board S X) (x : X → ℤ) : H.val B (-x) = H.val B x := by
  simpa using H.scale B x (show (-1:ℤ) ≠ 0 by decide)

set_option maxHeartbeats 4000000 in
lemma val_le_of_pull {f : Y → X} (hf : C.Local B f) (h : ∀ z, y z = x (f z)) :
    H.val C y ≤ H.val B x := by
  rw [show y = fun z => x (f z) from funext h]
  exact H.contract (Board.res_pull x hf)

set_option maxHeartbeats 4000000 in
lemma val_eq {e : Y ≃ X} (he : ∀ s u v, C.rel s u v ↔ B.rel s (e u) (e v))
    (hx : ∀ z, y z = x (e z)) : H.val C y = H.val B x := by
  refine le_antisymm (H.val_le_of_pull (f:=e) (fun s u v => (he s u v).mp) hx)
    (H.val_le_of_pull (f:=e.symm) ?_ ?_)
  · intro s u v h
    exact (he s _ _).mpr (by simpa)
  intro z
  simp [hx]

set_option maxHeartbeats 4000000 in
lemma product (ha : H.val B x ≤ ↑a) (hb : H.val C y ≤ ↑b) :
    H.val (B.prod C) (tmul x y) ≤ ↑(a+b) := by
  rw [H.pair,WithBot.coe_add]
  exact add_le_add ha hb

set_option maxHeartbeats 4000000 in
lemma sum (hD : D.Nonempty) (hs : B.supp ⊆ D) {A : Finset I} {v : I → X → ℤ}
    (hv : ∀ i ∈ A, H.val B (v i) ≤ ↑a) (hc : log A.card ≤ b) :
    H.val B (∑ i ∈ A, v i) ≤ ↑(a + H.width D * b) :=
  (H.total hD hs A v hv).trans (WithBot.coe_le_coe.mpr
    (add_le_add_right (mul_le_mul_of_nonneg_left hc (H.positive D)) _))

def toll (D : Finset S) : ℝ := H.width D * log 2

set_option maxHeartbeats 4000000 in
lemma toll_nn (D : Finset S) : 0 ≤ H.toll D :=
  mul_nonneg (H.positive D) (Real.log_nonneg (by norm_num))

set_option maxHeartbeats 4000000 in
lemma add {z : X → ℤ} (hD : D.Nonempty) (hs : B.supp ⊆ D) (hx : H.val B x ≤ ↑a)
    (hz : H.val B z ≤ ↑a) : H.val B (x+z) ≤ ↑(a + H.toll D) := by
  have h := H.total hD hs Finset.univ (fun i : Bool => if i then z else x)
    (b:=a) (by rintro (_|_) _; exact hx; exact hz)
  simpa [Fintype.sum_bool,toll,add_comm] using h

def real (B : Board S X) (x : X → ℤ) := (H.val B x).unbotD 0

set_option maxHeartbeats 4000000 in
lemma val_eq_real (B : Board S X) (hx : x ≠ 0) : H.val B x = ↑(H.real B x) := by
  unfold real
  have hh := (H.dead B x).not.mpr hx
  cases hv : H.val B x with
  | bot => exact (hh hv).elim
  | coe r => rfl

set_option maxHeartbeats 4000000 in
lemma real_nonneg (B : Board S X) (x : X → ℤ) : 0 ≤ H.real B x := by
  by_cases h : x = 0
  · simp [real,h]
  have ha := H.live B h
  rw [H.val_eq_real B h,← WithBot.coe_zero,WithBot.coe_le_coe] at ha
  exact ha

set_option maxHeartbeats 4000000 in
lemma val_le_real (B : Board S X) (x : X → ℤ) : H.val B x ≤ ↑(H.real B x) := by
  by_cases h : x = 0
  · simp [h]
  exact (H.val_eq_real B h).le

end Book

end
end Ledger
end
