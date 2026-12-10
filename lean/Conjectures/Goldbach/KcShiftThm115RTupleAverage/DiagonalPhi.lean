import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SmallEulerWeights
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Counting
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.DiagonalModuli
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanPair

open Finset Filter KcShiftP71.TypeI KcShiftP71

namespace KcShiftTuple

private theorem coefficient_bound {x U z : ℝ} (hx : 1 ≤ x) (hU : 1 ≤ U) (hUx : U ≤ x)
    {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12 U) {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ x)
    (hd : hS i ∣ n) : |κS z i * ωS i n| ≤ Real.log x := by
  have hμ (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
  have hR (d : ℕ) : |Rz z d| ≤ 1 := by rcases Rz_eq_zero_or_one z d with h | h <;> simp [h]
  have hL := Real.log_nonneg hx
  have hln := Real.log_le_log (by exact_mod_cast hn) hnx
  cases i with
  | inl d =>
    obtain ⟨hd1,_⟩ := mem_Icc.mp (inl_mem_disjSum.mp hi)
    have hdn : d ≤ n := Nat.le_of_dvd hn hd
    have hld := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd1)
    have hln' := Real.log_le_log (by exact_mod_cast hd1 : (0:ℝ)<d) (by exact_mod_cast hdn : (d:ℝ) ≤ n)
    simp only [κS,ωS,nuz,Sum.elim_inl,abs_mul,abs_of_nonneg (sub_nonneg.mpr hln')]
    have hμR := mul_le_mul (hμ d) (hR d) (abs_nonneg _) zero_le_one
    calc _ ≤ (1*1)*(Real.log n-Real.log d) := mul_le_mul_of_nonneg_right hμR (sub_nonneg.mpr hln')
         _ ≤ _ := by linarith
  | inr t =>
    have h := mem_Icc.mp (mem_product.mp (inr_mem_disjSum.mp hi)).2
    have hl : (t.2:ℝ) ≤ x := (by exact_mod_cast h.2 : (t.2:ℝ) ≤ ⌊U⌋₊).trans ((Nat.floor_le (by linarith)).trans hUx)
    have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := t.2) |>.trans
      (Real.log_le_log (by exact_mod_cast h.1) hl)
    simp only [κS,ωS,Sum.elim_inr,mul_one,abs_neg,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_mul (mul_le_mul (hμ _) hΛ ArithmeticFunction.vonMangoldt_nonneg zero_le_one)
      (hR _) (abs_nonneg _) (by linarith : 0 ≤ 1*Real.log x)).trans_eq (by ring)

/-- Diagonal Vaughan correlation at one multiplier. The elementary divisor
moment gives exponent 17, which is absorbed by the size of D in Lemma 15.4. -/
theorem phi_diagonal {x U z : ℝ} (hx : 1 ≤ x) (hU : 1 ≤ U) (hUx : U ≤ x)
    {a : ℕ} (ha : 0 < a) (haz : (a : ℝ) ≤ z) (N : ℤ) (l X : ℕ) (hX : 1 ≤ X) (hlevel : U^4 ≤ (X:ℝ))
    (Q : Finset ℕ) (hQ : Q ⊆ Ico l (l+X))
    (hv : ∀ q ∈ Q, 0 < (a:ℤ)*q+N ∧ ((((a:ℤ)*q+N).toNat:ℕ):ℝ) ≤ x) :
    ∑ q ∈ Q, (Phi z U U (((a:ℤ)*q+N).toNat))^2 ≤
      (Real.log x)^2 * (16*X*(1+Real.log (X:ℝ))^17) := by
  classical
  let I := (I12 U).filter (fun i => κS z i ≠ 0)
  let v := fun q : ℕ => ((a:ℤ)*q+N).toNat
  let K := fun q : ℕ => ((I.filter (fun i => (hS i : ℤ) ∣ (a:ℤ)*q+N)).card : ℝ)
  have hI : I ⊆ I12 U := filter_subset _ _
  have hcop (i) (hi : i ∈ I) : a.Coprime (hS i) := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpi
    have hz' := (Rz_eq_one_iff z (hS_ne_zero U i (hI hi))).mp (κS_rough _ _ _ (hI hi) (mem_filter.mp hi).2) p hp hpi
    exact hz'.not_ge ((by exact_mod_cast Nat.le_of_dvd ha hpa : (p:ℝ) ≤ a).trans haz)
  have hsize (i) (hi : i ∈ I12 U) : (hS i : ℝ) ≤ U^2 := by
    have hf := Nat.floor_le (by linarith : 0 ≤ U)
    cases i with
    | inl d =>
      have h := mem_Icc.mp (inl_mem_disjSum.mp hi)
      exact ((by exact_mod_cast h.2 : (d:ℝ) ≤ ⌊U⌋₊).trans hf).trans (by nlinarith [sq_nonneg (U-1)])
    | inr t =>
      have h := mem_product.mp (inr_mem_disjSum.mp hi)
      have hl : (t.1:ℝ) ≤ U := (by exact_mod_cast (mem_Icc.mp h.1).2 : (t.1:ℝ) ≤ ⌊U⌋₊).trans hf
      have hr : (t.2:ℝ) ≤ U := (by exact_mod_cast (mem_Icc.mp h.2).2 : (t.2:ℝ) ≤ ⌊U⌋₊).trans hf
      change ((t.1*t.2:ℕ):ℝ) ≤ U^2; push_cast; rw [sq]; gcongr
  have hmod (i) (hi : i ∈ I) (j) (hj : j ∈ I) : Nat.lcm (hS i) (hS j) ≤ X := by
    have hp := mul_le_mul (hsize i (hI hi)) (hsize j (hI hj)) (Nat.cast_nonneg _) (sq_nonneg U)
    have hpos := Nat.mul_pos (Nat.pos_of_ne_zero (hS_ne_zero _ _ (hI hi))) (Nat.pos_of_ne_zero (hS_ne_zero _ _ (hI hj)))
    apply (Nat.le_of_dvd hpos (Nat.lcm_dvd_mul _ _)).trans
    exact_mod_cast hp.trans (by nlinarith only [hlevel] : U^2*U^2 ≤ (X:ℝ))
  have hφ (q) (hqs : q ∈ Q) : |Phi z U U (v q)| ≤ K q * Real.log x := by
    have hvi := (hv q hqs).1
    have hn : 0 < v q := by dsimp [v]; omega
    have hde (i) : hS i ∣ v q ↔ (hS i:ℤ) ∣ (a:ℤ)*q+N := by
      rw [← Int.natCast_dvd_natCast]; dsimp [v]; rw [Int.toNat_of_nonneg hvi.le]
    rw [phi_divisor_expansion z U hn.ne',abs_mul]
    have hR : |Rz z (v q)| ≤ 1 := by rcases Rz_eq_zero_or_one z (v q) with hh | hh <;> simp [hh]
    refine (mul_le_of_le_one_left (abs_nonneg _) hR).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    let J := I.filter (fun i => (hS i:ℤ) ∣ (a:ℤ)*q+N)
    calc _ ≤ ∑ i ∈ I12 U, if i ∈ J then Real.log x else 0 := by
            apply sum_le_sum
            intro i hi
            by_cases hd : hS i ∣ v q <;> by_cases hk : κS z i = 0 <;>
              simp [J,I,hi,hd,hk,← hde]
            simpa only [abs_mul] using coefficient_bound (z := z) hx hU hUx hi hn (hv q hqs).2 hd
         _ = _ := by
            rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ((filter_subset _ _).trans hI),sum_const,nsmul_eq_mul]
  have hdiag := vaughan_divisors_diagonal U a N l X hX I hI hcop hmod
  have hpoint (q) (hq : q ∈ Q) : (Phi z U U (v q))^2 ≤ (Real.log x)^2*(K q)^2 := by
    simpa [mul_pow,mul_comm] using pow_le_pow_left₀ (abs_nonneg _) (hφ q hq) 2
  refine (sum_le_sum hpoint).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => sq_nonneg _)).trans hdiag


set_option maxHeartbeats 1400000 in
/-- Diagonal correlation divided by the number of prime cofactors. -/
theorem dyadic_delta_diagonal (k : ℕ) {B ζ κ : ℝ} (hB : 2 ≤ B) (hζ : 0 < ζ)
    (hζ' : ζ < 1) (hκ : 0 < κ) {N : ℤ} (hN : N ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop,
    let x := cofactorScale k B Q
    let L := Real.log Q
    let z := Real.exp ((Real.log x)^ζ)
    let w := L^κ
    let U := x^(1/10:ℝ)
    let S := primeInterval Q
    let Δ := fun t q : ℕ => let v := ((t:ℤ)*q+N).toNat; Phi z U U v-smallNormalizer w*Rz w v
    ∀ a ∈ multiplierSet k B Q, |∑ q ∈ S, 1/(S.card:ℝ)*Δ a q*Δ a q| ≤ K*L^20 := by
  obtain ⟨b,hb,hm⟩ := multiplier_members (k:=k) hB N hN
  obtain ⟨J,hJ,hU⟩ := small_normalizer_bound
  let V := J*κ
  let K := 2*4*(16*24*3^17)+2*V^2
  have hV : 0 < V := mul_pos hJ hκ
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [hm,dyadic_cutoffs k (by linarith : 0 ≤ B) hκ hζ hζ' hb N,eventually_ge_atTop (3:ℝ)]
    with Q hm hg hQ
  intro x L z w U S Δ a ha
  obtain ⟨_,hQx,hxY,hL,_,hX,hw,_,_,hbig,_,hS,hSY,hv⟩ := hg
  have hLp := zero_lt_one.trans_le hL
  have hx1 : 1 ≤ x := by linarith
  have hS0 : (0:ℝ) < S.card := by exact_mod_cast hS
  let X := ⌊2*Q⌋₊+1
  have hXlo : 2*Q ≤ (X:ℝ) := by simpa only [X,Nat.cast_add_one] using (Nat.lt_floor_add_one (2*Q)).le
  have hXhi : (X:ℝ) ≤ 3*Q := by dsimp [X]; push_cast; linarith [Nat.floor_le (show 0 ≤ 2*Q by linarith)]
  have hXpos : 0 < X := Nat.succ_pos _
  have hXlog : Real.log (X:ℝ) ≤ 2*L := by
    have h : (X:ℝ) ≤ Q^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ Q-3) (by linarith : 0 ≤ Q)]
    simpa [Real.log_pow,L] using Real.log_le_log (by exact_mod_cast hXpos) h
  have hUX : U^4 ≤ (X:ℝ) := by
    rw [show U^4=x^((1/10:ℝ)*4) by rw [Real.rpow_mul (by linarith : 0 ≤ x)]; exact (Real.rpow_natCast _ 4).symm]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/10:ℝ)*4 ≤ 9/10)).trans (hxY.trans hXlo)
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hUx : U ≤ x := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/10:ℝ) ≤ 1)
  obtain ⟨ha0,hab,_⟩ := hm a ha
  have haz : (a:ℝ) ≤ z := hab.trans ((by linarith [Real.rpow_nonneg hLp.le b] : L^b ≤ 2*L^b).trans hbig)
  let f := fun q : ℕ => Phi z U U (((a:ℤ)*q+N).toNat)
  have hphi := phi_diagonal hx1 hU1 hUx ha0 haz N 0 X hXpos hUX S (by
    intro q hq; have h := (mem_Ioc.mp (mem_filter.mp hq).1).2; apply mem_Ico.mpr; dsimp [X]; omega)
    (fun q hq => ⟨(hv q (mem_filter.mp hq).1 a ha).1,(hv q (mem_filter.mp hq).1 a ha).2.2⟩)
  let u := smallNormalizer w
  have hu := hU w hw
  have hu' : u ≤ V*L := by
    rw [show Real.log w = κ*Real.log L from Real.log_rpow hLp κ] at hu
    change smallNormalizer w ≤ (J*κ)*L
    exact hu.2.trans ((by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hLp).trans (by linarith)) hV.le))
  have hpt (q : ℕ) : (Δ a q)^2 ≤ 2*(f q)^2+2*u^2 := by
    change (f q-u*Rz w _)^2 ≤ _
    rcases Rz_eq_zero_or_one w (((a:ℤ)*q+N).toNat) with h|h <;> rw [h] <;> nlinarith [sq_nonneg (f q+u),sq_nonneg (f q),sq_nonneg u]
  have hsum := sum_le_sum (s:=S) (fun q _ => hpt q)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hsum
  have hXX : (X:ℝ) ≤ 24*S.card*L := by
    change 2*Q ≤ 8*(S.card:ℝ)*Real.log x at hSY
    change Real.log x ≤ 2*L at hX
    nlinarith only [hXhi,hSY,mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α:=ℝ) S.card)]
  have hnon : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hz' : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hXpos)
  have hlog' : 1+Real.log (X:ℝ) ≤ 3*L := by linarith
  have hphi' : (∑ q ∈ S, (f q)^2) ≤ ((2*L)^2)*(16*(24*S.card*L)*(3*L)^17) :=
    hphi.trans (by gcongr)
  have hsmall : u^2 ≤ V^2*L^20 := by
    have h := pow_le_pow_left₀ hu.1.le hu' 2
    rw [mul_pow] at h; exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 2 ≤ 20)) (sq_nonneg _))
  have hrepr : (∑ q ∈ S, 1/(S.card:ℝ)*Δ a q*Δ a q) = (∑ q ∈ S,(Δ a q)^2)/S.card := by
    simp only [div_eq_inv_mul]; rw [mul_sum]; apply sum_congr rfl; intro q _; ring
  rw [hrepr,abs_of_nonneg (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hS0.le),div_le_iff₀ hS0]
  dsimp [K]
  nlinarith only [hsum,hphi',mul_le_mul_of_nonneg_left hsmall hS0.le]

end KcShiftTuple
