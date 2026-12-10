import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SimultaneousPrimes
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.MultiplierScale

open Finset Filter

namespace KcShiftTuple

/-- Relative error for a product of logarithmic weights near a common value. -/
private theorem prod_log_error {ι : Type*} (S : Finset ι) (f : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ S, |f i-1| ≤ δ ∧ |f i| ≤ 2) :
    |(∏ i ∈ S, f i)-1| ≤ (3:ℝ)^S.card*δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hδ
  | @insert i S hi ih =>
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    rw [show f i*(∏ j ∈ S,f j)-1 = f i*((∏ j ∈ S,f j)-1)+(f i-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h₃ := mul_le_mul h₁.2 h₂ (abs_nonneg _) (by norm_num)
    nlinarith only [h₃,h₁.1,mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := S.card)) hδ]

/-- Remove the logarithms at every injective tuple, using the simultaneous
prime upper bound to control how often the product of weights occurs. -/
theorem remove_prime_logs (r : ℕ) {b : ℝ} (hb : 0 ≤ b) {N : ℤ} (hN : N ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ a : Fin r → ℕ, Function.Injective a →
      (∀ i, 0 < a i ∧ (a i:ℝ) ≤ (Real.log Q)^b) →
      let L := Real.log Q
      let P := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
      let K := P.filter (fun q : ℕ => ∀ i, Nat.Prime (((a i:ℤ)*q+N).toNat))
      let W := ∑ q ∈ K, ∏ i, Real.log ((a i:ℝ)*q+N)
      |(K.card:ℝ)*L^r/(P.card:ℝ) - W/(P.card:ℝ)| ≤ C*(Real.log L)^2/L := by
  classical
  obtain ⟨A,hA,hp⟩ := simultaneous_prime_count r hN hb
  let D := b+3
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨4*A*3^r*D,by positivity,?_⟩
  filter_upwards [hp,prime_interval_lower,eventually_ge_atTop (max 4 (2*(N.natAbs:ℝ))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
    Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
      (inv_pos.mpr hD))] with Q hp hprime hQ hL hbnd
  intro a hinj ha L P K W
  have hQ4 : 4 ≤ Q := (le_max_left _ _).trans hQ
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hL
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hL
  have hll : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hL
  have hll0 : 0 ≤ Real.log L := by linarith
  have hNQ := (le_max_right _ _).trans hQ
  have habs : (N.natAbs:ℝ) = |(N:ℝ)| := by rw [←Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [habs] at hNQ
  have hpow := Real.one_le_rpow hL1 hb
  let δ := D*(Real.log L)/L
  have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg hD.le hll0) hL0.le
  have hδ : δ ≤ 1 := by
    apply (div_le_one hL0).mpr
    change ‖Real.log L‖ ≤ D⁻¹*‖L^(1:ℝ)‖ at hbnd
    have hs : Real.log L ≤ D⁻¹*L := by simpa [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg hll0,abs_of_pos hL0] using hbnd
    exact (mul_le_mul_of_nonneg_left hs hD.le).trans_eq (by rw [←mul_assoc,mul_inv_cancel₀ hD.ne',one_mul])
  have hf (q) (hq : q ∈ K) (i : Fin r) :
      |Real.log ((a i:ℝ)*q+N)/L-1| ≤ δ ∧ |Real.log ((a i:ℝ)*q+N)/L| ≤ 2 := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1
    have hlo' := (Nat.floor_lt hQ0.le).mp hlo
    have hhi' := (Nat.le_floor_iff (by positivity : 0 ≤ 2*Q)).mp hhi
    have ha1 : (1:ℝ) ≤ a i := by exact_mod_cast (ha i).1
    have hlow : Q/2 ≤ (a i:ℝ)*q+N := by
      linarith [mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg q : (0:ℝ) ≤ q),neg_abs_le (N:ℝ)]
    have hhigh : (a i:ℝ)*q+N ≤ 3*Q*L^b := by
      nlinarith only [mul_le_mul (ha i).2 hhi' (Nat.cast_nonneg q) (Real.rpow_nonneg hL0.le b),
        le_abs_self (N:ℝ),hNQ,mul_le_mul_of_nonneg_left hpow hQ0.le]
    have hn0 := (half_pos hQ0).trans_le hlow
    have h₁ := Real.log_le_log (half_pos hQ0) hlow
    have h₂ := Real.log_le_log hn0 hhigh
    rw [Real.log_div hQ0.ne' (by norm_num)] at h₁
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hL0 _).ne',
      Real.log_mul (by norm_num) hQ0.ne',Real.log_rpow hL0] at h₂
    change L-Real.log 2 ≤ _ at h₁
    change _ ≤ Real.log 3+L+b*Real.log L at h₂
    have hval : |Real.log ((a i:ℝ)*q+N)/L-1| ≤ δ := by
      rw [div_sub_one hL0.ne',abs_div,abs_of_pos hL0]
      apply div_le_div_of_nonneg_right _ hL0.le
      rw [abs_le]; dsimp only [D]
      constructor <;> nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),mul_nonneg hb hll0]
    exact ⟨hval,by have hh := abs_le.mp (hval.trans hδ); rw [abs_le]; constructor <;> linarith [hh.1,hh.2]⟩
  have hw (q) (hq : q ∈ K) :
      |L^r-∏ i,Real.log ((a i:ℝ)*q+N)| ≤ L^r*(3^r*δ) := by
    have h := prod_log_error univ _ hδ0 (fun i _ => hf q hq i)
    simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin] at h
    rw [div_sub_one (pow_ne_zero r hL0.ne'),abs_div,abs_of_pos (pow_pos hL0 r)] at h
    rw [abs_sub_comm]; simpa only [mul_comm (L^r)] using (div_le_iff₀ (pow_pos hL0 r)).mp h
  have hc := hp a hinj ha
  have hK : K = (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter (fun q : ℕ => q.Prime ∧ ∀ i, Nat.Prime (((a i:ℤ)*q+N).toNat)) := by
    simp only [K,P,filter_filter]
  rw [←hK] at hc
  change _ ≤ A*Q/L^(r+1)*Real.log L at hc
  change Q ≤ 4*(P.card:ℝ)*L at hprime
  have hP : (0:ℝ) < P.card := by by_contra! h; have := Nat.cast_nonneg (α := ℝ) P.card; nlinarith
  rw [←sub_div,abs_div,abs_of_pos hP,div_le_iff₀ hP]
  have hh : |(K.card:ℝ)*L^r-W| ≤ (K.card:ℝ)*(L^r*(3^r*δ)) := by
    rw [←nsmul_eq_mul,←sum_const,show W = _ from rfl,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hw).trans_eq (by simp))
  apply hh.trans
  have hcnt := mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hL0.le r) (mul_nonneg (by positivity : 0 ≤ (3:ℝ)^r) hδ0))
  refine hcnt.trans ?_
  calc A*Q/L^(r+1)*Real.log L*(L^r*(3^r*δ)) = (A*3^r*D*(Real.log L)^2/L^2)*Q := by
          dsimp [δ]; rw [pow_succ]; field_simp
       _ ≤ _ := (mul_le_mul_of_nonneg_left hprime (by positivity : 0 ≤ A*3^r*D*(Real.log L)^2/L^2)).trans_eq
          (by field_simp)

theorem exceptional_tuples {ι : Type*} (T : Finset ι) (f : ι → ℝ) {m t : ℝ} (ht : 0 < t)
    (h : ∑ a ∈ T, |f a| ≤ m*t^2) :
    ∃ E ⊆ T, (E.card:ℝ) ≤ m*t ∧ ∀ a ∈ T, a ∉ E → |f a| ≤ t := by
  classical
  let E := T.filter (fun a => t < |f a|)
  refine ⟨E,filter_subset _ _,?_,?_⟩
  · have h₁ : (E.card:ℝ)*t ≤ ∑ a ∈ E, |f a| := by
      rw [←nsmul_eq_mul,←sum_const]; exact sum_le_sum fun a ha => (mem_filter.mp ha).2.le
    have h₂ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : E ⊆ T) (fun i _ _ => abs_nonneg (f i))
    apply le_of_mul_le_mul_right _ ht
    exact (h₁.trans (h₂.trans h)).trans_eq (by ring)
  · intro a ha he
    exact le_of_not_gt fun h => he (mem_filter.mpr ⟨ha,h⟩)

end KcShiftTuple
