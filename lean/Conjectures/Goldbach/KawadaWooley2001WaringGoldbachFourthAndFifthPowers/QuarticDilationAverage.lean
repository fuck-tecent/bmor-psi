import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDivisorAverage
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDyadicWindows

namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

/-- A second integral dilation removes the gcd with the already reduced denominator. -/
theorem gcd_quotient_mul {q : ℕ} (hq : 0 < q) (x y : ℕ) :
    q / q.gcd (x*y) = (q/q.gcd x) / ((q/q.gcd x).gcd y) := by
  let g := q.gcd x
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hq' : q/g*g=q := Nat.div_mul_cancel (Nat.gcd_dvd_left q x)
  have hx' : x/g*g=x := Nat.div_mul_cancel (Nat.gcd_dvd_right q x)
  have hco : (x/g).Coprime (q/g) := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hfac : q.gcd (x*y)=g*((q/g).gcd y) := by
    calc _ = ((q/g)*g).gcd (((x/g)*y)*g) := by rw [hq',mul_right_comm (x/g) y g,hx']
         _ = _ := by rw [Nat.gcd_mul_right,hco.gcd_mul_left_cancel_right,mul_comm]
  rw [hfac,← Nat.div_div_eq_div_mul]

/-- Two successive applications of Lemma 2.3 bound the resonant part of the Type I sum. -/
theorem double_gcd_weight_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q M N : ℕ, 0 < q → 2 ≤ M → 2 ≤ N →
      (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, w4 (q/q.gcd ((m*n)^4))/((m:ℝ)*n)) ≤
        C*(q:ℝ)^ε*w4 q*Real.log M*Real.log N := by
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨C,hC,hw⟩ := gcd_weight_average hhalf
  refine ⟨C^2,pow_pos hC _,fun q M N hq hM hN => ?_⟩
  let s (m : ℕ) := q/q.gcd (m^4)
  let D := C*(q:ℝ)^(ε/2)*Real.log N
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hrow (m : ℕ) (hm : m ∈ Icc 1 M) :
      (∑ n ∈ Icc 1 N, w4 (q/q.gcd ((m*n)^4))/((m:ℝ)*n)) ≤ D*(w4 (s m)/m) := by
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hm).1
    have hs0 : 0 < s m := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hq)
    have hsle : (s m:ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q (q.gcd (m^4))
    have hr := hw (s m) N hs0 hN
    have hpot := Real.rpow_le_rpow (Nat.cast_nonneg _) hsle hhalf.le
    calc _ = (∑ n ∈ Icc 1 N, w4 (s m/(s m).gcd (n^4))/(n:ℝ)) / m := by
           rw [Finset.sum_div]
           apply sum_congr rfl
           intro n _
           rw [mul_pow,gcd_quotient_mul hq]
           dsimp [s]
           ring
         _ ≤ (C*(s m:ℝ)^(ε/2)*w4 (s m)*Real.log N)/m :=
           div_le_div_of_nonneg_right hr hm'.le
         _ ≤ (C*(q:ℝ)^(ε/2)*w4 (s m)*Real.log N)/m := by gcongr; exact w4_nonneg _
         _ = _ := by dsimp [D]; ring
  calc _ ≤ ∑ m ∈ Icc 1 M, D*(w4 (s m)/m) := sum_le_sum hrow
       _ = D * ∑ m ∈ Icc 1 M, w4 (s m)/m := (mul_sum ..).symm
       _ ≤ D*(C*(q:ℝ)^(ε/2)*w4 q*Real.log M) := mul_le_mul_of_nonneg_left (hw q M hq hM) hD
       _ = C^2*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2))*w4 q*Real.log M*Real.log N := by dsimp [D]; ring
       _ = _ := by rw [← Real.rpow_add hq',show ε/2+ε/2=ε by ring]

/-- Matching the reduced approximants removes the dilation from the damping factor. -/
theorem matched_dilation_term {q a r b d : ℕ} (P α : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hd : 0 < d) (haq : a.Coprime q) (hbr : b.Coprime r) (he : r*d^4*a=q*b) :
    w4 r/d/(1+(P/d)^4*|(d:ℝ)^4*α-(b:ℝ)/r|) =
      (w4 (q/q.gcd (d^4))/d)/(1+P^4*|α-(a:ℝ)/q|) := by
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he' : (r:ℝ)*(d:ℝ)^4*a=(q:ℝ)*b := by exact_mod_cast he
  have hfrac : (b:ℝ)/r=(d:ℝ)^4*((a:ℝ)/q) := by
    field_simp
    linarith only [he']
  have herr : (P/d)^4*|(d:ℝ)^4*α-(b:ℝ)/r|=P^4*|α-(a:ℝ)/q| := by
    rw [hfrac,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 4)]
    field_simp
  rw [herr,KawadaWooley.Vaughan.rational_denominator hq haq hbr he,Nat.gcd_comm (d^4)]

/-- The full contribution of any subset of matched row frequencies in (3.26). -/
theorem matched_rows_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a M N : ℕ} (P α : ℝ) (S : Finset ℕ) (T : ℕ → Finset ℕ)
      (r b : ℕ → ℕ → ℕ), 0 < q → a.Coprime q → 2 ≤ M → 2 ≤ N → S ⊆ Icc 1 M →
      (∀ m ∈ S, T m ⊆ Icc 1 N) →
      (∀ m ∈ S, ∀ n ∈ T m, 0 < r m n ∧ (b m n).Coprime (r m n) ∧
        r m n*(m*n)^4*a=q*b m n) →
      (∑ m ∈ S, ∑ n ∈ T m, (w4 (r m n)/(m*n:ℕ)) /
        (1+(P/(m*n:ℕ))^4*|((m*n:ℕ):ℝ)^4*α-(b m n:ℝ)/r m n|)) ≤
      C*(q:ℝ)^ε*w4 q*Real.log M*Real.log N/(1+P^4*|α-(a:ℝ)/q|) := by
  obtain ⟨C,hC,hs⟩ := double_gcd_weight_average hε
  refine ⟨C,hC,?_⟩
  intro q a M N P α S T r b hq haq hM hN hS hT he
  let f := fun m n : ℕ => w4 (q/q.gcd ((m*n)^4))/((m:ℝ)*n)
  let Z := 1+P^4*|α-(a:ℝ)/q|
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hf (m n : ℕ) : 0 ≤ f m n := div_nonneg (w4_nonneg _) (by positivity)
  calc _ = (∑ m ∈ S, ∑ n ∈ T m, f m n) / Z := by
           simp only [Finset.sum_div]
           apply sum_congr rfl
           intro m hm
           apply sum_congr rfl
           intro n hn
           have h := he m hm n hn
           have hmn := Nat.mul_pos (mem_Icc.mp (hS hm)).1 (mem_Icc.mp (hT m hm hn)).1
           simpa only [f,Z,Nat.cast_mul] using matched_dilation_term P α hq h.1 hmn haq h.2.1 h.2.2
       _ ≤ (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, f m n)/Z := by
           apply div_le_div_of_nonneg_right _ hZ.le
           apply (sum_le_sum fun m hm => sum_le_sum_of_subset_of_nonneg (hT m hm)
             (fun n _ _ => hf m n)).trans
           exact sum_le_sum_of_subset_of_nonneg hS (fun m _ _ => sum_nonneg fun n _ => hf m n)
       _ ≤ _ := div_le_div_of_nonneg_right (hs q M N hq hM hN) hZ.le

end
end KawadaWooley.QuarticWeight
