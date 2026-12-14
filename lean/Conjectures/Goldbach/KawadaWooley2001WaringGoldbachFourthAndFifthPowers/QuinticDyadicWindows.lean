import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Bilinear

section
namespace KawadaWooley.Vaughan
noncomputable section

/-- Two approximants to a dilated frequency represent the same rational if the cross error is below one. -/
theorem rational_agreement {a q c s D : ℕ} (α : ℝ)
    (h : (s:ℝ)*D*|(q:ℝ)*α-a| + q*|(s:ℝ)*D*α-c| < 1) :
    s*D*a=q*c := by
  have he : (s:ℝ)*D*a-q*c = (s:ℝ)*D*((a:ℝ)-q*α)+(q:ℝ)*((s:ℝ)*D*α-c) := by ring
  have hb : |(s:ℝ)*D*a-q*c| < 1 := by
    rw [he]
    apply lt_of_le_of_lt (abs_add_le ..)
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ (s:ℝ)),abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ (D:ℝ)),abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ (q:ℝ)),abs_sub_comm (a:ℝ) ((q:ℝ)*α)] using h
  have hb' := abs_lt.mp hb
  have h1 : ((s*D*a:ℕ):ℝ) < ((q*c+1:ℕ):ℝ) := by push_cast; linarith [hb'.2]
  have h2 : ((q*c:ℕ):ℝ) < ((s*D*a+1:ℕ):ℝ) := by push_cast; linarith [hb'.1]
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h1)) (Nat.lt_succ_iff.mp (by exact_mod_cast h2))

/-- Identify the reduced denominator after an integral dilation, as in the prime Weyl sum estimates. -/
theorem rational_denominator {a q c s D : ℕ} (hq : 0 < q)
    (haq : a.Coprime q) (hcs : c.Coprime s) (he : s*D*a=q*c) :
    s = q/(D.gcd q) := by
  have hf : (D*a).gcd q = D.gcd q := by
    rw [Nat.gcd_comm (D*a) q, Nat.Coprime.gcd_mul_right_cancel_right _ haq,Nat.gcd_comm]
  have hg : s*(D.gcd q)=q := by
    calc s*(D.gcd q) = (s*(D*a)).gcd (s*q) := by rw [Nat.gcd_mul_left,hf]
         _ = (q*c).gcd (q*s) := by rw [←mul_assoc,he,mul_comm s q]
         _ = q := by rw [Nat.gcd_mul_left,hcs.gcd_eq_one,mul_one]
  have hpos : 0 < D.gcd q := Nat.gcd_pos_of_pos_right _ hq
  calc s = (s*(D.gcd q))/(D.gcd q) := (Nat.mul_div_cancel _ hpos).symm
       _ = _ := by rw [hg]

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.QuinticBilinear
open Finset AnalyticNumberTheory.ExponentialSums
noncomputable section

/-- Quintic exponential sum with two independent cutoffs and a product in (P,B]. -/
def rectangle (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc X Y, ∑ n ∈ Ioc U V, if P < m*n ∧ m*n ≤ B then
    a m*b n*e (α*((m:ℝ)*n)^5) else 0

/-- Orient the sum exactly as the large-factor bilinear form, with natural division endpoints. -/
theorem rectangle_eq_bilinear (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y U V α a b = KawadaWooley.Bilinear.bilinear 5 α X Y (Ioc U V)
      (fun n => P/n) (fun n => B/n) a b := by
  unfold rectangle KawadaWooley.Bilinear.bilinear
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < n := (Nat.zero_le U).trans_lt (mem_Ioc.mp hn).1
  simp only [KawadaWooley.Bilinear.phase,mem_Ioc,Nat.div_lt_iff_lt_mul hn',Nat.le_div_iff_mul_le hn']
  split_ifs <;> simp [mul_assoc]

/-- The product bounds force the small variable into P/Y < n ≤ B/(X+1). -/
theorem rectangle_clip (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y U V α a b =
      rectangle P B X Y (max U (P/Y)) (min V (B/(X+1))) α a b := by
  unfold rectangle
  apply sum_congr rfl
  intro m hm
  symm
  apply sum_subset (Ioc_subset_Ioc (le_max_left ..) (min_le_left ..))
  intro n hn hbad
  by_cases h : P < m*n ∧ m*n≤B
  · exfalso
    apply hbad
    have hm' := mem_Ioc.mp hm
    have hn' := mem_Ioc.mp hn
    have hY : 0 < Y := by omega
    apply mem_Ioc.mpr
    constructor
    · apply max_lt hn'.1
      exact (Nat.div_lt_iff_lt_mul hY).2 ((h.1.trans_le (Nat.mul_le_mul_right n hm'.2)).trans_eq (Nat.mul_comm Y n))
    · apply le_min hn'.2
      apply (Nat.le_div_iff_mul_le (by omega)).2
      simpa only [Nat.mul_comm n (X+1)] using (Nat.mul_le_mul_right n hm'.1).trans h.2
  · simp only [if_neg h]

theorem rectangle_dyadic_bound {P B X Y U V : ℕ} (α : ℝ) (a b : ℕ → ℂ) {E : ℝ}
    (hE : 0 ≤ E) (hX : 0 < X)
    (h : ∀ m u : ℕ, X ≤ m → m < u → u ≤ min Y (2*m) →
      ‖KawadaWooley.Bilinear.bilinear 5 α m u (Ioc (max U (P/u)) (min V (B/(m+1))))
        (fun n => P/n) (fun n => B/n) a b‖ ≤ E) :
    ‖rectangle P B X Y U V α a b‖ ≤ ((Nat.log 2 Y+1:ℕ):ℝ)*E := by
  apply Vaughan.dyadic_window_bound _ hE hX
  intro m u hm hu hcut
  change ‖rectangle P B m u U V α a b‖ ≤ E
  rw [rectangle_clip,rectangle_eq_bilinear]
  exact h m u hm hu hcut


end
end KawadaWooley.QuinticBilinear
end
