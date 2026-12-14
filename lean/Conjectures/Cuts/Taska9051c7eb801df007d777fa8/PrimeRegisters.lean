import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Analytic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck

section
noncomputable section
namespace AP3361

open Finset PrimePowerAP PrimePowerAP.WheelCertificate PrimePowerAP.LogShort
open PrimePowerAP.Density PrimePowerAP.Long PrimePowerAP.SharpLong
open scoped ArithmeticFunction.Moebius
open private PrimePowerAP.SharpLong.inverse PrimePowerAP.SharpLong.indicator
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum

/-- Only divisors invertible modulo the progression modulus contribute.
This also covers 43 and 47, whose prime factors lie outside the wheel. -/
def unitDivs (q B x : ℕ) := (divs B x).filter (fun d => d.Coprime q)

-- Adapt the SharpLong row estimate using invertibility at the individual divisor.
private theorem unitRow {q B x d a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (dc : d.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (ep : AtEndpoint q wheel ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4*E+3*E₀ ≤ 3*D)
    (xp : 0 < x) (power : x^2 ≤ B^3) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) - ρ*mainTerm B x d| ≤ D*Real.log x := by
  obtain ⟨hI,_⟩ := mem_filter.mp hd
  obtain ⟨hdp,hdX⟩ := mem_Icc.mp hI
  have dp : (0:ℝ) < d := by exact_mod_cast hdp
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have bound : (B:ℝ) ≤ (x:ℝ)/d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B*d ≤ x)
  obtain ⟨r,hr,hmod⟩ := PrimePowerAP.SharpLong.inverse q d hq dc ⟨a,ha⟩ hc
  have congruence (m : ℕ) : (Nat.mod (d*m) q) = a ↔ (Nat.mod m q) = r.val := by
    have h : (d*m ≡ d*r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm,fun h => h.mul_left d⟩
    change (Nat.mod (d*m) q) = (Nat.mod (d*r.val) q) ↔ (Nat.mod m q) = (Nat.mod r.val q) at h
    simpa only [hmod,mod_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight (w:=wheel) (by decide) r.isLt hr den ep hE he hD bp bound (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0:ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d:ℝ)+Real.log ((x:ℝ)/d) = Real.log (x:ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x:ℝ)/d⌋₊ = x/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [Nat.floor_natCast,floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z-ρ*mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul,Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel ∧ (Nat.mod m q) = r.val <;> simp [PrimePowerAP.SharpLong.indicator,congruence m,hgood]


theorem longSum {q B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4*E+3*E₀ ≤ 3*D) (power : x^2 ≤ B^3) :
    |(∑ n ∈ (range (x+1)).filter (fun n => (Nat.mod n q) = a), long B n) -
      ρ * ∑ d ∈ unitDivs q B x, (μ d:ℝ) * mainTerm B x d| ≤
      (((unitDivs q B x).filter (fun d => μ d ≠ 0)).card:ℝ) * (D*Real.log x) := by
  rw [Long.sum_eq q B a x hB]
  have restrict :
      (∑ d ∈ divs B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d*m : ℕ)) =
      ∑ d ∈ unitDivs q B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d*m : ℕ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hmiss
    have hempty : mults q B x d a = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro m hm
      have hmod : (d * m) % q = a := (Finset.mem_filter.mp hm).2.2
      have hprod : (d * m).Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
        exact hc
      exact hmiss (Finset.mem_filter.mpr ⟨hd, (Nat.coprime_mul_iff_left.mp hprod).1⟩)
    rw [hempty, Finset.sum_empty, mul_zero]
  rw [restrict, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ D*Real.log x := mul_nonneg (by linarith only [he,hE,hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ unitDivs q B x, |(μ d:ℝ) * (∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
        ρ*((μ d:ℝ)*mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ unitDivs q B x, (if μ d ≠ 0 then (D*Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · obtain ⟨hd', dc⟩ := Finset.mem_filter.mp hd
        have hr := unitRow hq dc ha hc den hB ep hE he hD hx power hd'
        rw [ite_eq_left hz,show (μ d:ℝ) * (∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) -
              ρ*((μ d:ℝ)*mainTerm B x d) = (μ d:ℝ)*((∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
                ρ*mainTerm B x d) by ring, abs_mul]
        have one : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter, Finset.sum_const, nsmul_eq_mul]

end AP3361
end
end

section
namespace AP3361

def primeDen (q : ℕ) : ℕ :=
  304250263527210 * (if q ≤ 41 then q.totient else q)

noncomputable def primeRho (q : ℕ) : ℝ :=
  (PrimePowerAP.Rank.numerator : ℝ) / primeDen q

end AP3361
end

section
namespace AP3361

open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Density PrimePowerAP.Rank PrimePowerAP.Period
open private PrimePowerAP.Period.origins from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
open private PrimePowerAP.Period.profile3 PrimePowerAP.Period.r3 PrimePowerAP.Period.profile5 PrimePowerAP.Period.r5 PrimePowerAP.Period.profile7 PrimePowerAP.Period.r7 from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
open private CompositeAP.Period2.profile33 CompositeAP.Period2.r33 CompositeAP.Period2.profile39 CompositeAP.Period2.r39 CompositeAP.Period2.profile51 CompositeAP.Period2.r51 from Conjectures.Cuts.Task1e6f865cb896baafce502f88.Analytic

noncomputable def primeUniform : ℕ → ℝ
  | 3 => 78969952 / 323323
  | 5 => 71973024 / 323323
  | 7 => 81344992 / 323323
  | 11 => 560093056 / 1616615
  | 13 => 170528640 / 323323
  | 17 => 139000256 / 323323
  | 19 => 88399712 / 323323
  | 23 => 84999136 / 391391
  | 29 => 125639968 / 493493
  | 31 => 144632352 / 527527
  | 37 => 135175136 / 629629
  | 41 => 193308032 / 697697
  | 43 => 377770048 / 731731
  | 47 => 439581440 / 799799
  | _ => 0

/-- Adding the modulus to the wheel leaves a reduced residue class unchanged. -/
private theorem toWheel {q w : ℕ} {ρ E : ℝ} (prev : ErrorBound q w ρ E)
    (wd : w ∣ q * wheel) (dw : wheel ∣ w ^ 3) : ErrorBound q wheel ρ E := by
  intro a ha hc t ht
  have eq : points q wheel a t = points q w a t := by
    ext n
    simp only [points, mem_filter]
    constructor
    · rintro ⟨hi, hn, hm⟩
      have hq : n.Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
        change Nat.gcd (Nat.mod n q) q = 1
        rw [hm]
        exact hc
      exact ⟨hi, (Nat.coprime_mul_iff_right.mpr ⟨hq, hn⟩).coprime_dvd_right wd, hm⟩
    · rintro ⟨hi, hn, hm⟩
      exact ⟨hi, (hn.pow_right 3).coprime_dvd_right dw, hm⟩
  unfold count
  rw [eq]
  exact prev a ha hc t ht

set_option maxHeartbeats 0 in
private theorem profile19 : Bounds 510510 92160 2684400 2776560 :=
  test_sound (ps := [2, 3, 5, 7, 11, 13, 17]) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem r19 : RankCorrect 2 510510 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (step 2 3 1 (rank0 2))))))) := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

set_option maxHeartbeats 0 in
private theorem density3 : ErrorBound 3 wheel (primeRho 3) (primeUniform 3) := by
  have t0 := base_of_bounds (q := 3) (by decide) (by decide) (by decide) PrimePowerAP.Period.profile3
    (PrimePowerAP.Period.origins (e := 74034330) (z := 2155487) (by decide) PrimePowerAP.Period.r3 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 3 = 2 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density5 : ErrorBound 5 wheel (primeRho 5) (primeUniform 5) := by
  have t0 := base_of_bounds (q := 5) (by decide) (by decide) (by decide) PrimePowerAP.Period.profile5
    (PrimePowerAP.Period.origins (e := 67474710) (z := 1163963) (by decide) PrimePowerAP.Period.r5 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 5 = 4 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density7 : ErrorBound 7 wheel (primeRho 7) (primeUniform 7) := by
  have t0 := base_of_bounds (q := 7) (by decide) (by decide) (by decide) PrimePowerAP.Period.profile7
    (PrimePowerAP.Period.origins (e := 76260930) (z := 197953) (by decide) PrimePowerAP.Period.r7 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 7 = 6 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density11 : ErrorBound 11 wheel (primeRho 11) (primeUniform 11) := by
  have t0 := base_of_bounds (q := 11) (by decide) (by decide) (by decide) CompositeAP.Period2.profile33
    (PrimePowerAP.Period.origins (e := 17502908) (z := 26721) (by decide) CompositeAP.Period2.r33 (by decide +kernel))
  have t1 := lift (p := 3) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := toWheel t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 11 = 10 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density13 : ErrorBound 13 wheel (primeRho 13) (primeUniform 13) := by
  have t0 := base_of_bounds (q := 13) (by decide) (by decide) (by decide) CompositeAP.Period2.profile39
    (PrimePowerAP.Period.origins (e := 26645100) (z := 210447) (by decide) CompositeAP.Period2.r39 (by decide +kernel))
  have t1 := lift (p := 3) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := toWheel t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 13 = 12 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density17 : ErrorBound 17 wheel (primeRho 17) (primeUniform 17) := by
  have t0 := base_of_bounds (q := 17) (by decide) (by decide) (by decide) CompositeAP.Period2.profile51
    (PrimePowerAP.Period.origins (e := 21718790) (z := 33563) (by decide) CompositeAP.Period2.r51 (by decide +kernel))
  have t1 := lift (p := 3) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := toWheel t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 17 = 16 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density19 : ErrorBound 19 wheel (primeRho 19) (primeUniform 19) := by
  have t0 := base_of_bounds (q := 19) (by decide) (by decide) (by decide) profile19
    (PrimePowerAP.Period.origins (e := 82874730) (z := 26869) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 19 = 18 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density23 : ErrorBound 23 wheel (primeRho 23) (primeUniform 23) := by
  have t0 := base_of_bounds (q := 23) (by decide) (by decide) (by decide) profile19
    (PrimePowerAP.Period.origins (e := 79686690) (z := 244157) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 23 = 22 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density29 : ErrorBound 29 wheel (primeRho 29) (primeUniform 29) := by
  have t0 := base_of_bounds (q := 29) (by decide) (by decide) (by decide) profile19
    (PrimePowerAP.Period.origins (e := 117787470) (z := 88019) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 29 = 28 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density31 : ErrorBound 31 wheel (primeRho 31) (primeUniform 31) := by
  have t0 := base_of_bounds (q := 31) (by decide) (by decide) (by decide) profile19
    (PrimePowerAP.Period.origins (e := 135592830) (z := 247021) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 31 = 30 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density37 : ErrorBound 37 wheel (primeRho 37) (primeUniform 37) := by
  have t0 := base_of_bounds (q := 37) (by decide) (by decide) (by decide) profile19
    (PrimePowerAP.Period.origins (e := 126726690) (z := 96583) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 37 = 36 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density41 : ErrorBound 41 wheel (primeRho 41) (primeUniform 41) := by
  have t0 := base_of_bounds (q := 41) (by decide) (by decide) (by decide) profile19
    (PrimePowerAP.Period.origins (e := 181226280) (z := 348641) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := toWheel t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 41 = 40 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density43 : ErrorBound 43 wheel (primeRho 43) (primeUniform 43) := by
  have t0 := base_of_bounds (q := 43) (by decide) (by decide) (by decide) profile19
    (PrimePowerAP.Period.origins (e := 177079710) (z := 35617) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := toWheel t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 43 = 42 by decide] at z ⊢
  exact z

set_option maxHeartbeats 0 in
private theorem density47 : ErrorBound 47 wheel (primeRho 47) (primeUniform 47) := by
  have t0 := base_of_bounds (q := 47) (by decide) (by decide) (by decide) profile19
    (PrimePowerAP.Period.origins (e := 206053800) (z := 130343) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := toWheel t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [primeRho, primeDen, numerator, primeUniform, show Nat.totient 47 = 46 by decide] at z ⊢
  exact z

theorem primeDensity (q : ℕ) (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime) :
    ErrorBound q wheel (primeRho q) (primeUniform q) := by
  have cases : ∀ b : Fin 52, 3 ≤ b.val → b.val.Prime →
      b.val = 3 ∨ b.val = 5 ∨ b.val = 7 ∨ b.val = 11 ∨ b.val = 13 ∨ b.val = 17 ∨ b.val = 19 ∨ b.val = 23 ∨ b.val = 29 ∨ b.val = 31 ∨ b.val = 37 ∨ b.val = 41 ∨ b.val = 43 ∨ b.val = 47 := by decide +kernel
  rcases cases ⟨q, by omega⟩ h3 hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact density3
  · exact density5
  · exact density7
  · exact density11
  · exact density13
  · exact density17
  · exact density19
  · exact density23
  · exact density29
  · exact density31
  · exact density37
  · exact density41
  · exact density43
  · exact density47

end AP3361
end

section
namespace AP3361

open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.Rank

def primeEndpointNum : ℕ → ℕ
  | 3 => 8032876807946760
  | 5 => 15334883132599800
  | 7 => 17160384713763060
  | 11 => 39674904214776600
  | 13 => 54034176951604080
  | 17 => 70099930567497600
  | 19 => 166851514369150380
  | 23 => 79227438473313900
  | 29 => 185715030707837400
  | 31 => 188757533343109500
  | 37 => 205187047573578840
  | 41 => 191800035978381600
  | 43 => 266949851069602470
  | 47 => 305589634537558140
  | _ => 0

noncomputable def primeEndpointError (q : ℕ) : ℝ :=
  (primeEndpointNum q : ℝ) / primeDen q

private def checkEndpoint (q : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (primeDen q * f a 1000000000 ≤ numerator * 1000000000 + primeEndpointNum q ∧
      numerator * 1000000000 ≤ primeDen q * f a 1000000000 + primeEndpointNum q)

/-- On a reduced residue class, adjoining q to the wheel preserves every point.
This accounts for both primes outside the wheel, 43 and 47. -/
private theorem endpointOfRank {q w : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (hw : w ∣ LogShort.wheel * q) (hW : LogShort.wheel ∣ w ^ 3)
    (hd : 0 < primeDen q) (ok : checkEndpoint q f = true) :
    SharpLong.AtEndpoint q LogShort.wheel (primeRho q) 1000000000 (primeEndpointError q) := by
  intro a ha hc
  have rank : count q LogShort.wheel a 1000000000 = f a 1000000000 := by
    have eqn : points q LogShort.wheel a 1000000000 = points q w a 1000000000 := by
      ext n
      simp only [points, mem_filter]
      constructor
      · rintro ⟨hn, hwheel, hr⟩
        have hq : n.Coprime q := by
          change Nat.gcd n q = 1
          change n % q = a at hr
          rw [Nat.gcd_comm n q, Nat.gcd_rec q n, hr]
          exact hc
        exact ⟨hn, (Nat.coprime_mul_iff_right.mpr ⟨hwheel, hq⟩).coprime_dvd_right hw, hr⟩
      · rintro ⟨hn, hcop, hr⟩
        exact ⟨hn, (hcop.pow_right 3).coprime_dvd_right hW, hr⟩
    exact (congrArg Finset.card eqn).trans (hf a ha hc 1000000000)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (primeDen q : ℝ) * (f a 1000000000 : ℝ) ≤ numerator * 1000000000 + (primeEndpointNum q : ℝ) := by
    exact_mod_cast bound.1
  have u : (numerator : ℝ) * 1000000000 ≤ (primeDen q : ℝ) * (f a 1000000000 : ℝ) + (primeEndpointNum q : ℝ) := by
    exact_mod_cast bound.2
  have pos : (0 : ℝ) < primeDen q := by exact_mod_cast hd
  rw [rank, abs_le]
  unfold primeRho primeEndpointError
  constructor <;> field_simp <;> linarith only [l, u]

private def rank3 := step 3 41 2 (step 3 37 1 (step 3 31 1 (step 3 29 2 (step 3 23 2 (step 3 19 1 (step 3 17 2 (step 3 13 1 (step 3 11 2 (step 3 7 1 (step 3 5 2 (step 3 2 2 (rank0 3))))))))))))

private theorem rank3_correct : RankCorrect 3 304250263527210 rank3 := by
  have h0 := initial (q := 3) (by decide)
  have h1 := extend (p := 2) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint3 :
    SharpLong.AtEndpoint 3 LogShort.wheel (primeRho 3) 1000000000 (primeEndpointError 3) :=
  endpointOfRank rank3_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank5 := step 5 41 1 (step 5 37 3 (step 5 31 1 (step 5 29 4 (step 5 23 2 (step 5 19 4 (step 5 17 3 (step 5 13 2 (step 5 11 1 (step 5 7 3 (step 5 3 2 (step 5 2 3 (rank0 5))))))))))))

private theorem rank5_correct : RankCorrect 5 304250263527210 rank5 := by
  have h0 := initial (q := 5) (by decide)
  have h1 := extend (p := 2) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint5 :
    SharpLong.AtEndpoint 5 LogShort.wheel (primeRho 5) 1000000000 (primeEndpointError 5) :=
  endpointOfRank rank5_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank7 := step 7 41 6 (step 7 37 4 (step 7 31 5 (step 7 29 1 (step 7 23 4 (step 7 19 3 (step 7 17 5 (step 7 13 6 (step 7 11 2 (step 7 5 3 (step 7 3 5 (step 7 2 4 (rank0 7))))))))))))

private theorem rank7_correct : RankCorrect 7 304250263527210 rank7 := by
  have h0 := initial (q := 7) (by decide)
  have h1 := extend (p := 2) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint7 :
    SharpLong.AtEndpoint 7 LogShort.wheel (primeRho 7) 1000000000 (primeEndpointError 7) :=
  endpointOfRank rank7_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank11 := step 11 41 7 (step 11 37 3 (step 11 31 5 (step 11 29 8 (step 11 23 1 (step 11 19 7 (step 11 17 2 (step 11 13 6 (step 11 7 8 (step 11 5 9 (step 11 3 4 (step 11 2 6 (rank0 11))))))))))))

private theorem rank11_correct : RankCorrect 11 304250263527210 rank11 := by
  have h0 := initial (q := 11) (by decide)
  have h1 := extend (p := 2) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint11 :
    SharpLong.AtEndpoint 11 LogShort.wheel (primeRho 11) 1000000000 (primeEndpointError 11) :=
  endpointOfRank rank11_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank13 := step 13 41 7 (step 13 37 6 (step 13 31 8 (step 13 29 9 (step 13 23 4 (step 13 19 11 (step 13 17 10 (step 13 11 6 (step 13 7 2 (step 13 5 8 (step 13 3 9 (step 13 2 7 (rank0 13))))))))))))

private theorem rank13_correct : RankCorrect 13 304250263527210 rank13 := by
  have h0 := initial (q := 13) (by decide)
  have h1 := extend (p := 2) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint13 :
    SharpLong.AtEndpoint 13 LogShort.wheel (primeRho 13) 1000000000 (primeEndpointError 13) :=
  endpointOfRank rank13_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank17 := step 17 41 5 (step 17 37 6 (step 17 31 11 (step 17 29 10 (step 17 23 3 (step 17 19 9 (step 17 13 4 (step 17 11 14 (step 17 7 5 (step 17 5 7 (step 17 3 6 (step 17 2 9 (rank0 17))))))))))))

private theorem rank17_correct : RankCorrect 17 304250263527210 rank17 := by
  have h0 := initial (q := 17) (by decide)
  have h1 := extend (p := 2) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint17 :
    SharpLong.AtEndpoint 17 LogShort.wheel (primeRho 17) 1000000000 (primeEndpointError 17) :=
  endpointOfRank rank17_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank19 := step 19 41 13 (step 19 37 18 (step 19 31 8 (step 19 29 2 (step 19 23 5 (step 19 17 9 (step 19 13 3 (step 19 11 7 (step 19 7 11 (step 19 5 4 (step 19 3 13 (step 19 2 10 (rank0 19))))))))))))

private theorem rank19_correct : RankCorrect 19 304250263527210 rank19 := by
  have h0 := initial (q := 19) (by decide)
  have h1 := extend (p := 2) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint19 :
    SharpLong.AtEndpoint 19 LogShort.wheel (primeRho 19) 1000000000 (primeEndpointError 19) :=
  endpointOfRank rank19_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank23 := step 23 41 9 (step 23 37 5 (step 23 31 3 (step 23 29 4 (step 23 19 17 (step 23 17 19 (step 23 13 16 (step 23 11 21 (step 23 7 10 (step 23 5 14 (step 23 3 8 (step 23 2 12 (rank0 23))))))))))))

private theorem rank23_correct : RankCorrect 23 304250263527210 rank23 := by
  have h0 := initial (q := 23) (by decide)
  have h1 := extend (p := 2) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint23 :
    SharpLong.AtEndpoint 23 LogShort.wheel (primeRho 23) 1000000000 (primeEndpointError 23) :=
  endpointOfRank rank23_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank29 := step 29 41 17 (step 29 37 11 (step 29 31 15 (step 29 23 24 (step 29 19 26 (step 29 17 12 (step 29 13 9 (step 29 11 8 (step 29 7 25 (step 29 5 6 (step 29 3 10 (step 29 2 15 (rank0 29))))))))))))

private theorem rank29_correct : RankCorrect 29 304250263527210 rank29 := by
  have h0 := initial (q := 29) (by decide)
  have h1 := extend (p := 2) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint29 :
    SharpLong.AtEndpoint 29 LogShort.wheel (primeRho 29) 1000000000 (primeEndpointError 29) :=
  endpointOfRank rank29_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank31 := step 31 41 28 (step 31 37 26 (step 31 29 15 (step 31 23 27 (step 31 19 18 (step 31 17 11 (step 31 13 12 (step 31 11 17 (step 31 7 9 (step 31 5 25 (step 31 3 21 (step 31 2 16 (rank0 31))))))))))))

private theorem rank31_correct : RankCorrect 31 304250263527210 rank31 := by
  have h0 := initial (q := 31) (by decide)
  have h1 := extend (p := 2) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint31 :
    SharpLong.AtEndpoint 31 LogShort.wheel (primeRho 31) 1000000000 (primeEndpointError 31) :=
  endpointOfRank rank31_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank37 := step 37 41 28 (step 37 31 6 (step 37 29 23 (step 37 23 29 (step 37 19 2 (step 37 17 24 (step 37 13 20 (step 37 11 27 (step 37 7 16 (step 37 5 15 (step 37 3 25 (step 37 2 19 (rank0 37))))))))))))

private theorem rank37_correct : RankCorrect 37 304250263527210 rank37 := by
  have h0 := initial (q := 37) (by decide)
  have h1 := extend (p := 2) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint37 :
    SharpLong.AtEndpoint 37 LogShort.wheel (primeRho 37) 1000000000 (primeEndpointError 37) :=
  endpointOfRank rank37_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank41 := step 41 37 10 (step 41 31 4 (step 41 29 17 (step 41 23 25 (step 41 19 13 (step 41 17 29 (step 41 13 19 (step 41 11 15 (step 41 7 6 (step 41 5 33 (step 41 3 14 (step 41 2 21 (rank0 41))))))))))))

private theorem rank41_correct : RankCorrect 41 304250263527210 rank41 := by
  have h0 := initial (q := 41) (by decide)
  have h1 := extend (p := 2) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 37) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

private theorem endpoint41 :
    SharpLong.AtEndpoint 41 LogShort.wheel (primeRho 41) 1000000000 (primeEndpointError 41) :=
  endpointOfRank rank41_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank43 := step 43 41 21 (step 43 37 7 (step 43 31 25 (step 43 29 3 (step 43 23 15 (step 43 19 34 (step 43 17 38 (step 43 13 10 (step 43 11 4 (step 43 7 37 (step 43 5 26 (step 43 3 29 (step 43 2 22 (rank0 43)))))))))))))

private theorem rank43_correct : RankCorrect 43 13082761331670030 rank43 := by
  have h0 := initial (q := 43) (by decide)
  have h1 := extend (p := 2) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 37) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extend (p := 41) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13

private theorem endpoint43 :
    SharpLong.AtEndpoint 43 LogShort.wheel (primeRho 43) 1000000000 (primeEndpointError 43) :=
  endpointOfRank rank43_correct (by decide) (by decide) (by decide) (by decide +kernel)

private def rank47 := step 47 41 39 (step 47 37 14 (step 47 31 44 (step 47 29 13 (step 47 23 45 (step 47 19 5 (step 47 17 36 (step 47 13 29 (step 47 11 30 (step 47 7 27 (step 47 5 19 (step 47 3 16 (step 47 2 24 (rank0 47)))))))))))))

private theorem rank47_correct : RankCorrect 47 14299762385778870 rank47 := by
  have h0 := initial (q := 47) (by decide)
  have h1 := extend (p := 2) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 36) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 37) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extend (p := 41) (z := 39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13

private theorem endpoint47 :
    SharpLong.AtEndpoint 47 LogShort.wheel (primeRho 47) 1000000000 (primeEndpointError 47) :=
  endpointOfRank rank47_correct (by decide) (by decide) (by decide) (by decide +kernel)

theorem primeEndpoint (q : ℕ) (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime) :
    SharpLong.AtEndpoint q LogShort.wheel (primeRho q) 1000000000 (primeEndpointError q) := by
  have listed : ∀ q ∈ Finset.Icc 3 51, Nat.Prime q → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := by decide +kernel
  rcases listed q (Finset.mem_Icc.mpr ⟨h3, h51⟩) hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact endpoint3
  · exact endpoint5
  · exact endpoint7
  · exact endpoint11
  · exact endpoint13
  · exact endpoint17
  · exact endpoint19
  · exact endpoint23
  · exact endpoint29
  · exact endpoint31
  · exact endpoint37
  · exact endpoint41
  · exact endpoint43
  · exact endpoint47

end AP3361
end

section
noncomputable section
namespace AP3361.PrimeBox

open Finset PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.BinTransfer PrimePowerAP.Long
open PrimePowerAP.LogShort PrimePowerAP.WheelCertificate PrimePowerAP.Density PrimePowerAP.FiniteBand
open PrimePowerAP.SharpLong (AtEndpoint)
open scoped ArithmeticFunction.Moebius
open private PrimePowerAP.NodeCertificate.clear_den
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeCertificate

abbrev cap : ℕ := 1000000000

def allowance : ℕ → ℕ
  | 3 => 339
  | 5 => 310
  | 7 => 345
  | 11 => 475
  | 13 => 719
  | 17 => 588
  | 19 => 396
  | 23 => 302
  | 29 => 362
  | 31 => 387
  | 37 => 305
  | 41 => 386
  | 43 => 709
  | 47 => 755
  | _ => 0

set_option maxHeartbeats 0 in
theorem budget (q : ℕ) (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime) :
    0 ≤ primeUniform q ∧ 0 ≤ primeEndpointError q ∧
    4 * primeUniform q + 3 * primeEndpointError q ≤ 3 * (allowance q : ℝ) ∧ 0 < primeDen q := by
  have cases : ∀ b : Fin 52, 3 ≤ b.val → b.val.Prime →
      b.val = 3 ∨ b.val = 5 ∨ b.val = 7 ∨ b.val = 11 ∨ b.val = 13 ∨ b.val = 17 ∨ b.val = 19 ∨ b.val = 23 ∨ b.val = 29 ∨ b.val = 31 ∨ b.val = 37 ∨ b.val = 41 ∨ b.val = 43 ∨ b.val = 47 := by decide +kernel
  rcases cases ⟨q, by omega⟩ h3 hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 3 = 2 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 5 = 4 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 7 = 6 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 11 = 10 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 13 = 12 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 17 = 16 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 19 = 18 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 23 = 22 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 29 = 28 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 31 = 30 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 37 = 36 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 41 = 40 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 43 = 42 by decide]
  · norm_num [primeUniform, primeEndpointError, primeEndpointNum, primeDen, allowance,
      show Nat.totient 47 = 46 by decide]

-- Restrict the Abel main term as well as the remainder to invertible divisors.
def active (q B x : ℕ) := (unitDivs q B x).filter (fun d => μ d ≠ 0)

open PrimePowerAP.Center in
def unitCenter (R : ℕ+) (q B x : ℕ) : Box :=
  let D := unitDivs q B x
  let lx := sub (logarithm R x) (point (R : ℕ))
  let lb := sub (logarithm R B) (point (R : ℕ))
  sub (times x (posProd lx (invBox D)))
    (times ((B:ℤ)*F) (add (times (total D) lb) (logBox R D)))

open PrimePowerAP.Center in
theorem unitRegroup (q B x : ℕ) (bp : 0 < B) :
    ∑ d ∈ unitDivs q B x, (μ d : ℝ) * mainTerm B x d =
      (x:ℝ)*(Real.log x-1)*(∑ d ∈ unitDivs q B x, (μ d : ℝ)/d) -
      B*((∑ d ∈ unitDivs q B x, (μ d : ℝ))*(Real.log B-1) +
        ∑ d ∈ unitDivs q B x, (μ d : ℝ)*Real.log d) := by
  let D := unitDivs q B x
  change ∑ d ∈ D, _ = _
  calc
    _ = ∑ d ∈ D, ((x:ℝ)*(Real.log x-1)*((μ d:ℝ)/d) -
        B*((μ d:ℝ)*(Real.log B-1)+(μ d:ℝ)*Real.log d)) := by
      apply sum_congr rfl
      intro d hd
      have hp : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
      rw [mainTerm,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr bp.ne')]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]

open PrimePowerAP.Center in
theorem unitCenter_ok (R : ℕ+) {q B x : ℕ} (bp : 0 < B) (xp : 3 ≤ x) :
    Contains (unitCenter R q B x) ((F:ℝ)*R*∑ d ∈ unitDivs q B x, (μ d : ℝ)*mainTerm B x d) := by
  let D := unitDivs q B x
  have positive (d : ℕ) (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have invH : Contains (invBox D) ((F:ℝ)*∑ d ∈ D, (μ d : ℝ)/d) := by
    have z := sum_ok D (fun d hd => reciprocal_ok ((F:ℤ)*μ d) (positive d hd))
    rw [Finset.mul_sum]
    simpa only [invBox,Int.cast_mul,Int.cast_natCast,mul_div_assoc] using z
  have logH : Contains (logBox R D) (((R : ℕ):ℝ)*∑ d ∈ D, (μ d : ℝ)*Real.log d) := by
    have z := sum_ok D (fun d hd => times_ok (μ d) (log_ok R (positive d hd)))
    change Contains (logBox R D) _ at z
    rw [Finset.mul_sum]
    convert z using 1
    apply sum_congr rfl
    intro d _
    ring
  have x0 : 0 < x := by omega
  have lx := sub_ok (log_ok R x0) (point_ok ((R : ℕ):ℤ))
  have lb := sub_ok (log_ok R bp) (point_ok ((R : ℕ):ℤ))
  have ge : 1 ≤ Real.log (x:ℝ) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr x0)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast xp))
  have xx := mul_ok (h:=lx) (k:=invH) (by
    push_cast
    have h := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg (R : ℕ) : (0 : ℝ) ≤ _)
    linarith only [h])
  have z := sub_ok (times_ok (x:ℤ) xx)
    (times_ok ((B:ℤ)*F) (add_ok (times_ok (total D) lb) logH))
  change Contains (unitCenter R q B x) _ at z
  rw [unitRegroup q B x bp]
  convert z using 1
  unfold total D
  push_cast
  try dsimp only
  ring

theorem sharpUnitBounds {R : ℕ+} {q B x a j : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4*E+3*E₀ ≤ 3*D) (power : x^2 ≤ B^3) (hprod : x < (B+1)*(B+1)) (hcap : x < 43^(terms+1))
    {bin : ℕ → ℕ} (good : binGood R B bin)
    (jl : (j:ℝ)/((R : ℕ) : ℝ) ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/((R : ℕ) : ℝ)) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d:ℝ)*mainTerm B x d
    let err := ((active q B x).card:ℝ)*(D*Real.log x)
    ShortMass.bound R false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ ShortMass.bound R true q B bin a j + center + err + 13*Real.log x := by
  intro center err
  have hb := ShortMass.short_mass_bounds (q:=q) (c:=a) hB hx good jl jh
  let f := (range (x+1)).filter (fun n => (Nat.mod n q) = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := AP3361.longSum hq ha hc den hB hx hE ep he hD power
  have heq : mass B q a x = (∑ n ∈ f,short B n)+(∑ n ∈ f,long B n) := by
    unfold mass f
    rw [mod_of_lt ha,Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [mod_of_lt ha] at hb
  change ShortMass.bound R false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ ShortMass.bound R true q B bin a j at hb
  change |(∑ n ∈ f,long B n)-center| ≤ err at hmu
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,hb.1,le1],by linarith only [hm.2,hb.2,le2]⟩

def fac (q : ℕ) := Center.F * primeDen q
def den (R : ℕ+) (q : ℕ) := 840 * (R : ℕ) * fac q

def enclosure (q j nz : ℕ) (s c : Box) : Box :=
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let d : ℤ := allowance q
  ⟨f*s.lo + 840*h*c.lo - 840*f*nz*d*(j+1),
   f*s.hi + 840*h*c.hi + 840*f*(nz*d+13)*(j+1)⟩

noncomputable def box (r : ℕ+) (q a x : ℕ) : Box :=
  let j := logBin r x
  enclosure q j (active q cap x).card (ShortInt.shortBox r q cap a j) (unitCenter r q cap x)

theorem sound (R : ℕ+) {q a x : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (ha : a < q) (hc : a.Coprime q) (xl : 3 ≤ x) (xu : x ≤ 11001000000000) :
    Contains (box R q a x) ((den R q : ℝ) * psi q a x) := by
  have hq : 0 < q := by omega
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have hD := budget q h3 h51 hp
  have hlog := logBin_bounds R (n:=x) (by omega)
  have power := (Nat.pow_le_pow_left xu 2).trans (by decide : (11001000000000:ℕ)^2 ≤ cap^3)
  have h := sharpUnitBounds (q:=q) (a:=a) (B:=cap) (x:=x) (j:=logBin R x)
    hq ha hc (primeDensity q h3 h51 hp) (by decide) (by omega)
    hD.1 (primeEndpoint q h3 h51 hp) hD.2.1 hD.2.2.1 power (xu.trans_lt (by decide)) (xu.trans_lt (by decide))
    (logBin_good R cap) hlog.1 hlog.2
  have cc := unitCenter_ok R (q := q) (by decide : 0 < cap) xl
  have ss := ShortInt.endpoints R q cap a (logBin R x)
  have rden : (den R q : ℝ) = 840*((R : ℕ) : ℝ)*(fac q : ℝ) := by simp [den]
  have hpos : (0 : ℝ) < primeDen q := by exact_mod_cast hD.2.2.2
  have rc : (den R q : ℝ)*primeRho q = 840*(Rank.numerator : ℝ)*((Center.F : ℝ)*(R : ℕ)) := by
    rw [rden]
    unfold fac primeRho
    push_cast
    field_simp
  have upperLog : ((R : ℕ) : ℝ)*Real.log x ≤ (logBin R x : ℝ)+1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hr).1 hlog.2).le
  have bounds := @PrimePowerAP.NodeCertificate.clear_den (fac q : ℝ) (den R q : ℝ) (R : ℕ) Center.F Rank.numerator
    (primeRho q) ((active q cap x).card : ℝ) (allowance q : ℝ) ((logBin R x : ℝ)+1)
    (Real.log x) (∑ d ∈ unitDivs q cap x, (μ d : ℝ)*mainTerm cap x d)
    _ _ _ _ _ _ (psi q a x) hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc upperLog ss.1 ss.2 cc.1 cc.2 h.1 h.2
  simpa only [box, enclosure, Contains, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using bounds

end AP3361.PrimeBox
end
end

section
namespace AP3361.PrimeBox

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.FiniteBand
open private PrimePowerAP.CellCheck.compare_bounds
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck

open private PrimePowerAP.Mesh.bracket
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

def checked (R : ℕ+) (q a l u : ℕ) : Prop :=
  3 ≤ l ∧ l ≤ u ∧ u ≤ 11001000000000 ∧
    CellCheck.test q.totient (den R q) (R : ℕ) (logBin R u) l u
      (box R q a l).lo (box R q a u).hi = true

theorem fromCell {R : ℕ+} {q a n l u : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (ha : a < q) (hc : a.Coprime q) (hln : l ≤ n) (hnu : n ≤ u)
    (ok : checked R q a l u) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  obtain ⟨hl, hgap, hu, test⟩ := ok
  have ll := (sound R h3 h51 hp ha hc hl (hgap.trans hu)).1
  have uu := (sound R h3 h51 hp ha hc (hl.trans hgap) hu).2
  have tp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have rp : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have dp : (0 : ℝ) < den R q := by
    have hq := (budget q h3 h51 hp).2.2.2
    unfold den fac Center.F
    positivity
  let j := logBin R u
  have cp : (0 : ℝ) < 3361 * ((j : ℝ) + 1) := by positivity
  have lp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have lg : ((R : ℕ) : ℝ) * Real.log u ≤ (j : ℝ) + 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ rp).mp (logBin_bounds R (n := u) (by omega)).2).le
  have bd : (l : ℝ) * (R : ℕ) / (3361 * ((j : ℝ) + 1)) ≤ (l : ℝ) / (3361 * Real.log u) := by
    apply (div_le_div_iff₀ cp (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg l)]
  have tt := of_decide_eq_true test
  have tl : ((u : ℝ) * den R q - (q.totient : ℝ) * (box R q a l).lo) * (3361 * ((j : ℝ)+1)) ≤
      (den R q : ℝ) * q.totient * l * (R : ℕ) := by exact_mod_cast tt.1
  have tu : ((q.totient : ℝ) * (box R q a u).hi - (l : ℝ) * den R q) * (3361 * ((j : ℝ)+1)) ≤
      (den R q : ℝ) * q.totient * l * (R : ℕ) := by exact_mod_cast tt.2
  obtain ⟨lo, hi⟩ := PrimePowerAP.CellCheck.compare_bounds tp dp cp ll uu tl tu
  exact interpolate 3361 (by norm_num) q a l n u (by omega) hln hnu
    ((sub_le_sub_left bd _).trans lo) (hi.trans (add_le_add_right bd _))

theorem fromGrid {R : ℕ+} {q a n stop : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) (hu : n ≤ stop)
    (g : ℕ → ℕ) (k : ℕ) (hkpos : 0 < k) (hg : g 0 ≤ 10 ^ 12) (hk : stop ≤ g k)
    (cells : ∀ i < k, checked R q a (g i) (g (i+1))) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  obtain ⟨i, hi, hl, hr⟩ := PrimePowerAP.Mesh.bracket g n k hkpos (hg.trans hn) (hu.trans hk)
  exact fromCell h3 h51 hp ha hc hl hr (cells i hi)

end AP3361.PrimeBox
end

namespace AP3361.PrimeRegisters

open Finset PrimePowerAP PrimePowerAP.Boxes PrimePowerAP.BinTransfer
open PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.LogShort
open PrimePowerAP.Registers (Reg empty update no_change dividers refState centerUse)
open private PrimePowerAP.Registers.addTerm
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeCertificate
open scoped ArithmeticFunction.Moebius

def weight (q d : ℕ) : ℤ :=
  if d.Coprime wheel ∧ d.Coprime q then μ d else 0

def units (q n : ℕ) := (dividers n).filter fun d => d.Coprime q

noncomputable def state (R : ℕ+) (q n : ℕ) : Reg :=
  refState R (units q n)

theorem state_zero (R : ℕ+) (q : ℕ) : state R q 0 = empty := by
  simp [state, units, dividers, refState, empty, Center.invBox, Center.logBox, Center.total, Boxes.sum]

theorem state_succ (R : ℕ+) (q n : ℕ) :
    state R q (n+1) = update (state R q n) (weight q (n+1)) (logBin R (n+1)) (n+1) := by
  have upto : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext d
    simp only [mem_Icc, mem_insert]
    omega
  have fresh : n+1 ∉ units q n := by simp [units, dividers]
  unfold state weight
  split_ifs with h
  · have e : units q (n+1) = insert (n+1) (units q n) := by
      simp only [units, dividers, filter_filter]
      rw [upto, filter_insert, ite_eq_left h]
    rw [e, PrimePowerAP.Registers.addTerm R fresh]
  · have e : units q (n+1) = units q n := by
      simp only [units, dividers, filter_filter]
      rw [upto, filter_insert, ite_eq_right h]
    rw [e, no_change]

def pin (seed n j : ℕ) : Bool :=
  let l := quick seed j
  let u := quick seed (j+1)
  exactEdge l && exactEdge u && Nat.ble (up l.1) n && Nat.blt n (up u.1)

theorem pin_sound {R : ℕ+} {seed n j : ℕ} (hs : Covers R 1 (unit seed)) (hn : 0 < n)
    (h : pin seed n j = true) : logBin R n = j := by
  apply Mesh.pins_sound hs hn
  simp only [pin, quick_eq, Bool.and_eq_true_iff, Nat.ble_eq, Nat.blt_eq] at h
  simpa only [Mesh.pins, Bool.and_eq_true_iff, decide_eq_true_eq] using h

def step (q seed : ℕ) (data : ℕ → Reg) (logs : ℕ → ℕ) (d : ℕ) : Bool :=
  let m := weight q d
  if m = 0 then decide (data d = data (d-1))
  else pin seed d (logs d) && decide (data d = update (data (d-1)) m (logs d) d)

theorem step_ok {R : ℕ+} {q seed n : ℕ} {data : ℕ → Reg} {logs : ℕ → ℕ}
    (hs : Covers R 1 (unit seed)) (h : step q seed data logs (n+1) = true)
    (prev : data n = state R q n) : data (n+1) = state R q (n+1) := by
  rw [state_succ, ← prev]
  by_cases hz : weight q (n+1) = 0
  · rw [hz, no_change]
    simpa only [step, hz, ite_true, Nat.add_sub_cancel, decide_eq_true_eq] using h
  · simp only [step, hz, ite_false, Bool.and_eq_true_iff, decide_eq_true_eq, Nat.add_sub_cancel] at h
    rw [pin_sound hs (Nat.succ_pos _) h.1]
    exact h.2

def batch (q seed : ℕ) (data : ℕ → Reg) (logs : ℕ → ℕ) (start count : ℕ) : Bool :=
  (List.range count).all fun i => step q seed data logs (start+i+1)

abbrev Valid (q seed : ℕ) (data : ℕ → Reg) (logs : ℕ → ℕ) (start count : ℕ) :=
  ∀ i : ℕ, start ≤ i → i < start + count → step q seed data logs (i+1) = true

theorem batch_ok {q seed s n : ℕ} {data : ℕ → Reg} {logs : ℕ → ℕ}
    (h : batch q seed data logs s n = true) : Valid q seed data logs s n := by
  intro i lo hi
  have hi' := List.all_eq_true.mp h (i-s) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using hi'

theorem append {q seed s l r : ℕ} {data : ℕ → Reg} {logs : ℕ → ℕ}
    (a : Valid q seed data logs s l) (b : Valid q seed data logs (s+l) r) :
    Valid q seed data logs s (l+r) := by
  intro i lo hi
  by_cases h : i < s+l
  · exact a i lo h
  · exact b i (by omega) (by omega)

structure Table (R : ℕ+) (q limit : ℕ) where
  data : ℕ → Reg
  correct : ∀ n ≤ limit, data n = state R q n

def checkedTable {R : ℕ+} {q seed limit : ℕ} (hs : Covers R 1 (unit seed))
    (data : ℕ → Reg) (logs : ℕ → ℕ) (z : data 0 = empty)
    (valid : Valid q seed data logs 0 limit) : Table R q limit where
  data := data
  correct n hn := by
    induction n with
    | zero => exact z.trans (state_zero R q).symm
    | succ n ih => exact step_ok hs (valid n (Nat.zero_le _) (by omega)) (ih (by omega))

theorem units_eq {q : ℕ} (hq : q ∣ wheel) (n : ℕ) : units q n = dividers n := by
  exact Finset.filter_true_of_mem fun _ hd => (mem_filter.mp hd).2.coprime_dvd_right hq

/-- Moduli dividing the wheel share all entries at a fixed logarithmic resolution. -/
def Table.transfer {R : ℕ+} {q r limit : ℕ} (t : Table R q limit)
    (hq : q ∣ wheel) (hr : r ∣ wheel) : Table R r limit where
  data := t.data
  correct n hn := by
    rw [t.correct n hn, state, state, units_eq hq, units_eq hr]

theorem Table.center_use {R : ℕ+} {q limit B x j jb : ℕ} (t : Table R q limit)
    (h : x / B ≤ limit) (hj : logBin R x = j) (hb : logBin R B = jb) :
    centerUse R B x j jb (t.data (x / B)) = PrimeBox.unitCenter R q B x := by
  rw [t.correct _ h, ← hj, ← hb]
  rfl

theorem Table.nz_use {R : ℕ+} {q limit B x : ℕ} (t : Table R q limit) (h : x / B ≤ limit) :
    (t.data (x / B)).nz = (PrimeBox.active q B x).card := by
  rw [t.correct _ h]
  rfl

open PrimeBox in
def staticPart {R : ℕ+} {q limit : ℕ} (t : Table R q limit) (x j jb : ℕ) : Box :=
  let s := t.data (x / cap)
  enclosure q j s.nz ⟨0, 0⟩ (centerUse R cap x j jb s)

open PrimeBox in
theorem splitBox {R : ℕ+} {q limit a x j jb : ℕ} (t : Table R q limit)
    (h : x / cap ≤ limit) (hj : logBin R x = j) (hb : logBin R cap = jb) :
    (box R q a x).lo = (fac q : ℤ) * (ShortInt.shortBox R q cap a j).lo + (staticPart t x j jb).lo ∧
    (box R q a x).hi = (fac q : ℤ) * (ShortInt.shortBox R q cap a j).hi + (staticPart t x j jb).hi := by
  unfold PrimeBox.box staticPart
  simp only [hj, t.center_use h hj hb, t.nz_use h]
  simp only [enclosure, mul_zero, zero_add]
  constructor <;> ring

end AP3361.PrimeRegisters
