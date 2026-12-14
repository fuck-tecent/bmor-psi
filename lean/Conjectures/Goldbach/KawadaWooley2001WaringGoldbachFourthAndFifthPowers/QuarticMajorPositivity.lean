import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.LogEstimates
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMajorArcs
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.SeriesPositivity

namespace KawadaQuarticMajorArcs
open Finset Filter KawadaQuarticIntegral KawadaQuarticTail KawadaQuarticInversion
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def indexExponent : Fin 14 → ℝ := Fin.cons 1 exponent

theorem exponent_bounds (i : Fin 14) : 1/4 ≤ indexExponent i ∧ indexExponent i ≤ 1 := by
  refine Fin.cases (by norm_num [indexExponent]) (fun j => ?_) i
  simp only [indexExponent, Fin.cons_succ]
  unfold exponent
  split_ifs <;> norm_num

theorem scales_eq (P : ℝ) (i : Fin 14) :
    fourteenScales P i = P ^ indexExponent i := by
  exact Fin.cases (by simp [fourteenScales,indexExponent]) (fun _ => rfl) i

set_option maxRecDepth 32768 in
private theorem point_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ i : Fin 14,
      ∀ q ∈ majorArcDenoms ((Real.log P)^2000), ∀ a : ℕ, ∀ β : ℝ,
        |β| ≤ (Real.log P)^2000/P^4 →
        ‖primeBlock (fourteenScales P i) ((a : ℝ)/q + β) -
          gauss q a * dyadicIntegral (fourteenScales P i) β‖ ≤
          C * fourteenScales P i / ((Real.log P)^2000)^5 := by
  obtain ⟨C,hC,hAP⟩ := KawadaWooley.polylog_prime_arc 3 2001 10000
  have hAll : ∀ᶠ P : ℝ in atTop, ∀ i : Fin 14, ∀ q a : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (P^indexExponent i))^2001 → ∀ β : ℝ,
      |β| *(P^indexExponent i)^4 ≤ (Real.log (P^indexExponent i))^2001 →
      ‖(∑ n ∈ KawadaWooley.primeDyadic (P^indexExponent i),
          KawadaWooley.oscillation 3 ((a : ℝ)/q+β) n) -
        KawadaGauss.unitGauss 4 q a / (q.totient : ℂ) * KawadaWooley.modelIntegral 3 (P^indexExponent i) β‖ *
        (Real.log (P^indexExponent i))^10000 ≤ C*(P^indexExponent i) := by
    apply Filter.eventually_all.mpr
    exact fun i => (tendsto_rpow_atTop (by linarith [(exponent_bounds i).1] : 0 < indexExponent i)).eventually hAP
  refine ⟨4^10000*C,by positivity,?_⟩
  filter_upwards [hAll,eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*4^2000 : ℝ))] with P hAll hP hL i q hq a β hβ
  let R := P^indexExponent i
  have hP0 := zero_lt_one.trans_le hP
  have hi := exponent_bounds i
  have hR0 : 0 < R := Real.rpow_pos_of_pos hP0 _
  have hRP : R ≤ P := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hP hi.2)
  have hLP : 0 ≤ Real.log P := Real.log_nonneg hP
  have hLR : Real.log R = indexExponent i * Real.log P := Real.log_rpow hP0 _
  have hLR0 : 0 ≤ Real.log R := by rw [hLR]; exact mul_nonneg (by linarith [hi.1]) hLP
  have hcompare : Real.log P ≤ 4*Real.log R := by
    rw [hLR]
    nlinarith only [mul_le_mul_of_nonneg_right hi.1 hLP]
  have hh : (Real.log P)^2000 ≤ (Real.log R)^2001 := by
    calc
      _ ≤ (4*Real.log R)^2000 := pow_le_pow_left₀ hLP hcompare _
      _ ≤ _ := by
        rw [mul_pow,pow_succ (Real.log R) 2000,mul_comm]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hLR0 _)
        exact (le_of_mul_le_mul_left (hL.trans hcompare) (by norm_num : (0:ℝ)<4))
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have hq' : (q : ℝ) ≤ (Real.log P)^2000 := (Nat.cast_le.mpr hq2).trans (Nat.floor_le (by positivity))
  have hβ' : |β| *R^4 ≤ (Real.log R)^2001 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le hRP 4) (abs_nonneg β)).trans
      (((le_div_iff₀ (pow_pos hP0 _)).mp hβ).trans hh)
  have h := hAll i q a hq1 (hq'.trans hh) β hβ'
  rw [scales_eq,primeBlock_eq_sum,dyadic_eq_model,gauss]
  let A := ‖(∑ n ∈ KawadaWooley.primeDyadic R, KawadaWooley.oscillation 3 ((a : ℝ)/q+β) n) -
      KawadaGauss.unitGauss 4 q a / (q.totient : ℂ) * KawadaWooley.modelIntegral 3 R β‖
  have hA : 0 ≤ A := norm_nonneg _
  change A* (Real.log R)^10000 ≤ C*R at h
  change A ≤ _ / _
  have hLP' : 0 < Real.log P := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4*4^2000) hL
  rw [le_div_iff₀ (by positivity),← pow_mul, show (2000*5 : ℕ) = 10000 by decide]
  have hlogPow := pow_le_pow_left₀ hLP hcompare 10000
  rw [mul_pow] at hlogPow
  calc
    A*(Real.log P)^10000 ≤ A*(4^10000*(Real.log R)^10000) := by exact mul_le_mul_of_nonneg_left hlogPow hA
    _ = 4^10000*(A*(Real.log R)^10000) := mul_left_comm A _ _
    _ ≤ _ := by simpa [mul_assoc,R] using mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4^10000 by positivity)

private theorem term_im_zero (k s n q : ℕ) : (KawadaGauss.singularTerm k s q n).im = 0 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq : q=0
    · simp [hq,KawadaGauss.singularTerm]
    have : NeZero q := ⟨hq⟩
    have he := congrArg Complex.im (KawadaGauss.sum_divisors_singularTerm k s (q := q) n)
    rw [Complex.im_sum] at he
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_im] at he
    have hm : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hq⟩
    rw [← add_sum_erase _ _ hm] at he
    have hz : ∑ x ∈ q.divisors.erase q, (KawadaGauss.singularTerm k s x n).im = 0 :=
      sum_eq_zero fun x hx => ih x (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.mem_divisors.mp (mem_erase.mp hx).2).1) (mem_erase.mp hx).1)
    simpa [hz] using he

set_option maxRecDepth 32768 in
theorem paper_arc_sizes : ∀ᶠ P : ℝ in atTop,
    let L := (Real.log P)^2000
    1 ≤ L ∧ 2*L^2 < P^4/L := by
  have ht : Tendsto (fun P : ℝ => (Real.log P)^2000) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2000 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ)),
    KawadaWooley.eventual_log_power_le_sqrt 6000,eventually_ge_atTop (256 : ℝ)] with P hL1 hpow hP
  let L := (Real.log P)^2000
  change 1 ≤ L at hL1
  have hL : 0 < L := zero_lt_one.trans_le hL1
  refine ⟨hL1,?_⟩
  apply (lt_div_iff₀ hL).mpr
  have hL3 : L^2*L ≤ Real.sqrt P := by
    rw [← pow_succ, show L^3 = (Real.log P)^(2000*3 : ℕ) from (pow_mul _ _ _).symm]
    exact hpow
  have hroot : Real.sqrt P ≤ P := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hlarge : 2*P < P^4 := by
    calc
      2*P < P*P := (mul_lt_mul_of_pos_right (by linarith) (by linarith))
      _ = P^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)
  linarith only [hL3.trans hroot,hlarge]

set_option maxRecDepth 32768 in
/-- The fourteen-prime major arcs have a positive contribution of the paper's main order. -/
theorem prime_major_arcs_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℝ in atTop, ∀ n : ℕ,
      (n : ℝ) = (2*P)^4 → (n : ℤ) ≡ 14 [ZMOD 240] →
      c * mainScale P ≤ (majorArcIntegralFixed (primeIntegrand P n)
        ((Real.log P)^2000) (P^4 / (Real.log P)^2000)).re := by
  obtain ⟨C,hC,hpoint⟩ := point_bound
  obtain ⟨d,hd,hs⟩ := KawadaGauss.PowerCase.quartic.truncated_series_uniform_lower
  let c := d/(4*64^14)
  have hc : 0 < c := div_pos hd (by positivity)
  let K := (28*2^14)*C
  have hLtop : Tendsto (fun P : ℝ => (Real.log P)^2000) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2000 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [hpoint, (tendsto_nat_floor_atTop.comp hLtop).eventually hs,
      paper_truncated_lower, hLtop.eventually (eventually_ge_atTop (K/c)),
      paper_arc_sizes, eventually_ge_atTop (256 : ℝ)]
      with P hpoint hs hT hK hsize hP n hn hnmod
  let L := (Real.log P)^2000
  obtain ⟨hL1,hsep⟩ := hsize
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let S := ∑ q ∈ majorArcDenoms L, KawadaGauss.singularTerm 4 14 q n
  let T := truncated P n L
  let M := majorArcIntegralFixed (primeIntegrand P n) L (P^4/L)
  have hdS : d ≤ S.re := hs n hnmod
  have hST : S.im = 0 := by
    simp only [S,Complex.im_sum,term_im_zero,sum_const_zero]
  have hmass := hT.1
  have hT' : mainScale P/(2*64^14) ≤ T.re := by simpa only [T,L,hn] using hT.2
  have hscale : 2*c*mainScale P ≤ (S*T).re := by
    rw [Complex.mul_re,hST,zero_mul,sub_zero]
    calc
      _ = d*(mainScale P/(2*64^14)) := by dsimp only [c]; ring
      _ ≤ _ := mul_le_mul hdS hT' (by positivity) (hd.trans_le hdS).le
  have he : ‖M-S*T‖ ≤ K*mainScale P/L :=
    finite_major_arc_paper_error n hP rfl hsep hC.le
      (fun i q hq a _ β hβ => hpoint i q hq a β hβ)
  have hK' : K ≤ c*L := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hK
  have he' : K*mainScale P/L ≤ c*mainScale P := by
    apply (div_le_iff₀ hL).mpr
    calc
      _ ≤ (c*L)*mainScale P := mul_le_mul_of_nonneg_right hK' hmass.le
      _ = _ := by ring
  have hre := Complex.re_le_norm (S*T-M)
  rw [Complex.sub_re,norm_sub_rev] at hre
  change c*mainScale P ≤ M.re
  linarith only [hre,he.trans he',hscale]

end
end KawadaQuarticMajorArcs
