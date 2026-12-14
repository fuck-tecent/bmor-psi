import Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieve

namespace Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux

open Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open OAI.Problem337 Finset Filter
noncomputable section

private theorem finite_upper_unshifted (N y z : ℕ) (hz : 1 ≤ z) :
    (((range N).filter fun t => (wheel y).Coprime (value 1 0 t)).card : ℝ) ≤
      N / GoldbachSelberg.denominator 2 (wheel y) z + (z : ℝ)^2 * (1+Real.log z)^4 := by
  let s := sieve N 1 0 y
  have hP := wheel_sq y
  have hf := wheel_factors y
  have hrem (d : ℕ) [NeZero d] (hd : d ∣ wheel y) :
      |s.rem d| ≤ goldbachSieveRootCount 2 d := by
    have sub := Nat.primeFactors_mono hd hP.ne_zero
    rw [hf] at sub
    have H := affine_discrepancy N 1 0 d (hP.squarefree_of_dvd hd)
      (fun q hq => (mem_split (sub hq)).2.2) (Nat.coprime_one_left d)
    dsimp only [s, sieve]
    rw [PrimePairSieve.imageSieve_rem, card_range, goldbachSieveDensity_apply]
    convert H using 2; ring
  have hh := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a ha b hb
    let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
    let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    have ha' : a ∣ wheel y := Nat.dvd_of_mem_divisors ha
    have hb' : b ∣ wheel y := Nat.dvd_of_mem_divisors hb
    apply (hrem _ (Nat.lcm_dvd ha' hb')).trans
    exact_mod_cast (goldbachSieveRootCount_lcm_le 2 a b).trans (Nat.mul_le_mul
      (goldbachSieveRootCount_le_two_pow 2 a (hP.squarefree_of_dvd ha'))
      (goldbachSieveRootCount_le_two_pow 2 b (hP.squarefree_of_dvd hb'))))
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator 2 (wheel y) z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  rw [hnorm] at hh
  dsimp only [s, sieve] at hh
  rw [PrimePairSieve.imageSieve_siftedSum] at hh
  simpa only [PrimePairSieve.imageSieve, card_range] using hh

def roughSet (x : ℕ) := (Ioc (x/2) x).filter fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac

theorem rough_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((roughSet x).card : ℝ) ≤ C*x/Real.log x := by
  let A := eulerConstant
  have hA : 0 < A := eulerConstant_pos
  have hMass := euler_lower
  obtain ⟨M,hM⟩ := eventually_atTop.1 CentralSelberg.scales
  have logEventually := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨L,hL⟩ := eventually_atTop.1 logEventually
  refine ⟨2*(384*A+72), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 40 (max M L))] with x hx
  let n := x+1
  have hx40 := (le_max_left 40 _).trans hx
  have hMn : M ≤ n := (le_max_left _ _).trans ((le_max_right 40 _).trans (hx.trans (Nat.le_succ x)))
  have hLn : L ≤ n := (le_max_right _ _).trans ((le_max_right 40 _).trans (hx.trans (Nat.le_succ x)))
  have hlog : 1 ≤ Real.log (n:ℝ) := hL n hLn
  have hxlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hlogx : Real.log (x:ℝ) ≤ 4*Real.log (n:ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast (show 0<x by omega) : 0 < (x:ℝ))
      (by exact_mod_cast (Nat.le_succ x) : (x:ℝ) ≤ n)
    linarith
  obtain ⟨y,hy,hny,herr⟩ := hM n hMn
  let z := y^8
  let E := (z:ℝ)^2*(1+Real.log (z:ℝ))^4
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega : 0<y)
  have hzlog : 0 ≤ Real.log (z:ℝ) := Real.log_nonneg (by exact_mod_cast hz)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have he2 : E * (Real.log n)^2 ≤ 18*n := by
    exact (mul_le_mul_of_nonneg_right (show E ≤ E+2*y from le_add_of_nonneg_right (by positivity)) (sq_nonneg _)).trans herr
  have he : E*Real.log n ≤ 18*n := (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact le_mul_of_one_le_right (by linarith only [hlog]) hlog : Real.log (n:ℝ) ≤ (Real.log n)^2) hE).trans he2
  have hE18 : E ≤ 18*n := (le_mul_of_one_le_right hE hlog).trans he
  have h16 : y^16 ≤ 18*n := by
    have hh : (y:ℝ)^16 ≤ E := by
      calc _ = (z:ℝ)^2 := by dsimp [z]; push_cast; ring
           _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith : 1≤1+Real.log (z:ℝ)))
    exact_mod_cast hh.trans hE18
  have hy0 : y ≤ Nat.nthRoot 5 (x^2) := by
    apply (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).2
    calc y^5 ≤ y^16 := Nat.pow_le_pow_right (by omega) (by decide)
         _ ≤ 18*n := h16
         _ ≤ x^2 := by dsimp [n]; nlinarith [Nat.mul_le_mul hx40 (show 1 ≤ x by omega)]
  let D := GoldbachSelberg.denominator 2 (wheel y) z
  have hD : 0<D := GoldbachSelberg.denominator_pos 2 _ (dvd_refl _) (wheel_sq y) hz
  have hret := split_retained 2 y (dvd_refl _) hy
  have hDA := (hMass y).trans (mul_le_mul_of_nonneg_left hret hA.le)
  have hxD : Real.log (x:ℝ) ≤ (384*A)*D := by
    dsimp only [D,z]
    linarith only [hDA,hny,hlogx]
  have main : ((n:ℝ)/D)*Real.log x ≤ (384*A)*n := by
    have H := mul_le_mul_of_nonneg_left hxD (show 0 ≤ (n:ℝ)/D by positivity)
    convert H using 1
    field_simp
  have err : E*Real.log x ≤ 72*n := by
    linarith only [he, mul_le_mul_of_nonneg_left hlogx hE]
  have sub : roughSet x ⊆ (range n).filter (fun t => (wheel y).Coprime (value 1 0 t)) := by
    intro t ht
    obtain ⟨ht,hfac⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp ht).2), ?_⟩
    rw [wheel, Nat.coprime_prod_left_iff]
    intro q hq
    apply (mem_split hq).1.coprime_iff_not_dvd.mpr
    intro hd
    have hm := Nat.minFac_le_of_dvd (mem_split hq).1.two_le hd
    simp only [value, one_mul, add_zero] at hm
    exact (not_lt_of_ge (mem_split hq).2.1) (hy0.trans_lt (hfac.trans_le hm))
  have hcard : ((roughSet x).card:ℝ) ≤ n/D+E :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (finite_upper_unshifted n y z hz)
  have hmid : ((roughSet x).card:ℝ)*Real.log x ≤ (384*A+72)*n := by
    nlinarith only [mul_le_mul_of_nonneg_right hcard hxlog.le,main,err]
  apply (le_div_iff₀ hxlog).2
  have hn2 : (n:ℝ) ≤ 2*x := by exact_mod_cast (show n ≤ 2*x by dsimp [n]; omega)
  nlinarith only [hmid, mul_le_mul_of_nonneg_left hn2 (by positivity : 0 ≤ 384*A+72)]

end
end Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux
