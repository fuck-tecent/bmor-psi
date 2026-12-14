import Mathlib.Data.Nat.ChineseRemainder
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle009
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle010
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle011
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle012
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle013

section
namespace SmoothPred

noncomputable section

open Filter
open scoped BigOperators Topology

def bandWidth (κ : ℝ) (x : ℕ) : ℝ := (Real.log (x : ℝ)) ^ κ

def localBands (κ : ℝ) (x : ℕ) : ℕ → Finset ℕ :=
  canonicalBand (bandWidth κ x)

private theorem tendsto_nat_log_atTop :
    Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_bandWidth_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (bandWidth κ) atTop atTop :=
  (tendsto_rpow_atTop hκ).comp tendsto_nat_log_atTop

theorem eventually_localBands_bounds {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (N : ℕ) :
    ∀ᶠ x : ℕ in atTop, PrimeBands (localBands κ x) ∧
      ∀ i ∈ Finset.range N, ∀ p ∈ localBands κ x i,
        2 < p ∧ (p : ℝ) ≤ (x : ℝ) ^ (1 / 64 : ℝ) / 2 ∧ p ^ 2 ≤ x := by
  have hslope : Tendsto (bandWidth (1 - κ)) atTop atTop :=
    tendsto_bandWidth_atTop (sub_pos.mpr hκ₁)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (tendsto_bandWidth_atTop hκ).eventually_ge_atTop (Real.log 2),
    tendsto_nat_log_atTop.eventually_ge_atTop (128 * Real.log 2),
    hslope.eventually_ge_atTop (256 * (16 : ℝ) ^ N)] with x hx hwidth hlog hs
  let L := Real.log (x : ℝ)
  have hx₁ : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx₀ : (0 : ℝ) < x := zero_lt_one.trans hx₁
  have hL : 0 < L := Real.log_pos hx₁
  have hw₀ : 0 < bandWidth κ x := Real.rpow_pos_of_pos hL _
  have hlog' : 128 * Real.log 2 ≤ L := hlog
  have hs' : 256 * (16 : ℝ) ^ N ≤ L ^ (1 - κ) := hs
  have hsize : 256 * (16 : ℝ) ^ N * L ^ κ ≤ L := by
    calc
      _ ≤ L ^ (1 - κ) * L ^ κ := mul_le_mul_of_nonneg_right hs' hw₀.le
      _ = L := by rw [← Real.rpow_add hL, show 1 - κ + κ = 1 by ring, Real.rpow_one]
  refine ⟨canonicalBand_primeBands hw₀, ?_⟩
  intro i hi p hp
  have hp' := mem_canonicalBand.mp (show p ∈ canonicalBand (bandWidth κ x) i from hp)
  have hp₂ : 2 < p := by
    have hLo : (2 : ℝ) ≤ Real.exp (canonicalBandScale (bandWidth κ x) i) := calc
      2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (hwidth.trans (le_canonicalBandScale hw₀.le i))
    exact_mod_cast hLo.trans_lt hp'.2.1
  have hpow : (16 : ℝ) ^ i ≤ (16 : ℝ) ^ N :=
    pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le
  have hparam : canonicalBandScale (bandWidth κ x) i ≤ (16 : ℝ) ^ N * L ^ κ :=
    mul_le_mul_of_nonneg_right hpow hw₀.le
  have hEnd : 2 * canonicalBandScale (bandWidth κ x) i ≤ L / 64 - Real.log 2 := by
    have ht := mul_le_mul_of_nonneg_left hparam (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [ht, hsize, hlog']
  have hExp : Real.exp (L / 64) = (x : ℝ) ^ (1 / 64 : ℝ) := by
    rw [Real.rpow_def_of_pos hx₀]
    congr 1
    dsimp [L]
    ring
  have hpUpper : (p : ℝ) ≤ (x : ℝ) ^ (1 / 64 : ℝ) / 2 := calc
    _ ≤ Real.exp (2 * canonicalBandScale (bandWidth κ x) i) := hp'.2.2
    _ ≤ Real.exp (L / 64 - Real.log 2) := Real.exp_le_exp.mpr hEnd
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), hExp]
  refine ⟨hp₂, hpUpper, ?_⟩
  have hHalf : ((x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (x : ℝ) := by
    rw [← Real.rpow_mul_natCast hx₀.le]
    norm_num
  have hpRoot : (p : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := calc
    _ ≤ (x : ℝ) ^ (1 / 64 : ℝ) / 2 := hpUpper
    _ ≤ (x : ℝ) ^ (1 / 64 : ℝ) := by
      have hxpow : 0 ≤ (x : ℝ) ^ (1 / 64 : ℝ) := Real.rpow_nonneg hx₀.le _
      linarith
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁.le (by norm_num)
  have hpSq : (p : ℝ) ^ 2 ≤ (x : ℝ) := by
    rw [← hHalf]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hpRoot _
  exact_mod_cast hpSq

private theorem localBands_reciprocalSquares_le {κ : ℝ} {x : ℕ} (N : ℕ)
    (hwidth : 0 ≤ bandWidth κ x)
    (hrecip : ∀ i : ℕ, (∑ p ∈ localBands κ x i, (p : ℝ)⁻¹) ≤ 2 * Real.log 2) :
    (∑ i ∈ Finset.range N, ∑ p ∈ localBands κ x i, ((p : ℝ) ^ 2)⁻¹) ≤
      (N : ℝ) * (2 * Real.log 2) * Real.exp (-bandWidth κ x) := by
  let w := bandWidth κ x
  have hband (i : ℕ) : (∑ p ∈ localBands κ x i, ((p : ℝ) ^ 2)⁻¹) ≤
      Real.exp (-w) * (2 * Real.log 2) := by
    calc
      _ ≤ ∑ p ∈ localBands κ x i, Real.exp (-w) * (p : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        have hLp := (mem_canonicalBand.mp (show p ∈ canonicalBand w i from hp)).2.1
        have hwp : Real.exp w ≤ (p : ℝ) :=
          (Real.exp_le_exp.mpr (le_canonicalBandScale hwidth i)).trans hLp.le
        have hinv : (p : ℝ)⁻¹ ≤ Real.exp (-w) := by
          rw [Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos w) hwp
        rw [← inv_pow, pow_two]
        exact mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr (Nat.cast_nonneg p))
      _ = Real.exp (-w) * (∑ p ∈ localBands κ x i, (p : ℝ)⁻¹) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrecip i) (Real.exp_nonneg _)
  calc
    _ ≤ ∑ _i ∈ Finset.range N, Real.exp (-w) * (2 * Real.log 2) :=
      Finset.sum_le_sum (fun i _ => hband i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

private theorem tendsto_log_mul_exp_neg_bandWidth {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℕ => Real.log (x : ℝ) * Real.exp (-bandWidth κ x)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero κ⁻¹ 1 zero_lt_one).comp
    (tendsto_bandWidth_atTop hκ)
  apply h.congr'
  filter_upwards [tendsto_nat_log_atTop.eventually_ge_atTop (0 : ℝ)] with x hx
  change (bandWidth κ x) ^ κ⁻¹ * Real.exp (-1 * bandWidth κ x) =
    Real.log (x : ℝ) * Real.exp (-bandWidth κ x)
  have hpower : (bandWidth κ x) ^ κ⁻¹ = Real.log (x : ℝ) := by
    unfold bandWidth
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ hκ.ne', Real.rpow_one]
  rw [hpower, neg_one_mul]

theorem eventually_localBands_squareCost_le {κ : ℝ} (hκ : 0 < κ) (_hκ₁ : κ < 1)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ X : ℕ, x ≤ X → X ≤ 2 * x →
      bandSquareCost (localBands κ x) (Finset.range N) X ≤ ε * (x : ℝ) := by
  let C := (N : ℝ) * (2 * Real.log 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdecay : Tendsto (fun x : ℕ => 4 * C * (Real.log (x : ℝ) * Real.exp (-bandWidth κ x)))
      atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => 4 * C) atTop (𝓝 (4 * C)) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul (tendsto_log_mul_exp_neg_bandWidth hκ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (tendsto_bandWidth_atTop hκ).eventually eventually_canonicalBand_reciprocals_upper,
    hdecay.eventually (gt_mem_nhds hε)] with x hx hrec hSmall X hxX hX
  have hSmall' : 4 * C * (Real.log (x : ℝ) * Real.exp (-bandWidth κ x)) < ε := hSmall
  have hTwoX : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have hxX' : (x : ℝ) ≤ X := by exact_mod_cast hxX
  have hX₀ : (0 : ℝ) < X := hx₀.trans_le hxX'
  have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
  have hlog2x : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hTwoX
  have hlogX₀ : 0 ≤ Real.log (X : ℝ) := hlogx.trans (Real.log_le_log hx₀ hxX')
  have hX' : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hX
  have hlogX : Real.log (X : ℝ) ≤ 2 * Real.log (x : ℝ) := calc
    _ ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log hX₀ hX'
    _ = Real.log 2 + Real.log (x : ℝ) := Real.log_mul (by norm_num) hx₀.ne'
    _ ≤ _ := by linarith
  have hwidth : 0 ≤ bandWidth κ x := Real.rpow_nonneg hlogx κ
  have hsq := localBands_reciprocalSquares_le N hwidth hrec
  have hprod : (X : ℝ) * Real.log (X : ℝ) ≤ 4 * (x : ℝ) * Real.log (x : ℝ) := by
    calc
      _ ≤ (2 * (x : ℝ)) * (2 * Real.log (x : ℝ)) :=
        mul_le_mul hX' hlogX hlogX₀ (by positivity)
      _ = _ := by ring
  unfold bandSquareCost
  calc
    _ ≤ ((X : ℝ) * Real.log (X : ℝ)) * (C * Real.exp (-bandWidth κ x)) :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hX₀.le hlogX₀)
    _ ≤ (4 * (x : ℝ) * Real.log (x : ℝ)) * (C * Real.exp (-bandWidth κ x)) :=
      mul_le_mul_of_nonneg_right hprod (mul_nonneg hC (Real.exp_nonneg _))
    _ = (4 * C * (Real.log (x : ℝ) * Real.exp (-bandWidth κ x))) * (x : ℝ) := by ring
    _ ≤ ε * (x : ℝ) := mul_le_mul_of_nonneg_right hSmall'.le hx₀.le

end

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical



structure BandSieveCongruences (S : Finset ℕ) (y m : ℕ) : Prop where
  pos : 0 < m
  even : 2 ∣ m
  selected : ∀ p ∈ S, p ∣ m + 1
  unselected : ∀ p ∈ y.primesLE, p ∉ S → p ∣ m

theorem exists_bandSieveCongruences {S : Finset ℕ} {y : ℕ}
    (hS : S ⊆ y.primesLE) (h2 : 2 ∉ S) :
    ∃ m, BandSieveCongruences S y m := by
  let U := (max y 2).primesLE
  let P := ∏ p ∈ U, p
  let a (p : ℕ) := if p ∈ S then p - 1 else 0
  have hprime (p : ℕ) (hp : p ∈ U) : p.Prime := Nat.prime_of_mem_primesLE hp
  have hU : y.primesLE ⊆ U := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (le_max_left y 2), hpr⟩
  have h2U : 2 ∈ U := Nat.mem_primesLE.mpr ⟨le_max_right y 2, Nat.prime_two⟩
  have hpair : (U : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hpq
    have hpp := hprime p hp
    have hqq := hprime q hq
    exact hpp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hpp hqq).mp h)
  let r := Nat.chineseRemainderOfFinset a id U (fun p hp => (hprime p hp).ne_zero) hpair
  let m : ℕ := (r : ℕ) + P
  have hmod (p : ℕ) (hp : p ∈ U) : m ≡ a p [MOD p] := by
    have hr : (r : ℕ) ≡ a p [MOD p] := r.property p hp
    have hP : P ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_prod_of_mem id hp)
    simpa only [m, add_zero] using hr.add hP
  have hzero (p : ℕ) (hp : p ∈ U) (hpS : p ∉ S) : p ∣ m :=
    Nat.modEq_zero_iff_dvd.mp (by simpa only [a, ite_eq_right hpS] using hmod p hp)
  refine ⟨m, ⟨?_, hzero 2 h2U h2, ?_, fun p hp => hzero p (hU hp)⟩⟩
  · have hP : 0 < P := Finset.prod_pos fun p hp => (hprime p hp).pos
    exact Nat.add_pos_right _ hP
  · intro p hp
    have hpU : p ∈ U := hU (hS hp)
    have hp1 : 1 ≤ p := (hprime p hpU).one_lt.le
    have hmod1 : m + 1 ≡ p [MOD p] := by
      simpa only [a, ite_eq_left hp, Nat.sub_add_cancel hp1] using (hmod p hpU).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hmod1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

theorem BandSieveCongruences.dvd_iff_notMem {S : Finset ℕ} {y m p : ℕ}
    (h : BandSieveCongruences S y m) (hp : p ∈ y.primesLE) :
    p ∣ m ↔ p ∉ S := by
  constructor
  · intro hpm hpS
    exact (Nat.prime_of_mem_primesLE hp).not_dvd_one
      ((Nat.dvd_add_iff_right hpm).mpr (h.selected p hpS))
  · exact h.unselected p hp

theorem BandSieveCongruences.rootCount {S : Finset ℕ} {y m p : ℕ} [NeZero p]
    (h : BandSieveCongruences S y m) (hp : p ∈ y.primesLE) :
    SmoothPred.rootCount m p = if p ∈ S then 2 else 1 := by
  rw [rootCount_prime m p (Nat.prime_of_mem_primesLE hp)]
  by_cases hpS : p ∈ S <;> simp [h.dvd_iff_notMem hp, hpS]



theorem dvd_sieveLinear_iff_dvd_pred {p m n : ℕ} (hn : 0 < n) (hm : p ∣ m + 1) :
    p ∣ m * n + 1 ↔ p ∣ n - 1 := by
  have hsum : p ∣ (m * n + 1) + (n - 1) := by
    have heq : (m * n + 1) + (n - 1) = (m + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      omega
    rw [heq]
    exact dvd_mul_of_dvd_left hm n
  constructor
  · intro hl
    exact (Nat.dvd_add_iff_right hl).mpr hsum
  · intro hr
    exact (Nat.dvd_add_iff_left hr).mpr hsum

theorem bandSieveCoprime_iff {S : Finset ℕ} {y m n : ℕ}
    (hS : S ⊆ y.primesLE) (hm : BandSieveCongruences S y m) (hn : 0 < n) :
    (n * (m * n + 1)).Coprime (∏ p ∈ y.primesLE, p) ↔
      (∀ p ∈ y.primesLE, ¬ p ∣ n) ∧ (∀ p ∈ S, ¬ p ∣ n - 1) := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp hpn
      have hnot := (Nat.prime_of_mem_primesLE hp).coprime_iff_not_dvd.mp (h p hp).symm
      exact hnot (dvd_mul_of_dvd_left hpn _)
    · intro p hp hpDiv
      have hnot := (Nat.prime_of_mem_primesLE (hS hp)).coprime_iff_not_dvd.mp (h p (hS hp)).symm
      have hpLin := (dvd_sieveLinear_iff_dvd_pred hn (hm.selected p hp)).mpr hpDiv
      exact hnot (dvd_mul_of_dvd_right hpLin n)
  · rintro ⟨hfirst, hsecond⟩ p hp
    have hpPrime := Nat.prime_of_mem_primesLE hp
    apply Nat.Coprime.symm
    apply hpPrime.coprime_iff_not_dvd.mpr
    intro hpDiv
    rcases hpPrime.dvd_mul.mp hpDiv with hpN | hpLin
    · exact hfirst p hp hpN
    · by_cases hpS : p ∈ S
      · exact hsecond p hpS ((dvd_sieveLinear_iff_dvd_pred hn (hm.selected p hpS)).mp hpLin)
      · have hmul : p ∣ m * n := dvd_mul_of_dvd_left (hm.unselected p hp hpS) n
        exact hpPrime.not_dvd_one ((Nat.dvd_add_iff_right hmul).mpr hpLin)

theorem bandSieveCoprime_of_prime {S : Finset ℕ} {y m n : ℕ}
    (hS : S ⊆ y.primesLE) (hm : BandSieveCongruences S y m) (hn : n.Prime) (hny : y < n)
    (havoid : ∀ p ∈ S, ¬ p ∣ n - 1) :
    (n * (m * n + 1)).Coprime (∏ p ∈ y.primesLE, p) := by
  apply (bandSieveCoprime_iff hS hm hn.pos).mpr
  refine ⟨?_, havoid⟩
  intro p hp hdiv
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
  have hlt : p < n := hle.trans_lt hny
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hprime hn).mp hdiv)

end

end SmoothPred

end


section
namespace SmoothPred.Sieve

noncomputable section

open scoped BigOperators Classical

private theorem band_local_mass {S : Finset ℕ} {m y p : ℕ}
    (hm : BandSieveCongruences S y m) (hp : p ∈ y.primesLE) :
    (1 - (p : ℝ)⁻¹)⁻¹ * (if p ∈ S then Real.exp (p : ℝ)⁻¹ else 1) ≤ 1 + wgt m p := by
  have hpPrime := Nat.prime_of_mem_primesLE hp
  have hdenom : 0 < 1 - rho m p := sub_pos.mpr (rho_bounds m hm.even p hpPrime).2
  have hw : 1 + wgt m p = (1 - rho m p)⁻¹ := by
    unfold wgt
    field_simp [hdenom.ne'] <;> ring
  by_cases hpS : p ∈ S
  · have hdiv : ¬ p ∣ m := fun h => (hm.dvd_iff_notMem hp).mp h hpS
    have hp₂ : 2 < p := lt_of_le_of_ne hpPrime.two_le (fun h => hdiv (h ▸ hm.even))
    let x : ℝ := p
    have hx₂ : 2 < x := by
      dsimp [x]
      exact_mod_cast hp₂
    have hx : 0 < x := by linarith
    have hxm : 0 < x - 1 := by linarith
    have hbase : 0 < 1 - x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    have hextra : 0 < 1 - (x - 1)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    have hexp : Real.exp x⁻¹ ≤ (1 - (x - 1)⁻¹)⁻¹ := by
      have hlog := Real.log_le_sub_one_of_pos hextra
      have hinv : x⁻¹ ≤ (x - 1)⁻¹ := inv_anti₀ hxm (by linarith)
      rw [← Real.exp_log (inv_pos.mpr hextra), Real.exp_le_exp, Real.log_inv]
      linarith only [hlog, hinv]
    simp only [ite_eq_left hpS]
    rw [hw, rho, nu_prime m p hpPrime, ite_eq_right hdiv]
    change (1 - x⁻¹)⁻¹ * Real.exp x⁻¹ ≤ (1 - 2 / x)⁻¹
    calc
      _ ≤ (1 - x⁻¹)⁻¹ * (1 - (x - 1)⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hbase.le)
      _ = _ := by
        have hbaseQ : 1 - x⁻¹ = (x - 1) / x := by
          rw [sub_div, div_self hx.ne', one_div]
        have hextraQ : 1 - (x - 1)⁻¹ = (x - 2) / (x - 1) := by
          rw [show x - 2 = (x - 1) - 1 by ring, sub_div, div_self hxm.ne', one_div]
        have htotalQ : 1 - 2 / x = (x - 2) / x := by
          rw [sub_div, div_self hx.ne']
        simp only [hbaseQ, hextraQ, htotalQ, inv_div]
        exact div_mul_div_cancel₀ hxm.ne'
  · have hdiv : p ∣ m := (hm.dvd_iff_notMem hp).mpr hpS
    rw [ite_eq_right hpS, mul_one, hw, rho, nu_prime m p hpPrime, ite_eq_left hdiv, one_div]

theorem band_mass {S : Finset ℕ} {m y : ℕ}
    (hS : S ⊆ y.primesLE) (hm : BandSieveCongruences S y m) :
    Real.log ((y : ℝ) + 1) * Real.exp (∑ p ∈ S, (p : ℝ)⁻¹) ≤ mass m y := by
  have hprod : Real.exp (∑ p ∈ S, (p : ℝ)⁻¹) =
      ∏ p ∈ y.primesLE, if p ∈ S then Real.exp (p : ℝ)⁻¹ else 1 := by
    rw [Real.exp_sum]
    calc
      _ = ∏ p ∈ S, if p ∈ S then Real.exp (p : ℝ)⁻¹ else 1 := by
        exact Finset.prod_congr rfl (fun p hp => (ite_eq_left hp).symm)
      _ = _ := Finset.prod_subset hS (fun p _ hpS => ite_eq_right hpS)
  calc
    _ ≤ (∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) * Real.exp (∑ p ∈ S, (p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right (harmonic_product y) (Real.exp_nonneg _)
    _ = ∏ p ∈ y.primesLE,
        (1 - (p : ℝ)⁻¹)⁻¹ * (if p ∈ S then Real.exp (p : ℝ)⁻¹ else 1) := by
      rw [hprod, Finset.prod_mul_distrib]
    _ ≤ mass m y := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
        have hbase := inv_nonneg.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)).le
        exact mul_nonneg hbase (by split <;> positivity)
      · intro p hp
        exact band_local_mass hm hp

theorem band_denominator {S : Finset ℕ} {m y : ℕ} (hS : S ⊆ y.primesLE)
    (hm : BandSieveCongruences S y m) (hy : 2 ≤ y) :
    Real.log ((y : ℝ) + 1) * Real.exp (∑ p ∈ S, (p : ℝ)⁻¹) ≤
      2 * denominator m (primorial y) (y ^ 8) :=
  (band_mass hS hm).trans (retained m y hm.even hy)

end

end SmoothPred.Sieve

end


section
namespace SmoothPred

open Filter

private theorem eventually_sqrt_le_local_scale :
    ∀ᶠ Y : ℝ in atTop, Real.sqrt Y ≤ Y / (Real.log Y) ^ (2 : ℕ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with Y hsmallY hY
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hpow : (Real.log Y) ^ (2 : ℕ) ≤ Y ^ (1 / 2 : ℝ) := by
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log Y)),
      Real.norm_of_nonneg (Real.rpow_nonneg hYpos.le (1 / 2 : ℝ)), one_mul] using hsmallY
  have hsqrt : (Real.log Y) ^ (2 : ℕ) ≤ Real.sqrt Y := by
    simpa only [Real.sqrt_eq_rpow] using hpow
  apply (le_div_iff₀ (pow_pos (Real.log_pos hY) 2)).mpr
  calc
    Real.sqrt Y * (Real.log Y) ^ (2 : ℕ) ≤ Real.sqrt Y * Real.sqrt Y :=
      mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg Y)
    _ = Y := Real.mul_self_sqrt hYpos.le


theorem tendsto_local_scale_atTop :
    Tendsto (fun Y : ℝ => Y / (Real.log Y) ^ (2 : ℕ)) atTop atTop :=
  tendsto_atTop_mono' _ eventually_sqrt_le_local_scale Real.tendsto_sqrt_atTop


theorem eventually_uniform_local_scale {P : ℝ → Prop} (hP : ∀ᶠ x in atTop, P x) :
    ∀ᶠ Y : ℝ in atTop, ∀ x : ℝ, Y / (Real.log Y) ^ (2 : ℕ) ≤ x → P x := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hP
  filter_upwards [tendsto_local_scale_atTop.eventually_ge_atTop K] with Y hY
  intro x hx
  exact hK x (hY.trans hx)


theorem eventually_local_log_bounds :
    ∀ᶠ Y : ℝ in atTop, ∀ x : ℝ, Y / (Real.log Y) ^ (2 : ℕ) ≤ x → x ≤ Y →
      0 < x ∧ 1 ≤ Real.log x ∧ Real.log x ≤ Real.log Y ∧
        Real.log Y ≤ 2 * Real.log x ∧ Y / x ≤ (Real.log Y) ^ (2 : ℕ) := by
  filter_upwards [eventually_sqrt_le_local_scale,
    eventually_uniform_local_scale (eventually_ge_atTop (Real.exp 1))] with Y hsqrt hexp
  intro x hxl hxY
  have hex := hexp x hxl
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hex
  have hYpos : 0 < Y := hxpos.trans_le hxY
  have hlogx : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hex
  have hlogXY : Real.log x ≤ Real.log Y := Real.log_le_log hxpos hxY
  have hlogYpos : 0 < Real.log Y := zero_lt_one.trans_le (hlogx.trans hlogXY)
  have hYsq : Y ≤ x ^ (2 : ℕ) := by
    calc
      Y = (Real.sqrt Y) ^ (2 : ℕ) := (Real.sq_sqrt hYpos.le).symm
      _ ≤ x ^ (2 : ℕ) := pow_le_pow_left₀ (Real.sqrt_nonneg Y) (hsqrt.trans hxl) 2
  have hlogY : Real.log Y ≤ 2 * Real.log x := by
    calc
      Real.log Y ≤ Real.log (x ^ (2 : ℕ)) := Real.log_le_log hYpos hYsq
      _ = 2 * Real.log x := by norm_num [Real.log_pow]
  have hscale : Y / x ≤ (Real.log Y) ^ (2 : ℕ) := by
    rw [div_le_iff₀ hxpos, mul_comm ((Real.log Y) ^ (2 : ℕ)) x]
    exact (div_le_iff₀ (pow_pos hlogYpos 2)).mp hxl
  exact ⟨hxpos, hlogx, hlogXY, hlogY, hscale⟩

private theorem eventually_local_dirichlet_scales {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ A ≤ Real.exp ((Real.log x) ^ (1 / 20 : ℝ)) ∧
        2 * Real.exp ((Real.log x) ^ (1 / 20 : ℝ)) ≤ x := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).bound
    (one_div_pos.mpr hApos)
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
    Real.tendsto_log_atTop.eventually_ge_atTop 4, eventually_gt_atTop (0 : ℝ)]
    with x hgrowth hL4 hx
  let L := Real.log x
  have hL4' : 4 ≤ L := hL4
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  change ‖Real.log L‖ ≤ (1 / A) * ‖L ^ (1 / 20 : ℝ)‖ at hgrowth
  have hlog : Real.log L ≤ L ^ (1 / 20 : ℝ) / A := by
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le (1 / 20 : ℝ)), one_div_mul_eq_div]
      using hgrowth
  change L ^ A ≤ Real.exp (L ^ (1 / 20 : ℝ)) ∧
    2 * Real.exp (L ^ (1 / 20 : ℝ)) ≤ x
  constructor
  · rw [Real.rpow_def_of_pos hLpos]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hApos).mp hlog)
  · have hroot : Real.sqrt L ≤ L / 2 := by
      apply (Real.sqrt_le_left (by positivity : 0 ≤ L / 2)).mpr
      nlinarith [mul_nonneg hLpos.le (sub_nonneg.mpr hL4')]
    have hpower : L ^ (1 / 20 : ℝ) ≤ L / 2 := by
      calc
        L ^ (1 / 20 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
        _ ≤ L / 2 := hroot
    have htwo : (2 : ℝ) ≤ Real.exp (L / 2) := by
      linarith [Real.add_one_le_exp (L / 2)]
    calc
      2 * Real.exp (L ^ (1 / 20 : ℝ)) ≤ 2 * Real.exp (L / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpower) (by norm_num)
      _ ≤ Real.exp (L / 2) * Real.exp (L / 2) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos (L / 2)).le
      _ = x := by
        rw [← Real.exp_add, show L / 2 + L / 2 = L by ring]
        exact Real.exp_log hx


theorem eventually_log_frequency_cover {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ Y : ℝ in atTop, ∀ x : ℝ, Y / (Real.log Y) ^ (2 : ℕ) ≤ x → x ≤ Y → ∀ a : ℝ,
      let B := (Real.log x) ^ A
      let R := Real.exp ((Real.log x) ^ (1 / 20 : ℝ))
      let M := (Real.log Y) ^ (A + 4)
      let U := (Real.log x) ^ A
      MajorArc Y M a ∨
        (TypeIApproximation x B a ∧ (TransitionArc x R U a ∨ DeepMinorArc x R a)) := by
  filter_upwards [eventually_local_log_bounds,
    eventually_uniform_local_scale (eventually_local_dirichlet_scales hA)] with Y hlogs hscales
  intro x hxl hxY a
  obtain ⟨hxpos, hlogx, hlogXY, _, hscale⟩ := hlogs x hxl hxY
  obtain ⟨hBR, hRx⟩ := hscales x hxl
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hlogY : 1 ≤ Real.log Y := hlogx.trans hlogXY
  have hB : 1 ≤ (Real.log x) ^ A := Real.one_le_rpow hlogx hA0
  have hBcomp : (Real.log x) ^ A ≤ (Real.log Y) ^ A :=
    Real.rpow_le_rpow (zero_le_one.trans hlogx) hlogXY hA0
  have hBM : (Real.log x) ^ A ≤ (Real.log Y) ^ (A + 4) :=
    hBcomp.trans (Real.rpow_le_rpow_of_exponent_le hlogY (by linarith))
  have hBT : (Real.log Y) ^ (2 : ℕ) * (Real.log x) ^ A ≤ (Real.log Y) ^ (A + 4) := by
    calc
      _ ≤ (Real.log Y) ^ (2 : ℕ) * (Real.log Y) ^ A :=
        mul_le_mul_of_nonneg_left hBcomp (sq_nonneg (Real.log Y))
      _ = (Real.log Y) ^ ((2 : ℝ) + A) := by
        rw [Real.rpow_add (zero_lt_one.trans_le hlogY), Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlogY (by linarith)
  exact frequency_cover a (hxpos.trans_le hxY).le hB hBR hRx hscale hBM hBT hBM hBT

end SmoothPred

end


section
namespace SmoothPred

open Filter Finset



structure BlockRange (x X Y : ℕ) : Prop where
  two : 2 ≤ x
  lower : (Y : ℝ) / (Real.log Y) ^ (2 : ℕ) ≤ x
  le : x ≤ X
  upper : X ≤ 2 * x
  end_le : X ≤ Y

def BlockSmall (η : ℝ) (P : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
    ∀ x X : ℕ, BlockRange x X Y → ∀ a : ℝ, P Y x a →
      ‖mangoldtIntervalSum x X Y η a‖ ≤ ε * (x : ℝ)

theorem mangoldtIntervalSum_add {l x X : ℕ} (hl : l ≤ x) (hx : x ≤ X)
    (Y : ℕ) (η a : ℝ) :
    mangoldtIntervalSum l X Y η a =
      mangoldtIntervalSum l x Y η a + mangoldtIntervalSum x X Y η a := by
  unfold mangoldtIntervalSum
  rw [← Ioc_union_Ioc_eq_Ioc hl hx, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem norm_mangoldtIntervalSum_le {x X Y : ℕ} (hx : 2 ≤ x)
    (hXY : X ≤ Y) (hY : 1 ≤ Y) (η a : ℝ) :
    ‖mangoldtIntervalSum x X Y η a‖ ≤ (X : ℝ) * Real.log Y * (1 + |CI Y η|) := by
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Ioc x X, Real.log (Y : ℝ) * (1 + |CI Y η|) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hx', hX'⟩ := mem_Ioc.mp hn
      have hν : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hν' : ArithmeticFunction.vonMangoldt n ≤ Real.log (Y:ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
          (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hX'.trans hXY))
      simp only [intervalPhaseWeight, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν]
      exact mul_le_mul hν' (abs_centered_le Y η (by omega) (by omega)) (abs_nonneg _) hl
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_assoc (X:ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le X x) (by positivity)

theorem eventually_block_start {P : ℕ → Prop} (h : ∀ᶠ x : ℕ in atTop, P x) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → P x := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_local_scale_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (C:ℝ)] with Y hY
  intro x X hx
  have hc : (C:ℝ) ≤ x := le_trans hY hx.lower
  exact hC x (by exact_mod_cast hc)

set_option maxHeartbeats 600000 in
theorem small_of_blocks (η : ℝ) (h : BlockSmall η (fun _ _ _ => True)) :
    Small (fun Y a => ‖mangoldtSum Y η a‖) := by
  obtain ⟨B, hB, hcenter⟩ := center_factor_bounded η
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [h (ε/4) (by positivity), eventually_ge_atTop (4 : ℕ),
    (tendsto_local_scale_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2:ℝ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (4 * B / ε)] with Y hblock hY hscale hlog
  change (2:ℝ) ≤ (Y:ℝ) / (Real.log Y)^2 at hscale
  change 4 * B / ε ≤ Real.log (Y:ℝ) at hlog
  have hlog' : 0 < Real.log (Y:ℝ) := lt_of_lt_of_le (by positivity) hlog
  intro a
  have hrec (X : ℕ) (hXY : X ≤ Y) :
      ‖mangoldtIntervalSum 2 X Y η a‖ ≤ ε/2 * (X:ℝ) + ε/2 * (Y:ℝ) := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      let x := (X+1)/2
      have hu : X ≤ 2*x := by dsimp [x]; omega
      by_cases hl : (Y:ℝ) / (Real.log Y)^2 ≤ (x:ℝ)
      · have h2 : 2 ≤ x := by exact_mod_cast hscale.trans hl
        have hl' : x < X := by dsimp [x] at h2 ⊢; omega
        have h3 : 3*x ≤ 2*X := by dsimp [x] at h2 ⊢; omega
        have h3' : 3 * (x:ℝ) ≤ 2 * (X:ℝ) := by exact_mod_cast h3
        have hx : BlockRange x X Y := ⟨h2,hl,hl'.le,hu,hXY⟩
        rw [mangoldtIntervalSum_add h2 hl'.le]
        refine (norm_add_le _ _).trans ((add_le_add
          (ih x hl' (hl'.le.trans hXY)) (hblock x X hx a trivial)).trans ?_)
        nlinarith only [mul_le_mul_of_nonneg_left h3' hε.le]
      · have hX : (X:ℝ) ≤ 2 * ((Y:ℝ) / (Real.log Y)^2) :=
          (show (X:ℝ) ≤ 2 * (x:ℝ) by exact_mod_cast hu).trans
            (mul_le_mul_of_nonneg_left (le_of_not_ge hl) (by norm_num))
        have hcoef : 2 * B / Real.log (Y:ℝ) ≤ ε/2 := by
          apply (div_le_iff₀ hlog').mpr
          linarith [(div_le_iff₀ hε).mp hlog]
        calc
          _ ≤ (X:ℝ) * Real.log Y * (1 + |CI Y η|) :=
            norm_mangoldtIntervalSum_le le_rfl hXY (by omega) η a
          _ ≤ 2 * ((Y:ℝ) / (Real.log Y)^2) * Real.log Y * B :=
            mul_le_mul (mul_le_mul_of_nonneg_right hX hlog'.le) (hcenter Y hY)
              (by positivity) (by positivity)
          _ = 2 * B / Real.log Y * (Y:ℝ) := by field_simp
          _ ≤ ε/2 * (Y:ℝ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
  rw [mangoldtSum_eq_interval]
  exact (hrec Y le_rfl).trans (le_of_eq (by ring))

def MajorZone (A : ℝ) (Y _x : ℕ) (a : ℝ) : Prop :=
  MajorArc Y ((Real.log Y) ^ (A + 4)) a

def TransitionZone (A : ℝ) (_Y x : ℕ) (a : ℝ) : Prop :=
  TypeIApproximation x ((Real.log x) ^ A) a ∧
    TransitionArc x (Real.exp ((Real.log x) ^ (1 / 20 : ℝ))) ((Real.log x) ^ A) a

def DeepZone (A : ℝ) (_Y x : ℕ) (a : ℝ) : Prop :=
  TypeIApproximation x ((Real.log x) ^ A) a ∧
    DeepMinorArc x (Real.exp ((Real.log x) ^ (1 / 20 : ℝ))) a

theorem small_of_three_zones {η A : ℝ} (hA : 1 ≤ A)
    (hmajor : BlockSmall η (MajorZone A))
    (htrans : BlockSmall η (TransitionZone A))
    (hdeep : BlockSmall η (DeepZone A)) :
    Small (fun Y a => ‖mangoldtSum Y η a‖) := by
  apply small_of_blocks
  intro ε hε
  filter_upwards [hmajor ε hε, htrans ε hε, hdeep ε hε,
    tendsto_natCast_atTop_atTop.eventually (eventually_log_frequency_cover hA)] with
    Y hM hT hD hcover
  intro x X hx a _
  have hxy : (x:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hx.le.trans hx.end_le
  rcases hcover x hx.lower hxy a with h | ⟨hI,hT' | hD'⟩
  · exact hM x X hx a h
  · exact hT x X hx a ⟨hI,hT'⟩
  · exact hD x X hx a ⟨hI,hD'⟩

end SmoothPred

end


section
namespace SmoothPred

open Filter Finset Sieve ArithmeticFunction
open scoped Classical

noncomputable section

def avoiding (S : Finset ℕ) (x X : ℕ) : Finset ℕ :=
  (Ioc x X).filter (fun n => ∀ p ∈ S, ¬p ∣ n-1)

def avoidMass (S : Finset ℕ) (x X : ℕ) : ℝ :=
  ∑ n ∈ avoiding S x X, vonMangoldt n

theorem avoidMass_le (S : Finset ℕ) (x X : ℕ) :
    avoidMass S x X ≤ (((avoiding S x X).filter Nat.Prime).card:ℝ) * Real.log X +
      (Chebyshev.psi X - Chebyshev.theta X) := by
  rw [avoidMass, ← sum_filter_add_sum_filter_not (avoiding S x X) Nat.Prime]
  apply add_le_add
  · rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨hi,hn'⟩ := mem_filter.mp hn
    have hle := (mem_Ioc.mp (mem_filter.mp hi).1).2
    exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hn'.pos) (by exact_mod_cast hle))
  · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hmem,hp⟩ := mem_filter.mp hn
      obtain ⟨hnx,hnX⟩ := mem_Ioc.mp (mem_filter.mp hmem).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hnX⟩,hp⟩
    · exact fun _ _ _ => vonMangoldt_nonneg

theorem prime_avoidMass_bound {S : Finset ℕ} {x X y : ℕ}
    (hS : S ⊆ y.primesLE) (h2 : 2 ∉ S) (hy : 2 ≤ y) (hyx : y ≤ x)
    (hL : Real.log X ≤ 64 * Real.log ((y:ℝ)+1))
    (hpow : ((y^8:ℕ):ℝ) ≤ (X:ℝ) ^ (1/8:ℝ)) :
    (((avoiding S x X).filter Nat.Prime).card:ℝ) * Real.log X ≤
      128 * Real.exp (-(∑ p ∈ S, (p:ℝ)⁻¹)) * (X:ℝ) + Real.sqrt X * Real.log X := by
  obtain ⟨m,hm⟩ := exists_bandSieveCongruences hS h2
  let T := (avoiding S x X).filter Nat.Prime
  let D := denominator m (primorial y) (y^8)
  let R := ∑ p ∈ S, (p:ℝ)⁻¹
  have hsub : T ⊆ Icc 1 X := by
    intro n hn
    obtain ⟨hmem,hp⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨hp.pos,(mem_Ioc.mp (mem_filter.mp hmem).1).2⟩
  have hsurv (n : ℕ) (hn : n ∈ T) : (n * (m*n+1)).Coprime (primorial y) := by
    obtain ⟨hmem,hp⟩ := mem_filter.mp hn
    obtain ⟨hi,havoid⟩ := mem_filter.mp hmem
    exact bandSieveCoprime_of_prime hS hm hp (hyx.trans_lt (mem_Ioc.mp hi).1) havoid
  have hcard : (T.card:ℝ) ≤ (X:ℝ) * (1 / D) + Real.sqrt X :=
    (survivors_card X m y hm.even hy T hsub hsurv).trans
      (add_le_add le_rfl (scale_power_error hpow))
  have hmass : Real.log ((y:ℝ)+1) * Real.exp R ≤ 2 * D := band_denominator hS hm hy
  have hlog : 0 < Real.log ((y:ℝ)+1) :=
    Real.log_pos (by have : (2:ℝ) ≤ y := by exact_mod_cast hy
                     linarith)
  have hD : 0 < D := by linarith [mul_pos hlog (Real.exp_pos R)]
  have hbound : 1 / D * Real.log X ≤ 128 * Real.exp (-R) := by
    rw [Real.exp_neg, one_div_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ hD (Real.exp_pos R)]
    linarith only [hmass, mul_le_mul_of_nonneg_right hL (Real.exp_pos R).le]
  have hL0 := Real.log_natCast_nonneg X
  refine (mul_le_mul_of_nonneg_right hcard hL0).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add ((mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg X)).trans_eq
    (mul_comm _ _)) le_rfl

theorem eventually_avoidMass_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ X : ℕ, x ≤ X → X ≤ 2*x →
      ∀ S : Finset ℕ, 2 ∉ S →
        (∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ (x:ℝ) ^ (1/64:ℝ) / 2) →
        avoidMass S x X ≤ (256 * Real.exp (-(∑ p ∈ S, (p:ℝ)⁻¹)) + ε) * (x:ℝ) := by
  have hε' : 0 < ε / 4 := by positivity
  have hlog := (isLittleO_log_rpow_atTop (r := (1:ℝ) / 2) (by norm_num)).bound hε'
  have hpsi := Chebyshev.isLittleO_psi_sub_theta_id.def hε'
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hlog.and hpsi)
  filter_upwards [eventually_ge_atTop (2^64:ℕ), tendsto_natCast_atTop_atTop.eventually_ge_atTop A]
    with x hx hAx
  intro X hxX hX S h2 hS
  have hXpos : 1 ≤ X := by omega
  have h1 : (x:ℝ) ≤ X := by exact_mod_cast hxX
  have h2x : (X:ℝ) ≤ 2 * (x:ℝ) := by exact_mod_cast hX
  obtain ⟨y,hy,hpow,hL⟩ := choose_scale X (hx.trans hxX)
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hyx : y ≤ x := by
    have hys := scale_upper hy hpow
    have hh : Real.sqrt X ≤ (x:ℝ) := by
      rw [Real.sqrt_le_iff]
      have hx2 : (2:ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
      exact ⟨by positivity, by nlinarith⟩
    exact_mod_cast (show (y:ℝ) ≤ x by nlinarith)
  have hsub : S ⊆ y.primesLE := by
    intro p hp
    obtain ⟨hp', hple⟩ := hS p hp
    have hh := (Real.rpow_le_rpow (Nat.cast_nonneg x) h1 (by norm_num : (0:ℝ) ≤ 1/64)).trans
      (scale_lower hXpos hL)
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast (show (p:ℝ) ≤ y by linarith),hp'⟩
  obtain ⟨hlogX,hpsiX⟩ := hA X (le_trans hAx h1)
  have hl : Real.log (X:ℝ) ≤ ε / 4 * Real.sqrt (X:ℝ) := by
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg X),
      abs_of_nonneg (Real.sqrt_nonneg _)] using hlogX
  have hpsi0 : 0 ≤ Chebyshev.psi X - Chebyshev.theta X :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi (X:ℝ))
  have he : Chebyshev.psi X - Chebyshev.theta X ≤ ε / 4 * (X:ℝ) := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg hpsi0,
      abs_of_nonneg (Nat.cast_nonneg X : 0 ≤ (X:ℝ))] using hpsiX
  have he' : Real.sqrt X * Real.log X ≤ ε / 4 * (X:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg X)]
  refine (avoidMass_le S x X).trans ((add_le_add
    (prime_avoidMass_bound hsub h2 hy hyx hL hpow) he).trans ?_)
  linarith only [he', mul_le_mul_of_nonneg_left h2x hε.le,
    mul_le_mul_of_nonneg_left h2x (Real.exp_pos (-(∑ p ∈ S, (p:ℝ)⁻¹))).le]

end
end SmoothPred

end


section
namespace SmoothPred

open Filter Finset ArithmeticFunction

noncomputable section



def bandGroup (J k : ℕ) := Ico (k*J) ((k+1)*J)
def groupPrimes (B : ℕ → Finset ℕ) (J k : ℕ) := (bandGroup J k).biUnion B

theorem bandGroup_subset {k K : ℕ} (hk : k ∈ range K) (J : ℕ) :
    bandGroup J k ⊆ range (K*J) := by
  intro i hi
  exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (Nat.mul_le_mul_right J (mem_range.mp hk)))

theorem groupPrimes_mass {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    {v : ℝ} (h : ∀ i, v ≤ ∑ p ∈ B i, (p:ℝ)⁻¹) (J k : ℕ) :
    (J:ℝ) * v ≤ ∑ p ∈ groupPrimes B J k, (p:ℝ)⁻¹ := by
  have hp : Set.PairwiseDisjoint (↑(bandGroup J k)) B := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (hB.index_eq hi hj)
  have hc : (bandGroup J k).card = J := by
    simp only [bandGroup, Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  rw [groupPrimes, sum_biUnion hp]
  simpa only [sum_const,hc,nsmul_eq_mul] using
    (sum_le_sum (s := bandGroup J k) (f := fun _ => v)
      (g := fun i => ∑ p ∈ B i, (p:ℝ)⁻¹) fun i _ => h i)

theorem exists_missed_group {B : ℕ → Finset ℕ} {K J n : ℕ}
    (h : ¬ K ≤ (hitBands B (range (K*J)) n).card) :
    ∃ k ∈ range K, ∀ p ∈ groupPrimes B J k, ¬ p ∣ n := by
  by_contra! hnone
  let T := hitBands B (range (K*J)) n
  have hex : ∀ k ∈ range K, ∃ i ∈ T, i ∈ bandGroup J k := by
    intro k hk
    obtain ⟨p,hp,hpn⟩ := hnone k hk
    obtain ⟨i,hi,hip⟩ := mem_biUnion.mp hp
    exact ⟨i,mem_filter.mpr ⟨bandGroup_subset hk J hi, p, mem_filter.mpr ⟨hip,hpn⟩⟩,hi⟩
  choose! f hf hf' using hex
  have hinj : Set.InjOn f ↑(range K) := by
    intro k hk l hl hkl
    have hlt (i j : ℕ) (hi : i ∈ range K) (hj : j ∈ range K) (hij : i < j) : f i < f j :=
      (mem_Ico.mp (hf' i hi)).2.trans_le
        ((Nat.mul_le_mul_right J hij).trans (mem_Ico.mp (hf' j hj)).1)
    exact le_antisymm (le_of_not_gt fun h' => (hlt l k hl hk h').ne hkl.symm)
      (le_of_not_gt fun h' => (hlt k l hk hl h').ne hkl)
  apply h
  simpa only [card_range] using card_le_card_of_injOn f hf hinj

theorem fewHits_le_sum_avoidMass (B : ℕ → Finset ℕ) (J K x X : ℕ) :
    fewHitsMangoldtMass B (range (K*J)) K x X ≤
      ∑ k ∈ range K, avoidMass (groupPrimes B J k) x X := by
  classical
  let g (n k : ℕ) := if ∀ p ∈ groupPrimes B J k, ¬p ∣ n - 1 then vonMangoldt n else 0
  have hg (n k : ℕ) : 0 ≤ g n k := by
    dsimp only [g]
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  simp only [fewHitsMangoldtMass, avoidMass, avoiding, sum_filter]
  rw [sum_comm (s := range K)]
  apply sum_le_sum
  intro n _
  change _ ≤ ∑ k ∈ range K, g n k
  split
  · rename_i he
    obtain ⟨k,hk,hh⟩ := exists_missed_group he
    exact (show vonMangoldt n = g n k from (ite_eq_left hh).symm).le.trans
      (single_le_sum (fun i _ => hg n i) hk)
  · exact sum_nonneg (fun i _ => hg n i)

theorem fewHits_bound (K J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, ∀ X : ℕ, x ≤ X → X ≤ 2*x →
      ∀ B : ℕ → Finset ℕ, PrimeBands B →
        (∀ i, Real.log 2 / 2 ≤ ∑ p ∈ B i, (p:ℝ)⁻¹) →
        (∀ i ∈ range (K*J), ∀ p ∈ B i, 2 < p ∧ (p:ℝ) ≤ (x:ℝ) ^ (1/64:ℝ) / 2) →
        fewHitsMangoldtMass B (range (K*J)) K x X ≤
          (K:ℝ) * (256 * Real.exp (-((J:ℝ) * (Real.log 2 / 2))) + δ) * (x:ℝ) := by
  filter_upwards [eventually_avoidMass_bound hδ] with x hx
  intro X hX hX' B hB hm hp
  refine (fewHits_le_sum_avoidMass B J K x X).trans ?_
  rw [mul_assoc (K:ℝ)]
  refine (sum_le_sum (g := fun _ => (256 * Real.exp (-((J:ℝ) * (Real.log 2 / 2))) + δ) *
      (x:ℝ)) ?_).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
  intro k hk
  have hf (p : ℕ) (h : p ∈ groupPrimes B J k) :
      2 < p ∧ p.Prime ∧ (p:ℝ) ≤ (x:ℝ) ^ (1/64:ℝ) / 2 := by
    obtain ⟨i,hi,hp'⟩ := mem_biUnion.mp h
    have hh := hp i (bandGroup_subset hk J hi) p hp'
    exact ⟨hh.1,hB.prime i p hp',hh.2⟩
  have h2 : 2 ∉ groupPrimes B J k := fun h => (lt_irrefl _) (hf 2 h).1
  refine (hx X hX hX' _ h2 (fun p h => (hf p h).2)).trans ?_
  have hE := Real.exp_le_exp.mpr (neg_le_neg (groupPrimes_mass hB hm J k))
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num))
    le_rfl) (by positivity)

theorem group_size_exists (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ δ : ℝ, 0 < δ ∧
      (K:ℝ) * (256 * Real.exp (-((J:ℝ) * (Real.log 2 / 2))) + δ) ≤ ε := by
  let δ := ε / (2*((K:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ * (2*((K:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hlog : 0 < Real.log 2 / 2 := half_pos (Real.log_pos (by norm_num))
  obtain ⟨J,hJ⟩ := exists_nat_gt (-Real.log (δ / 256) / (Real.log 2 / 2))
  have hj : -Real.log (δ / 256) < (J:ℝ) * (Real.log 2 / 2) := (div_lt_iff₀ hlog).mp hJ
  have he : Real.exp (-(((J+1:ℕ):ℝ) * (Real.log 2 / 2))) ≤ δ / 256 := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    push_cast
    linarith
  refine ⟨J+1,by omega,δ,hδ,?_⟩
  nlinarith only [hδ,hδ',mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K)]

end
end SmoothPred

end


section
namespace SmoothPred

open Filter Finset




theorem eventually_localBands_exceptions {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, K ≤ N ∧ ∀ᶠ x : ℕ in atTop, ∀ X : ℕ, x ≤ X → X ≤ 2*x →
      fewHitsMangoldtMass (localBands κ x) (range N) K x X +
        bandSquareCost (localBands κ x) (range N) X ≤ ε * (x:ℝ) := by
  obtain ⟨J,hJ,δ,hδ,hsmall⟩ := group_size_exists K (half_pos hε)
  refine ⟨K*J, by simpa only [mul_one] using Nat.mul_le_mul_left K hJ, ?_⟩
  filter_upwards [eventually_localBands_bounds hκ hκ₁ (K*J),
    (tendsto_bandWidth_atTop hκ).eventually eventually_canonicalBand_reciprocals_lower,
    eventually_localBands_squareCost_le hκ hκ₁ (K*J) (half_pos hε),
    fewHits_bound K J hδ] with x hB hsum hsq hfew
  intro X hxX hX
  have h := (hfew X hxX hX _ hB.1 hsum fun i hi p hp =>
    ⟨(hB.2 i hi p hp).1,(hB.2 i hi p hp).2.1⟩).trans
      (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg x))
  exact (add_le_add h (hsq X hxX hX)).trans_eq (by ring)



theorem exceptional_budget (η : ℝ) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, K ≤ N ∧ ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      (1 + |CI Y η|) * (fewHitsMangoldtMass (localBands κ x) (range N) K x X +
        bandSquareCost (localBands κ x) (range N) X) ≤ ε * (x:ℝ) := by
  obtain ⟨M,hM,hm⟩ := center_factor_bounded η
  obtain ⟨N,hKN,hN⟩ := eventually_localBands_exceptions hκ hκ₁ K (div_pos hε hM)
  refine ⟨N,hKN,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),eventually_block_start hN] with Y hY h
  intro x X hx
  refine (mul_le_mul_of_nonneg_left (h x X hx X hx.le hx.upper) (by positivity :
    0 ≤ 1 + |CI Y η|)).trans ?_
  exact (mul_le_mul_of_nonneg_right (hm Y hY) (by positivity :
    0 ≤ ε / M * (x:ℝ))).trans_eq (by field_simp)

theorem marked_interval_reduction (η : ℝ) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (K : ℕ) (P : ℕ → ℕ → ℝ → Prop)
    (h : ∀ N : ℕ, K ≤ N → ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
      ∀ x X : ℕ, BlockRange x X Y → ∀ a : ℝ, P Y x a →
      ‖markedMangoldtIntervalSum (localBands κ x) (range N) K x X Y η a‖ ≤ δ * (x:ℝ)) :
    BlockSmall η P := by
  intro ε hε
  obtain ⟨N,hKN,hN⟩ := exceptional_budget η hκ hκ₁ K (half_pos hε)
  filter_upwards [hN, h N hKN _ (half_pos hε),
    eventually_block_start (eventually_localBands_bounds hκ hκ₁ N)] with Y he hm hb
  intro x X hx a ha
  obtain ⟨hB,hsmall⟩ := hb x X hx
  have herr := (norm_mangoldtInterval_sub_marked_le hB (range N) K hx.two hx.le hx.end_le η a
    fun i hi p hp => (hsmall i hi p hp).2.2.trans (hx.le.trans hx.end_le)).trans (he x X hx)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add herr (hm x X hx a ha)).trans_eq (by ring))

end SmoothPred

end


section
namespace SmoothPred

open ArithmeticFunction Filter
open scoped BigOperators


theorem norm_rough_vaughan_terms_le (U x X Z : ℕ) (H : ℕ → ℂ) :
    ‖roughVaughanLog U x X Z H - roughVaughanShort U x X Z H +
      roughVaughanLong U x X Z H‖ ≤
      ‖roughVaughanLog U x X Z H‖ + ‖roughVaughanShort U x X Z H‖ +
      ‖roughVaughanLong U x X Z H‖ := by
  calc
    _ ≤ ‖roughVaughanLog U x X Z H - roughVaughanShort U x X Z H‖ +
        ‖roughVaughanLong U x X Z H‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl


theorem norm_rough_vaughan_split_le (U x X Z : ℕ) (hUx : U ≤ x) (H : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ioc x X, (vonMangoldt n : ℂ) * (rough Z n * H n)‖ ≤
      ‖roughVaughanLog U x X Z H‖ + ‖roughVaughanShort U x X Z H‖ +
      ‖roughVaughanLong U x X Z H‖ := by
  rw [rough_vaughan_split U x X Z hUx H]
  exact norm_rough_vaughan_terms_le U x X Z H


theorem norm_vaughan_le_rough_terms (U x X Z : ℕ) (hUx : U ≤ x) (H : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ioc x X, (vonMangoldt n : ℂ) * H n‖ ≤
      ‖roughVaughanLog U x X Z H‖ + ‖roughVaughanShort U x X Z H‖ +
      ‖roughVaughanLong U x X Z H‖ + ‖roughVaughanError x X Z H‖ := by
  rw [rough_vaughan_exact U x X Z hUx H]
  calc
    _ ≤ ‖roughVaughanLog U x X Z H - roughVaughanShort U x X Z H +
        roughVaughanLong U x X Z H‖ + ‖roughVaughanError x X Z H‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_rough_vaughan_terms_le U x X Z H) le_rfl


theorem eventually_norm_roughVaughanError_le (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ X Z : ℕ, x ≤ X → X ≤ 2 * x →
      (Z : ℝ) ≤ Real.sqrt (x : ℝ) → ∀ H : ℕ → ℂ,
      (∀ n ∈ Finset.Ioc x X, ‖H n‖ ≤ M) →
      ‖roughVaughanError x X Z H‖ ≤ ε * (x : ℝ) := by
  let δ := ε / (4 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlog := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound hδ
  have hpsi := Chebyshev.isLittleO_psi_sub_theta_id.def hδ
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlog.and hpsi)
  obtain ⟨N, hN⟩ := exists_nat_gt T
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro x hx X Z hxX hX2 hZ H hH
  have hxX' : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
  have hX2' : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hX2
  have hTX : T ≤ (X : ℝ) := hN.le.trans (by exact_mod_cast hx.trans hxX)
  obtain ⟨hlogX, hpsiX⟩ := hT (X : ℝ) hTX
  have hlogX' : Real.log (X : ℝ) ≤ δ * Real.sqrt (X : ℝ) := by
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg X),
      abs_of_nonneg (Real.sqrt_nonneg _)] using hlogX
  have hpsi_nn : 0 ≤ Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi (X : ℝ))
  have hpsiX' : Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) ≤ δ * (X : ℝ) := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg hpsi_nn,
      abs_of_nonneg (Nat.cast_nonneg X : 0 ≤ (X : ℝ))] using hpsiX
  have hprod : (Z : ℝ) * Real.log (X : ℝ) ≤ δ * (X : ℝ) := by
    calc
      _ ≤ Real.sqrt (X : ℝ) * (δ * Real.sqrt (X : ℝ)) :=
        mul_le_mul (hZ.trans (Real.sqrt_le_sqrt hxX')) hlogX'
          (Real.log_natCast_nonneg X) (Real.sqrt_nonneg _)
      _ = δ * (Real.sqrt (X : ℝ)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg X)]
  have hδX := mul_le_mul_of_nonneg_left hX2' hδ.le
  calc
    ‖roughVaughanError x X Z H‖ ≤
        M * ((Z : ℝ) * Real.log (X : ℝ) + (Chebyshev.psi X - Chebyshev.theta X)) :=
      norm_roughVaughanError_le x X Z H M hM.le hH
    _ ≤ M * (δ * (X : ℝ) + δ * (X : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hprod hpsiX') hM.le
    _ ≤ M * (δ * (2 * (x : ℝ)) + δ * (2 * (x : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hδX hδX) hM.le
    _ = ε * (x : ℝ) := by
      dsimp [δ]
      field_simp [hM.ne']
      ring

end SmoothPred

end


section
namespace SmoothPred

open ArithmeticFunction Finset
open scoped BigOperators Classical


noncomputable def markedPhase (B : ℕ → Finset ℕ) (I : Finset ℕ) (K Y : ℕ)
    (η a : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
    (markedCentered B I K Y η (n - 1) : ℂ)


noncomputable def markedBandPhase (B : ℕ → Finset ℕ) (I T : Finset ℕ) (Y : ℕ)
    (η a : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
    ((∑ d ∈ (markingProducts B T).filter (fun d => d ∣ n - 1),
      markingWeight B I T ((n - 1) / d) *
        (F Y η ((n - 1) / d) - CI Y η) : ℝ) : ℂ)

theorem norm_markedPhase_le {B : ℕ → Finset ℕ} (hB : PrimeBands B) (I : Finset ℕ)
    (K : ℕ) {x n X Y : ℕ} (hx : 2 ≤ x) (hxn : x ≤ n) (hnX : n ≤ X) (hXY : X ≤ Y)
    (η a : ℝ) (hsmall : ∀ i ∈ I, ∀ p ∈ B i, p ^ 2 ≤ Y) :
    ‖markedPhase B I K Y η a n‖ ≤ 1 + |CI Y η| := by
  have hn₀ : 0 < n - 1 := by omega
  have hnY : n - 1 ≤ Y := (Nat.sub_le n 1).trans (hnX.trans hXY)
  simp only [markedPhase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  rw [markedCentered_eq_mass_mul hB K Y η (n - 1) hsmall,
    abs_mul, abs_of_nonneg (markingMass_nonneg B I K (n - 1))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (markingMass_le_one hB I K hn₀.ne')).trans
    (abs_centered_le Y η hn₀ hnY)

theorem markedBandPhase_eq_sum_products (B : ℕ → Finset ℕ) (I T : Finset ℕ) (Y : ℕ)
    (η a : ℝ) (n : ℕ) :
    markedBandPhase B I T Y η a n =
      ∑ d ∈ (markingProducts B T).filter (fun d => d ∣ n - 1),
        Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
          ((markingWeight B I T ((n - 1) / d) *
            (F Y η ((n - 1) / d) - CI Y η) : ℝ) : ℂ) := by
  simp only [markedBandPhase, Complex.ofReal_sum, Finset.mul_sum]

theorem markedPhase_eq_sum_bands (B : ℕ → Finset ℕ) (I : Finset ℕ) (K Y : ℕ)
    (η a : ℝ) (n : ℕ) :
    markedPhase B I K Y η a n = ∑ T ∈ I.powersetCard K, markedBandPhase B I T Y η a n := by
  unfold markedPhase markedCentered
  rw [Complex.ofReal_sum, Finset.mul_sum]
  rfl

theorem markedMangoldtIntervalSum_eq_sum (B : ℕ → Finset ℕ) (I : Finset ℕ)
    (K x X Y : ℕ) (η a : ℝ) :
    markedMangoldtIntervalSum B I K x X Y η a =
      ∑ n ∈ Ioc x X, (vonMangoldt n : ℂ) * markedPhase B I K Y η a n := by
  simp only [markedMangoldtIntervalSum, intervalPhaseWeight, markedPhase, mul_assoc]

theorem markedMangoldtIntervalSum_eq_sum_bands (B : ℕ → Finset ℕ) (I : Finset ℕ)
    (K x X Y : ℕ) (η a : ℝ) :
    markedMangoldtIntervalSum B I K x X Y η a =
      ∑ T ∈ I.powersetCard K, ∑ n ∈ Ioc x X, (vonMangoldt n : ℂ) * markedBandPhase B I T Y η a n := by
  rw [markedMangoldtIntervalSum_eq_sum]
  simp only [markedPhase_eq_sum_bands, Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_apply_of_zero_of_add {ι : Type*} (L : (ℕ → ℂ) → ℂ)
    (hzero : L (fun _ => 0) = 0)
    (hadd : ∀ G H : ℕ → ℂ, L (fun n => G n + H n) = L G + L H)
    (s : Finset ι) (H : ι → ℕ → ℂ) :
    L (fun n => ∑ i ∈ s, H i n) = ∑ i ∈ s, L (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hzero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, hadd, ih]

theorem roughVaughanLog_sum {ι : Type*} (U x X Z : ℕ) (s : Finset ι) (H : ι → ℕ → ℂ) :
    roughVaughanLog U x X Z (fun n => ∑ i ∈ s, H i n) =
      ∑ i ∈ s, roughVaughanLog U x X Z (H i) :=
  sum_apply_of_zero_of_add (roughVaughanLog U x X Z) (by simp [roughVaughanLog])
    (fun G J => by simp only [roughVaughanLog, mul_add, Finset.sum_add_distrib]) s H

theorem roughVaughanShort_sum {ι : Type*} (U x X Z : ℕ) (s : Finset ι) (H : ι → ℕ → ℂ) :
    roughVaughanShort U x X Z (fun n => ∑ i ∈ s, H i n) =
      ∑ i ∈ s, roughVaughanShort U x X Z (H i) :=
  sum_apply_of_zero_of_add (roughVaughanShort U x X Z) (by simp [roughVaughanShort])
    (fun G J => by simp only [roughVaughanShort, mul_add, Finset.sum_add_distrib]) s H

theorem roughVaughanLong_sum {ι : Type*} (U x X Z : ℕ) (s : Finset ι) (H : ι → ℕ → ℂ) :
    roughVaughanLong U x X Z (fun n => ∑ i ∈ s, H i n) =
      ∑ i ∈ s, roughVaughanLong U x X Z (H i) :=
  sum_apply_of_zero_of_add (roughVaughanLong U x X Z) (by simp [roughVaughanLong])
    (fun G J => by simp only [roughVaughanLong, mul_add, Finset.sum_add_distrib]) s H

theorem roughVaughanLog_markedPhase_eq_sum (U x X Z : ℕ) (B : ℕ → Finset ℕ) (I : Finset ℕ)
    (K Y : ℕ) (η a : ℝ) :
    roughVaughanLog U x X Z (markedPhase B I K Y η a) =
      ∑ T ∈ I.powersetCard K, roughVaughanLog U x X Z (markedBandPhase B I T Y η a) := by
  rw [show markedPhase B I K Y η a = _ from funext (markedPhase_eq_sum_bands B I K Y η a),
    roughVaughanLog_sum]

theorem roughVaughanShort_markedPhase_eq_sum (U x X Z : ℕ) (B : ℕ → Finset ℕ) (I : Finset ℕ)
    (K Y : ℕ) (η a : ℝ) :
    roughVaughanShort U x X Z (markedPhase B I K Y η a) =
      ∑ T ∈ I.powersetCard K, roughVaughanShort U x X Z (markedBandPhase B I T Y η a) := by
  rw [show markedPhase B I K Y η a = _ from funext (markedPhase_eq_sum_bands B I K Y η a),
    roughVaughanShort_sum]

theorem roughVaughanLong_markedPhase_eq_sum (U x X Z : ℕ) (B : ℕ → Finset ℕ) (I : Finset ℕ)
    (K Y : ℕ) (η a : ℝ) :
    roughVaughanLong U x X Z (markedPhase B I K Y η a) =
      ∑ T ∈ I.powersetCard K, roughVaughanLong U x X Z (markedBandPhase B I T Y η a) := by
  rw [show markedPhase B I K Y η a = _ from funext (markedPhase_eq_sum_bands B I K Y η a),
    roughVaughanLong_sum]

theorem norm_mangoldtIntervalSum_le_markedVaughan {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (I : Finset ℕ) (K U Z : ℕ) {x X Y : ℕ} (hUx : U ≤ x) (hx : 2 ≤ x) (hxX : x ≤ X)
    (hXY : X ≤ Y) (η a : ℝ) (hsmall : ∀ i ∈ I, ∀ p ∈ B i, p ^ 2 ≤ Y) :
    let H := markedPhase B I K Y η a
    ‖mangoldtIntervalSum x X Y η a‖ ≤
      ‖roughVaughanLog U x X Z H‖ + ‖roughVaughanShort U x X Z H‖ +
        ‖roughVaughanLong U x X Z H‖ + ‖roughVaughanError x X Z H‖ +
        (1 + |CI Y η|) * (fewHitsMangoldtMass B I K x X + bandSquareCost B I X) := by
  dsimp only
  have hV := norm_vaughan_le_rough_terms U x X Z hUx (markedPhase B I K Y η a)
  rw [← markedMangoldtIntervalSum_eq_sum B I K x X Y η a] at hV
  have hmark := norm_mangoldtInterval_sub_marked_le hB I K hx hxX hXY η a hsmall
  calc
    _ ≤ ‖markedMangoldtIntervalSum B I K x X Y η a‖ +
        ‖mangoldtIntervalSum x X Y η a - markedMangoldtIntervalSum B I K x X Y η a‖ := by
      rw [add_comm]
      exact norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add hV hmark



theorem norm_mangoldtIntervalSum_le_sum_markedVaughan {B : ℕ → Finset ℕ} (hB : PrimeBands B)
    (I : Finset ℕ) (K U Z : ℕ) {x X Y : ℕ} (hUx : U ≤ x) (hx : 2 ≤ x) (hxX : x ≤ X)
    (hXY : X ≤ Y) (η a : ℝ) (hsmall : ∀ i ∈ I, ∀ p ∈ B i, p ^ 2 ≤ Y) :
    ‖mangoldtIntervalSum x X Y η a‖ ≤
      (∑ T ∈ I.powersetCard K,
        (‖roughVaughanLog U x X Z (markedBandPhase B I T Y η a)‖ +
         ‖roughVaughanShort U x X Z (markedBandPhase B I T Y η a)‖ +
         ‖roughVaughanLong U x X Z (markedBandPhase B I T Y η a)‖)) +
      ‖roughVaughanError x X Z (markedPhase B I K Y η a)‖ +
      (1 + |CI Y η|) * (fewHitsMangoldtMass B I K x X + bandSquareCost B I X) := by
  have h := norm_mangoldtIntervalSum_le_markedVaughan hB I K U Z hUx hx hxX hXY η a hsmall
  dsimp only at h
  rw [roughVaughanLog_markedPhase_eq_sum, roughVaughanShort_markedPhase_eq_sum,
    roughVaughanLong_markedPhase_eq_sum] at h
  refine h.trans ?_
  simp only [Finset.sum_add_distrib]
  exact add_le_add
    (add_le_add
      (add_le_add (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)) (norm_sum_le _ _)) le_rfl) le_rfl

end SmoothPred

end


section
namespace SmoothPred

open Filter Finset

noncomputable section

def MarkedSmall (η κ : ℝ) (K : ℕ) (P : ℕ → ℕ → ℝ → Prop)
    (V : ℕ → ℕ → ℕ → ℕ → (ℕ → ℂ) → ℂ) : Prop :=
  ∀ N : ℕ, K ≤ N → ∀ T ∈ (range N).powersetCard K,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ a : ℝ, P Y x a →
      ‖V (vaughanCut x) x X (roughCut κ x)
        (markedBandPhase (localBands κ x) (range N) T Y η a)‖ ≤ ε * (x:ℝ)

def MarkedEstimates (η κ : ℝ) (K : ℕ) (P : ℕ → ℕ → ℝ → Prop) : Prop :=
  MarkedSmall η κ K P roughVaughanLog ∧ MarkedSmall η κ K P roughVaughanShort ∧
    MarkedSmall η κ K P roughVaughanLong

theorem sum_marked_small {η κ : ℝ} {K : ℕ} {P : ℕ → ℕ → ℝ → Prop}
    {V : ℕ → ℕ → ℕ → ℕ → (ℕ → ℂ) → ℂ} (h : MarkedSmall η κ K P V)
    (N : ℕ) (hN : K ≤ N) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ a, P Y x a →
      (∑ T ∈ (range N).powersetCard K,
        ‖V (vaughanCut x) x X (roughCut κ x)
          (markedBandPhase (localBands κ x) (range N) T Y η a)‖) ≤ ε * (x:ℝ) := by
  let S := (range N).powersetCard K
  let δ := ε / ((S.card:ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : (S.card:ℝ) * δ ≤ ε := by
    have hd : δ * ((S.card:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have hev := (eventually_all_finset S).mpr fun T hT => h N hN T hT δ hδ
  filter_upwards [hev] with Y hY
  intro x X hx a ha
  refine (sum_le_sum (g := fun _ => δ * (x:ℝ))
    (fun T hT => hY T hT x X hx a ha)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

set_option maxHeartbeats 500000 in
theorem blockSmall_of_marked {η κ : ℝ} {K : ℕ} {P : ℕ → ℕ → ℝ → Prop}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (h : MarkedEstimates η κ K P) :
    BlockSmall η P := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨M,hM,hcenter⟩ := center_factor_bounded η
  intro ε hε
  have hδ : 0 < ε / 5 := by positivity
  obtain ⟨N,hKN,hex⟩ := exceptional_budget η hκ hκ₁ K hδ
  filter_upwards [hex, sum_marked_small h₁ N hKN _ hδ, sum_marked_small h₂ N hKN _ hδ,
    sum_marked_small h₃ N hKN _ hδ, eventually_ge_atTop (4:ℕ),
    eventually_block_start (eventually_localBands_bounds hκ hκ₁ N),
    eventually_block_start (eventually_roughCut_bounds hκ hκ₁),
    eventually_block_start (eventually_norm_roughVaughanError_le M _ hM hδ)] with
    Y he hL hS hB hY hbands hcuts herr
  intro x X hx a ha
  obtain ⟨hprime,hsmall⟩ := hbands x X hx
  have hs (i : ℕ) (hi : i ∈ range N) (p : ℕ) (hp : p ∈ localBands κ x i) :
      p^2 ≤ Y := (hsmall i hi p hp).2.2.trans (hx.le.trans hx.end_le)
  have hev := herr x X hx X (roughCut κ x) hx.le hx.upper (hcuts x X hx).2.1
    (markedPhase (localBands κ x) (range N) K Y η a)
    (fun n hn => (norm_markedPhase_le hprime _ _ hx.two (mem_Ioc.mp hn).1.le
      (mem_Ioc.mp hn).2 hx.end_le η a hs).trans (hcenter Y hY))
  have hh := norm_mangoldtIntervalSum_le_sum_markedVaughan hprime (range N) K (vaughanCut x)
    (roughCut κ x) (vaughanCut_le x) hx.two hx.le hx.end_le η a hs
  simp only [sum_add_distrib] at hh
  exact hh.trans ((add_le_add (add_le_add (add_le_add
    (add_le_add (hL x X hx a ha) (hS x X hx a ha)) (hB x X hx a ha)) hev)
    (he x X hx)).trans_eq (by ring))

theorem uniform_of_marked_estimates {η A κ₁ κ₂ κ₃ : ℝ} {K₁ K₂ K₃ : ℕ}
    (hA : 1 ≤ A)
    (hκ₁ : κ₁ ∈ Set.Ioo (0:ℝ) 1) (hκ₂ : κ₂ ∈ Set.Ioo (0:ℝ) 1)
    (hκ₃ : κ₃ ∈ Set.Ioo (0:ℝ) 1)
    (hM : MarkedEstimates η κ₁ K₁ (MajorZone A))
    (hT : MarkedEstimates η κ₂ K₂ (TransitionZone A))
    (hD : MarkedEstimates η κ₃ K₃ (DeepZone A)) :
    Small (fun Y a => ‖mangoldtSum Y η a‖) :=
  small_of_three_zones hA (blockSmall_of_marked hκ₁.1 hκ₁.2 hM)
    (blockSmall_of_marked hκ₂.1 hκ₂.2 hT)
    (blockSmall_of_marked hκ₃.1 hκ₃.2 hD)

end

end SmoothPred

end


section
namespace SmoothPred

open Filter

noncomputable section








def MajorLongBoxSmall (η κ : ℝ) (K : ℕ) (A : ℝ) : Prop :=
  ∀ N : ℕ, K ≤ N → ∀ T ∈ (Finset.range N).powersetCard K,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
      ∀ x X : ℕ, BlockRange x X Y → ∀ a : ℝ, MajorZone A Y x a →
        ∀ M Nbox : ℕ, 1 ≤ M → M ≤ X → 1 ≤ Nbox → Nbox ≤ X →
          ‖roughVaughanLongBox (vaughanCut x) x X (roughCut κ x) M Nbox
            (markedBandPhase (localBands κ x) (Finset.range N) T Y η a)‖ ≤
            ε * (x : ℝ) /
              (1 + Real.log (X : ℝ) / Real.log 2) ^ (2 : ℕ)








structure MajorArcAssembly (η κ : ℝ) (K : ℕ) (A : ℝ) : Prop where
  typeILog : MarkedSmall η κ K (MajorZone A) roughVaughanLog
  typeIShort : MarkedSmall η κ K (MajorZone A) roughVaughanShort
  typeIIBoxes : MajorLongBoxSmall η κ K A


theorem markedSmall_long_of_majorArcBoxes {η κ A : ℝ} {K : ℕ}
    (hbox : MajorLongBoxSmall η κ K A) :
    MarkedSmall η κ K (MajorZone A) roughVaughanLong := by
  intro N hK T hT ε hε
  filter_upwards [hbox N hK T hT ε hε] with Y hY
  intro x X hx a ha
  let S : ℝ := (1 + Real.log (X : ℝ) / Real.log 2) ^ (2 : ℕ)
  let B : ℝ := ε * (x : ℝ) / S
  have hxOne : 1 ≤ x := (by norm_num : (1 : ℕ) ≤ 2).trans hx.two
  have hX : 1 ≤ X := hxOne.trans hx.le
  have hS : 0 < S := by
    dsimp only [S]
    positivity
  have hboxes : ∀ M Nbox : ℕ, 1 ≤ M → M ≤ X → 1 ≤ Nbox → Nbox ≤ X →
      ‖roughVaughanLongBox (vaughanCut x) x X (roughCut κ x) M Nbox
        (markedBandPhase (localBands κ x) (Finset.range N) T Y η a)‖ ≤ B := by
    intro M Nbox hM hMX hN hNX
    exact hY x X hx a ha M Nbox hM hMX hN hNX
  have hdyadic := norm_roughVaughanLong_le_dyadic_boxes
    (vaughanCut x) x X (roughCut κ x)
    (markedBandPhase (localBands κ x) (Finset.range N) T Y η a) hX hboxes
  calc
    ‖roughVaughanLong (vaughanCut x) x X (roughCut κ x)
        (markedBandPhase (localBands κ x) (Finset.range N) T Y η a)‖
        ≤ B * S := hdyadic
    _ = ε * (x : ℝ) := by
      dsimp only [B]
      field_simp [ne_of_gt hS]


theorem markedEstimates_of_majorArcAssembly {η κ : ℝ} {K : ℕ} {A : ℝ}
    (h : MajorArcAssembly η κ K A) :
    MarkedEstimates η κ K (MajorZone A) :=
  ⟨h.typeILog, h.typeIShort, markedSmall_long_of_majorArcBoxes h.typeIIBoxes⟩

end

end SmoothPred

end


section
namespace SmoothPred

open Finset
open scoped BigOperators Classical


noncomputable def roughTrunc (Z j n : ℕ) : ℂ :=
  ∑ S ∈ Z.primesLE.powerset.filter
    (fun S => S.card < j ∧ (∏ p ∈ S, p) ∣ n), (-1 : ℂ) ^ S.card

private def smallPrimeDivisors (Z n : ℕ) : Finset ℕ :=
  Z.primesLE.filter (fun p => p ∣ n)

private theorem subset_smallPrimeDivisors_iff {S : Finset ℕ} {Z n : ℕ} (hS : S ⊆ Z.primesLE) :
    S ⊆ smallPrimeDivisors Z n ↔ (∏ p ∈ S, p) ∣ n := by
  constructor
  · intro h
    exact Finset.prod_primes_dvd n (fun p hp => (Nat.prime_of_mem_primesLE (hS hp)).prime)
      (fun p hp => (Finset.mem_filter.mp (h hp)).2)
  · intro h p hp
    exact Finset.mem_filter.mpr ⟨hS hp, (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp).trans h⟩



private theorem rough_iff_card_zero (Z n : ℕ) :
    Rough Z n ↔ (smallPrimeDivisors Z n).card = 0 := by
  rw [Finset.card_eq_zero, smallPrimeDivisors, Finset.filter_eq_empty_iff]
  constructor
  · intro h p hp hdiv
    obtain ⟨hpZ, hpPrime⟩ := Nat.mem_primesLE.mp hp
    exact (not_lt_of_ge hpZ) (h p hpPrime hdiv)
  · intro h p hp hdiv
    by_contra! hle
    exact h (Nat.mem_primesLE.mpr ⟨hle, hp⟩) hdiv

private theorem truncation_layer_card (Z j n : ℕ) :
    ((Z.primesLE.powersetCard j).filter (fun S => (∏ p ∈ S, p) ∣ n)).card =
      (smallPrimeDivisors Z n).card.choose j := by
  have hfilter : (Z.primesLE.powersetCard j).filter (fun S => (∏ p ∈ S, p) ∣ n) =
      (smallPrimeDivisors Z n).powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hdiv⟩
      exact ⟨(subset_smallPrimeDivisors_iff hS).mpr hdiv, hcard⟩
    · rintro ⟨hS, hcard⟩
      have hSZ : S ⊆ Z.primesLE := hS.trans (Finset.filter_subset _ _)
      exact ⟨⟨hSZ, hcard⟩, (subset_smallPrimeDivisors_iff hSZ).mp hS⟩
  rw [hfilter, Finset.card_powersetCard]


private theorem roughTrunc_eq_binomial (Z j n : ℕ) :
    roughTrunc Z j n = ∑ k ∈ range j, (-1 : ℂ) ^ k * ((smallPrimeDivisors Z n).card.choose k : ℂ) := by
  let P := smallPrimeDivisors Z n
  have hfilter : Z.primesLE.powerset.filter (fun S => S.card < j ∧ (∏ p ∈ S, p) ∣ n) =
      P.powerset.filter (fun S => S.card < j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hS, hcard, hdiv⟩
      exact ⟨(subset_smallPrimeDivisors_iff hS).mpr hdiv, hcard⟩
    · rintro ⟨hS, hcard⟩
      have hSZ : S ⊆ Z.primesLE := hS.trans (Finset.filter_subset _ _)
      exact ⟨hSZ, hcard, (subset_smallPrimeDivisors_iff hSZ).mp hS⟩
  rw [roughTrunc, hfilter, Finset.sum_filter]
  calc
    _ = ∑ k ∈ range (P.card + 1),
        (P.card.choose k : ℂ) * (if k < j then (-1 : ℂ) ^ k else 0) := by
      simpa only [nsmul_eq_mul] using
        (Finset.sum_powerset_apply_card (x := P) (fun k => if k < j then (-1 : ℂ) ^ k else 0))
    _ = ∑ k ∈ (range (P.card + 1)).filter (fun k => k < j),
        (-1 : ℂ) ^ k * (P.card.choose k : ℂ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k < j <;> simp [hk, mul_comm]
    _ = _ := by
      apply Finset.sum_subset (fun k hk => mem_range.mpr (mem_filter.mp hk).2)
      intro k hk hnot
      have hbig : P.card < k := by
        by_contra! hle
        exact hnot (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), mem_range.mp hk⟩)
      simp [Nat.choose_eq_zero_of_lt hbig]

private theorem alternating_choose_complex (m r : ℕ) :
    (∑ k ∈ range (r + 1), (-1 : ℂ) ^ k * ((m + 1).choose k : ℂ)) =
      (-1 : ℂ) ^ r * (m.choose r : ℂ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := m) (m := r))


theorem norm_rough_sub_roughTrunc_le (Z j n : ℕ) (hj : 0 < j) :
    ‖rough Z n - roughTrunc Z j n‖ ≤
      (((Z.primesLE.powersetCard j).filter (fun S => (∏ p ∈ S, p) ∣ n)).card : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [rough, rough_iff_card_zero, roughTrunc_eq_binomial, truncation_layer_card]
  generalize (smallPrimeDivisors Z n).card = m
  cases m with
  | zero =>
    have hsum : (∑ k ∈ range (r + 1), (-1 : ℂ) ^ k * (Nat.choose 0 k : ℂ)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp
      · intro h
        exact (h (mem_range.mpr (Nat.zero_lt_succ r))).elim
    simp [hsum]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, alternating_choose_complex, zero_sub, norm_neg,
      norm_mul, norm_pow, norm_one, one_pow, one_mul, Complex.norm_natCast]
    exact_mod_cast (show m.choose r ≤ (m + 1).choose (r + 1) by
      rw [Nat.choose_succ_succ]
      omega)


private theorem count_multiples {N d : ℕ} (hd : 0 < d) :
    ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have hbij : ((Icc 1 N).filter (fun n => d ∣ n)).card = (Icc 1 (N / d)).card := by
    refine (Finset.card_bij (fun m _ => d * m) ?_ ?_ ?_).symm
    · intro m hm
      obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm1,
        (Nat.mul_le_mul_left d hmN).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d m⟩
    · intro a _ b _ he
      exact mul_left_cancel₀ hd.ne' he
    · intro n hn
      obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn
      obtain ⟨hm1, hmN⟩ := mem_Icc.mp hn
      have hmpos : 1 ≤ m := by
        by_contra! h
        have hm0 : m = 0 := by omega
        simp [hm0] at hm1
      have hdiv : m ≤ N / d :=
        (Nat.le_div_iff_mul_le hd).mpr (by simpa only [mul_comm] using hmN)
      exact ⟨m, mem_Icc.mpr ⟨hmpos, hdiv⟩, rfl⟩
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

theorem sum_norm_rough_sub_roughTrunc_le_symm (Z j N : ℕ) (hj : 0 < j) :
    (∑ n ∈ Icc 1 N, ‖rough Z n - roughTrunc Z j n‖) ≤
      (N : ℝ) * ∑ S ∈ Z.primesLE.powersetCard j, ∏ p ∈ S, (p : ℝ)⁻¹ := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N,
        (((Z.primesLE.powersetCard j).filter (fun S => (∏ p ∈ S, p) ∣ n)).card : ℝ) :=
      Finset.sum_le_sum fun n _ => norm_rough_sub_roughTrunc_le Z j n hj
    _ = ∑ S ∈ Z.primesLE.powersetCard j,
        (((Icc 1 N).filter (fun n => (∏ p ∈ S, p) ∣ n)).card : ℝ) := by
      simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ S ∈ Z.primesLE.powersetCard j, (N : ℝ) * ∏ p ∈ S, (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro S hS
      have hP : 0 < ∏ p ∈ S, p :=
        Finset.prod_pos fun p hp =>
          (Nat.prime_of_mem_primesLE ((Finset.mem_powersetCard.mp hS).1 hp)).pos
      rw [count_multiples hP, Finset.prod_inv_distrib, ← Nat.cast_prod, ← div_eq_mul_inv]
      exact Nat.cast_div_le
    _ = _ := (Finset.mul_sum _ _ _).symm


private theorem elementarySymmetric_le {α : Type*} [DecidableEq α] (B : Finset α)
    (f : α → ℝ) (hf : ∀ x ∈ B, 0 ≤ f x) (m : ℕ) :
    (∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x) ≤
      (∑ x ∈ B, f x) ^ m / (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  rw [le_div_iff₀ hm_pos]
  let injSet := (Fintype.piFinset (fun _ : Fin m => B)).filter (fun g : Fin m → α => Function.Injective g)
  have hfiber : (∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x) * (m.factorial : ℝ) =
      ∑ g ∈ injSet, ∏ i : Fin m, f (g i) := by
    have hmap : ∀ g ∈ injSet, Finset.univ.image g ∈ B.powersetCard m := by
      intro g hg
      obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Fintype.mem_piFinset.mp hpi i
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hval : ∀ g ∈ injSet.filter (fun g => Finset.univ.image g = S),
        ∏ i : Fin m, f (g i) = ∏ x ∈ S, f x := by
      intro g hg
      obtain ⟨hgi, hge⟩ := Finset.mem_filter.mp hg
      rw [← hge, Finset.prod_image fun i _ j _ h => (Finset.mem_filter.mp hgi).2 h]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have heq_card : (injSet.filter (fun g => Finset.univ.image g = S)).card = Fintype.card (Fin m ≃ S) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g hg =>
        Equiv.ofBijective (fun i => ⟨g i, by
          rw [← (Finset.mem_filter.mp hg).2]
          exact Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
          ⟨fun i j h => (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => by
             rw [← (Finset.mem_filter.mp hg).2] at hx
             obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
             exact ⟨i, Subtype.ext hi⟩⟩) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro g₁ _ g₂ _ h
        ext i
        exact congrArg Subtype.val (Equiv.congr_fun h i)
      · intro e _
        refine ⟨fun i => (e i).1, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hSB (e i).2,
            fun i j h => e.injective (Subtype.ext h)⟩, ?_⟩, ?_⟩
        · ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        · ext i
          rfl
    rw [heq_card, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
  rw [hfiber]
  calc
    _ ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin m => B), ∏ i : Fin m, f (g i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g hg _ =>
        Finset.prod_nonneg fun i _ => hf (g i) (Fintype.mem_piFinset.mp hg i)
    _ = _ := by
      rw [← Finset.prod_univ_sum (fun _ : Fin m => B) (fun _ x => f x), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]


theorem sum_norm_rough_sub_roughTrunc_le (Z j N : ℕ) (hj : 0 < j) :
    (∑ n ∈ Icc 1 N, ‖rough Z n - roughTrunc Z j n‖) ≤
      (N : ℝ) * (∑ p ∈ Z.primesLE, (p : ℝ)⁻¹) ^ j / (j.factorial : ℝ) := by
  calc
    _ ≤ (N : ℝ) * ∑ S ∈ Z.primesLE.powersetCard j, ∏ p ∈ S, (p : ℝ)⁻¹ :=
      sum_norm_rough_sub_roughTrunc_le_symm Z j N hj
    _ ≤ (N : ℝ) * ((∑ p ∈ Z.primesLE, (p : ℝ)⁻¹) ^ j / (j.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (elementarySymmetric_le Z.primesLE (fun p => (p : ℝ)⁻¹) (fun _ _ => by positivity) j)
        (Nat.cast_nonneg N)
    _ = _ := (mul_div_assoc _ _ _).symm

end SmoothPred

end


section
namespace SmoothPred

open Filter Finset
open scoped BigOperators Classical


noncomputable def roughOrder (x : ℕ) : ℕ :=
  ⌈(Real.log (Real.log (x : ℝ))) ^ 2⌉₊

private theorem tendsto_log_nat :
    Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_loglog_nat :
    Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat



theorem eventually_roughCut_pow_roughOrder_le {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (roughCut κ x : ℝ) ^ roughOrder x ≤ (x : ℝ) ^ ε := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hκ).bound
    (show 0 < ε / 2 by positivity)
  filter_upwards [tendsto_log_nat.eventually hsmall, tendsto_log_nat.eventually_gt_atTop 0,
    tendsto_loglog_nat.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with x hsmallx hlogx hQ hx
  let L := Real.log (x : ℝ)
  let Q := Real.log L
  have hLpos : 0 < L := hlogx
  have hQone : 1 ≤ Q := hQ
  have hXpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x from hx)
  change ‖Q ^ (2 : ℝ)‖ ≤ (ε / 2) * ‖L ^ κ‖ at hsmallx
  have hQsmall : Q ^ 2 ≤ (ε / 2) * L ^ κ := by
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg Q),
      Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le κ)] using hsmallx
  have hceil : (roughOrder x : ℝ) < Q ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg Q)
  have hQsq : 1 ≤ Q ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hQone 2
  have hj : (roughOrder x : ℝ) ≤ ε * L ^ κ := by linarith only [hceil, hQsq, hQsmall]
  have hprod : (roughOrder x : ℝ) * L ^ (1 - κ) ≤ L * ε := by
    calc
      _ ≤ (ε * L ^ κ) * L ^ (1 - κ) :=
        mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hLpos.le _)
      _ = (L ^ (1 - κ) * L ^ κ) * ε := by ring
      _ = _ := by rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one]
  calc
    _ ≤ Real.exp (L ^ (1 - κ)) ^ roughOrder x :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) _
    _ = Real.exp ((roughOrder x : ℝ) * L ^ (1 - κ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (L * ε) := Real.exp_le_exp.mpr hprod
    _ = _ := (Real.rpow_def_of_pos hXpos ε).symm

private theorem eventually_rough_harmonic_le {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ x : ℕ in atTop,
      (∑ p ∈ (roughCut κ x).primesLE, (p : ℝ)⁻¹) ≤ 2 * Real.log (Real.log (x : ℝ)) := by
  let C := 2 * Mertens.mertensOneBound
  let M := Mertens.meisselMertensConstant
  filter_upwards [eventually_roughCut_subpower hκ zero_lt_one,
    tendsto_log_nat.eventually_ge_atTop 1, tendsto_loglog_nat.eventually_ge_atTop (M + C),
    eventually_ge_atTop (2 : ℕ)] with x hcut hlog hloglog hx
  let Q := Real.log (Real.log (x : ℝ))
  have hlogpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hloglog' : M + C ≤ Q := hloglog
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hZx : roughCut κ x ≤ x := by
    exact_mod_cast (show (roughCut κ x : ℝ) ≤ (x : ℝ) by simpa only [Real.rpow_one] using hcut)
  have habs : |(∑ p ∈ x.primesLE, (p : ℝ)⁻¹) - (Q + M)| ≤ C / Real.log (x : ℝ) := by
    simpa only [Nat.floor_natCast] using Mertens.abs_mertens_two_sub_le hxR
  have hCpos : 0 < C := mul_pos zero_lt_two Mertens.mertensOneBound_pos
  have hC : C / Real.log (x : ℝ) ≤ C := by
    apply (div_le_iff₀ hlogpos).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog hCpos.le
  calc
    _ ≤ ∑ p ∈ x.primesLE, (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpZ, hpPrime⟩ := Nat.mem_primesLE.mp hp
        exact Nat.mem_primesLE.mpr ⟨hpZ.trans hZx, hpPrime⟩
      · intro _ _ _
        positivity
    _ ≤ 2 * Q := by
      have hh := (le_abs_self _).trans habs
      linarith only [hh, hC, hloglog']



theorem eventually_sum_norm_roughTrunc_le {κ A : ℝ} (hκ : 0 < κ) (hA : 0 < A) :
    ∀ᶠ x : ℕ in atTop, ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, ‖rough (roughCut κ x) n -
        roughTrunc (roughCut κ x) (roughOrder x) n‖) ≤
        (N : ℝ) / (Real.log (x : ℝ)) ^ A := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  filter_upwards [eventually_rough_harmonic_le hκ, tendsto_log_nat.eventually_gt_atTop 0,
    tendsto_loglog_nat.eventually_ge_atTop 1,
    tendsto_loglog_nat.eventually_ge_atTop ((8 + A) / Real.log 4)] with x hH hL hQ hQlarge
  intro N
  let L := Real.log (x : ℝ)
  let Q := Real.log L
  let j := roughOrder x
  let Z := roughCut κ x
  let H := ∑ p ∈ Z.primesLE, (p : ℝ)⁻¹
  have hHnonneg : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  have hHle : H ≤ 2 * Q := hH
  have hLpos : 0 < L := hL
  have hQone : 1 ≤ Q := hQ
  have hQnonneg : 0 ≤ Q := zero_le_one.trans hQone
  have hjlow : Q ^ 2 ≤ (j : ℝ) := Nat.le_ceil (Q ^ 2)
  have hjposR : 0 < (j : ℝ) := (sq_pos_of_pos (zero_lt_one.trans_le hQone)).trans_le hjlow
  have hjpos : 0 < j := by exact_mod_cast hjposR
  have hcoeff : 8 + A ≤ Q * Real.log 4 := (div_le_iff₀ hlog4).mp hQlarge
  have hsq : (8 + A) * Q ≤ Q ^ 2 * Real.log 4 := by
    calc
      _ ≤ (Q * Real.log 4) * Q := mul_le_mul_of_nonneg_right hcoeff hQnonneg
      _ = _ := by ring
  have hjlog := mul_le_mul_of_nonneg_right hjlow hlog4.le
  have hExp : 4 * H - (j : ℝ) * Real.log 4 ≤ -(A * Q) := by
    linarith only [hHle, hsq, hjlog]
  have hscaled : H ^ j / (j.factorial : ℝ) ≤ Real.exp (4 * H) / (4 : ℝ) ^ j := by
    apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) j)).mpr
    calc
      _ = (4 * H) ^ j / (j.factorial : ℝ) := by rw [mul_pow]; ring
      _ ≤ _ := Real.pow_div_factorial_le_exp (4 * H) (by positivity) j
  have htail : H ^ j / (j.factorial : ℝ) ≤ 1 / L ^ A := by
    calc
      _ ≤ Real.exp (4 * H) / (4 : ℝ) ^ j := hscaled
      _ ≤ Real.exp (-(A * Q)) := by
        rw [show (4 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 4) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)], ← Real.exp_sub]
        exact Real.exp_le_exp.mpr hExp
      _ = _ := by
        rw [Real.rpow_def_of_pos hLpos A, one_div, ← Real.exp_neg]
        change Real.exp (-(A * Q)) = Real.exp (-(Q * A))
        rw [mul_comm A Q]
  calc
    _ ≤ (N : ℝ) * H ^ j / (j.factorial : ℝ) := sum_norm_rough_sub_roughTrunc_le Z j N hjpos
    _ = (N : ℝ) * (H ^ j / (j.factorial : ℝ)) := mul_div_assoc _ _ _
    _ ≤ (N : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg N)
    _ = _ := by ring

end SmoothPred

end


section
namespace SmoothPred

open ArithmeticFunction Filter Finset
open scoped BigOperators Classical


noncomputable def truncVaughanLog (U x X Z j : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) * rough Z d *
    ∑ k ∈ Ioc (x / d) (X / d), roughTrunc Z j k * (Real.log (k : ℝ) : ℂ) * H (d * k)


noncomputable def truncVaughanShort (U x X Z j : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 U, ∑ ℓ ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) * (vonMangoldt ℓ : ℂ) *
    rough Z (d * ℓ) *
      ∑ k ∈ Ioc (x / (d * ℓ)) (X / (d * ℓ)), roughTrunc Z j k * H (d * ℓ * k)

private theorem norm_rough_le_one (Z n : ℕ) : ‖rough Z n‖ ≤ 1 := by
  by_cases h : Rough Z n <;> simp [rough, h]

private theorem norm_moebius_le_one (n : ℕ) : ‖((moebius n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem norm_log_le_log {n X : ℕ} (hn : 0 < n) (hnX : n ≤ X) :
    ‖(Real.log (n : ℝ) : ℂ)‖ ≤ Real.log (X : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n)]
  exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnX)

private theorem norm_short_factor_le (Z d ℓ X : ℕ) (hℓ : 0 < ℓ) (hℓX : ℓ ≤ X) :
    ‖((moebius d : ℤ) : ℂ) * (vonMangoldt ℓ : ℂ) * rough Z (d * ℓ)‖ ≤ Real.log (X : ℝ) := by
  have hΛ : vonMangoldt ℓ ≤ Real.log (X : ℝ) :=
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hℓ) (by exact_mod_cast hℓX))
  have hμΛ : ‖((moebius d : ℤ) : ℂ)‖ * vonMangoldt ℓ ≤ Real.log (X : ℝ) := by
    simpa only [one_mul] using mul_le_mul (norm_moebius_le_one d) hΛ vonMangoldt_nonneg zero_le_one
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  simpa only [mul_one] using mul_le_mul hμΛ (norm_rough_le_one Z (d * ℓ)) (norm_nonneg _)
    (Real.log_natCast_nonneg X)

private theorem product_mem_Ioc {x X d k : ℕ} (hd : 0 < d)
    (hk : k ∈ Ioc (x / d) (X / d)) : d * k ∈ Ioc x X := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hk
  exact mem_Ioc.mpr ⟨by simpa only [mul_comm k d] using (Nat.div_lt_iff_lt_mul hd).mp hl,
    by simpa only [mul_comm k d] using (Nat.le_div_iff_mul_le hd).mp hu⟩

private theorem harmonic_le_log {U X : ℕ} (hUX : U ≤ X) (hX : 1 ≤ X) :
    (∑ d ∈ Icc 1 U, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (X : ℝ) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (sum_inv_nat_le_one_add_log X hX)
  · intro d hd
    obtain ⟨hd₁, hdU⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨hd₁, hdU.trans hUX⟩
  · intro _ _ _
    positivity

private theorem norm_trunc_row_le (x X d Z j : ℕ) (a : ℂ) (G : ℕ → ℂ) (C W E : ℝ)
    (ha : ‖a‖ ≤ C) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (herr : ∀ N : ℕ, (∑ k ∈ Icc 1 N, ‖rough Z k - roughTrunc Z j k‖) ≤ (N : ℝ) * E)
    (hG : ∀ k ∈ Ioc (x / d) (X / d), ‖G k‖ ≤ W) :
    ‖a * (∑ k ∈ Ioc (x / d) (X / d), rough Z k * G k) -
        a * (∑ k ∈ Ioc (x / d) (X / d), roughTrunc Z j k * G k)‖ ≤
      C * W * (X : ℝ) * E * (1 / (d : ℝ)) := by
  let I := Ioc (x / d) (X / d)
  have hI : I ⊆ Icc 1 (X / d) := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hlo, hhi⟩
  have herrI : (∑ k ∈ I, ‖rough Z k - roughTrunc Z j k‖) ≤ ((X / d : ℕ) : ℝ) * E :=
    (Finset.sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => norm_nonneg _).trans (herr (X / d))
  have hin : ‖∑ k ∈ I, (rough Z k - roughTrunc Z j k) * G k‖ ≤ W * (((X / d : ℕ) : ℝ) * E) := by
    calc
      _ ≤ ∑ k ∈ I, ‖(rough Z k - roughTrunc Z j k) * G k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ I, W * ‖rough Z k - roughTrunc Z j k‖ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, mul_comm W]
        exact mul_le_mul_of_nonneg_left (hG k hk) (norm_nonneg _)
      _ = W * ∑ k ∈ I, ‖rough Z k - roughTrunc Z j k‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left herrI hW
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [norm_mul]
  have hC := (norm_nonneg a).trans ha
  calc
    _ ≤ C * (W * (((X / d : ℕ) : ℝ) * E)) := mul_le_mul ha hin (norm_nonneg _) hC
    _ ≤ C * (W * (((X : ℝ) / (d : ℝ)) * E)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Nat.cast_div_le hE) hW) hC
    _ = _ := by ring

theorem norm_roughVaughanLog_sub_truncVaughanLog_le (U x X Z j : ℕ) (hUX : U ≤ X)
    (hX : 1 ≤ X) (H : ℕ → ℂ) (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hH : ∀ n ∈ Ioc x X, ‖H n‖ ≤ M)
    (herr : ∀ N : ℕ, (∑ k ∈ Icc 1 N, ‖rough Z k - roughTrunc Z j k‖) ≤ (N : ℝ) * E) :
    ‖roughVaughanLog U x X Z H - truncVaughanLog U x X Z j H‖ ≤
      M * Real.log (X : ℝ) * (X : ℝ) * E * (1 + Real.log (X : ℝ)) := by
  unfold roughVaughanLog truncVaughanLog
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 U, M * Real.log (X : ℝ) * (X : ℝ) * E * (1 / (d : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have ha : ‖((moebius d : ℤ) : ℂ) * rough Z d‖ ≤ 1 := by
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (norm_moebius_le_one d) (norm_rough_le_one Z d)
          (norm_nonneg _) zero_le_one
      have hrow := norm_trunc_row_le x X d Z j (((moebius d : ℤ) : ℂ) * rough Z d)
        (fun k => (Real.log (k : ℝ) : ℂ) * H (d * k)) 1 (M * Real.log (X : ℝ)) E
        ha (mul_nonneg hM (Real.log_natCast_nonneg X)) hE herr (by
          intro k hk
          have hk0 : 0 < k := (Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1
          have hkX : k ≤ X := (mem_Ioc.mp hk).2.trans (Nat.div_le_self X d)
          rw [norm_mul, mul_comm M]
          exact mul_le_mul (norm_log_le_log hk0 hkX) (hH _ (product_mem_Ioc hd0 hk))
            (norm_nonneg _) (Real.log_natCast_nonneg X))
      simpa only [one_mul, mul_assoc] using hrow
    _ = (M * Real.log (X : ℝ) * (X : ℝ) * E) * ∑ d ∈ Icc 1 U, (1 : ℝ) / (d : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_log hUX hX)
      (by positivity [Real.log_natCast_nonneg X])

theorem norm_roughVaughanShort_sub_truncVaughanShort_le (U x X Z j : ℕ) (hUX : U ≤ X)
    (hX : 1 ≤ X) (H : ℕ → ℂ) (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hH : ∀ n ∈ Ioc x X, ‖H n‖ ≤ M)
    (herr : ∀ N : ℕ, (∑ k ∈ Icc 1 N, ‖rough Z k - roughTrunc Z j k‖) ≤ (N : ℝ) * E) :
    ‖roughVaughanShort U x X Z H - truncVaughanShort U x X Z j H‖ ≤
      M * Real.log (X : ℝ) * (X : ℝ) * E * (1 + Real.log (X : ℝ)) ^ 2 := by
  unfold roughVaughanShort truncVaughanShort
  simp_rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
  let C := M * Real.log (X : ℝ) * (X : ℝ) * E
  calc
    _ ≤ ∑ d ∈ Icc 1 U, ∑ ℓ ∈ Icc 1 U, C * (1 / (d : ℝ)) * (1 / (ℓ : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hℓ0 : 0 < ℓ := (mem_Icc.mp hℓ).1
      have hℓX : ℓ ≤ X := (mem_Icc.mp hℓ).2.trans hUX
      have hrow := norm_trunc_row_le x X (d * ℓ) Z j
        (((moebius d : ℤ) : ℂ) * (vonMangoldt ℓ : ℂ) * rough Z (d * ℓ))
        (fun k => H (d * ℓ * k)) (Real.log (X : ℝ)) M E
        (norm_short_factor_le Z d ℓ X hℓ0 hℓX) hM hE herr
        (fun k hk => hH _ (product_mem_Ioc (Nat.mul_pos hd0 hℓ0) hk))
      refine hrow.trans_eq ?_
      simp only [C, Nat.cast_mul, one_div, mul_inv_rev]
      ring
    _ = C * (∑ d ∈ Icc 1 U, (1 : ℝ) / (d : ℝ)) ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (harmonic_le_log hUX hX) 2)
      (by positivity [Real.log_natCast_nonneg X])

private theorem dyadic_log_error_le (x X : ℕ) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hx : 2 ≤ x) (hxX : x ≤ X) (hX : X ≤ 2 * x) (hL : 1 ≤ Real.log (x : ℝ))
    (hlarge : 36 * M / ε ≤ Real.log (x : ℝ)) :
    M * Real.log (X : ℝ) * (X : ℝ) * ((Real.log (x : ℝ)) ^ (4 : ℕ))⁻¹ *
      (1 + Real.log (X : ℝ)) ^ 2 ≤ ε * (x : ℝ) := by
  let L := Real.log (x : ℝ)
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : 0 < (x : ℝ) := zero_lt_two.trans_le hxR
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXR : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hX
  have hlog : Real.log (X : ℝ) ≤ 2 * L := by
    calc
      _ ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log hXpos hXR
      _ = Real.log 2 + L := Real.log_mul (by norm_num) hxpos.ne'
      _ ≤ 2 * L := by linarith only [Real.log_le_log zero_lt_two hxR]
  have hone : 1 + Real.log (X : ℝ) ≤ 3 * L := by linarith only [hL, hlog]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hεL : 36 * M ≤ ε * L := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hlarge
  calc
    _ ≤ M * (2 * L) * (2 * (x : ℝ)) * (L ^ (4 : ℕ))⁻¹ * (3 * L) ^ 2 := by
      gcongr
    _ = 36 * M * (x : ℝ) / L := by
      field_simp [hLpos.ne']
      ring
    _ ≤ _ := by
      apply (div_le_iff₀ hLpos).mpr
      calc
        _ ≤ (ε * L) * (x : ℝ) := mul_le_mul_of_nonneg_right hεL (Nat.cast_nonneg x)
        _ = _ := by ring


theorem eventually_truncVaughan_errors_le {κ M ε : ℝ} (hκ : 0 < κ) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ X : ℕ, x ≤ X → X ≤ 2 * x → ∀ H : ℕ → ℂ,
      (∀ n ∈ Ioc x X, ‖H n‖ ≤ M) →
      ‖roughVaughanLog (vaughanCut x) x X (roughCut κ x) H -
        truncVaughanLog (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ ≤ ε * (x : ℝ) ∧
      ‖roughVaughanShort (vaughanCut x) x X (roughCut κ x) H -
        truncVaughanShort (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ ≤ ε * (x : ℝ) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_sum_norm_roughTrunc_le hκ (by norm_num : (0 : ℝ) < 4),
    eventually_ge_atTop (2 : ℕ), hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (36 * M / ε)]
    with x hxerr hx hL hlarge
  intro X hxX hX H hH
  let E := ((Real.log (x : ℝ)) ^ (4 : ℕ))⁻¹
  have hE : 0 ≤ E := by positivity [Real.log_natCast_nonneg x]
  have hpow : (Real.log (x : ℝ)) ^ (4 : ℝ) = (Real.log (x : ℝ)) ^ (4 : ℕ) := by norm_cast
  have herr (N : ℕ) : (∑ k ∈ Icc 1 N,
      ‖rough (roughCut κ x) k - roughTrunc (roughCut κ x) (roughOrder x) k‖) ≤ (N : ℝ) * E := by
    simpa only [hpow, E, div_eq_mul_inv] using hxerr N
  have hUX := (vaughanCut_le x).trans hxX
  have hXone : 1 ≤ X := by omega
  have hLog := norm_roughVaughanLog_sub_truncVaughanLog_le _ _ _ _ _ hUX hXone H M E hM.le hE hH herr
  have hShort := norm_roughVaughanShort_sub_truncVaughanShort_le _ _ _ _ _ hUX hXone H M E hM.le hE hH herr
  have hcommon := dyadic_log_error_le x X M ε hM.le hε hx hxX hX hL hlarge
  have hone : 1 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_natCast_nonneg X]
  have hsq : 1 + Real.log (X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hone (zero_le_one.trans hone)
  exact ⟨hLog.trans ((mul_le_mul_of_nonneg_left hsq
    (by positivity [Real.log_natCast_nonneg X])).trans hcommon), hShort.trans hcommon⟩

end SmoothPred

end
