import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDivisors
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealMertens
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.EulerAtOnePlus
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
import Conjectures.Goldbach.R32JohnstonThomas.SieveBounds

namespace MaynardEulerShift

open NumberField Finset Filter MaynardPrimeSupport

private theorem shifted_factor {x t : ℝ} (hx : 2 ≤ x) (ht : 0 ≤ t) :
    (1-1/x)⁻¹ ≤ Real.exp ((2*t)*(Real.log x/x)) * (1-x^(-(1+t)))⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let u := 1/x
  let v := x^(-(1+t))
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu : u ≤ 1/2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<2) hx)
  have hsu : 0 < 1-u := by linarith
  have hv : v ≤ u := by
    change x^(-(1+t)) ≤ 1/x
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsv : 0 < 1-v := by linarith
  have hexp : v = u * Real.exp (-(t*Real.log x)) := by
    dsimp [u,v]
    rw [show -(1+t) = -1 + -t by ring, Real.rpow_add hx0, Real.rpow_neg_one,
      Real.rpow_def_of_pos hx0 (-t), one_div, mul_neg, mul_comm (Real.log x) t]
  have hdelta : u-v ≤ u*(t*Real.log x) := by
    rw [hexp]
    have h := Real.add_one_le_exp (-(t*Real.log x))
    nlinarith only [mul_le_mul_of_nonneg_left h hu0.le]
  let w := t*Real.log x*u
  have hw : 0 ≤ w := mul_nonneg (mul_nonneg ht hlog) hu0.le
  have hratio : (1-v)/(1-u) ≤ Real.exp (2*w) := by
    apply le_trans _ (Real.add_one_le_exp _)
    apply (div_le_iff₀ hsu).mpr
    have hm := mul_nonneg hw (show 0 ≤ 1-2*u by linarith)
    have hΔ : u-v ≤ w := hdelta.trans_eq (by dsimp [w]; ring)
    nlinarith only [hΔ,hm]
  have hfinal : (1-u)⁻¹ ≤ Real.exp (2*w) * (1-v)⁻¹ := by
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ hsv).mpr
    exact le_trans (le_of_eq (by ring)) hratio
  have hw' : 2*w = (2*t)*(Real.log x/x) := by dsimp [w,u]; ring
  simpa only [hw',u,v] using hfinal

variable (K : Type*) [Field K] [NumberField K]

private theorem above_card {p : ℕ} (hp : p.Prime) : (above K p).card ≤ Module.finrank ℚ K := by
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  exact (Set.ncard_eq_toFinset_card (I.primesOver (𝓞 K))
    (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) I)).symm.trans_le
    (MaynardPureNorm.primes_above_card_le K I)

private theorem log_norm_div_le {p : ℕ} (hp : p.Prime) {J : Ideal (𝓞 K)} (hJ : J ∈ above K p) :
    Real.log (J.absNorm:ℝ)/(J.absNorm:ℝ) ≤ Real.log (p:ℝ)/(p:ℝ) := by
  obtain ⟨hprime, hlies⟩ := (mem_above K).mp hJ
  have hpower := Ideal.pow_inertiaDeg p J
  have hs := J.inertiaDeg_pos ℤ
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hf : J.inertiaDeg ℤ * p ≤ p^(J.inertiaDeg ℤ) := by
    rw [hk, pow_succ]
    apply Nat.mul_le_mul_right
    exact (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=k))).trans (Nat.pow_le_pow_left hp.two_le k)
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hL : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [←hpower, Nat.cast_pow, Real.log_pow]
  apply (div_le_div_iff₀ (pow_pos hpR _) hpR).mpr
  have hf' : (J.inertiaDeg ℤ:ℝ) * (p:ℝ) ≤ (p:ℝ)^(J.inertiaDeg ℤ) := by exact_mod_cast hf
  nlinarith only [mul_le_mul_of_nonneg_right hf' hL]

private theorem total_log_norm (X : ℕ) :
    ∑ J ∈ primeUnion K X, Real.log (J.absNorm:ℝ)/(J.absNorm:ℝ) ≤
      (Module.finrank ℚ K : ℝ)* ∑ p ∈ rationalPrimes X, Real.log (p:ℝ)/(p:ℝ) := by
  classical
  rw [primeUnion, sum_biUnion (pairwise_disjoint_above K X), mul_sum]
  apply sum_le_sum
  intro p hpm
  have hp : p.Prime := (mem_filter.mp hpm).2
  have hup := above_card K hp
  calc
    _ ≤ ∑ _J ∈ above K p, Real.log (p:ℝ)/(p:ℝ) := sum_le_sum fun J hJ => log_norm_div_le K hp hJ
    _ = ((above K p).card:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hup)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg p))

theorem compare_at_log_shift : ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀,
    ∏ J ∈ primeUnion K X, (1 - 1 / (J.absNorm:ℝ))⁻¹ ≤
      Real.exp (4 * (Module.finrank ℚ K : ℝ)) *
        ∏ J ∈ primeUnion K X, (1 - (J.absNorm:ℝ)^(-(1 + 1/Real.log (X:ℝ))))⁻¹ := by
  obtain ⟨_,_,M,_,_,hM⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main Nat.decidablePrime
  obtain ⟨Y,hY⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop M)
  refine ⟨max 3 Y,le_max_left ..,?_⟩
  intro X hX
  have hX3 : 3 ≤ X := (le_max_left ..).trans hX
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1<X)
  let L := Real.log (X:ℝ)
  let t := 1/L
  have hL : 0 < L := Real.log_pos hx
  have ht : 0 ≤ t := (one_div_pos.mpr hL).le
  have hlog : M ≤ L := hY X ((le_max_right ..).trans hX)
  have hprime : (∑ p ∈ rationalPrimes X, Real.log (p:ℝ)/(p:ℝ)) ≤ 2*L := by
    have h := (abs_le.mp (hM X hX3).1).2
    unfold rationalPrimes
    dsimp [L] at *
    linarith
  let n : ℝ := Module.finrank ℚ K
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hbound : (2*t)*(∑ J ∈ primeUnion K X, Real.log (J.absNorm:ℝ)/(J.absNorm:ℝ)) ≤ 4*n := by
    calc
      _ ≤ (2*t)*(n*(2*L)) := mul_le_mul_of_nonneg_left
        ((total_log_norm K X).trans (mul_le_mul_of_nonneg_left hprime hn)) (by positivity)
      _ = _ := by dsimp [t]; field_simp; ring
  let f := fun J : Ideal (𝓞 K) => (1 - (J.absNorm:ℝ)^(-(1+t)))⁻¹
  have hnn (J : Ideal (𝓞 K)) (hJ : J ∈ primeUnion K X) : 0 ≤ f J := by
    have hq : (1:ℝ) ≤ J.absNorm := by exact_mod_cast (show 1≤J.absNorm from (primeUnion_norm_ge_two K hJ).trans' (by decide))
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)))
  calc
    _ ≤ ∏ J ∈ primeUnion K X, Real.exp ((2*t)*(Real.log (J.absNorm:ℝ)/(J.absNorm:ℝ))) * f J := by
      apply Finset.prod_le_prod₀
      · intro J hJ
        have hq : (1:ℝ) ≤ J.absNorm := by exact_mod_cast (show 1 ≤ J.absNorm from (primeUnion_norm_ge_two K hJ).trans' (by decide))
        exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le hq)).mpr (by simpa using hq)))
      · intro J hJ
        exact shifted_factor (by exact_mod_cast primeUnion_norm_ge_two K hJ) ht
    _ = Real.exp ((2*t)*(∑ J ∈ primeUnion K X, Real.log (J.absNorm:ℝ)/(J.absNorm:ℝ))) * ∏ J ∈ primeUnion K X, f J := by
      rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbound) (prod_nonneg hnn)


theorem rational_prime_mertens_lower : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀,
    c / Real.log (X:ℝ) ≤ ∏ p ∈ rationalPrimes X, MaynardIdealMertens.primeIdealEulerFactor K p := by
  classical
  obtain ⟨C, hC, hDir⟩ := MaynardIdealDirichlet.dirichlet_partial_le K
  obtain ⟨B, hB3, hcomp⟩ := compare_at_log_shift K
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1)
  let D := Real.exp (4*(Module.finrank ℚ K:ℝ))*C
  have hD : 0 < D := mul_pos (Real.exp_pos _) hC
  refine ⟨1/D,one_div_pos.mpr hD,max B T,hB3.trans (le_max_left ..),?_⟩
  intro X hX
  let L := Real.log (X:ℝ)
  let t := 1/L
  have hL₁ : 1 ≤ L := hT X ((le_max_right ..).trans hX)
  have hL := zero_lt_one.trans_le hL₁
  have ht : 0 < t := one_div_pos.mpr hL
  have ht₁ : t ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using hL₁)
  let P := ∏ J ∈ primeUnion K X, (1 - 1/(J.absNorm:ℝ))
  have hP : 0 < P := by
    apply prod_pos
    intro J hJ
    have hq : 1 < (J.absNorm:ℝ) := by exact_mod_cast primeUnion_norm_ge_two K hJ
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hq)).mpr hq)
  have he := MaynardIdealEuler.product_le_uniform_sum_bound (primeUnion K X)
    (fun _ h => mem_primeUnion_properties K h) (1+t) (C/t) (by linarith) (hDir t ht ht₁)
  have hI : P⁻¹ ≤ D*L := by
    calc
      P⁻¹ = ∏ J ∈ primeUnion K X, (1-1/(J.absNorm:ℝ))⁻¹ := (prod_inv_distrib _).symm
      _ ≤ _ := hcomp X ((le_max_left ..).trans hX)
      _ ≤ Real.exp (4*(Module.finrank ℚ K:ℝ))*(C/t) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = _ := by dsimp [D,t]; field_simp
  calc
    _ = (D*L)⁻¹ := by change (1/D)/L = _; field_simp
    _ ≤ (P⁻¹)⁻¹ := (inv_le_inv₀ (mul_pos hD hL) (inv_pos.mpr hP)).mpr hI
    _ = P := inv_inv _
    _ = _ := by
      dsimp [P]
      simp only [prod_primeUnion, MaynardIdealMertens.primeIdealEulerFactor_eq, one_div]

end MaynardEulerShift

namespace MaynardBrunBlocks

open Finset Filter R32JT AnalyticNumberTheory.PrimeDistribution

private theorem prime_inv_interval {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)⁻¹ ≤
      Real.log (Real.log b) - Real.log (Real.log a) + (4*mertensOneBound)/Real.log a := by
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hll : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hdec : 2*mertensOneBound / Real.log b ≤ 2*mertensOneBound / Real.log a :=
    div_le_div_of_nonneg_left (by have := mertensOneBound_pos; positivity) hla hll
  have hsplit : (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime = Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ := by
    ext p
    constructor
    · intro h
      obtain ⟨hI,hpr⟩ := mem_filter.mp h
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hI
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hhi,hpr⟩, fun ha => (not_le_of_gt hlo) (Nat.mem_primesLE.mp ha).1⟩
    · intro h
      obtain ⟨hB,hA⟩ := mem_sdiff.mp h
      obtain ⟨hhi,hpr⟩ := Nat.mem_primesLE.mp hB
      have hlo : ⌊a⌋₊ < p := lt_of_not_ge fun hle => hA (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,hpr⟩
  rw [hsplit, sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hab))]
  have hlow := (abs_le.mp (abs_mertens_two_sub_le ha)).1
  have hupp := (abs_le.mp (abs_mertens_two_sub_le (ha.trans hab))).2
  rw [show 4*mertensOneBound/Real.log a = 2*mertensOneBound/Real.log a + 2*mertensOneBound/Real.log a by ring]
  linarith only [hlow,hupp,hdec]

theorem geometric_interval {q₀ z r : ℕ} (hq : 3 ≤ q₀) (hz : q₀ ≤ z) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1) :
    ∑ p ∈ (Ioc (max q₀ ⌊(z:ℝ)^(γ^(r+1))⌋₊) z).filter Nat.Prime, (p:ℝ)⁻¹ ≤
      ((r+1:ℕ):ℝ)*(-Real.log γ) + 4*mertensOneBound / Real.log (q₀:ℝ) := by
  let u := (z:ℝ)^(γ^(r+1))
  let a := max (q₀:ℝ) u
  have hqR : (2:ℝ) ≤ q₀ := by exact_mod_cast (by omega : 2 ≤ q₀)
  have hqL : 0 < Real.log (q₀:ℝ) := Real.log_pos (by linarith)
  have hzR : (1:ℝ) < z := by exact_mod_cast (by omega : 1<z)
  have hzL : 0 < Real.log (z:ℝ) := Real.log_pos hzR
  have hum : u ≤ (z:ℝ) := calc
    _ ≤ (z:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hzR.le (pow_le_one₀ hγ.le hγ'.le)
    _ = _ := Real.rpow_one _
  have hfloor : ⌊a⌋₊ = max q₀ ⌊u⌋₊ := by
    dsimp only [a]
    rw [Nat.floor_mono.map_max, Nat.floor_natCast]
  have hI := prime_inv_interval (hqR.trans (le_max_left ..) : (2:ℝ)≤a)
    (max_le (by exact_mod_cast hz : (q₀:ℝ) ≤ z) hum : a ≤ z)
  rw [Nat.floor_natCast, hfloor] at hI
  have hγr := pow_pos hγ (r+1)
  have huL : Real.log u = γ^(r+1) * Real.log (z:ℝ) := Real.log_rpow (zero_lt_one.trans hzR) _
  have hlog : Real.log (Real.log u) ≤ Real.log (Real.log a) :=
    Real.log_le_log (huL.symm ▸ mul_pos hγr hzL) (Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hzR) _) (le_max_right ..))
  rw [huL, Real.log_mul hγr.ne' hzL.ne', Real.log_pow] at hlog
  have herr : 4*mertensOneBound/Real.log a ≤ 4*mertensOneBound/Real.log (q₀:ℝ) :=
    div_le_div_of_nonneg_left (by have := mertensOneBound_pos; positivity) hqL
      (Real.log_le_log (by linarith) (le_max_left ..))
  exact hI.trans (by linarith only [hlog,herr])

theorem exists_brun_prime_blocks (g : ℕ → ℝ) (hg : ∀ p, p.Prime → 0 ≤ g p)
    {K : ℝ} {Y₀ : ℕ} (hlocal : ∀ p ≥ Y₀, p.Prime → g p ≤ K/(p:ℝ)) :
    ∃ (q₀ : ℕ) (γ : ℝ), 3 ≤ q₀ ∧ 0 < γ ∧ γ < 1 ∧
      ∀ z ≥ q₀, ∃ (R : ℕ) (I : ℕ → Finset ℕ),
        (∀ i j, i ≠ j → Disjoint (I i) (I j)) ∧
        totalSet I R = (Ioc q₀ z).filter Nat.Prime ∧
        (∀ r < R, ∀ p ∈ I r, (1:ℝ) ≤ p ∧ (p:ℝ) ≤ (z:ℝ)^(γ^r)) ∧
        (∀ r < R, ∑ p ∈ prefixSet I r, g p ≤ ((r+1:ℕ):ℝ)*(42/100:ℝ)) ∧
        (∀ p ∈ totalSet I R, 0 ≤ g p ∧ g p ≤ 1/2000) := by
  let L := max 1 K
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left 1 K)
  let γ := Real.exp (-(1/(4*L)))
  have hγ : 0 < γ := Real.exp_pos _
  have hγ' : γ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr (mul_pos (by norm_num) hL)))
  have hlogγ : -Real.log γ = 1/(4*L) := by dsimp [γ]; rw [Real.log_exp, neg_neg]
  let N := max (max 3 Y₀) ⌈2000*L⌉₊
  obtain ⟨q₀,hq₀⟩ := Filter.eventually_atTop.mp (((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (40*L*mertensOneBound)).and (eventually_ge_atTop N))
  obtain ⟨hlog₀,hN⟩ := hq₀ q₀ le_rfl
  change 40*L*mertensOneBound ≤ Real.log (q₀:ℝ) at hlog₀
  have hq₃ : 3 ≤ q₀ := ((le_max_left 3 Y₀).trans (le_max_left ..)).trans hN
  have hqY : Y₀ ≤ q₀ := ((le_max_right 3 Y₀).trans (le_max_left ..)).trans hN
  have hcut : 2000*L ≤ (q₀:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right ..).trans hN : ⌈2000*L⌉₊≤q₀))
  have hlogpos : 0 < Real.log (q₀:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<q₀))
  have hgp (p : ℕ) (hp : p.Prime) (hpq : q₀ < p) : g p ≤ L/(p:ℝ) :=
    (hlocal p (hqY.trans hpq.le) hp).trans (div_le_div_of_nonneg_right (le_max_right 1 K) (Nat.cast_nonneg p))
  have herr : L*(4*mertensOneBound/Real.log (q₀:ℝ)) ≤ 1/10 := by
    rw [←mul_div_assoc, div_le_iff₀ hlogpos]
    linarith only [hlog₀]
  refine ⟨q₀,γ,hq₃,hγ,hγ',?_⟩
  intro z hz
  obtain ⟨R,I,hdisj,htot,hheight,hpref⟩ := exists_geom_blocks q₀ z γ hq₃ hz hγ hγ'
  refine ⟨R,I,hdisj,htot,hheight,?_,?_⟩
  · intro r hr
    let U := (Ioc (max q₀ ⌊(z:ℝ)^(γ^(r+1))⌋₊) z).filter Nat.Prime
    have H := hpref r hr
    have hw (p : ℕ) (hp : p ∈ prefixSet I r) : g p ≤ L*(p:ℝ)⁻¹ := by
      obtain ⟨hpw,hpr⟩ := mem_filter.mp (H hp)
      exact (hgp p hpr ((le_max_left ..).trans_lt (mem_Ioc.mp hpw).1)).trans_eq (div_eq_mul_inv _ _)
    have hsum : ∑ p ∈ prefixSet I r, g p ≤ L*(∑ p ∈ U, (p:ℝ)⁻¹) := by
      calc
        _ ≤ ∑ p ∈ prefixSet I r, L*(p:ℝ)⁻¹ := sum_le_sum hw
        _ = L*∑ p ∈ prefixSet I r, (p:ℝ)⁻¹ := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg H (fun p _ _ => by positivity)) hL.le
    have hi := geometric_interval (r:=r) hq₃ hz hγ hγ'
    rw [hlogγ] at hi
    have heq : L*(((r+1:ℕ):ℝ)*(1/(4*L))) = ((r+1:ℕ):ℝ)/4 := by field_simp
    have hR : (1:ℝ) ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast (show 1≤r+1 by omega)
    calc
      _ ≤ _ := hsum
      _ ≤ L * (((r+1:ℕ):ℝ) * (1/(4*L)) + 4*mertensOneBound/Real.log (q₀:ℝ)) := mul_le_mul_of_nonneg_left hi hL.le
      _ ≤ _ := by rw [mul_add, heq]; linarith only [herr,hR]
  · intro p hp
    rw [htot] at hp
    obtain ⟨hpw,hpr⟩ := mem_filter.mp hp
    have hpq := (mem_Ioc.mp hpw).1
    have hpR : (0:ℝ) < p := by exact_mod_cast hpr.pos
    refine ⟨hg p hpr,(hgp p hpr hpq).trans ?_⟩
    apply (div_le_iff₀ hpR).mpr
    linarith only [hcut, show (q₀:ℝ) ≤ (p:ℝ) by exact_mod_cast hpq.le]

end MaynardBrunBlocks
