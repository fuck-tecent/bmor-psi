import Conjectures.TwinPrimes.ChenTailGrh

/- The support and character estimates below adapt the corresponding proofs
in Conjectures.TwinPrimes.ChenTailGrh to a smaller cutoff. -/
open ChenSections ChenSections.UpperSupportProof ChenSections.UpperProduct
open ChenSections.UpperErrorProof ChenSections.UpperBranchProof
open ChenSections.UpperMassProof ChenSections.UpperBranchWeights
open Finset Real
open scoped Classical

namespace KFourTail
noncomputable section

private theorem hundred : (10:ℝ)^30 ≤ exp 100 := by
  calc
    _ ≤ (2:ℝ)^100 := by norm_num
    _ ≤ (exp 1)^100 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = exp 100 := by rw [←exp_nat_mul]; norm_num
private theorem cutoff_sets {x : ℝ} (hx : 1 < x) :
    integerInterval 1 x = Ioc 0 (⌈x⌉₊-1) ∧
    primesBelow x = (Icc 1 (⌈x⌉₊-1)).filter Nat.Prime := by
  have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  constructor
  · ext n
    simp only [mem_integerInterval,mem_Ioc,←Nat.lt_ceil]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨by exact_mod_cast ha,by omega⟩
    · rintro ⟨ha,hb⟩
      exact ⟨by exact_mod_cast ha,by omega⟩
  · ext n
    simp only [mem_primesBelow, mem_filter, mem_Icc, ←Nat.lt_ceil]
    constructor
    · rintro ⟨hp,hb⟩
      exact ⟨⟨hp.one_le,by omega⟩,hp⟩
    · rintro ⟨⟨_,hb⟩,hp⟩
      exact ⟨hp,by omega⟩

private theorem short_mertens (h : IntegratedPsiBound) {x : ℝ} (hx : 0 < x)
    (hl : 210 ≤ log x) :
    (∑ p ∈ primesBelow x, log ((p:ℝ)/(p-1))) ≤
      eulerMascheroniConstant + log (log x) + 0.0001 := by
  have hbig : (10:ℝ)^30 ≤ x := hundred.trans ((le_log_iff_exp_le hx).mp (by linarith))
  have hsqrt : (10:ℕ)^14 ≤ Nat.sqrt (⌈x⌉₊-1) := by
    have hnat : (10:ℕ)^28+1 ≤ ⌈x⌉₊ := by
      exact_mod_cast (show (10:ℝ)^28+1 ≤ ⌈x⌉₊ by linarith [Nat.le_ceil x])
    rw [Nat.le_sqrt]
    omega
  obtain ⟨hints,hprimes⟩ := cutoff_sets (show 1 < x by linarith)
  let m := ⌈x⌉₊-1
  have hm : 4 ≤ m := by
    have h' := Nat.sqrt_le (⌈x⌉₊-1)
    dsimp [m]
    nlinarith [hsqrt]
  have hpow : |(∑ p ∈ primesBelow x, log ((p:ℝ)/(p-1))) - weightedMangoldt 1 x| ≤
      3/(Nat.sqrt m:ℝ) := by
    simpa only [weightedMangoldt,hints,hprimes,m] using
      UpperErrorMertensPowers.prime_power_remainder m hm
  have h1 : 3/(Nat.sqrt m:ℝ) ≤ 3/10^14 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hsqrt)
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hne
    simpa [DirichletCharacter.LFunction_modOne_eq] using h 1 1 s hs (Or.inr hne)
  have hM := UpperErrorMertensLimit.mangoldt_from_interval (show 23 ≤ x by linarith)
    (fun v hv => TwinSections.BridgeAbel.weightedMangoldt_from_rh hRH
      (show 100 ≤ x by linarith) hv)
  have hs : (10:ℝ)^30 * (log x/2-100+1) ≤ √x := by
    rw [sqrt_eq_rpow,rpow_def_of_pos hx,show log x*(1/2) = 100+(log x/2-100) by ring,exp_add]
    exact mul_le_mul hundred (add_one_le_exp _) (by linarith) (exp_pos _).le
  have h2 : (0.3 * log x + 0.5) / √x ≤ 0.00001 := by
    rw [div_le_iff₀ (sqrt_pos.mpr hx)]
    linarith
  linarith only [(abs_le.mp (hpow.trans h1)).2,(abs_le.mp (hM.trans h2)).2]

private theorem product_growth (h : IntegratedPsiBound) {x : ℝ} (hx : 0 < x)
    (hl : 210 ≤ log x) :
    2 ≤ 1.001 * reciprocalPrimeProduct x (x^2) := by
  have hx2 : 2 < x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hxx : x ≤ x^2 := by nlinarith
  have hl2 : 409.4 ≤ log (x^2) := by rw [log_pow]; norm_num; linarith
  have hL := (abs_le.mp (UpperErrorMertens.logs_from_integratedPsi h
    (pow_pos hx 2) (by linarith))).2
  have hU := short_mertens h hx hl
  have he : primesBelow (x^2) = primesBelow x ∪ primeInterval x (x^2) := by
    ext p
    simp only [mem_primesBelow,mem_union,mem_primeInterval]
    grind
  have hdis : Disjoint (primesBelow x) (primeInterval x (x^2)) :=
    disjoint_left.mpr fun _ ha hb =>
      (mem_primesBelow.mp ha).2.not_ge (mem_primeInterval.mp hb).2.1
  rw [he,sum_union hdis,log_pow,Nat.cast_ofNat,
    log_mul (by norm_num) (by linarith : log x ≠ 0)] at hL
  have hlower : (∑ p ∈ primeInterval x (x^2), log ((p:ℝ)/(p-1))) ≤
      log (reciprocalPrimeProduct x (x^2)) := by
    unfold reciprocalPrimeProduct
    rw [Real.log_prod (fun p hp => (inv_pos.mpr (strict_factor_pos p
      (hx2.trans_le (mem_primeInterval.mp hp).2.1))).ne')]
    refine sum_le_sum fun p hp => ?_
    have hp2 := hx2.trans_le (mem_primeInterval.mp hp).2.1
    apply log_le_log (div_pos (by linarith) (by linarith))
    rw [← one_div,div_le_div_iff₀ (by linarith) (strict_factor_pos p hp2)]
    unfold sieveFactor
    have hp1 : 0 < (p:ℝ) - 1 := by linarith
    field_simp
    nlinarith
  have hlog : 0.0002 ≤ log 1.001 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1.001:ℝ)⁻¹)
    rw [log_inv] at hh
    norm_num at hh
    linarith
  have hr := reciprocalPrimeProduct_pos x (x^2) hx2
  apply (log_le_log_iff (by norm_num) (by positivity)).mp
  rw [log_mul (by norm_num) hr.ne']
  linarith only [hL,hU,hlower,hlog]

private theorem label_lower (h : IntegratedPsiBound) (p : ℕ) (x : ℝ)
    (hp : p.Prime) (hp23 : 23 ≤ p) (hpx : (p:ℝ) < x) (hl : 210 ≤ log x) :
    0.9879 * log p - max (UpperSupport.primeLabelLoss p) 0 ≤ 1.001 * primeLabelLeft x p := by
  have hp2 : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have hx : 0 < x := by linarith
  have hxx : x ≤ x^2 := by nlinarith
  have hl2 : 409.4 ≤ log (x^2) := by rw [log_pow]; norm_num; linarith
  apply (tail_prod h p (x^2) hp hp23 (hpx.trans_le hxx) hl2).trans
  have he : primeInterval p (x^2) = primeInterval p x ∪ primeInterval x (x^2) := by
    ext q
    simp only [mem_primeInterval,mem_union]
    grind
  have hdis : Disjoint (primeInterval p x) (primeInterval x (x^2)) :=
    disjoint_left.mpr fun _ ha hb =>
      (mem_primeInterval.mp ha).2.2.not_ge (mem_primeInterval.mp hb).2.1
  have hprod : reciprocalPrimeProduct p (x^2) =
      reciprocalPrimeProduct p x * reciprocalPrimeProduct x (x^2) := by
    unfold reciprocalPrimeProduct
    rw [he,prod_union hdis]
  have hr := reciprocalPrimeProduct_pos (p:ℝ) x hp2
  have ht := reciprocalPrimeProduct_pos x (x^2) (by linarith)
  have hlog : 0 < log x := by linarith
  unfold primeLabelLeft
  rw [hprod,log_pow,Nat.cast_ofNat]
  have hg := product_growth h hx hl
  field_simp
  linarith

theorem retained_real_modulus_short (hprod : IntegratedPsiBound)
    (x level : ℝ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hx : 210 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ level) :
    Real.log (realModulus small large : ℝ) ≤ (1.001*level+25)/0.9879+15.4 := by
  have hbound := UpperSupport.prime_modulus_support large (fun p => 1.001 * label p) (1.001 * level)
    (fun p hp => ⟨(hl p hp).1,(hl p hp).2.1⟩)
    (by
      intro p hp
      have hm := hl p hp
      exact (label_lower hprod p x hm.1 hm.2.1 hm.2.2 hx).trans
        (mul_le_mul_of_nonneg_left (hlabel p hp) (by norm_num)))
    (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hretain (by norm_num))
  have hspos : 0 < (∏ p ∈ small, p : ℕ) := Finset.prod_pos fun p hp =>
    (smallPrime_bounds (hs hp)).1.pos
  have hlpos : 0 < (∏ p ∈ large, p : ℕ) := Finset.prod_pos fun p hp => (hl p hp).1.pos
  unfold realModulus
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hspos.ne') (by exact_mod_cast hlpos.ne')]
  have hlog : Real.log ((∏ p ∈ large, p : ℕ) : ℝ) = ∑ p ∈ large, Real.log p := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hl p hp).1.ne_zero)]
  rw [hlog]
  linarith [smallModulus_log small hs]
private theorem labels_sorted_short (x : ℝ) (label : ℕ → ℝ) (ps : List ℕ)
    (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hsort : ps.Pairwise (· > ·)) : (ps.map label).Pairwise (· ≥ ·) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hord,htail⟩ := List.pairwise_cons.mp hsort
    apply List.pairwise_cons.mpr
    constructor
    · intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      have hq' := hpr q (List.mem_cons_of_mem _ hq)
      have hp' := hpr p (by simp)
      have h2 : (2:ℝ) < q := by exact_mod_cast (show 2<q by omega)
      exact ((hlabel q (List.mem_cons_of_mem _ hq)).2.trans
        (ordered_prime_labels x q p hq'.1 h2 (hord q hq) hp'.2.2)).trans
        (hlabel p (by simp)).1
    · exact ih (fun q hq => hpr q (List.mem_cons_of_mem _ hq))
        (fun q hq => hlabel q (List.mem_cons_of_mem _ hq)) htail
theorem rosser_word_modulus_short (hprod : IntegratedPsiBound)
    (x level : ℝ) (ps w : List ℕ) (small : Finset ℕ) (upper : Bool) (label : ℕ → ℝ)
    (hx : 210 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hsmall : small ⊆ smallPrimes) (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hw : w ∈ retainedWords (labelPasses label level) upper ps []) :
    Real.log (((∏ p ∈ small, p) * w.prod : ℕ) : ℝ) ≤ (1.001*level+25)/0.9879+15.4 := by
  have hsub := retained_sublist _ upper ps [] w hw
  have hnd : w.Nodup := (hsort.imp (fun hab => ne_of_gt hab)).sublist hsub
  have hsum := retained_label_sum label level upper ps w (by linarith)
    (by
      intro p hp
      have hm := hpr p hp
      have h2 : (2:ℝ) < p := by exact_mod_cast (show 2<p by omega)
      have hleft : 0 ≤ primeLabelLeft x p :=
        div_nonneg (by linarith) (reciprocalPrimeProduct_pos p x h2).le
      exact ⟨hleft.trans (hlabel p hp).1,
        ((hlabel p hp).2.trans (primeLabelRight_le_log x p hm.1 h2 hm.2.2)).trans hlevel⟩)
    (labels_sorted_short x label ps hpr hlabel hsort) hw
  have hb := retained_real_modulus_short hprod x level small w.toFinset label hx hsmall
    (fun p hp => hpr p (hsub.subset (List.mem_toFinset.mp hp)))
    (fun p hp => (hlabel p (hsub.subset (List.mem_toFinset.mp hp))).1)
    (by simpa only [List.sum_toFinset _ hnd] using hsum)
  simpa [realModulus,List.prod_toFinset _ hnd] using hb
theorem full_word_support_short (hprod : IntegratedPsiBound) (x level : ℝ)
    (ps ss w : List ℕ) (upper : Bool) (label : ℕ → ℝ)
    (hx : 210 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hs : ∀ p ∈ ss, p ∈ smallPrimes) (hss : ss.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hw : w ∈ retainedWords (fullPasses (labelPasses label level)) upper (ps++ss) []) :
    Real.log (w.prod : ℝ) ≤ (1.001*level+25)/0.9879+15.4 := by
  obtain ⟨b,a,rfl,hb,ha⟩ := retainedWords_split _ ps ss upper [] w hw
  rw [retainedWords_full_large _ _ (fun p h => (hp p h).2.1)] at hb
  have hnd := hss.sublist ha
  have h := rosser_word_modulus_short hprod x level ps b a.toFinset upper label hx hlevel
    (fun p h => hs p (ha.subset (List.mem_toFinset.mp h))) hp hsort hlabel hb
  simpa [List.prod_toFinset _ hnd,mul_comm] using h
open MeasureTheory
theorem canRow_support_short (hprod : IntegratedPsiBound) (N : ℕ) (x s : ℝ) (upper : Bool)
    (he : Even N) (hx : 210 ≤ Real.log x) (hx1 : 1 < x) (hs : 1 ≤ s)
    (d : ℕ) (hd : d ∈ (canRow N x s upper).divisors) :
    Real.log d ≤ (1.001*(s*Real.log x)+25)/0.9879+15.4 := by
  classical
  by_contra! hlarge
  apply (Finset.mem_filter.mp hd).2
  unfold meanCoefficient
  calc
    _ = ∫ _ : Fin (sortedPrimes x).length → ℝ, (0:ℝ)
          ∂allLabelLaw (sortedPrimes x).length (indexedDensity x) := by
      apply integral_congr_ae
      filter_upwards [sampleLabel_window_ae x hx1] with σ hwin
      unfold retainedCoefficient
      split
      next => rfl
      next w hfind =>
        have hw := List.mem_of_find?_eq_some hfind
        have hwd : w.prod = d := by simpa using List.find?_some hfind
        rw [← labelPasses_scale (sampleLabel x σ) s (Real.log x) (Real.log_pos hx1)] at hw
        have hb := full_word_support_short hprod x (s*Real.log x) (largePrimesList N x)
          (exactSmallPrimesList N x) w upper (fun p => sampleLabel x σ p * Real.log x) hx
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Real.log_pos hx1).le])
          (fun _ hh => smallList_smallPrimes he hh) (Finset.sort_nodup _ _)
          (fun p hh => ⟨(mem_primeInterval.mp (largeList_primeInterval hh)).1,(mem_largeList.mp hh).2,
            (mem_primeInterval.mp (largeList_primeInterval hh)).2.2⟩)
          (largeList_sort N x) (fun p hh => ⟨(hwin p (largeList_primeInterval hh)).1.le,
            (hwin p (largeList_primeInterval hh)).2⟩) hw
        rw [hwd] at hb
        exact (not_lt_of_ge hb hlarge).elim
    _ = 0 := by simp

private theorem product_lower (h : IntegratedPsiBound) (N : ℕ)
    (he : Even N) (hn : N ≠ 0) (hl : 1150 ≤ log N) {z : ℝ} (hz : z ≤ N) :
    0.5 / log N ≤ sieveProduct N z := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 < log N := by linarith
  have h5 : log ((N^5:ℕ):ℝ) = 5 * log N := by rw [Nat.cast_pow,log_pow]; norm_num
  have hbig := (UpperErrorMertens.ordinary_product_from_integratedPsi h (N^5) N
    (pow_ne_zero _ hn) (he.pow_of_ne_zero (by norm_num))
    (by rw [h5]; linarith) hN (by rw [h5]; linarith)).1
  have h0 : 0.5 / log N ≤ sieveProduct (N^5) N :=
    le_trans (div_le_div_of_nonneg_right
      (by linarith [UpperErrors.singularSeries_gt (N^5)]) hlog.le) hbig
  have hsub : eligiblePrimes N z ⊆ eligiblePrimes (N^5) N := by
    intro p hp
    obtain ⟨⟨hpp,hpz⟩,hnd⟩ := mem_eligible.mp hp
    exact mem_eligible.mpr ⟨⟨hpp,hpz.trans_le hz⟩,fun hd => hnd (hpp.dvd_of_dvd_pow hd)⟩
  have hsmall : ∏ p ∈ eligiblePrimes (N^5) N \ eligiblePrimes N z, sieveFactor p ≤ 1 := by
    have hb (p : ℕ) (hp : p ∈ eligiblePrimes (N^5) N \ eligiblePrimes N z) : (2:ℝ) < p := by
      obtain ⟨⟨hpp,_⟩,hnd⟩ := mem_eligible.mp (mem_sdiff.mp hp).1
      have hne : p ≠ 2 := by
        rintro rfl
        exact hnd (dvd_pow (even_iff_two_dvd.mp he) (by norm_num))
      exact_mod_cast lt_of_le_of_ne hpp.two_le hne.symm
    apply Finset.prod_le_one₀
    · exact fun p hp => (strict_factor_pos p (hb p hp)).le
    · intro p hp
      unfold sieveFactor
      exact sub_le_self _ (one_div_nonneg.mpr (by linarith [hb p hp]))
  apply h0.trans
  change (∏ p ∈ eligiblePrimes (N^5) N, sieveFactor p) ≤ _
  rw [← prod_sdiff hsub]
  exact mul_le_of_le_one_left (normalizedProduct_pos N z he).le hsmall

private theorem lower_value : 0.02 ≤ lowerFunction 2.02 := by
  rw [lowerFunction_eq_Rosser (by norm_num),
    Chen.LinearSieve.lowerLinearSieveFunction_initial _ (by norm_num) (by norm_num)]
  have hl : 0.019 ≤ log (2.02-1) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2.02-1:ℝ)⁻¹)
    rw [log_inv] at hh
    norm_num at hh ⊢
    linarith
  have hp := mul_le_mul Chen.LinearSieve.linearSieveInitialConstant_ge_three hl
    (by norm_num) (by linarith [Chen.LinearSieve.linearSieveInitialConstant_ge_three])
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2.02)]
  linarith

private theorem ordinary_lower (h : IntegratedPsiBound) (N : ℕ) (hn : N ≠ 0)
    (he : Even N) (hl : 1150 ≤ log N) :
    (N:ℝ) / (2 * log N) ≤ (ordinaryPrimes N).card := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 < log N := by linarith
  have hnp : ¬ N.Prime := by
    intro hp
    have h2 := hp.eq_two_or_odd'.resolve_right (Nat.not_odd_iff_even.mpr he)
    rw [h2] at hl
    norm_num at hl
    linarith [log_two_lt_d9]
  have hθ := (abs_le.mp (UpperErrorTheta.theta_from_integratedPsi h hN (by linarith))).1
  have hθ' : Chebyshev.theta N ≤ (fullPrimes N).card * log N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Nat.primesLE_eq_filter_range,range_add_one,
      filter_insert,ite_eq_right hnp]
    calc
      _ ≤ ∑ _p ∈ fullPrimes N, log (N:ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hlt,hpr⟩ := mem_filter.mp hp
        exact log_le_log (by exact_mod_cast hpr.pos)
          (by exact_mod_cast (mem_range.mp hlt).le)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hd := deleted_prime_bound (fullPrimes N) hn (fun p hp => (mem_filter.mp hp).2)
  have heq : ((fullPrimes N).filter (fun p => p.Coprime N)) = ordinaryPrimes N := by
    ext p
    simp only [ordinaryPrimes,fullPrimes,mem_filter,mem_range]
    tauto
  rw [heq] at hd
  have he1 : (N:ℝ) / (100 * log N) ≤ N/4 := by
    exact div_le_div_of_nonneg_left hN.le (by norm_num) (by linarith)
  have he2 : 8 * log N ^ 2 ≤ (N:ℝ) := by
    have hh := sqrt_above_log N hN (by linarith)
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 3*log N)
      (show 3*log N ≤ √N by linarith) 2
    rw [sq_sqrt hN.le] at hs
    nlinarith
  have herr := mul_le_mul_of_nonneg_right (hd.trans (primeFactors_card_le N hn)) hlog.le
  rw [div_le_iff₀ (by positivity : 0 < 2 * log N)]
  linarith only [hθ,hθ',herr,he1,he2]

open ChenSections.UpperErrorProjection ChenSections.UpperErrorCharacterAbel
open ChenSections.UpperBranchCharacterLift

private theorem character_estimate (h : IntegratedPsiBound) (N d : ℕ) [NeZero d]
    (hN : 0 < (N:ℝ)) (hl : 1150 ≤ log N) (hd : 1 < d) (hd2 : (d:ℝ)^2 ≤ N)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ‖characterColumn (primesAtMost N) χ‖ ≤ 4.2 * √N * log N := by
  rw [show (4.2:ℝ) = 4.1+0.1 by norm_num]
  apply lifted_at hN (by linarith) hd hd2 χ hχ
  intro r _ hr hr2 ξ hp hn
  have hm := TwinSections.BridgeMangoldt.primitive_mangoldt_bounds_of_grh h
  have hc := log_le_log (by positivity : 0 < (r:ℝ)^2) hr2
  rw [log_pow,Nat.cast_ofNat] at hc
  apply primes_from_mangoldt_budget ξ hN (by linarith) (A := 4.05) (by linarith)
    (hm.endpoint r ξ hr hp hn N hN (by linarith) (by linarith))
  intro t ht
  have hp0 := sqrt_pos.mpr hN
  have hh := log_le_log hp0 ht.1
  rw [log_sqrt hN.le] at hh
  exact hm.interval r ξ hr hp hn t (hp0.trans_le ht.1) (by linarith) (by linarith)

private theorem ap_lower_range (h : IntegratedPsiBound) (N d : ℕ) (he : Even N)
    (hn : N ≠ 0) (hl : 1150 ≤ log N) (hd : 0 < d) (hc : d.Coprime N)
    (hdlog : log d ≤ 0.45 * log N) :
    |((progressionPrimes N d).card:ℝ) - (ordinaryPrimes N).card/(d.totient:ℝ)| ≤
      4.4*√N*log N := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hlog : 0 < log N := by linarith
  by_cases h1 : d = 1
  · subst d
    simp
    positivity
  have h2 : d ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
  have hphi : 2 ≤ d.totient := by
    have hp := Nat.totient_pos.mpr hd
    have hh : d.totient≠1 := by
      intro heq
      rcases Nat.totient_eq_one_iff.mp heq with h|h <;> contradiction
    omega
  let _ : NeZero d := ⟨hd.ne'⟩
  have hd2 : (d:ℝ)^2 ≤ N := by
    apply (log_le_log_iff (pow_pos hd0 2) hN).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith
  have hχ := character_estimate h N d hN hl (by omega) hd2
  have hnp : ¬N.Prime := by
    intro hp
    have h2' := hp.eq_two_or_odd'.resolve_right (Nat.not_odd_iff_even.mpr he)
    rw [h2'] at hl
    norm_num at hl
    linarith [log_two_lt_d9]
  have hset : primesAtMost (N:ℝ) = fullPrimes N := by
    simp [primesAtMost,fullPrimes,Finset.range_add_one,Finset.filter_insert,hnp]
  rw [hset] at hχ
  have hf := UpperErrorCharacterAP.full_AP_character_bound N d hc.symm (by positivity) hχ
  have hrem := deleted_prime_bound (fullPrimes N) (NeZero.ne d) (fun p h => (mem_filter.mp h).2)
  have hnn : ((fullPrimes N).filter (fun p => p.Coprime d)).card ≤ (fullPrimes N).card :=
    card_le_card (filter_subset _ _)
  rw [← abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnn))] at hrem
  have hr := progression_recenter hn hphi _ _ _ hf hrem
  have hs := sqrt_above_log (N:ℝ) hN (by linarith)
  have hb := mul_le_mul_of_nonneg_right (show 1000 ≤ sqrt N by linarith) hlog.le
  apply hr.trans
  linarith only [hb,primeFactors_card_le d (NeZero.ne d),primeFactors_card_le N hn,hdlog,hl]

private theorem decay {L : ℝ} (hl : 1150 ≤ L) :
    L^3 * exp (-0.05 * L) < 0.0001 := by
  have h := UpperDecay.power_exp_bound 3 (c := 0.05) (by norm_num) hl (by norm_num)
  apply h.trans_lt
  have he : exp (-0.05*1150) ≤ (1:ℝ)/2^80 := by
    calc
      _ ≤ exp (-((80:ℕ)*log 2)) := by
        apply exp_le_exp.mpr
        norm_num
        linarith [log_two_lt_d9]
      _ = _ := by rw [exp_neg,exp_nat_mul,exp_log (by norm_num)]; norm_num
  linarith

private theorem budget {n D : ℝ} (hn : 0 < n) (hl : 1150 ≤ log n)
    (hD : D ≤ exp (0.45 * log n)) :
    D * (4.4 * √n * log n) < n/(2*log n) * (0.5/log n * 0.02) := by
  have hlog : 0 < log n := by linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hD (by positivity))
  have hid : exp (0.45 * log n) * √n = n * exp (-0.05 * log n) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos hn,←exp_add,
      show 0.45 * log n + log n * (1/2) = log n + -0.05 * log n by ring,
      exp_add,exp_log hn]
  calc
    _ = n/(log n)^2 * (4.4 * ((log n)^3 * exp (-0.05 * log n))) := by
      rw [show exp (0.45*log n)*(4.4*√n*log n) =
        (exp (0.45 * log n)*√n)*(4.4*log n) by ring,hid]
      field_simp
    _ < n/(log n)^2 * 0.005 := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith only [decay hl]
    _ = _ := by ring

private theorem survivors (h : IntegratedPsiBound) (N : ℕ) (he : Even N)
    (hn : N ≠ 0) (hl : 1150 ≤ log N) {z : ℝ} (hz : 1 < z) (hzN : z ≤ N)
    (hzl : log z = 0.201 * log N) : (siftedProgression N 1 z).Nonempty := by
  let R := canRow N z 2.02 false
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 < log N := by linarith
  have hsup (d : ℕ) (hd : d ∈ R.divisors) : log d ≤ 0.45 * log N := by
    have hs := canRow_support_short h N z 2.02 false he (by linarith) hz (by norm_num) d hd
    have ht := (le_div_iff₀ (by norm_num : (0:ℝ) < 0.9879)).mp (sub_le_iff_le_add.mpr hs)
    linarith only [ht,hzl,hl]
  have hcard : (R.divisors.card:ℝ) ≤ exp (0.45 * log N) := by
    have hsub : R.divisors ⊆ Icc 1 ⌊exp (0.45 * log N)⌋₊ := by
      intro d hd
      have hd0 := (canRow_arithmetic N z 2.02 false d hd).1
      refine mem_Icc.mpr ⟨hd0,Nat.le_floor ?_⟩
      exact (log_le_iff_le_exp (by exact_mod_cast hd0)).mp (hsup d hd)
    have hc := card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
    exact le_trans (by exact_mod_cast hc : (R.divisors.card:ℝ) ≤
      (⌊exp (0.45 * log N)⌋₊:ℝ)) (Nat.floor_le (exp_pos _).le)
  have hweight : 0.5 / log N * 0.02 ≤ R.mass :=
    (mul_le_mul (product_lower h N he hn hl hzN) lower_value (by norm_num)
      (normalizedProduct_pos N z he).le).trans (actualMeanRow_lower_mass N z 2.02 (by norm_num))
  have hmain := mul_le_mul (ordinary_lower h N hn he hl) hweight (by positivity)
    (Nat.cast_nonneg (α := ℝ) _)
  have herr := budget hN hl hcard
  have hpos : 0 < (ordinaryPrimes N).card * R.mass -
      R.divisors.card * (4.4 * √N * log N) := sub_pos.mpr (herr.trans_le hmain)
  have hlo := ordinary_sieve_lower N 1 z R.divisors R.coefficient (4.4 * √N * log N)
    (fun _ _ => Nat.coprime_one_left _) (by positivity) (canRow_bounded N z 2.02 false)
    (by
      intro d hd
      obtain ⟨hd0,hc,_⟩ := canRow_arithmetic N z 2.02 false d hd
      rw [one_mul]
      exact ap_lower_range h N d he hn hl hd0 hc (hsup d hd))
    (by
      intro p _
      have hr := (canRow_pointwise N z 2.02 (N-p)).1
      simpa only [DivisorRow.value,R,survives,UpperBranchCanonical.sieve_eq_eligible hzN] using hr)
  rw [Nat.totient_one,Nat.cast_one,div_one] at hlo
  have hcount : (0:ℝ) < (siftedProgression N 1 z).card := hpos.trans_le hlo
  exact Finset.card_pos.mp (by exact_mod_cast hcount)

end
end KFourTail

open KFourTail

theorem Conjectures.Goldbach.BuchstabK4PresievedTailWeightPositive : (by
  classical
  exact (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ N : ℕ, 10 ^ 500 ≤ N → Even N →
      ∃ z y : ℝ, (N : ℝ) ≤ z * y ^ 4 ∧ (N : ℝ) < y ^ 5 ∧
        let sifted := (Finset.range N).filter (fun p =>
          p.Prime ∧ ¬ p ∣ N ∧
            ∀ q : ℕ, q.Prime → (q : ℝ) < z → ¬ q ∣ N → ¬ q ∣ N - p)
        let switch := fun a : ℕ =>
          a.primeFactors.filter (fun q : ℕ => z ≤ (q : ℝ) ∧ (q : ℝ) < y)
        let weight := fun a : ℕ =>
          1 - (((switch a).card : ℝ) + (((switch a).filter (fun q => q ^ 2 ∣ a)).card : ℝ)) / 2
        0 < ∑ p ∈ sifted, weight (N - p)) := by
  classical
  intro h N hN he
  have hn : N ≠ 0 := (lt_of_lt_of_le (by positivity) hN).ne'
  have hn' : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl : 1150 ≤ log N := by
    have hx := log_le_log (by positivity : (0:ℝ) < 10^500)
      (show (10:ℝ)^500 ≤ N by exact_mod_cast hN)
    rw [log_pow,log_ten_eq] at hx
    norm_num only [Nat.cast_ofNat] at hx
    linarith [log_two_gt_d9,log_five_gt_d9]
  let z := exp (0.201 * log N)
  have hz : 1 < z := one_lt_exp_iff.mpr (by linarith)
  have hz0 : 0 < z := by linarith
  have hzl : log z = 0.201 * log N := log_exp _
  have hzN : z ≤ N := (log_le_log_iff hz0 hn').mp (by linarith)
  have hy : (N:ℝ) < z^5 := by
    apply (log_lt_log_iff hn' (pow_pos hz0 5)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith
  refine ⟨z,z,by rw [← pow_succ']; exact hy.le,hy,?_⟩
  obtain ⟨p,hp⟩ := survivors h N he hn hl hz hzN hzl
  obtain ⟨hprog,hs⟩ := Finset.mem_filter.mp hp
  rw [progressionPrimes_one] at hprog
  obtain ⟨hpr,hpp,hcop⟩ := Finset.mem_filter.mp hprog
  apply Finset.sum_pos
  · intro r _
    have hempty : (N-r).primeFactors.filter (fun q : ℕ => z ≤ (q:ℝ) ∧ (q:ℝ) < z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact (not_lt_of_ge (Finset.mem_filter.mp hq).2.1) (Finset.mem_filter.mp hq).2.2
    simp [hempty]
  · refine ⟨p,Finset.mem_filter.mpr ⟨hpr,hpp,hpp.coprime_iff_not_dvd.mp hcop,?_⟩⟩
    intro q hq hqz hnd
    exact hs q (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by exact_mod_cast hqz.trans_le hzN),hq,hqz,hnd⟩)
