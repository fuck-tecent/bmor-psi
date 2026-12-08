import Conjectures.Goldbach.B22BalancedShortFactorResidual.GaussEnergy

section

open Finset MeasureTheory
open scoped Classical Interval

namespace B22BalancedWideEndpoint

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedPhysicalEnergy B22BalancedWidePairing B22BalancedSharpRatio B22BalancedRatioPairing
open B22BalancedWideReduction B22BalancedWidePhysicalCutoff

def weightedWidePair (n : ℕ) (w z : ProductRow → ℂ) (p : ProductRow × ProductRow) : ℂ :=
  w p.1*z p.2*kernel (wide n) ((physical p.1 : ℤ)+(physical p.2 : ℤ)-n)

def weightedWideRows (n : ℕ) (s t : Finset ProductRow) (w z : ProductRow → ℂ) : ℂ :=
  ∑ p ∈ s ×ˢ t, if comparable n p.1.1 p.2.1 then weightedWidePair n w z p else 0

def AngularEnergy (s : Finset ProductRow) (w : ProductRow → ℂ) (E : ℝ) : Prop :=
  ∀ u : ProductRow → ℂ, (∀ p, ‖u p‖ = 1) →
    (∫ β in (0 : ℝ)..1, ‖polynomial s (fun p => u p*w p) β‖^2) ≤ E

/-- The same finite sharp ratio selector applies to arbitrary dominated
physical weights on the two original product rows. -/
theorem weightedWideRows_bound (n : ℕ) {s t : Finset ProductRow}
    (hs : s ⊆ products n) (ht : t ⊆ products n) (w z : ProductRow → ℂ)
    {E F : ℝ} (hE : AngularEnergy s w E) (hF : AngularEnergy t z F) :
    ‖weightedWideRows n s t w z‖ ≤
      (5+2*Real.log (ratioModulus (shortUpper n) : ℝ))*(Real.sqrt E*Real.sqrt F) := by
  let ρ := Real.exp ((1+Real.log n)^(3/50 : ℝ))
  have hρ : 1 ≤ ρ := Real.one_le_exp_iff.mpr (Real.rpow_nonneg (zero_le_one.trans (one_le_logScale n)) _)
  have hp (p : ProductRow × ProductRow) (hp : p ∈ s ×ˢ t) : p.1.1 ≤ shortUpper n :=
    (products_info (hs (mem_product.mp hp).1)).2.2.2.1
  have hq (p : ProductRow × ProductRow) (hp : p ∈ s ×ˢ t) : p.2.1 ≤ shortUpper n :=
    (products_info (ht (mem_product.mp hp).2)).2.2.2.1
  have hPair (u v : ProductRow → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
      ‖pairTransform (s ×ˢ t) (weightedWidePair n w z) u v‖ ≤ Real.sqrt E*Real.sqrt F := by
    change ‖pairTransform (s ×ˢ t)
      (fun p => w p.1*z p.2*kernel (wide n) ((physical p.1 : ℤ)+(physical p.2 : ℤ)-n)) u v‖ ≤ _
    rw [pairTransform_kernel n s t w z u v]
    exact (arc_polynomial_pairing_le n s t _ _).trans
      (mul_le_mul (Real.sqrt_le_sqrt (hE u hu)) (Real.sqrt_le_sqrt (hF v hv))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hNorm := norm_sharp_pairing_le (shortUpper n) hρ (s ×ˢ t)
    (fun p : ProductRow => p.1) (fun p : ProductRow => p.1)
    (weightedWidePair n w z) hp hq (mul_nonneg (Real.sqrt_nonneg E) (Real.sqrt_nonneg F)) hPair
  have he : weightedWideRows n s t w z =
      ∑ p ∈ s ×ˢ t, if ((max p.1.1 p.2.1 : ℕ) : ℝ) ≤ ρ*((min p.1.1 p.2.1 : ℕ) : ℝ)
        then weightedWidePair n w z p else 0 := by
    unfold weightedWideRows
    refine sum_congr rfl fun p _ => ?_
    have hc : comparable n p.1.1 p.2.1 ↔
        ((max p.1.1 p.2.1 : ℕ) : ℝ) ≤ ρ*((min p.1.1 p.2.1 : ℕ) : ℝ) := by
      simp only [comparable,ρ,Nat.cast_max,Nat.cast_min]
    by_cases h : comparable n p.1.1 p.2.1
    · rw [ite_eq_left h,ite_eq_left (hc.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun h' => h (hc.mpr h'))]
  rw [he]
  exact hNorm

theorem weighted_energy_supported {n : ℕ} (hn : 1 ≤ n) {s : Finset ProductRow}
    (hs : s ⊆ products n) (w : ProductRow → ℂ)
    (hw : ∀ p ∈ s, ‖w p‖ ≤ ‖rowWeight n p‖) (F : Finset ℕ)
    (hZero : ∀ p ∈ s, physical p ∉ F → w p = 0)
    {D : ℝ} (hD : 0 ≤ D) (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card : ℝ) ≤ D) :
    AngularEnergy s w ((F.card : ℝ)*(D^2*Real.log (n : ℝ))^2) := by
  intro u hu
  let S := s.filter (fun p => physical p ∈ F)
  have hS : S ⊆ products n := (filter_subset _ _).trans hs
  let f (p : ProductRow) := u p*w p
  have he (t : ℝ) : polynomial s f t = polynomial S f t := by
    unfold polynomial
    refine (sum_subset (filter_subset _ _) (fun p hp hNot => ?_)).symm
    have hz : w p = 0 := hZero p hp (fun h => hNot (mem_filter.mpr ⟨hp,h⟩))
    simp [f,hz]
  change (∫ β in (0 : ℝ)..1, ‖polynomial s f β‖^2) ≤ _
  simp_rw [he]
  apply polynomial_energy_le_support hS f F (fun p hp => (mem_filter.mp hp).2)
    (mul_nonneg (sq_nonneg D) (Real.log_natCast_nonneg n))
  intro x hx
  exact physical_coefficient_norm_le hS hn f
    (fun p hp => by
      change ‖u p*w p‖ ≤ _
      rw [norm_mul,hu,one_mul]
      exact hw p (mem_filter.mp hp).1)
    hD hdiv x (Nat.lt_succ_iff.mp (mem_range.mp hx))

def endpointPositions (n : ℕ) (δ : ℝ) : Finset ℕ :=
  (range (n+1)).filter (fun x : ℕ => (x : ℝ) ≤ 2*δ*(n : ℝ) ∨ (1-2*δ)*(n : ℝ) ≤ (x : ℝ))

theorem endpointPositions_card (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((endpointPositions n δ).card : ℝ) ≤ 4*δ*(n : ℝ)+2 := by
  let A := (range (n+1)).filter (fun x : ℕ => (x : ℝ) ≤ 2*δ*(n : ℝ))
  let B := (range (n+1)).filter (fun x : ℕ => (1-2*δ)*(n : ℝ) ≤ (x : ℝ))
  have hA := B22BalancedRoughLogBands.card_nat_of_real_span A (show 0 ≤ 2*δ*(n : ℝ) by positivity)
    (fun x hx => ⟨Nat.cast_nonneg _, (mem_filter.mp hx).2⟩)
  have hB := B22BalancedRoughLogBands.card_nat_of_real_span B
    (show (1-2*δ)*(n : ℝ) ≤ n by exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
    (fun x hx => ⟨(mem_filter.mp hx).2,by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1)⟩)
  have he : endpointPositions n δ = A ∪ B := by
    ext x
    simp only [endpointPositions,A,B,mem_filter,mem_union]
    tauto
  rw [he]
  have h : (↑((A ∪ B).card) : ℝ) ≤ (A.card : ℝ)+(B.card : ℝ) := by exact_mod_cast card_union_le A B
  linarith

def cutoffRow (n : ℕ) (δ : ℝ) (p : ProductRow) : ℂ :=
  (physicalCutoff δ ((physical p : ℝ)/(n : ℝ)) : ℝ)*rowWeight n p

theorem cutoffRow_dom (n : ℕ) (δ : ℝ) (p : ProductRow) :
    ‖cutoffRow n δ p‖ ≤ ‖rowWeight n p‖ ∧ ‖rowWeight n p-cutoffRow n δ p‖ ≤ ‖rowWeight n p‖ := by
  have h := physicalCutoff_bounds δ ((physical p : ℝ)/(n : ℝ))
  unfold cutoffRow
  constructor
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  · rw [show rowWeight n p-(physicalCutoff δ ((physical p : ℝ)/(n : ℝ)) : ℂ)*rowWeight n p =
        ((1 : ℂ)-(physicalCutoff δ ((physical p : ℝ)/(n : ℝ)) : ℂ))*rowWeight n p by ring,
      ← Complex.ofReal_one, ← Complex.ofReal_sub,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h.1)

theorem cutoffRow_error_zero {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    {p : ProductRow} (hp : p ∈ products n) (hf : physical p ∉ endpointPositions n δ) :
    rowWeight n p-cutoffRow n δ p=0 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hx := products_info hp
  have hr : physical p ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le hx.2.2.1)
  have hpos : ¬ ((physical p : ℝ) ≤ 2*δ*(n : ℝ) ∨ (1-2*δ)*(n : ℝ) ≤ (physical p : ℝ)) :=
    fun h => hf (mem_filter.mpr ⟨hr,h⟩)
  have hlo := (le_div_iff₀ hn').mpr (lt_of_not_ge (not_or.mp hpos).1).le
  have hhi := (div_le_iff₀ hn').mpr (lt_of_not_ge (not_or.mp hpos).2).le
  rw [cutoffRow,physicalCutoff_one hδ hδ' hlo hhi,Complex.ofReal_one,one_mul,sub_self]

/-- Smoothing the endpoints of the two physical rows costs only the original
endpoint strip, with the original sharp ratio and arc set unchanged. -/
theorem weightedWide_endpoint_error {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) {s t : Finset ProductRow}
    (hs : s ⊆ products n) (ht : t ⊆ products n)
    {D : ℝ} (hD : 0 ≤ D) (hdiv : ∀ a ≤ n, 0 < a → (a.divisors.card : ℝ) ≤ D) :
    ‖wideRows n s t - weightedWideRows n s t (cutoffRow n δ) (cutoffRow n δ)‖ ≤
      2*(5+2*Real.log (ratioModulus (shortUpper n) : ℝ))*
        (Real.sqrt (4*δ*(n : ℝ)+2)*Real.sqrt ((n : ℝ)+1))*(D^2*Real.log (n : ℝ))^2 := by
  let w := cutoffRow n δ
  let z (p : ProductRow) := rowWeight n p-w p
  let L := D^2*Real.log (n : ℝ)
  let F := ((endpointPositions n δ).card : ℝ)
  let N := ((n : ℝ)+1)
  let C := 5+2*Real.log (ratioModulus (shortUpper n) : ℝ)
  have hC : 0 ≤ C := by
    have hR : (1 : ℝ) ≤ ratioModulus (shortUpper n) := by exact_mod_cast (show 1 ≤ 2*shortUpper n+1 by omega)
    dsimp only [C]
    positivity [Real.log_nonneg hR]
  have hE (s : Finset ProductRow) (hs : s ⊆ products n) : AngularEnergy s z (F*L^2) :=
    weighted_energy_supported hn hs z (fun p _ => (cutoffRow_dom n δ p).2) (endpointPositions n δ)
      (fun p hp => cutoffRow_error_zero (Nat.pos_of_ne_zero (by omega)) hδ hδ' (hs hp)) hD hdiv
  have hB (s : Finset ProductRow) (hs : s ⊆ products n) (f : ProductRow → ℂ)
      (hf : ∀ p, ‖f p‖ ≤ ‖rowWeight n p‖) : AngularEnergy s f (N*L^2) := by
    simpa only [card_range,Nat.cast_succ] using weighted_energy_supported hn hs f (fun p _ => hf p) (range (n+1))
      (fun p hp h => (h (mem_range.mpr (Nat.lt_succ_of_le (products_info (hs hp)).2.2.1))).elim) hD hdiv
  have hEq : wideRows n s t - weightedWideRows n s t w w =
      weightedWideRows n s t z (rowWeight n) + weightedWideRows n s t w z := by
    unfold wideRows weightedWideRows
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : comparable n p.1.1 p.2.1
    · simp only [h,if_true,rawWidePair,weightedWidePair,z]
      ring
    · simp [h]
  rw [hEq]
  have h1 := weightedWideRows_bound n hs ht z (rowWeight n) (hE s hs) (hB t ht _ (fun _ => le_rfl))
  have h2 := weightedWideRows_bound n hs ht w z (hB s hs _ (fun p => (cutoffRow_dom n δ p).1)) (hE t ht)
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hCard := Real.sqrt_le_sqrt (endpointPositions_card n hδ.le)
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  change C*(Real.sqrt (F*L^2)*Real.sqrt (N*L^2))+
    C*(Real.sqrt (N*L^2)*Real.sqrt (F*L^2)) ≤ _
  rw [Real.sqrt_mul hF,Real.sqrt_mul hN,Real.sqrt_sq hL]
  have hC' : 0 ≤ 2*C*Real.sqrt N*L^2 := by positivity
  calc
    _ = (2*C*Real.sqrt N*L^2)*Real.sqrt F := by ring
    _ ≤ (2*C*Real.sqrt N*L^2)*Real.sqrt (4*δ*(n : ℝ)+2) := mul_le_mul_of_nonneg_left hCard hC'
    _ = _ := by dsimp only [C,N,L]; ring

end
end B22BalancedWideEndpoint

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedCoprimeHarmonic

noncomputable section

open B22BalancedTiltConvolution B22BalancedRoughHarmonicBound

private def decayWeight (n : ℕ) : ℝ := (n : ℝ) ^ (-9/10 : ℝ)

private theorem decayWeight_pow (p j : ℕ) :
    decayWeight (p ^ j) = (decayWeight p) ^ j := by
  unfold decayWeight
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]

private theorem decayWeight_prime_le {p : ℕ} (hp : p.Prime) :
    decayWeight p ≤ 3/4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs : 4/3 ≤ Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt hp0, Real.sqrt_nonneg (p : ℝ)]
  calc
    _ ≤ (p : ℝ) ^ (-(1/2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (Real.sqrt (p : ℝ))⁻¹ := by rw [Real.rpow_neg hp0, ← Real.sqrt_eq_rpow]
    _ ≤ _ := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < Real.sqrt (p : ℝ))]
      linarith

private theorem decayWeight_prime_sum {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, decayWeight (p ^ j)) ≤ (p : ℝ)^2 := by
  have hb := decayWeight_prime_le hp
  have hn : 0 ≤ decayWeight p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hlt : decayWeight p < 1 := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  simp_rw [decayWeight_pow]
  rw [tsum_geometric_of_lt_one hn hlt]
  calc
    (1 - decayWeight p)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hlt)).mpr (by linarith)
    _ ≤ _ := by nlinarith

/-- Bounding the convolution by the Euler product over the prime factors of the modulus. -/
theorem finite_support_decay_le {m : ℕ} (hm : 0 < m) (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ∈ Nat.factoredNumbers m.primeFactors) :
    (∑ d ∈ s, decayWeight d) ≤ (m : ℝ)^2 := by
  have hnonneg (d : ℕ) : 0 ≤ decayWeight d := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hf1 : decayWeight 1 = 1 := by simp [decayWeight]
  have hmul {u v : ℕ} (_ : Nat.Coprime u v) :
      decayWeight (u*v) = decayWeight u * decayWeight v := by
    unfold decayWeight
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg v)]
  have hseries {p : ℕ} (hp : p.Prime) :
      Summable (fun j : ℕ => ‖decayWeight (p^j)‖) := by
    have hbase : decayWeight p < 1 := (decayWeight_prime_le hp).trans_lt (by norm_num)
    simpa only [Real.norm_eq_abs, decayWeight_pow, abs_of_nonneg (pow_nonneg (hnonneg p) _)] using
      (summable_geometric_of_lt_one (hnonneg p) hbase)
  obtain ⟨_, hprod⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 (fun h => hmul h) (fun hp => hseries hp) m.primeFactors
  have hprimes : m.primeFactors.filter Nat.Prime = m.primeFactors :=
    filter_eq_self.mpr fun _ h => Nat.prime_of_mem_primeFactors h
  have hprod_le : (∏ p ∈ m.primeFactors, (p : ℝ)) ≤ (m : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  calc
    (∑ d ∈ s, decayWeight d) =
        ∑ d ∈ s.subtype (fun d => d ∈ Nat.factoredNumbers m.primeFactors), decayWeight d :=
      (sum_subtype_of_mem decayWeight hs).symm
    _ ≤ ∑' d : Nat.factoredNumbers m.primeFactors, decayWeight d :=
      hprod.summable.sum_le_tsum _ (fun d _ => hnonneg d)
    _ = ∏ p ∈ m.primeFactors, ∑' j : ℕ, decayWeight (p ^ j) := by rw [hprod.tsum_eq, hprimes]
    _ ≤ ∏ p ∈ m.primeFactors, (p : ℝ)^2 := by
      refine prod_le_prod₀ (fun p _ => tsum_nonneg fun j => hnonneg (p^j)) fun p hp => ?_
      exact decayWeight_prime_sum (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ m.primeFactors, (p : ℝ))^2 := by rw [prod_pow]
    _ ≤ (m : ℝ)^2 := by exact pow_le_pow_left₀ (by positivity) hprod_le _

def coprimeMöbius (m n : ℕ) : ℝ :=
  if n.Coprime m then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0

private theorem rough_eq_coprime (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    roughMoebius (fun p => ¬ p ∣ m) (fun _ => 1) n = coprimeMöbius m n := by
  simp only [roughMoebius, pmul_apply, intCoe_apply, prodPrimeFactors_apply hn, coprimeMöbius]
  by_cases h : n.Coprime m
  · have hp (p : ℕ) (hp : p ∈ n.primeFactors) : ¬ p ∣ m := fun hpm =>
      (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpm⟩) h
    rw [ite_eq_left h, Finset.prod_congr rfl (fun p hp' => ite_eq_left (hp p hp')), Finset.prod_const_one, mul_one]
  · obtain ⟨p,hp,hpn,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hz : (∏ p ∈ n.primeFactors, if ¬ p ∣ m then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩) (ite_eq_right (not_not_intro hpm))
    rw [ite_eq_right h, hz, mul_zero]

private theorem forbidden_eq_indicator {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    forbiddenSupportWeight (fun p => ¬ p ∣ m) d =
      if d ∈ Nat.factoredNumbers m.primeFactors then 1 else 0 := by
  rw [forbiddenSupportWeight, prodPrimeFactors_apply hd]
  have hmem := Nat.mem_factoredNumbers_iff_primeFactors_subset (m := d) (s := m.primeFactors)
  by_cases h : d.primeFactors ⊆ m.primeFactors
  · rw [ite_eq_left (hmem.mpr ⟨hd,h⟩)]
    exact (Finset.prod_congr rfl fun p hp =>
      ite_eq_right (not_not_intro (Nat.dvd_of_mem_primeFactors (h hp)))).trans Finset.prod_const_one
  · rw [ite_eq_right (fun he => h (hmem.mp he).2)]
    obtain ⟨p, hp, hn⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hp (ite_eq_left (fun hpm =>
      hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpm,hm⟩)))

/-- Passing from the finite quotient to the real quotient in the ordinary harmonic bound. -/
private theorem quotient_decay {d D : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    ((D/d : ℕ) : ℝ)^(-1/10 : ℝ) ≤ 2 * (D : ℝ)^(-1/10 : ℝ) * (d : ℝ)^(1/10 : ℝ) := by
  have hdiv : 0 < D/d := Nat.div_pos hdD hd
  have hmod := Nat.mod_lt D hd
  have hsplit := Nat.div_add_mod D d
  have hD : (0 : ℝ) < D := by exact_mod_cast hd.trans_le hdD
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdvr : (1 : ℝ) ≤ (D/d : ℕ) := by exact_mod_cast hdiv
  have hmod' : (((Nat.mod D d) : ℕ) : ℝ) < d := by exact_mod_cast hmod
  have hsplit' : (d : ℝ) * ((D/d : ℕ) : ℝ) + (((Nat.mod D d) : ℕ) : ℝ) = D := by exact_mod_cast hsplit
  have hle : (D : ℝ) / (2 * d) ≤ ((D/d : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)*d)).mpr
    nlinarith [mul_nonneg hd'.le (sub_nonneg.mpr hdvr)]
  calc
    _ ≤ ((D : ℝ)/(2*d))^(-1/10 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
    _ = (D : ℝ)^(-1/10 : ℝ) * (2 : ℝ)^(1/10 : ℝ) * (d : ℝ)^(1/10 : ℝ) := by
      rw [Real.div_rpow hD.le (by positivity)]
      rw [show (-1/10 : ℝ) = -(1/10) by ring,
        Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ)*d), div_inv_eq_mul,
        Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hd'.le]
      ring
    _ ≤ _ := by
      have hb : (2 : ℝ)^(1/10 : ℝ) ≤ 2 := Real.rpow_le_self_of_one_le
        (by norm_num) (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hD.le (-1/10 : ℝ))
      rw [mul_comm ((D : ℝ)^(-1/10 : ℝ)) 2] at hm
      exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hd'.le _)

/-- Uniform quantitative transfer of the ordinary harmonic estimate to the exact
coprimality restriction. The coarse polynomial loss in the fixed modulus suffices
for denominators below a small power of the target. -/
theorem coprime_harmonic_bound : ∃ C > (0 : ℝ), ∀ m D : ℕ, 0 < m → 0 < D →
    |∑ n ∈ Ioc 0 D, coprimeMöbius m n / (n : ℝ)| ≤
      C * (D : ℝ)^(-1/10 : ℝ) * (m : ℝ)^2 := by
  obtain ⟨C,hC,hOrd⟩ := ordinary_harmonic_verified
  refine ⟨2*C, by positivity, fun m D hm _hD => ?_⟩
  let A (N : ℕ) := ∑ j ∈ Ioc 0 N, ((ArithmeticFunction.moebius j : ℤ) : ℝ) / (j : ℝ)
  let f := forbiddenSupportWeight (fun p => ¬ p ∣ m)
  have heq :
      (∑ n ∈ Ioc 0 D, coprimeMöbius m n / (n : ℝ)) =
        ∑ d ∈ Ioc 0 D, f d / (d : ℝ) * A (D/d) := by
    dsimp [f, A, forbiddenSupportWeight]
    rw [← rough_harmonic_sum (fun p => ¬ p ∣ m)]
    refine sum_congr rfl fun n hn => ?_
    rw [rough_eq_coprime m (mem_Ioc.mp hn).1.ne']
  rw [heq]
  calc
    _ ≤ ∑ d ∈ Ioc 0 D, |f d / (d : ℝ) * A (D/d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 D, (2*C) * (D : ℝ)^(-1/10 : ℝ) * (f d * decayWeight d) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd₀,hdD⟩ := mem_Ioc.mp hd
      have hf : 0 ≤ f d := forbiddenSupportWeight_nonneg _ _
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd₀
      have ha : |A (D/d)| ≤ C * (2 * (D : ℝ)^(-1/10 : ℝ) * (d : ℝ)^(1/10 : ℝ)) :=
        (hOrd _ (Nat.div_pos hdD hd₀)).trans
          (mul_le_mul_of_nonneg_left (quotient_decay hd₀ hdD) hC.le)
      rw [abs_mul, abs_of_nonneg (div_nonneg hf hdr.le)]
      refine (mul_le_mul_of_nonneg_left ha (div_nonneg hf hdr.le)).trans_eq ?_
      rw [decayWeight, show (-9/10 : ℝ) = -1 + 1/10 by ring,
        Real.rpow_add hdr, Real.rpow_neg_one]
      ring
    _ = (2*C) * (D : ℝ)^(-1/10 : ℝ) *
        ∑ d ∈ (Ioc 0 D).filter (fun d => d ∈ Nat.factoredNumbers m.primeFactors), decayWeight d := by
      rw [← mul_sum, sum_filter]
      congr 1
      refine sum_congr rfl fun d hd => ?_
      dsimp [f]
      rw [forbidden_eq_indicator hm.ne' (mem_Ioc.mp hd).1.ne']
      split_ifs <;> simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (finite_support_decay_le hm _ (fun _ hd => (mem_filter.mp hd).2)) (by positivity)

end
end B22BalancedCoprimeHarmonic

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedPrincipalProgressions

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedPrincipalShort B22BalancedCoprimeHarmonic

private abbrev mob (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ) : ℝ)

private theorem abs_mob_le (d : ℕ) : |mob d| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

private theorem le_of_mem_divisors {d n : ℕ} (hd : d ∈ n.divisors) : d ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)

private theorem divisors_subset_Ioc (n : ℕ) : n.divisors ⊆ Ioc 0 n := by
  intro d hd
  exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, le_of_mem_divisors hd⟩

private theorem divisors_card_le (n : ℕ) : n.divisors.card ≤ n := by
  simpa using card_le_card (divisors_subset_Ioc n)

private theorem shortWeight_sum_multiples {lo hi h : ℕ} (hI : lo ≤ hi) (n : ℕ) :
    (∑ a ∈ (Ioc lo hi).filter (fun a => h ∣ a), shortWeight n a) =
      -(∑ d ∈ Ioc 0 (cutoff n), mob d *
        (((hi/d.lcm h : ℕ) : ℝ) - ((lo/d.lcm h : ℕ) : ℝ))) := by
  let D := Ioc 0 (cutoff n)
  have hs (a : ℕ) (ha : a ∈ (Ioc lo hi).filter (fun a => h ∣ a)) :
      shortWeight n a = ∑ d ∈ D, if d ∣ a then -mob d else 0 := by
    have ha₀ : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp ha).1).1
    rw [← sum_filter]
    have hd : mobiusFactors n a = D.filter (fun d => d ∣ a) := by
      ext d
      simp only [mobiusFactors, mem_filter, Nat.mem_divisors, D, mem_Ioc]
      exact ⟨fun ⟨⟨hda,_⟩,hdu⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hda ha₀,hdu⟩,hda⟩,
        fun ⟨⟨_,hdu⟩,hda⟩ => ⟨⟨hda,ha₀.ne'⟩,hdu⟩⟩
    rw [shortWeight, hd]
  calc
    _ = ∑ a ∈ (Ioc lo hi).filter (fun a => h ∣ a),
        ∑ d ∈ D, if d ∣ a then -mob d else 0 := sum_congr rfl hs
    _ = ∑ d ∈ D, ∑ a ∈ (Ioc lo hi).filter (fun a => h ∣ a),
        if d ∣ a then -mob d else 0 := sum_comm
    _ = _ := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter]
      have he : ((Ioc lo hi).filter (fun a => h ∣ a)).filter (fun a => d ∣ a) =
          (Ioc lo hi).filter (fun a => d.lcm h ∣ a) := by
        ext a
        simp [Nat.lcm_dvd_iff, and_comm, and_left_comm, and_assoc]
      rw [he, sum_const, nsmul_eq_mul, cardinal_interval_multiples hI]
      ring

private def gcdHarmonic (h U : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 U, mob d * (d.gcd h : ℝ) / (d : ℝ)

/-- The floor contribution to the original short-weight interval on one
divisibility progression is at most the original cutoff. -/
theorem short_progression_floor_error {lo hi h : ℕ} (hI : lo ≤ hi) (hh : 0 < h) (n : ℕ) :
    |(∑ a ∈ (Ioc lo hi).filter (fun a => h ∣ a), shortWeight n a) +
      (((hi : ℝ) - lo) / (h : ℝ)) * gcdHarmonic h (cutoff n)| ≤ cutoff n := by
  rw [shortWeight_sum_multiples hI, gcdHarmonic, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Ioc 0 (cutoff n), (1 : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hd₀ := (mem_Ioc.mp hd).1
      have hdh : 0 < d.lcm h := Nat.lcm_pos hd₀ hh
      have hlo := div_floor_error hdh lo
      have hhi := div_floor_error hdh hi
      have hl : (d.gcd h : ℝ) * (d.lcm h : ℝ) = (d : ℝ) * (h : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d h
      have hdR : (d : ℝ) ≠ 0 := by positivity
      have hhR : (h : ℝ) ≠ 0 := by positivity
      have hlR : (d.lcm h : ℝ) ≠ 0 := by positivity
      have hmain :
          (((hi : ℝ) - lo) / (h : ℝ)) * (mob d * (d.gcd h : ℝ) / (d : ℝ)) =
            mob d * (((hi : ℝ) - lo) / (d.lcm h : ℝ)) := by
        field_simp
        linear_combination (mob d * ((hi : ℝ) - lo)) * hl
      rw [hmain]
      convert mul_le_mul (abs_mob_le d)
        (show |((hi : ℝ) / (d.lcm h : ℝ) - ((hi/d.lcm h : ℕ) : ℝ)) -
          ((lo : ℝ) / (d.lcm h : ℝ) - ((lo/d.lcm h : ℕ) : ℝ))| ≤ 1 from
            abs_le.mpr ⟨by linarith [hlo.2,hhi.1], by linarith [hhi.2,hlo.1]⟩)
        (abs_nonneg _) (zero_le_one (α := ℝ)) using 1
      · rw [← abs_mul]
        congr 1
        ring
      · ring
    _ = _ := by simp [Nat.card_Ioc,nsmul_eq_mul]

private theorem gcdHarmonic_eq {h : ℕ} (hh : 0 < h) (U : ℕ) :
    gcdHarmonic h U = ∑ e ∈ h.divisors,
      ((e.totient : ℝ) / (e : ℝ) * mob e) *
        ∑ j ∈ Ioc 0 (U/e), coprimeMöbius e j / (j : ℝ) := by
  calc
    _ = ∑ d ∈ Ioc 0 U, ∑ e ∈ h.divisors,
        if e ∣ d then mob d * (e.totient : ℝ) / (d : ℝ) else 0 := by
      refine sum_congr rfl fun d _ => ?_
      have hD : (d.gcd h).divisors = h.divisors.filter (fun e => e ∣ d) := by
        ext e
        simp only [mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hg,_⟩
          exact ⟨⟨dvd_trans hg (Nat.gcd_dvd_right _ _),hh.ne'⟩,dvd_trans hg (Nat.gcd_dvd_left _ _)⟩
        · rintro ⟨⟨hh',_⟩,hd'⟩
          exact ⟨Nat.dvd_gcd hd' hh', (Nat.gcd_pos_of_pos_right d hh).ne'⟩
      have hc : (∑ e ∈ (d.gcd h).divisors, (e.totient : ℝ)) = (d.gcd h : ℝ) := by
        rw [← Nat.cast_sum, Nat.sum_totient]
      rw [← sum_filter, ← hD, ← hc, mul_sum, sum_div]
    _ = ∑ e ∈ h.divisors, ∑ d ∈ Ioc 0 U,
        if e ∣ d then mob d * (e.totient : ℝ) / (d : ℝ) else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun e he => ?_
      have he₀ := Nat.pos_of_mem_divisors he
      rw [← sum_filter, B22BalancedSquarefreeCount.rescale_multiples U e he₀
        (fun d => mob d * (e.totient : ℝ) / (d : ℝ)), mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj₀ := (mem_Ioc.mp hj).1
      have her : (e : ℝ) ≠ 0 := by positivity
      have hjr : (j : ℝ) ≠ 0 := by positivity
      by_cases hco : j.Coprime e
      · have hm : mob (e*j) = mob e * mob j := by
          exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hco.symm
        rw [coprimeMöbius, ite_eq_left hco, hm, Nat.cast_mul]
        field_simp
      · have hm : ArithmeticFunction.moebius (e*j) = 0 :=
          moebius_eq_zero_of_not_squarefree (fun hsq => hco (Nat.coprime_of_squarefree_mul hsq).symm)
        simp [coprimeMöbius, hco, hm]

theorem gcd_harmonic_bound : ∃ C > (0 : ℝ), ∀ h U : ℕ, 0 < h → h ≤ U →
    |gcdHarmonic h U| ≤ C * ((U/h : ℕ) : ℝ)^(-1/10 : ℝ) * (h : ℝ)^3 := by
  obtain ⟨C,hC,hharm⟩ := coprime_harmonic_bound
  refine ⟨C,hC,fun h U hh hU => ?_⟩
  let B : ℝ := C * ((U/h : ℕ) : ℝ)^(-1/10 : ℝ) * (h : ℝ)^2
  have hUH : (0 : ℝ) < (U/h : ℕ) := by exact_mod_cast Nat.div_pos hU hh
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [gcdHarmonic_eq hh]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ h.divisors, B := by
      refine sum_le_sum fun e he => ?_
      have he₀ := Nat.pos_of_mem_divisors he
      have hel := le_of_mem_divisors he
      have heR : (0 : ℝ) < e := by positivity
      have hdiv : ((U/h : ℕ) : ℝ) ≤ (U/e : ℕ) := by
        exact_mod_cast Nat.div_le_div_left hel he₀
      have hpow := Real.rpow_le_rpow_of_nonpos hUH hdiv (by norm_num : (-1/10 : ℝ) ≤ 0)
      have hcoef : |(e.totient : ℝ) / (e : ℝ) * mob e| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (e.totient : ℝ) / e)]
        exact mul_le_one₀ ((div_le_one heR).mpr (by exact_mod_cast Nat.totient_le e))
          (abs_nonneg _) (abs_mob_le e)
      have hH := hharm e (U/e) he₀ (Nat.div_pos (hel.trans hU) he₀)
      rw [abs_mul]
      calc
        _ ≤ |∑ j ∈ Ioc 0 (U/e), coprimeMöbius e j / (j : ℝ)| := mul_le_of_le_one_left (abs_nonneg _) hcoef
        _ ≤ _ := hH
        _ ≤ B := by
          dsimp [B]
          have hhR : (e : ℝ) ≤ h := by exact_mod_cast hel
          gcongr
    _ = (h.divisors.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (h : ℝ) * B := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast divisors_card_le h) hB
    _ = _ := by dsimp [B]; ring

theorem short_progression_interval :
    ∃ C > (0 : ℝ), ∀ n h lo hi : ℕ, 0 < h → h ≤ cutoff n → lo ≤ hi →
      |∑ a ∈ (Ioc lo hi).filter (fun a => h ∣ a), shortWeight n a| ≤
        C * ((hi : ℝ) - lo) * ((cutoff n / h : ℕ) : ℝ)^(-1/10 : ℝ) * (h : ℝ)^2 +
          cutoff n := by
  obtain ⟨C,hC,hH⟩ := gcd_harmonic_bound
  refine ⟨C,hC,fun n h lo hi hh hU hI => ?_⟩
  let V := ∑ a ∈ (Ioc lo hi).filter (fun a => h ∣ a), shortWeight n a
  let H := gcdHarmonic h (cutoff n)
  let t := ((hi : ℝ) - lo) / (h : ℝ)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hI)) (Nat.cast_nonneg _)
  have hhR : (h : ℝ) ≠ 0 := by positivity
  calc
    _ = |(V+t*H)-t*H| := by rw [add_sub_cancel_right]
    _ ≤ |V+t*H|+|t*H| := abs_sub _ _
    _ ≤ (cutoff n : ℝ) + t * (C * ((cutoff n / h : ℕ) : ℝ)^(-1/10 : ℝ) * (h : ℝ)^3) := by
      rw [abs_mul,abs_of_nonneg ht]
      exact add_le_add (short_progression_floor_error hI hh n) (mul_le_mul_of_nonneg_left (hH _ _ hh hU) ht)
    _ = _ := by dsimp [t]; field_simp; ring

/-- Principal Gauss factor after reducing the rational angle against the short factor. -/
def principalFactor (q a : ℕ) : ℝ :=
  mob (q / a.gcd q) / ((q / a.gcd q).totient : ℝ)

private def principalDivisorCoeff (q h : ℕ) : ℝ :=
  ∑ x ∈ h.divisorsAntidiagonal, mob x.1 *
    (mob (q / x.2) / ((q / x.2).totient : ℝ))

private theorem principalFactor_expand {q : ℕ} (hq : 0 < q) (a : ℕ) :
    principalFactor q a = ∑ h ∈ q.divisors.filter (fun h => h ∣ a), principalDivisorCoeff q h := by
  have hf : (a.gcd q).divisors = q.divisors.filter (fun h => h ∣ a) := by
    ext h
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hg,_⟩
      exact ⟨⟨dvd_trans hg (Nat.gcd_dvd_right _ _),hq.ne'⟩,dvd_trans hg (Nat.gcd_dvd_left _ _)⟩
    · rintro ⟨⟨hh',_⟩,hd'⟩
      exact ⟨Nat.dvd_gcd hd' hh', (Nat.gcd_pos_of_pos_right a hq).ne'⟩
  rw [← hf]
  exact ((sum_eq_iff_sum_mul_moebius_eq (f := principalDivisorCoeff q)
      (g := fun h => mob (q / h) / ((q / h).totient : ℝ))).mpr
        (fun _ _ => rfl) (a.gcd q) (Nat.gcd_pos_of_pos_right a hq)).symm

private theorem abs_principalFactor_le {q b : ℕ} (hq : 0 < q) (hb : b ∈ q.divisors) :
    |mob (q/b) / ((q/b).totient : ℝ)| ≤ 1 := by
  have hq' : 0 < q/b := Nat.div_pos (le_of_mem_divisors hb) (Nat.pos_of_mem_divisors hb)
  have h1 : (1 : ℝ) ≤ (q/b).totient := by exact_mod_cast (Nat.totient_pos.mpr hq')
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (q/b).totient from Nat.cast_nonneg _)]
  exact (div_le_one (zero_lt_one.trans_le h1)).mpr ((abs_mob_le _).trans h1)

private theorem abs_principalDivisorCoeff_le {q h : ℕ} (hq : 0 < q) (hh : h ∈ q.divisors) :
    |principalDivisorCoeff q h| ≤ h := by
  unfold principalDivisorCoeff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ h.divisorsAntidiagonal, (1 : ℝ) := by
      refine sum_le_sum fun x hx => ?_
      have hx' := Nat.snd_mem_divisors_of_mem_antidiagonal hx
      have hq' : x.2 ∈ q.divisors :=
        Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hx').trans (Nat.dvd_of_mem_divisors hh), hq.ne'⟩
      rw [abs_mul]
      exact mul_le_one₀ (abs_mob_le _) (abs_nonneg _) (abs_principalFactor_le hq hq')
    _ = (h.divisors.card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast
        (show h.divisorsAntidiagonal.card = h.divisors.card from by
          rw [← Nat.map_div_right_divisors, card_map])
    _ ≤ _ := by exact_mod_cast divisors_card_le h

/-- Uniform principal short-initial interval cancellation for the original Möbius weight,
with no averaging over the target or the reduced residue class. -/
theorem principal_short_prefix :
    ∃ C > (0 : ℝ), ∀ n q lo hi : ℕ, 0 < q → q ≤ cutoff n → lo ≤ hi →
      |∑ a ∈ Ioc lo hi, shortWeight n a * principalFactor q a| ≤
        C * ((hi : ℝ) - lo) * ((cutoff n / q : ℕ) : ℝ)^(-1/10 : ℝ) * (q : ℝ)^4 +
          (cutoff n : ℝ) * (q : ℝ)^2 := by
  obtain ⟨C,hC,hProg⟩ := short_progression_interval
  refine ⟨C,hC,fun n q lo hi hq hU hI => ?_⟩
  let D : ℝ := C * ((hi : ℝ) - lo)
  let R : ℝ := ((cutoff n/q : ℕ) : ℝ)^(-1/10 : ℝ)
  have hD : 0 ≤ D := mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast hI))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hUq : (0 : ℝ) < (cutoff n/q : ℕ) := by exact_mod_cast Nat.div_pos hU hq
  have hx :
      (∑ a ∈ Ioc lo hi, shortWeight n a * principalFactor q a) =
        ∑ h ∈ q.divisors, principalDivisorCoeff q h *
          ∑ a ∈ (Ioc lo hi).filter (fun a => h ∣ a), shortWeight n a := by
    calc
      _ = ∑ a ∈ Ioc lo hi, ∑ h ∈ q.divisors,
            if h ∣ a then principalDivisorCoeff q h * shortWeight n a else 0 := by
        refine sum_congr rfl fun a _ => ?_
        rw [principalFactor_expand hq, ← sum_filter, mul_comm (shortWeight n a), sum_mul]
      _ = ∑ h ∈ q.divisors, ∑ a ∈ Ioc lo hi,
          if h ∣ a then principalDivisorCoeff q h * shortWeight n a else 0 := sum_comm
      _ = _ := by simp_rw [← sum_filter, mul_sum]
  rw [hx]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _h ∈ q.divisors, (q : ℝ) * (D * R * (q : ℝ)^2 + cutoff n) := by
      refine sum_le_sum fun h hh => ?_
      have hh₀ := Nat.pos_of_mem_divisors hh
      have hhq := le_of_mem_divisors hh
      have hhqr : (h : ℝ) ≤ q := by exact_mod_cast hhq
      have hdiv : ((cutoff n/q : ℕ) : ℝ) ≤ (cutoff n/h : ℕ) := by
        exact_mod_cast Nat.div_le_div_left hhq hh₀
      have hpow := Real.rpow_le_rpow_of_nonpos hUq hdiv (by norm_num : (-1/10 : ℝ) ≤ 0)
      have hbound :
          C * ((hi : ℝ) - lo) * ((cutoff n / h : ℕ) : ℝ)^(-1/10 : ℝ) * (h : ℝ)^2 +
            cutoff n ≤ D * R * (q : ℝ)^2 + cutoff n := by
        dsimp [R]
        change D * _ * _ + _ ≤ _
        gcongr
      rw [abs_mul]
      exact mul_le_mul ((abs_principalDivisorCoeff_le hq hh).trans hhqr)
        ((hProg n h lo hi hh₀ (hhq.trans hU) hI).trans hbound) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (q.divisors.card : ℝ) * ((q : ℝ) * (D * R * (q : ℝ)^2 + cutoff n)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * ((q : ℝ) * (D * R * (q : ℝ)^2 + cutoff n)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast divisors_card_le q) (by positivity)
    _ = _ := by dsimp [D,R]; ring

end
end B22BalancedPrincipalProgressions

end

section

open Finset
open scoped Classical

namespace B22BalancedPrincipalMass

noncomputable section

open B22BalancedPrincipalProgressions B22BalancedDoubleMass
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private theorem totient_mul_divisor_count {r : ℕ} (hr : 0 < r) :
    r ≤ r.totient * r.divisors.card := by
  let S := r.primeFactors
  let P := ∏ p ∈ S, (p-1)
  have hP : 0 < P := prod_pos fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hcard : 2^S.card ≤ r.divisors.card := by
    rw [Nat.card_divisors hr.ne', ← Finset.prod_const (b := 2)]
    change (∏ _p ∈ S, 2) ≤ ∏ p ∈ S, (r.factorization p + 1)
    apply prod_le_prod
    intro p hp
    have hp' : p ∈ r.factorization.support := by simpa only [Nat.support_factorization] using hp
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')
    omega
  have hprod : (∏ p ∈ S, p) ≤ P*r.divisors.card := by
    calc
      _ ≤ ∏ p ∈ S, (p-1)*2 := by
        refine prod_le_prod fun p hp => ?_
        have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
      _ = P*2^S.card := by unfold P; rw [prod_mul_distrib,prod_const]
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  apply Nat.le_of_mul_le_mul_right _ hP
  calc
    r * P = r.totient*(∏ p ∈ S, p) := (Nat.totient_mul_prod_primeFactors r).symm
    _ ≤ r.totient*(P*r.divisors.card) := Nat.mul_le_mul_left _ hprod
    _ = _ := by ring

theorem principalFactor_le_gcd {q : ℕ} (hq : 0 < q) (a : ℕ) :
    |principalFactor q a| ≤
      ((q/a.gcd q).divisors.card : ℝ) * (a.gcd q : ℝ) / (q : ℝ) := by
  let g := a.gcd q
  let r := q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hq
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right a q)) hg
  have hrR : (0 : ℝ) < r := by positivity
  have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have he : (g : ℝ)*(r : ℝ) = q := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right a q)
  have hf : ‖((ArithmeticFunction.moebius r : ℤ) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
  change |((ArithmeticFunction.moebius r : ℤ) : ℝ)/(r.totient : ℝ)| ≤ _
  rw [abs_div,abs_of_nonneg (by positivity : (0 : ℝ) ≤ r.totient)]
  calc
    _ ≤ (1 : ℝ)/(r.totient : ℝ) := by
      exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hf) hφ.le
    _ ≤ (r.divisors.card : ℝ)/(r : ℝ) := by
      rw [div_le_div_iff₀ hφ hrR,one_mul]
      exact_mod_cast (totient_mul_divisor_count hr).trans_eq (mul_comm _ _)
    _ = _ := by change _ = (r.divisors.card : ℝ)*(g : ℝ)/(q : ℝ); rw [← he]; field_simp

/-- The full positive mass of the original short weights with their exact
principal Gauss coefficient, uniformly over the modulus and every short window. -/
theorem principal_absolute_mass {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n q : ℕ, 0 < q → q ≤ n →
      ∀ S ⊆ Ioc 0 n,
      (∑ a ∈ S, ‖shortWeight n a‖ * |principalFactor q a|/(a : ℝ)) ≤
        C*(n : ℝ)^(3*ε)*logScale n/(q : ℝ) := by
  obtain ⟨A,hA,hτ⟩ := card_divisors_le_rpow hε
  refine ⟨A^3,by positivity,fun n q hq hqn S hS => ?_⟩
  let x : ℝ := n
  let T := A*x^ε
  let D := T^2/(q : ℝ)
  have hqR : (0 : ℝ) < q := by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hbound {b : ℕ} (hb : 0 < b) (hbn : b ≤ n) : (b.divisors.card : ℝ) ≤ T :=
    (hτ b hb.ne').trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by dsimp [x]; exact_mod_cast hbn) hε.le) hA.le)
  let G (a d : ℕ) : ℝ := if d ∣ a then (d : ℝ)/(a : ℝ) else 0
  have hs (a : ℕ) (ha : a ∈ S) : ‖shortWeight n a‖ * |principalFactor q a|/(a : ℝ) ≤
      D*∑ d ∈ q.divisors, G a d := by
    obtain ⟨ha₀,han⟩ := mem_Ioc.mp (hS ha)
    let g := a.gcd q
    let r := q/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right a hq
    have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right a q)) hg
    have hgs : g ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩
    have hrn : r ≤ n := (Nat.div_le_self _ _).trans hqn
    have hW := (norm_shortWeight_le_divisors n a).trans (hbound ha₀ han)
    have hF := (principalFactor_le_gcd hq a).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound hr hrn) (Nat.cast_nonneg g)) hqR.le)
    calc
      _ ≤ T*(T*(g : ℝ)/(q : ℝ))/(a : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul hW hF (abs_nonneg _) hT) (Nat.cast_nonneg _)
      _ = D*((g : ℝ)/(a : ℝ)) := by dsimp [D]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hD
        have hgg : G a g = (g : ℝ)/(a : ℝ) := ite_eq_left (Nat.gcd_dvd_left a q)
        rw [← hgg]
        exact single_le_sum (fun d _ => by unfold G; split_ifs <;> positivity) hgs
  have hcolumn (d : ℕ) (hd : d ∈ q.divisors) : (∑ a ∈ S, G a d) ≤ logScale n := by
    have hd₀ := Nat.pos_of_mem_divisors hd
    have hdR : (0 : ℝ) < d := by positivity
    calc
      _ ≤ ∑ a ∈ Ioc 0 n, G a d :=
        sum_le_sum_of_subset_of_nonneg hS (fun a _ _ => by unfold G; split_ifs <;> positivity)
      _ = (d : ℝ)*∑ a ∈ (Ioc 0 n).filter (fun a => d ∣ a), (1 : ℝ)/(a : ℝ) := by
        dsimp only [G]
        rw [← sum_filter,mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ (d : ℝ)*(logScale n/(d : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_multiples_le hd₀) hdR.le
      _ = _ := by field_simp
  calc
    _ ≤ ∑ a ∈ S, D*∑ d ∈ q.divisors, G a d := sum_le_sum hs
    _ = D*∑ d ∈ q.divisors, ∑ a ∈ S, G a d := by rw [← mul_sum,sum_comm]
    _ ≤ D*∑ _d ∈ q.divisors, logScale n := mul_le_mul_of_nonneg_left (sum_le_sum hcolumn) hD
    _ ≤ D*(T*logScale n) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hbound hq hqn) (zero_le_one.trans (one_le_logScale n))) hD
    _ = _ := by
      have hx₀ : (0 : ℝ) < x := by dsimp [x]; exact_mod_cast hq.trans_le hqn
      dsimp only [D,T]
      rw [show ((A*x^ε)^2/(q : ℝ))*(A*x^ε*logScale n) = (A*x^ε)^3*logScale n/(q : ℝ) by ring,
        mul_pow,← Real.rpow_mul_natCast hx₀.le,mul_comm ε]
      rfl

end
end B22BalancedPrincipalMass

end

section

open Filter Finset
open scoped Classical

namespace B22BalancedSmallPrincipal

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedPrincipalProgressions

/-- At genuinely small denominators, the original truncated short weight has
power-saving cancellation on every initial interval of one short dyadic interval. -/
theorem small_principal_prefix :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q lo hi : ℕ, ∀ A : ℝ,
      0 < q → (q : ℝ) ≤ (n : ℝ)^(1/10000 : ℝ) →
      lo ≤ hi → ((hi : ℝ)-lo) ≤ A → (n : ℝ)^(1/4 : ℝ) ≤ A →
      |∑ a ∈ Ioc lo hi, shortWeight n a * principalFactor q a| ≤
        C * A / (q : ℝ) * (n : ℝ)^(-1/200 : ℝ) := by
  obtain ⟨C,hC,hmain⟩ := principal_short_prefix
  refine ⟨C+1,by positivity,?_⟩
  let ε : ℝ := (1/16 : ℝ) - (1/10000 + 3/50)
  have hε : 0 < ε := by norm_num [ε]
  have hbig := ((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hbig,eventually_ge_atTop (1 : ℕ)] with n hbig hn q lo hi A hq hql hI hlen hA
  let x : ℝ := n
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hA0 : 0 ≤ A := (Real.rpow_nonneg hx'.le _).trans hA
  have hqR : (0 : ℝ) < q := by positivity
  change 4 ≤ x^ε at hbig
  change (q : ℝ) ≤ x^(1/10000 : ℝ) at hql
  have hpowlarge : 4*x^(1/10000 + 3/50 : ℝ) ≤ x^(1/16 : ℝ) := by
    calc
      _ ≤ x^ε*x^(1/10000 + 3/50 : ℝ) :=
        mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hx'.le _)
      _ = _ := by rw [← Real.rpow_add hx',show ε+(1/10000+3/50)=1/16 by norm_num [ε]]
  have hX := Real.one_le_rpow hx (show (0 : ℝ) ≤ 1/10000 + 3/50 by norm_num)
  have hcFloor : (cutoff n : ℝ) ≤ x^(1/16 : ℝ) := Nat.floor_le (by positivity)
  have hcLow : x^(1/16 : ℝ)/2 ≤ (cutoff n : ℝ) := by
    have h1 := Nat.lt_floor_add_one (x^(1/16 : ℝ))
    change x^(1/16 : ℝ) < (cutoff n : ℝ)+1 at h1
    nlinarith [hpowlarge]
  have hmul : (q : ℝ)*x^(3/50 : ℝ) ≤ x^(1/10000+3/50 : ℝ) := by
    rw [Real.rpow_add hx']
    exact mul_le_mul_of_nonneg_right hql (Real.rpow_nonneg hx'.le _)
  have hx1 := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 3/50)
  have hqUreal : (q : ℝ) ≤ cutoff n := by
    nlinarith [hpowlarge, hcLow, hmul, mul_le_mul_of_nonneg_left hx1 hqR.le]
  have hqU : q ≤ cutoff n := by exact_mod_cast hqUreal
  have hmod := Nat.mod_lt (cutoff n) hq
  have hmodR : (((cutoff n) % q : ℕ) : ℝ) < q := by exact_mod_cast hmod
  have hdiv : (q : ℝ)*((cutoff n / q : ℕ) : ℝ) + (((cutoff n) % q : ℕ) : ℝ) = cutoff n := by
    exact_mod_cast Nat.div_add_mod (cutoff n) q
  have hL : x^(3/50 : ℝ) ≤ ((cutoff n / q : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ hqR
    nlinarith [mul_le_mul_of_nonneg_left hx1 hqR.le]
  have hR : ((cutoff n/q : ℕ) : ℝ)^(-1/10 : ℝ) ≤ x^(-3/500 : ℝ) := by
    calc
      _ ≤ (x^(3/50 : ℝ))^(-1/10 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx' _) hL (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hx'.le]; norm_num
  have hq5 : (q : ℝ)^5 ≤ x^(5/10000 : ℝ) := by
    calc
      _ ≤ (x^(1/10000 : ℝ))^5 := pow_le_pow_left₀ hqR.le hql _
      _ = _ := by rw [← Real.rpow_mul_natCast hx'.le]; norm_num
  have hq3 : (q : ℝ)^3 ≤ x^(3/10000 : ℝ) := by
    calc
      _ ≤ (x^(1/10000 : ℝ))^3 := pow_le_pow_left₀ hqR.le hql _
      _ = _ := by rw [← Real.rpow_mul_natCast hx'.le]; norm_num
  have hQ1 :
      C * ((hi : ℝ)-lo) * ((cutoff n/q : ℕ) : ℝ)^(-1/10 : ℝ) * (q : ℝ)^5 ≤
        C*A*x^(-1/200 : ℝ) := by
    calc
      _ ≤ C*A*x^(-3/500 : ℝ)*x^(5/10000 : ℝ) := by
        have hleft : 0 ≤ (hi : ℝ)-lo := sub_nonneg.mpr (by exact_mod_cast hI)
        gcongr
      _ = C*A*x^(-11/2000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hx']
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)
  have hQ2 : (cutoff n : ℝ) * (q : ℝ)^3 ≤ A*x^(-1/200 : ℝ) := by
    calc
      _ ≤ x^(1/16 : ℝ)*x^(3/10000 : ℝ) := by gcongr
      _ = x^(157/2500 : ℝ) := by rw [← Real.rpow_add hx']; norm_num
      _ ≤ x^(49/200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x^(1/4 : ℝ)*x^(-1/200 : ℝ) := by rw [← Real.rpow_add hx']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hx'.le _)
  calc
    _ ≤ (C * ((hi : ℝ)-lo) * ((cutoff n/q : ℕ) : ℝ)^(-1/10 : ℝ) * (q : ℝ)^4 +
          (cutoff n : ℝ) * (q : ℝ)^2) := hmain n q lo hi hq hqU hI
    _ = (C * ((hi : ℝ)-lo) * ((cutoff n/q : ℕ) : ℝ)^(-1/10 : ℝ) * (q : ℝ)^5 +
          (cutoff n : ℝ) * (q : ℝ)^3) / (q : ℝ) := by field_simp
    _ ≤ (C*A*x^(-1/200 : ℝ)+A*x^(-1/200 : ℝ))/(q : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add hQ1 hQ2) hqR.le
    _ = _ := by ring

/-- Uniform initial interval cancellation pays the exact endpoint and variation of a
physical short-row multiplier. -/
theorem interval_abel_bound {lo hi : ℕ} (hI : lo < hi) (g f : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hp : ∀ j : ℕ, lo ≤ j → j ≤ hi →
      |∑ a ∈ Ioc lo j, g a| ≤ B) :
    |∑ a ∈ Ioc lo hi, g a * f a| ≤ B *
      (|f hi| + ∑ i ∈ Ioc lo (hi-1), |f (i+1)-f i|) := by
  let w (a : ℕ) := if lo < a then g a else 0
  have hprefix (j : ℕ) :
      (∑ a ∈ range (j+1), w a) = ∑ a ∈ Ioc lo j, g a := by
    dsimp [w]
    rw [← sum_filter]
    congr 1
    ext a
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  have hsum :
      (∑ a ∈ Ioc lo hi, g a * f a) = ∑ a ∈ Ioc lo hi, f a • w a := by
    refine sum_congr rfl fun a ha => ?_
    rw [smul_eq_mul, show w a = g a from ite_eq_left (mem_Ioc.mp ha).1, mul_comm]
  rw [hsum, sum_Ioc_by_parts f w hI, hprefix hi, hprefix lo,
    Ioc_eq_empty_of_le le_rfl, sum_empty, smul_zero, sub_zero]
  simp only [smul_eq_mul, hprefix]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, mul_add, mul_sum]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (hp hi hI.le le_rfl) (abs_nonneg _)).trans_eq (mul_comm _ _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi' => ?_)
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi'
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hp i hi₁.le (by omega)) (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- The saved principal row survives any multiplier of bounded variation on the
actual exact interval selected by the opposite short factor. -/
theorem small_principal_weighted_prefix :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q lo hi : ℕ, ∀ A : ℝ,
      0 < q → (q : ℝ) ≤ (n : ℝ)^(1/10000 : ℝ) →
      lo < hi → ((hi : ℝ)-lo) ≤ A → (n : ℝ)^(1/4 : ℝ) ≤ A →
      ∀ f : ℕ → ℝ,
        |∑ a ∈ Ioc lo hi, shortWeight n a * principalFactor q a * f a| ≤
          C * A / (q : ℝ) * (n : ℝ)^(-1/200 : ℝ) *
            (|f hi| + ∑ i ∈ Ioc lo (hi-1), |f (i+1)-f i|) := by
  obtain ⟨C,hC,h⟩ := small_principal_prefix
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn q lo hi A hq hqL hI hlen hA f
  have hA0 : 0 ≤ A := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hA
  apply interval_abel_bound hI (fun a => shortWeight n a * principalFactor q a) f _ (by positivity)
  intro j hj hj'
  have hjR : (j : ℝ) ≤ hi := by exact_mod_cast hj'
  exact hn q lo j A hq hqL hj ((sub_le_sub_right hjR _).trans hlen) hA

end
end B22BalancedSmallPrincipal

end

section

open Filter Finset MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedPrincipalDensity

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedPrincipalProgressions B22BalancedSmallPrincipal

private def shortMultiplier (W : ℝ → ℝ) (u : ℝ) (i : ℕ) : ℝ :=
  (i : ℝ)⁻¹ * W (u*(i : ℝ)⁻¹)

private theorem shortMultiplier_step {W : ℝ → ℝ} (hW : Differentiable ℝ W)
    {K : ℝ} (hD : ∀ y, |W y + y*deriv W y| ≤ K) {A : ℝ} (hA : 0 < A)
    (u : ℝ) {i : ℕ} (hi : A ≤ i) :
    |shortMultiplier W u (i+1)-shortMultiplier W u i| ≤ K/A^2 := by
  let f (t : ℝ) := t * W (u*t)
  have hf (t : ℝ) : HasDerivAt f (W (u*t) + (u*t)*deriv W (u*t)) t := by
    have hlin : HasDerivAt (fun y : ℝ => u*y) u t := by
      simpa using (hasDerivAt_id t).const_mul u
    have hd := ((hW (u*t)).hasDerivAt.comp t hlin)
    convert (hasDerivAt_id t).mul hd using 1
    · rfl
    · simp only [Function.comp_apply,id_eq,one_mul]
      ring
  have hb : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv f t‖ ≤ K := fun t _ =>
    by simpa only [(hf t).deriv,Real.norm_eq_abs] using hD (u*t)
  have hi' : (i : ℝ) ≤ (i+1 : ℕ) := by exact_mod_cast Nat.le_succ i
  have hi₀ : (0 : ℝ) < i := hA.trans_le hi
  have hi₁ : (0 : ℝ) < (i+1 : ℕ) := hi₀.trans_le hi'
  have hM := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hf t).differentiableAt) hb (Set.mem_univ ((i : ℝ)⁻¹))
      (Set.mem_univ ((((i+1 : ℕ) : ℝ))⁻¹))
  have hK := (abs_nonneg _).trans (hD 0)
  have hinv : (((i+1 : ℕ) : ℝ))⁻¹ ≤ (i : ℝ)⁻¹ := (inv_le_inv₀ hi₁ hi₀).2 hi'
  have hsub : (i : ℝ)⁻¹ - (((i+1 : ℕ) : ℝ))⁻¹ = 1/((i : ℝ)*(i+1 : ℕ)) := by
    push_cast
    field_simp
    ring
  have hbase : A^2 ≤ (i : ℝ)*(i+1 : ℕ) := by
    rw [pow_two]
    exact mul_le_mul hi (hi.trans hi') hA.le hi₀.le
  have h := one_div_le_one_div_of_le (show 0 < A^2 by positivity) hbase
  change |f (((i+1 : ℕ) : ℝ)⁻¹) - f ((i : ℝ)⁻¹)| ≤ _
  rw [div_eq_mul_inv]
  calc
    _ ≤ K*|(((i+1 : ℕ) : ℝ)⁻¹)-(i : ℝ)⁻¹| := by simpa only [Real.norm_eq_abs] using hM
    _ = K*(1/((i : ℝ)*(i+1 : ℕ))) := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hinv),hsub]
    _ ≤ _ := by simpa only [one_div] using mul_le_mul_of_nonneg_left h hK

private theorem shortMultiplier_variation {W : ℝ → ℝ} (hW : Differentiable ℝ W)
    {K A : ℝ} (hW₀ : ∀ y, |W y| ≤ K) (hW₁ : ∀ y, |W y + y*deriv W y| ≤ K)
    (hA : 0 < A) (u : ℝ) {lo hi : ℕ} (hI : lo < hi)
    (hlo : A ≤ (lo+1 : ℕ)) (hHi : (hi : ℝ)-lo ≤ A) :
    |shortMultiplier W u hi| +
      ∑ i ∈ Ioc lo (hi-1), |shortMultiplier W u (i+1)-shortMultiplier W u i| ≤ 2*K/A := by
  have hK := (abs_nonneg _).trans (hW₀ 0)
  have hh : A ≤ (hi : ℝ) := hlo.trans (by exact_mod_cast Nat.succ_le_of_lt hI)
  have hh₀ : (0 : ℝ) < hi := hA.trans_le hh
  have htop : |shortMultiplier W u hi| ≤ K/A := by
    rw [shortMultiplier,abs_mul,abs_of_nonneg (inv_nonneg.mpr hh₀.le),div_eq_inv_mul]
    exact mul_le_mul ((inv_le_inv₀ hh₀ hA).mpr hh) (hW₀ _) (abs_nonneg _) (inv_nonneg.mpr hA.le)
  have hcN : (Ioc lo (hi-1)).card ≤ hi-lo := by
    rw [Nat.card_Ioc]
    omega
  have hc : ((Ioc lo (hi-1)).card : ℝ) ≤ A := by
    have hc' : ((Ioc lo (hi-1)).card : ℝ) ≤ ((hi-lo : ℕ) : ℝ) := by exact_mod_cast hcN
    rw [Nat.cast_sub hI.le] at hc'
    exact hc'.trans hHi
  have hs : (∑ i ∈ Ioc lo (hi-1),
    |shortMultiplier W u (i+1)-shortMultiplier W u i|) ≤ K/A := by
    calc
      _ ≤ ∑ _i ∈ Ioc lo (hi-1), K/A^2 := by
        refine sum_le_sum fun i hi' => ?_
        have hil : (lo+1 : ℕ) ≤ i := Nat.succ_le_of_lt (mem_Ioc.mp hi').1
        exact shortMultiplier_step hW hW₁ hA u (hlo.trans (by exact_mod_cast hil))
      _ = ((Ioc lo (hi-1)).card : ℝ)*(K/A^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ A*(K/A^2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp
  rw [show 2*K/A = K/A + K/A by ring]
  exact add_le_add htop hs

/-- The original sharp comparable condition cuts each short interval into
another exact short interval, with all threshold equalities retained. -/
theorem comparable_short_interval (n b lo hi : ℕ) (hI : lo ≤ hi) :
    ∃ l r : ℕ, lo ≤ l ∧ l ≤ r ∧ r ≤ hi ∧
      (Ioc lo hi).filter (fun a => comparable n a b) = Ioc l r := by
  let k := Real.exp (logScale n^(3/50 : ℝ))
  have hk : 1 ≤ k := Real.one_le_exp_iff.mpr
    (Real.rpow_nonneg (zero_le_one.trans (one_le_logScale n)) _)
  have hc (a : ℕ) : comparable n a b ↔ (a : ℝ) ≤ k*b ∧ (b : ℝ) ≤ k*a := by
    change (max a b : ℝ) ≤ k*(min a b : ℝ) ↔ _
    rcases le_total a b with hab | hba
    · have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
      rw [max_eq_right habR,min_eq_left habR]
      have hd : (a : ℝ) ≤ k*b := habR.trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hk)
      simp [hd]
    · have hbaR : (b : ℝ) ≤ a := by exact_mod_cast hba
      rw [max_eq_left hbaR,min_eq_right hbaR]
      have hd : (b : ℝ) ≤ k*a := hbaR.trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hk)
      simp [hd]
  let S := (Ioc lo hi).filter (fun a => comparable n a b)
  by_cases hS : S.Nonempty
  · let L := S.min' hS
    let R := S.max' hS
    have hlo := mem_filter.mp (min'_mem S hS)
    have hhi := mem_filter.mp (max'_mem S hS)
    have hal := (mem_Ioc.mp hlo.1).1
    have har := (mem_Ioc.mp hhi.1).2
    have hLR := min'_le S R (max'_mem S hS)
    refine ⟨L-1,R,by omega,by omega,har,?_⟩
    change S = _
    ext a
    constructor
    · intro ha
      have hl := min'_le S a ha
      have hr := le_max' S a ha
      exact mem_Ioc.mpr ⟨by omega,hr⟩
    · intro ha
      obtain ⟨ha₁,ha₂⟩ := mem_Ioc.mp ha
      have haL : L ≤ a := by omega
      have haRr : (a : ℝ) ≤ R := by exact_mod_cast ha₂
      have haLr : (L : ℝ) ≤ a := by exact_mod_cast haL
      have hk₀ : 0 ≤ k := zero_le_one.trans hk
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,ha₂.trans har⟩,
        (hc a).mpr ⟨haRr.trans ((hc R).mp hhi.2).1,
          ((hc L).mp hlo.2).2.trans (mul_le_mul_of_nonneg_left haLr hk₀)⟩⟩
  · exact ⟨lo,lo,le_rfl,le_rfl,hI,by
      change S = _
      rw [not_nonempty_iff_eq_empty.mp hS, Ioc_eq_empty_of_le le_rfl]⟩

def principalDensity (n q : ℕ) (s : Finset ℕ) (P : ℝ) (W w : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((w x * ∑ a ∈ s, shortWeight n a * principalFactor q a * shortMultiplier W (x/P) a : ℝ) : ℂ)

/-- Uniform bound for the small-modulus continuous principal density after
restoring the original comparable condition against the opposite factor. -/
theorem small_principal_density_pointwise :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q lo hi b : ℕ, ∀ A : ℝ,
      0 < q → (q : ℝ) ≤ (n : ℝ)^(1/10000 : ℝ) →
      lo ≤ hi → (hi : ℝ)-lo ≤ A → A ≤ (lo+1 : ℕ) →
      (n : ℝ)^(1/4 : ℝ) ≤ A →
      ∀ (P K : ℝ) (W w : ℝ → ℝ), Differentiable ℝ W →
      (∀ y, |W y| ≤ K) → (∀ y, |W y+y*deriv W y| ≤ K) → (∀ x, |w x| ≤ 1) →
      ∀ x : ℝ, ‖principalDensity n q ((Ioc lo hi).filter (fun a => comparable n a b)) P W w x‖ ≤
        C*K/(q : ℝ)*(n : ℝ)^(-1/200 : ℝ) := by
  obtain ⟨C,hC,hB⟩ := small_principal_weighted_prefix
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hB,eventually_ge_atTop (1 : ℕ)] with n hn hn0 q lo hi b A hq hqL hI hl hlo hA P K W w hW hW₀ hW₁ hw x
  have hA₀ : 0 < A := (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) _).trans_le hA
  have hqR : (0 : ℝ) < q := by positivity
  have hK := (abs_nonneg _).trans (hW₀ 0)
  obtain ⟨l,r,hlo',hlr,hhi',hEq⟩ := comparable_short_interval n b lo hi hI
  rw [hEq]
  rcases hlr.eq_or_lt with rfl | hlr'
  · simp only [principalDensity,Ioc_eq_empty_of_le le_rfl,sum_empty,mul_zero,Complex.ofReal_zero,norm_zero]
    positivity
  · have hlen : (r : ℝ)-l ≤ A := by
      have hL : (lo : ℝ) ≤ l := by exact_mod_cast hlo'
      have hR : (r : ℝ) ≤ hi := by exact_mod_cast hhi'
      linarith
    have hla : A ≤ (l+1 : ℕ) := hlo.trans (by exact_mod_cast Nat.succ_le_succ hlo')
    let f := shortMultiplier W (x/P)
    have hSum := hn q l r A hq hqL hlr' hlen hA f
    have hv := shortMultiplier_variation hW hW₀ hW₁ hA₀ (x/P) hlr' hla hlen
    rw [principalDensity,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ |∑ a ∈ Ioc l r, shortWeight n a * principalFactor q a * f a| :=
        mul_le_of_le_one_left (abs_nonneg _) (hw _)
      _ ≤ _ := hSum
      _ ≤ (C*A/(q : ℝ)*(n : ℝ)^(-1/200 : ℝ))*(2*K/A) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by field_simp

end
end B22BalancedPrincipalDensity

end

section

open Filter Finset MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedPrincipalEnergy

noncomputable section

open B22BalancedPrincipalDensity
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem compact_fourier_energy {f : ℝ → ℂ} {N M : ℝ} (hN : 0 ≤ N) (_hM : 0 ≤ M)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : tsupport f ⊆ Set.Icc 0 N)
    (h : ∀ x, ‖f x‖ ≤ M) :
    (∫ β : ℝ, ‖𝓕 f β‖^2) ≤ N*M^2 := by
  have hc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hs
  let g : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hf
  have hg : (g : ℝ → ℂ) = f := rfl
  have hF : (∫ β : ℝ, ‖𝓕 f β‖^2) = ∫ x : ℝ, ‖f x‖^2 := by
    simpa only [SchwartzMap.fourier_coe,hg] using SchwartzMap.integral_norm_sq_fourier g
  have hi : Integrable (fun x => ‖f x‖^2) := by
    simpa only [hg] using B22BalancedLogPlancherel.sq_integrable g
  rw [hF, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc 0 N)
    (f := fun x => ‖f x‖^2) (fun x hx => by
      have hz : f x = 0 := by
        by_contra hne
        exact hx (hs (subset_closure (show x ∈ Function.support f from hne)))
      simp [hz])]
  calc
    _ ≤ ∫ _x in Set.Icc 0 N, M^2 := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const isCompact_Icc.measure_ne_top)
        measurableSet_Icc
      exact fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) _
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hN]

private theorem principalDensity_smooth {n q : ℕ} (s : Finset ℕ) (P : ℝ) {W w : ℝ → ℝ}
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (principalDensity n q s P W w) := by
  apply Complex.ofRealCLM.contDiff.comp
  apply hw.mul (ContDiff.sum ?_)
  intro a _
  apply contDiff_const.mul
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (a : ℝ)⁻¹ * W ((x/P)*(a : ℝ)⁻¹))
  exact contDiff_const.mul (hW.comp (by fun_prop))

private theorem principalDensity_support {n q : ℕ} (s : Finset ℕ) (P : ℝ) (W w : ℝ → ℝ) :
    tsupport (principalDensity n q s P W w) ⊆ tsupport w := by
  apply closure_mono
  intro x hx
  exact fun hw => hx (by simp [principalDensity,hw])

/-- The principal part on each exact comparable short interval has the saved
physical Fourier energy, including the common physical cutoff. -/
theorem small_principal_density_fourier :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q lo hi b : ℕ, ∀ A : ℝ,
      0 < q → (q : ℝ) ≤ (n : ℝ)^(1/10000 : ℝ) →
      lo ≤ hi → (hi : ℝ)-lo ≤ A → A ≤ (lo+1 : ℕ) →
      (n : ℝ)^(1/4 : ℝ) ≤ A →
      ∀ (P K : ℝ) (W w : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) W →
      ContDiff ℝ (⊤ : ℕ∞) w → tsupport w ⊆ Set.Icc 0 (n : ℝ) →
      (∀ y, |W y| ≤ K) → (∀ y, |W y+y*deriv W y| ≤ K) → (∀ x, |w x| ≤ 1) →
      (∫ β : ℝ,
        ‖𝓕 (principalDensity n q ((Ioc lo hi).filter (fun a => comparable n a b)) P W w) β‖^2) ≤
        (n : ℝ) * (C*K/(q : ℝ)*(n : ℝ)^(-1/200 : ℝ))^2 := by
  obtain ⟨C,hC,h⟩ := small_principal_density_pointwise
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n h q lo hi b A hq hqL hi₀ hlen hlo hA P K W w hW hw hsup hW₀ hW₁ huw
  have hK := (abs_nonneg _).trans (hW₀ 0)
  exact compact_fourier_energy (Nat.cast_nonneg _) (by positivity)
    (principalDensity_smooth _ P hW hw) ((principalDensity_support _ P W w).trans hsup)
    (h q lo hi b A hq hqL hi₀ hlen hlo hA P K W w (hW.differentiable (by simp)) hW₀ hW₁ huw)

end
end B22BalancedPrincipalEnergy

end

section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform ENNReal

namespace B22BalancedContinuousPairing

noncomputable section

def eNorm (F : 𝓢(ℝ, ℂ)) : ℝ := ‖F.toLp 2 volume‖

theorem eNorm_eq_sqrt (F : 𝓢(ℝ, ℂ)) :
    eNorm F = Real.sqrt (∫ β : ℝ, ‖F β‖^2) := by
  unfold eNorm
  rw [SchwartzMap.norm_toLp' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
  norm_num [Real.rpow_two,Real.sqrt_eq_rpow,one_div]

theorem eNorm_sum_le {ι : Type*} (s : Finset ι) (F : ι → 𝓢(ℝ, ℂ)) :
    eNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, eNorm (F i) := by
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  change ‖L (∑ i ∈ s, F i)‖ ≤ ∑ i ∈ s, ‖L (F i)‖
  rw [map_sum]
  exact norm_sum_le _ _

theorem eNorm_smul (z : ℂ) (F : 𝓢(ℝ, ℂ)) : eNorm (z • F) = ‖z‖*eNorm F := by
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  change ‖L (z • F)‖ = ‖z‖*‖L F‖
  rw [map_smul,norm_smul]

def continuousPair (S : Set ℝ) (target : ℝ → ℂ) (F G : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ β in S, target β * F β * G β

theorem continuous_pair_bound (S : Set ℝ) (target : ℝ → ℂ)
    (ht : ∀ β, ‖target β‖ = 1) (F G : 𝓢(ℝ, ℂ)) :
    ‖continuousPair S target F G‖ ≤ eNorm F * eNorm G := by
  have ha := (F.memLp 2 (volume : Measure ℝ)).mono_measure (Measure.restrict_le_self (s := S))
  have hb := (G.memLp 2 (volume : Measure ℝ)).mono_measure (Measure.restrict_le_self (s := S))
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict S) Real.HolderConjugate.two_two
    (show MemLp (F : ℝ → ℂ) (ENNReal.ofReal 2) (volume.restrict S) by simpa using ha)
    (show MemLp (G : ℝ → ℂ) (ENNReal.ofReal 2) (volume.restrict S) by simpa using hb)
  have hcs : (∫ β in S, ‖F β‖*‖G β‖) ≤
      Real.sqrt (∫ β in S, ‖F β‖^2)*Real.sqrt (∫ β in S, ‖G β‖^2) := by
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using hc
  have hrest (U : 𝓢(ℝ, ℂ)) :
      (∫ β in S, ‖U β‖^2) ≤ ∫ β : ℝ, ‖U β‖^2 :=
    setIntegral_le_integral (B22BalancedLogPlancherel.sq_integrable U) (.of_forall fun _ => sq_nonneg _)
  calc
    _ ≤ ∫ β in S, ‖target β*F β*G β‖ := norm_integral_le_integral_norm _
    _ = ∫ β in S, ‖F β‖*‖G β‖ := by simp only [norm_mul,ht,one_mul]
    _ ≤ Real.sqrt (∫ β in S, ‖F β‖^2)*Real.sqrt (∫ β in S, ‖G β‖^2) := hcs
    _ ≤ _ := by
      rw [eNorm_eq_sqrt,eNorm_eq_sqrt]
      exact mul_le_mul (Real.sqrt_le_sqrt (hrest F)) (Real.sqrt_le_sqrt (hrest G))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Retain the sharp original ratio on the principal part by taking the exact
left interval for each right factor. -/
theorem fixed_second_principal_pair {ι : Type*} (S : Set ℝ) (target : ℝ → ℂ) (ht : ∀ β, ‖target β‖ = 1)
    (B : Finset ι) (F G : ι → 𝓢(ℝ, ℂ)) {U : ℝ} (hU : ∀ b ∈ B, eNorm (F b) ≤ U)
    (v : ι → ℂ) :
    ‖∑ b ∈ B, v b * continuousPair S target (F b) (G b)‖ ≤
      U*∑ b ∈ B, ‖v b‖*eNorm (G b) := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [norm_mul]
  have h := (continuous_pair_bound S target ht (F b) (G b)).trans
    (mul_le_mul_of_nonneg_right (hU b hb) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

end
end B22BalancedContinuousPairing

end

section

open Finset Filter MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedPrincipalBox

noncomputable section

open B22BalancedPrincipalDensity B22BalancedPrincipalEnergy B22BalancedPrincipalProgressions
open B22BalancedPrincipalMass B22BalancedContinuousPairing
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

structure PrincipalWindow (n : ℕ) where
  P : ℝ
  primeWeight : ℝ → ℝ
  physicalWeight : ℝ → ℝ
  K : ℝ
  smoothPrime : ContDiff ℝ (⊤ : ℕ∞) primeWeight
  smoothPhysical : ContDiff ℝ (⊤ : ℕ∞) physicalWeight
  physicalSupport : tsupport physicalWeight ⊆ Set.Icc 0 (n : ℝ)
  primeBound : ∀ y, |primeWeight y| ≤ K
  primeDerivBound : ∀ y, |primeWeight y+y*deriv primeWeight y| ≤ K
  physicalBound : ∀ x, |physicalWeight x| ≤ 1

private theorem window_K_nonneg {n : ℕ} (B : PrincipalWindow n) : 0 ≤ B.K :=
  (abs_nonneg _).trans (B.primeBound 0)

def individualDensity {n : ℕ} (B : PrincipalWindow n) (a : ℕ) (x : ℝ) : ℂ :=
  ((B.physicalWeight x)*((a : ℝ)⁻¹*B.primeWeight ((x/B.P)*(a : ℝ)⁻¹)) : ℝ)

private theorem individualDensity_smooth {n : ℕ} (B : PrincipalWindow n) (a : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (individualDensity B a) :=
  Complex.ofRealCLM.contDiff.comp
    (B.smoothPhysical.mul (contDiff_const.mul (B.smoothPrime.comp (by fun_prop))))

private theorem individualDensity_support {n : ℕ} (B : PrincipalWindow n) (a : ℕ) :
    tsupport (individualDensity B a) ⊆ Set.Icc 0 (n : ℝ) := by
  refine (closure_mono (show Function.support (individualDensity B a) ⊆
    Function.support B.physicalWeight from fun x hx hz => hx (by simp [individualDensity,hz]))).trans B.physicalSupport

def individualSchwartz {n : ℕ} (B : PrincipalWindow n) (a : ℕ) : 𝓢(ℝ, ℂ) := by
  have hs : HasCompactSupport (individualDensity B a) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (individualDensity_support B a)
  exact hs.toSchwartzMap (individualDensity_smooth B a)

def principalCoeff (n q a : ℕ) : ℂ :=
  ((shortWeight n a * principalFactor q a : ℝ) : ℂ)

def principalFrequency {n : ℕ} (q : ℕ) (s : Finset ℕ) (B : PrincipalWindow n) : 𝓢(ℝ, ℂ) :=
  ∑ a ∈ s, principalCoeff n q a • ((𝓕 (individualSchwartz B a)) : 𝓢(ℝ, ℂ))

theorem principalFrequency_eq_fourier {n : ℕ} (q : ℕ) (s : Finset ℕ) (B : PrincipalWindow n) :
    (principalFrequency q s B : ℝ → ℂ) =
      𝓕 (principalDensity n q s B.P B.primeWeight B.physicalWeight) := by
  let F := ∑ a ∈ s, principalCoeff n q a • individualSchwartz B a
  have hF : principalFrequency q s B = (𝓕 F : 𝓢(ℝ, ℂ)) := by
    unfold principalFrequency F
    let L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ
    change (∑ a ∈ s, principalCoeff n q a • L (individualSchwartz B a)) =
      L (∑ a ∈ s, principalCoeff n q a • individualSchwartz B a)
    rw [map_sum]
    simp only [map_smul]
  have hco : (F : ℝ → ℂ) = principalDensity n q s B.P B.primeWeight B.physicalWeight := by
    funext x
    have hI (a : ℕ) : individualSchwartz B a x = individualDensity B a x := rfl
    simp only [F,sum_apply,smul_apply,smul_eq_mul,hI,principalCoeff,
      individualDensity,principalDensity,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change ((shortWeight n a : ℝ) : ℂ) * (principalFactor q a : ℂ) *
        ((B.physicalWeight x : ℂ)*((((a : ℝ)⁻¹ : ℝ) : ℂ) *
        (B.primeWeight ((x/B.P)*(a : ℝ)⁻¹) : ℂ))) =
      (B.physicalWeight x : ℂ)*((shortWeight n a : ℂ)*(principalFactor q a : ℂ) *
        (((a : ℝ)⁻¹ * B.primeWeight ((x/B.P)*(a : ℝ)⁻¹) : ℝ) : ℂ))
    rw [Complex.ofReal_mul]
    ring
  rw [hF,SchwartzMap.fourier_coe,hco]

theorem individual_fourier_l2 {n a : ℕ} (B : PrincipalWindow n) (ha : 0 < a) :
    eNorm (𝓕 (individualSchwartz B a) : 𝓢(ℝ, ℂ)) ≤
      Real.sqrt (n : ℝ)*B.K/(a : ℝ) := by
  have haR : (0 : ℝ) < a := by positivity
  have hK := window_K_nonneg B
  have hp (x : ℝ) : ‖individualDensity B a x‖ ≤ B.K/(a : ℝ) := by
    rw [individualDensity,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr haR.le)]
    calc
      _ ≤ ((a : ℝ)⁻¹ * |B.primeWeight ((x/B.P)*(a : ℝ)⁻¹)|) :=
        mul_le_of_le_one_left (by positivity) (B.physicalBound x)
      _ ≤ (a : ℝ)⁻¹*B.K := mul_le_mul_of_nonneg_left (B.primeBound _) (inv_nonneg.mpr haR.le)
      _ = _ := by rw [div_eq_inv_mul]
  have hf : (individualSchwartz B a : ℝ → ℂ) = individualDensity B a := rfl
  rw [eNorm_eq_sqrt,SchwartzMap.fourier_coe,hf]
  refine (Real.sqrt_le_sqrt (compact_fourier_energy (Nat.cast_nonneg _) (by positivity)
    (individualDensity_smooth B a) (individualDensity_support B a) hp)).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (div_nonneg hK haR.le)]
  ring

theorem principal_frequency_l2_abs {n q : ℕ} (s : Finset ℕ) (B : PrincipalWindow n)
    (hs : s ⊆ Ioc 0 n) :
    eNorm (principalFrequency q s B) ≤ Real.sqrt (n : ℝ)*B.K *
      ∑ a ∈ s, ‖shortWeight n a‖*|principalFactor q a|/(a : ℝ) := by
  unfold principalFrequency
  refine (eNorm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [eNorm_smul]
  have ha₀ := (mem_Ioc.mp (hs ha)).1
  calc
    _ ≤ ‖principalCoeff n q a‖*(Real.sqrt (n : ℝ)*B.K/(a : ℝ)) :=
      mul_le_mul_of_nonneg_left (individual_fourier_l2 B ha₀) (norm_nonneg _)
    _ = _ := by
      rw [principalCoeff,Complex.norm_real,norm_mul,Real.norm_eq_abs (r := principalFactor q a)]
      ring

theorem small_principal_frequency_l2 :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q lo hi b : ℕ, ∀ A : ℝ,
      0 < q → (q : ℝ) ≤ (n : ℝ)^(1/10000 : ℝ) →
      lo ≤ hi → (hi : ℝ)-lo ≤ A → A ≤ (lo+1 : ℕ) →
      (n : ℝ)^(1/4 : ℝ) ≤ A → ∀ B : PrincipalWindow n,
      eNorm (principalFrequency q ((Ioc lo hi).filter (fun a => comparable n a b)) B) ≤
        Real.sqrt (n : ℝ)*(C*B.K/(q : ℝ)*(n : ℝ)^(-1/200 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := small_principal_density_fourier
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn q lo hi b A hq hqL hI hlen hlo hA B
  have hK := window_K_nonneg B
  rw [eNorm_eq_sqrt,principalFrequency_eq_fourier]
  refine (Real.sqrt_le_sqrt (hn q lo hi b A hq hqL hI hlen hlo hA B.P B.K
    B.primeWeight B.physicalWeight B.smoothPrime B.smoothPhysical B.physicalSupport
    B.primeBound B.primeDerivBound B.physicalBound)).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (by positivity)]

def principalArcPair {n : ℕ} (q lo hi : ℕ) (B₁ B₂ : PrincipalWindow n)
    (R : Finset ℕ) (S : Set ℝ) (target : ℝ → ℂ) : ℂ :=
  ∑ b ∈ R, principalCoeff n q b *
    continuousPair S target (principalFrequency q ((Ioc lo hi).filter (fun a => comparable n a b)) B₁)
      (𝓕 (individualSchwartz B₂ b))

theorem principalArcPair_per_bound {n q lo hi : ℕ} (B₁ B₂ : PrincipalWindow n)
    (R : Finset ℕ) (hR : R ⊆ Ioc 0 n) (S : Set ℝ) (target : ℝ → ℂ) (hT : ∀ β, ‖target β‖ = 1)
    {U : ℝ} (hU₀ : 0 ≤ U)
    (hU : ∀ b ∈ R, eNorm (principalFrequency q ((Ioc lo hi).filter (fun a => comparable n a b)) B₁) ≤ U) :
    ‖principalArcPair q lo hi B₁ B₂ R S target‖ ≤
      U*(Real.sqrt (n : ℝ)*B₂.K)*
        ∑ b ∈ R, ‖shortWeight n b‖*|principalFactor q b|/(b : ℝ) := by
  unfold principalArcPair
  refine (fixed_second_principal_pair S target hT R _ _ hU _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hU₀
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  refine (mul_le_mul_of_nonneg_left (individual_fourier_l2 B₂ (mem_Ioc.mp (hR hb)).1) (norm_nonneg _)).trans_eq ?_
  rw [principalCoeff,Complex.norm_real,norm_mul,Real.norm_eq_abs (r := principalFactor q b)]
  ring

end
end B22BalancedPrincipalBox

end

section

open Finset MeasureTheory
open scoped Classical Interval

namespace B22BalancedWideBoxes

noncomputable section

open B22BalancedWideEndpoint B22BalancedWidePhysicalCutoff
open B22BalancedMarked B22BalancedPrincipalBox
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def boxIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  range (Nat.log 2 n+1) ×ˢ range (Nat.log 2 n+1)

def shortScale (a : ℕ) : ℕ := Nat.log 2 (a-1)

theorem shortScale_spec {a : ℕ} (ha : 2 ≤ a) (i : ℕ) :
    shortScale a=i ↔ 2^i<a ∧ a≤2^(i+1) := by
  have h₁ : 2^(shortScale a) < a := by
    have h := Nat.pow_log_le_self 2 (show a-1 ≠ 0 by omega)
    dsimp only [shortScale]
    omega
  have h₂ : a ≤ 2^(shortScale a+1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (a-1)
    dsimp only [shortScale]
    omega
  constructor
  · intro h
    rw [← h]
    exact ⟨h₁,h₂⟩
  · rintro ⟨hi₁,hi₂⟩
    rcases lt_trichotomy (shortScale a) i with h | h | h
    · have hp : 2^(shortScale a+1) ≤ (2 : ℕ)^i :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (h₂.trans hp) hi₁).elim
    · exact h
    · have hp : 2^(i+1) ≤ (2 : ℕ)^(shortScale a) :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (hi₂.trans hp) h₁).elim

theorem boxIndices_card (n : ℕ) :
    (boxIndices n).card = (Nat.log 2 n+1)^2 := by
  rw [boxIndices,card_product,card_range,pow_two]

def weightedBoxRow (n : ℕ) (δ : ℝ) (ij : ℕ × ℕ) (p : ProductRow) : ℂ :=
  if shortScale p.1=ij.1 then
    (markBump ((p.2 : ℝ)/(2 : ℝ)^ij.2) : ℝ)*cutoffRow n δ p
  else 0

/-- The short scale is assigned exactly and the long true-prime row is
partitioned by a fixed smooth dyadic bump. -/
theorem cutoffRow_eq_boxSum (n : ℕ) (δ : ℝ) {p : ProductRow}
    (hp : p ∈ primeProducts n) :
    cutoffRow n δ p = ∑ ij ∈ boxIndices n, weightedBoxRow n δ ij p := by
  have hp' := products_info (mem_filter.mp hp).1
  have hp₂ := (mem_filter.mp hp).2.two_le
  have hv : shortScale p.1 ∈ range (Nat.log 2 n+1) := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.sub_le _ _).trans hp'.2.2.2.2.1))
  have hP : (p.2 : ℝ) ≤ (2 : ℝ)^(Nat.log 2 n+1) := by
    exact_mod_cast hp'.2.2.2.2.2.trans (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le
  have hZ : (2 : ℝ) ≤ p.2 := by exact_mod_cast hp₂
  have hPart := markBump_partition (p.2 : ℝ) (Nat.log 2 n+1) hZ hP
  rw [boxIndices,sum_product]
  have hsingle : (∑ i ∈ range (Nat.log 2 n+1),
        ∑ j ∈ range (Nat.log 2 n+1), weightedBoxRow n δ (i,j) p) =
      ∑ j ∈ range (Nat.log 2 n+1), weightedBoxRow n δ (shortScale p.1,j) p := by
    apply sum_eq_single_of_mem (shortScale p.1) hv
    intro i _ hi
    exact sum_eq_zero fun j _ => by simp [weightedBoxRow,Ne.symm hi]
  rw [hsingle]
  simp only [weightedBoxRow,ite_true]
  rw [← sum_mul,← Complex.ofReal_sum,hPart,Complex.ofReal_one,one_mul]

/-- Smooth boxes account for every term of the actual sharply selected wide
integral, including both physical cutoff weights. -/
theorem cutoffWide_eq_boxPairs (n : ℕ) (δ : ℝ) :
    weightedWideRows n (primeProducts n) (primeProducts n) (cutoffRow n δ) (cutoffRow n δ) =
      ∑ ij ∈ boxIndices n, ∑ kl ∈ boxIndices n,
        weightedWideRows n (primeProducts n) (primeProducts n) (weightedBoxRow n δ ij)
          (weightedBoxRow n δ kl) := by
  let S := primeProducts n ×ˢ primeProducts n
  let V := boxIndices n
  let c := cutoffRow n δ
  let w := weightedBoxRow n δ
  let K (p : ProductRow × ProductRow) :=
    kernel (wide n) ((physical p.1 : ℤ)+(physical p.2 : ℤ)-n)
  have h (p : ProductRow × ProductRow) (hp : p ∈ S) :
      (if comparable n p.1.1 p.2.1 then c p.1*c p.2*K p else 0) =
        ∑ ij ∈ V, ∑ kl ∈ V, if comparable n p.1.1 p.2.1 then w ij p.1*w kl p.2*K p else 0 := by
    by_cases hc : comparable n p.1.1 p.2.1
    · simp only [hc,ite_true]
      rw [show c p.1 = ∑ ij ∈ V, w ij p.1 from cutoffRow_eq_boxSum n δ (mem_product.mp hp).1,
        show c p.2 = ∑ kl ∈ V, w kl p.2 from cutoffRow_eq_boxSum n δ (mem_product.mp hp).2,
        sum_mul_sum]
      simp_rw [Finset.sum_mul]
    · simp [hc]
  change (∑ p ∈ S, if comparable n p.1.1 p.2.1 then c p.1*c p.2*K p else 0) =
    ∑ ij ∈ V, ∑ kl ∈ V, ∑ p ∈ S,
      if comparable n p.1.1 p.2.1 then w ij p.1*w kl p.2*K p else 0
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun ij _ => ?_
  exact sum_comm

theorem markBump_principal_bound :
    ∃ C > (0 : ℝ), (∀ y, |markBump y| ≤ C) ∧
      ∀ y, |markBump y+y*deriv markBump y| ≤ C := by
  have hc : Continuous (fun x : ℝ => markBump x+x*deriv markBump x) := by
    have hd : Continuous (deriv markBump) := markBump_smooth.continuous_deriv (by norm_num)
    exact markBump_smooth.continuous.add (continuous_id.mul hd)
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 4)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x => ?_,fun x => ?_⟩
  · rw [abs_of_nonneg (markBump_bounds x).1]
    exact (markBump_bounds x).2.trans (le_max_left _ _)
  · by_cases hx : x ∈ Set.Icc (1 : ℝ) 4
    · simpa only [Real.norm_eq_abs] using (hD x hx).trans (le_max_right _ _)
    · have h : x < 1 ∨ 4 < x := by
        by_cases h' : x < 1
        · exact Or.inl h'
        · exact Or.inr (lt_of_not_ge fun h => hx ⟨le_of_not_gt h',h⟩)
      have he : markBump =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) := by
        rcases h with h | h
        · filter_upwards [gt_mem_nhds h] with y hy using markBump_support y (Or.inl hy.le)
        · filter_upwards [lt_mem_nhds h] with y hy using markBump_support y (Or.inr hy.le)
      rw [he.eq_of_nhds,he.deriv_eq,deriv_const,mul_zero,add_zero,abs_zero]
      exact zero_le_one.trans (le_max_left _ _)

end
end B22BalancedWideBoxes

end

section

open Finset MeasureTheory Set
open scoped Classical

namespace B22BalancedBoxPhysicalAtoms

noncomputable section

open B22BalancedBoxMellinBudget B22BalancedGaussLogRow B22BalancedLongBoxSpectrum
open B22BalancedLowMellin B22BalancedMellinRows B22BalancedMarked
open B22BalancedWidePhysicalCutoff B22BalancedPhysicalProjection
open B13BilateralVaughanReductionProof
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

/-- The Mellin test at an actual short-factor and true-prime atom gives
exactly the original physical endpoint cutoff and the angular phase. -/
theorem log_box_atom {δ A P n a p : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hn : 0 < n) (ha : 0 < a) (hp : 0 < p)
    (hA₀ : 1 ≤ a/A) (hA₁ : a/A ≤ 2) (hP₀ : 1 ≤ p/P) (hP₁ : p/P ≤ 4) (β : ℝ) :
    logTest (boxCutoff δ (A*P/n)) (-(A*P)*β)
        ((Real.log a-Real.log A)+(Real.log p-Real.log P)) =
      (physicalCutoff δ (a*p/n) : ℂ)*DyadicMixedB4Geometric.phase (a*p*β) := by
  let x := (a/A)*(p/P)
  have hx : 0 < x := mul_pos (div_pos ha hA) (div_pos hp hP)
  have hX : Real.exp ((Real.log a-Real.log A)+(Real.log p-Real.log P)) = x := by
    rw [← Real.log_div ha.ne' hA.ne',← Real.log_div hp.ne' hP.ne',Real.exp_add,
      Real.exp_log (div_pos ha hA),Real.exp_log (div_pos hp hP)]
  have hx₁ : 1 ≤ x := one_le_mul_of_one_le_of_one_le hA₀ hP₀
  have hx₂ : x ≤ 8 := (mul_le_mul hA₁ hP₁ (div_nonneg hp.le hP.le) (by norm_num)).trans_eq (by norm_num)
  have hBump : detBump (Real.log x)=1 := by
    apply detBump_one
    rw [abs_of_nonneg (Real.log_nonneg hx₁)]
    have hL := Real.log_le_log hx hx₂
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show (8 : ℝ) = 2^3 by norm_num,Real.log_pow] at hL
    norm_num at hL
    linarith
  unfold logTest
  rw [hX,boxCutoff,ite_eq_left hx,hBump,one_mul]
  have he : (A*P/n)*x=a*p/n := by dsimp only [x]; field_simp <;> ring
  rw [he,oscillatoryPhase,DyadicMixedB4Geometric.phase]
  have hv : -2*Real.pi*x*(-(A*P)*β) = 2*Real.pi*(a*p*β) := by
    dsimp only [x]
    field_simp <;> ring
  rw [hv]

/-- The discrete piece of the Gauss row is the exact original angular box
sum after restoring the numerator at the unreduced denominator. -/
theorem gauss_atom_physical_phase {q r g : ℕ} [NeZero r]
    (hg : 0 < g) (hq : q=g*r) (c : ℕ) (u : (ZMod r)ˣ) (hu : (u : ZMod r) = (c : ZMod r))
    (a p : ℕ) (ha : g ∣ a) (aUnit pUnit : ℕ → (ZMod r)ˣ)
    (haU : (aUnit a : ZMod r) = ((a/g : ℕ) : ZMod r))
    (hpU : (pUnit p : ZMod r) = (p : ZMod r)) (w v : ℕ → ℂ) :
    gaussAtoms aUnit pUnit w v u (a,p) =
      DyadicMixedB4Geometric.phase ((a : ℝ)*(p : ℝ)*((c : ℝ)/q))*w a*v p := by
  unfold gaussAtoms
  rw [haU,hu,hpU,physical_reduction_phase hg hq ha]
  push_cast
  have he : ((a/g : ℕ) : ZMod r)*(c : ZMod r)*(p : ZMod r) =
      ((a/g : ℕ) : ZMod r)*(p : ZMod r)*(c : ZMod r) := by ring
  rw [he]

theorem signed_row_discrete_energy_uses_original_box {r g q : ℕ} [NeZero r]
    (hg : 0 < g) (hq : q=g*r) (c : ℕ) (u : (ZMod r)ˣ) (hu : (u : ZMod r) = (c : ZMod r))
    (s S : Finset ℕ) (aUnit pUnit : ℕ → (ZMod r)ˣ) (w v : ℕ → ℂ)
    (haU : ∀ a ∈ s, g ∣ a ∧ (aUnit a : ZMod r) = ((a/g : ℕ) : ZMod r))
    (hpU : ∀ p ∈ S, (pUnit p : ZMod r) = (p : ZMod r))
    {δ A P n : ℝ} (hA : 0 < A) (hP : 0 < P) (hn : 0 < n)
    (ha : ∀ a ∈ s, 1 ≤ (a : ℝ)/A ∧ (a : ℝ)/A ≤ 2)
    (hp : ∀ p ∈ S, 1 ≤ (p : ℝ)/P ∧ (p : ℝ)/P ≤ 4) (β : ℝ) :
    (∑ z ∈ s ×ˢ S, gaussAtoms aUnit pUnit w v u z*
      logTest (boxCutoff δ (A*P/n)) (-(A*P)*β)
        ((Real.log (z.1 : ℝ)-Real.log A)+(Real.log (z.2 : ℝ)-Real.log P))) =
      ∑ z ∈ s ×ˢ S, w z.1*v z.2*(physicalCutoff δ ((z.1 : ℝ)*(z.2 : ℝ)/n) : ℂ)*
        DyadicMixedB4Geometric.phase ((z.1 : ℝ)*(z.2 : ℝ)*((c : ℝ)/q+β)) := by
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨haS,hpS⟩ := mem_product.mp hz
  have haPos : (0 : ℝ) < z.1 := by
    have h := (le_div_iff₀ hA).mp (ha z.1 haS).1
    linarith
  have hpPos : (0 : ℝ) < z.2 := by
    have h := (le_div_iff₀ hP).mp (hp z.2 hpS).1
    linarith
  rw [gauss_atom_physical_phase hg hq c u hu _ _ (haU z.1 haS).1 aUnit pUnit
    (haU z.1 haS).2 (hpU z.2 hpS) w v,
    log_box_atom hA hP hn haPos hpPos (ha z.1 haS).1 (ha z.1 haS).2 (hp z.2 hpS).1 (hp z.2 hpS).2 β]
  rw [mul_add]
  have he (x y : ℝ) : DyadicMixedB4Geometric.phase (x+y) =
      DyadicMixedB4Geometric.phase x*DyadicMixedB4Geometric.phase y := by
    unfold DyadicMixedB4Geometric.phase
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [he]
  ring

end
end B22BalancedBoxPhysicalAtoms

end

section

open Finset MeasureTheory Set
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedBoxContinuousPole

noncomputable section

open B22BalancedBoxPhysicalAtoms B22BalancedBoxMellinBudget B22BalancedLongBoxSpectrum
open B22BalancedLowMellin B22BalancedMarked B22BalancedWidePhysicalCutoff
open B13BilateralVaughanReductionProof

def longLogBump (y : ℝ) : ℝ := markBump (Real.exp y)

theorem longLogBump_smooth : ContDiff ℝ (⊤ : ℕ∞) longLogBump :=
  markBump_smooth.comp Real.contDiff_exp

theorem longLogBump_support : tsupport longLogBump ⊆ Icc 0 (Real.log 4) := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  constructor
  · by_contra! hy'
    exact hy (markBump_support _ (Or.inl (Real.exp_le_one_iff.mpr hy'.le)))
  · by_contra! hy'
    exact hy (markBump_support _ (Or.inr (by
      have h := Real.exp_le_exp.mpr hy'.le
      rwa [Real.exp_log (by norm_num)] at h)))

def continuousPhysicalAtom (δ P n a β x : ℝ) : ℂ :=
  ((physicalCutoff δ (x/n)*(a⁻¹*markBump (x/(a*P))) : ℝ) : ℂ)*
    DyadicMixedB4Geometric.phase (x*β)

private theorem integral_scaled_exp (F : ℝ → ℂ) {S : ℝ} (hS : 0 < S)
    (hF : ∀ x ≤ 0, F x = 0) :
    (∫ y, ((S*Real.exp y : ℝ) : ℂ)*F (S*Real.exp y)) = ∫ x, F x := by
  calc
    _ = (S : ℂ)*(∫ y, (Real.exp y : ℂ)*F (S*Real.exp y)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
        change ((S*Real.exp y : ℝ) : ℂ)*F (S*Real.exp y) =
          (S : ℂ)*((Real.exp y : ℂ)*F (S*Real.exp y))
        rw [Complex.ofReal_mul,mul_assoc])
    _ = (S : ℝ) • (∫ x in Ioi 0, F (S*x)) := by
      rw [← integral_comp_exp (fun x => F (S*x))]
      simp_rw [Complex.real_smul]
    _ = ∫ x in Ioi 0, F x := by simpa only [mul_zero] using integral_comp_mul_left_Ioi' F 0 hS
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (le_of_not_gt hx))

/-- After undilating the logarithmic pole, the long prime's Lebesgue main
term has precisely the short-factor Jacobian and the original angular phase. -/
theorem shifted_prime_pole_physical {δ A P n a : ℝ} (hA : 0 < A) (hP : 0 < P) (hn : 0 < n)
    (ha : 0 < a) (ha₀ : 1 ≤ a/A) (ha₁ : a/A ≤ 2) (β : ℝ) :
    (∫ y, logTest (boxCutoff δ (A*P/n)) (-(A*P)*β) y*
        longBoxPole longLogBump_support longLogBump_smooth P (y-(Real.log a-Real.log A))) =
      ∫ x, continuousPhysicalAtom δ P n a β x := by
  let S := A*P
  have hS : 0 < S := mul_pos hA hP
  rw [← integral_scaled_exp (continuousPhysicalAtom δ P n a β) hS]
  · apply integral_congr_ae
    filter_upwards with y
    let t := S*Real.exp y
    let p := t/a
    let xa := Real.log a-Real.log A
    have ht : 0 < t := mul_pos hS (Real.exp_pos _)
    have hp : 0 < p := div_pos ht ha
    have he : Real.exp (y-xa) = p/P := by
      dsimp only [xa,t,p,S]
      rw [← Real.log_div ha.ne' hA.ne',Real.exp_sub,Real.exp_log (div_pos ha hA)]
      field_simp <;> ring
    have heq : a*p=t := by dsimp only [p]; field_simp
    have hpole : longBoxPole longLogBump_support longLogBump_smooth P (y-xa) =
        (((P*Real.exp (y-xa))*markBump (Real.exp (y-xa)) : ℝ) : ℂ) := rfl
    change logTest (boxCutoff δ (A*P/n)) (-(A*P)*β) y*
        longBoxPole longLogBump_support longLogBump_smooth P (y-xa) =
          (t : ℂ)*continuousPhysicalAtom δ P n a β t
    rw [hpole,he,continuousPhysicalAtom]
    by_cases h : markBump (p/P)=0
    · have h' : t/(a*P)=p/P := by dsimp [p]; ring
      simp [h,h']
    · have hlo : 1 ≤ p/P := by
        by_contra! h'
        exact h (markBump_support _ (Or.inl h'.le))
      have hhi : p/P ≤ 4 := by
        by_contra! h'
        exact h (markBump_support _ (Or.inr h'.le))
      have hl : y = (Real.log a-Real.log A)+(Real.log p-Real.log P) := by
        have hh := congrArg Real.log he
        rw [Real.log_exp,Real.log_div hp.ne' hP.ne'] at hh
        dsimp only [xa] at hh
        linarith
      have hphase := log_box_atom (δ := δ) hA hP hn ha hp ha₀ ha₁ hlo hhi β
      rw [← hl,heq] at hphase
      rw [hphase]
      have h' : t/(a*P)=p/P := by dsimp [p]; ring
      rw [h']
      have hp' : P*(p/P)=t*a⁻¹ := by dsimp [p]; field_simp <;> ring
      rw [hp']
      push_cast
      ring
  · intro x hx
    have h0 : x/(a*P) ≤ 1 := (div_nonpos_of_nonpos_of_nonneg hx (by positivity)).trans zero_le_one
    simp [continuousPhysicalAtom,markBump_support _ (Or.inl h0)]

end
end B22BalancedBoxContinuousPole

end

section

open Finset MeasureTheory Set
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedBoxRowIdentity

noncomputable section

open B22BalancedBoxPhysicalAtoms B22BalancedBoxMellinBudget B22BalancedBoxContinuousPole
open B22BalancedGaussLogRow B22BalancedMellinRows B22BalancedMellinFactors
open B22BalancedLowMellin B22BalancedLongBoxSpectrum B22BalancedMarked
open B22BalancedPrincipalNumerators B22BalancedWidePhysicalCutoff
open B13BilateralVaughanReductionProof

private theorem integrable_schwartz_pair (f g : 𝓢(ℝ, ℂ)) : Integrable (fun x => f x*g x) := by
  exact (f.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 g)).mono'
    (f.continuous.mul g.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℝ x) (norm_nonneg _))

theorem shiftedPole_pairing_sum {ι : Type*} (s : Finset ι) (w : ι → ℂ) (x : ι → ℝ)
    (f ρ : 𝓢(ℝ, ℂ)) :
    (∫ y, f y*shiftedPole s w x ρ y) =
      ∑ i ∈ s, w i*(∫ y, f y*ρ (y-x i)) := by
  let ρ' (i : ι) : 𝓢(ℝ, ℂ) := ρ.compSubConstCLM ℂ (x i)
  have hρ' (i : ι) (y : ℝ) : ρ' i y = ρ (y-x i) := rfl
  change (∫ y, f y*(∑ i ∈ s, w i • ρ' i) y) = _
  simp only [sum_apply,smul_apply,smul_eq_mul,mul_sum]
  have hInt (i : ι) (_ : i ∈ s) : Integrable (fun y => f y * (w i * ρ' i y)) := by
    simpa only [smul_apply,smul_eq_mul] using integrable_schwartz_pair f (w i • ρ' i)
  rw [integral_finsetSum s hInt]
  refine sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [hρ']
  ring

private theorem gaussPole_pairing_exact {r : ℕ} [NeZero r] (s : Finset ℕ) (w : ℕ → ℂ)
    {δ A P n : ℝ} (hA : 0 < A) (hP : 0 < P) (hn : 0 < n) (hδ : 0 < δ)
    (ha : ∀ a ∈ s, 1 ≤ (a : ℝ)/A ∧ (a : ℝ)/A ≤ 2) (β : ℝ) :
    (∫ y, logTest (boxCutoff δ (A*P/n)) (-(A*P)*β) y*
      gaussPole (r := r) s w (fun a => Real.log (a : ℝ)-Real.log A)
        (longBoxPole longLogBump_support longLogBump_smooth P) y) =
      (gaussSum (1 : DirichletCharacter ℂ r) ZMod.stdAddChar/(r.totient : ℂ))*
        ∑ a ∈ s, w a * ∫ x, continuousPhysicalAtom δ P n (a : ℝ) β x := by
  let f := logTestSchwartz (Real.exp_pos (-5)) (Real.exp_le_exp.mpr (by norm_num : (-5 : ℝ) ≤ 5))
    (boxCutoff_support δ (A*P/n)) (boxCutoff_smooth hδ (A*P/n)) (-(A*P)*β)
  let ρ := longBoxPole longLogBump_support longLogBump_smooth P
  let x (a : ℕ) := Real.log (a : ℝ)-Real.log A
  let κ := gaussSum (1 : DirichletCharacter ℂ r) ZMod.stdAddChar/(r.totient : ℂ)
  change (∫ y, f y*(κ • shiftedPole s w x ρ) y) =
    κ*(∑ a ∈ s, w a*∫ z, continuousPhysicalAtom δ P n (a : ℝ) β z)
  simp only [smul_apply,smul_eq_mul]
  have hmul (y : ℝ) : f y * (κ * shiftedPole s w x ρ y) =
      κ * (f y * shiftedPole s w x ρ y) := by ring
  simp_rw [hmul]
  rw [integral_const_mul,shiftedPole_pairing_sum]
  congr 1
  refine sum_congr rfl fun a ha' => ?_
  have ha₀ : (0 : ℝ) < a := by
    have h := (le_div_iff₀ hA).mp (ha a ha').1
    linarith
  congr 1
  exact shifted_prime_pole_physical hA hP hn ha₀ (ha a ha').1 (ha a ha').2 β

/-- The whole signed logarithmic row equals the original finite physical box
minus its continuous principal term. This identity preserves the numerator
at the original unreduced modulus. -/
theorem gauss_logRow_eq_physical {r g q : ℕ} [NeZero r]
    (hg : 0 < g) (hq : q=g*r) (c : ℕ) (u : (ZMod r)ˣ) (hu : (u : ZMod r) = (c : ZMod r))
    (s S : Finset ℕ) (aUnit pUnit : ℕ → (ZMod r)ˣ) (w v : ℕ → ℂ)
    (haU : ∀ a ∈ s, g ∣ a ∧ (aUnit a : ZMod r) = ((a/g : ℕ) : ZMod r))
    (hpU : ∀ p ∈ S, (pUnit p : ZMod r) = (p : ZMod r))
    {δ A P n : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hP : 0 < P) (hn : 0 < n)
    (ha : ∀ a ∈ s, 1 ≤ (a : ℝ)/A ∧ (a : ℝ)/A ≤ 2)
    (hp : ∀ p ∈ S, 1 ≤ (p : ℝ)/P ∧ (p : ℝ)/P ≤ 4) (β : ℝ) :
    logRow (s ×ˢ S) (gaussAtoms aUnit pUnit w v u)
        (fun z => (Real.log (z.1 : ℝ)-Real.log A)+(Real.log (z.2 : ℝ)-Real.log P))
        (gaussPole (r := r) s w (fun a => Real.log (a : ℝ)-Real.log A)
          (longBoxPole longLogBump_support longLogBump_smooth P))
        (logTestSchwartz (Real.exp_pos (-5)) (Real.exp_le_exp.mpr (by norm_num : (-5 : ℝ) ≤ 5))
          (boxCutoff_support δ (A*P/n)) (boxCutoff_smooth hδ (A*P/n)) (-(A*P)*β)) =
      (∑ z ∈ s ×ˢ S, w z.1*v z.2*(physicalCutoff δ ((z.1 : ℝ)*(z.2 : ℝ)/n) : ℂ)*
        DyadicMixedB4Geometric.phase ((z.1 : ℝ)*(z.2 : ℝ)*((c : ℝ)/q+β))) -
      (DyadicMixedB4MoebiusGauss.moebiusComplex r/(r.totient : ℂ)) *
        ∑ a ∈ s, w a * ∫ x, continuousPhysicalAtom δ P n (a : ℝ) β x := by
  unfold logRow
  suffices h :
      (∑ z ∈ s ×ˢ S, gaussAtoms aUnit pUnit w v u z*
        logTest (boxCutoff δ (A*P/n)) (-(A*P)*β)
          ((Real.log (z.1 : ℝ)-Real.log A)+(Real.log (z.2 : ℝ)-Real.log P))) -
      (∫ y, logTest (boxCutoff δ (A*P/n)) (-(A*P)*β) y*
        gaussPole (r := r) s w (fun a => Real.log (a : ℝ)-Real.log A)
          (longBoxPole longLogBump_support longLogBump_smooth P) y) = _ from h
  rw [signed_row_discrete_energy_uses_original_box hg hq c u hu s S aUnit pUnit w v haU hpU hA hP hn ha hp β,
    gaussPole_pairing_exact s w hA hP hn hδ ha β,gaussianPrincipal_eq_moebius]

end
end B22BalancedBoxRowIdentity

end

section

open scoped Classical
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedExactBlocks B22BalancedUnmarkedPrimeCover B22BalancedUnmarkedShortMass

/-- The double-unmarked estimate has been discharged on the same short-factor
family used to state both marked deletions. -/
theorem frozen_from_marked_and_wide
    (hMarked : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k : ℕ,
      uniformBlockBound (-2) (leftMarkedBlock (shortUnmarked ε k)) ∧
      uniformBlockBound (-2) (rightMarkedBlock (shortUnmarked ε k)))
    (hWide : VanishesEven wideValue) :
(by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  obtain ⟨ε,hε,hε',hDouble⟩ := double_unmarked_global_verified
  obtain ⟨k,hLeft,hRight⟩ := hMarked ε hε hε'
  exact frozen_from_global_bounds (shortUnmarked ε k) hLeft hRight (hDouble k) hWide

end

section

open MeasureTheory
open scoped Classical SchwartzMap

namespace B22BalancedBoxAtomMass

noncomputable section

open B22BalancedGaussLogRow B22BalancedLogEnergy B22BalancedMellinFactors
open B22BalancedLongBoxSpectrum B22BalancedPrincipalNumerators
open B22BalancedBoxMellinBudget B22BalancedMarked B22BalancedBoxContinuousPole
open B13BilateralVaughanReductionProof

theorem integral_shiftedPole_norm_le {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (x : ι → ℝ) (ρ : 𝓢(ℝ, ℂ)) :
    (∫ y, ‖shiftedPole s w x ρ y‖) ≤ (∑ i ∈ s, ‖w i‖)*(∫ y, ‖ρ y‖) := by
  let ρ' (i : ι) := ρ.compSubConstCLM ℂ (x i)
  have he (y : ℝ) : shiftedPole s w x ρ y = ∑ i ∈ s, w i*ρ' i y := by
    change (∑ i ∈ s, w i • ρ' i) y = _
    simp only [SchwartzMap.sum_apply,smul_apply,smul_eq_mul]
  have hF (i : ι) : Integrable (fun y => ‖w i‖*‖ρ' i y‖) := (ρ' i).integrable.norm.const_mul _
  calc
    _ ≤ ∫ y, ∑ i ∈ s, ‖w i‖*‖ρ' i y‖ := by
      refine integral_mono (shiftedPole s w x ρ).integrable.norm
        (integrable_finsetSum s (fun i _ => hF i)) (fun y => ?_)
      rw [he]
      simpa only [norm_mul] using norm_sum_le s fun i => w i*ρ' i y
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hF i),Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      congr 1
      exact integral_sub_right_eq_self (fun y => ‖ρ y‖) (x i)

theorem norm_principalGaussFraction_le_one (r : ℕ) [NeZero r] :
    ‖gaussSum (1 : DirichletCharacter ℂ r) ZMod.stdAddChar/(r.totient : ℂ)‖ ≤ 1 := by
  rw [gaussianPrincipal_eq_moebius, norm_div, DyadicMixedB4MoebiusGauss.moebiusComplex,
    Complex.norm_intCast,Complex.norm_natCast]
  have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  apply (div_le_one hφ).mpr
  exact (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r)) :
    |(ArithmeticFunction.moebius r : ℝ)| ≤ 1).trans (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)))

theorem gaussBox_mass_le {r : ℕ} [NeZero r] {ι κ : Type*}
    (s : Finset ι) (S : Finset κ) (a : ι → (ZMod r)ˣ) (p : κ → (ZMod r)ˣ)
    (w : ι → ℂ) (v : κ → ℂ) (u : (ZMod r)ˣ)
    (x : ι → ℝ) (ρ : 𝓢(ℝ, ℂ)) :
    spectrumMass (s ×ˢ S) (gaussAtoms a p w v u) (gaussPole (r := r) s w x ρ) ≤
      (∑ i ∈ s, ‖w i‖)*((∑ j ∈ S, ‖v j‖) + ∫ y, ‖ρ y‖) := by
  have hA : (∑ z ∈ s ×ˢ S, ‖gaussAtoms a p w v u z‖) =
      (∑ i ∈ s, ‖w i‖)*(∑ j ∈ S, ‖v j‖) := by
    rw [Finset.sum_product,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gaussAtoms, norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
  let γ : ℂ := gaussSum (1 : DirichletCharacter ℂ r) ZMod.stdAddChar/(r.totient : ℂ)
  have hP : (∫ y, ‖gaussPole (r := r) s w x ρ y‖) ≤
      (∑ i ∈ s, ‖w i‖)*(∫ y, ‖ρ y‖) := by
    change (∫ y, ‖(γ • shiftedPole s w x ρ) y‖) ≤ _
    simp only [smul_apply,smul_eq_mul,norm_mul,integral_const_mul]
    have h := mul_le_of_le_one_left (integral_nonneg (μ := volume) (f := fun y : ℝ => ‖shiftedPole s w x ρ y‖)
      (fun _ => norm_nonneg _)) (norm_principalGaussFraction_le_one r)
    exact h.trans (integral_shiftedPole_norm_le s w x ρ)
  unfold spectrumMass
  rw [hA,mul_add]
  exact add_le_add_right hP _

theorem longLogBumpPrime_range {P : ℝ} (hP : 0 < P) {p : ℕ}
    (hp : p ∈ longBox longLogBump P (Real.log 4)) :
    p.Prime ∧ 1 ≤ (p : ℝ)/P ∧ (p : ℝ)/P ≤ 4 := by
  obtain ⟨_,hp,hh⟩ := Finset.mem_filter.mp hp
  have hz := longLogBump_support (subset_closure
    (show Real.log (p : ℝ)-Real.log P ∈ Function.support longLogBump from hh))
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.log_div hp'.ne' hP.ne'] at hz
  refine ⟨hp,?_,?_⟩
  · simpa only [Real.exp_zero,Real.exp_log (div_pos hp' hP)] using Real.exp_le_exp.mpr hz.1
  · simpa only [Real.exp_log (div_pos hp' hP),Real.exp_log (by norm_num : (0 : ℝ) < 4)] using
      Real.exp_le_exp.mpr hz.2

theorem longLogBumpPrime_mass {P : ℝ} (hP : 1 ≤ P) :
    (∑ p ∈ longBox longLogBump P (Real.log 4), ‖logPrimeWeight longLogBump P p‖) ≤
      4*P*Real.log (4*P) := by
  let S := longBox longLogBump P (Real.log 4)
  have hP' : 0 < P := zero_lt_one.trans_le hP
  have hS (p : ℕ) (hp : p ∈ S) := longLogBumpPrime_range hP' hp
  have hple (p : ℕ) (hp : p ∈ S) : (p : ℝ) ≤ 4*P := (div_le_iff₀ hP').mp (hS p hp).2.2
  have hCard : (S.card : ℝ) ≤ 4*P := by
    have hsub : S ⊆ Finset.Ioc 0 ⌊4*P⌋₊ := fun p hp => Finset.mem_Ioc.mpr
      ⟨(hS p hp).1.pos,(Nat.le_floor_iff (by positivity)).mpr (hple p hp)⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ioc,Nat.sub_zero] at hc
    exact (show (S.card : ℝ) ≤ (⌊4*P⌋₊ : ℕ) by exact_mod_cast hc).trans (Nat.floor_le (by positivity))
  have hW (p : ℕ) (hp : p ∈ S) : ‖logPrimeWeight longLogBump P p‖ ≤ Real.log (4*P) := by
    have hB := markBump_bounds (Real.exp (Real.log (p : ℝ)-Real.log P))
    unfold logPrimeWeight longLogBump
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg p),
      abs_of_nonneg hB.1]
    exact (mul_le_of_le_one_right (Real.log_natCast_nonneg p) hB.2).trans
      (Real.log_le_log (by exact_mod_cast (hS p hp).1.pos) (hple p hp))
  calc
    _ ≤ ∑ p ∈ S, Real.log (4*P) := Finset.sum_le_sum hW
    _ = (S.card : ℝ)*Real.log (4*P) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (Real.log_nonneg (by linarith))

theorem longLogBumpPole_mass {P : ℝ} (hP : 0 ≤ P) :
    (∫ y, ‖longBoxPole longLogBump_support longLogBump_smooth P y‖) ≤ 4*P*Real.log 4 := by
  let J := Set.Icc (0 : ℝ) (Real.log 4)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hp (y : ℝ) :
      ‖longBoxPole longLogBump_support longLogBump_smooth P y‖ = P * Real.exp y * longLogBump y := by
    change ‖((P*Real.exp y*longLogBump y : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      exact mul_nonneg (by positivity) (markBump_bounds _).1)]
  have hs (y : ℝ) (hy : y ∉ J) :
      ‖longBoxPole longLogBump_support longLogBump_smooth P y‖ = 0 := by
    rw [hp, show longLogBump y = 0 by
      by_contra hz
      exact hy (longLogBump_support (subset_closure (show y ∈ Function.support longLogBump from hz)))]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  calc
    _ ≤ ∫ y in J, 4*P := by
      refine setIntegral_mono_on
        (longBoxPole longLogBump_support longLogBump_smooth P).integrable.norm.integrableOn
        (integrableOn_const isCompact_Icc.measure_ne_top) hJ (fun y hy => ?_)
      rw [hp]
      have he : Real.exp y ≤ 4 := by
        simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_le_exp.mpr hy.2
      exact (mul_le_of_le_one_right (by positivity) (markBump_bounds _).2).trans
        ((mul_le_mul_of_nonneg_left he hP).trans_eq (by ring))
    _ = _ := by
      change (∫ y in Set.Icc (0 : ℝ) (Real.log 4), 4*P) = _
      rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
        ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
      ring

end
end B22BalancedBoxAtomMass

end

section

open Finset
open scoped Classical

namespace B22BalancedWideTailBudget

noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- A fixed two-sided Mellin cutoff with the original angular range covered.
The tail still decays by a power after allowing polynomial atom mass. -/
theorem wide_mellin_tail_power {n R C : ℝ} (hn : 1 ≤ n) (hR : 0 ≤ R) (hRn : R ≤ n)
    (hC : 0 ≤ C) :
    let T := n^(1/40 : ℝ)*(1+R)
    let D := C*n^(1/5 : ℝ)*(1+R)^200
    4*R*(2*(D*n^2)*(T^(-199 : ℝ)/199))^2 ≤ (64*C^2/199^2)*n^(-2 : ℝ) := by
  intro T D
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hR' : 0 < 1+R := by linarith
  have h₀ : T^(-199 : ℝ) = n^(-199/40 : ℝ)*((1+R)^200)⁻¹*(1+R) := by
    dsimp only [T]
    rw [Real.mul_rpow (Real.rpow_nonneg hn'.le _) hR'.le,← Real.rpow_mul hn'.le]
    have h1 : (1/40 : ℝ) * (-199) = -199/40 := by ring
    have h2 : (1+R)^(-199 : ℝ) = ((1+R)^200)⁻¹*(1+R) := by
      rw [show (-199 : ℝ) = -200+1 by norm_num,Real.rpow_add hR',Real.rpow_one,
        Real.rpow_neg hR'.le]
      norm_num
    rw [h1,h2]
    ring
  have he : D*n^2*(T^(-199 : ℝ)/199) = (C/199)*n^(-111/40 : ℝ)*(1+R) := by
    have hpow : n^(1/5 : ℝ)*n^2*n^(-199/40 : ℝ) = n^(-111/40 : ℝ) := by
      rw [← Real.rpow_natCast n 2,← Real.rpow_add hn',← Real.rpow_add hn']
      congr 1
      push_cast
      ring
    rw [h₀]
    dsimp only [D]
    have hRpow : (1+R)^200 ≠ 0 := pow_ne_zero _ hR'.ne'
    have hh : C*n^(1/5 : ℝ)*(1+R)^200*n^2*
        (n^(-199/40 : ℝ)*((1+R)^200)⁻¹*(1+R)/199) =
        (C/199)*(n^(1/5 : ℝ)*n^2*n^(-199/40 : ℝ))*(1+R) := by
      field_simp [hRpow]
    rw [hh,hpow]
  have hb : 1+R ≤ 2*n := by linarith
  have hpoint : 2*(D*n^2)*(T^(-199 : ℝ)/199) ≤ (4*C/199)*n^(-71/40 : ℝ) := by
    rw [mul_assoc 2,he]
    calc
      _ ≤ 2*((C/199)*n^(-111/40 : ℝ)*(2*n)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb (by positivity)) (by norm_num)
      _ = _ := by
        have hpow : n^(-111/40 : ℝ)*n = n^(-71/40 : ℝ) := by
          calc
            _ = n^(-111/40 : ℝ)*n^(1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
        rw [show 2*((C/199)*n^(-111/40 : ℝ)*(2*n)) =
          (4*C/199)*(n^(-111/40 : ℝ)*n) by ring,hpow]
  calc
    _ ≤ 4*n*((4*C/199)*n^(-71/40 : ℝ))^2 := mul_le_mul
      (mul_le_mul_of_nonneg_left hRn (by norm_num))
      (pow_le_pow_left₀ (by dsimp only [D,T]; positivity) hpoint 2) (sq_nonneg _) (by positivity)
    _ = (64*C^2/199^2)*n^(-51/20 : ℝ) := by
      rw [mul_pow,← Real.rpow_mul_natCast hn'.le]
      have hpow : n*n^((-71/40 : ℝ)*2) = n^(-51/20 : ℝ) := by
        calc
          _ = n^(1 : ℝ)*n^((-71/40 : ℝ)*2) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
      push_cast
      rw [show 4*n*((4*C/199)^2*n^((-71/40 : ℝ)*2)) =
          (64*C^2/199^2)*(n*n^((-71/40 : ℝ)*2)) by ring,hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Summing the reduced-numerator low-frequency budget over all original
denominators, with the angular radius proportional to (H/q). -/
theorem wide_low_denominator_sum (Q : ℕ) {H A : ℝ}
    (hH : (Q : ℝ) ≤ H) (hA : 0 ≤ A) :
    (∑ q ∈ Ioc 0 Q, ((q : ℝ)+H)*(1+A/(q : ℝ))) ≤
      2*H*((Q : ℝ)+A*∑ q ∈ Ioc 0 Q, (1 : ℝ)/(q : ℝ)) := by
  calc
    _ ≤ ∑ q ∈ Ioc 0 Q, (2*H)*(1+A/(q : ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      have h := (show (q : ℝ) ≤ Q by exact_mod_cast (mem_Ioc.mp hq).2).trans hH
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc]
      simp only [Nat.sub_zero,mul_one]
      simp only [mul_sum,mul_one_div]

end
end B22BalancedWideTailBudget

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22BalancedActualBoxBudgets

noncomputable section

open B22BalancedBoxContinuousPole B22BalancedBoxMellinBudget B22BalancedMellinTail
open B22BalancedLowMellin B22BalancedLongBoxSpectrum B22BalancedGaussLogRow
open B22BalancedWideTailBudget
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

/-- On the Mellin range used on each original arc, the logarithm in the
accepted long-prime estimate is uniformly bounded in terms of the target. -/
theorem wide_mellin_log_bound {n T r t : ℝ} (hn : 1≤n) (hr : 0<r) (hrn : r≤n)
    (ht : |t|≤2*T) (hT : T≤2*n^2) :
    Real.log (r*(2+|-2*Real.pi*t|))+6 ≤ (Real.log (2+8*Real.pi)+9)*(1+Real.log n) := by
  have hn' := zero_lt_one.trans_le hn
  have hπ := Real.pi_pos
  have hK : 1≤2+8*Real.pi := by linarith
  have hlogK := Real.log_nonneg hK
  have hL := Real.log_nonneg hn
  have ht' : |-2*Real.pi*t| ≤ 8*Real.pi*n^2 := by
    rw [abs_mul,abs_of_nonpos (by linarith : -2*Real.pi ≤ 0)]
    have h := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hT (by norm_num)))
      (by positivity : 0 ≤ 2*Real.pi)
    convert h using 1 <;> ring
  have harg : r*(2+|-2*Real.pi*t|) ≤ (2+8*Real.pi)*n^3 := by
    have hn2 : 1≤n^2 := one_le_pow₀ hn
    calc
      _ ≤ n*(2+8*Real.pi*n^2) := mul_le_mul hrn (by linarith only [ht']) (by positivity) hn'.le
      _ ≤ n*((2+8*Real.pi)*n^2) := by
        apply mul_le_mul_of_nonneg_left ?_ hn'.le
        nlinarith only [hn2]
      _ = _ := by ring
  have hlog := Real.log_le_log (mul_pos hr (by positivity)) harg
  rw [show Real.log ((2+8*Real.pi)*n^3) = Real.log (2+8*Real.pi)+Real.log (n^3) from
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  nlinarith only [hlog,hL,mul_nonneg hL hlogK]

theorem wide_mellin_height_le {n R : ℝ} (hn : 1≤n) (hRn : R≤n) :
    n^(1/40 : ℝ)*(1+R) ≤ 2*n^2 := by
  have h : n^(1/40 : ℝ) ≤ n := Real.rpow_le_self_of_one_le hn (by norm_num)
  by_cases hR : 0≤1+R
  · calc
      _ ≤ n*(2*n) := mul_le_mul h (by linarith) hR (zero_le_one.trans hn)
      _ = _ := by ring
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (zero_le_one.trans hn) _) (le_of_not_ge hR)).trans
      (by positivity)

theorem fixed_wide_long_row_bound :
    ∃ C > (0:ℝ), ∀ n : ℕ, 1≤n → ∀ (r : ℕ) [NeZero r] (P T : ℝ),
      r≤n → 1≤P → 1≤Real.log P → (r : ℝ)<P → T≤2*(n : ℝ)^2 →
      ∀ t ∈ Set.Icc (-2*T) (2*T), ∀ χ : DirichletCharacter ℂ r,
        ‖longError (longBox longLogBump P (Real.log 4)) (longBoxUnit r)
          (logPrimeWeight longLogBump P) (fun p => Real.log (p : ℝ)-Real.log P)
          (longBoxPole longLogBump_support longLogBump_smooth P) t χ‖^2 ≤
          C*P*(logScale n)^2 := by
  obtain ⟨E,hE,hLong⟩ := longBoxSpectrum_bound longLogBump_support longLogBump_smooth
  let K := Real.log (2+8*Real.pi)+9
  have hK : 0<K := by
    dsimp only [K]
    have hπ := Real.pi_pos
    have hL := Real.log_nonneg (show 1≤2+8*Real.pi by linarith)
    linarith
  refine ⟨(E*K)^2,by positivity,?_⟩
  intro n hn r hnr P T hr hP hPl hPr hT t ht χ
  have hnr' : (0:ℝ)<r := by exact_mod_cast NeZero.pos r
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hl := wide_mellin_log_bound hn' hnr' (show (r:ℝ)≤n by exact_mod_cast hr)
    (abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩) hT
  have h := hLong r P t hP (by simpa only [zero_add] using hPl) (by simpa only [Real.exp_zero,mul_one] using hPr) χ
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_mul_of_nonneg_left hl (by positivity))) _).trans_eq ?_
  change (E*Real.sqrt P*(K*logScale n))^2 = _
  rw [show E*Real.sqrt P*(K*logScale n) = (E*K)*Real.sqrt P*logScale n by ring,
    mul_pow,mul_pow,Real.sq_sqrt (zero_le_one.trans hP)]

theorem fixed_wide_derivative_budget :
    ∃ C > (0:ℝ), ∀ n R Z : ℝ, 1≤n → 0≤R → 0<Z →
      ∀ B ∈ Set.Icc (-R) R,
        fourierDerivativeBudget (logTest (boxCutoff (n^(-1/1000 : ℝ)) Z) B) 200 ≤
          C*n^(1/5 : ℝ)*(1+R)^200 := by
  obtain ⟨C,hC,hBudget⟩ := boxCutoff_Mellin_budget 200
  refine ⟨C,hC,fun n R Z hn hR hZ B hB => ?_⟩
  have hn' := zero_lt_one.trans_le hn
  have hδ : 0<n^(-1/1000 : ℝ) := by positivity
  have hδ' : n^(-1/1000 : ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1/1000 : ℝ) ≤ 0)
  have he : (n^(-1/1000 : ℝ))⁻¹^200=n^(1/5 : ℝ) := by
    rw [show (-1/1000 : ℝ) = -(1/1000) by ring,Real.rpow_neg hn'.le,inv_inv,
      ← Real.rpow_mul_natCast hn'.le]
    norm_num
  have h := hBudget (n^(-1/1000 : ℝ)) Z hδ hδ' hZ B
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity : 0≤1+|B|)
    (add_le_add_right (abs_le.mpr hB) _) _)) (by positivity))

end
end B22BalancedActualBoxBudgets

end
