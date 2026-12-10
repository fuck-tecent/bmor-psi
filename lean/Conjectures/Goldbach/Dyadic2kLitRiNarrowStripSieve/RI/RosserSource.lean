import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser

/-! The dimension-one density source specializes the Goldbach workbench's
`Conjectures.Cuts.Task24493166608cc9fd082eccfc` to the RI sieve weights. -/

namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open Finset GoldbachRoughFifth in
noncomputable def rosserBand (P : Finset ℕ) (hp : ∀ p∈P,p.Prime ∧ 2<p) : BoundingSieve where
  support := (Icc 1 (∏ p∈P,p)).filter fun n => n.Coprime (∏ p∈P,p)
  prodPrimes := ∏ p∈P,p
  prodPrimes_squarefree := by
    have h := Nat.squarefree_prod_primeFactors (∏ p∈P,p)
    rwa [Nat.primeFactors_prod (fun p h => (hp p h).1)] at h
  weights _ := 1
  weights_nonneg _ := zero_le_one
  totalMass := ((∏ p∈P,p).totient:ℝ)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p h _ := by
    rw [progressionDensity_prime h]
    have h₁ : (1:ℝ)<p := by exact_mod_cast h.one_lt
    exact one_div_pos.mpr (sub_pos.mpr h₁)
  nu_lt_one_of_prime p h hd := by
    have h₀ := prod_pos (fun q hq => (hp q hq).1.pos)
    have hm := Nat.mem_primeFactors.mpr ⟨h,hd,h₀.ne'⟩
    rw [Nat.primeFactors_prod (fun q hq => (hp q hq).1)] at hm
    have h₂ : (2:ℝ)<p := by exact_mod_cast (hp p hm).2
    rw [progressionDensity_prime h]; exact (div_lt_one (by linarith)).mpr (by linarith)
open Finset MathlibNt.SieveTheory.SwitchingPrinciple in
theorem rosser_band_local :
    ∃ K : ℝ,2≤K ∧ ∀ (P : Finset ℕ) (hp : ∀ p∈P,p.Prime ∧ 2<p),
      HasDimensionOneLocalProductBound (rosserBand P hp) K := by
  obtain ⟨J,hJ,hmain⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J,le_max_left ..,?_⟩; intro P hp a b ha hab
  have hf : (rosserBand P hp).prodPrimes.primeFactors=P := Nat.primeFactors_prod fun p h => (hp p h).1
  rw [hf]
  let B := P.filter fun (p : ℕ) => a≤(p:ℝ) ∧ (p:ℝ)<b
  have hb (p : ℕ) (h : p∈B) := hp p (mem_filter.mp h).1
  have h := hmain B hb a b ha hab (fun p h => (mem_filter.mp h).2)
  have hla : 0<Real.log a := Real.log_pos (by linarith)
  have hlb : 0≤Real.log b := Real.log_nonneg (by linarith)
  calc
    _ = ∏ p∈B,(1-1/((p:ℝ)-1))⁻¹ := by
      apply prod_congr rfl; intro p hp'; change (1-GoldbachRoughFifth.progressionDensity p)⁻¹=_
      rw [GoldbachRoughFifth.progressionDensity_prime (hb p hp').1]
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right 2 J) hla.le))
      (div_nonneg hlb hla.le))

def rosserDensityProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))

theorem rosserBand_mainSum_eq_oddTotientMass (P : Finset ℕ) (D : ℕ) (t : Bool)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    (rosserBand P hp).mainSum (rosserArithmeticWeight P D t) =
      oddTotientMass D (rosserArithmeticWeight P D t) := by
  classical
  let W := ∏ p ∈ P, p
  let f := rosserArithmeticWeight P D t
  have hprime (p : ℕ) (hp' : p ∈ P) : p.Prime ∧ Odd p :=
    ⟨(hp p hp').1, Nat.odd_iff.mpr ((hp p hp').1.eq_two_or_odd.resolve_left (by have := (hp p hp').2; omega))⟩
  have hcover (d : ℕ) (hd : f d ≠ 0) : d ∈ W.divisors ∧ d ∈ oddModuli D := by
    have hs := rosserArithmeticWeight_support P D t hprime hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs.1).1
      (prod_pos (fun p h => (hp p h).1.pos))
    exact ⟨hs.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hs.2.2.1.le⟩, hs.2.1⟩⟩
  unfold BoundingSieve.mainSum oddTotientMass
  change (∑ d ∈ W.divisors, f d * GoldbachRoughFifth.progressionDensity d) =
    ∑ d ∈ oddModuli D, f d / d.totient
  change (∑ d ∈ W.divisors, f d * (d.totient : ℝ)⁻¹) = ∑ d ∈ oddModuli D, f d / d.totient
  simp only [← div_eq_mul_inv]
  have hl : (∑ d ∈ W.divisors ∩ oddModuli D, f d / d.totient) =
      ∑ d ∈ W.divisors, f d / d.totient := by
    apply sum_subset inter_subset_left
    intro d hd hnot
    have h : f d = 0 := by
      by_contra! hf
      exact hnot (mem_inter.mpr ⟨hd, (hcover d hf).2⟩)
    simp [h]
  have hr : (∑ d ∈ W.divisors ∩ oddModuli D, f d / d.totient) =
      ∑ d ∈ oddModuli D, f d / d.totient := by
    apply sum_subset inter_subset_right
    intro d hd hnot
    have h : f d = 0 := by
      by_contra! hf
      exact hnot (mem_inter.mpr ⟨(hcover d hf).1, hd⟩)
    simp [h]
  exact hl.symm.trans hr

/-- The workbench's dimension-one lower density estimate, for the actual
    Rosser arithmetic function used by the RI factorization. -/
theorem rosser_lower_density {s ε : ℝ} (hs : 2 ≤ s) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      rosserDensityProduct P * (suzukiContinuousLowerFactor s - ε) ≤
        oddTotientMass D (rosserArithmeticWeight P D false) := by
  classical
  obtain ⟨K, hK, hlocal⟩ := rosser_band_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ := exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hlo⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLA := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s) jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) ε hε)
  filter_upwards [hLA, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hLA hD hD₂
  intro P hp hcut
  let S := rosserBand P hp
  let V := rosserDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := hcut p (hf ▸ h)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    apply prod_congr rfl
    intro p h
    change 1 - GoldbachRoughFifth.progressionDensity p = _
    rw [GoldbachRoughFifth.progressionDensity_prime (hp p h).1]
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have hlower := hlo S K hK (hlocal P hp) D hD₂ s hs (hσ _ hD) hz
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤
    MathlibNt.SieveTheory.LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) at hlower
  rw [he, ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hc] at hlower
  have hmass := rosserBand_mainSum_eq_oddTotientMass P D false hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D) = _ at hmass
  rw [hmass] at hlower
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hLA _).2.le _) hV).trans hlower

end
end Dyadic2k.RI
