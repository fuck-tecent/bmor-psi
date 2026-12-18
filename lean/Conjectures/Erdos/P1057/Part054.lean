import Conjectures.Erdos.P1057.Part053

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_selected_coarse_adjacent_raw_history
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalMarkRawExtension
      (finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedCoarseRow (B := B) C aux k L σ τ β V ρ hV ω retention) (2 * n + 1) F)
      (L 0) =
      fun s => (∏ i ∈ range (2 * n + 1), physicalSelectedCoarseScalar C aux L σ ω i) *
        globalBirthJointRawHistory (fun i g => physicalGroupBareAtomicActivity L g i)
          (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β
            (fun _ j => 1 - retention j) V (fun _ => ρ) hV B)
          (fun _ => B) (2 * n + 1) (physicalMarkRawExtension F (L (Fin.last n))) s := by
  rw [physical_selected_coarse_adjacent_composition C aux k L a σ τ hstep hcompat hlist hP hdis hk
    β V ρ hV B ω retention F]
  exact global_birth_joint_raw_history_weighted
    (fun i g => physicalGroupBareAtomicActivity L g i)
    (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β
      (fun _ j => 1 - retention j) V (fun _ => ρ) hV B)
    (fun _ => B) (physicalSelectedCoarseScalar C aux L σ ω) (2 * n + 1) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_selected_fixed_path_eq_adjacent :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedCoarseRow (B := B) C aux k L σ τ β V ρ hV ω retention)
      (2 * n + 1) physicalEmptyMemoryTerminal (physicalInitialMarkState B (L 0)) =
      (∏ i ∈ range (2 * n + 1), physicalSelectedCoarseScalar C aux L σ ω i) *
        physicalJointAdjacentRawHistory C aux k L a σ τ hcompat hlist hP hdis hk β
          (fun _ j => 1 - retention j) V (fun _ => ρ) hV B := by
  have h := congrFun (physical_selected_coarse_adjacent_raw_history C aux k L a σ τ hstep hcompat
    hlist hP hdis hk β V ρ hV B ω retention (physicalEmptyMemoryTerminal (B := B)))
    (physicalMarkRawReadout (physicalInitialMarkState B (L 0)))
  have hext := physical_mark_extension_roundtrip
    (finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedCoarseRow (B := B) C aux k L σ τ β V ρ hV ω retention)
      (2 * n + 1) physicalEmptyMemoryTerminal) (physicalInitialMarkState B (L 0))
  change physicalMarkRawExtension _ (L 0) _ = _ at hext
  rw [hext, physical_empty_memory_terminal_extension, physical_initial_mark_state_readout] at h
  exact h
end ResiduePath
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
namespace Bounty
open Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_buchstab_density_sieve_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, 0 < b →
      ∀ h : ℕ, 1 ≤ h → Even h → b*(4*(h : ℝ)+2) < 1 →
        buchstabDensity b 1 ≤
          (Mertens.primeProductLimitConstant/b)*(1+K*exp (-(h : ℝ))) := by
  obtain ⟨K,hK,hbound⟩ := exists_short_cell_rough_density_sieve_upper
  refine ⟨K,hK,?_⟩
  intro b hb h hh heven hlevel
  have hhreal : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hb1 : b < 1 := by nlinarith
  have ht := normalized_exponential_rough_cell_tendsto (S := 1) (by norm_num) hb hb1
  by_contra hn
  have hstrict : (Mertens.primeProductLimitConstant/b)*(1+K*exp (-(h : ℝ))) <
      buchstabDensity b 1 := lt_of_not_ge hn
  let ε := (buchstabDensity b 1-
    (Mertens.primeProductLimitConstant/b)*(1+K*exp (-(h : ℝ))))/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlo := ht.eventually_const_lt (show
    (Mertens.primeProductLimitConstant/b)*(1+K*exp (-(h : ℝ)))+ε <
      buchstabDensity b 1 by dsimp [ε]; linarith)
  have hhi : ∀ᶠ L : ℝ in atTop,
      normalizedRoughCellCount L 1 (exp (1*L)) (exp (b*L)) ≤
        (Mertens.primeProductLimitConstant/b)*(1+K*exp (-(h : ℝ)))+ε := by
    filter_upwards [hbound 1 b 1 (by norm_num) hb h hh heven hlevel ε hε] with L hL
    exact hL (exp (1*L)) le_rfl
  obtain ⟨L,hloL,hhiL⟩ := (hlo.and hhi).exists
  exact (not_lt_of_ge hhiL) hloL
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_shifted_prime_avoidance_product_tendsto :
    Tendsto (fun L : ℝ => Real.sqrt L * shiftedPrimeAvoidanceProduct (Real.exp (Real.sqrt L)))
      atTop (𝓝 (shiftedSieveRatioConstant*Mertens.primeProductLimitConstant)) := by
  have h := logarithmic_shifted_prime_avoidance_product_tendsto.comp
    (Real.tendsto_exp_atTop.comp Real.tendsto_sqrt_atTop)
  change Tendsto (fun L : ℝ => Real.log (Real.exp (Real.sqrt L))*shiftedPrimeAvoidanceProduct (Real.exp (Real.sqrt L))) atTop _ at h
  simpa only [Real.log_exp] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_prime_band_sqrt_rough_mass_density_upper
    (hZ : PrimitiveZeroFreeHalfPlane) {c q a v : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1)
    (ha : 0 < a) (hav : a ≤ v) (hvhalf : v < 1/2) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      candidatePrimeBandRoughMass c L q r jStar
          (Real.exp (a*L)) (Real.exp (v*L)) (Real.exp (Real.sqrt L)) ≤
        (shiftedSieveRatioConstant*Mertens.primeProductLimitConstant*Real.log (v/a)+ε)*
          candidateCoefficientWindowMass c L q r jStar / Real.sqrt L := by
  obtain ⟨K, hK, hmass⟩ := exists_candidate_prime_band_sqrt_rough_mass_estimate hZ
  obtain ⟨J, hJ⟩ := hmass c q a v r hc hr hq0 hq1 hcenter ha hav hvhalf
  refine ⟨J, ?_⟩
  intro jStar hj ε hε
  have hinv : Tendsto (fun L : ℝ => L^(-1 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)
  have hpow : Tendsto (fun L : ℝ => L^(-17 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 17)
  have hlim := ((sqrt_shifted_prime_avoidance_product_tendsto.mul
    (exponential_prime_predecessor_reciprocal_tendsto ha hav)).mul (hinv.const_add 1)).add
      (hpow.const_mul (1+16*primeEulerProductUpperConstant))
  simp only [add_zero, mul_one, mul_zero] at hlim
  have hev := hlim.eventually_lt_const (show
    shiftedSieveRatioConstant*Mertens.primeProductLimitConstant*Real.log (v/a) <
      shiftedSieveRatioConstant*Mertens.primeProductLimitConstant*Real.log (v/a)+ε by linarith)
  filter_upwards [hJ jStar hj, hev,
    eventually_rough_cell_order_error_le ha hK.le (-1) 1,
    eventually_ge_atTop (1 : ℝ)] with L hm hd heL hL
  let X := candidateCoefficientWindowMass c L q r jStar
  let V := shiftedPrimeAvoidanceProduct (Real.exp (Real.sqrt L))
  let H := ∑ p ∈ primeBand (Real.exp (a*L)) (Real.exp (v*L)), 1/((p : ℝ)-1)
  let C := 1+16*primeEulerProductUpperConstant
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hX : 0 ≤ X := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hV : 0 ≤ V := (shifted_prime_avoidance_product_pos _).le
  have hH : 0 ≤ H := by
    apply sum_nonneg
    intro p hp
    have hpprime := ((mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
    exact div_nonneg (by norm_num) (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity [primeEulerProductUpperConstant_pos]
  have he : K*Real.exp (-(roughCellSieveOrder L : ℝ)) ≤ L^(-1 : ℝ) := by
    have hp : 0 ≤ L^((-1 : ℝ)+1)*Real.exp (-(a/2)*L) := by positivity
    nlinarith only [heL, hp, hK]
  have hpow_id : L*L^(-18 : ℝ)=L^(-17 : ℝ) := by
    calc
      _ = L^(1 : ℝ)*L^(-18 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  have hpow_bound : Real.sqrt L*L^(-18 : ℝ) ≤ L^(-17 : ℝ) := by
    rw [← hpow_id]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hL)) (by positivity)
  have hmain : 0 ≤ X*V*H := mul_nonneg (mul_nonneg hX hV) hH
  have hupper : candidatePrimeBandRoughMass c L q r jStar
      (Real.exp (a*L)) (Real.exp (v*L)) (Real.exp (Real.sqrt L)) ≤
      X*V*H*(1+L^(-1 : ℝ))+X*C*L^(-18 : ℝ) := by
    have hb := (le_abs_self _).trans hm
    change _ ≤ X*V*H*K*Real.exp (-(roughCellSieveOrder L : ℝ))+
      X*(C*L^(-18 : ℝ)) at hb
    have he' := mul_le_mul_of_nonneg_left he hmain
    nlinarith only [hb, he']
  apply (le_div_iff₀ hsqrt).mpr
  calc
    _ ≤ (X*V*H*(1+L^(-1 : ℝ))+X*C*L^(-18 : ℝ))*Real.sqrt L :=
      mul_le_mul_of_nonneg_right hupper hsqrt.le
    _ = X*((Real.sqrt L*V*H)*(1+L^(-1 : ℝ))+C*(Real.sqrt L*L^(-18 : ℝ))) := by ring
    _ ≤ X*((Real.sqrt L*V*H)*(1+L^(-1 : ℝ))+C*L^(-17 : ℝ)) := by gcongr
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hd.le hX
      change X*((Real.sqrt L*V*H)*(1+L^(-1 : ℝ))+C*L^(-17 : ℝ)) ≤ _ at hh
      simpa only [mul_comm] using hh
end Bounty
end
section
open Filter Real
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_ratio_error_bound {N D q K C η ε : ℝ}
    (hK : 0 < K) (hq : K/2 ≤ q) (hD : 0 ≤ D) (hDC : D ≤ C)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hN : |N-D| ≤ η) (hQ : |q-K| ≤ η)
    (hsmall : (K+C)*η ≤ ε*(K*K/2)) : |N/q-D/K| ≤ ε := by
  have hq0 : 0 < q := (half_pos hK).trans_le hq
  rw [div_sub_div _ _ hq0.ne' hK.ne', abs_div, abs_of_pos (mul_pos hq0 hK)]
  apply (div_le_iff₀ (mul_pos hq0 hK)).mpr
  calc
    |N*K-q*D| = |K*(N-D)+D*(K-q)| := by congr 1; ring
    _ ≤ |K*(N-D)|+|D*(K-q)| := abs_add_le _ _
    _ = K*|N-D|+D*|q-K| := by
      rw [abs_mul, abs_mul, abs_of_pos hK, abs_of_nonneg hD, abs_sub_comm K q]
    _ ≤ K*η+D*η := add_le_add (mul_le_mul_of_nonneg_left hN hK.le)
      (mul_le_mul_of_nonneg_left hQ hD)
    _ ≤ (K+C)*η := by nlinarith
    _ ≤ ε*(K*K/2) := hsmall
    _ ≤ ε*(q*K) := by
      apply mul_le_mul_of_nonneg_left _ hε
      nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_sqrt_rough_test_proxy_coefficient_error
    {S a b γ₀ gap ε : ℝ} (hS : 0 ≤ S) (ha : 0 < a) (hγ₀ : 0 < γ₀)
    (hgap : 0 < gap) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ w γ : ℝ,
      a ≤ w → w ≤ b → γ₀ ≤ γ → gap ≤ w-γ →
      |sqrt L*roughTestCellProxyCoefficient γ L S (exp (w*L))-
        buchstabDensity γ w/Mertens.primeProductLimitConstant| ≤ ε := by
  let K := Mertens.primeProductLimitConstant
  have hK : 0 < K := Mertens.prime_product_limit_constant_pos
  obtain ⟨C, hC, hbound⟩ := buchstab_density_rectangle_bound
    (γ₁ := b) (w₁ := b) hγ₀ ha
  let η := min (K/2) (ε*(K*K)/(2*(K+C)))
  have hη : 0 < η := lt_min (half_pos hK) (by positivity)
  have hηK : η ≤ K/2 := min_le_left _ _
  have hηε : (K+C)*η ≤ ε*(K*K/2) := by
    have h := (le_div_iff₀ (show 0 < 2*(K+C) by positivity)).mp (min_le_right (K/2)
      (ε*(K*K)/(2*(K+C))))
    dsimp [η]
    nlinarith
  filter_upwards [eventually_normalized_rough_buchstab_error hS ha hγ₀ hgap hη,
    eventually_sqrt_normalized_rough_base_error ha hη S,
    eventually_gt_atTop (0 : ℝ)] with L hnum hden hL
  intro w γ hw hwb hγ hsep
  have hγb : γ ≤ b := by linarith
  obtain ⟨hD, hDC⟩ := hbound γ w hγ hγb hw hwb
  have hY : exp (a*L) ≤ exp (w*L) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hL.le)
  have hQ := hden (exp (w*L)) hY
  have hN := hnum w γ hw hwb hγ hsep
  have hq : K/2 ≤ normalizedRoughCellCount L S (exp (w*L)) (exp (sqrt L))/sqrt L := by
    have hh := (abs_le.mp hQ).1
    change -η ≤ normalizedRoughCellCount L S (exp (w*L)) (exp (sqrt L))/sqrt L-K at hh
    linarith
  have hr := density_ratio_error_bound hK hq hD hDC hη.le hε.le hN hQ hηε
  have hs : sqrt L ≠ 0 := (sqrt_pos.2 hL).ne'
  have hc : logarithmicCellCountScale L S (exp (w*L)) ≠ 0 :=
    (logarithmic_cell_count_scale_pos (S := S) hL (exp_pos _)).ne'
  have hid : normalizedRoughCellCount L S (exp (w*L)) (exp (γ*L)) /
      (normalizedRoughCellCount L S (exp (w*L)) (exp (sqrt L))/sqrt L) =
      sqrt L*roughTestCellProxyCoefficient γ L S (exp (w*L)) := by
    unfold normalizedRoughCellCount roughTestCellProxyCoefficient
    field_simp
  rwa [hid] at hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_coefficient_upper
    {S a b γ₀ gap ε : ℝ} (hS : 0 ≤ S) (ha : 0 < a) (hγ₀ : 0 < γ₀)
    (hgap : 0 < gap) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ w γ : ℝ,
      a ≤ w → w ≤ b → γ₀ ≤ γ → gap ≤ w-γ →
      roughTestCellProxyCoefficient γ L S (exp (w*L)) ≤
        (buchstabDensity γ w+ε)/(Mertens.primeProductLimitConstant*sqrt L) := by
  have hK := Mertens.prime_product_limit_constant_pos
  filter_upwards [eventually_sqrt_rough_test_proxy_coefficient_error
    (b := b) hS ha hγ₀ hgap (div_pos hε hK),
    eventually_gt_atTop (0 : ℝ)] with L hraw hL
  intro w γ hw hwb hγ hsep
  have hh := (abs_le.mp (hraw w γ hw hwb hγ hsep)).2
  have hs := sqrt_pos.2 hL
  apply (le_div_iff₀ (mul_pos hK hs)).mpr
  have ht : sqrt L*roughTestCellProxyCoefficient γ L S (exp (w*L)) ≤
      (buchstabDensity γ w+ε)/Mertens.primeProductLimitConstant := by
    rw [add_div]
    linarith
  have hu := (le_div_iff₀ hK).mp ht
  nlinarith
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Owner
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (steps : List (Option (J ⊕ K)))
  (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
    (g : Fin N) → Finset (P g))
end Full
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_box_Q_test (c L : ℝ) (r jStar : ℕ) (E R : ℝ) (G : ℕ → ℂ) :
    (∑ n ∈ orderedSlotProductSupport (candidateQSlotChoices c L r jStar),
      candidateBoxRangeQWeight c L r jStar E R n*G n) =
      ∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
        candidateBoxRangeAllocationMass c L r jStar x E R *
          G (orderedSlotProduct (candidateQSlotChoices c L r jStar) x) /
          (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ) := by
  classical
  unfold candidateBoxRangeQWeight
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have hm : orderedSlotProduct (candidateQSlotChoices c L r jStar) x ∈
      orderedSlotProductSupport (candidateQSlotChoices c L r jStar) := mem_image.mpr ⟨x,mem_univ _,rfl⟩
  simp [hm, div_mul_eq_mul_div]
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (steps : List (Option (J ⊕ K)))
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [Fintype G] [DecidableEq S] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ p : PhysicalPrime Ps, NeZero p.2.val] [∀ g (p : P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedGatedCleanAction
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (Vs : S → ℝ) (q : ℝ)
    (sourceGate targetGate F : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)) : ℂ :=
  ∑ a : PhysicalAuxLabels P C, (physicalAuxMass V C a : ℂ) *
    physicalSmallBigFullPhasedAction (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
      (fun d c => physicalMixedEdgeDelta C k d c a)
      (fun d c => physicalMixedEdgeD C d c a)
      (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V
      (fun c => physicalMixedBigStep C k c a) Vs q
      (physicalSmallBigEndpointPhase
        (PhysicalSmallBigFullEvent (fun g (p : P g) => p.val)
          (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
          (fun d c => physicalMixedEdgeDelta C k d c a)
          (fun d c => physicalMixedEdgeD C d c a))
        (physicalSmallBigFullTarget (fun g (p : P g) => p.val)
          (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
          (fun d c => physicalMixedEdgeDelta C k d c a)
          (fun d c => physicalMixedEdgeD C d c a))
        (fun r d x e => physicalSmallBigCleanInitialPhase (fun g (p : P g) => p.val)
          (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
          (fun d c => physicalMixedEdgeDelta C k d c a)
          (fun d c => physicalMixedEdgeD C d c a) initial
          (physicalMixedCleanPrefixPhase C ζ θ k K a) d x r e)
        (fun x => physicalMixedBigStep C k
          (productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B x).1 a)
        sourceGate targetGate) F s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_gated_clean_pairing
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (q : ℝ)
    (W : CleanFullMemoryState P J ell B → ℝ)
    (smallAux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
    (sourceGate targetGate u F : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ) :
    (∑ s, (physicalSmallBigMeasure Vs W s : ℂ) * (starRingEnd ℂ) (u s) *
      physicalMixedGatedCleanAction initial V b C ζ θ ρ k K Vs q sourceGate targetGate F s) =
      ∑ d, ∑ r, ∑ x, (W x : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r) *
        physicalMixedCleanInitialAction initial V b C ζ θ ρ k K d
          (physicalSmallBigCondition Vs q (fun s => targetGate s * F s) d) x r := by
  have hswap (T : PhysicalAuxLabels P C →
      PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
      (∑ s, (physicalSmallBigMeasure Vs W s : ℂ) * (starRingEnd ℂ) (u s) *
        ∑ a, (physicalAuxMass V C a : ℂ) * T a s) =
        ∑ a, (physicalAuxMass V C a : ℂ) *
          ∑ s, (physicalSmallBigMeasure Vs W s : ℂ) * (starRingEnd ℂ) (u s) * T a s := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro s _
    ring
  unfold physicalMixedGatedCleanAction
  rw [hswap]
  simp_rw [physical_mixed_clean_fixed_aux_pairing C k _
    (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V Vs hVs q W smallAux initial
    (physicalMixedCleanPrefixPhase C ζ θ k K _) sourceGate targetGate u F]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← physical_mixed_clean_aux_sum_eq_action]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  ring
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
  (C : G → Finset (Fin J)) (k : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMixedCoefficientEvent (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)) :=
  PhysicalSmallBigEvent (PhysicalSmallBigFullEvent (fun g (p : P g) => p.val)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
    (fun d c g => physicalMixedEdgeDelta C k d c a g)
    (fun d c g => physicalMixedEdgeD C d c a g)) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCoefficientAction
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (initial : ∀ g, Finset (P g))
    (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)) : ℂ :=
  ∑ a : PhysicalAuxLabels P C, (physicalAuxMass V C a : ℂ) *
    physicalSmallBigFullPhasedAction (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
      (fun d c g => physicalMixedEdgeDelta C k d c a g)
      (fun d c g => physicalMixedEdgeD C d c a g)
      (fun g => tiltedPhysicalBirthLaw V g (baseline g)) ρ V
      (fun c => physicalMixedBigStep C k c a) Vs q
      (fun y e => if ∀ g i, (e.2.2 g).2.2.2 i ∉ initial g then Ψ a y e else 0) f s
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_coefficient_projected_norm_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S G : Type) [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G] (Ps : S → Finset ℕ)
      [∀ p : PhysicalPrime Ps, NeZero p.2.val] (P : G → Finset ℕ)
      [∀ g (p : P g), NeZero p.val] (J B : ℕ)
      (C : G → Finset (Fin J)) (k : ℤ)
      (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ)
      (initial : ∀ g, Finset (P g)),
      (∀ s, vs ≤ Vs s) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
      ∀ (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      ∀ T : ℕ, (∀ g, ell + (C g).card ≤ T) →
      ∀ (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
          PhysicalMixedCoefficientEvent C k a s → ℂ) (H : ℝ),
      0 ≤ H → (∀ a s e, ‖Ψ a s e‖ ≤ H) →
      ∀ f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => f (s,x))) →
      let μ := fun g => tiltedPhysicalBirthLaw V g (baseline g)
      let W := productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
      cleanActiveNorm (physicalSmallBigMeasure Vs W)
        (physicalSmallBigJointAverage (physicalMixedCoefficientAction C k V baseline ρ Vs q initial Ψ
          (physicalSmallBigJointAverage f))) ≤
      H * A ^ Fintype.card S *
        Real.sqrt (unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) *
          cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_phased_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro S G _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ J B C k V baseline ρ Vs initial hVs hMass hbaseline
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi T ht Ψ H hH hΨ f hf μ W
  have hVs0 : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  have hV : ∀ g, 0 < V g := fun g => hvmin.trans_le (hVlo g)
  have hμ : ∀ g p, 0 ≤ μ g p := fun g p =>
    tiltedPhysicalBirthLaw_nonneg V g (baseline g) (hV g).le
      (fun p => (by norm_num : (0 : ℝ) ≤ 1/2).trans (hbaseline g p).1) p
  have hmass : ∀ g, ∑ p, μ g p ≤ 2 := fun g =>
    (tiltedPhysicalBirthLaw_sum_bounds V g (baseline g) (hV g) (hMass g) (hbaseline g)).2
  have hW : ∀ x, 0 ≤ W x := productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)
  let K := unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G
  have hK : 0 ≤ K := pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _
  have hcost : 0 ≤ H ^ 2 * (A ^ (2 * Fintype.card S) * K) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) hK)
  let f' := physicalSmallBigJointAverage f
  have hf' : ∀ s, ProductMemorySymmetric (fun x => f' (s,x)) :=
    physical_small_big_joint_average_memory_symmetric f hf
  let smallAux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))) :=
    fun _ j => False.elim (notMem_empty j.val j.property)
  have hlocal (a : PhysicalAuxLabels P C) := hbound S G Ps (fun g => ↥(P g))
    (fun g p => p.val) J (fun _ => J + ell)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
    (fun d c g => physicalMixedEdgeDelta C k d c a g)
    (fun d c g => physicalMixedEdgeD C d c a g) μ ρ V
    (fun c => physicalMixedBigStep C k c a) Vs hVs
    smallAux
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T
    (fun g => by simpa only [physical_full_unshared_indices_card] using ht g)
    (fun y e => if ∀ g i, (e.2.2 g).2.2.2 i ∉ initial g then Ψ a y e else 0)
    H hH (by intro y e; split_ifs; exact hΨ a y e; simpa only [norm_zero] using hH) f' hf'
  have havg : physicalSmallBigEnergy Vs W
      (physicalMixedCoefficientAction C k V baseline ρ Vs q initial Ψ f') ≤
      (H ^ 2 * (A ^ (2 * Fintype.card S) * K)) * physicalSmallBigEnergy Vs W f' := by
    apply physical_small_big_auxiliary_energy_bound Vs hVs0 W hW (physicalAuxMass V C)
      (physical_aux_mass_nonneg V C (fun g => (hV g).le))
      (physical_aux_mass_sum V C hV hMass).le _ f' _ hcost
    intro a
    convert hlocal a using 1
  have hin : physicalSmallBigEnergy Vs W f' ≤ physicalSmallBigEnergy Vs W f := by
    convert physical_small_big_joint_average_energy_le Vs hVs0 μ
      (fun g => unrestrictedResidueWeight (μ g)) hμ (fun g z => hμ g z.1) f using 1
  let out := physicalMixedCoefficientAction C k V baseline ρ Vs q initial Ψ f'
  have hout : physicalSmallBigEnergy Vs W (physicalSmallBigJointAverage out) ≤
      physicalSmallBigEnergy Vs W out := by
    convert physical_small_big_joint_average_energy_le Vs hVs0 μ
      (fun g => unrestrictedResidueWeight (μ g)) hμ (fun g z => hμ g z.1) out using 1
  have henergy : physicalSmallBigEnergy Vs W (physicalSmallBigJointAverage out) ≤
      (H ^ 2 * (A ^ (2 * Fintype.card S) * K)) * physicalSmallBigEnergy Vs W f :=
    hout.trans (havg.trans (mul_le_mul_of_nonneg_left hin hcost))
  apply physical_small_big_norm_le_of_energy Vs W (H * A ^ Fintype.card S) K
    (mul_nonneg hH (pow_nonneg (zero_le_one.trans hA) _)) hK f _
  have hp : (A ^ Fintype.card S) ^ 2 = A ^ (2 * Fintype.card S) := by
    rw [← pow_mul, Nat.mul_comm]
  simp only [mul_pow, hp, mul_assoc] at henergy ⊢
  convert henergy using 1
  congr 2
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_typeII_actual_diagonal_saving {C : ℝ} (hC : 0 ≤ C)
    (aE aN aM aH D : ℝ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (K U V : ℝ) (M H : Finset ℕ) (α a : ℕ → ℂ),
        K₀ ≤ K → 0 < U → 0 < V → 1 ≤ U*V → log (U*V) ≤ C*L →
        (∀ m ∈ M, 0 < m) → (∀ m ∈ M, (m : ℝ) ≤ 2*U) →
        (∀ h ∈ H, 0 < h) → (∀ m ∈ M, ‖α m‖ ≤ L^aM) →
        (∀ h ∈ H, ‖a h‖ ≤ L^aH*(h.divisors.card : ℝ)) →
        let E := U*L^(-K)
        let EF := Icc ⌈E/(2*L^88)⌉₊ ⌊2*E⌋₊
        let NF := Icc ⌈V/2⌉₊ ⌊3*V⌋₊
        let η := fun e n : ℕ => typeIIEMajorant (L^88) ((e : ℝ)/E) *
          typeIINMajorant ((n : ℝ)/V)
        (2*E*V*(L^aE)^2*(L^aN)^2)*typeIIDiagonalEnergy EF NF M H η α a ≤
          (U*V)^2*L^(-D) := by
  let K₀ := max 1 (2*aE+2*aN+2*aM+2*aH+17+D)
  refine ⟨K₀,lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _),?_⟩
  filter_upwards [eventually_typeII_diagonal_moment_cost hC, eventually_ge_atTop (2 : ℝ)]
    with L hcost hL
  intro K U V M H α a hK hU hV hUV hlogUV hMpos hM hH hα ha
  have hL0 : 0 < L := by linarith
  have hE : 0 < U*L^(-K) := mul_pos hU (rpow_pos_of_pos hL0 _)
  have hd := typeII_actual_smooth_diagonal M H α a hL0 hE hU hV hMpos hM hH hα ha
  have hm : 2*(⌊6*U*V⌋₊ : ℝ)*(1+log (⌊6*U*V⌋₊ : ℝ))^15 ≤ (U*V)*L^(16 : ℝ) := by
    simpa only [mul_assoc] using hcost (U*V) hUV hlogUV
  dsimp only at hd ⊢
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (sq_nonneg (L^aM)) (sq_nonneg (L^aH))))
  exact (mul_le_mul_of_nonneg_left hd' (by positivity)).trans
    (typeII_diagonal_scalar_saving hL ((le_max_right 1 _).trans hK))
end Bounty
end
section
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
section Ghost
variable (j : J) (htag : steps.get u = some (.inl j))
    (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_history_sample_label (i : CoupledGhostSampleIndex M B s sk) :
    fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inl j)) htag s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)) history (fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk i) = some ⟨i.1, (births i).1⟩ := by
  have h := full_mixed_common_tagged_history_write_here n S B A Δ D steps u (some (.inl j)) htag s
    ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩) history
    (fullMixedBirthCoordinateEquiv n S B A Δ D (some (.inl j)) s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩) i).val
  refine h.trans ?_
  exact congrArg (Option.map (fullMixedBornPrime n))
    (full_mixed_birth_coordinate_data n S B A Δ D (some (.inl j)) s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩) i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_history_sample_coverage
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) :
    ((fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inl j)) htag s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)) history i).isSome = true ∧
      fullMixedCommonIndexStage M B steps i = u.succ) ↔
      ∃ c, fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk c = i :=
  full_mixed_common_tagged_history_write_coverage n S B A Δ D steps u (some (.inl j)) htag s
    ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩) history i
end Ghost
section Edge
variable (k : K) (htag : steps.get u = some (.inr k))
    (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s) (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_history_sample_label (i : FullActiveEdgeSampleIndex n (S k) B (A k) (Δ k) (D k) s sk) :
    fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inr k)) htag s ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩)) history (fullMixedCommonEdgeSampleEmbedding n S B k steps u htag (A k) (Δ k) (D k) s sk i) = some ⟨i.1, fresh i⟩ := by
  have h := full_mixed_common_tagged_history_write_here n S B A Δ D steps u (some (.inr k)) htag s
    ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩) history
    (fullMixedBirthCoordinateEquiv n S B A Δ D (some (.inr k)) s ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩) i).val
  refine h.trans ?_
  exact congrArg (Option.map (fullMixedBornPrime n))
    (full_mixed_birth_coordinate_data n S B A Δ D (some (.inr k)) s ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩) i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_history_sample_coverage
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) :
    ((fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inr k)) htag s ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩)) history i).isSome = true ∧
      fullMixedCommonIndexStage M B steps i = u.succ) ↔
      ∃ c, fullMixedCommonEdgeSampleEmbedding n S B k steps u htag (A k) (Δ k) (D k) s sk c = i :=
  full_mixed_common_tagged_history_write_coverage n S B A Δ D steps u (some (.inr k)) htag s
    ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩) history i
end Edge
end Full
end Bounty
end
section
open Classical Finset
namespace Bounty
section Gain
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_forest_history_gain_tagged (u : Fin steps.length)
    (tag : Option (J ⊕ K)) (htag : steps.get u = tag)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val tag s e history =
      if birthForestStageCondition (fullMixedCommonIndexStage M B steps) u.succ
        (fullMixedCommonHistoryWrite n S B A Δ D steps u s
          (fullMixedTaggedOwnerEvent n S B A Δ D steps u tag htag s e) history) code then 1 else 0 := by
  subst tag
  exact full_mixed_common_forest_history_gain_owner n S B A Δ D steps code u s e history
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_none_owner_empty (u : Fin steps.length) (htag : steps.get u = none)
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) :
    fullMixedCommonIndexStage M B steps i ≠ u.succ := by
  intro hi
  obtain ⟨a, _⟩ := (full_mixed_common_index_stage_succ_iff M B steps u i).mp hi
  have hempty : ∀ a : FullMixedCommonLocalAddress M B (steps.get u), False := by
    rw [htag]
    intro a
    exact Fin.elim0 a.2
  exact hempty a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_none_selected_count (u : Fin steps.length) (htag : steps.get u = none)
    (g : Fin N) : fullMixedCommonSelectedCount M B steps code u g = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro i _ hi
  exact full_mixed_common_none_owner_empty B steps u htag i hi.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_forest_history_gain_none (u : Fin steps.length) (htag : steps.get u = none)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D none s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val none s e history = 1 := by
  rw [full_mixed_common_forest_history_gain_tagged n S B A Δ D steps code u none htag]
  apply if_pos
  intro i hi
  exact False.elim (full_mixed_common_none_owner_empty B steps u htag i hi)
end Gain
end Bounty
end
section
namespace Bounty
section Residual
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
end Residual
end Bounty
end
section
open Filter Finset Set MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_four_factor_integral_decay
    {a beta c d Bcoeff A As H Bsave B0 Cmean Cres kmean kres q t : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hd : 0 < d)
    (hBcoeff : 1 ≤ Bcoeff) (hAs0 : 0 ≤ As)
    (hAs : A + (Cmean + 2 + 2 * kmean) + 1 ≤ 2 * As)
    (hH : A + 2 + (Cres + 2 + 2 * kres) + 1 ≤ 2 * H)
    (hBsave : A + B0 + 2 + 2 * q + 2 * t + 1 ≤ 2 * Bsave) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d * L ≤ Real.log Y → Real.log Y ≤ c * L →
      Real.exp (L ^ a) / 2 ≤ P → P ≤ Real.exp (L ^ beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p : s, ‖coeff p‖ ≤ Bcoeff) →
      ∀ (Q M T : ℝ → ℂ), Continuous Q → Continuous M → Continuous T →
      (∀ u ∈ Set.Icc (-R) R, ‖Q u‖ ≤ L ^ q) →
      (∀ u ∈ Set.Icc (-R) R, ‖T u‖ ≤ L ^ t) →
      (∀ u ∈ Set.Icc (-R) R, L ^ B0 < |u| → ‖Q u‖ ≤ L ^ (-H)) →
      (∀ u ∈ Set.Icc (-R) R, |u| ≤ L ^ B0 → ‖M u‖ ≤ L ^ (-Bsave)) →
      ∀ (Km Kr : ℕ) (lom him : Fin Km → ℕ) (lor hir : Fin Kr → ℕ)
        (wm : Fin Km → ℕ → ℂ) (wr : Fin Kr → ℕ → ℂ)
        (Um : Fin Km → ℝ) (Ur : Fin Kr → ℝ),
      (Km : ℝ) ≤ L ^ kmean → (Kr : ℝ) ≤ L ^ kres →
      (∀ j, 1 ≤ Um j ∧ R ≤ Um j ∧ Real.log (Um j) ≤ c * L ∧
        Um j ≤ (lom j : ℝ) ∧ (him j : ℝ) ≤ 2 * Um j ∧
        (∑ n ∈ Finset.Icc (lom j) (him j), ‖wm j n‖ ^ 2) ≤ L ^ Cmean / Um j) →
      (∀ j, Y ^ (3 / 5 : ℝ) ≤ Ur j ∧ Ur j ≤ (lor j : ℝ) ∧
        (hir j : ℝ) ≤ 2 * Ur j ∧
        (∑ n ∈ Finset.Icc (lor j) (hir j), ‖wr j n‖ ^ 2) ≤ L ^ Cres / Ur j) →
      (∀ u, Q u * M u * T u = ∑ j : Fin Km, ∑ n ∈ Finset.Icc (lom j) (him j),
        wm j n * Complex.exp ((Real.log (n : ℝ) * u : ℝ) * Complex.I)) →
      (∀ u, M u * T u = ∑ j : Fin Kr, ∑ n ∈ Finset.Icc (lor j) (hir j),
        wr j n * Complex.exp ((Real.log (n : ℝ) * u : ℝ) * Complex.I)) →
      (∫ u in Set.Icc (-R) R, ‖primeReciprocalPolynomial s coeff u * Q u * M u * T u‖ ^ 2)
        ≤ L ^ (-A) := by
  filter_upwards [eventually_dyadic_family_mean_energy (C := Cmean) (k := kmean) hc,
    eventually_prime_exceptional_dyadic_family_energy (C := Cres) (k := kres)
      ha ha1 hbeta hc hAs0 hBcoeff hd,
    eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (2 * Bcoeff)]
    with L hmean hsparse hL hLB
  intro s hs coeff Y P R hY hloglo hloghi hPlo hPhi hR hRY hband hcoeff
    Q M T hQ hM hT hQbound hTbound hhigh hlow
    Km Kr lom him lor hir wm wr Um Ur hKm hKr hmdata hrdata hmrep hrrep
  have hL1 : 1 ≤ L := by linarith
  have hP1 : 1 ≤ P := by
    have hx : 1 ≤ L ^ a := Real.one_le_rpow hL1 ha.le
    have he : Real.exp 1 ≤ Real.exp (L ^ a) := Real.exp_le_exp.mpr hx
    have htwo : 2 ≤ Real.exp (1 : ℝ) := by
      have hh := Real.add_one_le_exp (1 : ℝ)
      norm_num at hh ⊢
      exact hh
    linarith
  have hS : Continuous (primeReciprocalPolynomial s coeff) := by
    unfold primeReciprocalPolynomial
    fun_prop
  have hSbound : ∀ u ∈ Set.Icc (-R) R,
      ‖primeReciprocalPolynomial s coeff u‖ ≤ L ^ (1 : ℝ) := by
    intro u _
    simpa only [Real.rpow_one] using
      (prime_reciprocal_polynomial_norm_le s coeff hP1
        (zero_le_one.trans hBcoeff) hband hcoeff u).trans hLB
  have hmean' := hmean Km lom him wm Um R hKm hR hmdata
  simp_rw [← hmrep] at hmean'
  have hsparse' := hsparse s hs coeff Y P R hY hloglo hloghi hPlo hPhi hR hRY
    hband hcoeff Kr lor hir wr Ur hKr hrdata
  simp_rw [← hrrep] at hsparse'
  have hE : {u ∈ Set.Icc (-R) R | L ^ (-As) < ‖primeReciprocalPolynomial s coeff u‖} =
      primeExceptionalTimes s coeff (L ^ (-As)) R := by
    ext u
    change ((-R ≤ u ∧ u ≤ R) ∧ _) ↔ (|u| ≤ R ∧ _)
    rw [abs_le]
  refine three_regime_integral_decay R (primeReciprocalPolynomial s coeff) Q M T
    hS hQ hM hT hL hAs (by simpa using hH) (by simpa using hBsave)
    hSbound hQbound hTbound ?_ hlow hmean' ?_
  · intro u hu _ hlarge
    exact hhigh u hu hlarge
  · simpa only [hE] using hsparse'
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rough_harmonic_phase_bound (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ C K N0 : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧ 1 ≤ N0 ∧
      ∀ (z : ℝ) (h : ℕ), 1 < z → 1 ≤ h → Even h →
      ∀ (Y x u : ℝ) (a b q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      a ≤ b → Y ≤ (a : ℝ)+1 → (b : ℝ) ≤ 2*Y →
      N0 ≤ Y/(z^(4*(h : ℝ)+2)*(q : ℝ)) →
      1 ≤ x → x^(τ/2) ≤ Y/(z^(4*(h : ℝ)+2)*(q : ℝ)) →
      u ≠ 0 → |u| ≤ x^2 →
      ‖∑ n ∈ (Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ)),
        harmonicMellinWeight u n*χ (n : ZMod q)‖ ≤
        3*K*(2*Real.exp (-(h : ℝ))+z^(4*(h : ℝ)+2)/Y+
          C*Real.log (2*z)*(1/|u|+(Y/(z^(4*(h : ℝ)+2)*(q : ℝ)))^(-δ))) := by
  obtain ⟨δ,C,K,N0,hδ,hC,hK,hN0,hraw⟩ := exists_rough_logarithmic_sieve_bound τ hτ
  refine ⟨δ,C,K,N0,hδ,hC,hK,hN0,?_⟩
  intro z h hz hh heven Y x u a b q hqInst χ hab hYa hbY hN hx hxN hu hux
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hqR : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlevel : 0 < z^(4*(h : ℝ)+2) := Real.rpow_pos_of_pos hz0 _
  have hNpos : 0 < Y/(z^(4*(h : ℝ)+2)*(q : ℝ)) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hN0) hN
  have hY : 0 < Y := (div_pos_iff.mp hNpos).resolve_right (by
    intro ht
    exact (not_lt_of_ge (mul_pos hlevel hqR).le) ht.2) |>.1
  have hlog : 0 ≤ Real.log (2*z) := Real.log_nonneg (by linarith)
  by_cases heq : a = b
  · subst b
    simp only [Ioc_self,filter_empty,sum_empty,norm_zero]
    positivity
  have hab' : a < b := lt_of_le_of_ne hab heq
  let g : ℕ → ℂ := fun n => if ∀ p ∈ n.primeFactors, z < (p : ℝ)
    then χ (n : ZMod q)*Complex.exp (((u*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I) else 0
  let B : ℝ := K*(2*Y*Real.exp (-(h : ℝ))+z^(4*(h : ℝ)+2))+
    Y*(C*(1/|u|+(Y/(z^(4*(h : ℝ)+2)*(q : ℝ)))^(-δ)))*(K*Real.log (2*z))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hprefix : ∀ i ∈ Icc a b, ‖∑ n ∈ Ioc a i, g n‖ ≤ B := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have hb := hraw z h hz hh heven Y x u a i q χ hi'.1 hYa
      ((Nat.cast_le.mpr hi'.2).trans hbY) hN hx hxN hu hux
    simpa only [sum_filter,g,B] using hb
  have hb := norm_harmonic_mellin_interval_sum_le (v := 0) g hY hab'
    (by simpa only [Nat.cast_add,Nat.cast_one] using hYa) hbY hB hprefix
  simp only [abs_zero,mul_zero,add_zero] at hb
  have he : (∑ n ∈ (Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ)),
      harmonicMellinWeight u n*χ (n : ZMod q)) =
      ∑ n ∈ Ioc a b, harmonicMellinWeight 0 n*g n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    simp only [g,harmonicMellinWeight,zero_mul,Complex.ofReal_zero,
      mul_zero,Complex.exp_zero]
    rw [mul_comm Complex.I]
    split_ifs <;> ring
  rw [he]
  apply hb.trans_eq
  dsimp [B]
  field_simp
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_good_original_pair_sum_eq_marked_averages
    {G : Type*} [Fintype G] [dG : DecidableEq G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (V : G → ℝ) (q : ℝ) (aux : PhysicalAuxLabels P C)
    {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    (b : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) → ℂ) :
    (∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then
        ((physicalStateMass V J ell * physicalCompletionMass V C ell /
          (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) *
        (if ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z then
          ((physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * (w : ℤ)) *
            physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * (z : ℤ)) : ℝ) : ℂ) *
          b (physicalGroupUnsharedEmbedding C L) (physicalGroupUnsharedEmbedding C R)
        else 0)
      else 0) =
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ) : ℂ) *
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ) : ℂ) *
      groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ) (fun u =>
        groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ) (fun v =>
          ∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
            if physicalRawCutGood C u v s then
              if ∀ g j, s g j ∉ physicalSharedForbidden C aux g w z
                then (physicalAuxMass V (fun g => univ \ C g) s : ℂ) * b u v else 0
            else 0)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  calc
    _ = ∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
        if physicalSharedCompatible C L R then
          ((physicalStateMass V J ell * physicalCompletionMass V C ell /
            (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) *
          ((physicalUnsharedVertex C L q (w : ℤ) : ℂ) *
            (physicalUnsharedVertex C R q (z : ℤ) : ℂ) *
            (if ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z then
              b (physicalGroupUnsharedEmbedding C L) (physicalGroupUnsharedEmbedding C R) else 0))
        else 0 := by
      apply sum_congr rfl
      intro L _
      apply sum_congr rfl
      intro R _
      by_cases hLR : physicalSharedCompatible C L R
      · simp only [if_pos hLR]
        by_cases ha : ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z
        · simp only [if_pos ha]
          rw [physical_shared_vertex_pair_of_draw_avoids C L R aux hLR hprime hdis q hw hz ha,
            Complex.ofReal_mul]
        · simp only [if_neg ha, mul_zero]
      · simp only [if_neg hLR]
    _ = _ := by
      have he := physical_stripped_pair_sum_eq_marked_averages P C V q (w : ℤ) (z : ℤ)
        (fun u v s => if ∀ g j, s g j ∉ physicalSharedForbidden C aux g w z then b u v else 0)
      refine he.trans ?_
      apply congrArg (fun x : ℂ =>
        (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ) : ℂ) *
        (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ) : ℂ) * x)
      apply congrArg (groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ))
      funext u
      apply congrArg (groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ))
      funext v
      apply sum_congr rfl
      intro s _
      by_cases hc : physicalRawCutGood C u v s
      · simp only [if_pos hc, mul_ite, mul_zero]
      · simp only [if_neg hc]
end Bounty
end
section
open Finset Classical MeasureTheory
namespace Bounty
section Fourier
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) s → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (encode : ((g : Fin N) × P g) → ℤ)
  (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
end Fourier
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_pair_sum_norm_le_from_bound {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (F : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ)
    (B : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℝ)
    (hB : ∀ L R, physicalSharedCompatible C L R → ‖F L R‖ ≤ B L R) :
    ‖∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then
        ((physicalStateMass V J ell * physicalCompletionMass V C ell /
          (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) * F L R else 0‖ ≤
    ‖∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then
        ((physicalStateMass V J ell * physicalCompletionMass V C ell /
          (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) * (B L R : ℂ) else 0‖ := by
  rw [physical_compatible_pair_sum_eq_cut_sum, physical_compatible_pair_sum_eq_cut_sum]
  apply finite_weighted_norm_le_majorant_norm
  · intro d
    exact div_nonneg
      (mul_nonneg (physical_state_mass_pos V hV J ell).le (physical_completion_mass_pos V C ell hV).le)
      (Nat.cast_nonneg _)
  · intro d
    apply hB
    rw [physical_cut_shared_compatible_iff, physical_cut_glue_shared, physical_cut_glue_shared]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalUnsharedAuxAvoids {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (u : GroupMarkedLists P (fun g => ell + (C g).card)) : Prop :=
  ∀ g (j : C g) s, aux g j ≠ u g s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_avoids_iff_of_good_shared {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (L : PhysicalMarkLists P J ell) (w z : ℕ)
    (hgood : ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) :
    physicalAuxAvoids C aux L ↔
      physicalUnsharedAuxAvoids C aux (physicalGroupUnsharedEmbedding C L) := by
  rw [physical_aux_avoids_shared_unshared_iff]
  have hs : ∀ g (j : C g) (s : ↥(univ \ C g)), aux g j ≠ L g (Sum.inl s.val) := by
    intro g j s he
    apply hgood g s
    exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨j, he⟩⟩
  exact and_iff_right hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_list_admissible_iff_of_good_shared {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (L R : PhysicalMarkLists P J ell) (w z : ℕ)
    (hLR : physicalSharedCompatible C L R)
    (hgood : ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) :
    physicalListAdmissible C aux L R ↔
      physicalUnsharedAuxAvoids C aux (physicalGroupUnsharedEmbedding C L) ∧
        physicalUnsharedAuxAvoids C aux (physicalGroupUnsharedEmbedding C R) := by
  have hgR : ∀ g j, physicalSharedAux C R g j ∉ physicalSharedForbidden C aux g w z := by
    rw [← physical_shared_aux_eq_of_compatible C hLR]
    exact hgood
  rw [physicalListAdmissible, and_iff_right hLR,
    physical_aux_avoids_iff_of_good_shared C aux L w z hgood,
    physical_aux_avoids_iff_of_good_shared C aux R w z hgR]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_scaled_root_sum_full_pair
    {G : Type*} [Fintype G] [dG : DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (C : G → Finset (Fin J)) (q a b : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (positions : Finset ℤ) (w : ℤ)
    (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ)
    (hf : ∀ (L : PhysicalMarkLists P J ell) w,
      f ((physicalSharedFactor C L : ℤ) * w) = f w)
    (hg : ∀ (L : PhysicalMarkLists P J ell) w,
      g ((physicalSharedFactor C L : ℤ) * w) = g w) :
    (physicalStateMass V J ell : ℂ) *
      (∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
        if (physicalSharedFactor C L : ℤ) * w ∈ positions ∧
            (physicalSharedFactor C L : ℤ) *
              (w + k * (physicalFreeFactor C aux : ℕ)) ∈ positions then
          physicalRootPositionTerm V C q (-(a+b)) k K aux
            (fun n => physicalPhase (-a) n.natAbs * f n)
            (fun n => physicalPhase b n.natAbs * g n) Ψ Z L R
            ((physicalSharedFactor C L : ℤ) * w)
        else 0) =
    (physicalAuxMass V C aux : ℂ) *
      (Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
        (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ))) *
      physicalFullPairCorrelation P C V q w.natAbs
        (w + k * (physicalFreeFactor C aux : ℕ)).natAbs (fun L R =>
          if (physicalSharedFactor C L : ℤ) * w ∈ positions ∧
              (physicalSharedFactor C L : ℤ) *
                (w + k * (physicalFreeFactor C aux : ℕ)) ∈ positions then
            physicalPhasedPairCoefficient C K aux a b w.natAbs
              (w + k * (physicalFreeFactor C aux : ℕ)).natAbs L R
          else 0) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold physicalFullPairCorrelation
  simp only [mul_sum]
  apply sum_congr rfl
  intro L _
  apply sum_congr rfl
  intro R _
  by_cases hguard : (physicalSharedFactor C L : ℤ) * w ∈ positions ∧
      (physicalSharedFactor C L : ℤ) *
        (w + k * (physicalFreeFactor C aux : ℕ)) ∈ positions
  · rw [if_pos hguard, physical_phased_root_term_scaled hprime V C q a b k K aux f g Ψ Z
      L R w (hf L w) (hg L _)]
    by_cases hshared : physicalSharedCompatible C L R
    · rw [if_pos hshared, if_pos hguard]
      push_cast
      ring
    · have hc : physicalPhasedPairCoefficient C K aux a b w.natAbs
          (w + k * (physicalFreeFactor C aux : ℕ)).natAbs L R = 0 := by
        apply if_neg
        exact fun h => hshared h.1
      rw [if_neg hshared, hc]
      simp only [mul_zero]
  · rw [if_neg hguard]
    by_cases hshared : physicalSharedCompatible C L R
    · rw [if_pos hshared, if_neg hguard]
      simp only [mul_zero]
    · rw [if_neg hshared]
      simp only [mul_zero]
end Bounty
end
section
open Finset Real
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_pattern_bound_power {G : Type*} [DecidableEq G]
    {J ell : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G)
    {L q x ξ : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ L^q) (hξ : L^(-x) ≤ ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) :
    repeatedBigPrimePatternBound probes r t Q ξ i ≤ L^(4*q+2*x) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hξ0 : 0 < ξ := (rpow_pos_of_pos hL0 (-x)).trans_le hξ
  have hQQ : ((Q*Q : ℕ) : ℝ) ≤ L^(2*q) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ L^q*L^q := mul_self_le_mul_self (Nat.cast_nonneg _) hQ
      _ = _ := by rw [← rpow_add hL0]; congr 1; ring
  have hf : ((Q*Q : ℕ) : ℝ)/ξ ≤ L^(2*q+x) := by
    apply (div_le_iff₀ hξ0).mpr
    calc
      _ ≤ L^(2*q) := hQQ
      _ = L^(2*q+x)*L^(-x) := by rw [← rpow_add hL0]; congr 1; ring
      _ ≤ L^(2*q+x)*ξ := mul_le_mul_of_nonneg_left hξ (rpow_nonneg hL0.le _)
  cases i with
  | inl u => exact one_le_rpow hL (by positivity)
  | inr ab =>
      change (((Q*Q : ℕ) : ℝ)/ξ)^2 ≤ _
      calc
        _ ≤ (L^(2*q+x))^2 := by
          simpa only [pow_two] using mul_self_le_mul_self
            (div_nonneg (Nat.cast_nonneg _) hξ0.le) hf
        _ = _ := by rw [pow_two, ← rpow_add hL0]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_pattern_card_power {G : Type*} [Fintype G] [DecidableEq G]
    {J ell : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    {L A : ℝ} (hL : 2 ≤ L) (hA : 0 ≤ A)
    (hslots : ((J*Fintype.card G : ℕ) : ℝ) ≤ A*log L) :
    (Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) : ℝ) ≤
      L^(A*log 2+1) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hc : Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) ≤
      1+2^(J*Fintype.card G) := by
    simpa only [RepeatedBigPrimePatternIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] using
      Nat.add_le_add_left (repeated_big_prime_pattern_pair_card_le_groups (ell := ell)
        probes r t hrt (fun _ => card_le_univ _)) 1
  have hp : (2 : ℝ)^(J*Fintype.card G) ≤ L^(A*log 2) := by
    calc
      _ = exp (log 2*((J*Fintype.card G : ℕ) : ℝ)) := by
        rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ exp (log 2*(A*log L)) := exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hslots (log_nonneg (by norm_num)))
      _ = _ := by rw [rpow_def_of_pos hL0]; congr 1; ring
  have hone : 1 ≤ L^(A*log 2) := one_le_rpow hL1 (mul_nonneg hA (log_nonneg (by norm_num)))
  calc
    _ ≤ (1 : ℝ)+2^(J*Fintype.card G) := by exact_mod_cast hc
    _ ≤ 1+L^(A*log 2) := add_le_add le_rfl hp
    _ ≤ L^(A*log 2)+L^(A*log 2) := add_le_add hone le_rfl
    _ = 2*L^(A*log 2) := by ring
    _ ≤ L*L^(A*log 2) := mul_le_mul_of_nonneg_right hL (rpow_nonneg hL0.le _)
    _ = L^(A*log 2+1) := by
      nth_rw 1 [← rpow_one L]
      rw [← rpow_add hL0]
      congr 1
      ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_cell_average
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (S : Finset G) (hA : ∀ i ∈ A, i.1 ∈ S) (hB : ∀ i ∈ B, i.1 ∈ S)
    (q : ℝ) (w z : ℤ) (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    let PA := fun i : A => P i.val.1
    let PB := fun i : B => P i.val.1
    let VA := fun i : A => V i.val.1
    let VB := fun i : B => V i.val.1
    let a := fun d => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := PA) VA))
      (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) d : ℝ) : ℂ)
    let b := fun e => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := PB) VB))
      (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) e : ℝ) : ℂ)
    let marks := fun g => ell + (repeatedBigAuxCut A B g).card
    let W := fun n => markedDivisorWeight univ P q V marks n
    let split := repeatedBigAuxSplitEquiv P A B hU hAB aux
    ((W w*W z : ℝ) : ℂ) * groupMarkedAverage P marks w (fun u =>
      groupMarkedAverage P marks z (fun v =>
        physicalUnsharedPrimeCoefficient P V A B hU hAB Q h keptA keptB u v aux)) =
      ∑ d ∈ keptA, ∑ χ : BoundedPrimitiveCharacter Q,
        ∑ e ∈ keptB, ∑ ψ : BoundedPrimitiveCharacter Q,
          ((a d*b e) *
            ((starRingEnd ℂ) (primeProductCellCharacter PA h d χ split.1) *
              (starRingEnd ℂ) (primeProductCellCharacter PB h e ψ split.2))) *
            (((W w : ℂ) * groupMarkedAverage (fun g : S => P g.val)
                (fun g : S => marks g.val) w
                (fun u => primeProductCellCharacter PB h e ψ
                  (physicalSelectedPrimeRestriction A B B subset_union_right S hB u))) *
              ((W z : ℂ) * groupMarkedAverage (fun g : S => P g.val)
                (fun g : S => marks g.val) z
                (fun v => primeProductCellCharacter PA h d χ
                  (physicalSelectedPrimeRestriction A B A subset_union_left S hA v)))) := by
  dsimp only
  simp_rw [physical_prime_cell_expansion P V A B hU hAB Q h keptA keptB S hA hB]
  simp_rw [group_marked_average_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro χ _
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro ψ _
  have he := weighted_marked_pair_finite_expansion P q V
    (fun g => ell + (repeatedBigAuxCut A B g).card) w z S (univ : Finset Unit)
    (fun _ =>
      (((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.val.1)
          (fun i => V i.val.1)))
        (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) d : ℝ) : ℂ) *
       ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.val.1)
          (fun i => V i.val.1)))
        (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) e : ℝ) : ℂ)) *
      ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ
          (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
          (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)))
    (fun _ u => primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
      (physicalSelectedPrimeRestriction A B B subset_union_right S hB u))
    (fun _ v => primeProductCellCharacter (fun i : A => P i.val.1) h d χ
      (physicalSelectedPrimeRestriction A B A subset_union_left S hA v))
  dsimp only at he
  simpa only [univ_unique, sum_singleton] using he
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_subset_atom_inputs {c : ℝ} (hc : 0 < c) (J : ℕ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1/(p : ℝ)
      (∀ g, 0 < V g) ∧ ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r : Finset S)
        (A : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → ∀ n : ℕ,
          (∑ a ∈ univ.filter (fun a : (∀ i : A, P i.val.1) => (∏ i, (a i).val) = n),
            finiteProductWeight (fun i : A => physicalLabelLaw V i.val.1) a) ≤ L^κ/(n : ℝ) := by
  obtain ⟨v, W, hv, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  let D : ℝ := 2/(5*Real.log 2)
  let κ := D*Real.log (primeFiberFactorBound v J)
  refine ⟨κ, mul_nonneg (by dsimp [D]; positivity)
    (Real.log_nonneg (one_le_primeFiberFactorBound v J)), ?_⟩
  filter_upwards [hpool] with L hp
  intro S hS P V
  have hV (g : S) : v ≤ V g := (hp.2.2.2.2.2 g.val (hS g.property)).1
  refine ⟨fun g => hv.trans_le (hV g), ?_⟩
  intro ell probes r A hA n
  have hprime : ∀ g p, p ∈ P g → p.Prime :=
    fun g p hpg => ((hp.2.2.2.2.2 g.val (hS g.property)).2.2 p hpg).1
  have hdisj : Pairwise (fun g h : S => Disjoint (P g) (P h)) := by
    intro g h hgh
    exact hp.2.2.2.2.1 (fun he => hgh (Subtype.ext he))
  have hcard : (Fintype.card S : ℝ) ≤ D*Real.log L := by
    simpa only [Fintype.card_coe] using
      (Nat.cast_le.mpr (card_le_card hS) : (S.card : ℝ) ≤ (candidatePIndices c L).card).trans hp.2.2.2.1
  exact prime_subset_physical_atom_rpow P V hprime hdisj r
    (repeatedBigPrimeProbeSlots probes) J hv (zero_lt_one.trans_le hp.1) hV
    (fun g => by simpa only [repeatedBigPrimeProbeSlots, card_map, Fintype.card_fin] using card_le_univ (probes g))
    hcard A hA n
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section FullRecord
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (k : Fin n → ℤ) (β : (g : Fin N) → ↥(P g) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedFineFullRow (i : ℕ)
    (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ) :=
  physicalFullObservedRow C k ω β retention ρ V (cut i) (cut (i + 1)) (physicalSelectedFineTag n i)
    (fun o t => if physicalSelectedFineEncodedTest C aux L σ τ cut i o t then F t else 0)
end FullRecord
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_inverse_permutations_injective {G : Type*} {J ell : ℕ} :
    Function.Injective (physicalInversePermutations (G := G) (J := J) (ell := ell)) := by
  intro σ τ h
  funext g
  have hg := congrFun h g
  exact congrArg Equiv.symm hg
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J))
  {aux aux' : ∀ j, PhysicalAuxLabels P (C j)}
  {L L' : Fin (n + 1) → PhysicalMarkLists P J ell}
  {σ τ σ' τ' : Fin n → PhysicalPermutations (Fin N) J ell}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_data_unique_of_joint_tests
    (h : ∀ i < 4 * n + 1, ∃ (o : PhysicalMarkObservation P ell C)
      (t : PhysicalBoundedMarkState P J ell B),
      physicalSelectedFineTest C aux L σ τ i o t ∧
      physicalSelectedFineTest C aux' L' σ' τ' i o t) :
    aux = aux' ∧ L = L' ∧ σ = σ' ∧ τ = τ' := by
  have hL : L = L' := by
    funext j
    have hj := j.isLt
    have hi : 4 * j.val < 4 * n + 1 := by omega
    obtain ⟨o, t, ha, hb⟩ := h _ hi
    have ha := (physical_selected_fine_test_visit C aux L σ τ j _ _).mp ha
    have hb := (physical_selected_fine_test_visit C aux' L' σ' τ' j _ _).mp hb
    exact ha.2.symm.trans hb.2
  have hσ : σ = σ' := by
    funext j
    have hj := j.isLt
    have hi : 4 * j.val + 1 < 4 * n + 1 := by omega
    obtain ⟨o, t, ha, hb⟩ := h _ hi
    have ha := (physical_selected_fine_test_source_permutation C aux L σ τ j _ _).mp ha
    have hb := (physical_selected_fine_test_source_permutation C aux' L' σ' τ' j _ _).mp hb
    exact Sum.inl.inj (ha.symm.trans hb)
  have hτ : τ = τ' := by
    funext j
    have hj := j.isLt
    have hi : 4 * j.val + 3 < 4 * n + 1 := by omega
    obtain ⟨o, t, ha, hb⟩ := h _ hi
    have ha := (physical_selected_fine_test_target_permutation C aux L σ τ j _ _).mp ha
    have hb := (physical_selected_fine_test_target_permutation C aux' L' σ' τ' j _ _).mp hb
    exact physical_inverse_permutations_injective (Sum.inl.inj (ha.symm.trans hb))
  have haux : aux = aux' := by
    funext j
    have hj := j.isLt
    have hi : 4 * j.val + 2 < 4 * n + 1 := by omega
    obtain ⟨o, t, ha, hb⟩ := h _ hi
    have ha := (physical_selected_fine_test_edge C aux L σ τ j _ _).mp ha
    have hb := (physical_selected_fine_test_edge C aux' L' σ' τ' j _ _).mp hb
    exact eq_of_heq ((Sigma.mk.inj_iff.mp (Option.some.inj (Sum.inr.inj (ha.1.symm.trans hb.1)))).2)
  exact ⟨haux, hL, hσ, hτ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_data_unique
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B)
    (h : ∀ i < 4 * n + 1, physicalSelectedFineTest C aux L σ τ i (o i) (t i))
    (h' : ∀ i < 4 * n + 1, physicalSelectedFineTest C aux' L' σ' τ' i (o i) (t i)) :
    aux = aux' ∧ L = L' ∧ σ = σ' ∧ τ = τ' :=
  physical_selected_fine_data_unique_of_joint_tests C
    (fun i hi => ⟨o i, t i, h i hi, h' i hi⟩)
end Fine
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
end ResiduePath
end Bounty
end
section
open Filter Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_density_le_numeric_error (s m J ell Q : ℕ)
    (xi T P v : ℝ) (hT : 0 ≤ T) (hP : 0 < P) (hv : 0 < v) :
    (((2 * s * (ell + m) : ℕ) : ℝ) * T / P) ≤
      repeatedBigNumericError s m J ell Q xi T P v := by
  have hd : 0 ≤ (((2 * s * (ell + m) : ℕ) : ℝ) * T / P) := by positivity
  have hc : 0 ≤ (s : ℝ) * ((m : ℝ) * (2 * ((J + ell : ℕ) : ℝ))) / (v * P) := by
    positivity
  have hk : 0 ≤ (2 : ℝ) ^ (m * s) * (((Q * Q : ℕ) : ℝ) / xi) ^ 2 := by positivity
  unfold repeatedBigNumericError
  nlinarith
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_pair_sieve_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (c q θ : ℝ), 0 < c → 0 ≤ q → q ≤ 1 → 0 < θ →
      ∀ (r J : ℕ), θ < 2*c/(2 : ℝ)^J → (12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J ≤ 1/25 →
      ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ), J ≤ jStar →
      ∀ (a b s t : ℕ) (W : ℝ) (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        a ≤ b → s ≤ t → 0 ≤ W → W ≤ Real.exp (θ*L) →
        (∀ v ∈ S, v.1*v.2 = 2*u v+1) →
        (∀ v ∈ S, v.1 ∈ Ioc a b ∧ v.2 ∈ Ioc s t) →
        (∀ v ∈ S, ∀ p ∈ primeBand 0 W, ¬p ∣ v.1*v.2) →
        (∑ v ∈ S, candidateCoefficient c L q r jStar (u v)) ≤
          (K * (((b : ℝ)-a)*((t : ℝ)-s)) *
              (∏ p ∈ primeBand 0 W, (1-1/(p : ℝ)))^2 *
              (∏ p ∈ primeBand 0 (Real.exp (θ*L)), (1-1/(p : ℝ))) *
              candidateOneMarkedHarmonicMass c L q +
            ((Real.exp (θ*L))^(10 : ℝ))^3 * (Real.exp ((1/20 : ℝ)*L))^2 +
            (((b : ℝ)-a)+((t : ℝ)-s))*((Real.exp (θ*L))^(10 : ℝ))^2 *
              Real.exp ((1/20 : ℝ)*L)) * candidateMicroQHarmonicMass c L r jStar J := by
  classical
  obtain ⟨K, hK, hsieve⟩ := exists_candidate_odd_shifted_divisor_pair_bound
  refine ⟨K, hK, ?_⟩
  intro c q θ hc hq0 hq1 hθ r J hcut hsize
  filter_upwards [hsieve c q hc hq0 hq1,
    eventually_candidate_coefficient_le_micro_assignment hc hq0 r J hcut,
    eventually_candidate_micro_assignment_size hc r J hsize,
    eventually_candidate_micro_assignment_total_weight hc r J hsize,
    eventually_candidate_micro_assignment_normalization hc,
    eventually_candidate_micro_assignment_primeFactors_range hc (show (6/5 : ℝ)*c ≤ 2*c by linarith),
    eventually_candidate_P_pool_prime_range hc hθ,
    eventually_ge_atTop (2 : ℝ)] with L hsi hmajor hds hmass hnorm hsupp hpool hL
  intro jStar hj a b s t W S u hab hst hW hWz hv hrect hrough
  let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
  let z := Real.exp (θ*L)
  let M := Real.exp ((1/20 : ℝ)*L)
  let N := candidateMicroAssignmentNormalization c L r J
  let A := K * (((b : ℝ)-a)*((t : ℝ)-s)) *
    (∏ p ∈ primeBand 0 W, (1-1/(p : ℝ)))^2 *
    (∏ p ∈ primeBand 0 z, (1-1/(p : ℝ))) * candidateOneMarkedHarmonicMass c L q
  let B := (z^(10 : ℝ))^3
  let C := (((b : ℝ)-a)+((t : ℝ)-s))*(z^(10 : ℝ))^2
  have hN : 0 < N := (hnorm r jStar J).1
  have hz : 1 < z := Real.one_lt_exp_iff.mpr (mul_pos hθ (by linarith))
  have hL1 : 1 ≤ L := by linarith
  have hL20 : L ≤ L^20 := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 20 by omega)
  have hL220 : L^2 ≤ L^20 := pow_le_pow_right₀ hL1 (by omega)
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨g, _, hpg⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hpg).2
  have hP2 : 2 ∉ P := by
    intro hp
    have h := (hpool 2 hp).1
    norm_num at h
    linarith
  have hPz : P ⊆ primeBand 0 z := by
    intro p hp
    exact (mem_primeBand_iff le_rfl (Real.exp_pos _).le p).mpr
      ⟨hprime p hp, Nat.cast_pos.mpr (hprime p hp).pos, (hpool p hp).2⟩
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by
    have hx : 0 ≤ (b : ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
    have hy : 0 ≤ (t : ℝ)-s := sub_nonneg.mpr (Nat.cast_le.mpr hst)
    dsimp [C]
    positivity
  have hpoint (x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i) :
      (∑ v ∈ S, primeAssignmentTerm P q z N (u v)
        (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x)) ≤
      (1/N) * (A / (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ) +
        B*(orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ)+C) := by
    let D := orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x
    have hD : D ≠ 0 := candidate_micro_assignment_product_ne_zero c L r jStar J x
    have hDL : (D : ℝ) ≤ Real.exp L := (hds jStar x).trans (Real.exp_le_exp.mpr (by linarith))
    have hmin : ∀ p ∈ D.primeFactors, L^2 ≤ (p : ℝ) := fun p hp =>
      hL220.trans (hsupp r jStar J x p hp).1.le
    have hPm : ∀ p ∈ P \ D.primeFactors, ¬p ∣ D := by
      intro p hp hpd
      exact (mem_sdiff.mp hp).2 ((hprime p (mem_sdiff.mp hp).1).mem_primeFactors hpd hD)
    have he := @hsi a b s t D ⟨hD⟩ W z (P \ D.primeFactors) hDL hmin hab hst hW hWz hz
      (sdiff_subset) (fun p hp => hPz (mem_sdiff.mp hp).1) hPm
      (fun hp => hP2 (mem_sdiff.mp hp).1)
    have ht := sum_prime_assignment_le_odd_pair_sum P hprime hP2 hq0 hN.le (show 0 ≤ z from (Real.exp_pos (θ*L)).le)
      a b s t D S u hv hrect hrough
    refine ht.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
    dsimp [A, B, C, D]
    ring
  have hsum : (∑ v ∈ S, candidateCoefficient c L q r jStar (u v)) ≤
      ∑ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
        ∑ v ∈ S, primeAssignmentTerm P q z N (u v)
          (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x) := by
    calc
      _ ≤ ∑ v ∈ S, candidateMicroAssignmentMajorant c L q r jStar J z (u v) :=
        sum_le_sum (fun v _ => hmajor jStar hj (u v))
      _ = _ := by unfold candidateMicroAssignmentMajorant; rw [sum_comm]
  refine hsum.trans ((sum_le_sum (fun x _ => hpoint x)).trans ?_)
  exact candidate_assignment_error_sum c L r jStar J hB hC (Real.exp_pos _).le hN.le
    (hds jStar) (hnorm r jStar J).2 (hmass jStar)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
variable (tags : ℕ → Option (I ⊕ K)) (cut : ℕ → Fin N → Finset (Fin J)) (steps : ℕ)
  (initialTrace : FullMixedLedgerState (fun g (p : {p // p ∈ P g}) => Subtype.val p) (M := fun _ => J + ell) B →
    List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
  (Φ : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C) →
    FullMixedLedgerState (fun g (p : {p // p ∈ P g}) => Subtype.val p) (M := fun _ => J + ell) B → ℂ)
  (f : PhysicalFullBoundedState P J ell B → ℂ)
end Physical
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (tags : ℕ → Option (I ⊕ K)) (cut : ℕ → Fin N → Finset (Fin J)) (steps : ℕ)
  (initialTrace : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B →
    List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
  (Φ : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C) →
    FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ)
  (f : PhysicalFullBoundedState P J ell B → ℂ)
end Physical
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_initial_pattern_error_le {G : Type*}
    [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell m : ℕ}
    (V : G → ℝ) (probes : G → Finset (Fin J)) (r t : Finset G)
    (hrt : Disjoint r t) (hp : ∀ g, (probes g).card ≤ m)
    (F : ∀ g, Finset (P g)) (hF : ∀ g, (F g).card ≤ J + ell)
    (Q : ℕ) (xi : ℝ) {v Pmin : ℝ}
    (hv : 0 < v) (hV : ∀ g, v ≤ V g) (hPmin : 0 < Pmin) :
    (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ‖repeatedBigPrimePatternWeight probes r t i‖ *
        (repeatedBigPrimePatternBound probes r t Q xi i * Real.sqrt
          (repeatedBigInitialForbiddenProbability (ell := ell) V
            (repeatedBigPrimePatternCut probes r t i) F Pmin))) ≤
      repeatedBigInitialError (Fintype.card G) m J ell Q xi Pmin v := by
  let delta := (Fintype.card G : ℝ) *
    (((ell + m : ℕ) : ℝ) * ((J + ell : ℕ) : ℝ)) / (v * Pmin)
  have hprob (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) :
      repeatedBigInitialForbiddenProbability (ell := ell) V (repeatedBigPrimePatternCut probes r t i)
        F Pmin ≤ delta := by
    simpa only [delta, mul_assoc] using
      repeated_big_initial_forbidden_probability_le V (repeatedBigPrimePatternCut probes r t i)
        F hv hPmin hV (repeated_big_prime_pattern_cut_card_le probes r t hp i) hF
  have hcard : r.card + t.card ≤ Fintype.card G := by
    rw [← card_union_of_disjoint hrt]
    exact card_le_univ _
  simp only [repeated_big_prime_pattern_weight_norm, one_mul]
  calc
    _ ≤ ∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        repeatedBigPrimePatternBound probes r t Q xi i * Real.sqrt delta := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hprob i))
        (repeated_big_prime_pattern_bound_nonneg probes r t Q xi i)
    _ = (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        repeatedBigPrimePatternBound probes r t Q xi i) * Real.sqrt delta := by
      rw [sum_mul]
    _ ≤ (1 + (2 : ℝ) ^ (m * (r.card + t.card)) * (((Q * Q : ℕ) : ℝ) / xi) ^ 2) *
        Real.sqrt delta :=
      mul_le_mul_of_nonneg_right
        (repeated_big_prime_pattern_bound_sum_le (ell := ell) probes r t hp Q xi)
        (Real.sqrt_nonneg _)
    _ ≤ (1 + (2 : ℝ) ^ (m * Fintype.card G) * (((Q * Q : ℕ) : ℝ) / xi) ^ 2) *
        Real.sqrt delta := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left m hcard)
    _ = _ := rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_selected_fine_path_eq_adjacent :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow (B := B) C aux L σ τ k β V ρ hV ω retention)
      (4 * n + 1) physicalEmptyMemoryTerminal (physicalInitialMarkState B (L 0)) =
      (∏ i ∈ range (2 * n + 1), physicalSelectedCoarseScalar C aux L σ ω i) *
        physicalJointAdjacentRawHistory C aux k L a σ τ hcompat hlist hP hdis hk β
          (fun _ j => 1 - retention j) V (fun _ => ρ) hV B := by
  rw [physical_selected_fine_composition_eq_coarse]
  exact physical_selected_fixed_path_eq_adjacent C aux k L a σ τ hstep hcompat hlist
    hP hdis hk β V ρ hV B ω retention
end ResiduePath
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section History
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ)
  (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (hlist : ∀ j, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc)) (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hlist hP hdis hk in
theorem physical_selected_coarse_coherent_congr (i : ℕ) (hi : i < 2 * n + 1)
    (F G : PhysicalBoundedMarkState P J ell B → ℂ)
    (hFG : ∀ t, PhysicalMarkCoherent (physicalMarkAtCut L (i + 1)) t → F t = G t)
    (s : PhysicalBoundedMarkState P J ell B)
    (hs : PhysicalMarkCoherent (physicalMarkAtCut L i) s) :
    physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention i F s =
      physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention i G s := by
  by_cases he : i % 2 = 0
  · let j : Fin (n + 1) := ⟨i / 2, by omega⟩
    have hij : i = 2 * j.val := by dsimp [j]; omega
    rw [hij] at hFG hs ⊢
    rw [physical_selected_coarse_row_even, physical_selected_coarse_row_even]
    apply physical_selected_visit_coherent_congr C k ω β retention ρ V hV j (L j) F G
    · simpa only [physical_mark_at_cut_odd] using hFG
    · simpa only [physical_mark_at_cut_even] using hs
  · let j : Fin n := ⟨i / 2, by omega⟩
    have hij : i = 2 * j.val + 1 := by dsimp [j]; omega
    have hnext : 2 * j.val + 1 + 1 = 2 * j.succ.val := by simp only [Fin.val_succ]; omega
    have hsource : physicalMarkAtCut L (2 * j.val + 1) = L j.castSucc :=
      physical_mark_at_cut_odd L j.castSucc
    rw [hij] at hFG hs ⊢
    rw [physical_selected_coarse_row_odd, physical_selected_coarse_row_odd]
    apply physical_selected_edge_coherent_congr C k ω β retention ρ V hV j (aux j)
      (σ j) (τ j) (L j.castSucc) (L j.succ) (hlist j) hP hdis (hk j) F G
    · simpa only [hnext, physical_mark_at_cut_even] using hFG
    · simpa only [hsource] using hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_selected_coarse_zero (i : ℕ) (hi : i < 2 * n + 1)
    (s : PhysicalBoundedMarkState P J ell B)
    (hs : PhysicalMarkCoherent (physicalMarkAtCut L i) s) :
    physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention i (fun _ => 0) s = 0 := by
  by_cases he : i % 2 = 0
  · let j : Fin (n + 1) := ⟨i / 2, by omega⟩
    have hij : i = 2 * j.val := by dsimp [j]; omega
    rw [hij] at hs ⊢
    rw [physical_selected_coarse_row_even]
    apply physical_selected_visit_zero C k ω β retention ρ V hV j (L j) s
    simpa only [physical_mark_at_cut_even] using hs.1
  · let j : Fin n := ⟨i / 2, by omega⟩
    have hij : i = 2 * j.val + 1 := by dsimp [j]; omega
    rw [hij] at hs ⊢
    rw [physical_selected_coarse_row_odd]
    exact physical_selected_edge_zero C k ω β retention ρ V hV j (aux j) (σ j) (τ j) (L j.succ) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hlist hP hdis hk in
theorem physical_selected_coarse_history_zero_of_bad
    (hbad : ¬ ∀ j g s t,
      ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
        ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
      (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
        k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention)
      (2 * n + 1) F (physicalInitialMarkState B (L 0)) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp hbad
  apply finite_row_composition_supported_zero_at
    (physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention)
    (fun i s => PhysicalMarkCoherent (physicalMarkAtCut L i) s) (2 * n + 1)
    (physical_selected_coarse_coherent_congr C aux k L σ τ β V ρ hV ω retention hlist hP hdis hk)
    (physical_selected_coarse_zero C aux k L σ τ β V ρ hV ω retention)
    (2 * j.val + 1) (by have := j.isLt; omega)
  · intro G s hs
    rw [physical_selected_coarse_row_odd]
    apply physical_selected_edge_zero_of_bad C k ω β retention ρ V hV j (aux j)
      (σ j) (τ j) (L j.castSucc) (L j.succ) (hlist j) hj G s
    simpa only [show physicalMarkAtCut L (2 * j.val + 1) = L j.castSucc from
      physical_mark_at_cut_odd L j.castSucc] using hs
  · have he : physicalMarkAtCut L 0 = L 0 := by
      simpa only [Fin.val_zero, Nat.mul_zero] using physical_mark_at_cut_even L (0 : Fin (n + 1))
    rw [he]
    refine ⟨rfl, ?_⟩
    exact global_birth_joint_initial_coherent (fun g => physicalGroupPhaseActivity (L 0) g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hlist hP hdis hk in
theorem physical_selected_fine_history_zero_of_bad
    (hbad : ¬ ∀ j g s t,
      ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
        ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
      (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
        k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention)
      (4 * n + 1) F (physicalInitialMarkState B (L 0)) = 0 := by
  rw [physical_selected_fine_composition_eq_coarse]
  exact physical_selected_coarse_history_zero_of_bad C aux k L σ τ β V ρ hV ω retention
    hlist hP hdis hk hbad F
end History
end Bounty
end
section
open Finset Classical
namespace Bounty
section History
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ)
  (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (hbad : ¬ ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc)) (physicalPermuteLabels (τ j) (L j.succ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hbad in
theorem physical_selected_coarse_history_zero_of_nonadmissible
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention)
      (2 * n + 1) F (physicalInitialMarkState B (L 0)) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp hbad
  apply finite_row_composition_supported_zero_at (S := fun _ => PhysicalBoundedMarkState P J ell B)
    (physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention)
    (fun i s => s.1 = physicalMarkAtCut L i) (2 * n + 1)
    (fun i hi F G hFG s _ =>
      physical_selected_coarse_marks_congr C aux k L σ τ β V ρ hV ω retention i hi F G hFG s)
    (physical_selected_coarse_marks_zero C aux k L σ τ β V ρ hV ω retention)
    (2 * j.val + 1) (by have := j.isLt; omega)
  · intro G s hs
    rw [physical_selected_coarse_row_odd]
    apply physical_selected_edge_zero_of_nonadmissible C k ω β retention ρ V hV j (aux j)
      (σ j) (τ j) (L j.castSucc) (L j.succ) hj G s
    simpa only [show physicalMarkAtCut L (2 * j.val + 1) = L j.castSucc from
      physical_mark_at_cut_odd L j.castSucc] using hs
  · have he : physicalMarkAtCut L 0 = L 0 := by
      simpa only [Fin.val_zero, Nat.mul_zero] using physical_mark_at_cut_even L (0 : Fin (n + 1))
    rw [he]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hbad in
theorem physical_selected_fine_history_zero_of_nonadmissible
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention)
      (4 * n + 1) F (physicalInitialMarkState B (L 0)) = 0 := by
  rw [physical_selected_fine_composition_eq_coarse]
  exact physical_selected_coarse_history_zero_of_nonadmissible C aux k L σ τ β V ρ hV ω retention hbad F
end History
end Bounty
end
section
namespace Bounty
section Schedule
variable {X V : Type*} {n : ℕ}
  (row : Option (Fin (n + 1) ⊕ Fin n) → (X → V) → X → V)
end Schedule
end Bounty
end
section
namespace Bounty
open Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_small_cutoff_even_sieve_parameter
    {A bMax level ε : ℝ} (hbMax : 0 < bMax) (hlevel : 0 < level) (hε : 0 < ε) :
    ∃ b : ℝ, ∃ h : ℕ, 0 < b ∧ b < bMax ∧ 1 ≤ h ∧ Even h ∧
      b*(4*(h : ℝ)+2) < level ∧ (A/b)*exp (-(h : ℝ)) < ε := by
  let m : ℝ := min bMax level
  have hm : 0 < m := lt_min hbMax hlevel
  have ht1 : Tendsto (fun x : ℝ => x*exp (-x)) atTop (nhds 0) := by
    simpa only [rpow_one, neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)
  have ht : Tendsto (fun x : ℝ => (2*A/m)*(4*x+2)*exp (-x)) atTop (nhds 0) := by
    have hh := ((ht1.const_mul 4).add
      (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)).const_mul (2*A/m)
    convert hh using 1
    · ext x
      ring
    · simp
  obtain ⟨H,hH⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (H/2) 1)
  let h : ℕ := 2*n
  have hn1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hnNat : 1 < n := by exact_mod_cast hn1
  have hh1 : 1 ≤ h := by dsimp [h]; omega
  have hhreal : (h : ℝ) = 2*(n : ℝ) := by dsimp [h]; push_cast; ring
  have hhH : H ≤ (h : ℝ) := by
    have hnH := (le_max_left (H/2) 1).trans_lt hn
    rw [hhreal]
    linarith
  have hhsmall := hH (h : ℝ) hhH
  let b : ℝ := m/(2*(4*(h : ℝ)+2))
  have hfac : 0 < 4*(h : ℝ)+2 := by positivity
  have hden : 0 < 2*(4*(h : ℝ)+2) := by positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b,h,hb,?_,hh1,?_,?_,?_⟩
  · have hbm : b < m := by
      dsimp [b]
      apply (div_lt_iff₀ hden).mpr
      have hhn : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      nlinarith
    exact hbm.trans_le (min_le_left _ _)
  · exact ⟨n,by dsimp [h]; omega⟩
  · have heq : b*(4*(h : ℝ)+2) = m/2 := by
      dsimp [b]
      field_simp
    rw [heq]
    have hmlevel : m ≤ level := min_le_right _ _
    linarith
  · have heq : (A/b)*exp (-(h : ℝ)) = (2*A/m)*(4*(h : ℝ)+2)*exp (-(h : ℝ)) := by
      dsimp [b]
      field_simp
    rw [heq]
    exact hhsmall
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_positive_buchstab_subtraction
    (Kpre : ℝ) {bMax : ℝ} (hbMax : 0 < bMax) :
    ∃ b : ℝ, ∃ h : ℕ, 0 < b ∧ b < bMax ∧ 1 ≤ h ∧ Even h ∧
      b*(4*(h : ℝ)+2) < 1/2 ∧
      (3/4 : ℝ) <
        (Mertens.primeProductLimitConstant/b)*(1-Kpre*exp (-(h : ℝ))) -
          (buchstabDensity b 1-1) := by
  obtain ⟨Kupper,hKupper,hupper⟩ := exists_buchstab_density_sieve_upper
  obtain ⟨b,h,hb,hbMax',hh,heven,hlevel,herror⟩ :=
    exists_small_cutoff_even_sieve_parameter
      (A := Mertens.primeProductLimitConstant*(Kpre+Kupper))
      hbMax (show (0 : ℝ)<1/2 by norm_num) (show (0 : ℝ)<1/4 by norm_num)
  refine ⟨b,h,hb,hbMax',hh,heven,hlevel,?_⟩
  have hD := hupper b hb h hh heven (by linarith)
  have heq : (Mertens.primeProductLimitConstant/b)*(Kpre+Kupper)*exp (-(h : ℝ)) =
      (Mertens.primeProductLimitConstant*(Kpre+Kupper)/b)*exp (-(h : ℝ)) := by ring
  rw [← heq] at herror
  nlinarith
end Bounty
end
section
open Real Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_cofactor_rough_test_coefficient_upper
    {γ a v cLo cHi S M ε : ℝ} (hγ : 0 < γ) (ha : 0 < a) (_hav : a ≤ v)
    (hv : v < 1-γ) (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hS : 0 ≤ S)
    (hM : ∀ α ∈ Set.Icc a v, buchstabDensity γ (1-α) ≤ M) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ p m : ℕ,
      p ∈ primeBand (exp (a*L)) (exp (v*L)) → 0 < m →
      cLo*exp L ≤ (p : ℝ)*(m : ℝ) → (p : ℝ)*(m : ℝ) ≤ cHi*exp L →
      roughTestCellProxyCoefficient γ L S
        (logarithmicCellBase (L^(-S)) (logarithmicCellIndex (L^(-S)) m)) ≤
          (M+ε)/(Mertens.primeProductLimitConstant*sqrt L) := by
  let g := (1-v-γ)/2
  let w₀ := (1-v+γ)/2
  have hg : 0 < g := by dsimp [g]; linarith
  have hw₀ : 0 < w₀ := by dsimp [w₀]; linarith
  have hc : ContinuousOn (fun w : ℝ => buchstabDensity γ w) (Set.Icc w₀ 2) := by
    apply buchstab_density_continuous.comp
      (show ContinuousOn (fun w : ℝ => (γ,w)) (Set.Icc w₀ 2) by fun_prop)
    intro w hw
    exact ⟨hγ, hw₀.trans_le hw.1⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/2) (by positivity)
  let C := |log cLo|+|log cHi|+1
  let η := min δ (min g 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hη : 0 < η := lt_min hδ (lt_min hg zero_lt_one)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηg : η ≤ g := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [eventually_rough_test_proxy_coefficient_upper
      (a := w₀) (b := 2) (γ₀ := γ) (gap := g) hS hw₀ hγ hg (show 0 < ε/2 by positivity),
    eventually_ge_atTop (C/η), eventually_ge_atTop (1 : ℝ)] with L hbound hlarge hL1
  intro p m hp hm hlo hhi
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hsmall : C/L ≤ η := by
    apply (div_le_iff₀ hL).mpr
    have hh := (div_le_iff₀ hη).mp hlarge
    nlinarith
  let α := log (p : ℝ)/L
  let w := (logarithmicCellIndex (L^(-S)) m : ℝ)*L^(-S)/L
  obtain ⟨hαa,hαv⟩ := prime_band_logarithmic_exponent_bounds hL hp
  have hp0 : 0 < p := ((mem_primeBand_iff (exp_pos _).le (exp_pos _).le p).mp hp).1.pos
  have hdist : |w-(1-α)| ≤ η :=
    (cofactor_logarithmic_cell_distance hL1 hS hcLo hcHi hp0 hm hlo hhi).trans hsmall
  have hparts := abs_le.mp hdist
  have hwlo : w₀ ≤ w := by dsimp [w₀, g] at *; linarith
  have hwhi : w ≤ 2 := by dsimp [α] at *; linarith
  have hwgap : g ≤ w-γ := by dsimp [w₀, g] at *; linarith
  have href : 1-α ∈ Set.Icc w₀ 2 := by
    dsimp [w₀, α]
    constructor <;> linarith
  have hcont := hclose w ⟨hwlo,hwhi⟩ (1-α) href
    (by simpa only [Real.dist_eq] using hdist.trans hηδ)
  rw [Real.dist_eq] at hcont
  have hdensity : buchstabDensity γ w ≤ M+ε/2 := by
    have hh := (abs_le.mp hcont).2
    have hm := hM α ⟨hαa,hαv⟩
    linarith
  have hb := hbound w γ hwlo hwhi le_rfl hwgap
  have hbase : exp (w*L) = logarithmicCellBase (L^(-S)) (logarithmicCellIndex (L^(-S)) m) := by
    unfold logarithmicCellBase
    dsimp [w]
    rw [div_mul_cancel₀ _ hL.ne']
  rw [hbase] at hb
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (mul_nonneg Mertens.prime_product_limit_constant_pos.le (sqrt_nonneg L))
  linarith
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_proxy_mass_product {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (R M H ε X : ℝ) :
    (M / (K * Real.sqrt L)) * ((R * K * H + ε) * X / Real.sqrt L) =
      (R * M * H + M * ε / K) * X / L := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  calc
    _ = (M * (R * K * H + ε) * X) / (K * (Real.sqrt L) ^ 2) := by field_simp
    _ = _ := by rw [Real.sq_sqrt hL.le]; field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proxy_mass_error_budget {K M ε : ℝ} (hK : 0 < K) (hM : 0 ≤ M) (hε : 0 < ε) :
    let δ := ε * K / (M + 1)
    0 < δ ∧ M * δ / K ≤ ε := by
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨div_pos (mul_pos hε hK) hM1, ?_⟩
  have heq : M * (ε * K / (M + 1)) / K = ε * (M / (M + 1)) := by field_simp
  rw [heq]
  exact mul_le_of_le_one_right hε.le ((div_le_one hM1).mpr (by linarith))
section
variable
  (hZ : PrimitiveZeroFreeHalfPlane)
  {c q a v : ℝ}
  {r : ℕ}
  (hc : 0 < c)
  (hr : 0 < r)
  (hq0 : 0 ≤ q)
  (hq1 : q < 1)
  (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1)
  (ha : 0 < a)
  (hav : a ≤ v)
  (hvhalf : v < 1 / 2)
include hZ c q a v r hc hr hq0 hq1 hcenter ha hav hvhalf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_unbalanced_proxy_upper
     :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (F : Finset (ℕ × ℕ)) (f : ℕ → ℝ) (u : ℕ × ℕ → ℕ),
        (∀ w ∈ F, u w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (a * L)) (Real.exp (v * L)) ∧ w.1 * w.2 = 2 * u w + 1) →
        (∀ w ∈ F, 0 ≤ f w.2 ∧ f w.2 ≤ M / (Mertens.primeProductLimitConstant * Real.sqrt L)) →
        (∀ w ∈ F, f w.2 ≠ 0 → ∀ p ∈ w.2.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)) →
        (∑ w ∈ F, candidateCoefficient c L q r jStar (u w) * f w.2) ≤
          (shiftedSieveRatioConstant * M * Real.log (v / a) + ε) *
            candidateCoefficientWindowMass c L q r jStar / L := by
  obtain ⟨J, hJ⟩ := exists_candidate_prime_band_sqrt_rough_mass_density_upper
    hZ hc hr hq0 hq1 hcenter ha hav hvhalf
  refine ⟨J, ?_⟩
  intro jStar hj M hM ε hε
  let K := Mertens.primeProductLimitConstant
  have hK : 0 < K := Mertens.prime_product_limit_constant_pos
  let δ := ε * K / (M + 1)
  have hδ : 0 < δ ∧ M * δ / K ≤ ε := proxy_mass_error_budget hK hM hε
  filter_upwards [hJ jStar hj δ hδ.1, eventually_rough_test_proxy_cutoff ha,
    eventually_gt_atTop (0 : ℝ)] with L hmass hcut hL
  intro F f u hdata hf hrough
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hC : 0 ≤ M / (K * Real.sqrt L) := div_nonneg hM (mul_pos hK hs).le
  have hbridge := candidate_prime_factor_proxy_bound (c := c) r jStar hq0 (Real.exp_nonneg _)
    (Real.exp_nonneg _) (Real.exp_le_exp.mpr hcut) hC F f u hdata hf hrough
  have hX : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro n hn
    exact candidate_coefficient_nonneg c L hq0 r jStar n
  calc
    _ ≤ (M / (K * Real.sqrt L)) * candidatePrimeBandRoughMass c L q r jStar
        (Real.exp (a * L)) (Real.exp (v * L)) (Real.exp (Real.sqrt L)) := hbridge
    _ ≤ (M / (K * Real.sqrt L)) *
        ((shiftedSieveRatioConstant * K * Real.log (v / a) + δ) *
          candidateCoefficientWindowMass c L q r jStar / Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hmass hC
    _ = (shiftedSieveRatioConstant * M * Real.log (v / a) + M * δ / K) *
          candidateCoefficientWindowMass c L q r jStar / L :=
      sqrt_proxy_mass_product hK hL _ _ _ _ _
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hδ.2) hX) hL.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_unbalanced_rough_logarithmic_proxy_upper
     :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (γ S : ℝ) (F : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        (∀ w ∈ F, u w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (a * L)) (Real.exp (v * L)) ∧ w.1 * w.2 = 2 * u w + 1) →
        (∀ w ∈ F, roughTestCellProxyCoefficient γ L S
          (logarithmicCellBase (L ^ (-S)) (logarithmicCellIndex (L ^ (-S)) w.2)) ≤
            M / (Mertens.primeProductLimitConstant * Real.sqrt L)) →
        (∑ w ∈ F, candidateCoefficient c L q r jStar (u w) * roughTestLogarithmicProxy γ L S w.2) ≤
          (shiftedSieveRatioConstant * M * Real.log (v / a) + ε) *
            candidateCoefficientWindowMass c L q r jStar / L := by
  obtain ⟨J, hJ⟩ := exists_candidate_unbalanced_proxy_upper hZ hc hr hq0 hq1 hcenter ha hav hvhalf
  refine ⟨J, ?_⟩
  intro jStar hj M hM ε hε
  filter_upwards [hJ jStar hj M hM ε hε, eventually_gt_atTop (0 : ℝ)] with L hbound hL
  intro γ S F u hdata hcoef
  apply hbound F (roughTestLogarithmicProxy γ L S) u hdata
  · intro w hw
    refine ⟨rough_test_logarithmic_proxy_nonneg γ L S w.2, ?_⟩
    exact rough_test_logarithmic_proxy_le_coefficient
      (div_nonneg hM (mul_pos Mertens.prime_product_limit_constant_pos (Real.sqrt_pos.mpr hL)).le)
      (hcoef w hw)
  · intro w hw hne
    exact rough_test_logarithmic_proxy_support hne
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Owner
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (steps : List (Option (J ⊕ K)))
  (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
    (g : Fin N) → Finset (P g))
end Full
end Bounty
end
section
open Finset Classical MeasureTheory
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (steps : List (Option (J ⊕ K)))
  (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
    (g : Fin N) → Finset (P g))
end Full
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_localized_scale_ratio {L U V E Z K₀ : ℝ}
    (hL : 24 ≤ L) (hU : 0 < U) (hV : 0 < V)
    (hE : E = U * L ^ (-K₀))
    (hZ : Z ≤ 24 * U ^ 2 * V * L ^ 88 / E) :
    Z / (U * V) ≤ L ^ (K₀ + 89) := by
  have hL0 : 0 < L := by linarith
  have hp : L ^ K₀ ≠ 0 := (Real.rpow_pos_of_pos hL0 K₀).ne'
  have heq : (24 * U ^ 2 * V * L ^ 88 / E) / (U * V) =
      24 * L ^ (K₀ + 88) := by
    rw [hE, Real.rpow_neg hL0.le, Real.rpow_add hL0]
    norm_num
    field_simp
  have hratio := div_le_div_of_nonneg_right hZ (mul_pos hU hV).le
  rw [heq] at hratio
  have hshift : L ^ (K₀ + 89) = L ^ (K₀ + 88) * L := by
    rw [show K₀ + 89 = (K₀ + 88) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
  rw [hshift]
  exact hratio.trans (by nlinarith [Real.rpow_pos_of_pos hL0 (K₀ + 88)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_localized_parameter_envelope {L U V E Z K₀ : ℝ} {k : ℤ}
    (hL : 24 ≤ L) (hU : 0 < U) (hV : 0 < V) (hZ0 : 0 ≤ Z) (hk : k ≠ 0)
    (hE : E = U * L ^ (-K₀)) (hUV : 1 ≤ U * V)
    (hZ : Z ≤ 24 * U ^ 2 * V * L ^ 88 / E) :
    ‖typeIIScaleParameters L U V E Z k‖ ≤
      L ^ typeIIScaleEnvelopeExponent K₀ (K₀ + 89) := by
  exact typeII_scale_parameter_envelope (by linarith) hU hV hZ0 hk hE hUV
    (typeII_localized_scale_ratio hL hU hV hE hZ)
end Bounty
end
section
open Finset
open scoped ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIISmoothDyadic (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1) - Real.smoothTransition (t - 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_contDiff : ContDiff ℝ ∞ typeIISmoothDyadic := by
  unfold typeIISmoothDyadic
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_zero {t : ℝ} (ht : t ≤ 1 / 2 ∨ 2 ≤ t) :
    typeIISmoothDyadic t = 0 := by
  unfold typeIISmoothDyadic
  rcases ht with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_bounds (t : ℝ) :
    0 ≤ typeIISmoothDyadic t ∧ typeIISmoothDyadic t ≤ 1 := by
  by_cases ht : t ≤ 1 / 2
  · rw [typeII_smooth_dyadic_zero (Or.inl ht)]
    norm_num
  · have hp : Real.smoothTransition (t - 1) ≤ Real.smoothTransition (2 * t - 1) :=
      Real.smoothTransition.monotone (by linarith)
    unfold typeIISmoothDyadic
    constructor
    · linarith
    · linarith [Real.smoothTransition.le_one (2 * t - 1), Real.smoothTransition.nonneg (t - 1)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_support {t : ℝ} (ht : typeIISmoothDyadic t ≠ 0) :
    t ∈ Set.Ioo (1 / 2) 2 := by
  constructor
  · by_contra h
    exact ht (typeII_smooth_dyadic_zero (Or.inl (le_of_not_gt h)))
  · by_contra h
    exact ht (typeII_smooth_dyadic_zero (Or.inr (le_of_not_gt h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_telescope (x : ℝ) (N : ℕ) :
    ∑ j ∈ range (N + 1), typeIISmoothDyadic (x / 2 ^ j) =
      Real.smoothTransition (2 * x - 1) - Real.smoothTransition (x / 2 ^ N - 1) := by
  induction N with
  | zero => simp [typeIISmoothDyadic]
  | succ N ih =>
    rw [sum_range_succ, ih, typeIISmoothDyadic]
    have heq : 2 * (x / (2 : ℝ) ^ (N + 1)) = x / 2 ^ N := by
      rw [pow_succ]
      ring
    rw [heq]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_partition {x : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hN : x ≤ (2 : ℝ) ^ N) :
    ∑ j ∈ range (N + 1), typeIISmoothDyadic (x / 2 ^ j) = 1 := by
  rw [typeII_smooth_dyadic_telescope]
  have hdiv : x / (2 : ℝ) ^ N ≤ 1 := (div_le_one (by positivity)).mpr hN
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_partition_log {x R : ℝ}
    (hx : 1 ≤ x) (hR : x ≤ R) :
    ∑ j ∈ range (⌈Real.logb 2 R⌉₊ + 1), typeIISmoothDyadic (x / 2 ^ j) = 1 := by
  apply typeII_smooth_dyadic_partition hx
  apply hR.trans
  rw [← Real.rpow_natCast]
  apply (Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le (hx.trans hR))).mp
  exact Nat.le_ceil _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_log_box {t : ℝ} (ht : typeIISmoothDyadic t ≠ 0) :
    Real.log t ∈ Set.Icc (-1) 1 := by
  have hs := typeII_smooth_dyadic_support ht
  have ht0 : 0 < t := by linarith [hs.1]
  have hu := Real.log_le_sub_one_of_pos ht0
  have hinv : 0 < t⁻¹ := inv_pos.mpr ht0
  have hinvlt : t⁻¹ < 2 := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ ht0).mpr
    linarith [hs.1]
  have hl := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hl
  constructor <;> linarith [hs.2]
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateBoxFiniteTest (L E : ℝ) (S : Finset ℕ) (G : ℕ → ℂ) (e h : ℕ) : ℂ :=
  if (E/L^88 ≤ (e : ℝ) ∧ (e : ℝ) ≤ E) ∧ e*h ∈ S
  then G (e*h) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_box_single_P_finite_patterns (c L : ℝ) (r jStar p : ℕ) (E R : ℝ) (S : Finset ℕ) (G : ℕ → ℂ) :
    (∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
      candidateBoxRangeAllocationMass c L r jStar x E R *
        (if p*orderedSlotProduct (candidateQSlotChoices c L r jStar) x ∈ S
          then G (p*orderedSlotProduct (candidateQSlotChoices c L r jStar) x) else 0) /
          (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ)) =
    ∑ take ∈ (univ : Finset (Fin ((candidateQIndices c L).card*r) → Bool)).filter
      (fun take => ∀ i, candidateAllocationActive c L r jStar i = false → take i = false),
      (∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
        (∫ ξ, activeAllocationFourierIntegrand (candidateAllocationRadius r) (Real.log E)
          (fun i => Real.log (candidateAllocationValue c L r jStar x i))
          (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
          (candidateAllocationActive c L r jStar) take ξ
            ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) R) *
        candidateBoxFiniteTest L E S G (candidateAllocatedFactor c L r jStar x take)
          (candidateRetainedFactor c L r jStar p x take)) /
          (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ) := by
  classical
  unfold candidateBoxRangeAllocationMass
  rw [sum_filter]
  simp only [sum_mul, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro take ht
  by_cases hk : ∀ i, candidateAllocationActive c L r jStar i = false → take i = false
  · have hkeq : (∀ i, candidateAllocationActive c L r jStar i = false → take i = false) = True :=
      propext (iff_true_intro hk)
    simp only [hkeq, true_and, if_true]
    apply sum_congr rfl
    intro x hx
    simp only [candidateBoxFiniteTest, candidate_allocation_factorization]
    by_cases he : E/L^88 ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
      (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ E
    · by_cases hw : p*orderedSlotProduct (candidateQSlotChoices c L r jStar) x ∈
        S
      · simp only [he, hw, and_self, if_true]
      · simp only [he, hw, true_and, if_false, mul_zero, zero_div]
    · simp only [he, false_and, if_false, zero_mul, mul_zero, zero_div]
  · simp only [hk, false_and, if_false, zero_mul, zero_div, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_box_finite_retained_integrals {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (E R X : ℝ) (S : Finset ℕ) (G : ℕ → ℂ),
      (∀ u ∈ S, 0 < u ∧ (u : ℝ) ≤ X) →
      (∑ u ∈ S,
        candidateBoxRangeCoefficient c L q r jStar E R u*G u) =
      ∑ take ∈ (univ : Finset (Fin ((candidateQIndices c L).card*r) → Bool)).filter
        (fun take => ∀ i, candidateAllocationActive c L r jStar i = false → take i = false),
        ∫ ξ, candidateRetainedAllocationIntegrand c L q r jStar (Real.log E)
          (candidateSmallPSet c L (X+1)) take (candidateBoxFiniteTest L E S G) ξ
          ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) R := by
  classical
  filter_upwards [eventually_candidate_box_finite_convolution hc,
    eventually_candidate_retained_box_integral hc] with L hconv hint
  intro q r jStar E R X S G hS
  rw [hconv q r jStar E R X S G hS]
  simp_rw [candidate_box_Q_test, candidate_box_single_P_finite_patterns, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro take ht
  exact (hint q r jStar (Real.log E) R _ take (fun p hp =>
    ((mem_candidateSmallPSet_iff c L _ p).mp hp).2) (candidateBoxFiniteTest L E S G)).2
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {I S G : Type*} [Fintype I] [Fintype S] [Fintype G]
    [DecidableEq S] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ p : PhysicalPrime Ps, NeZero p.2.val] [∀ g (p : P g), NeZero p.val]
end
end Bounty
end
end
