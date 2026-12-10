import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix5
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared10
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared22
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared25
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared26
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared27
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9
import Mathlib.NumberTheory.Harmonic.Bounds

section

namespace B33HighPrimeMeanUniform

open Filter Finset B33HighPrimeMeanIntegral B33HighPrimeMeanTotal B33HighPrimeMeanRows
open B33HighPrimeUnitSupportedMean B33HighPrimeMeanError B33HighPrimeWindowBounds
open B33HighPrimeAdmissibleRange B33HighPrimeLogProductCost B33HighPrimeLongScale
open B33HighPrimeRateAlgebra B33HighPrimeSmooth B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem eventually_mean_terms (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ (a C Y : ℕ) (M : ℝ),
      0 < M → 0 < Y → a ≤ N → M*Y ≤ (N:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ M*Y →
      (C:ℝ) ≤ Real.sqrt (M*Y)*(2+Real.log N)^K →
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
      (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*(2+Real.log N)^K →
      ∀ (I : Finset ℕ) (lam : ℕ → ℂ),I ⊆ B33HighPrimeColoredRows.primes a Y →
      (∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      (∀ c ∈ Ioc C (2*C),lam c ≠ 0 → a.Coprime c) →
      ‖quadratic primeWindow M ⌈4*M⌉₊ (Ioc C (2*C)) I lam (fun _ => 1)-
        ((M:ℂ)*(𝓕 primeWindow) 0)*principal (Ioc C (2*C)) I lam (fun _ => 1)‖+
        2*‖mixed primeWindow M ⌈4*M⌉₊ (Ioc C (2*C)) I lam (fun _ => 1) a‖ ≤
          2*(M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ)) := by
  obtain ⟨T,hT,hU⟩ := quadratic_integral_error
  let W := bound0 primeWindow+5*bound1 primeWindow
  let Ucost := W+T
  let Mcost := 4*W
  have hW : 0 ≤ W := by
    have h₀ : 0 ≤ bound0 primeWindow := apply_nonneg _ _
    have h₁ : 0 ≤ bound1 primeWindow := apply_nonneg _ _
    dsimp only [W]
    positivity
  have hUc : 0 ≤ Ucost := add_nonneg hW hT.le
  have hMc : 0 ≤ Mcost := by dsimp only [Mcost]; positivity
  filter_upwards [eventually_admissible K hK,
    eventually_log_product Ucost K hUc 32 0 (1/2) (by norm_num),
    eventually_log_product Mcost K hMc 16 1 (1/2) (by norm_num)] with N hN hcostU hcostM
  intro a C Y M hM hY haN hXN hNX hCX hcut hYX I lam hI hl ha
  let L := 1+Real.log N
  have had := hN a C Y M hM hY haN hXN hNX hCX hcut hYX
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hY₁ : (1:ℝ) ≤ Y := by have := had.Ylarge; exact_mod_cast (show 1 ≤ Y by omega)
  have hL₁ : 1 ≤ L := by dsimp only [L]; have := Real.log_natCast_nonneg N; linarith
  have hL : 0 ≤ L := zero_le_one.trans hL₁
  have hHarm := harmonic_log had.modulus
  have hHarm₀ := B33DivisorMoment.real_harmonic_nonneg (2*C)
  have h32 := pow_le_pow_left₀ hHarm₀ hHarm 32
  have h16 := pow_le_pow_left₀ hHarm₀ hHarm 16
  have h3 : (harmonic (2*C):ℝ)^3 ≤ L^32 :=
    (pow_le_pow_left₀ hHarm₀ hHarm 3).trans (pow_le_pow_right₀ hL₁ (by decide : 3 ≤ 32))
  have hWI := window_cost_uniform primeWindow had.Mlarge
  have hWact : 0 ≤ windowCost primeWindow M ⌈4*M⌉₊ := by
    unfold windowCost B33HighPrimeSmooth.bound0 B33HighPrimeSmooth.bound1
    positivity
  have hcard : (I.card:ℝ) ≤ Y := by exact_mod_cast B33HighPrimeWZeroBounds.prime_card I hI
  have hcard₂ := pow_le_pow_left₀ (Nat.cast_nonneg I.card) hcard 2
  have hCset : Ioc C (2*C) ⊆ Ioc 0 (2*C) := by
    intro c hc
    exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hc).1; omega,(mem_Ioc.mp hc).2⟩
  have hbeta : ∀ p ∈ I,‖(1:ℂ)‖ ≤ 1 := by intros; norm_num
  have hlong := long_square hM hY₁ had.Ysmall
  have hMX : M ≤ M*Y := by nlinarith only [mul_le_mul_of_nonneg_left hY₁ hM.le]
  have hYsqX : (Y:ℝ)^2 ≤ M*Y := hlong.trans hMX
  have hcU : Ucost*L^32 ≤ (Y:ℝ)^(1/2:ℝ) := by
    simpa only [pow_zero,mul_one] using hcostU (Y:ℝ) hcut
  have hcM : Mcost*L^16*((2+Real.log N)^K) ≤ (Y:ℝ)^(1/2:ℝ) := by
    simpa only [pow_one] using hcostM (Y:ℝ) hcut
  have hUin : windowCost primeWindow M ⌈4*M⌉₊*(harmonic (2*C):ℝ)^32+
      T*(harmonic (2*C):ℝ)^3 ≤ Ucost*L^32 := by
    apply (add_le_add (mul_le_mul hWI h32 (by positivity) hW)
      (mul_le_mul_of_nonneg_left h3 hT.le)).trans_eq
    dsimp only [Ucost]
    ring
  have hUraw := hU M hM (2*C) (Ioc C (2*C)) I lam (fun _ => 1) hCset hl hbeta
  have hUr :
      ‖quadratic primeWindow M ⌈4*M⌉₊ (Ioc C (2*C)) I lam (fun _ => 1)-
        ((M:ℂ)*(𝓕 primeWindow) 0)*principal (Ioc C (2*C)) I lam (fun _ => 1)‖ ≤
        M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ) := by
    calc
      _ ≤ (Y:ℝ)^2*(Ucost*L^32) := hUraw.trans (mul_le_mul hcard₂ hUin (by positivity) (by positivity))
      _ ≤ (M*Y)*(Ucost*L^32) := mul_le_mul_of_nonneg_right hYsqX (by positivity)
      _ ≤ _ := cost_window hM.le hYr hcU
  have hCratio := modulus_long_ratio hM hY₁ (zero_le_one.trans had.logFactor) had.Ysmall hCX
  have hCY : (Y:ℝ)^2*(C:ℝ) ≤ (M*Y)*((2+Real.log N)^K) := by
    have hh := (div_le_div_iff₀ hM (sq_pos_of_pos hYr)).mp hCratio
    calc
      _ = (C:ℝ)*(Y:ℝ)^2 := by ring
      _ ≤ ((2+Real.log N)^K)*M := hh
      _ ≤ ((2+Real.log N)^K)*(M*Y) := mul_le_mul_of_nonneg_left hMX (by positivity)
      _ = _ := mul_comm _ _
  have hMraw := mixed_support_bound primeWindow M hM ⌈4*M⌉₊ (2*C)
    (Ioc C (2*C)) I lam (fun _ => 1) a hCset ha hl hbeta
  have hCC : (Ioc C (2*C)).card=C := by rw [Nat.card_Ioc]; omega
  rw [hCC] at hMraw
  have hMnorm : ‖mixed primeWindow M ⌈4*M⌉₊ (Ioc C (2*C)) I lam (fun _ => 1) a‖ ≤
      2*W*(Y:ℝ)^2*(C:ℝ)*L^16 := by
    apply hMraw.trans
    gcongr
  have hMr : 2*‖mixed primeWindow M ⌈4*M⌉₊ (Ioc C (2*C)) I lam (fun _ => 1) a‖ ≤
      M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ) := by
    calc
      _ ≤ 2*(2*W*(Y:ℝ)^2*(C:ℝ)*L^16) := mul_le_mul_of_nonneg_left hMnorm (by norm_num)
      _ = (4*W*L^16)*((Y:ℝ)^2*(C:ℝ)) := by ring
      _ ≤ (4*W*L^16)*((M*Y)*((2+Real.log N)^K)) := mul_le_mul_of_nonneg_left hCY (by positivity)
      _ = (M*Y)*(Mcost*L^16*((2+Real.log N)^K)) := by dsimp only [Mcost]; ring
      _ ≤ _ := cost_window hM.le hYr hcM
  linarith only [hUr,hMr]

end
end B33HighPrimeMeanUniform

end

section

namespace B33HighPrimeTailLayers

open Finset B33HighPrimeModulusGeometry B33HighPrimeLayerSource B33HighPrimePrimePairRows
open B33HighPrimeIntervalTail B33HighPrimeTail B33HighPrimeCutoffScale
open B33PositivePrimeWindow B33NatPairPoisson
open scoped Classical SchwartzMap
noncomputable section

def labels (C δ : ℕ) (I : Finset ℕ) : Finset Label :=
  ((Icc (lower C δ) (upper C δ)).product (Icc (lower C δ) (upper C δ))).product (pairs I δ)

theorem tail_reindex (C δ a H : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ)
    (M : ℝ) (hM : 0 < M) :
    tailLayer (pairs I δ) δ (lower C δ) (length C δ) a H
      (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r))
        (fun r => star (lam (δ*r))) M hM=
      ∑ z ∈ labels C δ I,lam (δ*z.1.1)*star (lam (δ*z.1.2))*
        (∑' h : ℤ,B33FirstPoissonTail.tailTerm primeWindow M hM (period δ z) H
          (fun h => B33ActualRowPhase.rowPhase δ z.1.1 z.1.2 h (a:ℤ) (a:ℤ) z.2.1 z.2.2) h) := by
  unfold tailLayer
  rw [sum_interval C δ (fun r₁ => ∑ r ∈ Icc (lower C δ) (upper C δ),
    ∑ z ∈ pairs I δ,lam (δ*r₁)*star (lam (δ*r))*
      ∑' h : ℤ,B33FirstPoissonTail.tailTerm primeWindow M hM ((δ*r₁*r:ℕ):ℝ) H
        (fun h => B33ActualRowPhase.rowPhase δ r₁ r h (a:ℤ) (a:ℤ) z.1 z.2) h)]
  simp only [labels,product_eq_sprod,sum_product,period,Nat.cast_mul]

theorem tail_layer_bound (order : ℕ) :
    ∃ K : ℝ,0 < K ∧ ∀ (C δ a Y : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ)
      (M Cut : ℝ) (hM : 0 < M),
      0 < δ → δ ≤ 2*C → 0 < Cut → I ⊆ B33HighPrimeColoredRows.primes a Y →
      (∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      ‖tailLayer (pairs I δ) δ (lower C δ) (length C δ) a (cutoff M Cut δ (upper C δ))
        (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r))
          (fun r => star (lam (δ*r))) M hM‖ ≤
        K*(δ:ℝ)*(length C δ:ℝ)^2*(upper C δ:ℝ)^2*(Y:ℝ)^2/(M*Cut^order) := by
  obtain ⟨K,hK,hbound⟩ := actual_tail primeWindow order
  refine ⟨K,hK,?_⟩
  intro C δ a Y I lam M Cut hM hδ hδC hCut hI hl
  rw [tail_reindex]
  apply hbound δ (lower C δ) (length C δ) (upper C δ) Y a M Cut hM (labels C δ I)
    (fun z => lam (δ*z.1.1)*star (lam (δ*z.1.2))) hδ (lower_pos C δ)
    (by exact (Nat.one_le_div_iff hδ).mpr hδC)
    (length_identity C δ).le hCut
  · intro z hz
    obtain ⟨hr,hzI⟩ := mem_product.mp hz
    obtain ⟨hr₁,hr₂⟩ := mem_product.mp hr
    have hlen := length_identity C δ
    have h₁ := mem_Icc.mp hr₁
    have h₂ := mem_Icc.mp hr₂
    obtain ⟨hzII,hne,hmod⟩ := mem_filter.mp hzI
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hzII
    exact mem_product.mpr ⟨mem_product.mpr
      ⟨mem_Ico.mpr ⟨h₁.1,by omega⟩,mem_Ico.mpr ⟨h₂.1,by omega⟩⟩,
      mem_product.mpr ⟨(B33HighPrimeColoredRows.mem_primes.mp (hI hz₁)).1,
        (B33HighPrimeColoredRows.mem_primes.mp (hI hz₂)).1⟩⟩
  · intro z hz
    obtain ⟨hr,hzI⟩ := mem_product.mp hz
    obtain ⟨hr₁,hr₂⟩ := mem_product.mp hr
    rw [norm_mul,norm_star]
    exact (mul_le_mul
      (hl _ ((quotient_interval hδ C _).mpr hr₁))
      (hl _ ((quotient_interval hδ C _).mpr hr₂)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end
end B33HighPrimeTailLayers

end

section

namespace B33HighPrimeTailGeometry

open B33HighPrimeModulusGeometry
noncomputable section

theorem floor_mass {C δ : ℕ} (hδ : 0 < δ) :
    (δ:ℝ)*(length C δ:ℝ)^2*(upper C δ:ℝ)^2 ≤ 16*(C:ℝ)^4/(δ:ℝ) := by
  have hδr : (0:ℝ)<δ := by exact_mod_cast hδ
  have hδ₁ : (1:ℝ) ≤ δ := by exact_mod_cast hδ
  have hPT : (length C δ:ℝ) ≤ (upper C δ:ℝ) := by exact_mod_cast Nat.sub_le (upper C δ) (C/δ)
  have hTδ : (upper C δ:ℝ)*(δ:ℝ) ≤ 2*(C:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2*C) δ
  calc
    _ ≤ (δ:ℝ)*(upper C δ:ℝ)^2*(upper C δ:ℝ)^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hPT 2) hδr.le) (sq_nonneg _)
    _ = (δ:ℝ)*(upper C δ:ℝ)^4 := by ring
    _ ≤ _ := by
      apply (le_div_iff₀ hδr).mpr
      calc
        _ = (δ:ℝ)^2*(upper C δ:ℝ)^4 := by ring
        _ ≤ (δ:ℝ)^4*(upper C δ:ℝ)^4 := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hδ₁ (by decide : 2 ≤ 4)) (by positivity)
        _ = ((upper C δ:ℝ)*(δ:ℝ))^4 := by ring
        _ ≤ (2*(C:ℝ))^4 := pow_le_pow_left₀ (by positivity) hTδ 4
        _ = _ := by ring

theorem modulus_fourth {C X B : ℝ} (hC₀ : 0 ≤ C) (hX : 0 ≤ X)
    (hCX : C ≤ Real.sqrt X*B) : C^4 ≤ X^2*B^4 := by
  have hs : (Real.sqrt X)^4=X^2 := by
    calc
      _ = ((Real.sqrt X)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hX]
  simpa only [mul_pow,hs] using pow_le_pow_left₀ hC₀ hCX 4

theorem cutoff_power {Y : ℝ} (hY : 1 ≤ Y) : Y^3 ≤ (Y^(1/4096:ℝ))^65536 := by
  calc
    _ ≤ Y^16 := pow_le_pow_right₀ hY (by decide : 3 ≤ 16)
    _ = _ := by
      rw [←Real.rpow_mul_natCast (zero_le_one.trans hY)]
      norm_num

end
end B33HighPrimeTailGeometry

end

section

namespace B33HighPrimeTailTotal

open Finset B33HighPrimeTailLayers B33HighPrimeTailGeometry B33HighPrimeGlobalPoisson
open B33HighPrimeModulusGeometry B33HighPrimeCutoffScale B33HighPrimeLayerSource
open B33HighPrimePrimePairRows B33DivisorMoment
open scoped Classical
noncomputable section

theorem total_tail_bound (order : ℕ) :
    ∃ K : ℝ,0 < K ∧ ∀ (C a Y : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ)
      (M Cut : ℝ) (hM : 0 < M),0 < Cut → I ⊆ B33HighPrimeColoredRows.primes a Y →
      (∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      ‖tailTotal C a (fun δ => cutoff M Cut δ (upper C δ)) I lam M hM‖ ≤
        (16*K*(C:ℝ)^4*(Y:ℝ)^2/(M*Cut^order))*(harmonic (2*C):ℝ) := by
  obtain ⟨K,hK,hb⟩ := tail_layer_bound order
  refine ⟨K,hK,?_⟩
  intro C a Y I lam M Cut hM hCut hI hl
  have hsum : (∑ δ ∈ Icc 1 (2*C),1/(δ:ℝ))=(harmonic (2*C):ℝ) := by
    have hset : Icc 1 (2*C)=Ioc 0 (2*C) := by ext δ; simp only [mem_Icc,mem_Ioc]; omega
    rw [hset]
    simp only [one_div,←real_harmonic_eq_sum]
  unfold tailTotal
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ δ ∈ Icc 1 (2*C),(16*K*(C:ℝ)^4*(Y:ℝ)^2/(M*Cut^order))*(1/(δ:ℝ)) := by
      apply sum_le_sum
      intro δ hδ
      have hδ₀ := (mem_Icc.mp hδ).1
      have hδC := (mem_Icc.mp hδ).2
      have hh := hb C δ a Y I lam M Cut hM hδ₀ hδC hCut hI hl
      apply hh.trans
      calc
        _ = K*((δ:ℝ)*(length C δ:ℝ)^2*(upper C δ:ℝ)^2)*(Y:ℝ)^2/(M*Cut^order) := by ring
        _ ≤ K*(16*(C:ℝ)^4/(δ:ℝ))*(Y:ℝ)^2/(M*Cut^order) := by
          gcongr
          exact floor_mass hδ₀
        _ = _ := by ring
    _ = (16*K*(C:ℝ)^4*(Y:ℝ)^2/(M*Cut^order))*(∑ δ ∈ Icc 1 (2*C),1/(δ:ℝ)) := by rw [mul_sum]
    _ = _ := by rw [hsum]

end
end B33HighPrimeTailTotal

end

section

namespace B33HighPrimeTailUniform

open Filter Finset B33HighPrimeTailTotal B33HighPrimeTailGeometry B33HighPrimeGlobalPoisson
open B33HighPrimeAdmissibleRange B33HighPrimeWindowBounds B33HighPrimeLogProductCost
open B33HighPrimeRateAlgebra B33HighPrimeCutoffScale B33HighPrimeModulusGeometry
noncomputable section

theorem eventually_tail (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ (a C Y : ℕ) (M : ℝ) (hM : 0 < M),
      0 < Y → a ≤ N → M*Y ≤ (N:ℝ) → (N:ℝ)^(1/2:ℝ) ≤ M*Y →
      (C:ℝ) ≤ Real.sqrt (M*Y)*(2+Real.log N)^K →
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
      (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*(2+Real.log N)^K →
      ∀ (I : Finset ℕ) (lam : ℕ → ℂ),I ⊆ B33HighPrimeColoredRows.primes a Y →
      (∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      ‖tailTotal C a (fun δ => cutoff M ((Y:ℝ)^(1/4096:ℝ)) δ (upper C δ)) I lam M hM‖ ≤
        M*(Y:ℝ)^2*(Y:ℝ)^(-1/2:ℝ) := by
  obtain ⟨T,hT,hTail⟩ := total_tail_bound 65536
  let c := 16*T
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  filter_upwards [eventually_admissible K hK,
    eventually_log_product c K hc 1 4 (1/2) (by norm_num)] with N hN hcost
  intro a C Y M hM hY haN hXN hNX hCX hcut hYX I lam hI hl
  let B := (2+Real.log N)^K
  let Cut := (Y:ℝ)^(1/4096:ℝ)
  let L := 1+Real.log N
  have had := hN a C Y M hM hY haN hXN hNX hCX hcut hYX
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hY₁ : (1:ℝ) ≤ Y := by have := had.Ylarge; exact_mod_cast (show 1 ≤ Y by omega)
  have hX₀ : 0 < M*Y := mul_pos hM hYr
  have hB : 0 ≤ B := zero_le_one.trans had.logFactor
  have hL : 0 ≤ L := by dsimp only [L]; have := Real.log_natCast_nonneg N; linarith
  have hCut : 0 < Cut := Real.rpow_pos_of_pos hYr _
  have hCutEq : Cut^65536 = (Y:ℝ)^16 := by
    dsimp only [Cut]
    rw [←Real.rpow_mul_natCast hYr.le]
    norm_num
  have hYP := pow_pos hYr 16
  have hCP : (Y:ℝ)^3 ≤ (Y:ℝ)^16 := pow_le_pow_right₀ hY₁ (by decide : 3 ≤ 16)
  have hC4 : (C:ℝ)^4 ≤ (M*Y)^2*B^4 := modulus_fourth (Nat.cast_nonneg C) hX₀.le hCX
  have hfrac : M*(Y:ℝ)^4/(Y:ℝ)^16 ≤ M*Y := by
    apply (div_le_iff₀ hYP).mpr
    calc
      _ = (M*Y)*(Y:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCP hX₀.le
  have hbudget : c*L*B^4 ≤ (Y:ℝ)^(1/2:ℝ) := by
    simpa only [pow_one] using hcost (Y:ℝ) hcut
  have hh := hTail C a Y I lam M Cut hM hCut hI hl
  rw [hCutEq] at hh
  calc
    _ ≤ (16*T*(C:ℝ)^4*(Y:ℝ)^2/(M*(Y:ℝ)^16))*(harmonic (2*C):ℝ) := hh
    _ ≤ (16*T*((M*Y)^2*B^4)*(Y:ℝ)^2/(M*(Y:ℝ)^16))*L := by
      have hHarm := harmonic_log had.modulus
      have hHarm₀ := B33DivisorMoment.real_harmonic_nonneg (2*C)
      gcongr
    _ = (16*T*L*B^4)*(M*(Y:ℝ)^4/(Y:ℝ)^16) := by
      field_simp [hM.ne',hYP.ne']
      <;> ring
    _ ≤ (16*T*L*B^4)*(M*Y) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (M*Y)*(c*L*B^4) := by dsimp only [c]; ring
    _ ≤ _ := cost_window hM.le hYr hbudget

end
end B33HighPrimeTailUniform

end

section

namespace B33HighPrimeVarianceUniform

open Filter Finset B33HighPrimeHardUniform B33HighPrimeZeroUniform B33HighPrimeMeanUniform
open B33HighPrimeDiagonalUniform B33HighPrimeTailUniform B33HighPrimeAdmissibleRange
open B33HighPrimeWIdentity B33HighPrimeGlobalPoisson B33HighPrimeModulusGeometry
open B33HighPrimeCutoffScale B33HighPrimeRateAlgebra B33HighPrimePrimeGeometry
open B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem eventually_error_budget (hGRH : TwistedGRH.GRHH) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ (a C Y lo hi : ℕ) (M : ℝ) (hM : 0 < M),
      0 < C → 0 < a → 0 < Y → a ≤ N → M*Y ≤ (N:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ M*Y →
      (C:ℝ) ≤ Real.sqrt (M*Y)*(2+Real.log N)^K →
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
      (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*(2+Real.log N)^K →
      (a:ℝ)/(M*Y) ≤ (2+Real.log N)^K →
      Y+1 ≤ lo → lo ≤ hi → hi ≤ 2*Y+1 → hi ≤ a+1 →
      ∀ (lam : ℕ → ℂ),(∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      (∀ c ∈ Ioc C (2*C),lam c ≠ 0 → a.Coprime c ∧ Squarefree c) →
      ‖B33HighPrimeHitExpansion.quadratic (Ioc C (2*C))
          (B33PrimeWindowGRH.primeWindow a lo hi) lam a M hM-
        ((M:ℂ)*(𝓕 primeWindow) 0)*B33HighPrimeMeanTotal.principal (Ioc C (2*C))
          (B33PrimeWindowGRH.primeWindow a lo hi) lam (fun _ => 1)‖+
      ‖B33HighPrimeMeanTotal.quadratic primeWindow M ⌈4*M⌉₊ (Ioc C (2*C))
          (B33PrimeWindowGRH.primeWindow a lo hi) lam (fun _ => 1)-
        ((M:ℂ)*(𝓕 primeWindow) 0)*B33HighPrimeMeanTotal.principal (Ioc C (2*C))
          (B33PrimeWindowGRH.primeWindow a lo hi) lam (fun _ => 1)‖+
      2*‖B33HighPrimeMeanRows.mixed primeWindow M ⌈4*M⌉₊ (Ioc C (2*C))
          (B33PrimeWindowGRH.primeWindow a lo hi) lam (fun _ => 1) a‖ ≤
        10*(M*(Y:ℝ)^2)*((Y:ℝ)^(-1/4:ℝ)+(M*Y)^(-1/128:ℝ)) := by
  filter_upwards [eventually_hard_squared K hK,eventually_zero_terms hGRH K hK,
    eventually_mean_terms K hK,eventually_diagonal K hK,eventually_tail K hK,
    eventually_admissible K hK] with N hHard hZero hMean hDiag hTail hAd
  intro a C Y lo hi M hM hC ha hY haN hXN hNX hCX hcut hYX haX hlo hlohi hhi hhia lam hl hsupp
  let I : Finset ℕ := B33PrimeWindowGRH.primeWindow a lo hi
  let F₀ : ℂ := (𝓕 primeWindow : 𝓢(ℝ,ℂ)) 0
  let F : ℂ := (M:ℂ)*F₀
  let H : ℕ → ℕ := fun δ => cutoff M ((Y:ℝ)^(1/4096:ℝ)) δ (upper C δ)
  let B : ℝ := M*(Y:ℝ)^2
  let R : ℝ := B*(Y:ℝ)^(-1/2:ℝ)
  let g : ℝ := (Y:ℝ)^(-1/4:ℝ)+(M*Y)^(-1/128:ℝ)
  let P : ℂ := B33HighPrimeMeanTotal.principal (Ioc C (2*C)) I lam (fun _ => 1)
  let W₀ : ℂ := B33HighPrimeHitExpansion.quadratic (Ioc C (2*C)) I lam a M hM-F*P
  let U₀ : ℂ := B33HighPrimeMeanTotal.quadratic primeWindow M ⌈4*M⌉₊ (Ioc C (2*C)) I lam (fun _ => 1)-F*P
  let V₀ : ℂ := B33HighPrimeMeanRows.mixed primeWindow M ⌈4*M⌉₊ (Ioc C (2*C)) I lam (fun _ => 1) a
  let d : ℂ := B33HighPrimeHitExpansion.diagonal (Ioc C (2*C)) I lam a M hM
  let z : ℂ := F*covarianceSmall C Y I lam
  let d₀ : ℂ := F*zeroDiagonalSmall C Y I lam
  let p : ℂ := F*principalLarge C Y I lam
  let n₁ : ℂ := nonzeroTotal C a H I lam M 1
  let n₂ : ℂ := nonzeroTotal C a H I lam M (-1)
  let t : ℂ := tailTotal C a H I lam M hM
  have hI := window_subset a Y lo hi hlo hhi
  have had := hAd a C Y M hM hY haN hXN hNX hCX hcut hYX
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hY₁ : (1:ℝ) ≤ Y := by have := had.Ylarge; exact_mod_cast (show 1 ≤ Y by omega)
  have hX₀ : 0 < M*Y := mul_pos hM hYr
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have he : W₀=d+z-d₀-p+n₁+n₂+t :=
    actual_W_identity C a Y hC I hI lam hsupp H M hM
  have hw := norm_seven d z d₀ p n₁ n₂ t
  rw [←he] at hw
  have hd : ‖d‖ ≤ R := hDiag a C Y M hM ha hY haN hXN hNX hCX hcut hYX haX I lam hI hl
  have hz : ‖z‖+‖d₀‖+‖p‖ ≤ 3*R :=
    hZero a C Y lo hi M hM hC ha hY haN hXN hNX hCX hcut hYX hlo hlohi hhi hhia lam hl
  have hm : ‖U₀‖+2*‖V₀‖ ≤ 2*R :=
    hMean a C Y M hM hY haN hXN hNX hCX hcut hYX I lam hI hl
      (fun c hc hn => (hsupp c hc hn).1)
  have ht : ‖t‖ ≤ R := hTail a C Y M hM hY haN hXN hNX hCX hcut hYX I lam hI hl
  have hh := hHard a C Y M hM hC ha hY haN hXN hNX hCX hcut hYX haX I lam hI hl
  have hn₁ : ‖n₁‖ ≤ B*g := hard_norm hB hX₀ hYr (hh 1 (by norm_num))
  have hn₂ : ‖n₂‖ ≤ B*g := hard_norm hB hX₀ hYr (hh (-1) (by norm_num))
  have hRg : R ≤ B*g := by
    apply mul_le_mul_of_nonneg_left _ hB
    apply (Real.rpow_le_rpow_of_exponent_le hY₁ (show (-1/2:ℝ) ≤ -1/4 by norm_num)).trans
    exact le_add_of_nonneg_right (Real.rpow_nonneg hX₀.le _)
  have hBg : 0 ≤ B*g := mul_nonneg hB hg
  change ‖W₀‖+‖U₀‖+2*‖V₀‖ ≤ 10*B*g
  linarith only [hw,hd,hz,hm,ht,hn₁,hn₂,hRg,hBg]

end
end B33HighPrimeVarianceUniform

end

section

namespace B33HighPrimeMP

open Filter Finset B33HighPrimeVarianceUniform B33HighPrimeFirstCSWindow
open B33HighPrimePowerMargins B33HighPrimeAdmissibleRange B33HighPrimeDispersion
open B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem eventually_mp (hGRH : TwistedGRH.GRHH) (A K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ (a C Y lo hi : ℕ) (M : ℝ) (hM : 0 < M),
      0 < C → 0 < a → 0 < Y → a ≤ N → M*Y ≤ (N:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ M*Y →
      (C:ℝ) ≤ Real.sqrt (M*Y)*(2+Real.log N)^K →
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
      (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*(2+Real.log N)^K →
      (a:ℝ)/(M*Y) ≤ (2+Real.log N)^K →
      Y+1 ≤ lo → lo ≤ hi → hi ≤ 2*Y+1 → hi ≤ a+1 →
      ∀ (S : Finset ℕ) (alpha lam : ℕ → ℂ),
      (∀ m ∈ S,M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 3*M) →
      (∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) →
      (∀ c ∈ Ioc C (2*C),lam c ≠ 0 → a.Coprime c ∧ Squarefree c) →
      ‖∑ m ∈ S,alpha m*sourceRow (Ioc C (2*C))
        (B33PrimeWindowGRH.primeWindow a lo hi) lam (fun _ => 1) (a:ℤ) m‖ ≤
      Real.sqrt (∑ m ∈ S,‖alpha m‖^2)*Real.sqrt M*(Y:ℝ)*(2+Real.log N)^(-A) := by
  filter_upwards [eventually_error_budget hGRH K hK,eventually_admissible K hK,
    eventually_gain_log_constant (Real.sqrt 10) A (Real.sqrt_nonneg _)] with N hBudget hAd hLog
  intro a C Y lo hi M hM hC ha hY haN hXN hNX hCX hcut hYX haX hlo hlohi hhi hhia S alpha lam hS hl hsupp
  let I : Finset ℕ := B33PrimeWindowGRH.primeWindow a lo hi
  let E : ℝ := ∑ m ∈ S,‖alpha m‖^2
  let V : ℝ := ‖∑ m ∈ S,alpha m*sourceRow (Ioc C (2*C)) I lam (fun _ => 1) (a:ℤ) m‖
  let F₀ : ℂ := (𝓕 primeWindow : 𝓢(ℝ,ℂ)) 0
  let P : ℂ := ((M:ℂ)*F₀)*B33HighPrimeMeanTotal.principal (Ioc C (2*C)) I lam (fun _ => 1)
  have hE : 0 ≤ E := sum_nonneg (fun _ _ => sq_nonneg _)
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hX₀ : 0 < M*Y := mul_pos hM hYr
  have had := hAd a C Y M hM hY haN hXN hNX hCX hcut hYX
  have hY₁ : (1:ℝ) ≤ Y := by have := had.Ylarge; exact_mod_cast (show 1 ≤ Y by omega)
  have hYMX : (Y:ℝ) ≤ M*Y := had.Ysmall.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le had.Xlarge (show (1/14:ℝ) ≤ 1 by norm_num))
  have herror := hBudget a C Y lo hi M hM hC ha hY haN hXN hNX hCX hcut hYX haX
    hlo hlohi hhi hhia lam hl hsupp
  have hfirst := actual_first_cauchy S (Ioc C (2*C)) I alpha lam a M hM hS P
  have hVsq : V^2 ≤ (10*E)*M*(Y:ℝ)^2*((Y:ℝ)^(-1/4:ℝ)+(M*Y)^(-1/128:ℝ)) := by
    apply hfirst.trans
    calc
      _ ≤ E*(10*(M*(Y:ℝ)^2)*((Y:ℝ)^(-1/4:ℝ)+(M*Y)^(-1/128:ℝ))) :=
        mul_le_mul_of_nonneg_left herror hE
      _ = _ := by ring
  have hV := first_cauchy_gain (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) hE) hM.le hX₀ hYr
    (norm_nonneg _) hVsq
  have hg := hLog (M*Y) (Y:ℝ) hcut hY₁ hYMX
  change V ≤ Real.sqrt E*Real.sqrt M*(Y:ℝ)*(2+Real.log N)^(-A)
  calc
    _ ≤ Real.sqrt (10*E)*Real.sqrt M*(Y:ℝ)*((Y:ℝ)^(-1/8:ℝ)+(M*Y)^(-1/256:ℝ)) := hV
    _ = (Real.sqrt E*Real.sqrt M*(Y:ℝ))*
        (Real.sqrt 10*((Y:ℝ)^(-1/8:ℝ)+(M*Y)^(-1/256:ℝ))) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 10)]
      ring
    _ ≤ (Real.sqrt E*Real.sqrt M*(Y:ℝ))*(2+Real.log N)^(-A) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

end
end B33HighPrimeMP

end

section

namespace B33HighPrimeOriginalRangeGeometry

open Finset B33FrozenData
noncomputable section

theorem cofactor_bounds (n g : ℕ) (hg : g ∈ n.divisors) (hgU : g ≤ U n) :
    0<g ∧ 0<n/g ∧ n/g≤n ∧ U n*g≤n := by
  have hn : 0<n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hg₀ : 0<g := Nat.pos_of_mem_divisors hg
  have hgn : g≤n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hg)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hU : (U n:ℝ)≤(n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hgr : (g:ℝ)≤(n:ℝ)^(1/16:ℝ) := (Nat.cast_le.mpr hgU).trans hU
  refine ⟨hg₀,Nat.div_pos hgn hg₀,Nat.div_le_self _ _,?_⟩
  have hh : (U n:ℝ)*(g:ℝ)≤n := calc
    _ ≤ (n:ℝ)^(1/16:ℝ)*(n:ℝ)^(1/16:ℝ) :=
      mul_le_mul hU hgr (Nat.cast_nonneg _) (by positivity)
    _ = (n:ℝ)^(1/8:ℝ) := by rw [←Real.rpow_add hnR]; norm_num
    _ ≤ _ := Real.rpow_le_self_of_one_le hn₁ (by norm_num)
  exact_mod_cast hh

theorem power_control (n g : ℕ) {X D : ℝ} (hn : 0<n) (hX : 0<X) (hD : 0≤D)
    (hg : (g:ℝ)≤(n:ℝ)^(1/16:ℝ)) (hN : (n:ℝ)≤g*X*D) :
    (n:ℝ)^(15/16:ℝ)≤X*D := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have he : (n:ℝ)^(15/16:ℝ)*(n:ℝ)^(1/16:ℝ)=(n:ℝ) := by
    rw [←Real.rpow_add hnR]
    norm_num
  have hh : (n:ℝ)^(15/16:ℝ)*(n:ℝ)^(1/16:ℝ)≤(X*D)*(n:ℝ)^(1/16:ℝ) := by
    rw [he]
    calc
      _ ≤ (g:ℝ)*X*D := hN
      _ ≤ (n:ℝ)^(1/16:ℝ)*X*D := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right hh (Real.rpow_pos_of_pos hnR _)

theorem sqrt_lower (n : ℕ) {X D : ℝ} (hn : 0<n) (hX : 0<X)
    (hcontrol : (n:ℝ)^(15/16:ℝ)≤X*D) (hD : D≤(n:ℝ)^(7/16:ℝ)) :
    Real.sqrt (n:ℝ)≤X := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have he : Real.sqrt (n:ℝ)*(n:ℝ)^(7/16:ℝ)=(n:ℝ)^(15/16:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hnR]
    norm_num
  have hh : Real.sqrt (n:ℝ)*(n:ℝ)^(7/16:ℝ)≤X*(n:ℝ)^(7/16:ℝ) := by
    rw [he]
    exact hcontrol.trans (mul_le_mul_of_nonneg_left hD hX.le)
  exact le_of_mul_le_mul_right hh (Real.rpow_pos_of_pos hnR _)

theorem short_upper (n Y : ℕ) {X B : ℝ} (hn : 0<n) (hX : 0<X) (hB : 1≤B)
    (hY : (Y:ℝ)≤(n:ℝ)^(1/16:ℝ)) (hcontrol : (n:ℝ)^(15/16:ℝ)≤X*B) :
    (Y:ℝ)≤X^(1/15:ℝ)*B := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hh := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(n:ℝ)^(15/16:ℝ))
    hcontrol (by norm_num : (0:ℝ)≤1/15)
  have he : ((n:ℝ)^(15/16:ℝ))^(1/15:ℝ)=(n:ℝ)^(1/16:ℝ) := by
    rw [←Real.rpow_mul hnR.le]
    norm_num
  rw [he,Real.mul_rpow hX.le hB₀] at hh
  exact hY.trans (hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le hB (by norm_num)) (by positivity)))

theorem shift_ratio (n g : ℕ) {X D : ℝ} (hg : g ∈ n.divisors) (hX : 0<X)
    (hN : (n:ℝ)≤g*X*D) : ((n/g:ℕ):ℝ)/X≤D := by
  have hgR : (0:ℝ)<g := by exact_mod_cast Nat.pos_of_mem_divisors hg
  have he : ((n/g:ℕ):ℝ)*(g:ℝ)=(n:ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hg)
  apply (div_le_iff₀ hX).mpr
  have hh : ((n/g:ℕ):ℝ)*(g:ℝ)≤(D*X)*(g:ℝ) := by
    rw [he]
    exact hN.trans_eq (by ring)
  exact le_of_mul_le_mul_right hh hgR

theorem modulus_upper (n g C : ℕ) {X B : ℝ} (hg : 0<g) (hX : 0<X) (hB : 1≤B)
    (hN : (n:ℝ)≤g*X*B) (hC : (C:ℝ)*g≤Real.sqrt (n:ℝ)) :
    (C:ℝ)≤Real.sqrt X*B := by
  have hgR : (0:ℝ)<g := by exact_mod_cast hg
  have hg₁ : (1:ℝ)≤g := by exact_mod_cast hg
  have hgg : (g:ℝ)≤(g:ℝ)^2 := by nlinarith only [hg₁,sq_nonneg ((g:ℝ)-1)]
  have hCg : (C:ℝ)^2*(g:ℝ)^2≤(n:ℝ) := by
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using
      pow_le_pow_left₀ (by positivity : (0:ℝ)≤(C:ℝ)*g) hC 2
  have hCG : (C:ℝ)^2*(g:ℝ)≤(X*B)*(g:ℝ) := calc
    _ ≤ (C:ℝ)^2*(g:ℝ)^2 := mul_le_mul_of_nonneg_left hgg (sq_nonneg _)
    _ ≤ (n:ℝ) := hCg
    _ ≤ (g:ℝ)*X*B := hN
    _ = _ := by ring
  have hc : (C:ℝ)^2≤X*B := le_of_mul_le_mul_right hCG hgR
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hBB : B≤B^2 := by nlinarith only [hB,sq_nonneg (B-1)]
  apply (sq_le_sq₀ (Nat.cast_nonneg C) (mul_nonneg (Real.sqrt_nonneg _) hB₀)).mp
  rw [mul_pow,Real.sq_sqrt hX.le]
  exact hc.trans (mul_le_mul_of_nonneg_left hBB hX.le)

end
end B33HighPrimeOriginalRangeGeometry

end

section

namespace B33HighPrimeOriginalRangeLog

open Filter
open B33RHKernelMain (L)
noncomputable section

theorem log_factor (n : ℕ) (hn : 0≤Real.log (n:ℝ)) (hbig : 64≤2+Real.log (n:ℝ)) :
    64*(L n)^70≤(2+Real.log (n:ℝ))^(100:ℝ) := by
  have hL : 0≤L n := by unfold L; linarith
  have hL₂ : L n≤2+Real.log (n:ℝ) := by unfold L; linarith
  have h₁ : (1:ℝ)≤2+Real.log (n:ℝ) := by linarith
  have hpow : (2+Real.log (n:ℝ))^(100:ℝ)=(2+Real.log (n:ℝ))^(100:ℕ) := by
    convert Real.rpow_natCast (2+Real.log (n:ℝ)) 100 using 1 <;> norm_num
  rw [hpow]
  calc
    _ ≤ (2+Real.log (n:ℝ))*(2+Real.log (n:ℝ))^70 :=
      mul_le_mul hbig (pow_le_pow_left₀ hL hL₂ 70) (pow_nonneg hL _) (by linarith)
    _ = (2+Real.log (n:ℝ))^71 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide : 71≤100)

theorem eventual_budgets : ∀ᶠ n : ℕ in atTop,
    1≤n ∧ 1≤(2+Real.log (n:ℝ))^(100:ℝ) ∧
      64*(L n)^70≤(2+Real.log (n:ℝ))^(100:ℝ) ∧
      64*(L n)^70≤(n:ℝ)^(7/16:ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop,62≤Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 62
  filter_upwards [eventually_ge_atTop (1:ℕ),hlog,
    B33LogPower.eventually_log_le_rpow 70 (s:=7/16) (c:=1/64) (by norm_num) (by norm_num)]
    with n hn hl hp
  have hbig : 64≤2+Real.log (n:ℝ) := by linarith
  refine ⟨hn,Real.one_le_rpow (by linarith) (by norm_num),
    log_factor n (Real.log_natCast_nonneg n) hbig,?_⟩
  linarith only [hp]

end
end B33HighPrimeOriginalRangeLog

end

section

namespace B33HighPrimeOriginalRange

open Filter Finset B33FrozenData B33HighPrimeOriginalRangeGeometry
open B33HighPrimeOriginalRangeLog
open B33RHKernelMain (L)
noncomputable section

structure Parameters (n g C Y : ℕ) (M : ℝ) : Prop where
  gPositive : 0<g
  aPositive : 0<n/g
  aUpper : n/g≤n
  cofactorProduct : U n*g≤n
  longPositive : 0<M
  shortPositive : 0<Y
  productUpper : M*Y≤(n:ℝ)
  productLower : (n:ℝ)^(1/2:ℝ)≤M*Y
  modulusUpper : (C:ℝ)≤Real.sqrt (M*Y)*(2+Real.log (n:ℝ))^(100:ℝ)
  shortUpper : (Y:ℝ)≤(M*Y)^(1/15:ℝ)*(2+Real.log (n:ℝ))^(100:ℝ)
  shiftRatio : ((n/g:ℕ):ℝ)/(M*Y)≤(2+Real.log (n:ℝ))^(100:ℝ)

theorem eventually_parameters : ∀ᶠ n : ℕ in atTop,
    ∀ (g C Y : ℕ) (M : ℝ),g ∈ n.divisors → g≤U n →
      0<M*Y → (n:ℝ)≤64*(g:ℝ)*(M*Y)*(L n)^70 →
      M*Y≤((n/g:ℕ):ℝ) → Y≤U n → (C:ℝ)*g≤Real.sqrt (n:ℝ) →
      Real.exp ((Real.log (2+Real.log (n:ℝ)))^12)≤(Y:ℝ) →
      Parameters n g C Y M := by
  filter_upwards [eventual_budgets] with n hbud
  intro g C Y M hg hgU hX hN hXa hYU hC hcut
  obtain ⟨hn,hB,hDB,hDp⟩ := hbud
  have hn₀ : 0<n := by omega
  have hcore := cofactor_bounds n g hg hgU
  have hYr : (0:ℝ)<Y := (Real.exp_pos _).trans_le hcut
  have hY₀ : 0<Y := by exact_mod_cast hYr
  have hM : 0<M := by
    by_contra h
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hYr.le
    exact (not_le_of_gt hX) hh
  let D : ℝ := 64*(L n)^70
  let B : ℝ := (2+Real.log (n:ℝ))^(100:ℝ)
  have hL : 0≤L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hD : 0≤D := by dsimp only [D]; positivity
  have hN₁ : (n:ℝ)≤(g:ℝ)*(M*Y)*D := hN.trans_eq (by dsimp only [D]; ring)
  have hU : (U n:ℝ)≤(n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hgr : (g:ℝ)≤(n:ℝ)^(1/16:ℝ) := (Nat.cast_le.mpr hgU).trans hU
  have hcontrol := power_control n g hn₀ hX hD hgr hN₁
  have hcontrolB : (n:ℝ)^(15/16:ℝ)≤(M*Y)*B :=
    hcontrol.trans (mul_le_mul_of_nonneg_left hDB hX.le)
  have hNB : (n:ℝ)≤(g:ℝ)*(M*Y)*B :=
    hN₁.trans (mul_le_mul_of_nonneg_left hDB (by positivity))
  refine ⟨hcore.1,hcore.2.1,hcore.2.2.1,hcore.2.2.2,hM,hY₀,
    hXa.trans (Nat.cast_le.mpr hcore.2.2.1),?_,?_,?_,?_⟩
  · simpa only [Real.sqrt_eq_rpow] using sqrt_lower n hn₀ hX hcontrol hDp
  · exact modulus_upper n g C hcore.1 hX hB hNB hC
  · exact short_upper n Y hn₀ hX hB ((Nat.cast_le.mpr hYU).trans hU) hcontrolB
  · exact (shift_ratio n g hg hX hN₁).trans hDB

end
end B33HighPrimeOriginalRange

end

section

namespace B33RamareTargetFactor

open Finset B33RankinGeometrySource B33ExceptionalPrimeDivisors
open scoped Classical
noncomputable section

theorem target_mask_factor (N g D U r b : ℕ) (hN : 0 < N)
    (hgN : g ∣ N) (hgb : g ∣ b) (hr : r.Prime) (hDr : D < r) (hrU : r ≤ U) :
    (¬ divisorBad (badPrimes N D U) (r*b)) ↔
      r.Coprime (N/g) ∧ ¬ divisorBad (badPrimes N D U) b := by
  constructor
  · intro hbad
    constructor
    · apply hr.coprime_iff_not_dvd.mpr
      intro hdiv
      have hrN := hdiv.trans (Nat.div_dvd_of_dvd hgN)
      exact hbad ⟨r,mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hr,hrN,hN.ne'⟩,hDr,hrU⟩,dvd_mul_right r b⟩
    · rintro ⟨s,hs,hdiv⟩
      exact hbad ⟨s,hs,hdiv.trans (dvd_mul_left b r)⟩
  · rintro ⟨hcop,hbad⟩ ⟨s,hs,hdiv⟩
    have hsP := Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
    rcases hsP.dvd_mul.mp hdiv with hsr | hsb
    · have heq := (Nat.prime_dvd_prime_iff_eq hsP hr).mp hsr
      subst s
      have hrN := Nat.dvd_of_mem_primeFactors (mem_filter.mp hs).1
      have hmul : g*(N/g)=N := Nat.mul_div_cancel' hgN
      rw [←hmul] at hrN
      rcases hr.dvd_mul.mp hrN with hrg | hrA
      · exact hbad ⟨r,hs,hrg.trans hgb⟩
      · exact (hr.coprime_iff_not_dvd.mp hcop) hrA
    · exact hbad ⟨s,hs,hsb⟩

end
end B33RamareTargetFactor

end

section

namespace B33RamareDivisorRows

open Finset B33GlobalRamare B33RamareTrunc B33RamareWindowLoss
open B33RankinGeometrySource B33ExceptionalPrimeDivisors B33HighCleanReduction
open B33FrozenData
open scoped Classical
noncomputable section

theorem prime_common_coprime (n g u r : ℕ) (hn : 0 < n) (hgN : g ∣ n)
    (hr : r ∈ globalPrimes n) (hgood : ¬ divisorBad (targetD n) (g*u)) : r.Coprime g := by
  have hrP := primes_prime (B33SmoothRankinBudget.smoothCut n) (U n) r hr
  have hrI := (mem_filter.mp hr).1
  apply hrP.coprime_iff_not_dvd.mpr
  intro hrg
  have hmem : r ∈ targetD n := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hrP,hrg.trans hgN,hn.ne'⟩,(mem_Ioc.mp hrI).1,(mem_Ioc.mp hrI).2⟩
  exact hgood ⟨r,hmem,hrg.trans (dvd_mul_right g u)⟩

theorem masked_divisor_sum (n g u : ℕ) (hn : 0 < n) (hgN : g ∣ n)
    (F : ℕ → ℕ → ℂ) :
    (if ¬ divisorBad (targetD n) (g*u) then
      ∑ r ∈ dividing (globalPrimes n) (g*u),F r ((g*u)/r) else 0)=
    ∑ r ∈ globalPrimes n,if r ∣ u ∧ r.Coprime (n/g) ∧
      ¬ divisorBad (targetD n) (g*(u/r)) then F r (g*(u/r)) else 0 := by
  by_cases hgood : ¬ divisorBad (targetD n) (g*u)
  · rw [if_pos hgood]
    unfold dividing
    rw [sum_filter]
    apply sum_congr rfl
    intro r hr
    have hrP := primes_prime (B33SmoothRankinBudget.smoothCut n) (U n) r hr
    have hrI := (mem_filter.mp hr).1
    have hcop := prime_common_coprime n g u r hn hgN hr hgood
    by_cases hru : r ∣ u
    · have hmul : r*(g*(u/r))=g*u := by
        rw [mul_left_comm r g,Nat.mul_div_cancel' hru]
      have ht := (B33RamareTargetFactor.target_mask_factor n g
        (B33SmoothRankinBudget.smoothCut n) (U n) r (g*(u/r)) hn hgN (dvd_mul_right g (u/r))
        hrP (mem_Ioc.mp hrI).1 (mem_Ioc.mp hrI).2).mp (by rwa [hmul])
      rw [if_pos (dvd_mul_of_dvd_right hru g),if_pos ⟨hru,ht⟩,Nat.mul_div_assoc g hru]
    · have hnru : ¬ r ∣ g*u := fun h => hru (hcop.dvd_mul_left.mp h)
      simp only [hnru,hru,false_and,ite_false]
  · rw [if_neg hgood]
    symm
    apply sum_eq_zero
    intro r hr
    apply ite_eq_right
    rintro ⟨hru,hcop,hb⟩
    have hrP := primes_prime (B33SmoothRankinBudget.smoothCut n) (U n) r hr
    have hrI := (mem_filter.mp hr).1
    have ht := (B33RamareTargetFactor.target_mask_factor n g
      (B33SmoothRankinBudget.smoothCut n) (U n) r (g*(u/r)) hn hgN (dvd_mul_right g (u/r))
      hrP (mem_Ioc.mp hrI).1 (mem_Ioc.mp hrI).2).mpr ⟨hcop,hb⟩
    have hmul : r*(g*(u/r))=g*u := by rw [mul_left_comm r g,Nat.mul_div_cancel' hru]
    rw [hmul] at ht
    exact hgood ht

private theorem multiples_reindex (N r : ℕ) (hr : 0 < r) (X : Finset ℕ)
    (hX : X ⊆ Ioc 0 N) (F : ℕ → ℕ → ℂ) :
    (∑ u ∈ X,if r ∣ u then F u (u/r) else 0)=
      ∑ v ∈ Ioc 0 N,if r*v ∈ X then F (r*v) v else 0 := by
  rw [←sum_filter,←sum_filter]
  apply sum_bij (fun u _ => u/r)
  · intro u hu
    obtain ⟨huX,hdiv⟩ := mem_filter.mp hu
    have huN := mem_Ioc.mp (hX huX)
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd huN.1 hdiv) hr,(Nat.div_le_self u r).trans huN.2⟩,
      by rwa [Nat.mul_div_cancel' hdiv]⟩
  · intro u hu v hv heq
    have huEq := Nat.mul_div_cancel' (mem_filter.mp hu).2
    have hvEq := Nat.mul_div_cancel' (mem_filter.mp hv).2
    rw [heq,hvEq] at huEq
    exact huEq.symm
  · intro v hv
    obtain ⟨hvN,hvX⟩ := mem_filter.mp hv
    exact ⟨r*v,mem_filter.mpr ⟨hvX,dvd_mul_right r v⟩,Nat.mul_div_cancel_left v hr⟩
  · intro u hu
    rw [Nat.mul_div_cancel' (mem_filter.mp hu).2]

def primeTerm (n a r b : ℕ) : ℂ := (weight (globalPrimes n) b:ℂ)*
  (((B33TrueShift.trunc (U n) (b:ℤ)-
    B33TrueShift.trunc (frozenCut (U n) (B33AbsoluteTailScales.primeMesh 1 n) r) (b:ℤ):ℝ):ℂ)*
      (if retained n a r then 1 else 0))

def source (n g : ℕ) (X : Finset ℕ) (K : ℕ → ℂ) : ℂ :=
  ∑ u ∈ X,if ¬ divisorBad (targetD n) (g*u) then (keptWeight n (g*u):ℂ)*K u else 0

theorem source_reindex (n g : ℕ) (hn : 0 < n) (hgN : g ∣ n)
    (X : Finset ℕ) (hX : X ⊆ Ioc 0 n) (K : ℕ → ℂ) :
    source n g X K=
      ∑ r ∈ (globalPrimes n).filter (fun r => r.Coprime (n/g)),∑ v ∈ Ioc 0 n,
        if r*v ∈ X ∧ ¬ divisorBad (targetD n) (g*v) then
          primeTerm n (g*(r*v)) r (g*v)*K (r*v) else 0 := by
  have hp (u : ℕ) :
      (if ¬ divisorBad (targetD n) (g*u) then (keptWeight n (g*u):ℂ)*K u else 0)=
        ∑ r ∈ globalPrimes n,if r ∣ u ∧ r.Coprime (n/g) ∧
          ¬ divisorBad (targetD n) (g*(u/r)) then primeTerm n (g*u) r (g*(u/r))*K u else 0 := by
    have hh := masked_divisor_sum n g u hn hgN (fun r b => primeTerm n (g*u) r b*K u)
    convert hh using 1
    by_cases hm : ¬ divisorBad (targetD n) (g*u)
    · simp only [ite_eq_left hm,keptWeight,Complex.ofReal_sum,Complex.ofReal_mul,
        primeTerm,rowValue,sum_mul,Complex.ofReal_sub,mul_assoc]
      apply sum_congr rfl
      intro r _
      by_cases hret : retained n (g*u) r <;> simp only [hret,ite_true,ite_false,Complex.ofReal_zero,
        Complex.ofReal_one,mul_zero,mul_one]
    · simp only [hm,ite_false]
  unfold source
  simp_rw [hp]
  rw [sum_comm]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro r hr
  have hrP := primes_prime (B33SmoothRankinBudget.smoothCut n) (U n) r hr
  by_cases hcop : r.Coprime (n/g)
  · rw [if_pos hcop]
    have hstep := multiples_reindex n r hrP.pos X hX
      (fun u v => if ¬ divisorBad (targetD n) (g*v) then primeTerm n (g*u) r (g*v)*K u else 0)
    convert hstep using 1
    · apply sum_congr rfl
      intro u _
      by_cases hd : r ∣ u <;> by_cases hb : ¬ divisorBad (targetD n) (g*(u/r)) <;>
        simp [hd,hcop,hb]
    · apply sum_congr rfl
      intro v _
      by_cases hmem : r*v ∈ X <;> by_cases hb : ¬ divisorBad (targetD n) (g*v) <;>
        simp [hmem,hb]
  · simp only [hcop,and_false,false_and,ite_false,sum_const_zero]

end
end B33RamareDivisorRows

end

section

namespace B33ShrunkCellSource

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33MixedConductorForm
open B33FrozenGridMasks B33FrozenGridReduction B33SelectorMaskSource
open B33FrozenRectangles B33FineAtCommonRectangle B33OriginalDyadicSource
open B33FrozenPadding B33HighRankinReduction B33HighCleanReduction
open B33RamareWindowLoss B33RankinGeometrySource B33MovingBoundaryGrid
open scoped Classical
noncomputable section

def localWeight (n q e g p u : ℕ) : ℂ := (vonMangoldt p:ℂ)*
  (if ¬ divisorBad (targetD n) (g*u) then (keptWeight n (g*u):ℂ) else 0)*
    B33CenteredRectangleKernel.error (modulus n q e) (n/g) p (u:ℤ)

def row (n q e : ℕ) : ℂ :=
  ∑ p ∈ largePrimes n,∑ u ∈ (B33BoundaryReindex.cofactors n e).filter (paddedMask n q e p),
    B33WeightedKernelSource.weight n p q e u (keptWeight n)

def cell (n q e g j k P : ℕ) : ℂ :=
  ∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) (mesh n) k P,
    ∑ u ∈ cofactorBox n g (mesh n) j k,localWeight n q e g p u

theorem row_zero (n q e : ℕ) (hcut : ¬ B33LowConductorSum.cutoff n<q*e) : row n q e=0 := by
  have he (p : ℕ) : (B33BoundaryReindex.cofactors n e).filter (paddedMask n q e p)=∅ :=
    filter_eq_empty_iff.mpr (fun u hu hm => hcut hm.1.2.1)
  unfold row
  simp only [he,sum_empty,sum_const_zero]

theorem selected_row (n q e : ℕ) (he : 0 < e) (hH : 0 < mesh n)
    (hcut : B33LowConductorSum.cutoff n<q*e) :
    row n q e=∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
      selector (highChoice n 70) ip j*cell n q e (common n e) j k (2^ip) := by
  let W := fun p u => if highChoice n 70 p.log2 (common n e*u).log2 then
    localWeight n q e (common n e) p u else 0
  have hrow : row n q e=∑ p ∈ largePrimes n,
      ∑ u ∈ (B33BoundaryReindex.cofactors n e).filter (grid n (mesh n) q e p),W p u := by
    unfold row
    simp only [sum_filter]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro u hu
    by_cases hg : grid n (mesh n) q e p u <;>
      by_cases hc : highChoice n 70 p.log2 (common n e*u).log2 <;>
      by_cases hb : ¬ divisorBad (targetD n) (common n e*u) <;>
      simp [paddedMask,dropMask,baseMask,selectedMask,hg,hc,hb,hcut,W,localWeight,
        B33WeightedKernelSource.weight,residue]
  rw [hrow,point_grid_sum n q e (mesh n) he hH W]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  have hpSub : primeBox n q (mesh n) j k ⊆ Ioc 0 n := by
    intro p hp
    have hs := large_specs (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨hs.1.pos,hs.2.2.2⟩
  rw [sum_by_dyadic n (primeBox n q (mesh n) j k) hpSub]
  apply sum_congr rfl
  intro ip hip
  have hX : uCell n e (mesh n) j k=cofactorBox n (common n e) (mesh n) j k := rfl
  have hP : (primeBox n q (mesh n) j k).filter (fun p => p ∈ box ip)=
      B33DyadicPrimeWindow.primes n q (2^j) (mesh n) k (2^ip) := rfl
  rw [hX,hP]
  unfold cell
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have hpPos : 0 < p := (by positivity : (0:ℕ)<2^ip).trans_le (mem_Ico.mp (mem_filter.mp hp).2).1
  have hpLog := (log2_eq_iff_box hpPos).2 (mem_filter.mp hp).2
  have huLog : (common n e*u).log2=j := (mem_filter.mp (mem_filter.mp hu).1).2
  dsimp only [W]
  rw [hpLog,huLog]
  unfold selector
  split_ifs <;> simp only [one_mul,zero_mul]

theorem original_cells (n : ℕ) (hH : 0 < mesh n) :
    B33ShrunkFrozenReduction.shrunkFrozen n=(2:ℂ)*
      ∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ B33OriginalRowGrouping.actualE n q,
        (moebius e:ℂ)*∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
          selector (highChoice n 70) ip j*cell n q e (common n e) j k (2^ip) := by
  rw [B33WeightedKernelSource.shrunk_kernel]
  change (2:ℂ)*(∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*row n q e)=_
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro q hq
  apply congrArg (fun z : ℂ => (vonMangoldt q:ℂ)*z)
  rw [B33OriginalRowGrouping.actualE,sum_filter]
  apply sum_congr rfl
  intro e he
  by_cases hcut : B33LowConductorSum.cutoff n<q*e
  · rw [if_pos hcut,selected_row n q e (mem_Ioc.mp he).1 hH hcut]
  · rw [if_neg hcut,row_zero n q e hcut,mul_zero]

end
end B33ShrunkCellSource

end

section

namespace B33RamareShortIntervals

open Finset B33MovingBoundaryGrid B33RamareWindowLoss B33GlobalRamare B33RamareTrunc
open B33FrozenData B33OriginalThinBoundary
open scoped Classical
noncomputable section

theorem cell_eq_iff (A H r k : ℕ) : cell A H r=k ↔ left A H k ≤ r ∧ r ≤ right A H k := by
  have hM : 0 < cellWidth A H := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  constructor
  · intro h
    simpa only [h] using anchors A H r
  · intro h
    have hl : k ≤ r/cellWidth A H := (Nat.le_div_iff_mul_le hM).mpr h.1
    have hright : r < (k+1)*cellWidth A H := by
      have hh := h.2
      unfold right left at hh
      rw [show (k+1)*cellWidth A H=k*cellWidth A H+cellWidth A H by ring]
      omega
    have hu : r/cellWidth A H ≤ k := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr hright)
    exact le_antisymm hu hl

theorem prime_log2_strict (r j : ℕ) (hr : r.Prime) (hr2 : 2 < r) :
    r.log2=j ↔ 2^j < r ∧ r < 2*(2^j) := by
  have hbase : r.log2=j ↔ 2^j ≤ r ∧ r < 2^(j+1) := Nat.log2_eq_iff hr.ne_zero
  have hne : 2^j ≠ r := by
    intro heq
    have ht := (hr.pow_eq_iff.mp heq).1
    omega
  have hstrict : (2^j ≤ r ∧ r < 2^(j+1)) ↔ (2^j < r ∧ r < 2^(j+1)) := by omega
  simpa only [pow_succ,mul_comm] using hbase.trans hstrict

def shortLo (n j coarse fine : ℕ) : ℕ := max (2^j+1)
  (max (B33SmoothRankinBudget.smoothCut n+1)
    (max (left (2^j) (B33AbsoluteTailScales.primeMesh 1 n) coarse) (left (2^j) (fineMesh n) fine)))

def shortHi (n j coarse fine : ℕ) : ℕ := min (2*(2^j)) (min (U n+1)
  (min (right (2^j) (B33AbsoluteTailScales.primeMesh 1 n) coarse+1) (right (2^j) (fineMesh n) fine+1)))

def shortPrimes (n g j coarse fine : ℕ) : Finset ℕ :=
  B33PrimeWindowGRH.primeWindow (n/g) (shortLo n j coarse fine) (shortHi n j coarse fine)

theorem short_mem_on_global (n g j coarse fine r : ℕ)
    (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n) (hr : r ∈ globalPrimes n) :
    r ∈ shortPrimes n g j coarse fine ↔
      r.Coprime (n/g) ∧ r.log2=j ∧
        cell (2^j) (B33AbsoluteTailScales.primeMesh 1 n) r=coarse ∧
        cell (2^j) (fineMesh n) r=fine := by
  have hp := primes_prime (B33SmoothRankinBudget.smoothCut n) (U n) r hr
  have hrD := (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hrU := (mem_Ioc.mp (mem_filter.mp hr).1).2
  have hr2 : 2 < r := hD.trans_lt hrD
  rw [prime_log2_strict r j hp hr2,cell_eq_iff,cell_eq_iff]
  simp only [shortPrimes,B33PrimeWindowGRH.primeWindow,mem_filter,mem_Ico,shortLo,shortHi,
    max_le_iff,lt_min_iff,Nat.add_one_le_iff,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,⟨_,hcop⟩⟩
    exact ⟨hcop,⟨hlo.1,hhi.1⟩,⟨hlo.2.2.1,hhi.2.2.1⟩,⟨hlo.2.2.2,hhi.2.2.2⟩⟩
  · rintro ⟨hcop,hd,hc,hf⟩
    exact ⟨⟨⟨hd.1,hrD,hc.1,hf.1⟩,⟨hd.2,hrU,hc.2,hf.2⟩⟩,hp,hcop⟩

theorem short_bounds (n j coarse fine : ℕ) :
    2^j < shortLo n j coarse fine ∧ shortHi n j coarse fine ≤ 2*(2^j) ∧
      shortHi n j coarse fine ≤ U n+1 := by
  exact ⟨(Nat.lt_succ_self _).trans_le (le_max_left _ _),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _)⟩

theorem short_hi_target (n g j coarse fine : ℕ) (hg : 0 < g) (hUg : (U n)*g ≤ n) :
    shortHi n j coarse fine ≤ n/g+1 := by
  exact (short_bounds n j coarse fine).2.2.trans
    (Nat.add_le_add_right ((Nat.le_div_iff_mul_le hg).mpr hUg) 1)

end
end B33RamareShortIntervals

end

section

namespace B33RamareCellRectangle

open Finset B33FrozenData B33FrozenGridReduction B33MovingBoundaryGrid
open B33FineAtCommonRectangle B33OriginalProductWindow B33OriginalThinBoundary
open B33RamareWindowLoss B33RamareTrunc B33RamareDivisorRows
open scoped Classical
noncomputable section

def longBox (n g j k rj fine : ℕ) : Finset ℕ :=
  longInterval (endpoints n (j,k)).1 (endpoints n (j,k)).2 g
    (left (2^rj) (fineMesh n) fine) (right (2^rj) (fineMesh n) fine)

theorem box_index (n g j k u : ℕ) (hu : u ∈ cofactorBox n g (mesh n) j k) :
    boxIndex n (g*u)=(j,k) := by
  have hlog := (mem_filter.mp (mem_filter.mp hu).1).2
  have hc := (mem_filter.mp hu).2
  unfold boxIndex
  rw [hlog,hc]

theorem prime_cell_constants (n r rj fine : ℕ) (hrj : r.log2=rj)
    (hrf : cell (2^rj) (fineMesh n) r=fine) :
    primeLeft n r=left (2^rj) (fineMesh n) fine ∧
      primeRight n r=right (2^rj) (fineMesh n) fine := by
  simp only [primeLeft,primeRight,primeScale,hrj,hrf,and_self]

theorem frozen_cut_constant (n r rj coarse : ℕ) (hrj : r.log2=rj)
    (hrc : cell (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) r=coarse) :
    frozenCut (U n) (B33AbsoluteTailScales.primeMesh 1 n) r=
      U n/left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse := by
  simp only [frozenCut,primeScale,hrj,hrc]

theorem short_mem_global (n g rj coarse fine r : ℕ)
    (hr : r ∈ B33RamareShortIntervals.shortPrimes n g rj coarse fine) : r ∈ globalPrimes n := by
  have hp := (mem_filter.mp hr).2.1
  have hI := mem_Ico.mp (mem_filter.mp hr).1
  have hlo : 2^rj+1 ≤ r ∧ B33SmoothRankinBudget.smoothCut n+1 ≤ r ∧
      left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse ≤ r ∧
      left (2^rj) (fineMesh n) fine ≤ r := by
    simpa only [B33RamareShortIntervals.shortLo,max_le_iff] using hI.1
  have hhi : r ≤ U n := by
    have hbound := (B33RamareShortIntervals.short_bounds n rj coarse fine).2.2
    omega
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hhi⟩,hp⟩

theorem short_fine_geometry (n g rj coarse fine : ℕ)
    (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n)
    (hI : (B33RamareShortIntervals.shortPrimes n g rj coarse fine).Nonempty) :
    0 < left (2^rj) (fineMesh n) fine ∧ 0 < right (2^rj) (fineMesh n) fine ∧
      left (2^rj) (fineMesh n) fine ≤ 2*(2^rj) := by
  obtain ⟨r,hr⟩ := hI
  have hrGlobal := short_mem_global n g rj coarse fine r hr
  have htags := (B33RamareShortIntervals.short_mem_on_global n g rj coarse fine r hD hrGlobal).mp hr
  have hr₀ : 0 < r := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hrGlobal).1).1
  have hY : 2^rj ≤ r := by rw [←htags.2.1]; exact Nat.log2_self_le hr₀.ne'
  have hl := B33OriginalTruncFreezing.cell_left_positive (2^rj) (fineMesh n) r (by positivity) hY
  rw [htags.2.2.2] at hl
  have ha := (anchors (2^rj) (fineMesh n) r).1
  rw [htags.2.2.2] at ha
  have hhi : r < 2*(2^rj) :=
    (mem_Ico.mp (mem_filter.mp hr).1).2.trans_le
      (B33RamareShortIntervals.short_bounds n rj coarse fine).2.1
  exact ⟨hl,hl.trans_le (by unfold right; omega),ha.trans hhi.le⟩

theorem rectangle_iff (n g j k r rj fine v : ℕ) (hg : 0 < g) (hr : 0 < r)
    (hbox : (j,k) ∈ activeBoxes n) (hrj : r.log2=rj)
    (hrf : cell (2^rj) (fineMesh n) r=fine) :
    (r*v ∈ cofactorBox n g (mesh n) j k ∧ retained n (g*(r*v)) r) ↔
      v ∈ longBox n g j k rj fine := by
  have hY : 2^rj ≤ r := by rw [←hrj]; exact Nat.log2_self_le hr.ne'
  have hleft := B33OriginalTruncFreezing.cell_left_positive (2^rj) (fineMesh n) r (by positivity) hY
  rw [hrf] at hleft
  have hright : 0 < right (2^rj) (fineMesh n) fine :=
    hleft.trans_le (by unfold right; omega)
  have ha := anchors (2^rj) (fineMesh n) r
  rw [hrf] at ha
  have hspec := endpoint_specs n (j,k) hbox
  have hc := prime_cell_constants n r rj fine hrj hrf
  have hdiv : g*(r*v)/r=g*v := by rw [mul_left_comm g r,Nat.mul_div_cancel_left _ hr]
  have hret (hu : r*v ∈ cofactorBox n g (mesh n) j k) :
      retained n (g*(r*v)) r ↔ v ∈ longBox n g j k rj fine := by
    unfold retained longBox
    rw [box_index n g j k (r*v) hu,hc.1,hc.2,hdiv]
    exact (long_interval_iff _ _ g _ _ v hg hleft hright).symm
  constructor
  · intro h
    exact (hret h.1).mp h.2
  · intro hv
    have hu := shrunk_in_original_box n g (mesh n) j k (endpoints n (j,k)).1
      (endpoints n (j,k)).2 _ _ r v hg hspec.2.2.2 hleft hright ha.1 ha.2 hv
    exact ⟨hu,(hret hu).mpr hv⟩

theorem point_factor (n g j k r rj coarse fine v : ℕ) (hg : 0 < g) (hr : 0 < r)
    (hbox : (j,k) ∈ activeBoxes n) (hrj : r.log2=rj)
    (hrc : cell (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) r=coarse)
    (hrf : cell (2^rj) (fineMesh n) r=fine) (K : ℂ) :
    (if r*v ∈ cofactorBox n g (mesh n) j k ∧
      ¬ B33RankinGeometrySource.divisorBad (B33HighCleanReduction.targetD n) (g*v)
      then primeTerm n (g*(r*v)) r (g*v)*K else 0)=
      if v ∈ longBox n g j k rj fine then
        (if B33RankinGeometrySource.divisorBad (B33HighCleanReduction.targetD n) (g*v)
          then 0 else (B33GlobalRamare.weight (globalPrimes n) (g*v):ℂ))*
        (B33HighPrimeLongCoefficient.shortDifference (U n) g
          (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) v:ℂ)*K else 0 := by
  have hrect := rectangle_iff n g j k r rj fine v hg hr hbox hrj hrf
  have hcut := frozen_cut_constant n r rj coarse hrj hrc
  by_cases hv : v ∈ longBox n g j k rj fine
  · obtain ⟨hu,hret⟩ := hrect.mpr hv
    by_cases hb : B33RankinGeometrySource.divisorBad (B33HighCleanReduction.targetD n) (g*v)
    · rw [if_neg (fun h => h.2 hb),if_pos hv,if_pos hb,zero_mul,zero_mul]
    · rw [if_pos ⟨hu,hb⟩,if_pos hv,if_neg hb]
      simp only [primeTerm,hcut,hret,ite_true,mul_one,B33HighPrimeLongCoefficient.shortDifference]
  · rw [if_neg hv]
    by_cases hu : r*v ∈ cofactorBox n g (mesh n) j k
    · have hret : ¬ retained n (g*(r*v)) r := fun h => hv (hrect.mp ⟨hu,h⟩)
      by_cases hb : B33RankinGeometrySource.divisorBad (B33HighCleanReduction.targetD n) (g*v)
      · rw [if_neg (fun h => h.2 hb)]
      · rw [if_pos ⟨hu,hb⟩]
        simp only [primeTerm,hret,ite_false,mul_zero,zero_mul]
    · rw [if_neg (fun h => hu h.1)]

end
end B33RamareCellRectangle

end

section

namespace B33RamarePrimeCells

open Finset B33FrozenData B33MovingBoundaryGrid B33RamareWindowLoss B33RamareTrunc
open B33OriginalThinBoundary B33RamareShortIntervals B33OriginalDyadicSource
open B33RamareCellRectangle
open scoped Classical
noncomputable section

def primes (n g : ℕ) : Finset ℕ := (globalPrimes n).filter (fun r => r.Coprime (n/g))

private theorem upper_of_log {r j : ℕ} (h : r.log2=j) : r < 2*(2^j) := by
  have ht := Nat.lt_log2_self (n:=r)
  rw [h,pow_succ,mul_comm (2^j) 2] at ht
  exact ht

theorem short_filter (n g rj coarse fine : ℕ) (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n) :
    (((primes n g).filter (fun r => r.log2=rj)).filter
      (fun r => cell (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) r=coarse)).filter
        (fun r => cell (2^rj) (fineMesh n) r=fine)=shortPrimes n g rj coarse fine := by
  ext r
  by_cases hr : r ∈ globalPrimes n
  · rw [short_mem_on_global n g rj coarse fine r hD hr]
    simp only [primes,mem_filter,hr,true_and]
    exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,
      fun h => ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩⟩
  · have hnot : r ∉ shortPrimes n g rj coarse fine := fun h => hr (short_mem_global n g rj coarse fine r h)
    simp only [primes,mem_filter,hr,false_and,hnot]

theorem sum_by_cells (n g : ℕ) (hn : 1 ≤ n) (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n)
    (hC : 0 < B33AbsoluteTailScales.primeMesh 1 n) (hF : 0 < fineMesh n) (f : ℕ → ℂ) :
    (∑ r ∈ primes n g,f r)=∑ rj ∈ indices n,
      ∑ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
        ∑ fine ∈ range (4*fineMesh n),∑ r ∈ shortPrimes n g rj coarse fine,f r := by
  have hmap (r : ℕ) (hr : r ∈ primes n g) : r.log2 ∈ indices n := by
    have hglobal := (mem_filter.mp hr).1
    have hri := mem_Ioc.mp (mem_filter.mp hglobal).1
    exact index_mem (mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hri.1,
      hri.2.trans (B33ScaleLoss.U_le hn)⟩)
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro rj hrj
  have hmapC (r : ℕ) (hr : r ∈ (primes n g).filter (fun r => r.log2=rj)) :
      cell (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) r ∈
        range (4*B33AbsoluteTailScales.primeMesh 1 n) :=
    mem_range.mpr (cell_lt hC (upper_of_log (mem_filter.mp hr).2))
  rw [←sum_fiberwise_of_maps_to hmapC]
  apply sum_congr rfl
  intro coarse hc
  have hmapF (r : ℕ) (hr : r ∈ ((primes n g).filter (fun r => r.log2=rj)).filter
      (fun r => cell (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) r=coarse)) :
      cell (2^rj) (fineMesh n) r ∈ range (4*fineMesh n) :=
    mem_range.mpr (cell_lt hF (upper_of_log (mem_filter.mp (mem_filter.mp hr).1).2))
  rw [←sum_fiberwise_of_maps_to hmapF]
  apply sum_congr rfl
  intro fine hf
  rw [short_filter n g rj coarse fine hD]

end
end B33RamarePrimeCells

end

section

namespace B33RamareCellExpansion

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33FineAtCommonRectangle B33ShrunkCellSource B33RamareCellRectangle
open B33RamareWindowLoss B33RamareDivisorRows B33OriginalThinBoundary
open B33RankinGeometrySource B33HighCleanReduction B33MovingBoundaryGrid
open scoped Classical
noncomputable section

def longWeight (n g v : ℕ) : ℂ := if divisorBad (targetD n) (g*v) then 0 else
  (B33GlobalRamare.weight (globalPrimes n) (g*v):ℂ)

theorem longWeight_bound (n g v : ℕ) : ‖longWeight n g v‖ ≤ 1 := by
  unfold longWeight
  split_ifs
  · norm_num
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold B33GlobalRamare.weight; positivity)]
    exact B33WeightedLongCoefficient.ramare_weight_le_one _ _

theorem cofactor_box_sub (n g j k : ℕ) (hn : 1 ≤ n) : cofactorBox n g (mesh n) j k ⊆ Ioc 0 n := by
  have hB : B3 n ≤ n := Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
  intro u hu
  have hI := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1
  exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hI.1,hI.2.trans ((Nat.div_le_self _ _).trans hB)⟩

theorem long_box_sub (n g j k rj fine : ℕ) (hn : 1 ≤ n) (hbox : (j,k) ∈ activeBoxes n) :
    longBox n g j k rj fine ⊆ Ioc 0 n := by
  have hB : B3 n ≤ n := Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
  have hs := endpoint_specs n (j,k) hbox
  intro v hv
  have hI := mem_Ioc.mp hv
  exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hI.1,
    hI.2.trans ((Nat.div_le_self _ _).trans (hs.2.1.trans hB))⟩

theorem cell_as_source (n q e g j k P : ℕ) : B33ShrunkCellSource.cell n q e g j k P=
    ∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) (mesh n) k P,(vonMangoldt p:ℂ)*
      B33RamareDivisorRows.source n g (cofactorBox n g (mesh n) j k)
        (fun u => B33CenteredRectangleKernel.error (B33MixedConductorForm.modulus n q e) (n/g) p (u:ℤ)) := by
  unfold B33ShrunkCellSource.cell B33RamareDivisorRows.source
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  unfold localWeight
  by_cases hb : ¬ divisorBad (targetD n) (g*u)
  · rw [if_pos hb,if_pos hb]
    ring
  · rw [if_neg hb,if_neg hb,mul_zero,zero_mul]

theorem cell_reindex (n q e g j k P : ℕ) (hn : 1 ≤ n) (hgN : g ∣ n) : B33ShrunkCellSource.cell n q e g j k P=
    ∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) (mesh n) k P,(vonMangoldt p:ℂ)*
      ∑ r ∈ B33RamarePrimeCells.primes n g,∑ v ∈ Ioc 0 n,
        if r*v ∈ cofactorBox n g (mesh n) j k ∧ ¬ divisorBad (targetD n) (g*v) then
          primeTerm n (g*(r*v)) r (g*v)*
            B33CenteredRectangleKernel.error (B33MixedConductorForm.modulus n q e) (n/g) p ((r*v:ℕ):ℤ)
        else 0 := by
  rw [cell_as_source]
  apply sum_congr rfl
  intro p hp
  apply congrArg (fun a : ℂ => (vonMangoldt p:ℂ)*a)
  exact source_reindex n g (by omega) hgN _ (cofactor_box_sub n g j k hn) _

theorem retained_sum (n g j k r rj coarse fine : ℕ) (hn : 1 ≤ n) (hg : 0 < g) (hr : 0 < r)
    (hbox : (j,k) ∈ activeBoxes n) (hrj : r.log2=rj)
    (hrc : B33MovingBoundaryGrid.cell (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) r=coarse)
    (hrf : B33MovingBoundaryGrid.cell (2^rj) (fineMesh n) r=fine) (K : ℕ → ℂ) :
    (∑ v ∈ Ioc 0 n,if r*v ∈ cofactorBox n g (mesh n) j k ∧ ¬ divisorBad (targetD n) (g*v)
      then primeTerm n (g*(r*v)) r (g*v)*K v else 0)=
      ∑ v ∈ longBox n g j k rj fine,longWeight n g v*
        (B33HighPrimeLongCoefficient.shortDifference (U n) g
          (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) v:ℂ)*K v := by
  have hs (v : ℕ) := point_factor n g j k r rj coarse fine v hg hr hbox hrj hrc hrf (K v)
  simp_rw [hs]
  rw [←sum_filter]
  have he : (Ioc 0 n).filter (fun v => v ∈ longBox n g j k rj fine)=longBox n g j k rj fine := by
    ext v
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨long_box_sub n g j k rj fine hn hbox h,h⟩⟩
  rw [he]
  apply sum_congr rfl
  intro v hv
  unfold longWeight
  by_cases hb : divisorBad (targetD n) (g*v)
  · rw [if_pos hb]
  · rw [if_neg hb]

end
end B33RamareCellExpansion

end

section

namespace B33OriginalLongCutoff

open Finset B33FineAtCommonRectangle B33MovingBoundaryGrid B33OriginalProductWindow
open scoped Classical
noncomputable section

theorem original_product_cutoff (n q g H j k p r v Y : ℕ) (hg : 0 < g) (hYr : Y ≤ r)
    (hp : includesCell n q p (2^j) H k) (hu : r*v ∈ cofactorBox n g H j k) :
    (p*v)*Y ≤ n/g := by
  have hcell := (mem_filter.mp hu).2
  have hinc : includes n q p (g*(r*v)) := by
    apply inside_of_cell (A:=2^j) (H:=H)
    simpa only [hcell] using hp
  have hh := (exact_product_iff n q p (g*(r*v))).mp hinc
  have hqB : (0:ℤ) ≤ (q:ℤ)*B33FrozenData.B2 n := by positivity
  have hprod : p*(g*(r*v)) ≤ n := by
    have hh' : (p:ℤ)*((g*(r*v):ℕ):ℤ) < n := by omega
    exact_mod_cast hh'.le
  apply (Nat.le_div_iff_mul_le hg).mpr
  calc
    ((p*v)*Y)*g ≤ ((p*v)*r)*g := Nat.mul_le_mul_right g (Nat.mul_le_mul_left (p*v) hYr)
    _ = p*(g*(r*v)) := by ring
    _ ≤ n := hprod

theorem shrunk_product_cutoff (n q g H j k l u rL rR p r v Y : ℕ)
    (hg : 0 < g) (hbox : cofactorBox n 1 H j k=Ioc l u)
    (hrL : 0 < rL) (hrR : 0 < rR) (hr₀ : rL ≤ r) (hr₁ : r ≤ rR) (hYr : Y ≤ r)
    (hp : includesCell n q p (2^j) H k) (hv : v ∈ longInterval l u g rL rR) :
    (p*v)*Y ≤ n/g := by
  exact original_product_cutoff n q g H j k p r v Y hg hYr hp
    (shrunk_in_original_box n g H j k l u rL rR r v hg hbox hrL hrR hr₀ hr₁ hv)

def cutWeight (n g Y : ℕ) (w : ℕ → ℕ → ℂ) (p v : ℕ) : ℂ :=
  if (p*v)*Y ≤ n/g then w p v else 0

theorem cutWeight_bound (n g Y : ℕ) (w : ℕ → ℕ → ℂ) (hw : ∀ p v,‖w p v‖ ≤ 1) :
    ∀ p v,‖cutWeight n g Y w p v‖ ≤ 1 := by
  intro p v
  unfold cutWeight
  split_ifs
  · exact hw p v
  · norm_num

theorem coefficient_support (n g Y U r₀ m : ℕ) (P V : Finset ℕ) (w : ℕ → ℕ → ℂ)
    (h : B33WeightedLongCoefficient.coefficient P V U g r₀ m (cutWeight n g Y w) ≠ 0) : m*Y ≤ n/g := by
  by_contra hnot
  apply h
  unfold B33WeightedLongCoefficient.coefficient
  apply sum_eq_zero
  intro p hp
  by_cases hs : p ∈ P ∧ m/p ∈ V
  · rw [ite_eq_left hs]
    have hmul : p*(m/p)=m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp)
    simp only [cutWeight,hmul,hnot,ite_false,mul_zero]
  · rw [ite_eq_right hs]

end
end B33OriginalLongCutoff

end

section

namespace B33OriginalCellGate

open Finset B33FrozenData B33CenteredMixed B33FrozenGridReduction B33MovingBoundaryGrid
open B33FineAtCommonRectangle B33OriginalThinBoundary B33RamareCellRectangle
open B33RamareShortIntervals B33RamareCellExpansion B33OriginalLongCutoff
open scoped Classical
noncomputable section

def primeSet (n P : ℕ) : Finset ℕ := (largePrimes n).filter (fun p => p ∈ Ico P (2*P))

theorem primeSet_specs (n P p : ℕ) (hp : p ∈ primeSet n P) :
    p ∈ largePrimes n ∧ P ≤ p ∧ p < 2*P ∧ p ≤ n := by
  have hs := mem_filter.mp hp
  have hI := mem_Ico.mp hs.2
  exact ⟨hs.1,hI.1,hI.2,(large_specs hs.1).2.2.2⟩

theorem moving_primes (n q j k P : ℕ) :
    B33DyadicPrimeWindow.primes n q (2^j) (mesh n) k P=
      (primeSet n P).filter (fun p => includesCell n q p (2^j) (mesh n) k) := by
  ext p
  simp only [B33DyadicPrimeWindow.primes,primeSet,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem cutWeight_on_rectangle (n q g j k rj coarse fine p r v : ℕ)
    (hg : 0 < g) (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n)
    (hbox : (j,k) ∈ activeBoxes n) (hr : r ∈ shortPrimes n g rj coarse fine)
    (hp : includesCell n q p (2^j) (mesh n) k)
    (hv : v ∈ longBox n g j k rj fine) (w : ℕ → ℕ → ℂ) :
    cutWeight n g (2^rj) w p v=w p v := by
  have hrGlobal := short_mem_global n g rj coarse fine r hr
  have ht := (short_mem_on_global n g rj coarse fine r hD hrGlobal).mp hr
  have hr₀ : 0 < r := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hrGlobal).1).1
  have hY : 2^rj ≤ r := by rw [←ht.2.1]; exact Nat.log2_self_le hr₀.ne'
  have hcofactor := (rectangle_iff n g j k r rj fine v hg hr₀ hbox ht.2.1 ht.2.2.2).mpr hv
  have hcut := original_product_cutoff n q g (mesh n) j k p r v (2^rj) hg hY hp hcofactor.1
  unfold cutWeight
  rw [if_pos hcut]

theorem residue_common (n e g : ℕ) (hg : B33MixedConductorForm.common n e=g) :
    B33MixedConductorForm.residue n e=n/g := by
  simp only [B33MixedConductorForm.residue,hg]

theorem mangoldt_label_bound (n q e : ℕ) (hn : 1 ≤ n) (hq : q ∈ smallPrimes n) :
    ‖((ArithmeticFunction.vonMangoldt q:ℂ)/(B33RHKernelMain.L n:ℂ))*(ArithmeticFunction.moebius e:ℂ)‖ ≤ 1 := by
  have hL : 0 < B33RHKernelMain.L n := by
    unfold B33RHKernelMain.L
    linarith [Real.log_natCast_nonneg n]
  have hqN : q ≤ n := (small_specs hq).2.2.1.trans (Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)))
  have hΛ := B33ActualSourceLoss.mangoldt_norm_le_log (small_specs hq).1.pos hqN
  have hμ : ‖(ArithmeticFunction.moebius e:ℂ)‖ ≤ 1 := by
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact B33Kernel.moebius_abs_le _
  have hNorm : ‖(B33RHKernelMain.L n:ℂ)‖=B33RHKernelMain.L n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
  rw [norm_mul,norm_div,hNorm]
  have hΛ₁ : ‖(ArithmeticFunction.vonMangoldt q:ℂ)‖/B33RHKernelMain.L n ≤ 1 :=
    (div_le_one hL).mpr hΛ
  exact (mul_le_mul hΛ₁ hμ (norm_nonneg _) zero_le_one).trans_eq (by norm_num)

end
end B33OriginalCellGate

end

section

namespace B33OriginalConductorBlocks

open Finset B33ActualMPBlock B33ActualMPModuli B33ActualModulusGeometry
open B33OriginalDyadicSource B33ActualWindowBlock B33IntervalFourierWeights
open scoped Classical
noncomputable section

local instance period_neZero (n : ℕ) : NeZero (n+1) := ⟨by omega⟩

def conductorLabels (n g ic : ℕ) : Finset (ℕ×ℕ) :=
  (labels n g).filter (fun z => index n z ∈ Ioc (2^ic) (2*(2^ic)))

theorem conductor_image (n g ic : ℕ) :
    moduli n (conductorLabels n g ic) ⊆ Ioc (2^ic) (2*(2^ic)) := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  exact (mem_filter.mp hz).2

theorem physical_conductors (n g r₀ : ℕ) (I P V : Finset ℕ)
    (lam : (ℕ×ℕ) → ℂ) (w : ℕ → ℕ → ℂ) (hn : 1 ≤ n) :
    physicalBlock n g r₀ (labels n g) I P V lam w=
      ∑ ic ∈ indices n,physicalBlock n g r₀ (conductorLabels n g ic) I P V lam w := by
  unfold physicalBlock
  exact sum_by_conductor n g (labels n g) (fun _ h => h)
    (fun z hz => ⟨label_index_gt_one n g z hz,label_index_upper n g hn z hz⟩) _

theorem window_conductors (n g r₀ j k : ℕ) (I P V : Finset ℕ)
    (lam : (ℕ×ℕ) → ℂ) (w : ℕ → ℕ → ℂ) (hn : 1 ≤ n)
    (hP : ∀ p ∈ P,p ≤ n) :
    windowedBlock n g r₀ j k (labels n g) I P V lam w=
      ∑ h : ZMod (n+1),(majorant h:ℂ)*∑ ic ∈ indices n,
        physicalBlock n g r₀ (conductorLabels n g ic) I P V
          (labelWeight n j k lam h) (phaseWeight n h w) := by
  rw [separated n g r₀ j k (labels n g) I P V lam w hP]
  apply sum_congr rfl
  intro h hh
  rw [physical_conductors n g r₀ I P V _ _ hn]

end
end B33OriginalConductorBlocks

end

section

namespace B33OriginalEnergyBudget

open Finset B33WeightedLongCoefficient B33MovingBoundaryMass B33RHKernelMain
open scoped Classical
noncomputable section

def L₂ (n : ℕ) : ℝ := 2+Real.log (n:ℝ)

theorem harmonic_two_scale (n M : ℕ) (hM : 0 < M) (hMn : M ≤ n) :
    (harmonic (2*M):ℝ) ≤ L₂ n := by
  have hM₀ : (0:ℝ) < M := by exact_mod_cast hM
  have hlog := Real.log_le_log hM₀ (Nat.cast_le.mpr hMn)
  have hlog₂ : Real.log 2 ≤ (1:ℝ) := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hh := harmonic_le_one_add_log (2*M)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hM₀.ne'] at hh
  unfold L₂
  linarith only [hh,hlog,hlog₂]

theorem energy_root (n g M r₀ : ℕ) (hg : 0 < g) (hM : 0 < M) (hMn : M ≤ n)
    (P V A : Finset ℕ) (hP : P ⊆ Icc 1 n) (hA : A ⊆ Ioc 0 (2*M))
    (w : ℕ → ℕ → ℂ) (hw : ∀ p v,‖w p v‖ ≤ 1) :
    Real.sqrt (∑ m ∈ A,‖coefficient P V (B33FrozenData.U n) g r₀ m w‖^2) ≤
      4*tau g*Real.sqrt (M:ℝ)*(L₂ n)^9 := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hL₂ : 1 ≤ L₂ n := by unfold L₂; linarith [Real.log_natCast_nonneg n]
  have hLL : L n ≤ L₂ n := by unfold L L₂; linarith
  have hτ : 0 ≤ tau g := by unfold tau; positivity
  have hH : 0 ≤ (harmonic (2*M):ℝ) := B33DivisorMoment.real_harmonic_nonneg _
  have he := coefficient_energy hg P V A hP hA (B33FrozenData.U n) r₀ w hw
  have hE : (∑ m ∈ A,‖coefficient P V (B33FrozenData.U n) g r₀ m w‖^2) ≤
      16*(tau g)^2*(M:ℝ)*(L₂ n)^18 := by
    apply he.trans
    calc
      _  ≤  4*(tau g)^2*(L₂ n)^2*(2*M:ℕ)*(L₂ n)^15 := by
        gcongr
        exact harmonic_two_scale n M hM hMn
      _ = 8*(tau g)^2*(M:ℝ)*(L₂ n)^17 := by push_cast; ring
      _  ≤  16*(tau g)^2*(M:ℝ)*(L₂ n)^18 := by
        have hp : (L₂ n)^17 ≤ (L₂ n)^18 := pow_le_pow_right₀ hL₂ (by norm_num)
        nlinarith only [mul_nonneg (by positivity : 0 ≤ 8*(tau g)^2*(M:ℝ)) (sub_nonneg.mpr hp),
          (by positivity : 0 ≤ 8*(tau g)^2*(M:ℝ)*(L₂ n)^18)]
  apply (Real.sqrt_le_sqrt hE).trans_eq
  rw [show 16*(tau g)^2*(M:ℝ)*(L₂ n)^18=(4*tau g*(L₂ n)^9)^2*(M:ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

end
end B33OriginalEnergyBudget

end

section

namespace B33OriginalFourierCoefficient

open Finset B33FrozenData B33OriginalLongCutoff B33WeightedLongCoefficient
open B33ActualWindowBlock B33ActualMPBlock B33OriginalDyadicSource
open scoped Classical
noncomputable section

theorem phase_cut (n g Y : ℕ) (h : ZMod (n+1)) (w : ℕ → ℕ → ℂ) :
    phaseWeight n h (cutWeight n g Y w)=cutWeight n g Y (phaseWeight n h w) := by
  funext p v
  unfold phaseWeight cutWeight
  split_ifs <;> simp only [zero_mul]

theorem phase_coefficient_support (n g Y r₀ m : ℕ) (P V : Finset ℕ)
    (h : ZMod (n+1)) (w : ℕ → ℕ → ℂ)
    (hc : coefficient P V (U n) g r₀ m (phaseWeight n h (cutWeight n g Y w))≠0) :
    m*Y≤n/g := by
  rw [phase_cut] at hc
  exact coefficient_support n g Y (U n) r₀ m P V _ hc

def activeLong (n g Y r₀ : ℕ) (P V : Finset ℕ) (w : ℕ → ℕ → ℂ) : Finset ℕ :=
  ((P.product V).image (fun a => a.1*a.2)).filter
    (fun m => coefficient P V (U n) g r₀ m (cutWeight n g Y w)≠0)

theorem activeLong_support (n g Y r₀ : ℕ) (P V : Finset ℕ) (w : ℕ → ℕ → ℂ)
    (hY : 1≤Y) (hP : ∀ p ∈ P,0<p) (hV : ∀ v ∈ V,0<v) :
    activeLong n g Y r₀ P V w ⊆ Ioc 0 n := by
  intro m hm
  obtain ⟨hmI,hc⟩ := mem_filter.mp hm
  obtain ⟨a,ha,haM⟩ := mem_image.mp hmI
  have hpv := mem_product.mp ha
  have hm₀ : 0 < m := haM ▸ Nat.mul_pos (hP _ hpv.1) (hV _ hpv.2)
  have hprod := coefficient_support n g Y (U n) r₀ m P V w hc
  have hmY : m≤ m*Y := by simpa only [mul_one] using Nat.mul_le_mul_left m hY
  exact mem_Ioc.mpr ⟨hm₀,hmY.trans (hprod.trans (Nat.div_le_self _ _))⟩

theorem sum_active (n g Y r₀ : ℕ) (P V : Finset ℕ) (w : ℕ → ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ m ∈ (P.product V).image (fun a => a.1*a.2),
      coefficient P V (U n) g r₀ m (cutWeight n g Y w)*F m)=
      ∑ m ∈ activeLong n g Y r₀ P V w,
        coefficient P V (U n) g r₀ m (cutWeight n g Y w)*F m := by
  unfold activeLong
  rw [sum_filter]
  apply sum_congr rfl
  intro m hm
  by_cases hc : coefficient P V (U n) g r₀ m (cutWeight n g Y w)=0
  · simp only [hc,ne_eq,not_true_eq_false,ite_false,zero_mul]
  · rw [if_pos hc]

theorem physical_dyadic (n g Y r₀ : ℕ) (S : Finset (ℕ×ℕ)) (I P V : Finset ℕ)
    (lam : (ℕ×ℕ) → ℂ) (w : ℕ → ℕ → ℂ) (hn : 1≤n) (hY : 1≤Y)
    (hS : ∀ z ∈ S,z.2 ∈ B33CenteredMixed.smallPrimes n ∧
      z.1 ∈ Ioc 0 (U n) ∧ B33MixedConductorForm.common n z.1=g)
    (hP : P ⊆ B33CenteredMixed.largePrimes n) (hV : ∀ v ∈ V,0<v) :
    physicalBlock n g r₀ S I P V lam (cutWeight n g Y w)=
      ∑ im ∈ indices n,∑ m ∈ (activeLong n g Y r₀ P V w).filter (fun m => m ∈ box im),
        coefficient P V (U n) g r₀ m (cutWeight n g Y w)*labelRow n g S I lam m := by
  rw [physical_grouping n g r₀ S I P V lam _ hn hS hP hV,sum_active]
  exact sum_by_dyadic n _ (activeLong_support n g Y r₀ P V w hY
    (fun p hp => (B33FrozenGridReduction.large_specs (hP hp)).1.pos) hV) _

end
end B33OriginalFourierCoefficient

end

section

namespace B33OriginalShortGeometry

open Finset B33FrozenData B33OriginalThinBoundary B33RamareShortIntervals
open B33RamareCellRectangle
open scoped Classical
noncomputable section

theorem short_cutoff (n g rj coarse fine : ℕ)
    (hI : (shortPrimes n g rj coarse fine).Nonempty) :
    Real.exp ((Real.log (2+Real.log (n:ℝ)))^12) ≤ (2^rj:ℕ) := by
  obtain ⟨r,hr⟩ := hI
  have hrG := short_mem_global n g rj coarse fine r hr
  have hlo := (mem_Ioc.mp (mem_filter.mp hrG).1).1
  have hhi := (mem_Ico.mp (mem_filter.mp hr).1).2.trans_le (short_bounds n rj coarse fine).2.1
  have hceil : 2*Real.exp ((Real.log (2+Real.log (n:ℝ)))^12) ≤
      (B33SmoothRankinBudget.smoothCut n:ℝ) := Nat.le_ceil _
  have hloR : (B33SmoothRankinBudget.smoothCut n:ℝ) < r := by exact_mod_cast hlo
  have hhiR : (r:ℝ) < 2*(2^rj:ℕ) := by exact_mod_cast hhi
  linarith only [hceil,hloR,hhiR]

theorem short_scale_upper (n g rj coarse fine : ℕ)
    (hI : (shortPrimes n g rj coarse fine).Nonempty) : (2^rj:ℕ) ≤ U n := by
  obtain ⟨r,hr⟩ := hI
  have hi := mem_Ico.mp (mem_filter.mp hr).1
  have hbounds := short_bounds n rj coarse fine
  have hlo : 2^rj+1 ≤ r := by
    exact (show 2^rj+1 ≤ shortLo n rj coarse fine by
      unfold shortLo
      omega).trans hi.1
  omega

theorem short_window_geometry (n g rj coarse fine : ℕ)
    (hI : (shortPrimes n g rj coarse fine).Nonempty) :
    2^rj+1 ≤ shortLo n rj coarse fine ∧
      shortLo n rj coarse fine ≤ shortHi n rj coarse fine ∧
        shortHi n rj coarse fine ≤ 2*(2^rj)+1 := by
  obtain ⟨r,hr⟩ := hI
  have hi := mem_Ico.mp (mem_filter.mp hr).1
  exact ⟨by unfold shortLo; omega,hi.1.trans hi.2.le,
    (short_bounds n rj coarse fine).2.1.trans (Nat.le_succ _)⟩

end
end B33OriginalShortGeometry

end
