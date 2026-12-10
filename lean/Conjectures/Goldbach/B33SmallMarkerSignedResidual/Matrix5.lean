import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix2
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared17
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared21
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared25
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Mathlib

section

namespace B33HighPrimeGcdRows

open Finset B33HighPrimeModulusGeometry
open scoped Classical
noncomputable section

def pairBox (C : ℕ) : Finset (ℕ×ℕ) := (Ioc C (2*C)).product (Ioc C (2*C))
def fiber (C δ : ℕ) : Finset (ℕ×ℕ) := (pairBox C).filter (fun p => p.1.gcd p.2=δ)
def reduced (C δ : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc (lower C δ) (upper C δ)).product (Icc (lower C δ) (upper C δ))).filter
    (fun r => r.1.Coprime r.2)

theorem sum_gcd_fiber {R : Type*} [AddCommMonoid R] {δ : ℕ} (hδ : 0 < δ)
    (C : ℕ) (F : ℕ×ℕ → R) :
    (∑ p ∈ fiber C δ,F p)=∑ r ∈ reduced C δ,F (δ*r.1,δ*r.2) := by
  apply sum_nbij' (fun p : ℕ×ℕ => (p.1/δ,p.2/δ)) (fun r => (δ*r.1,δ*r.2))
  · intro p hp
    obtain ⟨hpB,hg⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hpB
    have hd₁ : δ ∣ p.1 := hg ▸ Nat.gcd_dvd_left p.1 p.2
    have hd₂ : δ ∣ p.2 := hg ▸ Nat.gcd_dvd_right p.1 p.2
    have hc := Nat.coprime_div_gcd_div_gcd (show 0 < p.1.gcd p.2 by omega)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact (quotient_interval hδ C _).mp (by simpa only [Nat.mul_div_cancel' hd₁] using hp₁)
    · exact (quotient_interval hδ C _).mp (by simpa only [Nat.mul_div_cancel' hd₂] using hp₂)
    · simpa only [hg] using hc
  · intro r hr
    obtain ⟨hrB,hcop⟩ := mem_filter.mp hr
    obtain ⟨hr₁,hr₂⟩ := mem_product.mp hrB
    have hg : (δ*r.1).gcd (δ*r.2)=δ := by
      rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one]
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨(quotient_interval hδ C _).mpr hr₁,(quotient_interval hδ C _).mpr hr₂⟩,hg⟩
  · intro p hp
    have hg := (mem_filter.mp hp).2
    exact Prod.ext (Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_left p.1 p.2))
      (Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_right p.1 p.2))
  · intro r hr
    exact Prod.ext (Nat.mul_div_cancel_left r.1 hδ) (Nat.mul_div_cancel_left r.2 hδ)
  · intro p hp
    have hg := (mem_filter.mp hp).2
    rw [Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_left p.1 p.2),
      Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_right p.1 p.2)]

theorem sum_all_fibers {R : Type*} [AddCommMonoid R] (C : ℕ) (hC : 0 < C)
    (F : ℕ×ℕ → R) :
    (∑ p ∈ pairBox C,F p)=
      ∑ δ ∈ Icc 1 (2*C),∑ r ∈ reduced C δ,F (δ*r.1,δ*r.2) := by
  have hmap (p : ℕ×ℕ) (hp : p ∈ pairBox C) : p.1.gcd p.2 ∈ Icc 1 (2*C) := by
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    have hp₁₀ := hC.trans (mem_Ioc.mp hp₁).1
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hp₁₀,
      (Nat.le_of_dvd hp₁₀ (Nat.gcd_dvd_left p.1 p.2)).trans (mem_Ioc.mp hp₁).2⟩
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro δ hδ
  exact sum_gcd_fiber (mem_Icc.mp hδ).1 C F

end
end B33HighPrimeGcdRows

end

section

namespace B33HighPrimeGlobalLayers

open Finset B33HighPrimeHitExpansion B33HighPrimePairCompatibility B33HighPrimeGcdRows
open B33HighPrimeModulusGeometry B33HighPrimeLayerSource
open scoped Classical
noncomputable section

theorem reduced_layer (C δ a : ℕ) (hδ : 0 < δ) (I : Finset ℕ) (lam : ℕ → ℂ)
    (hl : ∀ c ∈ Ioc C (2*C),lam c ≠ 0 → a.Coprime c) (M : ℝ) (hM : 0 < M) :
    (∑ r ∈ reduced C δ,lam (δ*r.1)*star (lam (δ*r.2))*offPair I a (δ*r.1) (δ*r.2) M hM)=
      physicalLayer (B33HighPrimePrimePairRows.pairs I δ) δ (lower C δ) (length C δ) a
        (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r)) (fun r => star (lam (δ*r))) M hM := by
  unfold physicalLayer
  rw [sum_interval C δ (fun r₁ => ∑ r ∈ Icc (lower C δ) (upper C δ),
    ∑ z ∈ B33HighPrimePrimePairRows.pairs I δ,lam (δ*r₁)*star (lam (δ*r))*
      (if r₁.Coprime r then B33HighPrimeWeightedPair.physicalPair δ r₁ r a z M hM else 0))]
  simp only [reduced,sum_filter,product_eq_sprod,sum_product]
  apply sum_congr rfl
  intro r₁ hr₁
  apply sum_congr rfl
  intro r₂ hr₂
  by_cases hc : r₁.Coprime r₂
  · simp only [if_pos hc]
    rw [weighted_pair_project (dvd_mul_right δ r₁) (dvd_mul_right δ r₂)
      (lam (δ*r₁)) (star (lam (δ*r₂)))
      (hl (δ*r₁) ((quotient_interval hδ C r₁).mpr hr₁)) I M hM]
    apply sum_congr rfl
    intro z hz
    rw [physicalPair_eq]
  · simp only [if_neg hc,mul_zero,sum_const_zero]

theorem quadratic_layers (C a : ℕ) (hC : 0 < C) (I : Finset ℕ) (lam : ℕ → ℂ)
    (hl : ∀ c ∈ Ioc C (2*C),lam c ≠ 0 → a.Coprime c) (M : ℝ) (hM : 0 < M) :
    quadratic (Ioc C (2*C)) I lam a M hM=
      diagonal (Ioc C (2*C)) I lam a M hM+
        ∑ δ ∈ Icc 1 (2*C),
          physicalLayer (B33HighPrimePrimePairRows.pairs I δ) δ (lower C δ) (length C δ) a
            (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r))
              (fun r => star (lam (δ*r))) M hM := by
  rw [quadratic_split]
  apply congrArg (fun z : ℂ => diagonal (Ioc C (2*C)) I lam a M hM+z)
  have hsum := sum_all_fibers C hC (fun p => lam p.1*star (lam p.2)*offPair I a p.1 p.2 M hM)
  rw [pairBox,product_eq_sprod,sum_product] at hsum
  rw [hsum]
  apply sum_congr rfl
  intro δ hδ
  exact reduced_layer C δ a (mem_Icc.mp hδ).1 I lam hl M hM

end
end B33HighPrimeGlobalLayers

end

section

namespace B33HighPrimeGlobalPoisson

open Finset B33HighPrimeHitExpansion B33HighPrimeGlobalLayers
open B33HighPrimeModulusGeometry B33HighPrimeLayerSource B33HighPrimePrimePairRows
open B33HighPrimeColoredRows B33HighPrimeColorSource
open B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def zeroTotal (C a : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ δ ∈ Icc 1 (2*C),
    zeroLayer (pairs I δ) δ (lower C δ) (length C δ) a (Icc (lower C δ) (upper C δ))
      (fun r => lam (δ*r)) (fun r => star (lam (δ*r))) M hM

def nonzeroTotal (C a : ℕ) (H : ℕ → ℕ) (I : Finset ℕ) (lam : ℕ → ℂ)
    (M : ℝ) (s : ℤ) : ℂ :=
  ∑ δ ∈ Icc 1 (2*C),((M/((δ:ℝ)*(lower C δ:ℝ)^2):ℝ):ℂ)*
    rawSource (pairs I δ) (H δ) a δ (lower C δ) (lower C δ) (length C δ)
      (Icc (lower C δ) (upper C δ)) M (𝓕 primeWindow) (quotient δ) s
        (fun r => lam (δ*r)) (fun r => star (lam (δ*r)))

def tailTotal (C a : ℕ) (H : ℕ → ℕ) (I : Finset ℕ) (lam : ℕ → ℂ)
    (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ δ ∈ Icc 1 (2*C),
    tailLayer (pairs I δ) δ (lower C δ) (length C δ) a (H δ)
      (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r))
        (fun r => star (lam (δ*r))) M hM

theorem quadratic_split (C a Y : ℕ) (hC : 0 < C) (I : Finset ℕ)
    (hI : I ⊆ B33HighPrimeColoredRows.primes a Y) (lam : ℕ → ℂ)
    (hl : ∀ c ∈ Ioc C (2*C),lam c ≠ 0 → a.Coprime c ∧ Squarefree c)
    (H : ℕ → ℕ) (M : ℝ) (hM : 0 < M) :
    quadratic (Ioc C (2*C)) I lam a M hM=
      diagonal (Ioc C (2*C)) I lam a M hM+zeroTotal C a I lam M hM+
        nonzeroTotal C a H I lam M 1+nonzeroTotal C a H I lam M (-1)+
          tailTotal C a H I lam M hM := by
  rw [quadratic_layers C a hC I lam (fun c hc h => (hl c hc h).1) M hM]
  have hlayer (δ : ℕ) (hδ : δ ∈ Icc 1 (2*C)) :
      physicalLayer (pairs I δ) δ (lower C δ) (length C δ) a
        (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r))
          (fun r => star (lam (δ*r))) M hM=
      zeroLayer (pairs I δ) δ (lower C δ) (length C δ) a
        (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r))
          (fun r => star (lam (δ*r))) M hM+
      ((M/((δ:ℝ)*(lower C δ:ℝ)^2):ℝ):ℂ)*
        (rawSource (pairs I δ) (H δ) a δ (lower C δ) (lower C δ) (length C δ)
          (Icc (lower C δ) (upper C δ)) M (𝓕 primeWindow) (quotient δ) 1
            (fun r => lam (δ*r)) (fun r => star (lam (δ*r)))+
         rawSource (pairs I δ) (H δ) a δ (lower C δ) (lower C δ) (length C δ)
          (Icc (lower C δ) (upper C δ)) M (𝓕 primeWindow) (quotient δ) (-1)
            (fun r => lam (δ*r)) (fun r => star (lam (δ*r))))+
      tailLayer (pairs I δ) δ (lower C δ) (length C δ) a (H δ)
        (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r))
          (fun r => star (lam (δ*r))) M hM := by
    have hδ₀ := (mem_Icc.mp hδ).1
    have hl₁ : ∀ j ∈ range (length C δ),lam (δ*(lower C δ+j)) ≠ 0 →
        a.Coprime (δ*(lower C δ+j)) := by
      intro j hj hjl
      have hr : lower C δ+j ∈ Icc (lower C δ) (upper C δ) := by
        have := length_identity C δ
        have := mem_range.mp hj
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      exact (hl _ ((quotient_interval hδ₀ C _).mpr hr) hjl).1
    have hl₂ : ∀ r ∈ Icc (lower C δ) (upper C δ),star (lam (δ*r)) ≠ 0 →
        a.Coprime (δ*r) ∧ δ.Coprime r := by
      intro r hr hrl
      have hrl' : lam (δ*r) ≠ 0 := fun he => hrl (by rw [he,star_zero])
      have hh := hl _ ((quotient_interval hδ₀ C _).mpr hr) hrl'
      exact ⟨hh.1,Nat.coprime_of_squarefree_mul hh.2⟩
    exact layer_split (pairs I δ) δ (lower C δ) (lower C δ) (length C δ) a (H δ)
      (Icc (lower C δ) (upper C δ)) (fun r => lam (δ*r)) (fun r => star (lam (δ*r)))
      M hM hδ₀ (lower_pos C δ) (lower_pos C δ)
      (fun r hr => (lower_pos C δ).trans_le (mem_Icc.mp hr).1)
      hl₁ hl₂ (quotient δ) (metadata hδ₀ I hI)
  rw [sum_congr rfl hlayer]
  simp only [mul_add,sum_add_distrib,zeroTotal,nonzeroTotal,tailTotal]
  ring

end
end B33HighPrimeGlobalPoisson

end

section

namespace B33HighPrimeSourceBudget

open B33HighPrimeColoredSourceBound B33HighPrimeSmooth B33HighPrimeBudgetGeometry
open B33HighPrimeNonzeroAggregate B33HighPrimeParameterCaps B33UniformDivisorCap
open scoped SchwartzMap
noncomputable section

theorem zero_component (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) {δ R P T : ℕ} (hδ : 0 < δ) (hR : 0 < R)
    (hP : P ≤ R) (hT : T ≤ 2*R) (Y H : ℕ) :
    (M/((δ:ℝ)*(R:ℝ)^2))^2*(16*(P:ℝ)*T*(harmonic T:ℝ)^3)*zeroBound Φ Y H P T ≤
      256*M^2/(δ:ℝ)^2*(harmonic T:ℝ)^3*(bound0 Φ)^2*(H:ℝ)*(Y:ℝ)^2*
        (divisorCap (H*Y):ℝ) := by
  have hδ₀ : (δ:ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hR₀ : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hRr : (0:ℝ)<R := by exact_mod_cast hR
  have hPr : (P:ℝ) ≤ R := by exact_mod_cast hP
  have hTr : (T:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast hT
  let K := 64*M^2/(δ:ℝ)^2*(harmonic T:ℝ)^3*(bound0 Φ)^2*(H:ℝ)*(Y:ℝ)^2*
    (divisorCap (H*Y):ℝ)
  have hK : 0 ≤ K := by
    have := B33DivisorMoment.real_harmonic_nonneg T
    dsimp only [K]
    positivity
  calc
    _ = K*((P:ℝ)*T/(R:ℝ)^2)^2 := by
      unfold zeroBound
      dsimp only [K]
      field_simp [hδ₀,hR₀]
      <;> ring
    _ ≤ K*4 := mul_le_mul_of_nonneg_left
      (zero_ratio (Nat.cast_nonneg P) (Nat.cast_nonneg T) hRr hPr hTr) hK
    _ = _ := by dsimp only [K]; ring

theorem nonzero_component (Φ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 ≤ M)
    {δ R P T : ℕ} (hδ : 0 < δ) (hR : 0 < R) (hP : P ≤ R) (hT : T ≤ 2*R)
    (a Y H : ℕ) :
    (M/((δ:ℝ)*(R:ℝ)^2))^2*(16*(P:ℝ)*T*(harmonic T:ℝ)^3)*nonzeroBound Φ M a δ Y R H P T ≤
      3072*M^2/(δ:ℝ)^2*(harmonic T:ℝ)^3*modulusCost Y T*
        explicitCost Φ M a δ Y R H P*(divisorCap (16*a*H*Y^3):ℝ)*
          (H:ℝ)^2*(Y:ℝ)^5/Real.sqrt R := by
  have hδ₀ : (δ:ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hR₀ : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hRr : (0:ℝ)<R := by exact_mod_cast hR
  have hPr : (P:ℝ) ≤ R := by exact_mod_cast hP
  have hTr : (T:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast hT
  let K := 384*M^2/(δ:ℝ)^2*(harmonic T:ℝ)^3*modulusCost Y T*
    explicitCost Φ M a δ Y R H P*(divisorCap (16*a*H*Y^3):ℝ)*(H:ℝ)^2*(Y:ℝ)^5
  have hK : 0 ≤ K := by
    have := B33DivisorMoment.real_harmonic_nonneg T
    have := modulusCost_nonneg Y T
    have hB₀ : 0 ≤ bound0 Φ := apply_nonneg _ _
    have hB₁ : 0 ≤ bound1 Φ := apply_nonneg _ _
    dsimp only [K]
    unfold explicitCost
    positivity
  calc
    _ = K*((P:ℝ)*(T:ℝ)^2*Real.sqrt T/(R:ℝ)^4) := by
      unfold nonzeroBound
      dsimp only [K]
      field_simp [hδ₀,hR₀]
      <;> ring
    _ ≤ K*(8/Real.sqrt R) := mul_le_mul_of_nonneg_left
      (nonzero_ratio (Nat.cast_nonneg P) (Nat.cast_nonneg T) hRr hPr hTr) hK
    _ = _ := by dsimp only [K]; ring

end
end B33HighPrimeSourceBudget

end

section

namespace B33HighPrimeLayerBounds

open Finset B33HighPrimeModulusGeometry B33HighPrimeColorSource B33HighPrimeColoredRows
open B33HighPrimePrimePairRows B33HighPrimeSourceBudget B33HighPrimeSmooth
open B33HighPrimeParameterCaps B33HighPrimeNonzeroAggregate B33UniformDivisorCap
open B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def layerTerm (C δ a H : ℕ) (I : Finset ℕ) (lam : ℕ → ℂ) (M : ℝ) (s : ℤ) : ℂ :=
  ((M/((δ:ℝ)*(lower C δ:ℝ)^2):ℝ):ℂ)*
    rawSource (pairs I δ) H a δ (lower C δ) (lower C δ) (length C δ)
      (Icc (lower C δ) (upper C δ)) M (𝓕 primeWindow) (quotient δ) s
        (fun r => lam (δ*r)) (fun r => star (lam (δ*r)))

theorem layer_squared {C δ a Y : ℕ} (ha : 0 < a) (hY : 0 < Y) (hδ : 0 < δ)
    (I : Finset ℕ) (hI : I ⊆ primes a Y) (H : ℕ) (hH : H < Y^2)
    (lam : ℕ → ℂ) (hl : ∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1)
    (M : ℝ) (hM : 0 ≤ M) (s : ℤ) (hs : s.natAbs=1) :
    ‖layerTerm C δ a H I lam M s‖^2 ≤
      256*M^2/(δ:ℝ)^2*(harmonic (upper C δ):ℝ)^3*(bound0 (𝓕 primeWindow))^2*
        (H:ℝ)*(Y:ℝ)^2*(divisorCap (H*Y):ℝ)+
      3072*M^2/(δ:ℝ)^2*(harmonic (upper C δ):ℝ)^3*modulusCost Y (upper C δ)*
        explicitCost (𝓕 primeWindow) M a δ Y (lower C δ) H (length C δ)*
          (divisorCap (16*a*H*Y^3):ℝ)*(H:ℝ)^2*(Y:ℝ)^5/Real.sqrt (lower C δ) := by
  let R := lower C δ
  let P := length C δ
  let T := upper C δ
  have hR : 0 < R := lower_pos C δ
  have hP : P ≤ R := length_le_lower hδ C
  have hT : T ≤ 2*R := upper_le_twice_lower hδ C
  have hraw := raw_source_squared_bound ha hY hδ hR H hH (pairs I δ) (by
    intro z hz
    obtain ⟨hzI,hne,hmod⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hzI
    exact ⟨hI h₁,hI h₂,hne,hmod⟩) R P T le_rfl hP (Icc R T) Subset.rfl
      (𝓕 primeWindow) M hM s hs (fun r => lam (δ*r)) (fun r => star (lam (δ*r)))
      (by
        intro j hj
        have hr : R+j ∈ Icc R T := by
          have := length_identity C δ
          have := mem_range.mp hj
          exact mem_Icc.mpr ⟨by omega,by dsimp only [R,P,T] at *; omega⟩
        exact hl _ ((quotient_interval hδ C _).mpr hr))
      (by
        intro r hr
        rw [norm_star]
        exact hl _ ((quotient_interval hδ C _).mpr hr))
  have hpref : ‖((M/((δ:ℝ)*(R:ℝ)^2):ℝ):ℂ)‖^2=(M/((δ:ℝ)*(R:ℝ)^2))^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = (M/((δ:ℝ)*(R:ℝ)^2))^2*
        ‖rawSource (pairs I δ) H a δ R R P (Icc R T) M (𝓕 primeWindow) (quotient δ) s
          (fun r => lam (δ*r)) (fun r => star (lam (δ*r)))‖^2 := by
      rw [layerTerm,norm_mul,mul_pow,hpref]
    _ ≤ (M/((δ:ℝ)*(R:ℝ)^2))^2*((16*(P:ℝ)*T*(harmonic T:ℝ)^3)*
        (B33HighPrimeColoredSourceBound.zeroBound (𝓕 primeWindow) Y H P T+
          B33HighPrimeColoredSourceBound.nonzeroBound (𝓕 primeWindow) M a δ Y R H P T)) :=
      mul_le_mul_of_nonneg_left hraw (sq_nonneg _)
    _ = (M/((δ:ℝ)*(R:ℝ)^2))^2*(16*(P:ℝ)*T*(harmonic T:ℝ)^3)*
          B33HighPrimeColoredSourceBound.zeroBound (𝓕 primeWindow) Y H P T+
        (M/((δ:ℝ)*(R:ℝ)^2))^2*(16*(P:ℝ)*T*(harmonic T:ℝ)^3)*
          B33HighPrimeColoredSourceBound.nonzeroBound (𝓕 primeWindow) M a δ Y R H P T := by ring
    _ ≤ _ := add_le_add
      (zero_component (𝓕 primeWindow) M hδ hR hP hT Y H)
      (nonzero_component (𝓕 primeWindow) M hM hδ hR hP hT a Y H)

end
end B33HighPrimeLayerBounds

end

section

namespace B33HighPrimeNonzeroScale

open B33HighPrimeModulusGeometry B33HighPrimeCutoffScale B33HighPrimePowerBudget
noncomputable section

theorem cutoff_weil_mass {M Cut B : ℝ} (hM : 0 < M) (hCut : 0 ≤ Cut) (hB : 0 < B)
    (C δ Y : ℕ) (hC : 0 < C) (hδ : 0 < δ) (hY : 0 < Y) (hδY : δ ≤ Y)
    (hCX : (C:ℝ) ≤ Real.sqrt (M*Y)*B) (hYX : (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*B) :
    (cutoff M Cut δ (upper C δ):ℝ)^2*(Y:ℝ)/Real.sqrt (lower C δ) ≤
      16*Cut^2*(M*Y)^(-1/60:ℝ)*B^7 := by
  have hCr : (0:ℝ)<C := by exact_mod_cast hC
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hRr : (0:ℝ)<(lower C δ:ℝ) := by exact_mod_cast lower_pos C δ
  have hδ₁ : (1:ℝ) ≤ δ := by exact_mod_cast hδ
  have hsingle : (cutoff M Cut δ (upper C δ):ℝ) ≤ 4*Cut*(C:ℝ)^2/M :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hδ₁).trans (cutoff_global hM hCut C δ)
  have hmass := cutoff_mass (Nat.cast_nonneg (cutoff M Cut δ (upper C δ))) hCr hYr hRr hM
    (show 0 ≤ 4*Cut by positivity) hsingle (B33HighPrimeBudgetGeometry.lower_scale hδ hδY C)
  have hc : (C:ℝ)^(7/2:ℝ)=(C:ℝ)^3*Real.sqrt C := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_add hCr]
    norm_num
  have hy : (Y:ℝ)^(7/2:ℝ)=(Y:ℝ)^3*Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_add hYr]
    norm_num
  calc
    _ ≤ (4*Cut)^2*(C:ℝ)^3*Real.sqrt C*(Y:ℝ)*Real.sqrt Y/M^2 := hmass
    _ = 16*Cut^2*((C:ℝ)^(7/2:ℝ)*(Y:ℝ)^(7/2:ℝ)/(M*Y)^2) := by
      rw [hc,hy]
      field_simp [hM.ne',hYr.ne']
      <;> ring
    _ ≤ 16*Cut^2*((M*Y)^(-1/60:ℝ)*B^7) :=
      mul_le_mul_of_nonneg_left
        (nonzero_scale (mul_pos hM hYr) hCr.le hYr.le hB hCX hYX) (by positivity)
    _ = _ := by ring

end
end B33HighPrimeNonzeroScale

end

section

namespace B33TruncSiegelWalfisz

open Finset ArithmeticFunction B33ResidueMultiples
open B33TrueShift (trunc)
open scoped Classical ArithmeticFunction.zeta
noncomputable section

def reducedDivisor (g t : ℕ) : ℕ := t/(t.gcd g)

private theorem reduced_pos {g t : ℕ} (ht : 0<t) : 0<reducedDivisor g t :=
  Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_left t g)) (Nat.gcd_pos_of_pos_left g ht)

private theorem reduced_dvd {g t u : ℕ} (ht : 0<t) :
    reducedDivisor g t ∣ u ↔ t ∣ g*u := by
  let h := t.gcd g
  have hh : 0<h := Nat.gcd_pos_of_pos_left g ht
  have hcop : (t/h).Coprime (g/h) := Nat.coprime_div_gcd_div_gcd hh
  have htEq : h*(t/h)=t := Nat.mul_div_cancel' (Nat.gcd_dvd_left t g)
  have hgEq : h*(g/h)=g := Nat.mul_div_cancel' (Nat.gcd_dvd_right t g)
  have he : g*u=h*((g/h)*u) := by rw [←mul_assoc,hgEq]
  change t/h ∣ u ↔ _
  calc
    _ ↔ t/h ∣ (g/h)*u := ⟨fun h => h.trans (dvd_mul_left _ _),hcop.dvd_of_dvd_mul_left⟩
    _ ↔ h*(t/h) ∣ h*((g/h)*u) := (Nat.mul_dvd_mul_iff_left hh).symm
    _ ↔ _ := by rw [htEq,←he]

private theorem dvd_natAbs {t : ℕ} {u : ℤ} : (t:ℤ)∣u ↔ t∣u.natAbs := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

private theorem coprime_indicator {d : ℕ} (hd : 0<d) (u : ℕ) :
    (∑ s ∈ d.divisors,if s∣u then (moebius s:ℝ) else 0)=if u.Coprime d then 1 else 0 := by
  have hg : u.gcd d≠0 := Nat.gcd_ne_zero_right hd.ne'
  rw [←sum_filter,show d.divisors.filter (fun s => s∣u)=(u.gcd d).divisors by
    ext s
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hd.ne',hg,and_comm]]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (u.gcd d))
    (coe_moebius_mul_coe_zeta (R:=ℝ))
  rw [coe_mul_zeta_apply] at h
  simp only [intCoe_apply] at h
  rw [h,ArithmeticFunction.one_apply]

def classWeight {c : ℕ} (l h : ℤ) (g U d : ℕ) (a : ZMod c) : ℝ :=
  ∑ u ∈ (Ioc l h).filter (fun (u : ℤ) => (u:ZMod c)=a ∧ u.natAbs.Coprime d),trunc U ((g:ℤ)*u)

private theorem expansion {c : ℕ} (l h : ℤ) (g U d : ℕ) (hd : 0<d) (a : ZMod c) :
    classWeight l h g U d a =
      ∑ t ∈ Ioc 0 U,(moebius t:ℝ)*
        ∑ s ∈ d.divisors,(moebius s:ℝ)*(classCount l h ((reducedDivisor g t).lcm s) a:ℝ) := by
  let I := Ioc l h
  let E := Ioc 0 U
  have htrunc (u : ℤ) :
      trunc U ((g:ℤ)*u) = ∑ t ∈ E,if (reducedDivisor g t:ℤ)∣u then (moebius t:ℝ) else 0 := by
    unfold trunc
    apply sum_congr rfl
    intro t ht
    have he : (reducedDivisor g t:ℤ)∣u ↔ (t:ℤ)∣(g:ℤ)*u := by
      rw [dvd_natAbs,dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast]
      exact reduced_dvd (mem_Ioc.mp ht).1
    simp only [he]
  have hlcm (u : ℤ) (t s : ℕ) :
      (((reducedDivisor g t).lcm s:ℕ):ℤ)∣u ↔ (reducedDivisor g t:ℤ)∣u ∧ (s:ℤ)∣u := by
    simp only [dvd_natAbs,Nat.lcm_dvd_iff]
  have hinner (u : ℤ) (t : ℕ) :
      (∑ s ∈ d.divisors,(moebius s:ℝ)*
        (if (((reducedDivisor g t).lcm s:ℕ):ℤ)∣u ∧ (u:ZMod c)=a then 1 else 0)) =
      if (reducedDivisor g t:ℤ)∣u ∧ (u:ZMod c)=a then
        (if u.natAbs.Coprime d then 1 else 0) else 0 := by
    simp_rw [hlcm]
    by_cases ht : (reducedDivisor g t:ℤ)∣u <;> by_cases hu : (u:ZMod c)=a
    · simp only [ht,hu,true_and,and_true,ite_true]
      simpa only [dvd_natAbs,mul_ite,mul_zero,mul_one] using coprime_indicator hd u.natAbs
    · simp [hu,ht]
    · simp [hu,ht]
    · simp [hu,ht]
  have hpoint (u : ℤ) :
      (if (u:ZMod c)=a ∧ u.natAbs.Coprime d then trunc U ((g:ℤ)*u) else 0) =
        ∑ t ∈ E,(moebius t:ℝ)*∑ s ∈ d.divisors,(moebius s:ℝ)*
          (if (((reducedDivisor g t).lcm s:ℕ):ℤ)∣u ∧ (u:ZMod c)=a then 1 else 0) := by
    simp_rw [hinner,htrunc]
    by_cases ha : (u:ZMod c)=a <;> by_cases hcop : u.natAbs.Coprime d
    · simp only [ha,true_and,and_true]
      simp_rw [ite_eq_left hcop,mul_ite,mul_one,mul_zero]
    · simp [ha,hcop]
    · simp [ha]
    · simp [ha]
  have hcount (t : ℕ) (s : ℕ) :
      (∑ u ∈ I,if (((reducedDivisor g t).lcm s:ℕ):ℤ)∣u ∧ (u:ZMod c)=a then (1:ℝ) else 0) =
        (classCount l h ((reducedDivisor g t).lcm s) a:ℝ) := by
    unfold classCount
    rw [←sum_filter,card_eq_sum_ones,Nat.cast_sum]
    simp [I]
  unfold classWeight
  simp_rw [sum_filter,hpoint,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp_rw [←mul_assoc,←mul_sum]
  exact congrArg (fun x : ℝ => ((moebius t:ℝ)*(moebius s:ℝ))*x) (hcount t s)

theorem classWeight_sub_le {c : ℕ} [NeZero c] (l h : ℤ) (g U d : ℕ) (hd : 0<d)
    {a b : ZMod c} (ha : IsUnit a) (hb : IsUnit b) :
    |classWeight l h g U d a-classWeight l h g U d b| ≤
      2*(U:ℝ)*(d.divisors.card:ℝ) := by
  rw [expansion l h g U d hd a,expansion l h g U d hd b,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _t ∈ Ioc 0 U,2*(d.divisors.card:ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [←mul_sub,abs_mul,←sum_sub_distrib]
      have hi :
          |∑ s ∈ d.divisors,((moebius s:ℝ)*(classCount l h ((reducedDivisor g t).lcm s) a:ℝ)-
            (moebius s:ℝ)*(classCount l h ((reducedDivisor g t).lcm s) b:ℝ))|≤2*(d.divisors.card:ℝ) := by
        apply (abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ _s ∈ d.divisors,(2:ℝ) := by
            apply sum_le_sum
            intro s hs
            rw [←mul_sub,abs_mul]
            have hh := classCount_sub_le (show 0<(reducedDivisor g t).lcm s from
              Nat.lcm_pos (reduced_pos (mem_Ioc.mp ht).1) (Nat.pos_of_mem_divisors hs)) l h ha hb
            simpa only [one_mul] using mul_le_mul (B33Kernel.moebius_abs_le s) hh (abs_nonneg _) zero_le_one
          _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
      simpa only [one_mul] using mul_le_mul (B33Kernel.moebius_abs_le t) hi (abs_nonneg _) zero_le_one
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,tsub_zero]; ring

def unitMass {c : ℕ} (l h : ℤ) (g U d : ℕ) : ℝ :=
  ∑ u ∈ (Ioc l h).filter (fun u => u.natAbs.Coprime (d*c)),trunc U ((g:ℤ)*u)

private theorem sum_units {c : ℕ} [NeZero c] {l h : ℤ} (hl : 0≤l)
    (g U d : ℕ) :
    (∑ a : (ZMod c)ˣ,classWeight l h g U d (a:ZMod c)) = unitMass (c:=c) l h g U d := by
  unfold classWeight unitMass
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  have hcast : (u.natAbs:ZMod c)=(u:ZMod c) := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg
      (hl.trans (mem_Ioc.mp hu).1.le)]
  have hunit : IsUnit (u:ZMod c) ↔ u.natAbs.Coprime c := by
    rw [←hcast,ZMod.isUnit_iff_coprime]
  simp only [Nat.coprime_mul_iff_right,←hunit]
  by_cases hd : u.natAbs.Coprime d
  · by_cases hc : IsUnit (u:ZMod c)
    · let a : (ZMod c)ˣ := hc.unit
      have ha : (a:ZMod c)=(u:ZMod c) := hc.unit_spec
      rw [sum_eq_single a]
      · simp [hc,ha]
      · intro b hb hne
        have hneq : (u:ZMod c)≠(b:ZMod c) := fun he => hne (Units.ext (he.symm.trans ha.symm))
        simp [hneq]
      · intro hne
        exact (hne (mem_univ a)).elim
    · rw [ite_eq_right (show ¬(u.natAbs.Coprime d ∧ IsUnit (u:ZMod c)) from fun hh => hc hh.2)]
      apply sum_eq_zero
      intro b hb
      have hneq : (u:ZMod c)≠(b:ZMod c) := fun hh => hc (hh.symm ▸ b.isUnit)
      simp [hneq]
  · simp [hd]

theorem classWeight_centered_le {c : ℕ} [NeZero c] {l h : ℤ} (hl : 0≤l) (g U d : ℕ)
    (hd : 0<d) {a : ZMod c} (ha : IsUnit a) :
    |classWeight l h g U d a-unitMass (c:=c) l h g U d/(c.totient:ℝ)|≤
      2*(U:ℝ)*(d.divisors.card:ℝ) := by
  have hc : (0:ℝ)<c.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos c)
  have hcard : ((univ : Finset (ZMod c)ˣ).card:ℝ)=(c.totient:ℝ) := by
    rw [card_univ,ZMod.card_units_eq_totient]
  have hmean :
      classWeight l h g U d a-unitMass (c:=c) l h g U d/(c.totient:ℝ) =
        (∑ b : (ZMod c)ˣ,(classWeight l h g U d a-classWeight l h g U d (b:ZMod c)))/
          (c.totient:ℝ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hcard,sum_units hl]
    field_simp
  rw [hmean,abs_div,abs_of_pos hc]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ ∑ b : (ZMod c)ˣ,|classWeight l h g U d a-classWeight l h g U d (b:ZMod c)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : (ZMod c)ˣ,2*(U:ℝ)*(d.divisors.card:ℝ) :=
      sum_le_sum (fun b _ => classWeight_sub_le l h g U d hd ha b.isUnit)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hcard,mul_comm]

end
end B33TruncSiegelWalfisz

end

section

namespace B33HighPrimeUnitCenter

open Finset B33TruncSiegelWalfisz B33HighPrimeFirstZero
open scoped Classical
noncomputable section

theorem sum_positive_int {R : Type*} [AddCommMonoid R] (P : ℕ) (F : ℤ → R) :
    (∑ j ∈ range P,F ((j:ℤ)+1))=∑ m ∈ Ioc (0:ℤ) P,F m := by
  apply sum_nbij' (fun j : ℕ => (j:ℤ)+1) (fun m : ℤ => m.toNat-1)
  · intro j hj
    have := mem_range.mp hj
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    exact mem_range.mpr (by omega)
  · intro j hj
    omega
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    omega
  · intro j hj
    rfl

theorem trunc_one (m : ℤ) : B33TrueShift.trunc 1 m=1 := by
  have hI : Ioc (0:ℕ) 1={1} := by decide
  simp [B33TrueShift.trunc,hI]

def center {c : ℕ} (d : ℕ) (target : ZMod c) (m : ℕ) : ℝ :=
  (if (m:ZMod c)=target ∧ m.Coprime d then 1 else 0)-
    (if m.Coprime (c*d) then 1 else 0)/(c.totient:ℝ)

theorem prefix_bound {c : ℕ} [NeZero c] (d P : ℕ) (hd : 0 < d)
    {target : ZMod c} (ht : IsUnit target) :
    |∑ j ∈ range P,center d target (j+1)| ≤ 2*(d.divisors.card:ℝ) := by
  have h := classWeight_centered_le (c:=c) (l:=0) (h:=(P:ℤ))
    (by norm_num) 1 1 d hd ht
  have hab (j : ℕ) : ((j:ℤ)+1).natAbs=j+1 := by omega
  have hclass : classWeight 0 (P:ℤ) 1 1 d target=
      ∑ j ∈ range P,if ((j+1:ℕ):ZMod c)=target ∧ (j+1).Coprime d then (1:ℝ) else 0 := by
    unfold classWeight
    rw [sum_filter,←sum_positive_int]
    simp only [trunc_one,hab,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Nat.cast_add,Nat.cast_one]
  have hmass : unitMass (c:=c) 0 (P:ℤ) 1 1 d=
      ∑ j ∈ range P,if (j+1).Coprime (c*d) then (1:ℝ) else 0 := by
    unfold unitMass
    rw [sum_filter,←sum_positive_int]
    simp only [trunc_one,hab,mul_comm d c]
  rw [hclass,hmass] at h
  simpa only [center,sum_sub_distrib,←sum_div,Nat.cast_one,mul_one] using h

theorem weighted_bound {c : ℕ} [NeZero c] (d P : ℕ) (hd : 0 < d)
    {target : ZMod c} (ht : IsUnit target) (w : ℕ → ℂ) :
    ‖∑ j ∈ range P,w j*(center d target (j+1):ℂ)‖ ≤
      (2*(d.divisors.card:ℝ))*(‖w (P-1)‖+
        ∑ j ∈ range (P-1),‖w (j+1)-w j‖) := by
  apply B33MovingWindow.weighted_prefix
  intro j hj
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact prefix_bound d j hd ht

theorem center_eq_kernel {c a n : ℕ} [NeZero c] (d m : ℕ)
    (ha : a.Coprime c) (hn : n.Coprime c) :
    (center d ((a:ZMod c)*(n:ZMod c)⁻¹) m:ℂ)=
      if m.Coprime d then kernel c a m n else 0 := by
  have hhit : ((m:ZMod c)=(a:ZMod c)*(n:ZMod c)⁻¹) ↔ m*n ≡ a [MOD c] := by
    rw [B33DispersionPairing.match_inverse_class hn,←ZMod.natCast_eq_natCast_iff]
    simp only [B33DispersionPairing.inverseClass,ZMod.natCast_zmod_val]
  have hmean : (m*n).Coprime c ↔ m.Coprime c := by
    rw [Nat.coprime_mul_iff_left,and_iff_left hn]
  unfold center kernel
  rw [hit_eq]
  simp only [B33FinePairFactor.hit,B33HighPrimeDispersion.mean,hhit,hmean,
    Nat.coprime_mul_iff_right,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_zero]
  split_ifs <;> simp_all [one_div]

theorem actual_kernel_bound {c a n : ℕ} [NeZero c] (d P : ℕ) (hd : 0 < d)
    (ha : a.Coprime c) (hn : n.Coprime c) (w : ℕ → ℂ) :
    ‖∑ j ∈ range P,w j*(if (j+1).Coprime d then kernel c a (j+1) n else 0)‖ ≤
      (2*(d.divisors.card:ℝ))*(‖w (P-1)‖+
        ∑ j ∈ range (P-1),‖w (j+1)-w j‖) := by
  have ht : IsUnit ((a:ZMod c)*(n:ZMod c)⁻¹) :=
    ((ZMod.isUnit_iff_coprime a c).2 ha).mul
      (IsUnit.of_mul_eq_one (n:ZMod c)
        (ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime n c).2 hn)))
  simpa only [center_eq_kernel d _ ha hn] using weighted_bound d P hd ht w

end
end B33HighPrimeUnitCenter

end

section

namespace B33HighPrimeMeanError

open Finset B33HighPrimeSmooth B33HighPrimeUnitCenter B33HighPrimeFirstZero
open scoped Classical SchwartzMap
noncomputable section

def windowCost (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (P : ℕ) : ℝ :=
  bound0 ψ+(P:ℝ)/M*bound1 ψ

theorem window_variation (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) (P : ℕ) :
    ‖ψ ((1+((P-1:ℕ):ℝ))/M)‖+
      (∑ j ∈ range (P-1),‖ψ ((1+((j+1:ℕ):ℝ))/M)-ψ ((1+(j:ℝ))/M)‖) ≤
        windowCost ψ M P := by
  let f : ℝ → ℂ := fun x => ψ (x/M)
  let f' : ℝ → ℂ := fun x => M⁻¹ • deriv ψ (x/M)
  have hB : 0 ≤ bound1 ψ := apply_nonneg _ _
  have hf (x : ℝ) : HasDerivAt f (f' x) x := by
    convert! (ψ.hasDerivAt (x/M)).scomp x ((hasDerivAt_id x).div_const M) using 1 <;>
      simp only [f,f',one_div,Function.comp_def,id_eq]
  have hd (x : ℝ) : ‖f' x‖ ≤ bound1 ψ/M := by
    dsimp only [f']
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)]
    exact (mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℂ ψ) (x/M))
      (inv_nonneg.mpr hM.le)).trans_eq (by dsimp only [bound1]; ring)
  exact B33C1Variation.endpoint_variation f f' 1 P hM hB
    (fun x hx => hf x) (fun x hx => hd x)
    (SchwartzMap.norm_le_seminorm ℝ ψ _)

theorem weighted_kernel (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M)
    {c a n : ℕ} [NeZero c] (d P : ℕ) (hd : 0 < d)
    (ha : a.Coprime c) (hn : n.Coprime c) :
    ‖∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*
      (if (j+1).Coprime d then kernel c a (j+1) n else 0)‖ ≤
        2*(d.divisors.card:ℝ)*windowCost ψ M P := by
  apply (actual_kernel_bound d P hd ha hn (fun j => ψ ((1+(j:ℝ))/M))).trans
  exact mul_le_mul_of_nonneg_left (window_variation ψ M hM P) (by positivity)

def unitCenter (c m : ℕ) : ℝ :=
  (if m.Coprime c then 1 else 0)-(c.totient:ℝ)/c

theorem unit_prefix_bound (c P : ℕ) (hc : 0 < c) :
    |∑ j ∈ range P,unitCenter c (j+1)| ≤ (c.divisors.card:ℝ) := by
  have h := B33CoprimeProgressionCount.count_error 0 (P:ℤ) (r:=1) (c:=c)
    (by norm_num) hc (Nat.coprime_one_left c)
  have hab (j : ℕ) : ((j:ℤ)+1).natAbs=j+1 := by omega
  have hcount : (B33CoprimeProgressionCount.count 0 (P:ℤ) 1 c:ℝ)=
      ∑ j ∈ range P,if (j+1).Coprime c then (1:ℝ) else 0 := by
    unfold B33CoprimeProgressionCount.count
    rw [card_eq_sum_ones,Nat.cast_sum]
    simp only [Nat.cast_one,sum_filter,one_dvd,true_and]
    rw [←sum_positive_int]
    simp only [hab]
  rw [hcount] at h
  simpa only [unitCenter,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,
    B33CoprimeProgressionCount.span,Int.cast_natCast,Int.cast_zero,sub_zero,
    max_eq_left (Nat.cast_nonneg P),Nat.cast_one,one_mul,mul_div_assoc] using h

theorem weighted_unit (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M)
    (c P : ℕ) (hc : 0 < c) :
    ‖∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*(unitCenter c (j+1):ℂ)‖ ≤
      (c.divisors.card:ℝ)*windowCost ψ M P := by
  have hz (j : ℕ) (hj : j ≤ P) :
      ‖∑ k ∈ range j,(unitCenter c (k+1):ℂ)‖ ≤ (c.divisors.card:ℝ) := by
    rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact unit_prefix_bound c j hc
  exact (B33MovingWindow.weighted_prefix (fun j => (unitCenter c (j+1):ℂ))
    (fun j => ψ ((1+(j:ℝ))/M)) P (c.divisors.card:ℝ) hz).trans
      (mul_le_mul_of_nonneg_left (window_variation ψ M hM P) (by positivity))

end
end B33HighPrimeMeanError

end

section

namespace B33HighPrimeMeanRows

open Finset B33HighPrimeDispersion B33HighPrimeFirstZero B33HighPrimeMeanError
open B33HighPrimeSmooth
open scoped Classical SchwartzMap
noncomputable section

theorem kernel_swap (c a m n : ℕ) : kernel c a m n=kernel c a n m := by
  simp only [kernel,B33HighPrimeDispersion.hit,B33HighPrimeDispersion.mean,mul_comm]

theorem kernel_zero_short {c a n : ℕ} (ha : a.Coprime c) (hn : ¬n.Coprime c)
    (m : ℕ) : kernel c a m n=0 := by
  rw [kernel_swap]
  exact kernel_zero_of_nonunit ha hn

theorem mean_factor (c m n : ℕ) :
    mean c m n=(if m.Coprime c then (1:ℂ) else 0)*
      (if n.Coprime c then (c.totient:ℂ)⁻¹ else 0) := by
  simp only [mean,Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

def primeMass (I : Finset ℕ) (beta : ℕ → ℂ) (c : ℕ) : ℂ :=
  ∑ n ∈ I,if n.Coprime c then beta n else 0

theorem meanRow_eq (C I : Finset ℕ) (lam beta : ℕ → ℂ) (m : ℕ) :
    meanRow C I lam beta m=
      ∑ c ∈ C,lam c*(primeMass I beta c/(c.totient:ℂ))*
        (if m.Coprime c then (1:ℂ) else 0) := by
  unfold meanRow primeMass
  apply sum_congr rfl
  intro c hc
  have hpoint (n : ℕ) : beta n*mean c m n=
      (if n.Coprime c then beta n else 0)*(c.totient:ℂ)⁻¹*
        (if m.Coprime c then (1:ℂ) else 0) := by
    rw [mean_factor]
    split_ifs <;> simp_all <;> ring
  simp_rw [hpoint]
  rw [←sum_mul,←sum_mul]
  ring

theorem primeMass_norm (I : Finset ℕ) (beta : ℕ → ℂ)
    (hb : ∀ n ∈ I,‖beta n‖ ≤ 1) (c : ℕ) :
    ‖primeMass I beta c‖ ≤ (I.card:ℝ) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ I,(1:ℝ) := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · exact hb n hn
      · simp
    _ = _ := by simp

def mixed (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (P : ℕ) (C I : Finset ℕ)
    (lam beta : ℕ → ℂ) (a : ℕ) : ℂ :=
  ∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*
    sourceRow C I lam beta (a:ℤ) (j+1)*star (meanRow C I lam beta (j+1))

theorem mixed_expansion (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (P : ℕ) (C I : Finset ℕ)
    (lam beta : ℕ → ℂ) (a : ℕ) :
    mixed ψ M P C I lam beta a=
      ∑ c ∈ C,∑ d ∈ C,lam c*star (lam d*(primeMass I beta d/(d.totient:ℂ)))*
        ∑ n ∈ I,beta n*∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*
          (if (j+1).Coprime d then kernel c a (j+1) n else 0) := by
  unfold mixed
  have hsource (m : ℕ) : sourceRow C I lam beta (a:ℤ) m=
      ∑ c ∈ C,lam c*∑ n ∈ I,beta n*kernel c a m n := rfl
  simp_rw [meanRow_eq,hsource,star_sum,star_mul]
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro j hj
  split_ifs <;> simp_all <;> ring

theorem mixed_bound (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) (P : ℕ)
    (C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℕ)
    (hC : ∀ c ∈ C,0 < c ∧ a.Coprime c)
    (hl : ∀ c ∈ C,‖lam c‖ ≤ 1) (hb : ∀ n ∈ I,‖beta n‖ ≤ 1) :
    ‖mixed ψ M P C I lam beta a‖ ≤
      2*windowCost ψ M P*(I.card:ℝ)^2*(C.card:ℝ)*
        ∑ d ∈ C,(d.divisors.card:ℝ)/(d.totient:ℝ) := by
  have hW : 0 ≤ windowCost ψ M P := by
    unfold windowCost bound0 bound1
    positivity
  have hinner (c : ℕ) (hc : c ∈ C) (d : ℕ) (hd : d ∈ C) :
      ‖∑ n ∈ I,beta n*∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*
        (if (j+1).Coprime d then kernel c a (j+1) n else 0)‖ ≤
          (I.card:ℝ)*(2*(d.divisors.card:ℝ)*windowCost ψ M P) := by
    letI : NeZero c := ⟨(hC c hc).1.ne'⟩
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ I,2*(d.divisors.card:ℝ)*windowCost ψ M P := by
        apply sum_le_sum
        intro n hn
        rw [norm_mul]
        have hk : ‖∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*
            (if (j+1).Coprime d then kernel c a (j+1) n else 0)‖ ≤
              2*(d.divisors.card:ℝ)*windowCost ψ M P := by
          by_cases hnc : n.Coprime c
          · exact weighted_kernel ψ M hM d P (hC d hd).1 (hC c hc).2 hnc
          · simp only [kernel_zero_short (hC c hc).2 hnc,ite_self,mul_zero,sum_const_zero,norm_zero]
            positivity
        exact (mul_le_mul (hb n hn) hk (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp
  rw [mixed_expansion]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ c ∈ C,∑ d ∈ C,
        2*windowCost ψ M P*(I.card:ℝ)^2*((d.divisors.card:ℝ)/(d.totient:ℝ)) := by
      apply sum_le_sum
      intro c hc
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      have hφ : 0 ≤ (d.totient:ℝ) := Nat.cast_nonneg _
      have hcoeff : ‖lam c*star (lam d*(primeMass I beta d/(d.totient:ℂ)))‖ ≤
          (I.card:ℝ)/(d.totient:ℝ) := by
        rw [norm_mul,norm_star,norm_mul,norm_div,Complex.norm_natCast]
        have hmass := div_le_div_of_nonneg_right (primeMass_norm I beta hb d) hφ
        have hd' := (mul_le_mul (hl d hd) hmass (by positivity) zero_le_one).trans_eq (one_mul _)
        exact (mul_le_mul (hl c hc) hd' (by positivity) zero_le_one).trans_eq (one_mul _)
      rw [norm_mul]
      exact (mul_le_mul hcoeff (hinner c hc d hd) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [←mul_sum,sum_const,nsmul_eq_mul]; ring

end
end B33HighPrimeMeanRows

end

section

namespace B33HighPrimeMeanPeriod

open Finset B33HighPrimeDispersion B33HighPrimeMeanRows B33HighPrimeMeanError
open B33HighPrimeFirstZero
open scoped Classical SchwartzMap
noncomputable section

theorem coprime_lcm (m c d : ℕ) :
    m.Coprime (c.lcm d) ↔ m.Coprime c ∧ m.Coprime d := by
  constructor
  · intro h
    exact ⟨h.coprime_dvd_right (Nat.dvd_lcm_left c d),
      h.coprime_dvd_right (Nat.dvd_lcm_right c d)⟩
  · intro h
    exact (h.1.mul_right h.2).coprime_dvd_right (Nat.lcm_dvd_mul c d)

theorem mean_pair {c d n k : ℕ} (hn : n.Coprime c) (hk : k.Coprime d) (m : ℕ) :
    mean c m n*star (mean d m k)=
      (if m.Coprime (c.lcm d) then (1:ℂ) else 0)/
        ((c.totient:ℂ)*d.totient) := by
  simp only [mean_factor,if_pos hn,if_pos hk,star_mul,star_inv,star_natCast,coprime_lcm]
  split_ifs <;> simp_all [div_eq_mul_inv,mul_inv_rev] <;> ring

def pairDensity (c d : ℕ) : ℂ :=
  (((c.lcm d).totient:ℂ)/(c.lcm d:ℂ))/((c.totient:ℂ)*d.totient)

theorem mean_pair_centered {c d n k : ℕ} (hn : n.Coprime c) (hk : k.Coprime d) (m : ℕ) :
    mean c m n*star (mean d m k)-pairDensity c d=
      (unitCenter (c.lcm d) m:ℂ)/((c.totient:ℂ)*d.totient) := by
  rw [mean_pair hn hk]
  unfold pairDensity unitCenter
  split_ifs <;> simp_all [Complex.ofReal_sub,Complex.ofReal_div] <;> ring

theorem weighted_mean_pair (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) (P : ℕ)
    {c d n k : ℕ} (hc : 0 < c) (hd : 0 < d) (hn : n.Coprime c) (hk : k.Coprime d) :
    ‖(∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*mean c (j+1) n*star (mean d (j+1) k))-
      (∑ j ∈ range P,ψ ((1+(j:ℝ))/M))*pairDensity c d‖ ≤
        ((c.lcm d).divisors.card:ℝ)/((c.totient:ℝ)*d.totient)*windowCost ψ M P := by
  have he :
      (∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*mean c (j+1) n*star (mean d (j+1) k))-
        (∑ j ∈ range P,ψ ((1+(j:ℝ))/M))*pairDensity c d=
      (∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*(unitCenter (c.lcm d) (j+1):ℂ))/
        ((c.totient:ℂ)*d.totient) := by
    rw [sum_mul,←sum_sub_distrib,sum_div]
    apply sum_congr rfl
    intro j hj
    rw [show ψ ((1+(j:ℝ))/M)*mean c (j+1) n*star (mean d (j+1) k)-
        ψ ((1+(j:ℝ))/M)*pairDensity c d=
      ψ ((1+(j:ℝ))/M)*(mean c (j+1) n*star (mean d (j+1) k)-pairDensity c d) by ring,
      mean_pair_centered hn hk]
    ring
  rw [he,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (weighted_unit ψ M hM (c.lcm d) P (Nat.lcm_pos hc hd))
    (by positivity)).trans_eq (by ring)

theorem pairDensity_eq {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    pairDensity c d=1/((c.lcm d:ℂ)*(c.gcd d).totient) := by
  have hφc : (c.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hc).ne'
  have hφd : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  have hL : (c.lcm d:ℂ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hc hd).ne'
  have hδ : ((c.gcd d).totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left d hc)).ne'
  have htot : ((c.gcd d).totient:ℂ)*((c.lcm d).totient:ℂ)=(c.totient:ℂ)*d.totient := by
    exact_mod_cast B33SharedZeroFrequency.totient_gcd_lcm hc (e:=d)
  unfold pairDensity
  field_simp [hφc,hφd,hL,hδ]
  exact (mul_comm _ _).trans htot

theorem pair_period_split {a c d n k : ℕ} [NeZero c] [NeZero d]
    [NeZero (c.lcm d)] (ha : a.Coprime (c.lcm d)) (hn : n.Coprime c) (hk : k.Coprime d) :
    pairPeriod a c d n k=
      (if n ≡ k [MOD c.gcd d] then (1:ℂ) else 0)/(c.lcm d:ℂ)-pairDensity c d := by
  rw [pair_period ha hn hk,pairDensity_eq (NeZero.pos c) (NeZero.pos d)]
  ring

theorem actual_primeMass (a c lo hi : ℕ) :
    primeMass (B33PrimeWindowGRH.primeWindow a lo hi) (fun _ => (1:ℂ)) c=
      ((B33HighPrimePrimeFibers.maskedPrimes a c lo hi).card:ℂ) := by
  have hset : (B33PrimeWindowGRH.primeWindow a lo hi).filter (fun n => n.Coprime c)=
      B33HighPrimePrimeFibers.maskedPrimes a c lo hi := by
    ext n
    simp only [B33PrimeWindowGRH.primeWindow,B33HighPrimePrimeFibers.maskedPrimes,
      mem_filter,Nat.coprime_mul_iff_right]
    tauto
  unfold primeMass
  rw [←sum_filter,hset]
  simp

end
end B33HighPrimeMeanPeriod

end

section

namespace B33HighPrimeMeanMass

open Finset B33DivisorHarmonicBudget B33HighPrimeMeanRows B33HighPrimeMeanError
open scoped Classical SchwartzMap
noncomputable section

theorem lcm_divisor_card (c d : ℕ) :
    (c.lcm d).divisors.card ≤ c.divisors.card*d.divisors.card := by
  let S := c.divisors.product d.divisors
  let f := fun ij : ℕ×ℕ => ij.1*ij.2
  have hsub : (c.lcm d).divisors ⊆ S.image f := by
    intro k hk
    obtain ⟨hdiv,hL⟩ := Nat.mem_divisors.mp hk
    have hc : c ≠ 0 := fun h => hL (by simp [h])
    have hd : d ≠ 0 := fun h => hL (by simp [h])
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (hdiv.trans (Nat.lcm_dvd_mul c d))
    exact mem_image.mpr ⟨(u,v),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu,hc⟩,Nat.mem_divisors.mpr ⟨hv,hd⟩⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (card_product _ _).le)

theorem divisor_totient_mass (C : Finset ℕ) (T : ℕ) (hC : C ⊆ Ioc 0 T) :
    (∑ d ∈ C,(d.divisors.card:ℝ)/(d.totient:ℝ)) ≤ (harmonic T:ℝ)^16 := by
  apply (sum_le_sum (g:=fun d : ℕ => (d.divisors.card:ℝ)^2/(d.totient:ℝ)) ?_).trans
    ((sum_le_sum_of_subset_of_nonneg hC (by intros; positivity)).trans (totient_harmonic T))
  intro d hd
  have hd₀ := (mem_Ioc.mp (hC hd)).1
  have hτN : 1 ≤ d.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hd₀.ne'⟩⟩
  have hτ : (1:ℝ) ≤ d.divisors.card := by exact_mod_cast hτN
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith

theorem lcm_totient_mass (C : Finset ℕ) (T : ℕ) (hC : C ⊆ Ioc 0 T) :
    (∑ c ∈ C,∑ d ∈ C,((c.lcm d).divisors.card:ℝ)/((c.totient:ℝ)*d.totient)) ≤
      (harmonic T:ℝ)^32 := by
  calc
    _ ≤ ∑ c ∈ C,∑ d ∈ C,
        ((c.divisors.card:ℝ)/(c.totient:ℝ))*((d.divisors.card:ℝ)/(d.totient:ℝ)) := by
      apply sum_le_sum
      intro c hc
      apply sum_le_sum
      intro d hd
      have h := div_le_div_of_nonneg_right
        (show ((c.lcm d).divisors.card:ℝ) ≤ (c.divisors.card:ℝ)*d.divisors.card by
          exact_mod_cast lcm_divisor_card c d) (by positivity : (0:ℝ) ≤ c.totient*d.totient)
      exact h.trans_eq (by ring)
    _ = (∑ c ∈ C,(c.divisors.card:ℝ)/(c.totient:ℝ))^2 := by
      rw [pow_two,sum_mul_sum]
    _ ≤ ((harmonic T:ℝ)^16)^2 := pow_le_pow_left₀ (by positivity) (divisor_totient_mass C T hC) 2
    _ = _ := by ring

theorem mixed_log_bound (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) (P T : ℕ)
    (C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℕ)
    (hC : C ⊆ Ioc 0 T) (ha : ∀ c ∈ C,a.Coprime c)
    (hl : ∀ c ∈ C,‖lam c‖ ≤ 1) (hb : ∀ n ∈ I,‖beta n‖ ≤ 1) :
    ‖mixed ψ M P C I lam beta a‖ ≤
      2*windowCost ψ M P*(I.card:ℝ)^2*(C.card:ℝ)*(harmonic T:ℝ)^16 := by
  have hpos : ∀ c ∈ C,0 < c ∧ a.Coprime c :=
    fun c hc => ⟨(mem_Ioc.mp (hC hc)).1,ha c hc⟩
  apply (mixed_bound ψ M hM P C I lam beta a hpos hl hb).trans
  apply mul_le_mul_of_nonneg_left (divisor_totient_mass C T hC)
  unfold windowCost B33HighPrimeSmooth.bound0 B33HighPrimeSmooth.bound1
  positivity

end
end B33HighPrimeMeanMass

end

section

namespace B33HighPrimeMeanTotal

open Finset B33HighPrimeDispersion B33HighPrimeMeanRows B33HighPrimeMeanError
open B33HighPrimeMeanPeriod B33HighPrimeMeanMass
open scoped Classical SchwartzMap
noncomputable section

def coefficient (I : Finset ℕ) (lam beta : ℕ → ℂ) (c : ℕ) : ℂ :=
  lam c*primeMass I beta c

theorem meanRow_compressed (C I : Finset ℕ) (lam beta : ℕ → ℂ) (m : ℕ) :
    meanRow C I lam beta m=∑ c ∈ C,coefficient I lam beta c*mean c m 1 := by
  rw [meanRow_eq]
  apply sum_congr rfl
  intro c hc
  simp only [coefficient,mean,Nat.mul_one]
  split_ifs <;> simp_all <;> ring

def quadratic (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (P : ℕ) (C I : Finset ℕ)
    (lam beta : ℕ → ℂ) : ℂ :=
  ∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*meanRow C I lam beta (j+1)*
    star (meanRow C I lam beta (j+1))

def principal (C I : Finset ℕ) (lam beta : ℕ → ℂ) : ℂ :=
  ∑ d ∈ C,∑ c ∈ C,coefficient I lam beta c*star (coefficient I lam beta d)*pairDensity c d

theorem quadratic_expansion (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (P : ℕ) (C I : Finset ℕ)
    (lam beta : ℕ → ℂ) :
    quadratic ψ M P C I lam beta=
      ∑ d ∈ C,∑ c ∈ C,coefficient I lam beta c*star (coefficient I lam beta d)*
        ∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*mean c (j+1) 1*star (mean d (j+1) 1) := by
  unfold quadratic
  simp_rw [meanRow_compressed,star_sum,star_mul]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro j hj
  ring

theorem error_expansion (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (P : ℕ) (C I : Finset ℕ)
    (lam beta : ℕ → ℂ) :
    quadratic ψ M P C I lam beta-(∑ j ∈ range P,ψ ((1+(j:ℝ))/M))*principal C I lam beta=
      ∑ d ∈ C,∑ c ∈ C,coefficient I lam beta c*star (coefficient I lam beta d)*
        ((∑ j ∈ range P,ψ ((1+(j:ℝ))/M)*mean c (j+1) 1*star (mean d (j+1) 1))-
          (∑ j ∈ range P,ψ ((1+(j:ℝ))/M))*pairDensity c d) := by
  rw [quadratic_expansion]
  unfold principal
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro c hc
  ring

theorem quadratic_error_bound (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) (P T : ℕ)
    (C I : Finset ℕ) (lam beta : ℕ → ℂ) (hC : C ⊆ Ioc 0 T)
    (hl : ∀ c ∈ C,‖lam c‖ ≤ 1) (hb : ∀ n ∈ I,‖beta n‖ ≤ 1) :
    ‖quadratic ψ M P C I lam beta-(∑ j ∈ range P,ψ ((1+(j:ℝ))/M))*principal C I lam beta‖ ≤
      (I.card:ℝ)^2*windowCost ψ M P*(harmonic T:ℝ)^32 := by
  have hW : 0 ≤ windowCost ψ M P := by
    unfold windowCost B33HighPrimeSmooth.bound0 B33HighPrimeSmooth.bound1
    positivity
  have hf (c : ℕ) (hc : c ∈ C) : ‖coefficient I lam beta c‖ ≤ (I.card:ℝ) := by
    rw [coefficient,norm_mul]
    exact (mul_le_mul (hl c hc) (primeMass_norm I beta hb c) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [error_expansion]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ C,∑ c ∈ C,(I.card:ℝ)^2*windowCost ψ M P*
        (((c.lcm d).divisors.card:ℝ)/((c.totient:ℝ)*d.totient)) := by
      apply sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro c hc
      have hcoeff : ‖coefficient I lam beta c*star (coefficient I lam beta d)‖ ≤ (I.card:ℝ)^2 := by
        rw [norm_mul,norm_star,pow_two]
        exact mul_le_mul (hf c hc) (hf d hd) (norm_nonneg _) (by positivity)
      rw [norm_mul]
      exact (mul_le_mul hcoeff
        (weighted_mean_pair ψ M hM P (mem_Ioc.mp (hC hc)).1 (mem_Ioc.mp (hC hd)).1
          (Nat.coprime_one_left c) (Nat.coprime_one_left d)) (norm_nonneg _) (sq_nonneg _)).trans_eq
        (by ring)
    _ = (I.card:ℝ)^2*windowCost ψ M P*
        ∑ c ∈ C,∑ d ∈ C,((c.lcm d).divisors.card:ℝ)/((c.totient:ℝ)*d.totient) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (lcm_totient_mass C T hC) (by positivity)

theorem principal_actual_primes (a lo hi : ℕ) (C : Finset ℕ) (lam : ℕ → ℂ)
    (hC : ∀ c ∈ C,0 < c) :
    principal C (B33PrimeWindowGRH.primeWindow a lo hi) lam (fun _ => 1)=
      ∑ d ∈ C,∑ c ∈ C,lam c*star (lam d)*
        ((B33HighPrimePrimeFibers.maskedPrimes a c lo hi).card:ℂ)*
        ((B33HighPrimePrimeFibers.maskedPrimes a d lo hi).card:ℂ)/
          ((c.lcm d:ℂ)*(c.gcd d).totient) := by
  unfold principal coefficient
  simp_rw [actual_primeMass,star_mul,star_natCast]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro c hc
  rw [pairDensity_eq (hC c hc) (hC d hd)]
  ring

end
end B33HighPrimeMeanTotal

end

section

namespace B33HighPrimePoissonError

open B33SchwartzPair B33FourierDecay
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem uniform_nonzero_mass (f : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0 < C ∧ ∀ a : ℝ,0 < a →
      Summable (fun h : ℤ => if h=0 then 0 else sample f a h) ∧ nonzeroMass f a ≤ C := by
  obtain ⟨K,hK,hb⟩ := sampling_bounds f
  refine ⟨2*K,by positivity,?_⟩
  intro a ha
  obtain ⟨hfull,hnon,hfullB,hnonB,hzero⟩ := hb a ha
  refine ⟨hnon,?_⟩
  by_cases ha₁ : a ≤ 1
  · have hle : nonzeroMass f a ≤ ∑' h : ℤ,sample f a h := by
      apply hnon.tsum_le_tsum _ hfull
      intro h
      by_cases hh : h=0
      · simp only [hh,ite_true]
        unfold sample
        positivity
      · simp only [if_neg hh,le_refl]
    exact (hle.trans hfullB).trans (by nlinarith)
  · have haa : 1 ≤ a^2 := by nlinarith
    exact (hnonB.trans (div_le_self hK.le haa)).trans (by linarith)

def remainderTerm (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) (q : ℝ)
    (phase : ℤ → ℂ) (h : ℤ) : ℂ :=
  if h=0 then 0 else B33ProgressionPoisson.frequency (B33WindowDilation.window ψ M hM) q h*phase h

theorem nonzero_frequency_bound (ψ : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0 < C ∧ ∀ (M q : ℝ) (hM : 0 < M) (phase : ℤ → ℂ),0 < q →
      (∀ h,‖phase h‖ ≤ 1) → Summable (remainderTerm ψ M hM q phase) ∧
        ‖∑' h : ℤ,remainderTerm ψ M hM q phase h‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := uniform_nonzero_mass (𝓕 ψ)
  refine ⟨C,hC,?_⟩
  intro M q hM phase hq hphase
  obtain ⟨hs,hB⟩ := hb (M/q) (div_pos hM hq)
  have hdom (h : ℤ) : ‖remainderTerm ψ M hM q phase h‖ ≤
      if h=0 then 0 else sample (𝓕 ψ) (M/q) h := by
    unfold remainderTerm
    by_cases hh : h=0
    · simp only [if_pos hh,norm_zero,le_refl]
    · rw [if_neg hh,if_neg hh,B33WindowDilation.frequency_window,norm_mul,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hM hq)]
      exact (mul_le_mul_of_nonneg_left (hphase h)
        (mul_nonneg (div_nonneg hM.le hq.le) (norm_nonneg _))).trans_eq (mul_one _)
  refine ⟨Summable.of_norm_bounded hs hdom,?_⟩
  exact (tsum_of_norm_bounded hs.hasSum hdom).trans hB

theorem progression_error (ψ : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0 < C ∧ ∀ (M q r : ℝ) (hM : 0 < M),0 < q →
      ‖(∑' n : ℤ,B33WindowDilation.window ψ M hM (r+q*(n:ℝ)))-
        ((M/q:ℝ):ℂ)*(𝓕 ψ) 0‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := nonzero_frequency_bound ψ
  refine ⟨C,hC,?_⟩
  intro M q r hM hq
  let phase := fun h : ℤ => fourier h (↑(r/q):UnitAddCircle)
  have hphase (h : ℤ) : ‖phase h‖ ≤ 1 := by
    letI : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
    exact (ContinuousMap.norm_coe_le_norm _ _).trans_eq (fourier_norm h)
  have hz : q⁻¹ • (𝓕 (B33WindowDilation.window ψ M hM)) 0=
      ((M/q:ℝ):ℂ)*(𝓕 ψ) 0 := by
    simpa only [B33ProgressionPoisson.frequency,Int.cast_zero,zero_div,mul_zero] using
      B33WindowDilation.frequency_window ψ M hM q 0
  rw [B33ProgressionPoisson.progression_split _ r q hq,hz,add_sub_cancel_left]
  exact (hb M q hM phase hq hphase).2

end
end B33HighPrimePoissonError

end

section

namespace B33HighPrimeWindowMass

open Finset B33NatPairPoisson B33PositivePrimeWindow B33WindowDilation
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def positiveMass (M : ℝ) : ℂ :=
  ∑ j ∈ range ⌈4*M⌉₊,primeWindow ((1+(j:ℝ))/M)

theorem positiveMass_eq (M : ℝ) (hM : 0 < M) :
    positiveMass M=∑' m : ℤ,window primeWindow M hM (m:ℝ) := by
  have hz : window primeWindow M hM 0=0 := scaled_zero_nonpos hM le_rfl
  have hsum := finite_window_sum M hM (fun _ => (1:ℂ))
  simp only [mul_one] at hsum
  rw [primeRange,←Nat.range_succ_eq_Icc_zero,sum_range_succ'] at hsum
  simp only [Nat.cast_zero,hz,add_zero] at hsum
  have hnat := B33ActualFirstPoisson.nat_to_int_prime_window M hM (fun _ => (1:ℂ))
  simp only [mul_one] at hnat
  have hwindow : positiveMass M=
      ∑ j ∈ range ⌈4*M⌉₊,window primeWindow M hM ((j+1:ℕ):ℝ) := by
    unfold positiveMass
    simp only [window_apply,Nat.cast_add,Nat.cast_one,add_comm]
  exact hwindow.trans (hsum.trans hnat)

theorem positiveMass_error :
    ∃ C : ℝ,0 < C ∧ ∀ (M : ℝ) (hM : 0 < M),
      ‖positiveMass M-(M:ℂ)*(𝓕 primeWindow) 0‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := B33HighPrimePoissonError.progression_error primeWindow
  refine ⟨C,hC,?_⟩
  intro M hM
  rw [positiveMass_eq M hM]
  simpa only [zero_add,one_mul,div_one] using hb M 1 0 hM zero_lt_one

end
end B33HighPrimeWindowMass

end

section

namespace B33HighPrimeMeanIntegral

open Finset B33HighPrimeMeanRows B33HighPrimeMeanError B33HighPrimeMeanTotal
open B33HighPrimeMeanPeriod B33HighPrimeWindowMass B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem density_norm_le {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ‖pairDensity c d‖ ≤ 1/(c.lcm d:ℝ) := by
  rw [pairDensity_eq hc hd,norm_div,norm_one,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  have hL : (0:ℝ)<c.lcm d := by exact_mod_cast Nat.lcm_pos hc hd
  have hφ : (1:ℝ)≤(c.gcd d).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left d hc)
  exact div_le_div_of_nonneg_left zero_le_one hL (le_mul_of_one_le_right hL.le hφ)

theorem principal_norm_bound (C I : Finset ℕ) (T : ℕ) (hC : C ⊆ Ioc 0 T)
    (lam beta : ℕ → ℂ) (hl : ∀ c ∈ C,‖lam c‖ ≤ 1) (hb : ∀ n ∈ I,‖beta n‖ ≤ 1) :
    ‖principal C I lam beta‖ ≤ (I.card:ℝ)^2*(harmonic T:ℝ)^3 := by
  have hf (c : ℕ) (hc : c ∈ C) : ‖coefficient I lam beta c‖ ≤ (I.card:ℝ) := by
    rw [coefficient,norm_mul]
    exact (mul_le_mul (hl c hc) (primeMass_norm I beta hb c) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hmass : (∑ d ∈ C,∑ c ∈ C,1/(c.lcm d:ℝ)) ≤ (harmonic T:ℝ)^3 := by
    calc
      _ ≤ ∑ d ∈ C,∑ c ∈ Ioc 0 T,1/(c.lcm d:ℝ) := by
        apply sum_le_sum
        intro d hd
        exact sum_le_sum_of_subset_of_nonneg hC (by intros; positivity)
      _ ≤ ∑ d ∈ Ioc 0 T,∑ c ∈ Ioc 0 T,1/(c.lcm d:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hC (by intros; positivity)
      _ ≤ _ := by
        rw [sum_comm]
        simpa only [one_div] using B33DivisorHarmonicBudget.reciprocal_lcm T
  unfold principal
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ C,∑ c ∈ C,(I.card:ℝ)^2*(1/(c.lcm d:ℝ)) := by
      apply sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro c hc
      rw [norm_mul,norm_mul,norm_star]
      have hcoeff := mul_le_mul (hf c hc) (hf d hd) (norm_nonneg _) (by positivity : (0:ℝ)≤I.card)
      exact mul_le_mul (by simpa only [pow_two] using hcoeff)
        (density_norm_le (mem_Ioc.mp (hC hc)).1 (mem_Ioc.mp (hC hd)).1) (norm_nonneg _) (sq_nonneg _)
    _ = (I.card:ℝ)^2*∑ d ∈ C,∑ c ∈ C,1/(c.lcm d:ℝ) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (sq_nonneg _)

theorem quadratic_integral_error :
    ∃ K : ℝ,0 < K ∧ ∀ (M : ℝ) (hM : 0 < M) (T : ℕ)
      (C I : Finset ℕ) (lam beta : ℕ → ℂ),C ⊆ Ioc 0 T →
      (∀ c ∈ C,‖lam c‖ ≤ 1) → (∀ n ∈ I,‖beta n‖ ≤ 1) →
      ‖quadratic primeWindow M ⌈4*M⌉₊ C I lam beta-
        (M:ℂ)*(𝓕 primeWindow) 0*principal C I lam beta‖ ≤
          (I.card:ℝ)^2*(windowCost primeWindow M ⌈4*M⌉₊*(harmonic T:ℝ)^32+
            K*(harmonic T:ℝ)^3) := by
  obtain ⟨K,hK,hb⟩ := positiveMass_error
  refine ⟨K,hK,?_⟩
  intro M hM T C I lam beta hC hl hbeta
  have hsplit :
      quadratic primeWindow M ⌈4*M⌉₊ C I lam beta-(M:ℂ)*(𝓕 primeWindow) 0*principal C I lam beta=
        (quadratic primeWindow M ⌈4*M⌉₊ C I lam beta-positiveMass M*principal C I lam beta)+
          (positiveMass M-(M:ℂ)*(𝓕 primeWindow) 0)*principal C I lam beta := by ring
  rw [hsplit]
  apply (norm_add_le _ _).trans
  have hfirst := quadratic_error_bound primeWindow M hM ⌈4*M⌉₊ T C I lam beta hC hl hbeta
  change ‖quadratic primeWindow M ⌈4*M⌉₊ C I lam beta-positiveMass M*principal C I lam beta‖ ≤ _
    at hfirst
  have hsecond : ‖(positiveMass M-(M:ℂ)*(𝓕 primeWindow) 0)*principal C I lam beta‖ ≤
      K*((I.card:ℝ)^2*(harmonic T:ℝ)^3) := by
    rw [norm_mul]
    exact mul_le_mul (hb M hM) (principal_norm_bound C I T hC lam beta hl hbeta)
      (norm_nonneg _) hK.le
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

end
end B33HighPrimeMeanIntegral

end

section

namespace B33HighPrimeWindowBounds

open B33HighPrimeMeanError B33HighPrimeSmooth B33HighPrimeParameterCaps
open scoped SchwartzMap
noncomputable section

theorem window_cost_uniform (ψ : 𝓢(ℝ,ℂ)) {M : ℝ} (hM : 1 ≤ M) :
    windowCost ψ M ⌈4*M⌉₊ ≤ bound0 ψ+5*bound1 ψ := by
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hceil := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 4*M by positivity)
  have hratio : (⌈4*M⌉₊:ℝ)/M ≤ 5 := (div_le_iff₀ hM₀).mpr (by linarith)
  unfold windowCost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio (apply_nonneg _ _))

theorem harmonic_log {T N : ℕ} (hTN : T ≤ N) :
    (harmonic T:ℝ) ≤ 1+Real.log N := by
  rw [←B33DivisorAPLog.H_eq_harmonic]
  exact (B33DivisorAPLog.H_mono hTN).trans (B33DivisorAPLog.H_le_log N)

theorem nat_log_square {q N : ℕ} (hN : 1 ≤ N) (hq : q ≤ N^2) :
    Real.log q ≤ 2*Real.log N := by
  by_cases hq₀ : q=0
  · rw [hq₀,Nat.cast_zero,Real.log_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg N)
  · have hqr : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq₀
    have hh := Real.log_le_log hqr (show (q:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast hq)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh

theorem modulus_cost_log {Y T N : ℕ} (hN : 1 ≤ N) (hq : 4*Y^2*T ≤ N^2) :
    modulusCost Y T ≤ 4*(1+Real.log N)*(B33UniformDivisorCap.divisorCap (4*Y^2*T):ℝ) := by
  unfold modulusCost
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hh := nat_log_square hN hq
  linarith

end
end B33HighPrimeWindowBounds

end

section

namespace B33HighPrimeVariationBudget

open B33HighPrimeSmooth B33HighPrimeCutoffScale
open scoped SchwartzMap
noncomputable section

def fixedCost (Φ : 𝓢(ℝ,ℂ)) : ℝ :=
  1+3*(bound0 Φ)^2+8*bound0 Φ*bound1 Φ+16*Real.pi*(bound0 Φ)^2

theorem fixedCost_pos (Φ : 𝓢(ℝ,ℂ)) : 0 < fixedCost Φ := by
  have h₀ : 0 ≤ bound0 Φ := apply_nonneg _ _
  have h₁ : 0 ≤ bound1 Φ := apply_nonneg _ _
  unfold fixedCost
  positivity

theorem cost_bound (Φ : 𝓢(ℝ,ℂ)) {M Cut B : ℝ} (hCut : 1 ≤ Cut) (hB : 1 ≤ B)
    (a Y : ℕ) (ha : (a:ℝ)/(M*Y) ≤ B) :
    costBound Φ M Cut a Y ≤ Cut*B*fixedCost Φ := by
  have h₀ : 0 ≤ bound0 Φ := apply_nonneg _ _
  have h₁ : 0 ≤ bound1 Φ := apply_nonneg _ _
  have hc : 0 ≤ Cut := zero_le_one.trans hCut
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hCB : 1 ≤ Cut*B := one_le_mul_of_one_le_of_one_le hCut hB
  have he₁ := mul_le_mul_of_nonneg_right hCB (show 0 ≤ 3*(bound0 Φ)^2 by positivity)
  have he₂ := mul_le_mul_of_nonneg_left hB (show 0 ≤ Cut*(8*bound0 Φ*bound1 Φ) by positivity)
  have he₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ Cut*(16*Real.pi*(bound0 Φ)^2) by positivity)
  have hplus : 0 ≤ Cut*B := mul_nonneg hc hb
  have he : costBound Φ M Cut a Y=
      3*(bound0 Φ)^2+Cut*(8*bound0 Φ*bound1 Φ)+
        Cut*(16*Real.pi*(bound0 Φ)^2)*((a:ℝ)/(M*Y)) := by
    unfold costBound
    ring
  rw [he]
  calc
    _ ≤ Cut*B*(3*(bound0 Φ)^2)+Cut*(8*bound0 Φ*bound1 Φ)*B+
        Cut*(16*Real.pi*(bound0 Φ)^2)*B := by
      simpa only [one_mul,mul_one] using add_le_add (add_le_add he₁ he₂) he₃
    _ ≤ (Cut*B*(3*(bound0 Φ)^2)+Cut*(8*bound0 Φ*bound1 Φ)*B+
        Cut*(16*Real.pi*(bound0 Φ)^2)*B)+Cut*B := le_add_of_nonneg_right hplus
    _ = _ := by unfold fixedCost; ring

end
end B33HighPrimeVariationBudget

end

section

namespace B33HighPrimePointBudget

open Finset B33HighPrimeLayerBounds B33HighPrimeModulusGeometry B33HighPrimeCutoffScale
open B33HighPrimeCutoffBudget B33HighPrimeSmooth B33HighPrimeParameterCaps
open B33HighPrimeNonzeroAggregate B33HighPrimeWindowBounds B33HighPrimeVariationBudget
open B33HighPrimeNonzeroScale B33HighPrimeBudgetAlgebra B33HighPrimeColoredRows
open B33HighPrimePrimePairRows B33PositivePrimeWindow B33UniformDivisorCap
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def zeroCoefficient (N Y : ℕ) (Cut B : ℝ) : ℝ :=
  1024*(1+Real.log N)^3*(bound0 (𝓕 primeWindow))^2*Cut*B^2*(divisorCap (Y^3):ℝ)/(Y:ℝ)

def nonzeroCoefficient (N : ℕ) (X Cut B : ℝ) : ℝ :=
  196608*(1+Real.log N)^4*fixedCost (𝓕 primeWindow)*Cut^3*B^8*
    (divisorCap (N^2):ℝ)^2*X^(-1/60:ℝ)

theorem layer_zero_large {a Y δ : ℕ} (I : Finset ℕ) (hI : I ⊆ primes a Y)
    (hYδ : Y ≤ δ) (C H : ℕ) (lam : ℕ → ℂ) (M : ℝ) (s : ℤ) :
    layerTerm C δ a H I lam M s=0 := by
  simp only [layerTerm,pairs_empty I hI hYδ,B33HighPrimeColorSource.rawSource,
    sum_empty,sum_const_zero,mul_zero]

theorem point_bound {N C δ a Y : ℕ} (hN : 1 ≤ N) (hC : 0 < C) (hδ : 0 < δ)
    (ha : 0 < a) (hY : 0 < Y) (hδY : δ ≤ Y) (haN : a ≤ N) (hCN : 2*C ≤ N)
    (hY₂ : 4*Y^2 ≤ N) (hY₅ : 16*Y^5 ≤ N)
    {M Cut B : ℝ} (hM : 0 < M) (hCut : 1 ≤ Cut) (hB : 1 ≤ B)
    (hCX : (C:ℝ) ≤ Real.sqrt (M*Y)*B) (hYX : (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*B)
    (haX : (a:ℝ)/(M*Y) ≤ B) (hshort : 4*Cut*B^2 < (Y:ℝ))
    (I : Finset ℕ) (hI : I ⊆ primes a Y) (lam : ℕ → ℂ)
    (hl : ∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) (s : ℤ) (hs : s.natAbs=1) :
    ‖layerTerm C δ a (cutoff M Cut δ (upper C δ)) I lam M s‖^2 ≤
      (M*(Y:ℝ)^2)^2/(δ:ℝ)^2*
        (zeroCoefficient N Y Cut B+nonzeroCoefficient N (M*Y) Cut B) := by
  let H := cutoff M Cut δ (upper C δ)
  let R := lower C δ
  let T := upper C δ
  let Φ := 𝓕 primeWindow
  let L := 1+Real.log N
  have hCut₀ : 0 ≤ Cut := zero_le_one.trans hCut
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hδr : (0:ℝ)<δ := by exact_mod_cast hδ
  have hRr : (0:ℝ)<R := by exact_mod_cast lower_pos C δ
  have hL : 0 ≤ L := by dsimp only [L]; have := Real.log_natCast_nonneg N; linarith
  have hΦ₀ : 0 ≤ bound0 Φ := apply_nonneg _ _
  have hΦ₁ : 0 ≤ bound1 Φ := apply_nonneg _ _
  have hH : H < Y^2 := cutoff_lt_square hM hCut₀ hBpos C δ Y hδ hY hCX hshort
  have hTN : T ≤ N := (Nat.div_le_self (2*C) δ).trans hCN
  have hHarm := harmonic_log hTN
  have hHarm₀ := B33DivisorMoment.real_harmonic_nonneg T
  have hargs := nonzero_arguments haN hH.le hY₂ hY₅ hTN
  have hcapF : (divisorCap (4*Y^2*T):ℝ) ≤ divisorCap (N^2) := by
    exact_mod_cast B33HighPrimeUniformCaps.cap_mono hargs.1
  have hcapD : (divisorCap (16*a*H*Y^3):ℝ) ≤ divisorCap (N^2) := by
    exact_mod_cast B33HighPrimeUniformCaps.cap_mono hargs.2
  have hcapZ : (divisorCap (H*Y):ℝ) ≤ divisorCap (Y^3) := by
    exact_mod_cast B33HighPrimeUniformCaps.cap_mono (zero_argument hH)
  have hF : modulusCost Y T ≤ 4*L*(divisorCap (N^2):ℝ) :=
    (modulus_cost_log hN hargs.1).trans (mul_le_mul_of_nonneg_left hcapF (by positivity))
  have hW : explicitCost Φ M a δ Y R H (length C δ) ≤ Cut*B*fixedCost Φ :=
    (actual_cost Φ hM hCut₀ hδ hY (lower_pos C δ) (length_le_lower hδ C)
      (upper_le_twice_lower hδ C)).trans (cost_bound Φ hCut hB a Y haX)
  have hW₀ : 0 ≤ explicitCost Φ M a δ Y R H (length C δ) := by
    unfold explicitCost
    positivity
  have hmass := cutoff_weil_mass hM hCut₀ hBpos C δ Y hC hδ hY hδY hCX hYX
  let Z := 256*M^2/(δ:ℝ)^2*(harmonic T:ℝ)^3*(bound0 Φ)^2*(H:ℝ)*(Y:ℝ)^2*
    (divisorCap (H*Y):ℝ)
  let O := 3072*M^2/(δ:ℝ)^2*(harmonic T:ℝ)^3*modulusCost Y T*
    explicitCost Φ M a δ Y R H (length C δ)*(divisorCap (16*a*H*Y^3):ℝ)*
      (H:ℝ)^2*(Y:ℝ)^5/Real.sqrt R
  have hzero : Z ≤ (M*(Y:ℝ)^2)^2/(δ:ℝ)^2*zeroCoefficient N Y Cut B :=
    zero_majorant hδr hYr hHarm₀ hL hΦ₀ (Nat.cast_nonneg H) hCut₀ hB₀
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hHarm
      (cutoff_short hM hCut₀ hBpos C δ Y hδ hCX) hcapZ
  have hnonzero : O ≤ (M*(Y:ℝ)^2)^2/(δ:ℝ)^2*nonzeroCoefficient N (M*Y) Cut B := by
    have he : O=(M*(Y:ℝ)^2)^2/(δ:ℝ)^2*
        (3072*(harmonic T:ℝ)^3*modulusCost Y T*explicitCost Φ M a δ Y R H (length C δ)*
          (divisorCap (16*a*H*Y^3):ℝ)*((H:ℝ)^2*(Y:ℝ)/Real.sqrt R)) :=
      nonzero_normalization hM.ne' hδr.ne' hYr.ne' (Real.sqrt_pos.mpr hRr).ne'
    rw [he]
    exact nonzero_majorant hHarm₀ hL (modulusCost_nonneg Y T) hW₀ (Nat.cast_nonneg _)
      (by positivity) hCut₀ hB₀ (fixedCost_pos Φ).le (Nat.cast_nonneg _)
      (Real.rpow_nonneg (mul_nonneg hM.le hYr.le) _) hHarm hF hW hcapD hmass
  calc
    _ ≤ Z+O := layer_squared ha hY hδ I hI H hH lam hl M hM.le s hs
    _ ≤ (M*(Y:ℝ)^2)^2/(δ:ℝ)^2*zeroCoefficient N Y Cut B+
        (M*(Y:ℝ)^2)^2/(δ:ℝ)^2*nonzeroCoefficient N (M*Y) Cut B := add_le_add hzero hnonzero
    _ = _ := by ring

end
end B33HighPrimePointBudget

end

section

namespace B33HighPrimeHarmonicSource

open Finset B33DivisorMoment
noncomputable section

theorem squared_sum (T : ℕ) (z : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ d ∈ Ioc 0 T,‖z d‖^2 ≤ B/(d:ℝ)^2) :
    ‖∑ d ∈ Ioc 0 T,z d‖^2 ≤ B*(harmonic T:ℝ)^2 := by
  have hpoint (d : ℕ) (hd : d ∈ Ioc 0 T) : ‖z d‖ ≤ Real.sqrt B/(d:ℝ) := by
    have hdR : (0:ℝ)<d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hsq : (‖z d‖*(d:ℝ))^2 ≤ B := by
      have h := (le_div_iff₀ (sq_pos_of_pos hdR)).mp (hz d hd)
      nlinarith
    have hprod₀ : 0 ≤ ‖z d‖*(d:ℝ) := by positivity
    apply (le_div_iff₀ hdR).mpr
    simpa only [Real.sqrt_sq hprod₀] using Real.sqrt_le_sqrt hsq
  have hsum : ‖∑ d ∈ Ioc 0 T,z d‖ ≤ Real.sqrt B*(harmonic T:ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ d ∈ Ioc 0 T,Real.sqrt B/(d:ℝ) := sum_le_sum hpoint
      _ = Real.sqrt B*(harmonic T:ℝ) := by
        simp only [div_eq_mul_inv,←mul_sum,←real_harmonic_eq_sum]
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans_eq (by
    rw [mul_pow,Real.sq_sqrt hB])

end
end B33HighPrimeHarmonicSource

end

section

namespace B33HighPrimeTotalBudget

open Finset B33HighPrimePointBudget B33HighPrimeLayerBounds B33HighPrimeModulusGeometry
open B33HighPrimeCutoffScale B33HighPrimeGlobalPoisson B33HighPrimeHarmonicSource
open B33HighPrimeColoredRows B33HighPrimeWindowBounds B33HighPrimeVariationBudget
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem total_squared {N C a Y : ℕ} (hN : 1 ≤ N) (hC : 0 < C)
    (ha : 0 < a) (hY : 0 < Y) (haN : a ≤ N) (hCN : 2*C ≤ N)
    (hY₂ : 4*Y^2 ≤ N) (hY₅ : 16*Y^5 ≤ N)
    {M Cut B : ℝ} (hM : 0 < M) (hCut : 1 ≤ Cut) (hB : 1 ≤ B)
    (hCX : (C:ℝ) ≤ Real.sqrt (M*Y)*B) (hYX : (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*B)
    (haX : (a:ℝ)/(M*Y) ≤ B) (hshort : 4*Cut*B^2 < (Y:ℝ))
    (I : Finset ℕ) (hI : I ⊆ primes a Y) (lam : ℕ → ℂ)
    (hl : ∀ c ∈ Ioc C (2*C),‖lam c‖ ≤ 1) (s : ℤ) (hs : s.natAbs=1) :
    ‖nonzeroTotal C a (fun δ => cutoff M Cut δ (upper C δ)) I lam M s‖^2 ≤
      (M*(Y:ℝ)^2)^2*(zeroCoefficient N Y Cut B+nonzeroCoefficient N (M*Y) Cut B)*
        (1+Real.log N)^2 := by
  let Btot := (M*(Y:ℝ)^2)^2*(zeroCoefficient N Y Cut B+nonzeroCoefficient N (M*Y) Cut B)
  have hL : 0 ≤ 1+Real.log N := by have := Real.log_natCast_nonneg N; linarith
  have hK := fixedCost_pos (𝓕 B33PositivePrimeWindow.primeWindow)
  have hCut₀ : 0 ≤ Cut := zero_le_one.trans hCut
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hBtot : 0 ≤ Btot := by
    dsimp only [Btot,zeroCoefficient,nonzeroCoefficient]
    positivity
  have hsum := squared_sum (2*C)
    (fun δ => layerTerm C δ a (cutoff M Cut δ (upper C δ)) I lam M s) Btot hBtot (by
      intro δ hδ
      have hδ₀ := (mem_Ioc.mp hδ).1
      by_cases hδY : δ ≤ Y
      · have hh := point_bound hN hC hδ₀ ha hY hδY haN hCN hY₂ hY₅ hM hCut hB
          hCX hYX haX hshort I hI lam hl s hs
        convert hh using 1 <;> dsimp only [Btot] <;> ring
      · rw [layer_zero_large (δ:=δ) I hI (by omega) C (cutoff M Cut δ (upper C δ)) lam M s]
        simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
        exact div_nonneg hBtot (sq_nonneg _))
  change ‖∑ δ ∈ Icc 1 (2*C),layerTerm C δ a (cutoff M Cut δ (upper C δ)) I lam M s‖^2 ≤ _
  have hset : Icc 1 (2*C)=Ioc 0 (2*C) := by
    ext δ
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [hset]
  apply hsum.trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (B33DivisorMoment.real_harmonic_nonneg (2*C)) (harmonic_log hCN) 2) hBtot

end
end B33HighPrimeTotalBudget

end

section

namespace B33HighPrimeLogProductCost

open Filter
noncomputable section

theorem eventually_log_product (c K : ℝ) (hc : 0 ≤ c) (p q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,∀ Y : ℝ,
      Real.exp ((Real.log (2+Real.log N))^12) ≤ Y →
        c*(1+Real.log N)^p*((2+Real.log N)^K)^q ≤ Y^ε := by
  filter_upwards [B33SuperlogScale.eventually_nat_log_cost 2 c ((p:ℝ)+K*q) ε hε] with N hN
  intro Y hcut
  have hL₁ : 0 ≤ 1+Real.log N := by have := Real.log_natCast_nonneg N; linarith
  have hL₂ : 0 < 2+Real.log N := by have := Real.log_natCast_nonneg N; linarith
  calc
    _ ≤ c*(2+Real.log N)^p*((2+Real.log N)^K)^q := by
      apply mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₁ (by linarith) p) hc)
      positivity
    _ = c*(2+Real.log N)^((p:ℝ)+K*q) := by
      rw [←Real.rpow_mul_natCast hL₂.le,←Real.rpow_natCast,mul_assoc,←Real.rpow_add hL₂]
    _ ≤ _ := hN Y hcut

end
end B33HighPrimeLogProductCost

end

section

namespace B33HighPrimeCoefficientBounds

open Filter B33HighPrimePointBudget B33HighPrimeCapProducts B33HighPrimePowerMargins
open B33HighPrimeVariationBudget B33HighPrimeSmooth B33PositivePrimeWindow
open B33HighPrimeLogProductCost
open scoped SchwartzMap FourierTransform
noncomputable section

theorem eventually_coefficients (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ (Y : ℕ) (X : ℝ),
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) → 1 ≤ Y → 1 ≤ X →
      (N:ℝ) ≤ X^2 → (Y:ℝ) ≤ X^(1/14:ℝ) →
      (1+Real.log N)^2*zeroCoefficient N Y ((Y:ℝ)^(1/4096:ℝ)) ((2+Real.log N)^K) ≤
        (Y:ℝ)^(-1/2:ℝ) ∧
      (1+Real.log N)^2*nonzeroCoefficient N X ((Y:ℝ)^(1/4096:ℝ)) ((2+Real.log N)^K) ≤
        X^(-1/64:ℝ) := by
  let cZ := 1024*(bound0 (𝓕 primeWindow))^2
  let cO := 196608*fixedCost (𝓕 primeWindow)
  have hcZ : 0 ≤ cZ := by dsimp only [cZ]; positivity
  have hcO : 0 ≤ cO := by dsimp only [cO]; exact mul_nonneg (by norm_num) (fixedCost_pos _).le
  filter_upwards [eventually_log_product cZ K hcZ 5 2 (1/4096) (by norm_num),
    eventually_log_product cO K hcO 6 8 (1/4096) (by norm_num),
    eventually_short_cap,eventually_cap_square] with N hZ hO hcapY hcapN
  intro Y X hcut hY hX hNX hYX
  have hYr : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hY₀ : (0:ℝ)<Y := zero_lt_one.trans_le hYr
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hbZ := hZ (Y:ℝ) hcut
  have hbO := hO (Y:ℝ) hcut
  have hcY := hcapY Y hcut
  have hcN := hcapN X hX₀ hNX
  constructor
  · calc
      _ = (cZ*(1+Real.log N)^5*((2+Real.log N)^K)^2)*
          (Y:ℝ)^(1/4096:ℝ)*(B33UniformDivisorCap.divisorCap (Y^3):ℝ)/(Y:ℝ) := by
        unfold zeroCoefficient
        dsimp only [cZ]
        ring
      _ ≤ (Y:ℝ)^(1/4096:ℝ)*(Y:ℝ)^(1/4096:ℝ)*(Y:ℝ)^(3/32768:ℝ)/(Y:ℝ) := by
        gcongr
      _ = (Y:ℝ)^(-1:ℝ)*(Y:ℝ)^(2/4096+3/32768:ℝ) := by
        rw [←Real.rpow_add hY₀,←Real.rpow_add hY₀,Real.rpow_neg_one,div_eq_mul_inv]
        norm_num <;> ring
      _ ≤ _ := zero_margin hYr
  · calc
      _ = (cO*(1+Real.log N)^6*((2+Real.log N)^K)^8)*
          ((Y:ℝ)^(1/4096:ℝ))^3*(B33UniformDivisorCap.divisorCap (N^2):ℝ)^2*X^(-1/60:ℝ) := by
        unfold nonzeroCoefficient
        dsimp only [cO]
        ring
      _ ≤ (Y:ℝ)^(1/4096:ℝ)*((Y:ℝ)^(1/4096:ℝ))^3*X^(1/4096:ℝ)*X^(-1/60:ℝ) := by
        gcongr
      _ = X^(-1/60:ℝ)*X^(1/4096:ℝ)*(Y:ℝ)^(1/1024:ℝ) := by
        rw [←Real.rpow_mul_natCast hY₀.le,←Real.rpow_add hY₀]
        norm_num
        ring
      _ ≤ _ := nonzero_margin hX hY₀.le hYX

end
end B33HighPrimeCoefficientBounds

end
