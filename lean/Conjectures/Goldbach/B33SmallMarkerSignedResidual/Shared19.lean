import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared16
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared18
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Mathlib

section

namespace B33ActualFirstKernel

open Finset B33ActualCorrelation B33ActualSecondCauchy B33PhysicalFiberCount
open B33SignedFirstFrequencies B33PoissonCoefficientNormalization
open scoped Classical SchwartzMap FourierTransform
noncomputable section

abbrev Outer := ℕ×ℕ

def modulus (k : Outer) : ℕ := k.1*k.2

def period (k : Outer) (j : Label) : ℕ := ((k.1*k.2)*j.1.1)*j.1.2

def slabScale (P : ℝ) (Q S T : ℕ) : ℝ := P/((Q:ℝ)*S*(T:ℝ)^2)

def signedFrequency (negative : Bool) (j : Label) : ℤ :=
  if negative then -(j.2:ℤ) else (j.2:ℤ)

def signedPhase (negative : Bool) (m : ℕ) (A B : ℕ → ℤ)
    (j : Label) (z : ℤ×ℤ) : ℂ :=
  if negative then negativePhase m A B j z else phase m A B j z

def kernelCoef (negative : Bool) (ψ : 𝓢(ℝ,ℂ)) (P scale C : ℝ)
    (lam : Outer → (ℕ×ℕ) → ℂ) (k : Outer) (j : Label) : ℂ :=
  normalized ψ (P/(period k j:ℝ)) scale C (signedFrequency negative j) (lam k j.1)

def kernelInner (negative : Bool) (ψ : 𝓢(ℝ,ℂ)) (P : ℝ) (hP : 0 < P)
    (lam : Outer → (ℕ×ℕ) → ℂ) (J : Outer → Finset Label)
    (A B : Outer → ℕ → ℤ) (z : Outer × (ℤ×ℤ)) : ℂ :=
  ∑ j ∈ J z.1,lam z.1 j.1*
    B33ProgressionPoisson.frequency (B33WindowDilation.window ψ P hP)
      (period z.1 j:ℝ) (signedFrequency negative j)*
        signedPhase negative (modulus z.1) (A z.1) (B z.1) j z.2

def kernelSum (negative : Bool) (ψ : 𝓢(ℝ,ℂ)) (P : ℝ) (hP : 0 < P)
    (lam : Outer → (ℕ×ℕ) → ℂ) (J : Outer → Finset Label)
    (A B : Outer → ℕ → ℤ) (K : Finset Outer) (U W : Finset ℤ)
    (κ : Outer → ℤ) (α : ℤ → ℂ) : ℂ :=
  ∑ z ∈ activeGrid K U W modulus κ,
    (α z.2.1*star (α z.2.2))*kernelInner negative ψ P hP lam J A B z

theorem fourier_uniform_bound (ψ : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0 < C ∧ ∀ x,‖(𝓕 ψ) x‖ ≤ C := by
  obtain ⟨C,hC,hdec⟩ := (𝓕 ψ).decay 0 0
  refine ⟨C,hC,?_⟩
  intro x
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using hdec x

theorem scale_pos {P : ℝ} {Q S T : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) :
    0 < slabScale P Q S T := by
  unfold slabScale
  positivity

theorem row_scale_bounds {P : ℝ} {Q S T : ℕ} (hP : 0 < P)
    (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (k : Outer) (j : Label)
    (hq : Q ≤ k.1) (hs : S ≤ k.2) (ht : T ≤ j.1.1) (hv : T ≤ j.1.2) :
    0 < P/(period k j:ℝ) ∧ P/(period k j:ℝ) ≤ slabScale P Q S T := by
  have hNat : Q*S*T*T ≤ period k j := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul hq hs) ht) hv
  have hReal : (Q:ℝ)*S*(T:ℝ)^2 ≤ (period k j:ℝ) := by
    have hh : ((Q*S*T*T:ℕ):ℝ) ≤ (period k j:ℝ) := by exact_mod_cast hNat
    simpa only [Nat.cast_mul,pow_two,mul_assoc] using hh
  have hbase : (0:ℝ) < (Q:ℝ)*S*(T:ℝ)^2 := by positivity
  refine ⟨div_pos hP (hbase.trans_le hReal),?_⟩
  exact div_le_div_of_nonneg_left hP.le hbase hReal

theorem kernelCoef_norm_le (negative : Bool) (ψ : 𝓢(ℝ,ℂ))
    {P C : ℝ} {Q S T : ℕ} (hP : 0 < P) (hC : 0 < C)
    (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T)
    (hψ : ∀ x,‖(𝓕 ψ) x‖ ≤ C) (lam : Outer → (ℕ×ℕ) → ℂ)
    (k : Outer) (j : Label) (hq : Q ≤ k.1) (hs : S ≤ k.2)
    (ht : T ≤ j.1.1) (hv : T ≤ j.1.2) (hlam : ‖lam k j.1‖ ≤ 1) :
    ‖kernelCoef negative ψ P (slabScale P Q S T) C lam k j‖ ≤ 1 := by
  have hb := row_scale_bounds hP hQ hS hT k j hq hs ht hv
  exact normalized_norm_le ψ hb.1.le (scale_pos hP hQ hS hT) hb.2 hC hψ _ _ hlam

theorem kernel_inner_exact (negative : Bool) (ψ : 𝓢(ℝ,ℂ))
    {P scale C : ℝ} (hP : 0 < P) (hscale : 0 < scale) (hC : 0 < C)
    (lam : Outer → (ℕ×ℕ) → ℂ) (J : Outer → Finset Label)
    (A B : Outer → ℕ → ℤ) (z : Outer × (ℤ×ℤ)) :
    kernelInner negative ψ P hP lam J A B z=
      ((scale*C:ℝ):ℂ)*∑ j ∈ J z.1,kernelCoef negative ψ P scale C lam z.1 j*
        signedPhase negative (modulus z.1) (A z.1) (B z.1) j z.2 := by
  unfold kernelInner
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [B33WindowDilation.frequency_window]
  have he := normalized_restore ψ (a:=P/(period z.1 j:ℝ)) hscale hC
    (signedFrequency negative j) (lam z.1 j.1)
  unfold kernelCoef
  linear_combination -(signedPhase negative (modulus z.1) (A z.1) (B z.1) j z.2)*he

theorem kernel_positive_exact (ψ : 𝓢(ℝ,ℂ))
    {P scale C : ℝ} (hP : 0 < P) (hscale : 0 < scale) (hC : 0 < C)
    (lam : Outer → (ℕ×ℕ) → ℂ) (J : Outer → Finset Label)
    (A B : Outer → ℕ → ℤ) (K : Finset Outer) (U W : Finset ℤ)
    (κ : Outer → ℤ) (α : ℤ → ℂ) :
    kernelSum false ψ P hP lam J A B K U W κ α=
      ((scale*C:ℝ):ℂ)*∑ z ∈ activeGrid K U W modulus κ,
        (α z.2.1*star (α z.2.2))*B33ActualSecondCauchy.inner J (kernelCoef false ψ P scale C lam) modulus A B z := by
  unfold kernelSum
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [kernel_inner_exact false ψ hP hscale hC]
  simp only [signedPhase,Bool.false_eq_true,ite_false,B33ActualSecondCauchy.inner]
  ring

theorem kernel_negative_exact (ψ : 𝓢(ℝ,ℂ))
    {P scale C : ℝ} (hP : 0 < P) (hscale : 0 < scale) (hC : 0 < C)
    (lam : Outer → (ℕ×ℕ) → ℂ) (J : Outer → Finset Label)
    (A B : Outer → ℕ → ℤ) (K : Finset Outer) (U W : Finset ℤ)
    (κ : Outer → ℤ) (α : ℤ → ℂ) :
    kernelSum true ψ P hP lam J A B K U W κ α=
      ((scale*C:ℝ):ℂ)*star (∑ z ∈ activeGrid K U W modulus κ,
        (star (α z.2.1)*star (star (α z.2.2)))*
          B33ActualSecondCauchy.inner J (fun k j => star (kernelCoef true ψ P scale C lam k j)) modulus A B z) := by
  unfold kernelSum
  rw [star_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [kernel_inner_exact true ψ hP hscale hC]
  simp only [signedPhase,ite_true,B33ActualSecondCauchy.inner,negative_inner,star_mul,star_star]
  ring

theorem cofactor_box_subset {Y : ℝ} (hY : 0 < Y) (U : Finset ℤ)
    (hU : ∀ u ∈ U,0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y) : U ⊆ physicalBox Y := by
  intro u hu
  have hceil : 6*Y ≤ (⌈6*Y⌉:ℤ) := Int.le_ceil _
  have hb := hU u hu
  unfold physicalBox
  apply mem_Icc.mpr
  constructor
  · have hlo : -((⌈6*Y⌉:ℤ):ℝ) ≤ (u:ℝ) := by linarith only [hceil,hb.1,hY]
    exact_mod_cast hlo
  · have hhi : (u:ℝ) ≤ ((⌈6*Y⌉:ℤ):ℝ) := by linarith only [hb.2,hceil,hY]
    exact_mod_cast hhi

theorem outer_modulus_data {Q S : ℕ} (hQ : 0 < Q) (hS : 0 < S)
    (K : Finset Outer) (hK : K ⊆ Ico Q (2*Q) ×ˢ Ico S (2*S)) :
    (∀ k ∈ K,0 < modulus k) ∧
      (∀ k ∈ K,(Q:ℝ)*S ≤ modulus k) ∧ (K.card:ℝ) ≤ (Q:ℝ)*S := by
  have hk (k : Outer) (hk : k ∈ K) : Q ≤ k.1 ∧ S ≤ k.2 := by
    have hh := mem_product.mp (hK hk)
    exact ⟨(mem_Ico.mp hh.1).1,(mem_Ico.mp hh.2).1⟩
  refine ⟨?_,?_,?_⟩
  · intro k hkK
    exact Nat.mul_pos (hQ.trans_le (hk k hkK).1) (hS.trans_le (hk k hkK).2)
  · intro k hkK
    exact_mod_cast Nat.mul_le_mul (hk k hkK).1 (hk k hkK).2
  · have hh := card_le_card hK
    rw [card_product,B33OuterBoxMass.dyadic_card,B33OuterBoxMass.dyadic_card] at hh
    exact_mod_cast hh

theorem normalized_sum_cauchy {Q S : ℕ} {Y F scale C : ℝ}
    (hQ : 0 < Q) (hS : 0 < S) (hY : 1 ≤ Y) (hF : 0 ≤ F)
    (hscale : 0 < scale) (hC : 0 < C) (hQS : (Q:ℝ)*S ≤ Y)
    (K : Finset Outer) (hK : K ⊆ Ico Q (2*Q) ×ˢ Ico S (2*S))
    (U W : Finset ℤ) (hU : ∀ u ∈ U,0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y)
    (hW : ∀ w ∈ W,0 ≤ (w:ℝ) ∧ (w:ℝ) ≤ 4*Y)
    (κ : Outer → ℤ) (J : Outer → Finset Label) (coef : Outer → Label → ℂ)
    (A B : Outer → ℕ → ℤ) (α : ℤ → ℂ)
    (hαU : ∀ u ∈ U,‖α u‖ ≤ F) (hαW : ∀ w ∈ W,‖α w‖ ≤ F) :
    let hY₀ := zero_lt_one.trans_le hY
    ‖((scale*C:ℝ):ℂ)*∑ z ∈ activeGrid K U W modulus κ,
      (α z.2.1*star (α z.2.2))*B33ActualSecondCauchy.inner J coef modulus A B z‖^2 ≤
      450*(scale*C)^2*F^4*Y^2*
        (∑ k ∈ K,actualCorr (modulus k) (κ k) Y hY₀ (J k) (coef k) (A k) (B k)) := by
  dsimp only
  let hY₀ := zero_lt_one.trans_le hY
  have hUbox := cofactor_box_subset hY₀ U hU
  have hWbox := cofactor_box_subset hY₀ W hW
  have hm := outer_modulus_data hQ hS K hK
  have hcard := active_grid_small_moduli K U W modulus κ hY
    (by positivity : 0 < (Q:ℝ)*S) hm.1 hm.2.1 hm.2.2 hQS hUbox hWbox
  have hc := actual_second_cauchy K U W modulus κ J coef A B α hF hY₀ hU hW
    hUbox hWbox hαU hαW
  have hCorr : 0 ≤ ∑ k ∈ K,actualCorr (modulus k) (κ k) Y hY₀ (J k) (coef k) (A k) (B k) :=
    sum_nonneg (fun k _ => actual_corr_nonneg _ _ _ _ _ _ _ _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hscale hC),mul_pow]
  calc
    _ ≤ (scale*C)^2*(F^4*((activeGrid K U W modulus κ).card:ℝ)*
        (∑ k ∈ K,actualCorr (modulus k) (κ k) Y hY₀ (J k) (coef k) (A k) (B k))) :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ ≤ (scale*C)^2*(F^4*(450*Y^2)*
        (∑ k ∈ K,actualCorr (modulus k) (κ k) Y hY₀ (J k) (coef k) (A k) (B k))) := by
      gcongr
    _ = _ := by ring

theorem kernel_positive_cauchy (ψ : 𝓢(ℝ,ℂ)) {Q S T : ℕ} {Y F P C : ℝ}
    (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (hP : 0 < P) (hC : 0 < C)
    (hY : 1 ≤ Y) (hF : 0 ≤ F) (hQS : (Q:ℝ)*S ≤ Y)
    (K : Finset Outer) (hK : K ⊆ Ico Q (2*Q) ×ˢ Ico S (2*S))
    (U W : Finset ℤ) (hU : ∀ u ∈ U,0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y)
    (hW : ∀ w ∈ W,0 ≤ (w:ℝ) ∧ (w:ℝ) ≤ 4*Y)
    (κ : Outer → ℤ) (J : Outer → Finset Label) (lam : Outer → (ℕ×ℕ) → ℂ)
    (A B : Outer → ℕ → ℤ) (α : ℤ → ℂ)
    (hαU : ∀ u ∈ U,‖α u‖ ≤ F) (hαW : ∀ w ∈ W,‖α w‖ ≤ F) :
    let hY₀ := zero_lt_one.trans_le hY
    ‖kernelSum false ψ P hP lam J A B K U W κ α‖^2 ≤
      450*(slabScale P Q S T*C)^2*F^4*Y^2*
        (∑ k ∈ K,actualCorr (modulus k) (κ k) Y hY₀ (J k)
          (kernelCoef false ψ P (slabScale P Q S T) C lam k) (A k) (B k)) := by
  dsimp only
  rw [kernel_positive_exact ψ hP (scale_pos hP hQ hS hT) hC]
  exact normalized_sum_cauchy hQ hS hY hF (scale_pos hP hQ hS hT) hC hQS
    K hK U W hU hW κ J _ A B α hαU hαW

theorem kernel_negative_cauchy (ψ : 𝓢(ℝ,ℂ)) {Q S T : ℕ} {Y F P C : ℝ}
    (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (hP : 0 < P) (hC : 0 < C)
    (hY : 1 ≤ Y) (hF : 0 ≤ F) (hQS : (Q:ℝ)*S ≤ Y)
    (K : Finset Outer) (hK : K ⊆ Ico Q (2*Q) ×ˢ Ico S (2*S))
    (U W : Finset ℤ) (hU : ∀ u ∈ U,0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y)
    (hW : ∀ w ∈ W,0 ≤ (w:ℝ) ∧ (w:ℝ) ≤ 4*Y)
    (κ : Outer → ℤ) (J : Outer → Finset Label) (lam : Outer → (ℕ×ℕ) → ℂ)
    (A B : Outer → ℕ → ℤ) (α : ℤ → ℂ)
    (hαU : ∀ u ∈ U,‖α u‖ ≤ F) (hαW : ∀ w ∈ W,‖α w‖ ≤ F) :
    let hY₀ := zero_lt_one.trans_le hY
    ‖kernelSum true ψ P hP lam J A B K U W κ α‖^2 ≤
      450*(slabScale P Q S T*C)^2*F^4*Y^2*
        (∑ k ∈ K,actualCorr (modulus k) (κ k) Y hY₀ (J k)
          (fun j => star (kernelCoef true ψ P (slabScale P Q S T) C lam k j)) (A k) (B k)) := by
  dsimp only
  have hc := normalized_sum_cauchy hQ hS hY hF (scale_pos hP hQ hS hT) hC hQS
    K hK U W hU hW κ J
    (fun k j => star (kernelCoef true ψ P (slabScale P Q S T) C lam k j)) A B
    (fun u => star (α u))
    (fun u hu => by simpa only [norm_star] using hαU u hu)
    (fun w hw => by simpa only [norm_star] using hαW w hw)
  rw [kernel_negative_exact ψ hP (scale_pos hP hQ hS hT) hC]
  simpa only [norm_mul,norm_star] using hc

theorem kernel_signed_cauchy (ψ : 𝓢(ℝ,ℂ)) {Q S T : ℕ} {Y F P C : ℝ}
    (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (hP : 0 < P) (hC : 0 < C)
    (hY : 1 ≤ Y) (hF : 0 ≤ F) (hQS : (Q:ℝ)*S ≤ Y)
    (K : Finset Outer) (hK : K ⊆ Ico Q (2*Q) ×ˢ Ico S (2*S))
    (U W : Finset ℤ) (hU : ∀ u ∈ U,0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*Y)
    (hW : ∀ w ∈ W,0 ≤ (w:ℝ) ∧ (w:ℝ) ≤ 4*Y)
    (κ : Outer → ℤ) (J : Outer → Finset Label) (lam : Outer → (ℕ×ℕ) → ℂ)
    (A B : Outer → ℕ → ℤ) (α : ℤ → ℂ)
    (hαU : ∀ u ∈ U,‖α u‖ ≤ F) (hαW : ∀ w ∈ W,‖α w‖ ≤ F) :
    let hY₀ := zero_lt_one.trans_le hY
    ‖kernelSum false ψ P hP lam J A B K U W κ α+
      kernelSum true ψ P hP lam J A B K U W κ α‖^2 ≤
      900*(slabScale P Q S T*C)^2*F^4*Y^2*
        (∑ k ∈ K,(actualCorr (modulus k) (κ k) Y hY₀ (J k)
          (kernelCoef false ψ P (slabScale P Q S T) C lam k) (A k) (B k)+
        actualCorr (modulus k) (κ k) Y hY₀ (J k)
          (fun j => star (kernelCoef true ψ P (slabScale P Q S T) C lam k j)) (A k) (B k))) := by
  dsimp only
  have hp := kernel_positive_cauchy ψ hQ hS hT hP hC hY hF hQS
    K hK U W hU hW κ J lam A B α hαU hαW
  have hn := kernel_negative_cauchy ψ hQ hS hT hP hC hY hF hQS
    K hK U W hU hW κ J lam A B α hαU hαW
  calc
    _ ≤ 2*‖kernelSum false ψ P hP lam J A B K U W κ α‖^2+
        2*‖kernelSum true ψ P hP lam J A B K U W κ α‖^2 := norm_add_sq_le _ _
    _ ≤ 2*(450*(slabScale P Q S T*C)^2*F^4*Y^2*
          (∑ k ∈ K,actualCorr (modulus k) (κ k) Y (zero_lt_one.trans_le hY) (J k)
            (kernelCoef false ψ P (slabScale P Q S T) C lam k) (A k) (B k)))+
        2*(450*(slabScale P Q S T*C)^2*F^4*Y^2*
          (∑ k ∈ K,actualCorr (modulus k) (κ k) Y (zero_lt_one.trans_le hY) (J k)
            (fun j => star (kernelCoef true ψ P (slabScale P Q S T) C lam k j)) (A k) (B k))) := add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
        (mul_le_mul_of_nonneg_left hn (by norm_num))
    _ = _ := by rw [sum_add_distrib]; ring

end
end B33ActualFirstKernel

end

section

namespace B33ActualKernelData

open Finset B33ActualCorrelation B33ActualCorrOuter B33ActualFirstKernel
open B33ActualLabelEnvelopes
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def outerSet (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ) : Finset Outer :=
  Qidx.biUnion (fun q => {q} ×ˢ Sidx q)

theorem mem_outerSet {Qidx : Finset ℕ} {Sidx : ℕ → Finset ℕ} {k : Outer} :
    k ∈ outerSet Qidx Sidx ↔ k.1 ∈ Qidx ∧ k.2 ∈ Sidx k.1 := by
  rcases k with ⟨q,s⟩
  simp [outerSet]

theorem outerSet_subset {Q S : ℕ} (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQidx : Qidx ⊆ Ico Q (2*Q))
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) :
    outerSet Qidx Sidx ⊆ Ico Q (2*Q) ×ˢ Ico S (2*S) := by
  intro k hk
  obtain ⟨hq,hs⟩ := mem_outerSet.mp hk
  exact mem_product.mpr ⟨hQidx hq,hSidx k.1 hq hs⟩

theorem sum_outerSet {M : Type*} [AddCommMonoid M]
    (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ) (f : Outer → M) :
    ∑ k ∈ outerSet Qidx Sidx,f k=∑ q ∈ Qidx,∑ s ∈ Sidx q,f (q,s) := by
  unfold outerSet
  rw [sum_biUnion]
  · simp only [sum_product,sum_singleton]
  · intro q hq r hr hqr
    apply disjoint_left.mpr
    intro k hk hkr
    have h₁ : k.1=q := mem_singleton.mp (mem_product.mp hk).1
    have h₂ : k.1=r := mem_singleton.mp (mem_product.mp hkr).1
    exact hqr (h₁.symm.trans h₂)

def budgetCoef (negative : Bool) (ψ : 𝓢(ℝ,ℂ)) (P scale C : ℝ)
    (lam : Outer → (ℕ×ℕ) → ℂ) (k : Outer) (j : Label) : ℂ :=
  if negative then star (kernelCoef true ψ P scale C lam k j)
  else kernelCoef false ψ P scale C lam k j

def kernelData (negative : Bool) (ψ : 𝓢(ℝ,ℂ))
    {P C : ℝ} {Q S B T H : ℕ} (hP : 0 < P) (hC : 0 < C)
    (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T)
    (hψ : ∀ x,‖(𝓕 ψ) x‖ ≤ C) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQidx : Qidx ⊆ Ico Q (2*Q))
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S))
    (data : ∀ q s : ℕ,CorrData q s B T H) (lam : Outer → (ℕ×ℕ) → ℂ)
    (hlam : ∀ q ∈ Qidx,∀ s ∈ Sidx q,∀ j ∈ (data q s).labels,‖lam (q,s) j.1‖ ≤ 1) :
    ∀ q s : ℕ,CorrData q s B T H := fun q s =>
  { data q s with
    coeff := fun j => if q ∈ Qidx ∧ s ∈ Sidx q then
      budgetCoef negative ψ P (slabScale P Q S T) C lam (q,s) j else 0
    coeff_bound := by
      intro j hj
      split_ifs with hactive
      · have hg := label_geometry ((data q s).support hj)
        have hcoef (neg : Bool) := kernelCoef_norm_le neg ψ hP hC hQ hS hT hψ lam
          (q,s) j (mem_Ico.mp (hQidx hactive.1)).1
          (mem_Ico.mp (hSidx q hactive.1 hactive.2)).1 hg.1 hg.2.2.1
          (hlam q hactive.1 s hactive.2 j hj)
        cases negative
        · simpa only [budgetCoef,Bool.false_eq_true,ite_false] using hcoef false
        · simpa only [budgetCoef,ite_true,norm_star] using hcoef true
      · simp }

theorem kernel_data_value (negative : Bool) (ψ : 𝓢(ℝ,ℂ))
    {P C : ℝ} {Q S B T H : ℕ} (hP : 0 < P) (hC : 0 < C)
    (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T)
    (hψ : ∀ x,‖(𝓕 ψ) x‖ ≤ C) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQidx : Qidx ⊆ Ico Q (2*Q))
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S))
    (data : ∀ q s : ℕ,CorrData q s B T H) (lam : Outer → (ℕ×ℕ) → ℂ)
    (hlam : ∀ q ∈ Qidx,∀ s ∈ Sidx q,∀ j ∈ (data q s).labels,‖lam (q,s) j.1‖ ≤ 1)
    (Y : ℝ) (hY : 0 < Y) (q : ℕ) (hq : q ∈ Qidx) (s : ℕ) (hs : s ∈ Sidx q) :
    (kernelData negative ψ hP hC hQ hS hT hψ Qidx Sidx hQidx hSidx data lam hlam q s).value Y hY =
      actualCorr (q*s) (data q s).slope Y hY (data q s).labels
        (budgetCoef negative ψ P (slabScale P Q S T) C lam (q,s))
        (data q s).leftTarget (data q s).rightTarget := by
  unfold CorrData.value kernelData
  simp only [and_self,ite_true,hq,hs]

end
end B33ActualKernelData

end

section

namespace B33SchwartzTail

open Real
open scoped SchwartzMap
noncomputable section

def inverseSquare (n : ℤ) : ℝ := (|(n:ℝ)|^2)⁻¹

theorem inverseSquare_summable : Summable inverseSquare := by
  change Summable (fun n : ℤ => (|(n:ℝ)|^2)⁻¹)
  simpa only [Real.rpow_neg (abs_nonneg _),Real.rpow_ofNat] using
    Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)

def tailWeight (f : 𝓢(ℝ,ℂ)) (a : ℝ) (H : ℕ) (n : ℤ) : ℝ :=
  if H<n.natAbs then a*‖f (a*n)‖ else 0

def tailMass (f : 𝓢(ℝ,ℂ)) (a : ℝ) (H : ℕ) : ℝ := ∑' n : ℤ,tailWeight f a H n

theorem schwartz_tail_bound (f : 𝓢(ℝ,ℂ)) (A : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (a W : ℝ) (H : ℕ),0<a → 0<W → W≤a*((H:ℝ)+1) →
      Summable (tailWeight f a H) ∧ tailMass f a H≤C/(a*W^A) := by
  obtain ⟨K,hK,hdec⟩ := f.decay (A+2) 0
  let B := ∑' n : ℤ,inverseSquare n
  have hB : 0≤B := tsum_nonneg (fun n => by unfold inverseSquare; positivity)
  refine ⟨K*B+1,by positivity,?_⟩
  intro a W H ha hW hcut
  have hp (n : ℤ) : tailWeight f a H n≤(K/(a*W^A))*inverseSquare n := by
    unfold tailWeight
    by_cases hn : H<n.natAbs
    · rw [if_pos hn]
      have hn₀ : n≠0 := by intro hz; subst n; simp only [Int.natAbs_zero] at hn; omega
      have hnR : (n:ℝ)≠0 := by exact_mod_cast hn₀
      have hnabs : 0 < |(n:ℝ)| := abs_pos.mpr hnR
      have hnat : (H:ℝ)+1≤|(n:ℝ)| := by
        have h := Nat.succ_le_iff.2 hn
        have hR : ((H+1:ℕ):ℝ)≤(n.natAbs:ℝ) := by exact_mod_cast h
        simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] using hR
      have hw : W≤a*|(n:ℝ)| := hcut.trans (mul_le_mul_of_nonneg_left hnat ha.le)
      have hd : (a*|(n:ℝ)|)^(A+2)*‖f (a*n)‖≤K := by
        simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_mul,abs_of_pos ha] using hdec (a*n)
      have hsmall : W^A*(a*|(n:ℝ)|)^2*‖f (a*n)‖≤K := by
        calc
          _ ≤ (a*|(n:ℝ)|)^A*(a*|(n:ℝ)|)^2*‖f (a*n)‖ := by gcongr
          _ = (a*|(n:ℝ)|)^(A+2)*‖f (a*n)‖ := by rw [pow_add]
          _ ≤ K := hd
      have he : (K/(a*W^A))*inverseSquare n=K/(a*W^A*|(n:ℝ)|^2) := by
        unfold inverseSquare
        field_simp
      rw [he]
      apply (le_div_iff₀ (by positivity : 0<a*W^A*|(n:ℝ)|^2)).2
      convert hsmall using 1 <;> ring
    · rw [if_neg hn]
      unfold inverseSquare
      positivity
  have hs : Summable (tailWeight f a H) :=
    Summable.of_nonneg_of_le (fun n => by unfold tailWeight; split <;> positivity) hp
      (inverseSquare_summable.mul_left (K/(a*W^A)))
  refine ⟨hs,?_⟩
  unfold tailMass
  calc
    _ ≤ ∑' n : ℤ,(K/(a*W^A))*inverseSquare n :=
      hs.tsum_le_tsum hp (inverseSquare_summable.mul_left (K/(a*W^A)))
    _ = (K*B)/(a*W^A) := by rw [tsum_mul_left]; dsimp only [B]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem floor_cutoff {a : ℝ} (ha : 0<a) (W : ℝ) :
    W≤a*((⌊W/a⌋₊:ℝ)+1) := by
  have h := (Nat.lt_floor_add_one (W/a)).le
  simpa only [mul_comm] using (div_le_iff₀ ha).1 h

end
end B33SchwartzTail

end

section

namespace B33FirstPoissonTail

open Finset B33SchwartzTail
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def tailTerm (ψ : 𝓢(ℝ,ℂ)) (P : ℝ) (hP : 0<P) (M : ℝ)
    (H : ℕ) (phase : ℤ → ℂ) (h : ℤ) : ℂ :=
  if H<h.natAbs then
    B33ProgressionPoisson.frequency (B33WindowDilation.window ψ P hP) M h*phase h
  else 0

theorem first_poisson_tail_bound (ψ : 𝓢(ℝ,ℂ)) (A : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (P M W : ℝ) (hP : 0<P) (H : ℕ) (phase : ℤ → ℂ),
      0<M → 0<W → W ≤ (P/M)*((H:ℝ)+1) → (∀ h,‖phase h‖ ≤ 1) →
      Summable (tailTerm ψ P hP M H phase) ∧
        ‖∑' h : ℤ,tailTerm ψ P hP M H phase h‖ ≤ C*M/(P*W^A) := by
  obtain ⟨C,hC,ht⟩ := schwartz_tail_bound (𝓕 ψ) A
  refine ⟨C,hC,?_⟩
  intro P M W hP H phase hM hW hcut hphase
  obtain ⟨hs,hb⟩ := ht (P/M) W H (div_pos hP hM) hW hcut
  have hdom (h : ℤ) : ‖tailTerm ψ P hP M H phase h‖ ≤
      tailWeight (𝓕 ψ) (P/M) H h := by
    unfold tailTerm tailWeight
    by_cases hh : H<h.natAbs
    · rw [if_pos hh,if_pos hh,B33WindowDilation.frequency_window,norm_mul,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hP hM)]
      exact (mul_le_mul_of_nonneg_left (hphase h)
        (mul_nonneg (div_nonneg hP.le hM.le) (norm_nonneg _))).trans_eq (mul_one _)
    · rw [if_neg hh,if_neg hh,norm_zero]
  refine ⟨Summable.of_norm_bounded hs hdom,?_⟩
  calc
    _  ≤  tailMass (𝓕 ψ) (P/M) H := tsum_of_norm_bounded hs.hasSum hdom
    _  ≤  C/((P/M)*W^A) := hb
    _ = _ := by field_simp <;> ring

theorem uniform_floor_cutoff {P M Mmax W : ℝ}
    (hP : 0<P) (hM : 0<M) (hMmax : 0<Mmax) (hMM : M ≤ Mmax) (hW : 0<W) :
    W ≤ (P/M)*((⌊W*Mmax/P⌋₊:ℝ)+1) := by
  have hbase := floor_cutoff (div_pos hP hMmax) W
  have he : W/(P/Mmax)=W*Mmax/P := by field_simp
  rw [he] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hP.le hM hMM) (by positivity))

theorem finite_label_tail_bound {ι : Type*} (ψ : 𝓢(ℝ,ℂ)) (A : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (L : Finset ι) (P Mmax W G : ℝ) (hP : 0<P)
      (M : ι → ℝ) (r : ι → ℤ → ℂ) (b : ι → ℂ),
      0<Mmax → 0<W → 0 ≤ G → (∀ j ∈ L,0<M j ∧ M j ≤ Mmax) →
      (∀ j ∈ L,∀ h,‖r j h‖ ≤ 1) → (∀ j ∈ L,‖b j‖ ≤ G) →
      ‖∑ j ∈ L,b j*(∑' h : ℤ,
        tailTerm ψ P hP (M j) ⌊W*Mmax/P⌋₊ (r j) h)‖ ≤
          (L.card:ℝ)*G*C*Mmax/(P*W^A) := by
  obtain ⟨C,hC,hTail⟩ := first_poisson_tail_bound ψ A
  refine ⟨C,hC,?_⟩
  intro L P Mmax W G hP M r b hMmax hW hG hM hr hb
  apply (norm_sum_le _ _).trans
  calc
    _  ≤  ∑ _j ∈ L,G*(C*Mmax/(P*W^A)) := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      have hjTail := (hTail P (M j) W hP ⌊W*Mmax/P⌋₊ (r j)
        (hM j hj).1 hW
        (uniform_floor_cutoff hP (hM j hj).1 hMmax (hM j hj).2 hW) (hr j hj)).2
      have hscale : C*M j/(P*W^A) ≤ C*Mmax/(P*W^A) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM j hj).2 hC.le)
          (by positivity)
      exact mul_le_mul (hb j hj) (hjTail.trans hscale) (norm_nonneg _) hG
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end
end B33FirstPoissonTail

end

section

namespace B33ActualTailBudget

open Finset B33ActualSecondCauchy B33PhysicalFiberCount B33ActualRowPhase
open B33RamanujanZeroSum B33FirstPoissonTail
open scoped Classical SchwartzMap
noncomputable section

abbrev TailLabel (γ : Type*) := (γ × (ℤ×ℤ)) × (ℕ×ℕ)

def firstPeriod {γ : Type*} (m : γ → ℕ) (z : TailLabel γ) : ℝ :=
  (m z.1.1:ℝ)*(z.2.1:ℝ)*(z.2.2:ℝ)

def actualTailPhase {γ : Type*} (m : γ → ℕ) (A B : γ → ℕ → ℤ)
    (z : TailLabel γ) (h : ℤ) : ℂ :=
  rowPhase (m z.1.1) z.2.1 z.2.2 h
    (A z.1.1 z.2.1) (B z.1.1 z.2.2) z.1.2.1 z.1.2.2

theorem box_pairs_card_bound (B T : ℕ) : (boxPairs B T).card ≤ (B*T)^2 := by
  rw [boxPairs,card_product,Nat.card_Ico]
  simpa only [pow_two] using Nat.mul_le_mul (Nat.sub_le (B*T) T) (Nat.sub_le (B*T) T)

theorem first_period_box_bound {γ : Type*} (K : Finset γ) (U W : Finset ℤ)
    (m : γ → ℕ) (κ : γ → ℤ) (B T : ℕ) {M0 : ℝ}
    (hM0 : ∀ k ∈ K,(m k:ℝ) ≤ M0) (z : TailLabel γ)
    (hz : z ∈ activeGrid K U W m κ ×ˢ boxPairs B T) :
    firstPeriod m z ≤ M0*((B*T:ℕ):ℝ)^2 := by
  obtain ⟨ha,hr⟩ := mem_product.mp hz
  have hk := (mem_product.mp (mem_filter.mp ha).1).1
  obtain ⟨ht,hv⟩ := mem_product.mp hr
  have htR : (z.2.1:ℝ) ≤ (B*T:ℕ) := by exact_mod_cast (mem_Ico.mp ht).2.le
  have hvR : (z.2.2:ℝ) ≤ (B*T:ℕ) := by exact_mod_cast (mem_Ico.mp hv).2.le
  have hmR : 0 ≤ M0 := (Nat.cast_nonneg (m z.1.1)).trans (hM0 z.1.1 hk)
  unfold firstPeriod
  calc
    _ ≤ (M0*((B*T:ℕ):ℝ))*((B*T:ℕ):ℝ) := mul_le_mul
      (mul_le_mul (hM0 z.1.1 hk) htR (by positivity) hmR) hvR
      (by positivity) (by positivity)
    _ = _ := by ring

theorem full_label_card {γ : Type*} (K : Finset γ) (U W : Finset ℤ)
    (m : γ → ℕ) (κ : γ → ℤ) (B T : ℕ) (L : Finset (TailLabel γ))
    {Y D : ℝ} (hY : 1 ≤ Y) (hD : 0 < D) (hm : ∀ k ∈ K,0 < m k)
    (hDm : ∀ k ∈ K,D ≤ m k) (hK : (K.card:ℝ) ≤ D) (hDY : D ≤ Y)
    (hU : U ⊆ physicalBox Y) (hW : W ⊆ physicalBox Y)
    (hL : L ⊆ activeGrid K U W m κ ×ˢ boxPairs B T) :
    (L.card:ℝ) ≤ 450*(B*T:ℕ)^2*Y^2 := by
  have hcard := card_le_card hL
  rw [card_product] at hcard
  have hreal : (L.card:ℝ) ≤
      ((activeGrid K U W m κ).card:ℝ)*((boxPairs B T).card:ℝ) := by exact_mod_cast hcard
  have hbox : ((boxPairs B T).card:ℝ) ≤ ((B*T:ℕ):ℝ)^2 := by
    exact_mod_cast box_pairs_card_bound B T
  calc
    _ ≤ ((activeGrid K U W m κ).card:ℝ)*((boxPairs B T).card:ℝ) := hreal
    _ ≤ (450*Y^2)*((B*T:ℕ):ℝ)^2 := mul_le_mul
      (active_grid_small_moduli K U W m κ hY hD hm hDm hK hDY hU hW)
      hbox (by positivity) (by positivity)
    _ = _ := by push_cast; ring

theorem full_actual_tail {γ : Type*} (ψ : 𝓢(ℝ,ℂ)) (order : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ (K : Finset γ) (U W : Finset ℤ)
      (m : γ → ℕ) (κ : γ → ℤ) (B T : ℕ) (L : Finset (TailLabel γ))
      (A E : γ → ℕ → ℤ) (P Mmax Cut G Y D : ℝ) (hP : 0 < P)
      (b : TailLabel γ → ℂ),
      1 ≤ Y → 0 < D → (∀ k ∈ K,0 < m k) →
      (∀ k ∈ K,D ≤ m k) → (K.card:ℝ) ≤ D → D ≤ Y →
      U ⊆ physicalBox Y → W ⊆ physicalBox Y → 0 < T →
      L ⊆ activeGrid K U W m κ ×ˢ boxPairs B T →
      0 < Mmax → 0 < Cut → 0 ≤ G →
      (∀ z ∈ L,firstPeriod m z ≤ Mmax) → (∀ z ∈ L,‖b z‖ ≤ G) →
      ‖∑ z ∈ L,b z*(∑' h : ℤ,
        tailTerm ψ P hP (firstPeriod m z) ⌊Cut*Mmax/P⌋₊ (actualTailPhase m A E z) h)‖ ≤
          450*((B*T:ℕ):ℝ)^2*Y^2*G*C*Mmax/(P*Cut^order) := by
  obtain ⟨C,hC,ht⟩ := finite_label_tail_bound (ι:=TailLabel γ) ψ order
  refine ⟨C,hC,?_⟩
  intro K U W m κ B T L A E P Mmax Cut G Y D hP b
    hY hD hm hDm hK hDY hU hW hT hL hMmax hCut hG hM hb
  have hpositive (z : TailLabel γ) (hz : z ∈ L) : 0 < firstPeriod m z := by
    obtain ⟨hactive,hrow⟩ := mem_product.mp (hL hz)
    have hk := (mem_product.mp (mem_filter.mp hactive).1).1
    obtain ⟨ht,hv⟩ := mem_product.mp hrow
    have hmt : (0:ℝ) < m z.1.1 := by exact_mod_cast hm z.1.1 hk
    have ht₀ : (0:ℝ) < z.2.1 := by exact_mod_cast hT.trans_le (mem_Ico.mp ht).1
    have hv₀ : (0:ℝ) < z.2.2 := by exact_mod_cast hT.trans_le (mem_Ico.mp hv).1
    unfold firstPeriod
    positivity
  have hh := ht L P Mmax Cut G hP (firstPeriod m) (actualTailPhase m A E) b
    hMmax hCut hG (fun z hz => ⟨hpositive z hz,hM z hz⟩)
    (fun z _ h => B33SignedFirstFrequencies.rowPhase_norm_le _ _ _ _ _ _ _ _) hb
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard := full_label_card K U W m κ B T L hY hD hm hDm hK hDY hU hW hL
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard hG) hC.le) hMmax.le

end
end B33ActualTailBudget

end

section

namespace B33ActualSourceLoss

open Filter Real ArithmeticFunction B33UniformDivisorCap B33RHKernelMain
open scoped Classical
noncomputable section

theorem eventually_cap_log_power (m k : ℕ) {s C : ℝ}
    (hs : (m:ℝ)/32768 < s) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,C*(divisorCap N:ℝ)^m*(L N)^k ≤ (N:ℝ)^s := by
  have hlog := B33LogPower.eventually_log_le_rpow k
    (s:=s-(m:ℝ)/32768) (c:=1/C) (by linarith) (by positivity)
  filter_upwards [eventually_cap_small,hlog,eventually_ge_atTop (1:ℕ)] with N hcap hlogN hN
  have hNr : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hL : 0 ≤ L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  calc
    _ ≤ C*((N:ℝ)^(1/32768:ℝ))^m*((1/C)*(N:ℝ)^(s-(m:ℝ)/32768)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap m) hC.le) hlogN (by positivity) (by positivity)
    _ = _ := by
      rw [←Real.rpow_mul_natCast hNr.le]
      have he : C*(N:ℝ)^((1/32768:ℝ)*(m:ℝ))*((1/C)*(N:ℝ)^(s-(m:ℝ)/32768)) =
          (N:ℝ)^((1/32768:ℝ)*(m:ℝ))*(N:ℝ)^(s-(m:ℝ)/32768) := by field_simp
      rw [he,←Real.rpow_add hNr]
      congr 1
      ring

def sourceLoss (C : ℝ) (k N g : ℕ) : ℝ :=
  C*(B33MovingBoundaryMass.tau g)^4*(divisorCap N:ℝ)^4*(L N)^k

theorem eventually_source_loss_small {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ g : ℕ,0 < g → g ≤ N →
      sourceLoss C k N g ≤ (N:ℝ)^(1/512:ℝ) := by
  filter_upwards [eventually_cap_log_power 8 k (C:=C) (s:=1/512) (by norm_num) hC]
    with N hsmall
  intro g hg hgN
  have hτ : B33MovingBoundaryMass.tau g ≤ (divisorCap N:ℝ) := by
    unfold B33MovingBoundaryMass.tau
    exact_mod_cast divisor_le_cap hg hgN
  have hτ₀ : 0 ≤ B33MovingBoundaryMass.tau g := by unfold B33MovingBoundaryMass.tau; positivity
  have hL : 0 ≤ L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  calc
    _ ≤ C*(divisorCap N:ℝ)^4*(divisorCap N:ℝ)^4*(L N)^k := by
      unfold sourceLoss
      gcongr
    _ = C*(divisorCap N:ℝ)^8*(L N)^k := by ring
    _ ≤ _ := hsmall

theorem mangoldt_norm_le_log {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    ‖(vonMangoldt n:ℂ)‖ ≤ L N := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  have hlog : Real.log (n:ℝ) ≤ Real.log (N:ℝ) :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnN)
  exact (vonMangoldt_le_log.trans
    hlog).trans
      (by unfold L; linarith)

theorem beta_norm_bound {N g q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (hqN : q ≤ N) (hpN : p ≤ N) :
    ‖(B33MovingBoundaryMass.tau g:ℂ)*(vonMangoldt q:ℂ)*(vonMangoldt p:ℂ)‖ ≤
      B33MovingBoundaryMass.tau g*(L N)^2 := by
  have hτ : 0 ≤ B33MovingBoundaryMass.tau g := by unfold B33MovingBoundaryMass.tau; positivity
  have hL : 0 ≤ L N := by unfold L; linarith [Real.log_natCast_nonneg N]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ]
  calc
    _ ≤ (B33MovingBoundaryMass.tau g*L N)*L N := mul_le_mul
      (mul_le_mul_of_nonneg_left (mangoldt_norm_le_log hq hqN) hτ)
      (mangoldt_norm_le_log hp hpN) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem eventually_cauchy_normalizations {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ g : ℕ,0 < g → g ≤ N →
      C*(L N)^k*(B33MovingBoundaryMass.tau g*(L N)^2)^4*(divisorCap N:ℝ)^4 ≤
        (N:ℝ)^(1/512:ℝ) := by
  filter_upwards [eventually_source_loss_small hC (k+8)] with N hsmall
  intro g hg hgN
  calc
    _ = sourceLoss C (k+8) N g := by unfold sourceLoss; rw [pow_add]; ring
    _ ≤ _ := hsmall g hg hgN

end
end B33ActualSourceLoss

end

section

namespace B33ActualTailN

open Finset Filter Real B33ActualCutoff B33ActualKernelData B33ActualFirstKernel
open B33ActualTailBudget B33ActualSecondCauchy B33PhysicalFiberCount B33RamanujanZeroSum
open B33FirstPoissonTail B33UniformDivisorCap
open scoped Classical SchwartzMap
noncomputable section

def tailCoefficient (lam : Outer → (ℕ×ℕ) → ℂ) (α : ℤ → ℂ) (z : TailLabel Outer) : ℂ :=
  lam z.1.1 z.2*α z.1.2.1*star (α z.1.2.2)

set_option maxHeartbeats 800000 in

theorem actual_tail_N (ψ : 𝓢(ℝ,ℂ)) :
    ∀ᶠ N : ℕ in atTop,∀ (Q S B T : ℕ),0 < Q → 0 < S → 1 ≤ B → 0 < T →
      maxPeriod Q S B T ≤ N →
      ∀ (Y P : ℝ) (hP : 0 < P),1 ≤ Y → Y ≤ N → 1 ≤ P → (Q:ℝ)*S ≤ Y →
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      ∀ (U V : Finset ℤ) (κ : Outer → ℤ) (A E : Outer → ℕ → ℤ)
        (lam : Outer → (ℕ×ℕ) → ℂ) (α : ℤ → ℂ) (J : Finset (TailLabel Outer)),
      U ⊆ physicalBox Y → V ⊆ physicalBox Y →
      J ⊆ activeGrid (outerSet Qidx Sidx) U V modulus κ ×ˢ boxPairs B T →
      (∀ z ∈ J,‖lam z.1.1 z.2‖ ≤ 1) →
      (∀ u ∈ U,‖α u‖ ≤ (divisorCap N:ℝ)) →
      (∀ v ∈ V,‖α v‖ ≤ (divisorCap N:ℝ)) →
      ‖∑ z ∈ J,tailCoefficient lam α z*(∑' h : ℤ,
        tailTerm ψ P hP (firstPeriod modulus z) (cutoff N Q S B T P)
          (actualTailPhase modulus A E z) h)‖ ≤ (N:ℝ)^(-8:ℝ) := by
  obtain ⟨C,hC,hTail⟩ := full_actual_tail (γ:=Outer) ψ 32768
  have hconst := B33LogPower.eventually_log_le_rpow 0
    (s:=1) (c:=1/(450*C)) (by norm_num) (by positivity)
  filter_upwards [eventually_cap_small,hconst,eventually_ge_atTop (2:ℕ)] with N hcap hconstN hN
  intro Q S B T hQ hS hB hT hMax Y P hP hY hYN hP₁ hQS Qidx Sidx hQidx hSidx
    U V κ A E lam α J hU hV hJ hlam hαU hαV
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn : (0:ℝ) < N := zero_lt_one.trans hNr
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hBT₀ : 0 < B*T := Nat.mul_pos hB₀ hT
  have hMax₀ : 0 < maxPeriod Q S B T := by unfold maxPeriod; positivity
  have hMaxR : (maxPeriod Q S B T:ℝ) ≤ N := by exact_mod_cast hMax
  have hCut : 0 < cut N := Real.rpow_pos_of_pos hn _
  have hcapN : (divisorCap N:ℝ) ≤ N := hcap.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr.le
      (by norm_num : (1/32768:ℝ) ≤ 1))
  have hBT : ((B*T:ℕ):ℝ)^2 ≤ N := by
    have hh : (B*T)^2 ≤ maxPeriod Q S B T := by
      unfold maxPeriod
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast hh.trans hMax
  have hKC : ((outerSet Qidx Sidx).card:ℝ) ≤ (Q:ℝ)*S := by
    have hh := card_le_card (outerSet_subset Qidx Sidx hQidx hSidx)
    rw [card_product,Nat.card_Ico,Nat.card_Ico,
      show 2*Q-Q=Q by omega,show 2*S-S=S by omega] at hh
    exact_mod_cast hh
  have hm (k : Outer) (hk : k ∈ outerSet Qidx Sidx) : 0 < modulus k := by
    obtain ⟨hq,hs⟩ := mem_outerSet.mp hk
    exact Nat.mul_pos (hQ.trans_le (mem_Ico.mp (hQidx hq)).1)
      (hS.trans_le (mem_Ico.mp (hSidx k.1 hq hs)).1)
  have hDm (k : Outer) (hk : k ∈ outerSet Qidx Sidx) : (Q:ℝ)*S ≤ modulus k := by
    obtain ⟨hq,hs⟩ := mem_outerSet.mp hk
    exact_mod_cast Nat.mul_le_mul (mem_Ico.mp (hQidx hq)).1
      (mem_Ico.mp (hSidx k.1 hq hs)).1
  have hM0 (k : Outer) (hk : k ∈ outerSet Qidx Sidx) : (modulus k:ℝ) ≤ 4*(Q:ℝ)*S := by
    obtain ⟨hq,hs⟩ := mem_outerSet.mp hk
    have hh := Nat.mul_le_mul (mem_Ico.mp (hQidx hq)).2.le
      (mem_Ico.mp (hSidx k.1 hq hs)).2.le
    have hh' : modulus k ≤ 4*Q*S := calc
      _ ≤ (2*Q)*(2*S) := hh
      _ = _ := by ring
    exact_mod_cast hh'
  have hPeriods (z : TailLabel Outer) (hz : z ∈ J) : firstPeriod modulus z ≤ maxPeriod Q S B T := by
    have hh := first_period_box_bound (outerSet Qidx Sidx) U V modulus κ B T hM0 z (hJ hz)
    convert hh using 1 <;> (unfold maxPeriod; push_cast; ring)
  have hb (z : TailLabel Outer) (hz : z ∈ J) : ‖tailCoefficient lam α z‖ ≤ (divisorCap N:ℝ)^2 := by
    obtain ⟨ha,hr⟩ := mem_product.mp (hJ hz)
    have hzprod := mem_product.mp (mem_filter.mp ha).1
    have hu := (mem_product.mp hzprod.2).1
    have hv := (mem_product.mp hzprod.2).2
    unfold tailCoefficient
    rw [norm_mul,norm_mul,norm_star]
    calc
      _ ≤ (1*(divisorCap N:ℝ))*(divisorCap N:ℝ) :=
        mul_le_mul (mul_le_mul (hlam z hz) (hαU _ hu) (norm_nonneg _) (by norm_num))
          (hαV _ hv) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hRaw := hTail (outerSet Qidx Sidx) U V modulus κ B T J A E P
    (maxPeriod Q S B T:ℝ) (cut N) ((divisorCap N:ℝ)^2) Y ((Q:ℝ)*S) hP
    (tailCoefficient lam α) hY (by positivity) hm hDm hKC hQS hU hV hT hJ
    (by exact_mod_cast hMax₀) hCut (by positivity) hPeriods hb
  have hCsmall : 450*C ≤ (N:ℝ) := by
    simp only [pow_zero,Real.rpow_one] at hconstN
    have he : (1/(450*C))*(N:ℝ)=(N:ℝ)/(450*C) := by ring
    rw [he] at hconstN
    exact (one_le_div (by positivity : 0 < 450*C)).1 hconstN
  have hNum : 450*((B*T:ℕ):ℝ)^2*Y^2*(divisorCap N:ℝ)^2*C*(maxPeriod Q S B T:ℝ) ≤ (N:ℝ)^7 := calc
    _ ≤ 450*(N:ℝ)*(N:ℝ)^2*(N:ℝ)^2*C*(N:ℝ) := by gcongr
    _ = (450*C)*(N:ℝ)^6 := by ring
    _ ≤ (N:ℝ)*(N:ℝ)^6 := mul_le_mul_of_nonneg_right hCsmall (by positivity)
    _ = _ := by ring
  have hCutPow : (cut N)^32768=(N:ℝ)^16 := by
    unfold cut
    rw [←Real.rpow_mul_natCast hn.le]
    norm_num
  calc
    _ ≤ 450*((B*T:ℕ):ℝ)^2*Y^2*(divisorCap N:ℝ)^2*C*(maxPeriod Q S B T:ℝ)/
        (P*(cut N)^32768) := by simpa only [cutoff] using hRaw
    _ ≤ (N:ℝ)^7/(P*(cut N)^32768) := div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ (N:ℝ)^7/(cut N)^32768 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_left (by positivity) hP₁)
    _ = (N:ℝ)^(-9:ℝ) := by
      rw [hCutPow,←Real.rpow_natCast (N:ℝ) 7,←Real.rpow_natCast (N:ℝ) 16,←Real.rpow_sub hn]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num)

end
end B33ActualTailN

end

section

namespace B33FiniteCornerKernel

open Finset B33ActualFirstKernel B33ActualSecondCauchy B33ActualTailBudget B33ActualTailN
open B33ActualRowPhase B33ActualCorrelation B33SignedFirstFrequencies
open scoped Classical SchwartzMap
noncomputable section

def labelSet (K : Finset Outer) (J : Outer → Finset (ℕ×ℕ))
    (U V : Finset ℤ) (κ : Outer → ℤ) : Finset (TailLabel Outer) :=
  (activeGrid K U V modulus κ).biUnion (fun z => {z} ×ˢ J z.1)

theorem mem_labelSet {K : Finset Outer} {J : Outer → Finset (ℕ×ℕ)}
    {U V : Finset ℤ} {κ : Outer → ℤ} {z : TailLabel Outer} :
    z ∈ labelSet K J U V κ ↔ z.1 ∈ activeGrid K U V modulus κ ∧ z.2 ∈ J z.1.1 := by
  rcases z with ⟨z,p⟩
  simp [labelSet]

theorem labelSet_subset {K : Finset Outer} {J : Outer → Finset (ℕ×ℕ)}
    {U V : Finset ℤ} {κ : Outer → ℤ} {B T : ℕ}
    (hJ : ∀ k ∈ K,J k ⊆ B33RamanujanZeroSum.boxPairs B T) :
    labelSet K J U V κ ⊆ activeGrid K U V modulus κ ×ˢ B33RamanujanZeroSum.boxPairs B T := by
  intro z hz
  obtain ⟨ha,hp⟩ := mem_labelSet.mp hz
  have hk := (mem_product.mp (mem_filter.mp ha).1).1
  exact mem_product.mpr ⟨ha,hJ z.1.1 hk hp⟩

theorem sum_labelSet (K : Finset Outer) (J : Outer → Finset (ℕ×ℕ))
    (U V : Finset ℤ) (κ : Outer → ℤ) (f : TailLabel Outer → ℂ) :
    ∑ z ∈ labelSet K J U V κ,f z=
      ∑ z ∈ activeGrid K U V modulus κ,∑ p ∈ J z.1,f (z,p) := by
  unfold labelSet
  rw [sum_biUnion]
  · simp only [sum_product,sum_singleton]
  · intro z hz w hw hzw
    apply disjoint_left.mpr
    intro x hx hxw
    exact hzw ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
      (mem_singleton.mp (mem_product.mp hxw).1))

def dualRow (ψ : 𝓢(ℝ,ℂ)) (P : ℝ) (hP : 0 < P)
    (A B : Outer → ℕ → ℤ) (z : TailLabel Outer) (h : ℤ) : ℂ :=
  B33ProgressionPoisson.frequency (B33WindowDilation.window ψ P hP)
    (firstPeriod modulus z) h*actualTailPhase modulus A B z h

theorem kernel_as_label_sum (negative : Bool) (ψ : 𝓢(ℝ,ℂ)) (P : ℝ) (hP : 0 < P)
    (K : Finset Outer) (J : Outer → Finset (ℕ×ℕ)) (H : ℕ)
    (U V : Finset ℤ) (κ : Outer → ℤ) (A B : Outer → ℕ → ℤ)
    (lam : Outer → (ℕ×ℕ) → ℂ) (α : ℤ → ℂ) :
    kernelSum negative ψ P hP lam (fun k => J k ×ˢ Ioc 0 H) A B K U V κ α=
      ∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*
        (∑ h ∈ Ioc 0 H,dualRow ψ P hP A B z (if negative then -(h:ℤ) else (h:ℤ))) := by
  unfold kernelSum kernelInner
  rw [sum_labelSet]
  apply sum_congr rfl
  intro z _
  simp only [sum_product,mul_sum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro h _
  cases negative <;>
    simp only [signedFrequency,signedPhase,Bool.false_eq_true,ite_false,ite_true,
      negativePhase,phase,dualRow,tailCoefficient,actualTailPhase,firstPeriod,period,
      modulus,Nat.cast_mul] <;> ring

theorem label_sum_as_source (K : Finset Outer) (J : Outer → Finset (ℕ×ℕ))
    (U V : Finset ℤ) (κ : Outer → ℤ) (f : TailLabel Outer → ℂ) :
    ∑ z ∈ labelSet K J U V κ,f z=
      ∑ k ∈ K,∑ p ∈ J k,∑ u ∈ U,∑ v ∈ V,
        if (v:ZMod (modulus k))=(κ k:ZMod (modulus k))*(u:ZMod (modulus k)) then
          f ((k,(u,v)),p) else 0 := by
  rw [sum_labelSet]
  unfold activeGrid
  rw [sum_filter]
  simp only [sum_product]
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ u ∈ U,∑ v ∈ V,∑ p ∈ J k,
        if (v:ZMod (modulus k))=(κ k:ZMod (modulus k))*(u:ZMod (modulus k)) then
          f ((k,(u,v)),p) else 0 := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      split_ifs <;> simp only [ite_true,ite_false,sum_const_zero]
    _ = _ := by
      symm
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]

end
end B33FiniteCornerKernel

end

section

namespace B33OriginalPairGrouping

open Finset ArithmeticFunction B33OriginalRowGrouping
open scoped Classical
noncomputable section

def reducedPairs (D : Finset ℕ) (s : ℕ) : Finset (ℕ×ℕ) :=
  ((D.image (fun d => d/s)) ×ˢ (D.image (fun d => d/s))).filter
    (fun z => s*z.1 ∈ D ∧ s*z.2 ∈ D ∧ z.1.Coprime z.2)

def pairLam (n g : ℕ) (E : ℕ → Finset ℕ) (k : ℕ×ℕ) (z : ℕ×ℕ) : ℂ :=
  if (k.2*z.1).gcd (k.2*z.2)=k.2 then
    rowLam n g E k.1 (k.2*z.1)*star (rowLam n g E k.1 (k.2*z.2)) else 0

def activePairs (n g q s : ℕ) (E : ℕ → Finset ℕ) (D : Finset ℕ) : Finset (ℕ×ℕ) :=
  (reducedPairs D s).filter (fun z => pairLam n g E (q,s) z≠0)

def activeLabels (n g q s : ℕ) (E : ℕ → Finset ℕ) (D : Finset ℕ) (H : ℕ) :
    Finset ((ℕ×ℕ)×ℕ) := activePairs n g q s E D ×ˢ Ioc 0 H

theorem activePairs_sum (n g q s : ℕ) (E : ℕ → Finset ℕ) (D : Finset ℕ)
    (F : ℕ×ℕ → ℂ) :
    (∑ z ∈ reducedPairs D s,pairLam n g E (q,s) z*F z)=
      ∑ z ∈ activePairs n g q s E D,pairLam n g E (q,s) z*F z := by
  unfold activePairs
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases hz : pairLam n g E (q,s) z=0 <;> simp only [hz,ne_eq,not_true_eq_false,
    not_false_eq_true,ite_true,ite_false,zero_mul]

theorem pairLam_norm_le (n g : ℕ) (E : ℕ → Finset ℕ) (k z : ℕ×ℕ) :
    ‖pairLam n g E k z‖ ≤ 1 := by
  unfold pairLam
  split
  · rw [norm_mul,norm_star]
    simpa only [one_mul] using mul_le_mul (rowLam_norm_le _ _ _ _ _)
      (rowLam_norm_le _ _ _ _ _) (norm_nonneg _) zero_le_one
  · simp only [norm_zero,zero_le_one]

theorem reduced_pair_gcd (D : Finset ℕ) (s : ℕ) (z : ℕ×ℕ)
    (hz : z ∈ reducedPairs D s) : (s*z.1).gcd (s*z.2)=s := by
  have hc := (mem_filter.mp hz).2.2.2
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

theorem reduced_pair_reindex (D : Finset ℕ) (s : ℕ) (hs : 0 < s) (f : ℕ×ℕ → ℂ) :
    (∑ p ∈ (D ×ˢ D).filter (fun p => p.1.gcd p.2=s),f p)=
      ∑ z ∈ reducedPairs D s,f (s*z.1,s*z.2) := by
  symm
  apply sum_bij (fun z _ => (s*z.1,s*z.2))
  · intro z hz
    obtain ⟨_,hzD,hzE,_⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hzD,hzE⟩,reduced_pair_gcd D s z hz⟩
  · intro z _ z' _ he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.fst he))
      (Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.snd he))
  · intro p hp
    obtain ⟨hpD,hG⟩ := mem_filter.mp hp
    obtain ⟨hd,he⟩ := mem_product.mp hpD
    have hsd : s∣p.1 := hG ▸ Nat.gcd_dvd_left p.1 p.2
    have hse : s∣p.2 := hG ▸ Nat.gcd_dvd_right p.1 p.2
    have hdback : s*(p.1/s)=p.1 := Nat.mul_div_cancel' hsd
    have heback : s*(p.2/s)=p.2 := Nat.mul_div_cancel' hse
    have hcp : (p.1/s).Coprime (p.2/s) := by
      have hpos : 0 < p.1.gcd p.2 := hG.symm ▸ hs
      simpa only [hG] using Nat.coprime_div_gcd_div_gcd hpos
    refine ⟨(p.1/s,p.2/s),mem_filter.mpr ⟨?_,?_,?_,hcp⟩,?_⟩
    · exact mem_product.mpr ⟨mem_image_of_mem (fun d => d/s) hd,mem_image_of_mem (fun d => d/s) he⟩
    · simpa only [hdback] using hd
    · simpa only [heback] using he
    · exact Prod.ext hdback heback
  · intro z _
    rfl

theorem pair_fiber_reindex (n g q s : ℕ) (E : ℕ → Finset ℕ)
    (D : Finset ℕ) (hs : 0 < s) (F : ℕ → ℕ → ℂ) :
    (∑ p ∈ D ×ˢ D,if p.1.gcd p.2=s then
      rowLam n g E q p.1*star (rowLam n g E q p.2)*F p.1 p.2 else 0)=
      ∑ z ∈ reducedPairs D s,pairLam n g E (q,s) z*F (s*z.1) (s*z.2) := by
  rw [←sum_filter,reduced_pair_reindex D s hs]
  apply sum_congr rfl
  intro z hz
  simp only [pairLam,reduced_pair_gcd D s z hz,ite_true]

theorem pair_sum_by_gcd (n g q : ℕ) (E : ℕ → Finset ℕ)
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (F : ℕ → ℕ → ℂ) :
    (∑ d ∈ D,∑ e ∈ D,rowLam n g E q d*star (rowLam n g E q e)*F d e)=
      ∑ s ∈ (D ×ˢ D).image (fun p => p.1.gcd p.2),
        ∑ z ∈ reducedPairs D s,pairLam n g E (q,s) z*F (s*z.1) (s*z.2) := by
  let G := (D ×ˢ D).image (fun p => p.1.gcd p.2)
  have hmaps (p : ℕ×ℕ) (hp : p ∈ D ×ˢ D) : p.1.gcd p.2 ∈ G := mem_image_of_mem _ hp
  have hsum := sum_fiberwise_of_maps_to hmaps
    (fun p : ℕ×ℕ => rowLam n g E q p.1*star (rowLam n g E q p.2)*F p.1 p.2)
  have heq : (∑ d ∈ D,∑ e ∈ D,rowLam n g E q d*star (rowLam n g E q e)*F d e)=
      ∑ p ∈ D ×ˢ D,rowLam n g E q p.1*star (rowLam n g E q p.2)*F p.1 p.2 := by
    rw [sum_product]
  rw [heq,←hsum]
  apply sum_congr rfl
  intro s hs
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  have hspos := Nat.gcd_pos_of_pos_left p.2 (hD p.1 (mem_product.mp hp).1)
  calc
    _ = ∑ z ∈ reducedPairs D (p.1.gcd p.2),
        rowLam n g E q ((p.1.gcd p.2)*z.1)*
          star (rowLam n g E q ((p.1.gcd p.2)*z.2))*
            F ((p.1.gcd p.2)*z.1) ((p.1.gcd p.2)*z.2) :=
      reduced_pair_reindex D (p.1.gcd p.2) hspos _
    _ = _ := by
      apply sum_congr rfl
      intro z hz
      simp only [pairLam,reduced_pair_gcd D _ z hz,ite_true]

theorem rowLam_squarefree {n g q d : ℕ} (E : ℕ → Finset ℕ)
    (h : rowLam n g E q d≠0) : Squarefree d := by
  have hs := rowLam_support E h
  have hμ : moebius (g*d)≠0 := by
    intro hz
    apply h
    simp [rowLam,hs,hz]
  have hgd := moebius_ne_zero_iff_squarefree.mp hμ
  exact (Nat.squarefree_mul_iff.mp hgd).2.2

theorem pairLam_rows_nonzero {n g q s t v : ℕ} (E : ℕ → Finset ℕ)
    (h : pairLam n g E (q,s) (t,v)≠0) :
    rowLam n g E q (s*t)≠0 ∧ rowLam n g E q (s*v)≠0 := by
  unfold pairLam at h
  split at h
  · obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h
    exact ⟨hl,fun hz => hr (by rw [hz,star_zero])⟩
  · exact False.elim (h rfl)

theorem pairLam_shared_coprime {n g q s t v : ℕ} (E : ℕ → Finset ℕ)
    (h : pairLam n g E (q,s) (t,v)≠0) : s.Coprime v := by
  have hrow := (pairLam_rows_nonzero E h).2
  exact Nat.coprime_of_squarefree_mul (rowLam_squarefree E hrow)

theorem pairLam_primitive {n g q s t v : ℕ} (E : ℕ → Finset ℕ)
    (hs : 0 < s) (h : pairLam n g E (q,s) (t,v)≠0) : t.Coprime v := by
  have hG : (s*t).gcd (s*v)=s := by
    unfold pairLam at h
    split at h
    · assumption
    · exact False.elim (h rfl)
  rw [Nat.gcd_mul_left] at hG
  apply Nat.coprime_iff_gcd_eq_one.mpr
  exact Nat.eq_of_mul_eq_mul_left hs (by simpa only [mul_one] using hG)

theorem pairLam_phase_coprime {n g q s t v : ℕ} (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ B33CenteredMixed.smallPrimes n) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (B33FrozenData.U n)) (h : pairLam n g E (q,s) (t,v)≠0) :
    ((q*s)*t).Coprime v := by
  have hright := (pairLam_rows_nonzero E h).2
  have hqv : q.Coprime v := (rowLam_q_coprime hg hq E hE hright).coprime_dvd_right
    (dvd_mul_left v s)
  have hsv := pairLam_shared_coprime E h
  have htv := pairLam_primitive E hs h
  exact Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hqv,hsv⟩,htv⟩

theorem activeLabels_valid {n g q s H : ℕ} (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ B33CenteredMixed.smallPrimes n) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (B33FrozenData.U n)) (D : Finset ℕ)
    (hD : ∀ d ∈ D,0 < d) (j : (ℕ×ℕ)×ℕ)
    (hj : j ∈ activeLabels n g q s E D H) :
    0 < j.1.1 ∧ 0 < j.1.2 ∧ ((q*s)*j.1.1).Coprime j.1.2 := by
  have hp := (mem_product.mp hj).1
  obtain ⟨hr,hne⟩ := mem_filter.mp hp
  have htD := (mem_filter.mp hr).2.1
  have hvD := (mem_filter.mp hr).2.2.1
  have ht : 0 < j.1.1 := by
    by_contra hn
    have hz : j.1.1=0 := by omega
    have hh := hD _ htD
    rw [hz,mul_zero] at hh
    omega
  have hv : 0 < j.1.2 := by
    by_contra hn
    have hz : j.1.2=0 := by omega
    have hh := hD _ hvD
    rw [hz,mul_zero] at hh
    omega
  exact ⟨ht,hv,pairLam_phase_coprime hg hs hq E hE hne⟩

end
end B33OriginalPairGrouping

end

section

namespace B33ActualFirstSupport

open scoped Classical
noncomputable section

theorem units_of_hit {M : ℕ} (p u a : ℤ) (ha : IsUnit (a:ZMod M))
    (hh : p*u ≡ a [ZMOD (M:ℤ)]) :
    IsUnit (p:ZMod M) ∧ IsUnit (u:ZMod M) := by
  have he : (p:ZMod M)*(u:ZMod M)=(a:ZMod M) := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ M).2 hh
    simpa only [Int.cast_mul] using h
  exact ⟨isUnit_of_mul_isUnit_left (he ▸ ha),isUnit_of_mul_isUnit_right (he ▸ ha)⟩

theorem pair_hits_support {m t v : ℕ} (p u w a b κ : ℤ)
    (ha : IsUnit (a:ZMod (m*t))) (hb : IsUnit (b:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m))
    (hleft : p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)])
    (hright : p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)]) :
    IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v)) ∧
      (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) := by
  have hu := units_of_hit p u a ha hleft
  have hw := units_of_hit p w b hb hright
  have hmleft := hleft.of_dvd (show (m:ℤ)∣((m*t:ℕ):ℤ) by
    exact_mod_cast dvd_mul_right m t)
  have hmright := hright.of_dvd (show (m:ℤ)∣((m*v:ℕ):ℤ) by
    exact_mod_cast dvd_mul_right m v)
  have hpu : (p:ZMod m)*(u:ZMod m)=(a:ZMod m) := by
    simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ m).2 hmleft
  have hpw : (p:ZMod m)*(w:ZMod m)=(b:ZMod m) := by
    simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ m).2 hmright
  have hp : IsUnit (p:ZMod m) :=
    ((B33PhysicalCRTCompletion.unit_mul_moduli p m t).1 hu.1).1
  refine ⟨hu.2,hw.2,hp.mul_left_cancel ?_⟩
  calc
    _ = (b:ZMod m) := hpw
    _ = (κ:ZMod m)*(a:ZMod m) := hba
    _ = (κ:ZMod m)*((p:ZMod m)*(u:ZMod m)) := by rw [hpu]
    _ = _ := by ring

theorem pair_hit_indicator_mask {m t v : ℕ} (p u w a b κ : ℤ)
    (ha : IsUnit (a:ZMod (m*t))) (hb : IsUnit (b:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m)) :
    (if p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧ p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)]
      then (1:ℂ) else 0)=
    (if IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v)) ∧
      (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then
      (if p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧ p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)]
        then (1:ℂ) else 0) else 0) := by
  by_cases hh : p*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧ p*w ≡ b [ZMOD ((m*v:ℕ):ℤ)]
  · simp [hh,pair_hits_support p u w a b κ ha hb hba hh.1 hh.2]
  · simp only [hh,ite_false,ite_self]

end
end B33ActualFirstSupport

end

section

namespace B33FirstZeroCount

open Finset B33FinePairFactor B33ActualRowPoint B33ActualRowPhase B33ActualFirstSupport
open B33PhysicalCRTCompletion
open scoped Classical
noncomputable section

theorem hit_pair_int (mt mv a b p u w : ℕ) :
    hit mt a p u*star (hit mv b p w)=
      if (p:ℤ)*(u:ℤ) ≡ (a:ℤ) [ZMOD (mt:ℤ)] ∧
        (p:ℤ)*(w:ℤ) ≡ (b:ℤ) [ZMOD (mv:ℤ)] then (1:ℂ) else 0 := by
  have hleft : p*u ≡ a [MOD mt] ↔
      (p:ℤ)*(u:ℤ) ≡ (a:ℤ) [ZMOD (mt:ℤ)] := by
    simpa only [Nat.cast_mul] using (Int.natCast_modEq_iff (a:=p*u) (b:=a) (n:=mt)).symm
  have hright : p*w ≡ b [MOD mv] ↔
      (p:ℤ)*(w:ℤ) ≡ (b:ℤ) [ZMOD (mv:ℤ)] := by
    simpa only [Nat.cast_mul] using (Int.natCast_modEq_iff (a:=p*w) (b:=b) (n:=mv)).symm
  unfold hit
  simp only [hleft,hright]
  split_ifs <;> simp_all

def unitPairCount (m t v : ℕ) (a b u w : ℤ) [NeZero ((m*t)*v)] : ℂ :=
  ∑ p : (ZMod ((m*t)*v))ˣ,
    if (p.val.val:ℤ)*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧
      (p.val.val:ℤ)*w ≡ b [ZMOD ((m*v:ℕ):ℤ)] then 1 else 0

theorem unit_pair_count_zero {m t v : ℕ}
    [NeZero m] [NeZero v] [NeZero (m*t)] [NeZero ((m*t)*v)]
    (hc : (m*t).Coprime v) (a b u w : ℤ) (κ : ℤ)
    (ha : IsUnit (a:ZMod (m*t))) (hb : IsUnit (b:ZMod (m*v)))
    (hba : (b:ZMod m)=(κ:ZMod m)*(a:ZMod m)) :
    unitPairCount m t v a b u w=
      if (w:ZMod m)=(κ:ZMod m)*(u:ZMod m) then
        rowPhase m t v 0 a b u w else 0 := by
  by_cases hmask : IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v)) ∧
      (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)
  · let M := (m*t)*v
    let p₀ := actualPoint hc a b u w
    have hh := actualPoint_hits hc a b u w κ hmask.1 hmask.2.1 hba hmask.2.2
    have hpmt := (units_of_hit p₀ u a ha hh.1).1
    have hpmv := (units_of_hit p₀ w b hb hh.2).1
    have hpv : IsUnit (p₀:ZMod v) := ((unit_mul_moduli p₀ m v).1 hpmv).2
    have hpu : IsUnit (p₀:ZMod M) := (unit_mul_moduli p₀ (m*t) v).2 ⟨hpmt,hpv⟩
    let r := hpu.unit
    have hr : (r:ZMod M)=(p₀:ZMod M) := hpu.unit_spec
    have hchar (p : (ZMod M)ˣ) :
        ((p.val.val:ℤ)*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧
          (p.val.val:ℤ)*w ≡ b [ZMOD ((m*v:ℕ):ℤ)]) ↔ p=r := by
      rw [actualPoint_progression hc a b u w κ hmask.1 hmask.2.1 hba hmask.2.2]
      rw [←ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
      change ((p:ZMod M)=(p₀:ZMod M)) ↔ p=r
      rw [←hr,Units.val_inj]
    have hcount : unitPairCount m t v a b u w=1 := by
      unfold unitPairCount
      simp_rw [hchar]
      simp
    have hzero : rowPhase m t v 0 a b u w=1 := by
      rw [rowPhase,dif_pos hc,if_pos ⟨hmask.1,hmask.2.1⟩]
      simp [B33ActualCRTPhase.e]
    rw [hcount,if_pos hmask.2.2,hzero]
  · have hz (p : (ZMod ((m*t)*v))ˣ) :
        ¬((p.val.val:ℤ)*u ≡ a [ZMOD ((m*t:ℕ):ℤ)] ∧
          (p.val.val:ℤ)*w ≡ b [ZMOD ((m*v:ℕ):ℤ)]) := by
      intro hh
      exact hmask (pair_hits_support p.val.val u w a b κ ha hb hba hh.1 hh.2)
    have hcount : unitPairCount m t v a b u w=0 := by
      unfold unitPairCount
      exact sum_eq_zero (fun p _ => if_neg (hz p))
    rw [hcount]
    by_cases hs : (w:ZMod m)=(κ:ZMod m)*(u:ZMod m)
    · rw [if_pos hs]
      have hunit : ¬(IsUnit (u:ZMod (m*t)) ∧ IsUnit (w:ZMod (m*v))) := by
        intro hh
        exact hmask ⟨hh.1,hh.2,hs⟩
      simp only [rowPhase,dif_pos hc,if_neg hunit]
    · rw [if_neg hs]

theorem unitPairCount_nat (m t v a b u w : ℕ) [NeZero ((m*t)*v)] :
    unitPairCount m t v a b u w=
      ∑ p : (ZMod ((m*t)*v))ˣ,hit (m*t) a p.val.val u*star (hit (m*v) b p.val.val w) := by
  unfold unitPairCount
  apply sum_congr rfl
  intro p _
  exact (hit_pair_int _ _ _ _ _ _ _).symm

theorem shared_lcm_period {s t v : ℕ} (hs : 0 < s)
    (hG : (s*t).gcd (s*v)=s) : (s*t).lcm (s*v)=s*t*v := by
  apply Nat.eq_of_mul_eq_mul_left hs
  calc
    _ = (s*t).gcd (s*v)*((s*t).lcm (s*v)) := by rw [hG]
    _ = (s*t)*(s*v) := Nat.gcd_mul_lcm _ _
    _ = _ := by ring

end
end B33FirstZeroCount

end

section

namespace B33CoherentCommonKappa

open B33FineReferenceAverage B33CoherentReference
open scoped Classical
noncomputable section

theorem crt_nat_value {q s : ℕ} [NeZero (q*s)] (hqs : q.Coprime s) (x : ℕ) :
    ZMod.chineseRemainder hqs (x:ZMod (q*s))=((x:ZMod q),(x:ZMod s)) :=
  map_natCast (ZMod.chineseRemainder hqs) x

theorem target_reduce_common {q s d W : ℕ}
    [NeZero (q*d)] [NeZero (q*s)] [NeZero W]
    (hsd : s∣d) (hdW : d∣W) (hqd : q.Coprime d) (a : ℕ) (L : (ZMod W)ˣ) :
    (target hqd a (ZMod.unitsMap hdW L):ZMod (q*s))=
      (target (hqd.coprime_dvd_right hsd) a
        (ZMod.unitsMap (hsd.trans hdW) L):ZMod (q*s)) := by
  let hqs := hqd.coprime_dvd_right hsd
  apply (ZMod.chineseRemainder hqs).injective
  rw [crt_nat_value hqs,crt_nat_value hqs]
  apply Prod.ext
  · have hbig := (target_residues hqd a (ZMod.unitsMap hdW L)).1
    have hsmall := (target_residues hqs a (ZMod.unitsMap (hsd.trans hdW) L)).1
    exact (ZMod.natCast_eq_natCast_iff _ _ q).2 (hbig.trans hsmall.symm)
  · exact (target_common_divisor hsd hdW hqd a L).trans
      (target_residues hqs a (ZMod.unitsMap (hsd.trans hdW) L)).2.symm

def commonTarget {q s : ℕ} (useRef : Bool) (hqs : q.Coprime s)
    (a : ℕ) (L : (ZMod s)ˣ) : ℕ :=
  if useRef then target hqs a L else a

def cornerTarget {q d W : ℕ} (useRef : Bool) (hqd : q.Coprime d)
    (hdW : d∣W) (a : ℕ) (L : (ZMod W)ˣ) : ℕ :=
  if useRef then target hqd a (ZMod.unitsMap hdW L) else a

theorem commonTarget_coprime {q s : ℕ} [NeZero (q*s)]
    (useRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L : (ZMod s)ˣ) :
    (commonTarget useRef hqs a L).Coprime (q*s) := by
  cases useRef
  · exact ha
  · exact target_coprime hqs (ha.coprime_dvd_right (dvd_mul_right q s)) L

theorem commonTarget_mod_q {q s : ℕ} [NeZero (q*s)]
    (useRef : Bool) (hqs : q.Coprime s) (a : ℕ) (L : (ZMod s)ˣ) :
    (commonTarget useRef hqs a L:ZMod q)=(a:ZMod q) := by
  cases useRef
  · rfl
  · exact (ZMod.natCast_eq_natCast_iff _ _ q).2 (target_residues hqs a L).1

theorem cornerTarget_reduce_common {q s d W : ℕ}
    [NeZero (q*d)] [NeZero (q*s)] [NeZero W]
    (useRef : Bool) (hsd : s∣d) (hdW : d∣W) (hqd : q.Coprime d)
    (hqs : q.Coprime s) (hsW : s∣W) (a : ℕ) (L : (ZMod W)ˣ) :
    (cornerTarget useRef hqd hdW a L:ZMod (q*s))=
      (commonTarget useRef hqs a (ZMod.unitsMap hsW L):ZMod (q*s)) := by
  cases useRef
  · rfl
  · exact target_reduce_common hsd hdW hqd a L

def commonUnit {q s : ℕ} [NeZero (q*s)]
    (useRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L : (ZMod s)ˣ) : (ZMod (q*s))ˣ :=
  ZMod.unitOfCoprime (commonTarget useRef hqs a L)
    (commonTarget_coprime useRef hqs a ha L)

theorem commonUnit_val {q s : ℕ} [NeZero (q*s)]
    (useRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L : (ZMod s)ˣ) :
    (commonUnit useRef hqs a ha L:ZMod (q*s))=
      (commonTarget useRef hqs a L:ZMod (q*s)) :=
  ZMod.coe_unitOfCoprime _ _

def kappaUnit {q s : ℕ} [NeZero (q*s)]
    (leftRef rightRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L R : (ZMod s)ˣ) : (ZMod (q*s))ˣ :=
  commonUnit rightRef hqs a ha R*(commonUnit leftRef hqs a ha L)⁻¹

def kappaRep {q s : ℕ} [NeZero (q*s)]
    (leftRef rightRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L R : (ZMod s)ˣ) : ℤ :=
  (kappaUnit leftRef rightRef hqs a ha L R).val.val

theorem kappaRep_class {q s : ℕ} [NeZero (q*s)]
    (leftRef rightRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L R : (ZMod s)ˣ) :
    (kappaRep leftRef rightRef hqs a ha L R:ZMod (q*s))=
      (kappaUnit leftRef rightRef hqs a ha L R).val := by
  simp only [kappaRep,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem kappaRep_isUnit {q s : ℕ} [NeZero (q*s)]
    (leftRef rightRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L R : (ZMod s)ˣ) :
    IsUnit (kappaRep leftRef rightRef hqs a ha L R:ZMod (q*s)) := by
  rw [kappaRep_class]
  exact (kappaUnit leftRef rightRef hqs a ha L R).isUnit

theorem kappa_common_equation {q s : ℕ} [NeZero (q*s)]
    (leftRef rightRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L R : (ZMod s)ˣ) :
    (kappaRep leftRef rightRef hqs a ha L R:ZMod (q*s))*
      (commonTarget leftRef hqs a L:ZMod (q*s))=
        (commonTarget rightRef hqs a R:ZMod (q*s)) := by
  rw [kappaRep_class,←commonUnit_val leftRef hqs a ha L,
    ←commonUnit_val rightRef hqs a ha R]
  change (((commonUnit rightRef hqs a ha R)*(commonUnit leftRef hqs a ha L)⁻¹).val)*
    (commonUnit leftRef hqs a ha L).val=(commonUnit rightRef hqs a ha R).val
  rw [←Units.val_mul]
  congr 1
  simp only [mul_assoc,inv_mul_cancel,mul_one]

theorem kappaRep_mod_q {q s : ℕ} [NeZero (q*s)]
    (leftRef rightRef : Bool) (hqs : q.Coprime s) (a : ℕ)
    (ha : a.Coprime (q*s)) (L R : (ZMod s)ˣ) :
    (kappaRep leftRef rightRef hqs a ha L R:ZMod q)=1 := by
  let φ := ZMod.castHom (dvd_mul_right q s) (ZMod q)
  have he := congrArg φ (kappa_common_equation leftRef rightRef hqs a ha L R)
  simp only [map_mul,map_intCast,map_natCast] at he
  rw [commonTarget_mod_q,commonTarget_mod_q] at he
  have hau : IsUnit (a:ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).2 (ha.coprime_dvd_right (dvd_mul_right q s))
  apply hau.mul_right_cancel
  simpa only [one_mul] using he

theorem corner_pair_common_kappa {q s d e W : ℕ}
    [NeZero (q*d)] [NeZero (q*e)] [NeZero (q*s)] [NeZero W]
    (leftRef rightRef : Bool) (hqs : q.Coprime s)
    (hsd : s∣d) (hse : s∣e) (hdW : d∣W) (heW : e∣W) (hsW : s∣W)
    (hqd : q.Coprime d) (hqe : q.Coprime e)
    (a : ℕ) (ha : a.Coprime (q*s)) (L R : (ZMod W)ˣ) :
    (cornerTarget rightRef hqe heW a R:ZMod (q*s))=
      (kappaRep leftRef rightRef hqs a ha
        (ZMod.unitsMap hsW L) (ZMod.unitsMap hsW R):ZMod (q*s))*
      (cornerTarget leftRef hqd hdW a L:ZMod (q*s)) := by
  rw [cornerTarget_reduce_common rightRef hse heW hqe hqs hsW,
    cornerTarget_reduce_common leftRef hsd hdW hqd hqs hsW]
  exact (kappa_common_equation leftRef rightRef hqs a ha _ _).symm

theorem common_coprime_of_row {q s d a : ℕ}
    (ha : a.Coprime (q*d)) (hsd : s∣d) : a.Coprime (q*s) :=
  ha.coprime_dvd_right (Nat.mul_dvd_mul_left q hsd)

end
end B33CoherentCommonKappa

end

section

namespace B33ResidueMultiples

open Finset B33LatticeCount B33CoprimeProgressionCount
open scoped Classical
noncomputable section

def classCount {c : ℕ} (l h : ℤ) (t : ℕ) (a : ZMod c) : ℕ :=
  ((Ioc l h).filter (fun u => (t:ℤ)∣u ∧ (u:ZMod c)=a)).card

private theorem dvd_cast_iff {m : ℕ} {z : ℤ} : (m:ℤ)∣z ↔ m∣z.natAbs := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

private theorem coprime_count {c t : ℕ} [NeZero c] (hcop : t.Coprime c) (l h : ℤ) (a : ZMod c) :
    ∃ r : ℤ, classCount l h t a=apCount l h r (t*c) := by
  let b := ((t:ZMod c)⁻¹*a).val
  let r : ℤ := ((t*b:ℕ):ℤ)
  have hunit : IsUnit (t:ZMod c) := (ZMod.isUnit_iff_coprime t c).2 hcop
  have ha : (r:ZMod c)=a := by
    dsimp only [r,b]
    rw [Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,←mul_assoc,ZMod.mul_inv_of_unit _ hunit,one_mul]
  have htd : (t:ℤ)∣r := by
    dsimp only [r]
    exact_mod_cast (dvd_mul_right t b)
  have hform (u : ℤ) : (u:ZMod c)=a ↔ (c:ℤ)∣r-u := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,ha,sub_eq_zero,eq_comm]
  refine ⟨r,?_⟩
  unfold classCount apCount
  apply congrArg Finset.card
  ext u
  simp only [mem_filter,hform,Int.modEq_iff_dvd]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h₁,h₂⟩
    have hh : (t:ℤ)∣r-u := dvd_sub htd h₁
    exact dvd_cast_iff.2 (hcop.mul_dvd_of_dvd_of_dvd (dvd_cast_iff.1 hh) (dvd_cast_iff.1 h₂))
  · intro hh
    have hh' := dvd_cast_iff.1 hh
    have ht : (t:ℤ)∣r-u := dvd_cast_iff.2 ((dvd_mul_right t c).trans hh')
    have hu := dvd_sub htd ht
    rw [show r-(r-u)=u by ring] at hu
    exact ⟨hu,dvd_cast_iff.2 ((dvd_mul_left c t).trans hh')⟩

private theorem nonunit_zero {c t : ℕ} {a : ZMod c} (ha : IsUnit a) (hcop : ¬t.Coprime c)
    (l h : ℤ) : classCount l h t a=0 := by
  unfold classCount
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro u hu ⟨h₁,h₂⟩
  obtain ⟨d,hd⟩ := h₁
  rw [hd,Int.cast_mul,Int.cast_natCast] at h₂
  exact hcop ((ZMod.isUnit_iff_coprime t c).1 (isUnit_of_mul_isUnit_left (h₂.symm ▸ ha)))

theorem classCount_sub_le {c t : ℕ} [NeZero c] (ht : 0<t) (l h : ℤ)
    {a b : ZMod c} (ha : IsUnit a) (hb : IsUnit b) :
    |(classCount l h t a:ℝ)-(classCount l h t b:ℝ)| ≤ 2 := by
  by_cases hcop : t.Coprime c
  · obtain ⟨r,hr⟩ := coprime_count hcop l h a
    obtain ⟨s,hs⟩ := coprime_count hcop l h b
    rw [hr,hs]
    let E := span l h/(t*c:ℕ)
    have A : |(apCount l h r (t*c):ℝ)-E| ≤ 1 := apCount_bound _ _ _ _ (Nat.mul_pos ht (NeZero.pos c))
    have B : |(apCount l h s (t*c):ℝ)-E| ≤ 1 := apCount_bound _ _ _ _ (Nat.mul_pos ht (NeZero.pos c))
    rw [show (apCount l h r (t*c):ℝ)-(apCount l h s (t*c):ℝ)=
        ((apCount l h r (t*c):ℝ)-E)-((apCount l h s (t*c):ℝ)-E) by ring]
    exact ((abs_sub _ _).trans (add_le_add A B)).trans_eq (by norm_num)
  · rw [nonunit_zero ha hcop l h,nonunit_zero hb hcop l h]
    norm_num

theorem classCount_progression {c t : ℕ} [NeZero c] (hcop : t.Coprime c) (l h : ℤ) (a : ZMod c) :
    ∃ r : ℤ, classCount l h t a=apCount l h r (t*c) :=
  coprime_count hcop l h a

end
end B33ResidueMultiples

end

section

namespace B33DispersionPairing

open Finset
open scoped Classical
noncomputable section

def inverseClass (a u c : ℕ) : ℕ := ((a:ZMod c)*(u:ZMod c)⁻¹).val

theorem match_inverse_class {a u m c : ℕ} [NeZero c] (hu : u.Coprime c) :
    m*u ≡ a [MOD c] ↔ m ≡ inverseClass a u c [MOD c] := by
  rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
  unfold inverseClass
  rw [ZMod.natCast_zmod_val]
  have hv := (ZMod.isUnit_iff_coprime u c).2 hu
  constructor
  · intro h
    calc
      (m:ZMod c) = ((m:ZMod c)*(u:ZMod c))*(u:ZMod c)⁻¹ := by
        rw [mul_assoc,ZMod.mul_inv_of_unit _ hv,mul_one]
      _ = _ := by rw [h]
  · intro h
    rw [h,mul_assoc,ZMod.inv_mul_of_unit _ hv,mul_one]

theorem pair_compatibility {a u v c d : ℕ} [NeZero c] [NeZero d]
    (ha : a.Coprime (c.lcm d)) (hu : u.Coprime c) (hv : v.Coprime d) :
    (∃ m : ℕ, m*u ≡ a [MOD c] ∧ m*v ≡ a [MOD d]) ↔ u ≡ v [MOD c.gcd d] := by
  let C := c.gcd d
  let s := inverseClass a u c
  let t := inverseClass a v d
  have hCc : C ∣ c := Nat.gcd_dvd_left c d
  have hCd : C ∣ d := Nat.gcd_dvd_right c d
  have huC : u.Coprime C := hu.coprime_dvd_right hCc
  have haC : a.Coprime C := ha.coprime_dvd_right (hCc.trans (Nat.dvd_lcm_left c d))
  have hs : s*u ≡ a [MOD C] := ((match_inverse_class hu).2 (Nat.ModEq.refl s)).of_dvd hCc
  have ht : t*v ≡ a [MOD C] := ((match_inverse_class hv).2 (Nat.ModEq.refl t)).of_dvd hCd
  constructor
  · rintro ⟨m,hm,hm'⟩
    have hmC := hm.of_dvd hCc
    have hmC' := hm'.of_dvd hCd
    have hmU : m.Coprime C := by
      have hprod : (m*u).Coprime C := (hmC.gcd_eq).trans haC
      exact (Nat.coprime_mul_iff_left.mp hprod).1
    exact (hmC.trans hmC'.symm).cancel_left_of_coprime hmU.symm
  · intro huv
    have htu : t*u ≡ a [MOD C] := (huv.mul_left t).trans ht
    have hst : s ≡ t [MOD C] := (hs.trans htu.symm).cancel_right_of_coprime huC.symm
    let k := Nat.chineseRemainder' hst
    exact ⟨k,(match_inverse_class hu).2 k.prop.1,(match_inverse_class hv).2 k.prop.2⟩

theorem pair_progression {a u v c d : ℕ} [NeZero c] [NeZero d]
    (ha : a.Coprime (c.lcm d)) (hu : u.Coprime c) (hv : v.Coprime d)
    (huv : u ≡ v [MOD c.gcd d]) :
    ∃ k < c.lcm d, ∀ p : ℕ,
      (p*u ≡ a [MOD c] ∧ p*v ≡ a [MOD d]) ↔ p ≡ k [MOD c.lcm d] := by
  obtain ⟨z,hz₁,hz₂⟩ := (pair_compatibility ha hu hv).2 huv
  have hz₁' := (match_inverse_class hu).1 hz₁
  have hz₂' := (match_inverse_class hv).1 hz₂
  have hz : z % (c.lcm d) ≡ z [MOD c.lcm d] := Nat.mod_modEq _ _
  have hzC := hz.of_dvd (Nat.dvd_lcm_left c d)
  have hzD := hz.of_dvd (Nat.dvd_lcm_right c d)
  refine ⟨z % (c.lcm d),Nat.mod_lt _ (Nat.lcm_pos (NeZero.pos c) (NeZero.pos d)),?_⟩
  intro p
  rw [←Nat.modEq_and_modEq_iff_modEq_lcm,match_inverse_class hu,match_inverse_class hv]
  exact and_congr ⟨fun h => h.trans (hzC.trans hz₁').symm,fun h => h.trans (hzC.trans hz₁')⟩
    ⟨fun h => h.trans (hzD.trans hz₂').symm,fun h => h.trans (hzD.trans hz₂')⟩

end
end B33DispersionPairing

end

section

namespace B33SharedZeroFrequency

open Finset B33FinePairFactor B33DispersionPairing
open scoped Classical
noncomputable section

private theorem uniform_hits {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (t : H) :
    (∑ x : G,if f x=t then (1:ℂ) else 0)*(Fintype.card H:ℂ) = (Fintype.card G:ℂ) := by
  let mass (s : H) := ∑ x : G,if f x=s then (1:ℂ) else 0
  have hm (s : H) : mass s=mass t := by
    obtain ⟨y,hy⟩ := hf (s*t⁻¹)
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft y) _ _
    intro x
    apply if_congr _ rfl rfl
    change (f x=t) ↔ (f (y*x)=s)
    rw [map_mul,hy]
    constructor
    · rintro rfl
      simp
    · intro h
      apply mul_left_cancel (a := s*t⁻¹)
      calc
        _ = s := h
        _ = _ := by simp
  change mass t*(Fintype.card H:ℂ) = (Fintype.card G:ℂ)
  calc
    _ = ∑ s : H,mass s := by simp [hm,mul_comm]
    _ = ∑ x : G,∑ s : H,if f x=s then (1:ℂ) else 0 := Finset.sum_comm
    _ = _ := by simp

private theorem hit_indicator {l d a u : ℕ} [NeZero l] [NeZero d]
    (hd : d ∣ l) (ha : a.Coprime d) (hu : u.Coprime d) (p : (ZMod l)ˣ) :
    hit d a p.val.val u =
      if ZMod.unitsMap hd p =
        ((ZMod.isUnit_iff_coprime a d).2 ha).unit*(((ZMod.isUnit_iff_coprime u d).2 hu).unit)⁻¹
      then 1 else 0 := by
  let A := ((ZMod.isUnit_iff_coprime a d).2 ha).unit
  let U := ((ZMod.isUnit_iff_coprime u d).2 hu).unit
  unfold hit
  apply if_congr _ rfl rfl
  rw [match_inverse_class hu,←ZMod.natCast_eq_natCast_iff]
  have hp : (ZMod.unitsMap hd p : ZMod d) = (p.val.val:ZMod d) := by
    rw [ZMod.unitsMap_val]
    exact (congrArg (fun b : ZMod l => (b.cast:ZMod d)) (ZMod.natCast_zmod_val p.val).symm).trans
      (ZMod.cast_natCast hd _)
  unfold inverseClass
  rw [ZMod.natCast_zmod_val]
  have hAU : ((A*U⁻¹:(ZMod d)ˣ):ZMod d) = (a:ZMod d)*(u:ZMod d)⁻¹ := by
    rw [Units.val_mul,←ZMod.inv_coe_unit]
    have hA : (A:ZMod d)=(a:ZMod d) := IsUnit.unit_spec _
    have hU : (U:ZMod d)=(u:ZMod d) := IsUnit.unit_spec _
    rw [hA,hU]
  change _ ↔ ZMod.unitsMap hd p=A*U⁻¹
  rw [←hp,←hAU,Units.val_inj]

private theorem hit_sum {l d a u : ℕ} [NeZero l] [NeZero d]
    (hd : d ∣ l) (ha : a.Coprime d) (hu : u.Coprime d) :
    (∑ p : (ZMod l)ˣ,hit d a p.val.val u)*(d.totient:ℂ) = (l.totient:ℂ) := by
  let t := ((ZMod.isUnit_iff_coprime a d).2 ha).unit*(((ZMod.isUnit_iff_coprime u d).2 hu).unit)⁻¹
  let f := ZMod.unitsMap hd
  have hh (p : (ZMod l)ˣ) : hit d a p.val.val u =
      @ite ℂ (f p=t) (Classical.propDecidable _) 1 0 := by
    rw [hit_indicator hd ha hu]
    change (if f p=t then 1 else 0) = _
    by_cases hp : f p=t
    · rw [ite_eq_left hp,ite_eq_left hp]
    · rw [ite_eq_right hp,ite_eq_right hp]
  simp_rw [hh]
  simpa only [ZMod.card_units_eq_totient] using uniform_hits f (ZMod.unitsMap_surjective hd) t

private theorem pair_hit_sum {d e a u v : ℕ} [NeZero d] [NeZero e] [NeZero (d.lcm e)]
    (ha : a.Coprime (d.lcm e)) (hu : u.Coprime d) (hv : v.Coprime e) :
    (∑ p : (ZMod (d.lcm e))ˣ,hit d a p.val.val u*hit e a p.val.val v) =
      if u ≡ v [MOD d.gcd e] then (1:ℂ) else 0 := by
  let l := d.lcm e
  have hsimple (p : (ZMod l)ˣ) :
      hit d a p.val.val u*hit e a p.val.val v =
        if (p.val.val*u ≡ a [MOD d]) ∧ (p.val.val*v ≡ a [MOD e]) then (1:ℂ) else 0 := by
    unfold hit
    by_cases h₁ : p.val.val*u ≡ a [MOD d] <;> by_cases h₂ : p.val.val*v ≡ a [MOD e] <;> simp [h₁,h₂]
  simp_rw [hsimple]
  by_cases h : u ≡ v [MOD d.gcd e]
  · obtain ⟨w,hw,hiff⟩ := pair_progression ha hu hv h
    have hcond := (hiff w).2 (Nat.ModEq.refl w)
    have hwd : w.Coprime d := (Nat.coprime_mul_iff_left.mp
      (hcond.1.gcd_eq.trans (ha.coprime_dvd_right (Nat.dvd_lcm_left d e)))).1
    have hwe : w.Coprime e := (Nat.coprime_mul_iff_left.mp
      (hcond.2.gcd_eq.trans (ha.coprime_dvd_right (Nat.dvd_lcm_right d e)))).1
    have hwUnit : w.Coprime l := (hwd.mul_right hwe).coprime_dvd_right (Nat.lcm_dvd_mul d e)
    let P : (ZMod l)ˣ := ZMod.unitOfCoprime w hwUnit
    have hP (p : (ZMod l)ˣ) : ((p.val.val*u ≡ a [MOD d]) ∧ (p.val.val*v ≡ a [MOD e])) ↔ p=P := by
      rw [hiff,←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,←Units.val_inj]
      rfl
    simp_rw [hP,ite_eq_left h]
    simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro p _
    apply ite_eq_right
    intro hp
    exact h ((pair_compatibility ha hu hv).1 ⟨p.val.val,hp⟩)

theorem totient_gcd_lcm {d e : ℕ} (hd : 0<d) :
    (d.gcd e).totient*(d.lcm e).totient = d.totient*e.totient := by
  let g := d.gcd e
  let l := d.lcm e
  have hgl : g ∣ l := (Nat.gcd_dvd_left d e).trans (Nat.dvd_lcm_left d e)
  have hp := Nat.totient_gcd_mul_totient_mul d e
  change g.totient*(d*e).totient = d.totient*e.totient*g at hp
  have hprod : g*l=d*e := Nat.gcd_mul_lcm d e
  rw [←hprod,Nat.totient_mul_of_dvd hgl] at hp
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ hd)
  simpa only [mul_left_comm,mul_comm g,mul_assoc] using hp

private theorem star_hit (d a p u : ℕ) : star (hit d a p u) = hit d a p u := by
  unfold hit
  split_ifs <;> simp

private theorem star_mass (d u : ℕ) : star (unitMass d u) = unitMass d u := by
  unfold unitMass
  split_ifs <;> simp

theorem shared_zero_frequency {d e a u v : ℕ} [NeZero d] [NeZero e] [NeZero (d.lcm e)]
    (ha : a.Coprime (d.lcm e)) (hu : u.Coprime d) (hv : v.Coprime e) :
    (∑ p : (ZMod (d.lcm e))ˣ,
      (hit d a p.val.val u-unitMass d u)*star (hit e a p.val.val v-unitMass e v)) /
      ((d.lcm e).totient:ℂ) =
      (((if u ≡ v [MOD d.gcd e] then (1:ℂ) else 0)*(d.gcd e).totient)-1)/
        ((d.totient:ℂ)*e.totient) := by
  let l := d.lcm e
  have hd0 : (d.totient:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos d)).ne'
  have he0 : (e.totient:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos e)).ne'
  have hl0 : (l.totient:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos l)).ne'
  have htot : ((d.gcd e).totient:ℂ)*(l.totient:ℂ)=(d.totient:ℂ)*e.totient := by
    exact_mod_cast totient_gcd_lcm (NeZero.pos d) (e:=e)
  have hd := hit_sum (Nat.dvd_lcm_left d e) (ha.coprime_dvd_right (Nat.dvd_lcm_left d e)) hu
  have he := hit_sum (Nat.dvd_lcm_right d e) (ha.coprime_dvd_right (Nat.dvd_lcm_right d e)) hv
  have hds := (eq_div_iff hd0).2 hd
  have hes := (eq_div_iff he0).2 he
  have hpair := pair_hit_sum ha hu hv
  have hmd : unitMass d u=(d.totient:ℂ)⁻¹ := by unfold unitMass; rw [ite_eq_left hu,one_div]
  have hme : unitMass e v=(e.totient:ℂ)⁻¹ := by unfold unitMass; rw [ite_eq_left hv,one_div]
  simp_rw [star_sub,star_hit,star_mass,sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum]
  rw [hpair,hds,hes,hmd,hme,sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient]
  change _ / (l.totient:ℂ) = _
  field_simp [hd0,he0,hl0]
  by_cases h : u ≡ v [MOD d.gcd e]
  · rw [ite_eq_left h]
    linear_combination -htot
  · rw [ite_eq_right h]
    ring

end
end B33SharedZeroFrequency

end
