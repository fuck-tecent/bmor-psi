import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix2
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared16
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared18
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared21
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared25
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared26
import Mathlib

section

namespace B33HighPrimeRowPhase

open B33HighPrimeReciprocity
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem hits_factor {δ r₁ r₂ n n' : ℕ}
    (hδ : 0 < δ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hn : 0 < n)
    (a h m k : ℤ) (hk : (n:ℤ)-n'=δ*k)
    (h₁ : m*n ≡ a [ZMOD ((δ*r₁:ℕ):ℤ)])
    (h₂ : m*n' ≡ a [ZMOD ((δ*r₂:ℕ):ℤ)])
    (hu : IsUnit ((n'*r₁:ℕ):ZMod (n*r₂))) :
    let _ : NeZero (n*r₂) := ⟨(Nat.mul_pos hn hr₂).ne'⟩
    e ((h:ℝ)*m/((δ:ℝ)*r₁*r₂))=
      e ((a:ℝ)*h/((n:ℝ)*δ*r₁*r₂))*
        ZMod.stdAddChar (((a*h*k:ℤ):ZMod (n*r₂))*((n'*r₁:ℕ):ZMod (n*r₂))⁻¹) := by
  letI : NeZero (n*r₂) := ⟨(Nat.mul_pos hn hr₂).ne'⟩
  dsimp only
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp h₁.symm
  obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp h₂.symm
  push_cast at hj hl
  have hδZ : (δ:ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have he : (n':ℤ)*r₁*j-a*k=(n:ℤ)*r₂*l := by
    apply mul_left_cancel₀ hδZ
    linear_combination -(n':ℤ)*hj+(n:ℤ)*hl+a*hk
  have heZ : ((n'*r₁:ℕ):ZMod (n*r₂))*(j:ZMod (n*r₂))=((a*k:ℤ):ZMod (n*r₂)) := by
    apply sub_eq_zero.mp
    have hd : ((n*r₂:ℕ):ℤ) ∣ (n':ℤ)*r₁*j-a*k := ⟨l,by simpa only [Nat.cast_mul] using he⟩
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (n*r₂)).mpr hd
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] using hh
  have hinv : (j:ZMod (n*r₂))=((a*k:ℤ):ZMod (n*r₂))*((n'*r₁:ℕ):ZMod (n*r₂))⁻¹ := by
    calc
      _ = (j:ZMod (n*r₂))*
          (((n'*r₁:ℕ):ZMod (n*r₂))*((n'*r₁:ℕ):ZMod (n*r₂))⁻¹) := by
            rw [ZMod.mul_inv_of_unit _ hu,mul_one]
      _ = (((n'*r₁:ℕ):ZMod (n*r₂))*(j:ZMod (n*r₂)))*
          ((n'*r₁:ℕ):ZMod (n*r₂))⁻¹ := by ring
      _ = _ := by rw [heZ]
  have hjR : (m:ℝ)*n-a=(δ:ℝ)*r₁*j := by exact_mod_cast hj
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hδR : (δ:ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hr₁R : (r₁:ℝ) ≠ 0 := by exact_mod_cast hr₁.ne'
  have hr₂R : (r₂:ℝ) ≠ 0 := by exact_mod_cast hr₂.ne'
  have hmR : (m:ℝ)=((a:ℝ)+(δ:ℝ)*r₁*j)/n := by
    apply (eq_div_iff hnR).mpr
    linarith
  have heR : (h:ℝ)*m/((δ:ℝ)*r₁*r₂)=
      (a:ℝ)*h/((n:ℝ)*δ*r₁*r₂)+(h:ℝ)*j/((n:ℝ)*r₂) := by
    rw [hmR]
    field_simp <;> ring
  have hc : e ((h:ℝ)*j/((n:ℝ)*r₂))=ZMod.stdAddChar ((h*j:ℤ):ZMod (n*r₂)) := by
    simpa only [Int.cast_mul,Nat.cast_mul] using (stdAddChar_eq_e (q:=n*r₂) (h*j)).symm
  rw [heR,e_add,hc]
  congr 1
  congr 1
  simp only [Int.cast_mul]
  rw [hinv]
  simp only [Int.cast_mul]
  ring

theorem rational_e (x : ℚ) : B33ActualCRTPhase.e x=e (x:ℝ) := by
  unfold B33ActualCRTPhase.e e
  congr 1
  push_cast
  ring

theorem row_phase {δ r₁ r₂ n n' : ℕ}
    (hδ : 0 < δ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hn : 0 < n)
    (hc : (δ*r₁).Coprime r₂) (a h k : ℤ) (hk : (n:ℤ)-n'=δ*k)
    (hu : IsUnit ((n:ℕ):ZMod (δ*r₁))) (hv : IsUnit ((n':ℕ):ZMod (δ*r₂)))
    (hshared : (n':ZMod δ)=(n:ZMod δ))
    (hcross : IsUnit ((n'*r₁:ℕ):ZMod (n*r₂))) :
    let _ : NeZero (n*r₂) := ⟨(Nat.mul_pos hn hr₂).ne'⟩
    B33ActualRowPhase.rowPhase δ r₁ r₂ h a a n n'=
      e ((a:ℝ)*h/((n:ℝ)*δ*r₁*r₂))*
        ZMod.stdAddChar (((a*h*k:ℤ):ZMod (n*r₂))*((n'*r₁:ℕ):ZMod (n*r₂))⁻¹) := by
  letI : NeZero δ := ⟨hδ.ne'⟩
  letI : NeZero r₂ := ⟨hr₂.ne'⟩
  letI : NeZero (δ*r₁) := ⟨(Nat.mul_pos hδ hr₁).ne'⟩
  letI : NeZero ((δ*r₁)*r₂) := ⟨(Nat.mul_pos (Nat.mul_pos hδ hr₁) hr₂).ne'⟩
  letI : NeZero (n*r₂) := ⟨(Nat.mul_pos hn hr₂).ne'⟩
  dsimp only
  have hba : (a:ZMod δ)=((1:ℤ):ZMod δ)*(a:ZMod δ) := by simp only [Int.cast_one,one_mul]
  have hs : ((n':ℤ):ZMod δ)=((1:ℤ):ZMod δ)*((n:ℤ):ZMod δ) := by
    simpa only [Int.cast_natCast,Int.cast_one,one_mul] using hshared
  have hp := B33ActualRowPoint.actualPoint_hits hc a a n n' 1
    (by simpa only [Int.cast_natCast] using hu)
    (by simpa only [Int.cast_natCast] using hv) hba hs
  rw [B33ActualRowPhase.rowPhase,dif_pos hc,
    if_pos (by simpa only [Int.cast_natCast] using And.intro hu hv),rational_e]
  convert hits_factor hδ hr₁ hr₂ hn a h (B33ActualRowPoint.actualPoint hc a a n n') k hk
    hp.1 hp.2 hcross using 1 <;> push_cast <;> ring

theorem inverse_phase_eq_e (d x : ℝ) : B33InverseFourierWeight.phase d x=e (d/x) := by
  unfold B33InverseFourierWeight.phase e
  congr 1
  congr 1
  ring

theorem row_frequency {δ r₁ r₂ n n' : ℕ}
    (hδ : 0 < δ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hn : 0 < n)
    (hc : (δ*r₁).Coprime r₂) (a h k : ℤ) (hk : (n:ℤ)-n'=δ*k)
    (hu : IsUnit ((n:ℕ):ZMod (δ*r₁))) (hv : IsUnit ((n':ℕ):ZMod (δ*r₂)))
    (hshared : (n':ZMod δ)=(n:ZMod δ))
    (hcross : IsUnit ((n'*r₁:ℕ):ZMod (n*r₂)))
    (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) :
    let _ : NeZero (n*r₂) := ⟨(Nat.mul_pos hn hr₂).ne'⟩
    B33ProgressionPoisson.frequency (B33WindowDilation.window ψ M hM)
      ((δ*r₁*r₂:ℕ):ℝ) h*B33ActualRowPhase.rowPhase δ r₁ r₂ h a a n n'=
      ((M/((δ:ℝ)*r₁*r₂):ℝ):ℂ)*
        B33InverseFourierWeight.rweight ((𝓕 ψ : 𝓢(ℝ,ℂ)) : ℝ → ℂ)
          ((h:ℝ)*M/((δ:ℝ)*r₂)) ((a:ℝ)*h/((n:ℝ)*δ*r₂)) (r₁:ℝ)*
        ZMod.stdAddChar (((a*h*k:ℤ):ZMod (n*r₂))*((n'*r₁:ℕ):ZMod (n*r₂))⁻¹) := by
  letI : NeZero (n*r₂) := ⟨(Nat.mul_pos hn hr₂).ne'⟩
  dsimp only
  rw [B33WindowDilation.frequency_window,row_phase hδ hr₁ hr₂ hn hc a h k hk hu hv hshared hcross]
  have harg : (M/((δ*r₁*r₂:ℕ):ℝ))*(h:ℝ)=((h:ℝ)*M/((δ:ℝ)*r₂))/(r₁:ℝ) := by
    push_cast
    field_simp <;> ring
  have he : (a:ℝ)*h/((n:ℝ)*δ*r₁*r₂)=((a:ℝ)*h/((n:ℝ)*δ*r₂))/(r₁:ℝ) := by
    field_simp <;> ring
  rw [harg,he]
  simp only [B33InverseFourierWeight.rweight,inverse_phase_eq_e,Nat.cast_mul]
  ring

end
end B33HighPrimeRowPhase

end

section

namespace B33HighPrimeActualRow

open Finset B33HighPrimeMoment B33HighPrimeSecondCauchy B33HighPrimeNonzeroAggregate
open B33HighPrimeRowPhase
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem support_iff {δ r₁ r₂ n n' : ℕ} (hnδ : n.Coprime δ) (hn'δ : n'.Coprime δ)
    (hnn' : n'.Coprime n) (hδr₂ : δ.Coprime r₂) :
    (n'*r₁).Coprime (n*r₂) ↔
      (δ*r₁).Coprime r₂ ∧ n.Coprime (δ*r₁) ∧ n'.Coprime (δ*r₂) := by
  have hcomm : r₁.Coprime n ↔ n.Coprime r₁ := ⟨Nat.Coprime.symm,Nat.Coprime.symm⟩
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
    hnδ,hn'δ,hnn',hδr₂,hcomm]
  tauto

theorem masked_frequency {δ r₁ r₂ : ℕ} (hδ : 0 < δ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (z : Row) (hn : 0 < z.1) (hnδ : z.1.Coprime δ) (hn'δ : z.2.Coprime δ)
    (hnn' : z.2.Coprime z.1) (hδr₂ : δ.Coprime r₂)
    (a : ℕ) (k : Row → ℤ) (hk : (z.1:ℤ)-z.2=δ*k z)
    (hshared : (z.2:ZMod δ)=(z.1:ZMod δ)) (s : ℤ) (u : ℕ)
    (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) :
    B33ProgressionPoisson.frequency (B33WindowDilation.window ψ M hM)
      ((δ*r₁*r₂:ℕ):ℝ) (frequency s u)*
      B33ActualRowPhase.rowPhase δ r₁ r₂ (frequency s u) (a:ℤ) (a:ℤ) z.1 z.2=
      ((M/((δ:ℝ)*r₁*r₂):ℝ):ℂ)*
        B33InverseFourierWeight.rweight ((𝓕 ψ : 𝓢(ℝ,ℂ)) : ℝ → ℂ)
          (cparam M δ r₂ (frequency s u)) (dparam a δ z.1 r₂ (frequency s u)) (r₁:ℝ)*
        atom a k s z u r₁ r₂ := by
  have hq : z.1*r₂ ≠ 0 := (Nat.mul_pos hn hr₂).ne'
  letI : NeZero (z.1*r₂) := ⟨hq⟩
  simp only [atom,dif_neg hq,reciprocalPhase]
  by_cases hu : IsUnit ((z.2*r₁:ℕ):ZMod (z.1*r₂))
  · rw [if_pos hu]
    have hs := (support_iff hnδ hn'δ hnn' hδr₂).mp
      ((ZMod.isUnit_iff_coprime _ _).mp hu)
    simpa only [cparam,dparam,Int.cast_natCast] using
      row_frequency hδ hr₁ hr₂ hn hs.1 (a:ℤ) (frequency s u) (k z) hk
        ((ZMod.isUnit_iff_coprime _ _).mpr hs.2.1)
        ((ZMod.isUnit_iff_coprime _ _).mpr hs.2.2) hshared hu ψ M hM
  · rw [if_neg hu,mul_zero]
    by_cases hc : (δ*r₁).Coprime r₂
    · have hnot : ¬(IsUnit (z.1:ZMod (δ*r₁)) ∧ IsUnit (z.2:ZMod (δ*r₂))) := by
        intro hh
        exact hu ((ZMod.isUnit_iff_coprime _ _).mpr
          ((support_iff hnδ hn'δ hnn' hδr₂).mpr
            ⟨hc,(ZMod.isUnit_iff_coprime _ _).mp hh.1,(ZMod.isUnit_iff_coprime _ _).mp hh.2⟩))
      simp only [B33ActualRowPhase.rowPhase,dif_pos hc,Int.cast_natCast,if_neg hnot,mul_zero]
    · simp only [B33ActualRowPhase.rowPhase,dif_neg hc,mul_zero]

theorem normalized_frequency {δ r₁ r₂ R : ℕ} (hδ : 0 < δ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hR : 0 < R) (z : Row) (hn : 0 < z.1) (hnδ : z.1.Coprime δ) (hn'δ : z.2.Coprime δ)
    (hnn' : z.2.Coprime z.1) (hδr₂ : δ.Coprime r₂)
    (a : ℕ) (k : Row → ℤ) (hk : (z.1:ℤ)-z.2=δ*k z)
    (hshared : (z.2:ZMod δ)=(z.1:ZMod δ)) (s : ℤ) (u : ℕ)
    (ψ : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 0 < M) :
    B33ProgressionPoisson.frequency (B33WindowDilation.window ψ M hM)
      ((δ*r₁*r₂:ℕ):ℝ) (frequency s u)*
      B33ActualRowPhase.rowPhase δ r₁ r₂ (frequency s u) (a:ℤ) (a:ℤ) z.1 z.2=
      ((M/((δ:ℝ)*(R:ℝ)^2):ℝ):ℂ)*
        rawWeight (𝓕 ψ) M a δ R s z u r₁ r₂*atom a k s z u r₁ r₂ := by
  rw [masked_frequency hδ hr₁ hr₂ z hn hnδ hn'δ hnn' hδr₂ a k hk hshared s u ψ M hM]
  have hδR : (δ:ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hr₁R : (r₁:ℝ) ≠ 0 := by exact_mod_cast hr₁.ne'
  have hr₂R : (r₂:ℝ) ≠ 0 := by exact_mod_cast hr₂.ne'
  have hRR : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hcoef : M/((δ:ℝ)*r₁*r₂)=
      (M/((δ:ℝ)*(R:ℝ)^2))*(((R:ℝ)/r₁)*((R:ℝ)/r₂)) := by
    field_simp [hδR,hr₁R,hr₂R,hRR]
    <;> ring
  rw [hcoef]
  unfold rawWeight
  push_cast
  ring

end
end B33HighPrimeActualRow

end

section

namespace B33HighPrimeModulusGeometry

open Finset
open scoped Classical
noncomputable section

def lower (C δ : ℕ) : ℕ := C/δ+1
def upper (C δ : ℕ) : ℕ := 2*C/δ
def length (C δ : ℕ) : ℕ := upper C δ-C/δ

theorem quotient_interval {δ : ℕ} (hδ : 0 < δ) (C r : ℕ) :
    δ*r ∈ Ioc C (2*C) ↔ r ∈ Icc (lower C δ) (upper C δ) := by
  simp only [mem_Ioc,mem_Icc,lower,upper]
  rw [show C/δ+1 ≤ r ↔ C/δ < r by omega,Nat.div_lt_iff_lt_mul hδ,
    Nat.le_div_iff_mul_le hδ]
  simp only [mul_comm r δ]

theorem length_identity (C δ : ℕ) : lower C δ+length C δ=upper C δ+1 := by
  have hq : C/δ ≤ upper C δ := Nat.div_le_div_right (by omega : C ≤ 2*C)
  unfold lower length
  omega

theorem length_le_lower {δ : ℕ} (hδ : 0 < δ) (C : ℕ) : length C δ ≤ lower C δ := by
  have hrem := Nat.mod_lt C hδ
  have hmod := Nat.mod_add_div C δ
  have htwice : 2*C < (2*(C/δ)+2)*δ := by nlinarith
  have hupper : upper C δ < 2*(C/δ)+2 := (Nat.div_lt_iff_lt_mul hδ).mpr htwice
  unfold lower length
  omega

theorem upper_le_twice_lower {δ : ℕ} (hδ : 0 < δ) (C : ℕ) :
    upper C δ ≤ 2*lower C δ := by
  have := length_identity C δ
  have := length_le_lower hδ C
  omega

theorem lower_pos (C δ : ℕ) : 0 < lower C δ := Nat.zero_lt_succ _

theorem lower_real_bounds {C δ : ℕ} (hδ : 0 < δ) (hδC : δ ≤ C) :
    (C:ℝ)/δ < (lower C δ:ℝ) ∧ (lower C δ:ℝ) ≤ 2*((C:ℝ)/δ) := by
  have hδR : (0:ℝ)<δ := by exact_mod_cast hδ
  have hrem := Nat.mod_lt C hδ
  have hmod := Nat.mod_add_div C δ
  have hlt : C < (C/δ+1)*δ := by nlinarith
  have hle := Nat.div_mul_le_self C δ
  have hltR : (C:ℝ)<((C/δ:ℕ):ℝ)*δ+δ := by
    have hh : (C:ℝ)<(((C/δ+1)*δ:ℕ):ℝ) := by exact_mod_cast hlt
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hh
  have hleR : ((C/δ:ℕ):ℝ)*δ ≤ C := by exact_mod_cast hle
  have hδCR : (δ:ℝ) ≤ C := by exact_mod_cast hδC
  constructor
  · apply (div_lt_iff₀ hδR).mpr
    simpa only [lower,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hltR
  · have hq : ((C/δ:ℕ):ℝ) ≤ (C:ℝ)/δ := (le_div_iff₀ hδR).mpr hleR
    have hone : (1:ℝ) ≤ (C:ℝ)/δ := (le_div_iff₀ hδR).mpr (by simpa using hδCR)
    simp only [lower,Nat.cast_add,Nat.cast_one]
    linarith

theorem sum_interval {R : Type*} [AddCommMonoid R] (C δ : ℕ) (F : ℕ → R) :
    (∑ j ∈ range (length C δ),F (lower C δ+j))=
      ∑ r ∈ Icc (lower C δ) (upper C δ),F r := by
  have hlen := length_identity C δ
  apply sum_nbij' (fun j : ℕ => lower C δ+j) (fun r => r-lower C δ)
  · intro j hj
    have := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro r hr
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    exact mem_range.mpr (by omega)
  · intro j hj
    omega
  · intro r hr
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    omega
  · intro j hj
    rfl

theorem sum_divisible {R : Type*} [AddCommMonoid R] {δ : ℕ} (hδ : 0 < δ)
    (C : ℕ) (F : ℕ → R) :
    (∑ c ∈ (Ioc C (2*C)).filter (fun c => δ ∣ c),F c)=
      ∑ r ∈ Icc (lower C δ) (upper C δ),F (δ*r) := by
  apply sum_nbij' (fun c : ℕ => c/δ) (fun r => δ*r)
  · intro c hc
    obtain ⟨hcI,hdiv⟩ := mem_filter.mp hc
    exact (quotient_interval hδ C (c/δ)).mp (by simpa only [Nat.mul_div_cancel' hdiv] using hcI)
  · intro r hr
    exact mem_filter.mpr ⟨(quotient_interval hδ C r).mpr hr,dvd_mul_right _ _⟩
  · intro c hc
    exact Nat.mul_div_cancel' (mem_filter.mp hc).2
  · intro r hr
    exact Nat.mul_div_cancel_left r hδ
  · intro c hc
    rw [Nat.mul_div_cancel' (mem_filter.mp hc).2]

end
end B33HighPrimeModulusGeometry

end

section

namespace B33HighPrimeBudgetGeometry

noncomputable section

theorem lower_real {δ : ℕ} (hδ : 0 < δ) (C : ℕ) :
    (C:ℝ)/δ < (B33HighPrimeModulusGeometry.lower C δ:ℝ) := by
  by_cases hδC : δ ≤ C
  · exact (B33HighPrimeModulusGeometry.lower_real_bounds hδ hδC).1
  · have hlt : C < δ := by omega
    have hδR : (0:ℝ)<δ := by exact_mod_cast hδ
    have hh : (C:ℝ)/δ < 1 := (div_lt_one hδR).mpr (by exact_mod_cast hlt)
    simpa only [B33HighPrimeModulusGeometry.lower,Nat.div_eq_of_lt hlt,zero_add,Nat.cast_one] using hh

theorem lower_scale {δ Y : ℕ} (hδ : 0 < δ) (hδY : δ ≤ Y) (C : ℕ) :
    (C:ℝ)/Y ≤ (B33HighPrimeModulusGeometry.lower C δ:ℝ) := by
  have hδR : (0:ℝ)<δ := by exact_mod_cast hδ
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg C) hδR
    (by exact_mod_cast hδY)).trans (lower_real hδ C).le

theorem zero_ratio {P T R : ℝ} (hP₀ : 0 ≤ P) (hT₀ : 0 ≤ T) (hR : 0 < R)
    (hP : P ≤ R) (hT : T ≤ 2*R) : (P*T/R^2)^2 ≤ 4 := by
  have hPT : P*T ≤ 2*R^2 := by nlinarith [mul_le_mul hP hT hT₀ hR.le]
  have hq : P*T/R^2 ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hR)).mpr hPT
  have hq₀ : 0 ≤ P*T/R^2 := by positivity
  nlinarith

theorem sqrt_upper {T R : ℝ} (hT₀ : 0 ≤ T) (hR : 0 < R) (hT : T ≤ 2*R) :
    Real.sqrt T ≤ 2*Real.sqrt R := by
  calc
    _ ≤ Real.sqrt (4*R) := Real.sqrt_le_sqrt (by linarith)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]; norm_num

theorem nonzero_ratio {P T R : ℝ} (hP₀ : 0 ≤ P) (hT₀ : 0 ≤ T) (hR : 0 < R)
    (hP : P ≤ R) (hT : T ≤ 2*R) :
    P*T^2*Real.sqrt T/R^4 ≤ 8/Real.sqrt R := by
  have hroot : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  calc
    _ ≤ R*(2*R)^2*(2*Real.sqrt R)/R^4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul hP (pow_le_pow_left₀ hT₀ hT 2) (sq_nonneg _) hR.le)
        (sqrt_upper hT₀ hR hT) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      apply (div_eq_div_iff (pow_ne_zero _ hR.ne') hroot.ne').mpr
      linear_combination 8*R^3*(Real.sq_sqrt hR.le)

theorem inverse_sqrt {C Y R : ℝ} (hC : 0 < C) (hY : 0 < Y) (hR : 0 < R)
    (hCY : C/Y ≤ R) : 1/Real.sqrt R ≤ Real.sqrt Y/Real.sqrt C := by
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hmul : C ≤ R*Y := (div_le_iff₀ hY).mp hCY
  have hs := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul hR.le] at hs
  exact (div_le_div_iff₀ hsR hsC).mpr (by simpa only [one_mul,mul_comm] using hs)

end
end B33HighPrimeBudgetGeometry

end

section

namespace B33HighPrimePowerBudget

noncomputable section

theorem zero_scale {X C Y B : ℝ} (hX : 0 < X) (hY : 0 < Y) (hC : 0 ≤ C)
    (hB : 0 < B) (hCX : C ≤ Real.sqrt X*B) : C^2/(X*Y) ≤ B^2/Y := by
  have hs := pow_le_pow_left₀ hC hCX 2
  rw [mul_pow,Real.sq_sqrt hX.le] at hs
  calc
    _ ≤ (X*B^2)/(X*Y) := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp

theorem nonzero_scale {X C Y B : ℝ} (hX : 0 < X) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hB : 0 < B) (hCX : C ≤ Real.sqrt X*B) (hYX : Y ≤ X^(1/15:ℝ)*B) :
    C^(7/2:ℝ)*Y^(7/2:ℝ)/X^2 ≤ X^(-1/60:ℝ)*B^7 := by
  have hC' : C ≤ X^(1/2:ℝ)*B := by simpa only [Real.sqrt_eq_rpow] using hCX
  calc
    _ ≤ (X^(1/2:ℝ)*B)^(7/2:ℝ)*(X^(1/15:ℝ)*B)^(7/2:ℝ)/X^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (Real.rpow_le_rpow hC hC' (by norm_num))
        (Real.rpow_le_rpow hY hYX (by norm_num)) (by positivity) (by positivity)
    _ = X^(-1/60:ℝ)*B^7 := by
      rw [Real.mul_rpow (by positivity) hB.le,Real.mul_rpow (by positivity) hB.le,
        ←Real.rpow_mul hX.le,←Real.rpow_mul hX.le]
      have hBp : B^(7/2:ℝ)*B^(7/2:ℝ)=B^7 := by
        rw [←Real.rpow_add hB]
        norm_num
      have hXp : X^((1/2:ℝ)*(7/2))*X^((1/15:ℝ)*(7/2))/X^2=X^(-1/60:ℝ) := by
        rw [←Real.rpow_add hX,←Real.rpow_natCast,←Real.rpow_sub hX]
        norm_num
      calc
        _ = (X^((1/2:ℝ)*(7/2))*X^((1/15:ℝ)*(7/2))/X^2)*
            (B^(7/2:ℝ)*B^(7/2:ℝ)) := by ring
        _ = _ := by rw [hXp,hBp]

theorem cutoff_mass {H C Y R M K : ℝ} (hH : 0 ≤ H) (hC : 0 < C) (hY : 0 < Y)
    (hR : 0 < R) (hM : 0 < M) (hK : 0 ≤ K) (hHC : H ≤ K*C^2/M) (hRY : C/Y ≤ R) :
    H^2*Y/Real.sqrt R ≤ K^2*C^3*Real.sqrt C*Y*Real.sqrt Y/M^2 := by
  have hInv := B33HighPrimeBudgetGeometry.inverse_sqrt hC hY hR hRY
  have hHsq := pow_le_pow_left₀ hH hHC 2
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  calc
    _ = H^2*Y*(1/Real.sqrt R) := by ring
    _ ≤ (K*C^2/M)^2*Y*(Real.sqrt Y/Real.sqrt C) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hHsq hY.le) hInv (by positivity) (by positivity)
    _ = _ := by
      field_simp [hM.ne',hsC.ne']
      ring_nf
      rw [Real.sq_sqrt hC.le]

end
end B33HighPrimePowerBudget

end

section

namespace B33HighPrimePowerMargins

open Filter
noncomputable section

theorem zero_margin {Y : ℝ} (hY : 1 ≤ Y) :
    Y^(-1:ℝ)*Y^(2/4096+3/32768:ℝ) ≤ Y^(-1/2:ℝ) := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  rw [←Real.rpow_add hY₀]
  exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)

theorem nonzero_margin {X Y : ℝ} (hX : 1 ≤ X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X^(1/14:ℝ)) :
    X^(-1/60:ℝ)*X^(1/4096:ℝ)*Y^(1/1024:ℝ) ≤ X^(-1/64:ℝ) := by
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  calc
    _ ≤ X^(-1/60:ℝ)*X^(1/4096:ℝ)*(X^(1/14:ℝ))^(1/1024:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY hYX (by norm_num)) (by positivity)
    _ = X^((-1/60:ℝ)+1/4096+(1/14)*(1/1024)) := by
      rw [←Real.rpow_mul hX₀.le,←Real.rpow_add hX₀,←Real.rpow_add hX₀]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)

theorem gain_short_scale {X Y : ℝ} (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    Y^(-1/8:ℝ)+X^(-1/256:ℝ) ≤ 2*Y^(-1/256:ℝ) := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have h₁ := Real.rpow_le_rpow_of_exponent_le hY (show (-1/8:ℝ) ≤ -1/256 by norm_num)
  have h₂ := Real.rpow_le_rpow_of_nonpos hY₀ hYX (show (-1/256:ℝ) ≤ 0 by norm_num)
  linarith

theorem first_cauchy_gain {E M X Y S : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hX : 0 < X) (hY : 0 < Y) (hS : 0 ≤ S)
    (hbound : S^2 ≤ E*M*Y^2*(Y^(-1/4:ℝ)+X^(-1/128:ℝ))) :
    S ≤ Real.sqrt E*Real.sqrt M*Y*(Y^(-1/8:ℝ)+X^(-1/256:ℝ)) := by
  let u := Y^(-1/8:ℝ)
  let v := X^(-1/256:ℝ)
  have hu : u^2=Y^(-1/4:ℝ) := by
    dsimp only [u]
    rw [←Real.rpow_mul_natCast hY.le]
    norm_num
  have hv : v^2=X^(-1/128:ℝ) := by
    dsimp only [v]
    rw [←Real.rpow_mul_natCast hX.le]
    norm_num
  have hu₀ : 0 ≤ u := Real.rpow_nonneg hY.le _
  have hv₀ : 0 ≤ v := Real.rpow_nonneg hX.le _
  have ht : 0 ≤ Real.sqrt E*Real.sqrt M*Y*(u+v) := by positivity
  have he : (Real.sqrt E*Real.sqrt M*Y*(u+v))^2=
      E*M*Y^2*(u^2+v^2+2*u*v) := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hE,Real.sq_sqrt hM]
    ring
  apply (sq_le_sq₀ hS ht).mp
  calc
    _ ≤ E*M*Y^2*(u^2+v^2) := by rwa [hu,hv]
    _ ≤ E*M*Y^2*(u^2+v^2+2*u*v) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ = _ := he.symm

theorem eventually_gain_log (A : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ X Y : ℝ,
      Real.exp ((Real.log (2+Real.log N))^12) ≤ Y → 1 ≤ Y → Y ≤ X →
        Y^(-1/8:ℝ)+X^(-1/256:ℝ) ≤ (2+Real.log N)^(-A) := by
  filter_upwards [B33SuperlogScale.eventually_nat_log_cost 2 2 A (1/256) (by norm_num)] with N hN
  intro X Y hcut hY hYX
  have hL : 0 < 2+Real.log N := by have := Real.log_natCast_nonneg N; linarith
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hbudget := hN Y hcut
  calc
    _ ≤ 2*Y^(-1/256:ℝ) := gain_short_scale hY hYX
    _ = 2/(Y^(1/256:ℝ)) := by
      rw [show (-1/256:ℝ)=-(1/256:ℝ) by ring,Real.rpow_neg hY₀.le]
      ring
    _ ≤ 1/((2+Real.log N)^A) := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hY₀ _) (Real.rpow_pos_of_pos hL _)).mpr
      simpa only [one_mul] using hbudget
    _ = _ := by rw [Real.rpow_neg hL.le,one_div]

theorem eventually_gain_log_constant (K A : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ X Y : ℝ,
      Real.exp ((Real.log (2+Real.log N))^12) ≤ Y → 1 ≤ Y → Y ≤ X →
        K*(Y^(-1/8:ℝ)+X^(-1/256:ℝ)) ≤ (2+Real.log N)^(-A) := by
  filter_upwards [B33SuperlogScale.eventually_nat_log_cost 2 (2*K) A (1/256) (by norm_num)] with N hN
  intro X Y hcut hY hYX
  have hL : 0 < 2+Real.log N := by have := Real.log_natCast_nonneg N; linarith
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hbudget := hN Y hcut
  calc
    _ ≤ K*(2*Y^(-1/256:ℝ)) := mul_le_mul_of_nonneg_left (gain_short_scale hY hYX) hK
    _ = (2*K)/(Y^(1/256:ℝ)) := by
      rw [show (-1/256:ℝ)=-(1/256:ℝ) by ring,Real.rpow_neg hY₀.le]
      ring
    _ ≤ 1/((2+Real.log N)^A) := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hY₀ _) (Real.rpow_pos_of_pos hL _)).mpr
      simpa only [one_mul] using hbudget
    _ = _ := by rw [Real.rpow_neg hL.le,one_div]

end
end B33HighPrimePowerMargins

end

section

namespace B33HighPrimeRangeGeometry

open Filter
noncomputable section

theorem short_upper {X Y B : ℝ} (hX : 0 < X) (hY : 1 ≤ Y)
    (hB : B ≤ Y^(1/30:ℝ)) (hYX : Y ≤ X^(1/15:ℝ)*B) :
    Y ≤ X^(1/14:ℝ) := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hy : Y ≤ X^(1/15:ℝ)*Y^(1/30:ℝ) :=
    hYX.trans (mul_le_mul_of_nonneg_left hB (by positivity))
  have hd : Y^(29/30:ℝ) ≤ X^(1/15:ℝ) := by
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hY₀ (1/30))).mpr hy
    have he : Y/Y^(1/30:ℝ)=Y^(29/30:ℝ) := by
      conv_lhs => lhs; rw [←Real.rpow_one Y]
      rw [←Real.rpow_sub hY₀]
      norm_num
    rwa [he] at hh
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hY₀.le _) hd (show (0:ℝ) ≤ 15 by norm_num)
  have hp' : Y^(29/2:ℝ) ≤ X := by
    simpa only [←Real.rpow_mul hY₀.le,←Real.rpow_mul hX.le,
      show (29/30:ℝ)*15=29/2 by norm_num,show (1/15:ℝ)*15=1 by norm_num,Real.rpow_one] using hp
  have h14 : Y^(14:ℝ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hY (by norm_num : (14:ℝ) ≤ 29/2)).trans hp'
  calc
    Y = (Y^(14:ℝ))^(1/14:ℝ) := by
      rw [←Real.rpow_mul hY₀.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hY₀.le _) h14 (by norm_num)

theorem eventually_short_upper (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ X Y : ℝ,
      Real.exp ((Real.log (2+Real.log N))^12) ≤ Y → 0 < X → 1 ≤ Y →
      Y ≤ X^(1/15:ℝ)*(2+Real.log N)^K → Y ≤ X^(1/14:ℝ) := by
  filter_upwards [B33SuperlogScale.eventually_nat_log_cost 2 1 K (1/30) (by norm_num)] with N hN
  intro X Y hcut hX hY hYX
  exact short_upper hX hY (by simpa only [one_mul] using hN Y hcut) hYX

end
end B33HighPrimeRangeGeometry

end

section

namespace B33HighPrimeRangeScales

noncomputable section

theorem sixteen_sqrt {N : ℝ} (hN : 256 ≤ N) : 16*Real.sqrt N ≤ N := by
  have hN₀ : 0 ≤ N := by linarith
  have hs : 16 ≤ Real.sqrt N := by nlinarith [Real.sq_sqrt hN₀,Real.sqrt_nonneg N]
  calc
    _ ≤ Real.sqrt N*Real.sqrt N := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    _ = N := by simpa only [pow_two] using Real.sq_sqrt hN₀

theorem quarter_two {N : ℝ} (hN : 16 ≤ N) : 2 ≤ N^(1/4:ℝ) := by
  have hpow : (2:ℝ)^4 ≤ N := by simpa only [show (2:ℝ)^4=16 by norm_num] using hN
  have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2^4) hpow (show (0:ℝ) ≤ 1/4 by norm_num)
  have he : ((2:ℝ)^4)^(1/4:ℝ)=2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rwa [he] at hh

theorem short_power_sqrt {N Y : ℝ} (hN : 1 ≤ N) (hY : 0 ≤ Y)
    (hYN : Y ≤ N^(1/14:ℝ)) (k : ℕ) (hk : k ≤ 7) : Y^k ≤ Real.sqrt N := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hkR : (k:ℝ) ≤ 7 := by exact_mod_cast hk
  calc
    _ ≤ (N^(1/14:ℝ))^k := pow_le_pow_left₀ hY hYN k
    _ = N^((1/14:ℝ)*k) := (Real.rpow_mul_natCast hN₀.le _ _).symm
    _ ≤ N^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    _ = _ := (Real.sqrt_eq_rpow N).symm

theorem coarse_scales {N X Y B C : ℝ} (hN : 256 ≤ N) (hX : 1 ≤ X)
    (hXN : X ≤ N) (hY : 0 ≤ Y) (hYX : Y ≤ X^(1/14:ℝ))
    (hB : B ≤ Y^(1/30:ℝ)) (hCX : C ≤ Real.sqrt X*B) :
    4*Y^2 ≤ N ∧ 16*Y^5 ≤ N ∧ 2*C ≤ N := by
  have hN₁ : 1 ≤ N := by linarith
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hYN : Y ≤ N^(1/14:ℝ) :=
    hYX.trans (Real.rpow_le_rpow hX₀.le hXN (by norm_num))
  have hy₂ := short_power_sqrt hN₁ hY hYN 2 (by decide)
  have hy₅ := short_power_sqrt hN₁ hY hYN 5 (by decide)
  have hroot := sixteen_sqrt hN
  have hBN : B ≤ X^(1/420:ℝ) := calc
    _ ≤ Y^(1/30:ℝ) := hB
    _ ≤ (X^(1/14:ℝ))^(1/30:ℝ) := Real.rpow_le_rpow hY hYX (by norm_num)
    _ = _ := by rw [←Real.rpow_mul hX₀.le]; norm_num
  have hCpow : C ≤ N^(3/4:ℝ) := calc
    _ ≤ Real.sqrt X*B := hCX
    _ ≤ Real.sqrt X*X^(1/420:ℝ) := mul_le_mul_of_nonneg_left hBN (Real.sqrt_nonneg X)
    _ = X^(211/420:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hX₀]; norm_num
    _ ≤ N^(211/420:ℝ) := Real.rpow_le_rpow hX₀.le hXN (by norm_num)
    _ ≤ N^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hy₂ (by norm_num : (0:ℝ) ≤ 4)).trans
      ((mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 16) (Real.sqrt_nonneg N)).trans hroot)
  · exact (mul_le_mul_of_nonneg_left hy₅ (by norm_num : (0:ℝ) ≤ 16)).trans hroot
  · calc
      _ ≤ 2*N^(3/4:ℝ) := mul_le_mul_of_nonneg_left hCpow (by norm_num)
      _ ≤ N^(1/4:ℝ)*N^(3/4:ℝ) :=
        mul_le_mul_of_nonneg_right (quarter_two (by linarith)) (by positivity)
      _ = N := by rw [←Real.rpow_add hN₀]; norm_num

theorem long_lower {M Y : ℝ} (hY : 0 < Y) (hMY : Y ≤ M*Y) : 1 ≤ M := by
  by_contra hnot
  have hh := mul_lt_mul_of_pos_right (lt_of_not_ge hnot) hY
  linarith

end
end B33HighPrimeRangeScales

end

section

namespace B33HighPrimeCutoffScale

open B33HighPrimeNonzeroAggregate B33HighPrimeSmooth B33HighPrimeModulusGeometry
open scoped SchwartzMap
noncomputable section

def cutoff (M Cut : ℝ) (δ T : ℕ) : ℕ := ⌊Cut*(δ:ℝ)*(T:ℝ)^2/M⌋₊

theorem cutoff_mul_le {M Cut : ℝ} (hM : 0 < M) (hCut : 0 ≤ Cut) (δ T : ℕ) :
    (cutoff M Cut δ T:ℝ)*M ≤ Cut*(δ:ℝ)*(T:ℝ)^2 := by
  exact (le_div_iff₀ hM).mp (Nat.floor_le (by positivity))

theorem cutoff_local {M Cut : ℝ} (hM : 0 < M) (hCut : 0 ≤ Cut)
    {δ R T : ℕ} (hδ : 0 < δ) (hR : 0 < R) (hT : T ≤ 2*R) :
    ((cutoff M Cut δ T:ℝ)*M)/((δ:ℝ)*(R:ℝ)^2) ≤ 4*Cut := by
  have hden : (0:ℝ)<(δ:ℝ)*(R:ℝ)^2 := by positivity
  have hTR : (T:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast hT
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ Cut*(δ:ℝ)*(T:ℝ)^2 := cutoff_mul_le hM hCut δ T
    _ ≤ Cut*(δ:ℝ)*(2*(R:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg T) hTR 2) (by positivity)
    _ = _ := by ring

theorem cutoff_global {M Cut : ℝ} (hM : 0 < M) (hCut : 0 ≤ Cut) (C δ : ℕ) :
    (cutoff M Cut δ (upper C δ):ℝ)*(δ:ℝ) ≤ 4*Cut*(C:ℝ)^2/M := by
  have hT : (upper C δ:ℝ)*(δ:ℝ) ≤ 2*(C:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2*C) δ
  apply (le_div_iff₀ hM).mpr
  calc
    _ = ((cutoff M Cut δ (upper C δ):ℝ)*M)*(δ:ℝ) := by ring
    _ ≤ (Cut*(δ:ℝ)*(upper C δ:ℝ)^2)*(δ:ℝ) :=
      mul_le_mul_of_nonneg_right (cutoff_mul_le hM hCut δ (upper C δ)) (Nat.cast_nonneg δ)
    _ = Cut*((upper C δ:ℝ)*(δ:ℝ))^2 := by ring
    _ ≤ Cut*(2*(C:ℝ))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hT 2) hCut
    _ = _ := by ring

def costBound (Φ : 𝓢(ℝ,ℂ)) (M Cut : ℝ) (a Y : ℕ) : ℝ :=
  3*(bound0 Φ)^2+8*bound0 Φ*Cut*(bound1 Φ+2*Real.pi*bound0 Φ*(a:ℝ)/(M*Y))

theorem actual_cost (Φ : 𝓢(ℝ,ℂ)) {M Cut : ℝ} (hM : 0 < M) (hCut : 0 ≤ Cut)
    {a δ Y R P T : ℕ} (hδ : 0 < δ) (hY : 0 < Y) (hR : 0 < R)
    (hP : P ≤ R) (hT : T ≤ 2*R) :
    explicitCost Φ M a δ Y R (cutoff M Cut δ T) P ≤ costBound Φ M Cut a Y := by
  let H := cutoff M Cut δ T
  let B := bound1 Φ*((H:ℝ)*M/((δ:ℝ)*R))+
    2*Real.pi*bound0 Φ*((a:ℝ)*H/((Y:ℝ)*δ*R))
  have hB₀ : 0 ≤ bound0 Φ := apply_nonneg _ _
  have hB₁ : 0 ≤ bound1 Φ := apply_nonneg _ _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hPR : (P:ℝ) ≤ R := by exact_mod_cast hP
  have hδ₀ : (δ:ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hY₀ : (Y:ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hR₀ : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hsc := cutoff_local hM hCut hδ hR hT
  have hbr : 0 ≤ bound1 Φ+2*Real.pi*bound0 Φ*(a:ℝ)/(M*Y) := by positivity
  calc
    _ = 3*(bound0 Φ)^2+(2*bound0 Φ*(P:ℝ)/(R:ℝ)^2)*B := rfl
    _ ≤ 3*(bound0 Φ)^2+(2*bound0 Φ*(R:ℝ)/(R:ℝ)^2)*B := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPR (by positivity)) (sq_nonneg _)) hB
    _ = 3*(bound0 Φ)^2+2*bound0 Φ*(((H:ℝ)*M)/((δ:ℝ)*(R:ℝ)^2))*
        (bound1 Φ+2*Real.pi*bound0 Φ*(a:ℝ)/(M*Y)) := by
      dsimp only [B]
      field_simp [hM.ne',hδ₀,hY₀,hR₀]
      <;> ring
    _ ≤ 3*(bound0 Φ)^2+2*bound0 Φ*(4*Cut)*
        (bound1 Φ+2*Real.pi*bound0 Φ*(a:ℝ)/(M*Y)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsc (by positivity : (0:ℝ)≤2*bound0 Φ)) hbr)
    _ = _ := by unfold costBound; ring

end
end B33HighPrimeCutoffScale

end

section

namespace B33HighPrimeCutoffBudget

open B33HighPrimeCutoffScale B33HighPrimeModulusGeometry
noncomputable section

theorem cutoff_short {M Cut B : ℝ} (hM : 0 < M) (hCut : 0 ≤ Cut) (hB : 0 < B)
    (C δ Y : ℕ) (hδ : 0 < δ) (hC : (C:ℝ) ≤ Real.sqrt (M*Y)*B) :
    (cutoff M Cut δ (upper C δ):ℝ) ≤ 4*Cut*(Y:ℝ)*B^2 := by
  have hMY : 0 ≤ M*(Y:ℝ) := mul_nonneg hM.le (Nat.cast_nonneg Y)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg C) hC 2
  rw [mul_pow,Real.sq_sqrt hMY] at hsq
  have hδ₁ : (1:ℝ) ≤ δ := by exact_mod_cast hδ
  calc
    _ ≤ (cutoff M Cut δ (upper C δ):ℝ)*(δ:ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hδ₁
    _ ≤ 4*Cut*(C:ℝ)^2/M := cutoff_global hM hCut C δ
    _ ≤ 4*Cut*((M*Y)*B^2)/M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring

theorem cutoff_lt_square {M Cut B : ℝ} (hM : 0 < M) (hCut : 0 ≤ Cut) (hB : 0 < B)
    (C δ Y : ℕ) (hδ : 0 < δ) (hY : 0 < Y)
    (hC : (C:ℝ) ≤ Real.sqrt (M*Y)*B) (hcost : 4*Cut*B^2 < (Y:ℝ)) :
    cutoff M Cut δ (upper C δ) < Y^2 := by
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hh : (cutoff M Cut δ (upper C δ):ℝ) < (Y:ℝ)^2 := calc
    _ ≤ 4*Cut*(Y:ℝ)*B^2 := cutoff_short hM hCut hB C δ Y hδ hC
    _ = (4*Cut*B^2)*(Y:ℝ) := by ring
    _ < (Y:ℝ)*(Y:ℝ) := mul_lt_mul_of_pos_right hcost hYr
    _ = _ := by ring
  exact_mod_cast hh

theorem zero_argument {H Y : ℕ} (hH : H < Y^2) : H*Y ≤ Y^3 := by
  calc
    _ ≤ Y^2*Y := Nat.mul_le_mul_right Y hH.le
    _ = _ := by ring

theorem nonzero_arguments {N a H Y T : ℕ} (ha : a ≤ N) (hH : H ≤ Y^2)
    (hY₂ : 4*Y^2 ≤ N) (hY₅ : 16*Y^5 ≤ N) (hT : T ≤ N) :
    4*Y^2*T ≤ N^2 ∧ 16*a*H*Y^3 ≤ N^2 := by
  constructor
  · simpa only [pow_two] using Nat.mul_le_mul hY₂ hT
  · calc
      _ ≤ 16*a*Y^2*Y^3 := Nat.mul_le_mul_right (Y^3) (Nat.mul_le_mul_left (16*a) hH)
      _ = a*(16*Y^5) := by ring
      _ ≤ N*N := Nat.mul_le_mul ha hY₅
      _ = _ := by ring

end
end B33HighPrimeCutoffBudget

end

section

namespace B33HighPrimeCutoffEventual

open Filter
noncomputable section

theorem eventually_Y_large (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ Y : ℝ,
      Real.exp ((Real.log (2+Real.log N))^12) ≤ Y → K ≤ Y := by
  filter_upwards [B33SuperlogScale.eventually_nat_log_cost 2 K 0 1 (by norm_num)] with N hN
  intro Y hY
  simpa only [Real.rpow_zero,mul_one,Real.rpow_one] using hN Y hY

theorem eventually_cutoff_legal (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ Y : ℝ,
      Real.exp ((Real.log (2+Real.log N))^12) ≤ Y → 1 < Y →
        4*Y^(1/4096:ℝ)*((2+Real.log N)^K)^2 < Y := by
  filter_upwards [B33SuperlogScale.eventually_nat_log_cost 2 4 (2*K) (1/2) (by norm_num)] with N hN
  intro Y hcut hY
  have hY₀ : 0 < Y := zero_lt_one.trans hY
  have hL : 0 < 2+Real.log N := by have := Real.log_natCast_nonneg N; linarith
  have hpow : ((2+Real.log N)^K)^2=(2+Real.log N)^(2*K) := by
    rw [←Real.rpow_mul_natCast hL.le]
    congr 1
    ring
  have hb : 4*((2+Real.log N)^K)^2 ≤ Y^(1/2:ℝ) := by
    rw [hpow]
    exact hN Y hcut
  calc
    _ = Y^(1/4096:ℝ)*(4*((2+Real.log N)^K)^2) := by ring
    _ ≤ Y^(1/4096:ℝ)*Y^(1/2:ℝ) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Y^((1/4096:ℝ)+1/2) := (Real.rpow_add hY₀ _ _).symm
    _ < Y^1 := Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
    _ = _ := Real.rpow_one Y

end
end B33HighPrimeCutoffEventual

end

section

namespace B33HighPrimeAdmissibleRange

open Filter B33HighPrimeRangeGeometry B33HighPrimeRangeScales B33HighPrimeCutoffEventual
noncomputable section

structure Admissible (N C Y : ℕ) (M K : ℝ) : Prop where
  Nlarge : 1 ≤ N
  Ylarge : 16 ≤ Y
  Mlarge : 1 ≤ M
  Xlarge : 1 ≤ M*Y
  Nsquared : (N:ℝ) ≤ (M*Y)^2
  Ysmall : (Y:ℝ) ≤ (M*Y)^(1/14:ℝ)
  modulus : 2*C ≤ N
  cap₂ : 4*Y^2 ≤ N
  cap₅ : 16*Y^5 ≤ N
  logFactor : 1 ≤ (2+Real.log N)^K
  cutoff : 1 ≤ (Y:ℝ)^(1/4096:ℝ)
  shortCutoff : 4*(Y:ℝ)^(1/4096:ℝ)*((2+Real.log N)^K)^2 < (Y:ℝ)

theorem eventually_admissible (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀ (a C Y : ℕ) (M : ℝ),
      0 < M → 0 < Y → a ≤ N → M*Y ≤ (N:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ M*Y →
      (C:ℝ) ≤ Real.sqrt (M*Y)*(2+Real.log N)^K →
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
      (Y:ℝ) ≤ (M*Y)^(1/15:ℝ)*(2+Real.log N)^K →
        Admissible N C Y M K := by
  filter_upwards [eventually_ge_atTop (256:ℕ),eventually_Y_large 16,
    eventually_short_upper K,eventually_cutoff_legal K,
    B33SuperlogScale.eventually_nat_log_cost 2 1 K (1/30) (by norm_num)] with N hN hYbig hYS hcutLegal hBsmall
  intro a C Y M hM hY haN hXN hNX hCX hcut hYX
  have hNr : (256:ℝ) ≤ N := by exact_mod_cast hN
  have hN₁ : (1:ℝ) ≤ N := by linarith
  have hN₀ : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hY₁₆ : (16:ℝ) ≤ Y := hYbig Y hcut
  have hY₁ : (1:ℝ) ≤ Y := by linarith
  have hX₁ : 1 ≤ M*Y := (Real.one_le_rpow hN₁ (by norm_num : (0:ℝ) ≤ 1/2)).trans hNX
  have hX₀ : 0 < M*Y := zero_lt_one.trans_le hX₁
  have hYN : (Y:ℝ) ≤ (M*Y)^(1/14:ℝ) := hYS (M*Y) Y hcut hX₀ hY₁ hYX
  have hsmallB : (2+Real.log N)^K ≤ (Y:ℝ)^(1/30:ℝ) := by
    simpa only [one_mul] using hBsmall Y hcut
  have hcoarse := coarse_scales hNr hX₁ hXN hYr.le hYN hsmallB hCX
  have hYMX : (Y:ℝ) ≤ M*Y := hYN.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX₁ (show (1/14:ℝ) ≤ 1 by norm_num))
  have hNSq : (N:ℝ) ≤ (M*Y)^2 := by
    have hl : Real.sqrt (N:ℝ) ≤ M*Y := by simpa only [Real.sqrt_eq_rpow] using hNX
    simpa only [Real.sq_sqrt hN₀] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  refine ⟨by omega,by exact_mod_cast hY₁₆,long_lower hYr hYMX,hX₁,hNSq,hYN,
    ?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hcoarse.2.2
  · exact_mod_cast hcoarse.1
  · exact_mod_cast hcoarse.2.1
  · apply Real.one_le_rpow _ hK
    have := Real.log_natCast_nonneg N
    linarith
  · exact Real.one_le_rpow hY₁ (by norm_num)
  · exact hcutLegal Y hcut (by linarith)

end
end B33HighPrimeAdmissibleRange

end

section

namespace B33HighPrimeBudgetAlgebra

noncomputable section

theorem zero_majorant {M δ Y h L B₀ H Cut B d D : ℝ}
    (hδ : 0 < δ) (hY : 0 < Y) (hh₀ : 0 ≤ h) (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀)
    (hH₀ : 0 ≤ H) (hCut : 0 ≤ Cut) (hB : 0 ≤ B) (hd₀ : 0 ≤ d) (hD : 0 ≤ D)
    (hh : h ≤ L) (hH : H ≤ 4*Cut*Y*B^2) (hd : d ≤ D) :
    256*M^2/δ^2*h^3*B₀^2*H*Y^2*d ≤
      (M*Y^2)^2/δ^2*(1024*L^3*B₀^2*Cut*B^2*D/Y) := by
  calc
    _ ≤ 256*M^2/δ^2*L^3*B₀^2*(4*Cut*Y*B^2)*Y^2*D := by gcongr
    _ = _ := by field_simp [hδ.ne',hY.ne'] <;> ring

theorem nonzero_majorant {M δ Y h L F W D Q Cut B K cap Z : ℝ}
    (hh₀ : 0 ≤ h) (hL : 0 ≤ L) (hF₀ : 0 ≤ F) (hW₀ : 0 ≤ W) (hD₀ : 0 ≤ D)
    (hQ₀ : 0 ≤ Q) (hCut : 0 ≤ Cut) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hcap : 0 ≤ cap) (hZ : 0 ≤ Z)
    (hh : h ≤ L) (hF : F ≤ 4*L*cap) (hW : W ≤ Cut*B*K) (hD : D ≤ cap)
    (hQ : Q ≤ 16*Cut^2*Z*B^7) :
    (M*Y^2)^2/δ^2*(3072*h^3*F*W*D*Q) ≤
      (M*Y^2)^2/δ^2*(196608*L^4*K*Cut^3*B^8*cap^2*Z) := by
  calc
    _ ≤ (M*Y^2)^2/δ^2*(3072*L^3*(4*L*cap)*(Cut*B*K)*cap*(16*Cut^2*Z*B^7)) := by
      gcongr
    _ = _ := by ring

theorem nonzero_normalization {M δ Y R h F W D H : ℝ} (hM : M ≠ 0)
    (hδ : δ ≠ 0) (hY : Y ≠ 0) (hR : R ≠ 0) :
    3072*M^2/δ^2*h^3*F*W*D*H^2*Y^5/R=
      (M*Y^2)^2/δ^2*(3072*h^3*F*W*D*(H^2*Y/R)) := by
  field_simp [hM,hδ,hY,hR]
  <;> ring

end
end B33HighPrimeBudgetAlgebra

end

section

namespace B33HighPrimeUniformCaps

open Finset Filter B33UniformDivisorCap
open scoped Classical
noncomputable section

theorem cap_mono {M N : ℕ} (hMN : M ≤ N) : divisorCap M ≤ divisorCap N := by
  unfold divisorCap
  apply Finset.sup_le
  intro n hn
  exact divisor_le_cap (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hMN)

theorem eventually_cap_power (k : ℕ) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop,∀ K : ℕ,K ≤ N^k →
      (divisorCap K:ℝ) ≤ (N:ℝ)^((k:ℝ)/32768) := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp eventually_cap_small
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  intro K hK
  have hN₁ : 1 ≤ N := (le_max_right _ _).trans hN
  have hNp : N ≤ N^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN₁ hk
  have hcap := hN₀ (N^k) (((le_max_left _ _).trans hN).trans hNp)
  have hmono : (divisorCap K:ℝ) ≤ divisorCap (N^k) := by exact_mod_cast cap_mono hK
  apply hmono.trans
  apply hcap.trans_eq
  rw [Nat.cast_pow,←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

theorem eventually_zero_cap :
    ∀ᶠ N : ℕ in atTop,∀ Y K : ℕ,
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) → K ≤ Y^3 →
        (divisorCap K:ℝ) ≤ (Y:ℝ)^(3/32768:ℝ) := by
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (eventually_cap_power 3 (by decide))
  have hy := B33SuperlogScale.eventually_nat_log_cost 2 (Y₀:ℝ) 0 1 (by norm_num)
  filter_upwards [hy] with N hN
  intro Y K hcut hK
  have hYY : (Y₀:ℝ) ≤ Y := by simpa only [Real.rpow_zero,mul_one,Real.rpow_one] using hN Y hcut
  have hYYN : Y₀ ≤ Y := by exact_mod_cast hYY
  simpa only [Nat.cast_ofNat] using hY₀ Y hYYN K hK

end
end B33HighPrimeUniformCaps

end

section

namespace B33HighPrimeCapProducts

open Filter B33UniformDivisorCap B33HighPrimeUniformCaps
noncomputable section

theorem eventually_cap_square :
    ∀ᶠ N : ℕ in atTop,∀ X : ℝ,0 < X → (N:ℝ) ≤ X^2 →
      (divisorCap (N^2):ℝ)^2 ≤ X^(1/4096:ℝ) := by
  filter_upwards [eventually_cap_power 2 (by decide),eventually_ge_atTop (1:ℕ)] with N hcap hN
  intro X hX hNX
  have hN₀ : (0:ℝ)<N := by exact_mod_cast hN
  have hc : (divisorCap (N^2):ℝ) ≤ (N:ℝ)^(1/16384:ℝ) := by
    simpa only [show ((2:ℕ):ℝ)/32768=(1/16384:ℝ) by norm_num] using hcap (N^2) le_rfl
  calc
    _ ≤ ((N:ℝ)^(1/16384:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    _ = (N:ℝ)^(1/8192:ℝ) := by
      rw [←Real.rpow_mul_natCast hN₀.le]
      norm_num
    _ ≤ (X^2)^(1/8192:ℝ) := Real.rpow_le_rpow hN₀.le hNX (by norm_num)
    _ = _ := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hX.le]
      norm_num

theorem eventually_short_cap :
    ∀ᶠ N : ℕ in atTop,∀ Y : ℕ,
      Real.exp ((Real.log (2+Real.log N))^12) ≤ (Y:ℝ) →
        (divisorCap (Y^3):ℝ) ≤ (Y:ℝ)^(3/32768:ℝ) := by
  filter_upwards [eventually_zero_cap] with N hN
  intro Y hY
  exact hN Y (Y^3) hY le_rfl

end
end B33HighPrimeCapProducts

end

section

namespace B33HighPrimeVarianceBridge

open Finset
open scoped SchwartzMap
noncomputable section

theorem window_reindex (M : ℝ) (hM : 0 < M) (F : ℕ → ℂ) :
    (∑ m ∈ B33NatPairPoisson.primeRange M,
      B33WindowDilation.window B33PositivePrimeWindow.primeWindow M hM (m:ℝ)*F m)=
      ∑ j ∈ range ⌈4*M⌉₊,B33PositivePrimeWindow.primeWindow ((1+(j:ℝ))/M)*F (j+1) := by
  unfold B33NatPairPoisson.primeRange
  rw [←Nat.range_succ_eq_Icc_zero,sum_range_succ']
  have hz : B33WindowDilation.window B33PositivePrimeWindow.primeWindow M hM 0=0 :=
    B33PositivePrimeWindow.scaled_zero_nonpos hM le_rfl
  simp only [Nat.cast_zero,hz,zero_mul,add_zero,zero_add,B33WindowDilation.window_apply,
    Nat.cast_add,Nat.cast_one,add_comm]

theorem self_re (z : ℂ) : (z*star z).re=‖z‖^2 := by
  change (z*(starRingEnd ℂ) z).re=‖z‖^2
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem point_identity (z w : ℂ) :
    ‖z-w‖^2=(z*star z).re-(w*star w).re-2*((z-w)*star w).re := by
  rw [B33HighPrimeDispersion.norm_sub_sq,sub_mul,Complex.sub_re,self_re,self_re]
  ring

def quad {ι : Type*} (S : Finset ι) (ψ : ι → ℝ) (x : ι → ℂ) : ℂ :=
  ∑ j ∈ S,(ψ j:ℂ)*(x j*star (x j))

def mixed {ι : Type*} (S : Finset ι) (ψ : ι → ℝ) (x y : ι → ℂ) : ℂ :=
  ∑ j ∈ S,(ψ j:ℂ)*((x j-y j)*star (y j))

theorem identity {ι : Type*} (S : Finset ι) (ψ : ι → ℝ) (x y : ι → ℂ) :
    (∑ j ∈ S,ψ j*‖x j-y j‖^2)=
      (quad S ψ x).re-(quad S ψ y).re-2*(mixed S ψ x y).re := by
  have hre (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re=r*z.re := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [quad,mixed,Complex.re_sum,hre,point_identity,mul_sub,sum_sub_distrib]
  rw [mul_sum]
  apply congrArg₂ (fun a b : ℝ => a-b)
  · rfl
  · apply sum_congr rfl
    intro j hj
    ring

theorem bound {ι : Type*} (S : Finset ι) (ψ : ι → ℝ) (x y : ι → ℂ) (principal : ℂ) :
    (∑ j ∈ S,ψ j*‖x j-y j‖^2) ≤
      ‖quad S ψ x-principal‖+‖quad S ψ y-principal‖+2*‖mixed S ψ x y‖ := by
  rw [identity]
  have hW := Complex.re_le_norm (quad S ψ x-principal)
  have hU := Complex.re_le_norm (-(quad S ψ y-principal))
  have hM := Complex.re_le_norm (-mixed S ψ x y)
  simp only [Complex.sub_re,Complex.neg_re,norm_neg] at hW hU hM
  linarith

end
end B33HighPrimeVarianceBridge

end

section

namespace B33HighPrimeDiagonalPoint

open Finset B33HighPrimeDispersion
open scoped Classical
noncomputable section

def lineHit (C : Finset ℕ) (lam : ℕ → ℂ) (a m p : ℕ) : ℂ :=
  ∑ c ∈ C,lam c*hit (a:ℤ) c m p

theorem lineHit_bound (C : Finset ℕ) (lam : ℕ → ℂ) (a m p : ℕ)
    (hl : ∀ c ∈ C,‖lam c‖ ≤ 1) (hshift : (m:ℤ)*p-a ≠ 0) :
    ‖lineHit C lam a m p‖ ≤ (((m:ℤ)*p-a).natAbs.divisors.card:ℝ) := by
  let V : Finset ℕ := C.filter (fun (c : ℕ) => (c:ℤ) ∣ (m:ℤ)*p-a)
  have he : lineHit C lam a m p=∑ c ∈ V,lam c := by
    unfold lineHit hit
    simp only [mul_ite,mul_one,mul_zero,←sum_filter]
    rfl
  have hsub : V ⊆ ((m:ℤ)*p-a).natAbs.divisors := by
    intro c hc
    have hd := (mem_filter.mp hc).2
    have hdN : c ∣ ((m:ℤ)*p-a).natAbs := by
      rwa [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hd
    exact Nat.mem_divisors.mpr ⟨hdN,Int.natAbs_ne_zero.mpr hshift⟩
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _c ∈ V,(1:ℝ) := sum_le_sum (fun c hc => hl c (mem_filter.mp hc).1)
    _ = (V.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hsub

theorem lineHit_square (C : Finset ℕ) (lam : ℕ → ℂ) (a m p : ℕ)
    (hl : ∀ c ∈ C,‖lam c‖ ≤ 1) (hshift : (m:ℤ)*p-a ≠ 0) :
    ‖lineHit C lam a m p‖^2 ≤ (((m:ℤ)*p-a).natAbs.divisors.card:ℝ)^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (lineHit_bound C lam a m p hl hshift) 2

theorem prime_shift_nonzero {p a : ℕ} (hp : p.Prime) (ha : p.Coprime a) (m : ℕ) :
    (m:ℤ)*p-a ≠ 0 := by
  intro hzero
  have hmp : m*p=a := by exact_mod_cast sub_eq_zero.mp hzero
  have hd : p ∣ a := hmp ▸ dvd_mul_left p m
  have hpp := ha.coprime_dvd_right hd
  exact hp.ne_one (by simpa only [Nat.Coprime,Nat.gcd_self] using hpp)

end
end B33HighPrimeDiagonalPoint

end

section

namespace B33HighPrimePrimeCRT

open Finset B33HighPrimePrimeFibers B33HighPrimePrimeIndicators B33RHKernelMain
open scoped Classical
noncomputable section

theorem fiber_test {δ : ℕ} [NeZero δ] (a c lo hi : ℕ) (hd : δ ∣ c)
    (F : ZMod δ → ℂ) :
    (∑ r ∈ units δ,B33HighPrimePrimeIndicators.fiber a c lo hi r*F r)=
      ∑ p ∈ maskedPrimes a c lo hi,F (p:ZMod δ) := by
  have hm (p : ℕ) (hp : p ∈ maskedPrimes a c lo hi) : (p:ZMod δ) ∈ units δ :=
    mem_filter.mpr ⟨mem_univ _,prime_unit hd hp⟩
  rw [←sum_fiberwise_of_maps_to hm (fun p => F (p:ZMod δ))]
  apply sum_congr rfl
  intro r hr
  unfold B33HighPrimePrimeIndicators.fiber B33CharacterFibers.push
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  have hp' : (p:ZMod δ)=r := (mem_filter.mp hp).2
  rw [hp',one_mul]

theorem dilated_fiber_test {δ : ℕ} [NeZero δ] (a c lo hi : ℕ) (hd : δ ∣ c)
    (u : (ZMod δ)ˣ) (F : ZMod δ → ℂ) :
    (∑ r ∈ units δ,B33HighPrimePrimeIndicators.fiber a c lo hi ((u:ZMod δ)*r)*F r)=
      ∑ p ∈ maskedPrimes a c lo hi,F ((↑(u⁻¹):ZMod δ)*(p:ZMod δ)) := by
  have he := B33HighPrimePrimeVariance.unit_mul_sum u
    (fun r => B33HighPrimePrimeIndicators.fiber a c lo hi r*F ((↑(u⁻¹):ZMod δ)*r))
  simp only [←mul_assoc,Units.inv_mul,one_mul] at he
  exact he.trans (fiber_test a c lo hi hd (fun r => F ((↑(u⁻¹):ZMod δ)*r)))

def compatibilityMass (δ a c₁ c₂ lo hi : ℕ) : ℂ :=
  ∑ p ∈ maskedPrimes a c₁ lo hi,∑ q ∈ maskedPrimes a c₂ lo hi,
    if (p:ZMod δ)=(q:ZMod δ) then 1 else 0

theorem compatibility_fibers {δ : ℕ} [NeZero δ] (a c₁ c₂ lo hi : ℕ)
    (hd₁ : δ ∣ c₁) (u v : (ZMod δ)ˣ) :
    (∑ r ∈ units δ,B33HighPrimePrimeIndicators.fiber a c₁ lo hi ((u:ZMod δ)*r)*
      star (B33HighPrimePrimeIndicators.fiber a c₂ lo hi ((v:ZMod δ)*r)))=
      ∑ p ∈ maskedPrimes a c₁ lo hi,∑ q ∈ maskedPrimes a c₂ lo hi,
        if (p:ZMod δ)*(v:ZMod δ)=(q:ZMod δ)*(u:ZMod δ) then 1 else 0 := by
  rw [dilated_fiber_test a c₁ lo hi hd₁ u]
  apply sum_congr rfl
  intro p hp
  have heq (q : ℕ) : (q:ZMod δ)=(v:ZMod δ)*((↑(u⁻¹):ZMod δ)*(p:ZMod δ)) ↔
      (p:ZMod δ)*(v:ZMod δ)=(q:ZMod δ)*(u:ZMod δ) := by
    constructor
    · intro he
      rw [he]
      have hc : ((v:ZMod δ)*((↑(u⁻¹):ZMod δ)*(p:ZMod δ)))*(u:ZMod δ)=
          ((p:ZMod δ)*(v:ZMod δ))*((↑(u⁻¹):ZMod δ)*(u:ZMod δ)) := by ring
      rw [hc,Units.inv_mul,mul_one]
    · intro he
      have hh : ((p:ZMod δ)*(v:ZMod δ))*(↑(u⁻¹):ZMod δ)=(q:ZMod δ) := by
        rw [he,mul_assoc,Units.mul_inv,mul_one]
      exact hh.symm.trans (by ring)
  simp only [B33HighPrimePrimeIndicators.fiber,B33CharacterFibers.push,star_sum,
    sum_filter,heq,apply_ite,star_one,star_zero]

theorem compatibility_identity {δ : ℕ} [NeZero δ] (a c₁ c₂ lo hi : ℕ)
    (hd₁ : δ ∣ c₁) :
    (∑ r ∈ units δ,B33HighPrimePrimeIndicators.fiber a c₁ lo hi r*
      star (B33HighPrimePrimeIndicators.fiber a c₂ lo hi r))=
      compatibilityMass δ a c₁ c₂ lo hi := by
  simpa only [Units.val_one,one_mul,mul_one,compatibilityMass] using
    compatibility_fibers a c₁ c₂ lo hi hd₁ (1:(ZMod δ)ˣ) (1:(ZMod δ)ˣ)

theorem actual_compatibility_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c₁ c₂ lo hi δ : ℕ) [NeZero δ],
      1 ≤ a → 1 ≤ c₁ → 1 ≤ c₂ → a ≤ N → c₁ ≤ N → c₂ ≤ N →
      16 ≤ lo → δ ≤ lo → lo ≤ hi → hi ≤ a+1 → δ ∣ c₁ → δ ∣ c₂ →
      ‖compatibilityMass δ a c₁ c₂ lo hi-
        ((maskedPrimes a c₁ lo hi).card:ℂ)*(maskedPrimes a c₂ lo hi).card/(δ.totient:ℂ)‖ ≤
          K^2*(L N)^4*(hi:ℝ) := by
  obtain ⟨K,hK,hb⟩ := B33HighPrimePrimeIndicators.actual_prime_covariance hGRH
  refine ⟨K,hK,?_⟩
  intro N a c₁ c₂ lo hi δ inst ha hc₁ hc₂ haN hc₁N hc₂N hlo hd hlohi hhi hd₁ hd₂
  have hh := hb N a c₁ c₂ lo hi δ ha hc₁ hc₂ haN hc₁N hc₂N hlo hd hlohi hhi hd₁ hd₂ 1 1
  simpa only [Units.val_one,one_mul,compatibility_identity a c₁ c₂ lo hi hd₁] using hh

end
end B33HighPrimePrimeCRT

end

section

namespace B33HighPrimeFirstZero

open Finset B33HighPrimePrimeFibers B33HighPrimePrimeCRT B33RHKernelMain
open scoped Classical
noncomputable section

def kernel (c a m n : ℕ) : ℂ :=
  B33HighPrimeDispersion.hit (a:ℤ) c m n-B33HighPrimeDispersion.mean c m n

theorem hit_eq (c a m n : ℕ) :
    B33HighPrimeDispersion.hit (a:ℤ) c m n=B33FinePairFactor.hit c a m n := by
  unfold B33HighPrimeDispersion.hit B33FinePairFactor.hit
  apply if_congr _ rfl rfl
  simp only [Nat.modEq_iff_dvd,Nat.cast_mul]
  exact dvd_sub_comm

theorem kernel_zero_of_nonunit {c a m n : ℕ} (ha : a.Coprime c)
    (hm : ¬ m.Coprime c) : kernel c a m n=0 := by
  have hmn : ¬ (m*n).Coprime c := fun hh => hm (Nat.coprime_mul_iff_left.mp hh).1
  have hh : ¬ m*n ≡ a [MOD c] := by
    intro he
    exact hmn (he.gcd_eq.trans ha)
  simp only [kernel,hit_eq,B33FinePairFactor.hit,B33HighPrimeDispersion.mean,
    if_neg hh,if_neg hmn,sub_self]

theorem kernel_on_unit {c a m n : ℕ} (hm : m.Coprime c) (hn : n.Coprime c) :
    kernel c a m n=B33FinePairFactor.hit c a m n-B33FinePairFactor.unitMass c n := by
  simp only [kernel,hit_eq,B33HighPrimeDispersion.mean,if_pos (Nat.coprime_mul_iff_left.mpr ⟨hm,hn⟩),
    B33FinePairFactor.unitMass,if_pos hn,one_div]

theorem sum_units {L : ℕ} [NeZero L] (F : ZMod L → ℂ)
    (hF : ∀ r,¬ IsUnit r → F r=0) :
    (∑ r : ZMod L,F r)=∑ u : (ZMod L)ˣ,F (u:ZMod L) := by
  have he : (∑ u : (ZMod L)ˣ,F (u:ZMod L))=
      ∑ r ∈ B33CenteredParseval.unitsSet L,F r := by
    apply sum_bij (fun (u : (ZMod L)ˣ) _ => (u:ZMod L))
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
    · intro u hu v hv he
      exact Units.ext he
    · intro r hr
      exact ⟨(mem_filter.mp hr).2.unit,mem_univ _,(mem_filter.mp hr).2.unit_spec⟩
    · intro u hu
      rfl
  rw [he]
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr hnot
  exact hF r (by simpa only [B33CenteredParseval.unitsSet,mem_filter,mem_univ,true_and] using hnot)

def pairPeriod (a c₁ c₂ p q : ℕ) [NeZero (c₁.lcm c₂)] : ℂ :=
  (∑ m : ZMod (c₁.lcm c₂),kernel c₁ a m.val p*star (kernel c₂ a m.val q))/
    (c₁.lcm c₂:ℂ)

theorem pair_period {a c₁ c₂ p q : ℕ}
    [NeZero c₁] [NeZero c₂] [NeZero (c₁.lcm c₂)]
    (ha : a.Coprime (c₁.lcm c₂)) (hp : p.Coprime c₁) (hq : q.Coprime c₂) :
    pairPeriod a c₁ c₂ p q=
      ((if p ≡ q [MOD c₁.gcd c₂] then (1:ℂ) else 0)-((c₁.gcd c₂).totient:ℂ)⁻¹)/
        (c₁.lcm c₂:ℂ) := by
  let L := c₁.lcm c₂
  have ha₁ := ha.coprime_dvd_right (Nat.dvd_lcm_left c₁ c₂)
  have ha₂ := ha.coprime_dvd_right (Nat.dvd_lcm_right c₁ c₂)
  have hnon (r : ZMod L) (hr : ¬ IsUnit r) :
      kernel c₁ a r.val p*star (kernel c₂ a r.val q)=0 := by
    have hnot : ¬ r.val.Coprime L := by
      intro hh
      exact hr (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime r.val L).2 hh)
    by_cases h₁ : r.val.Coprime c₁
    · have h₂ : ¬ r.val.Coprime c₂ := fun h₂ =>
        hnot ((h₁.mul_right h₂).coprime_dvd_right (Nat.lcm_dvd_mul c₁ c₂))
      rw [kernel_zero_of_nonunit ha₂ h₂,star_zero,mul_zero]
    · rw [kernel_zero_of_nonunit ha₁ h₁,zero_mul]
  have hunit (u : (ZMod L)ˣ) : u.val.val.Coprime L :=
    (ZMod.isUnit_iff_coprime u.val.val L).1 (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
  have h₁ (u : (ZMod L)ˣ) : kernel c₁ a u.val.val p=
      B33FinePairFactor.hit c₁ a u.val.val p-B33FinePairFactor.unitMass c₁ p :=
    kernel_on_unit ((hunit u).coprime_dvd_right (Nat.dvd_lcm_left c₁ c₂)) hp
  have h₂ (u : (ZMod L)ˣ) : kernel c₂ a u.val.val q=
      B33FinePairFactor.hit c₂ a u.val.val q-B33FinePairFactor.unitMass c₂ q :=
    kernel_on_unit ((hunit u).coprime_dvd_right (Nat.dvd_lcm_right c₁ c₂)) hq
  have hφL : (L.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos L)).ne'
  have hφδ : ((c₁.gcd c₂).totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left _ (NeZero.pos c₁))).ne'
  have ht : ((c₁.gcd c₂).totient:ℂ)*(L.totient:ℂ)=(c₁.totient:ℂ)*c₂.totient := by
    exact_mod_cast B33SharedZeroFrequency.totient_gcd_lcm (NeZero.pos c₁) (e:=c₂)
  have hs := (div_eq_iff hφL).mp (B33SharedZeroFrequency.shared_zero_frequency ha hp hq)
  unfold pairPeriod
  rw [sum_units (fun r : ZMod L => kernel c₁ a r.val p*star (kernel c₂ a r.val q)) hnon]
  simp_rw [h₁,h₂]
  rw [hs,←ht]
  congr 1
  field_simp [hφL,hφδ]

def primePeriod (a c₁ c₂ lo hi : ℕ) [NeZero (c₁.lcm c₂)] : ℂ :=
  ∑ p ∈ maskedPrimes a c₁ lo hi,∑ q ∈ maskedPrimes a c₂ lo hi,pairPeriod a c₁ c₂ p q

theorem prime_period_eq {a c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂]
    [NeZero (c₁.lcm c₂)] (lo hi : ℕ) (ha : a.Coprime (c₁.lcm c₂)) :
    primePeriod a c₁ c₂ lo hi=
      (compatibilityMass (c₁.gcd c₂) a c₁ c₂ lo hi-
        ((maskedPrimes a c₁ lo hi).card:ℂ)*(maskedPrimes a c₂ lo hi).card/
          ((c₁.gcd c₂).totient:ℂ))/(c₁.lcm c₂:ℂ) := by
  have hpoint (p : ℕ) (hp : p ∈ maskedPrimes a c₁ lo hi)
      (q : ℕ) (hq : q ∈ maskedPrimes a c₂ lo hi) : pairPeriod a c₁ c₂ p q=
      ((if (p:ZMod (c₁.gcd c₂))=(q:ZMod (c₁.gcd c₂)) then (1:ℂ) else 0)-
        ((c₁.gcd c₂).totient:ℂ)⁻¹)/(c₁.lcm c₂:ℂ) := by
    have hp' : p.Coprime c₁ := (mem_filter.mp hp).2.2.coprime_dvd_right ⟨a,by ring⟩
    have hq' : q.Coprime c₂ := (mem_filter.mp hq).2.2.coprime_dvd_right ⟨a,by ring⟩
    simpa only [ZMod.natCast_eq_natCast_iff] using pair_period ha hp' hq'
  have he : primePeriod a c₁ c₂ lo hi=
      ∑ p ∈ maskedPrimes a c₁ lo hi,∑ q ∈ maskedPrimes a c₂ lo hi,
        ((if (p:ZMod (c₁.gcd c₂))=(q:ZMod (c₁.gcd c₂)) then (1:ℂ) else 0)-
          ((c₁.gcd c₂).totient:ℂ)⁻¹)/(c₁.lcm c₂:ℂ) := by
    unfold primePeriod
    exact sum_congr rfl (fun p hp => sum_congr rfl (fun q hq => hpoint p hp q hq))
  rw [he]
  simp only [compatibilityMass,←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem actual_prime_period_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N a c₁ c₂ lo hi : ℕ)
      [NeZero c₁] [NeZero c₂] [NeZero (c₁.lcm c₂)],
      1 ≤ a → 1 ≤ c₁ → 1 ≤ c₂ → a ≤ N → c₁ ≤ N → c₂ ≤ N →
      16 ≤ lo → c₁.gcd c₂ ≤ lo → lo ≤ hi → hi ≤ a+1 →
      a.Coprime (c₁.lcm c₂) →
      ‖primePeriod a c₁ c₂ lo hi‖ ≤
        K^2*(L N)^4*(hi:ℝ)/(c₁.lcm c₂:ℝ) := by
  obtain ⟨K,hK,hb⟩ := actual_compatibility_bound hGRH
  refine ⟨K,hK,?_⟩
  intro N a c₁ c₂ lo hi i₁ i₂ iL ha hc₁ hc₂ haN hc₁N hc₂N hlo hδ hlohi hhi hcop
  letI : NeZero (c₁.gcd c₂) := ⟨(Nat.gcd_pos_of_pos_left _ (NeZero.pos c₁)).ne'⟩
  rw [prime_period_eq lo hi hcop,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (hb N a c₁ c₂ lo hi (c₁.gcd c₂) ha hc₁ hc₂ haN hc₁N hc₂N hlo hδ hlohi hhi
      (Nat.gcd_dvd_left c₁ c₂) (Nat.gcd_dvd_right c₁ c₂)) (Nat.cast_nonneg _)

end
end B33HighPrimeFirstZero

end

section

namespace B33HighPrimeFirstPair

open Finset B33HighPrimeMoment B33HighPrimeSecondCauchy B33HighPrimeNonzeroAggregate
open B33HighPrimeActualRow B33NatPairPoisson B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem finite_pair_split {δ r₁ r₂ R : ℕ}
    (hδ : 0 < δ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hR : 0 < R)
    (hc : (δ*r₁).Coprime r₂) (a : ℕ)
    (ha : a.Coprime (δ*r₁)) (hb : a.Coprime (δ*r₂))
    (z : Row) (hn : 0 < z.1) (hnδ : z.1.Coprime δ) (hn'δ : z.2.Coprime δ)
    (hnn' : z.2.Coprime z.1) (k : Row → ℤ) (hk : (z.1:ℤ)-z.2=δ*k z)
    (hshared : (z.2:ZMod δ)=(z.1:ZMod δ))
    (M : ℝ) (hM : 0 < M) (H : ℕ) :
    (∑ m ∈ primeRange M,B33WindowDilation.window primeWindow M hM (m:ℝ)*
      (B33FinePairFactor.hit (δ*r₁) a m z.1*star (B33FinePairFactor.hit (δ*r₂) a m z.2)))=
      rowFrequency δ r₁ r₂ a a z.1 z.2 M hM 0+
        ((M/((δ:ℝ)*(R:ℝ)^2):ℝ):ℂ)*
          ((∑ u ∈ Icc 1 H,rawWeight (𝓕 primeWindow) M a δ R 1 z u r₁ r₂*
            atom a k 1 z u r₁ r₂)+
          (∑ u ∈ Icc 1 H,rawWeight (𝓕 primeWindow) M a δ R (-1) z u r₁ r₂*
            atom a k (-1) z u r₁ r₂))+
        ∑' h : ℤ,B33FirstPoissonTail.tailTerm primeWindow M hM ((δ*r₁*r₂:ℕ):ℝ) H
          (fun h => B33ActualRowPhase.rowPhase δ r₁ r₂ h (a:ℤ) (a:ℤ) z.1 z.2) h := by
  letI : NeZero δ := ⟨hδ.ne'⟩
  letI : NeZero r₂ := ⟨hr₂.ne'⟩
  letI : NeZero (δ*r₁) := ⟨(Nat.mul_pos hδ hr₁).ne'⟩
  letI : NeZero ((δ*r₁)*r₂) := ⟨(Nat.mul_pos (Nat.mul_pos hδ hr₁) hr₂).ne'⟩
  have hδr₂ : δ.Coprime r₂ := hc.coprime_dvd_left (dvd_mul_right δ r₁)
  have hI : Ioc (0:ℕ) H=Icc 1 H := by
    ext u
    simp only [mem_Ioc,mem_Icc]
    omega
  have hrow (s : ℤ) :
      (∑ u ∈ Icc 1 H,rowFrequency δ r₁ r₂ a a z.1 z.2 M hM (frequency s u))=
      ((M/((δ:ℝ)*(R:ℝ)^2):ℝ):ℂ)*
        ∑ u ∈ Icc 1 H,rawWeight (𝓕 primeWindow) M a δ R s z u r₁ r₂*
          atom a k s z u r₁ r₂ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    simpa only [rowFrequency,mul_assoc] using
      normalized_frequency hδ hr₁ hr₂ hR z hn hnδ hn'δ hnn' hδr₂ a k hk hshared s u
        primeWindow M hM
  have hsplit := B33NatPairPoisson.finite_nat_pair_split hc a a z.1 z.2 1
    ((ZMod.isUnit_iff_coprime _ _).mpr ha) ((ZMod.isUnit_iff_coprime _ _).mpr hb)
    (by simp) M hM H
  simp only [Int.cast_one,one_mul,hshared,ite_true] at hsplit
  simp only [hI] at hsplit
  have hp := hrow 1
  have hm := hrow (-1)
  simp only [frequency,one_mul] at hp
  simp only [frequency,neg_one_mul] at hm
  rw [hp,hm] at hsplit
  calc
    _ = _ := hsplit
    _ = _ := by ring

end
end B33HighPrimeFirstPair

end

section

namespace B33HighPrimeWeightedPair

open Finset B33HighPrimeMoment B33HighPrimeSecondCauchy B33HighPrimeFirstPair
open B33NatPairPoisson B33PositivePrimeWindow
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical SchwartzMap FourierTransform
noncomputable section

theorem atom_gcd_zero {r₁ r₂ : ℕ} (h : ¬r₁.Coprime r₂)
    (a : ℕ) (k : Row → ℤ) (s : ℤ) (z : Row) (u : ℕ) : atom a k s z u r₁ r₂=0 := by
  unfold atom
  split_ifs with hq
  · rfl
  · letI : NeZero (z.1*r₂) := ⟨hq⟩
    have hnot : ¬IsUnit ((z.2*r₁:ℕ):ZMod (z.1*r₂)) := by
      intro hu
      have hc := (ZMod.isUnit_iff_coprime _ _).mp hu
      exact h ((hc.coprime_dvd_left (dvd_mul_left r₁ z.2)).coprime_dvd_right
        (dvd_mul_left r₂ z.1))
    simp only [reciprocalPhase,if_neg hnot]

def physicalPair (δ r₁ r₂ a : ℕ) (z : Row) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ m ∈ primeRange M,B33WindowDilation.window primeWindow M hM (m:ℝ)*
    (B33FinePairFactor.hit (δ*r₁) a m z.1*star (B33FinePairFactor.hit (δ*r₂) a m z.2))

def splitPair (δ r₁ r₂ R a : ℕ) (z : Row) (k : Row → ℤ) (M : ℝ) (hM : 0 < M) (H : ℕ) : ℂ :=
  rowFrequency δ r₁ r₂ a a z.1 z.2 M hM 0+
    ((M/((δ:ℝ)*(R:ℝ)^2):ℝ):ℂ)*
      ((∑ u ∈ Icc 1 H,rawWeight (𝓕 primeWindow) M a δ R 1 z u r₁ r₂*atom a k 1 z u r₁ r₂)+
        (∑ u ∈ Icc 1 H,rawWeight (𝓕 primeWindow) M a δ R (-1) z u r₁ r₂*atom a k (-1) z u r₁ r₂))+
    ∑' h : ℤ,B33FirstPoissonTail.tailTerm primeWindow M hM ((δ*r₁*r₂:ℕ):ℝ) H
      (fun h => B33ActualRowPhase.rowPhase δ r₁ r₂ h (a:ℤ) (a:ℤ) z.1 z.2) h

theorem weighted_gate_split {δ r₁ r₂ R : ℕ}
    (hδ : 0 < δ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hR : 0 < R)
    (a : ℕ) (b₁ b₂ : ℂ) (hb₁ : b₁ ≠ 0 → a.Coprime (δ*r₁))
    (hb₂ : b₂ ≠ 0 → a.Coprime (δ*r₂) ∧ δ.Coprime r₂)
    (z : Row) (hn : 0 < z.1) (hnδ : z.1.Coprime δ) (hn'δ : z.2.Coprime δ)
    (hnn' : z.2.Coprime z.1) (k : Row → ℤ) (hk : (z.1:ℤ)-z.2=δ*k z)
    (hshared : (z.2:ZMod δ)=(z.1:ZMod δ)) (M : ℝ) (hM : 0 < M) (H : ℕ) :
    b₁*b₂*(if r₁.Coprime r₂ then physicalPair δ r₁ r₂ a z M hM else 0)=
      b₁*b₂*splitPair δ r₁ r₂ R a z k M hM H := by
  by_cases hb₁₀ : b₁=0
  · simp only [hb₁₀,zero_mul]
  by_cases hb₂₀ : b₂=0
  · simp only [hb₂₀,mul_zero,zero_mul]
  obtain ⟨ha₂,hδr₂⟩ := hb₂ hb₂₀
  by_cases hc : r₁.Coprime r₂
  · rw [if_pos hc]
    congr 1
    exact finite_pair_split hδ hr₁ hr₂ hR (hδr₂.mul_left hc) a (hb₁ hb₁₀) ha₂
      z hn hnδ hn'δ hnn' k hk hshared M hM H
  · rw [if_neg hc,mul_zero]
    have hfull : ¬(δ*r₁).Coprime r₂ := fun hh => hc (Nat.coprime_mul_iff_left.mp hh).2
    have hphase (h : ℤ) : B33ActualRowPhase.rowPhase δ r₁ r₂ h (a:ℤ) (a:ℤ) z.1 z.2=0 := by
      simp only [B33ActualRowPhase.rowPhase,dif_neg hfull]
    have hs : splitPair δ r₁ r₂ R a z k M hM H=0 := by
      unfold splitPair rowFrequency
      simp only [hphase,mul_zero,atom_gcd_zero hc,B33FirstPoissonTail.tailTerm,
        ite_self,sum_const_zero,tsum_zero,add_zero]
    rw [hs,mul_zero]

end
end B33HighPrimeWeightedPair

end

section

namespace B33HighPrimeHitExpansion

open Finset B33HighPrimeDispersion B33HighPrimeDiagonalPoint
open B33NatPairPoisson B33PositivePrimeWindow B33WindowDilation
open scoped Classical
noncomputable section

def off (I : Finset ℕ) : Finset (ℕ×ℕ) :=
  (I.product I).filter (fun z => z.1 ≠ z.2)

theorem sum_diagonal_off (I : Finset ℕ) (F : ℕ×ℕ → ℂ) :
    (∑ z ∈ I.product I,F z)=(∑ n ∈ I,F (n,n))+∑ z ∈ off I,F z := by
  have hdiag : (I.product I).filter (fun z => z.1=z.2)=I.image (fun n => (n,n)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzI,he⟩ := mem_filter.mp hz
      exact mem_image.mpr ⟨z.1,(mem_product.mp hzI).1,Prod.ext rfl he⟩
    · intro hz
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hn,hn⟩,rfl⟩
  have hs := sum_filter_add_sum_filter_not (I.product I) (fun z => z.1=z.2) F
  rw [hdiag,sum_image (fun _ _ _ _ h => congrArg Prod.fst h)] at hs
  exact hs.symm

def physicalPair (a c d p q : ℕ) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ m ∈ primeRange M,window primeWindow M hM (m:ℝ)*
    (hit (a:ℤ) c m p*star (hit (a:ℤ) d m q))

def quadratic (C I : Finset ℕ) (lam : ℕ → ℂ) (a : ℕ) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ m ∈ primeRange M,window primeWindow M hM (m:ℝ)*
    (hitRow C I lam (fun _ => 1) (a:ℤ) m*star (hitRow C I lam (fun _ => 1) (a:ℤ) m))

def diagonal (C I : Finset ℕ) (lam : ℕ → ℂ) (a : ℕ) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ m ∈ primeRange M,window primeWindow M hM (m:ℝ)*
    ∑ n ∈ I,lineHit C lam a m n*star (lineHit C lam a m n)

def offPair (I : Finset ℕ) (a c d : ℕ) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ z ∈ off I,physicalPair a c d z.1 z.2 M hM

theorem hitRow_by_prime (C I : Finset ℕ) (lam : ℕ → ℂ) (a m : ℕ) :
    hitRow C I lam (fun _ => 1) (a:ℤ) m=∑ n ∈ I,lineHit C lam a m n := by
  simp only [hitRow,one_mul,mul_sum,lineHit]
  exact sum_comm

theorem quadratic_split (C I : Finset ℕ) (lam : ℕ → ℂ) (a : ℕ) (M : ℝ) (hM : 0 < M) :
    quadratic C I lam a M hM=diagonal C I lam a M hM+
      ∑ c ∈ C,∑ d ∈ C,lam c*star (lam d)*offPair I a c d M hM := by
  have hp (m : ℕ) :
      hitRow C I lam (fun _ => 1) (a:ℤ) m*star (hitRow C I lam (fun _ => 1) (a:ℤ) m)=
      (∑ n ∈ I,lineHit C lam a m n*star (lineHit C lam a m n))+
        ∑ z ∈ off I,lineHit C lam a m z.1*star (lineHit C lam a m z.2) := by
    rw [hitRow_by_prime,star_sum]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact (sum_product I I (fun z : ℕ×ℕ =>
      lineHit C lam a m z.1*star (lineHit C lam a m z.2))).symm.trans (sum_diagonal_off I _)
  have hF (m : ℕ) (z : ℕ×ℕ) :
      lineHit C lam a m z.1*star (lineHit C lam a m z.2)=
        ∑ c ∈ C,∑ d ∈ C,lam c*star (lam d)*
          (hit (a:ℤ) c m z.1*star (hit (a:ℤ) d m z.2)) := by
    simp only [lineHit,star_sum,star_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro c hc
    apply sum_congr rfl
    intro d hd
    ring
  unfold quadratic
  simp_rw [hp,mul_add]
  rw [sum_add_distrib]
  apply congrArg₂ (fun x y : ℂ => x+y) rfl
  simp_rw [hF]
  simp only [mul_sum]
  have hswap (F : ℕ → ℕ×ℕ → ℕ → ℕ → ℂ) :
      (∑ m ∈ primeRange M,∑ z ∈ off I,∑ c ∈ C,∑ d ∈ C,F m z c d)=
        ∑ c ∈ C,∑ d ∈ C,∑ z ∈ off I,∑ m ∈ primeRange M,F m z c d := by
    calc
      _ = ∑ m ∈ primeRange M,∑ c ∈ C,∑ d ∈ C,∑ z ∈ off I,F m z c d := by
        apply sum_congr rfl
        intro m hm
        rw [sum_comm]
        apply sum_congr rfl
        intro c hc
        exact sum_comm
      _ = ∑ c ∈ C,∑ d ∈ C,∑ m ∈ primeRange M,∑ z ∈ off I,F m z c d := by
        rw [sum_comm]
        apply sum_congr rfl
        intro c hc
        exact sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro c hc
        apply sum_congr rfl
        intro d hd
        exact sum_comm
  rw [hswap]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro d hd
  unfold offPair physicalPair
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  ring

theorem physicalPair_eq (a δ r₁ r₂ : ℕ) (z : ℕ×ℕ) (M : ℝ) (hM : 0 < M) :
    physicalPair a (δ*r₁) (δ*r₂) z.1 z.2 M hM=
      B33HighPrimeWeightedPair.physicalPair δ r₁ r₂ a z M hM := by
  simp only [physicalPair,B33HighPrimeWeightedPair.physicalPair,B33HighPrimeFirstZero.hit_eq]

end
end B33HighPrimeHitExpansion

end

section

namespace B33HighPrimePrimePairRows

open Finset B33HighPrimeColoredRows B33HighPrimeMoment
open scoped Classical
noncomputable section

def pairs (I : Finset ℕ) (δ : ℕ) : Finset Row :=
  (I.product I).filter (fun z => z.1 ≠ z.2 ∧ z.1 ≡ z.2 [MOD δ])

theorem point_row {a Y δ : ℕ} (I : Finset ℕ) (hI : I ⊆ primes a Y)
    {z : Row} (hz : z ∈ pairs I δ) : z ∈ rows a Y δ {z.1} := by
  obtain ⟨hzI,hne,hmod⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hzI
  exact mem_rows.mpr ⟨hI h₁,mem_singleton_self _,hI h₂,
    (by simpa only [mem_singleton] using hne.symm),hmod⟩

theorem prime_coprime_small {a Y δ p : ℕ} (hδ : 0 < δ) (hδY : δ ≤ Y)
    (hp : p ∈ primes a Y) : p.Coprime δ := by
  obtain ⟨hInt,hp',hpa⟩ := mem_primes.mp hp
  apply hp'.coprime_iff_not_dvd.mpr
  intro hd
  exact (not_le_of_gt (mem_Ioc.mp hInt).1) ((Nat.le_of_dvd hδ hd).trans hδY)

theorem delta_small {a Y δ : ℕ} (I : Finset ℕ) (hI : I ⊆ primes a Y)
    {z : Row} (hz : z ∈ pairs I δ) : δ < Y := by
  obtain ⟨hzI,hne,hmod⟩ := mem_filter.mp hz
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hzI
  have h₁ := mem_Ioc.mp (mem_primes.mp (hI hz₁)).1
  have h₂ := mem_Ioc.mp (mem_primes.mp (hI hz₂)).1
  have hsmall : |(z.1:ℤ)-z.2| < (Y:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
  have hsmallN : ((z.1:ℤ)-z.2).natAbs < Y := by
    rw [←Int.natCast_natAbs] at hsmall
    exact_mod_cast hsmall
  have hpos : 0 < ((z.1:ℤ)-z.2).natAbs := Int.natAbs_pos.mpr (by
    intro he
    have hh : (z.1:ℤ)=(z.2:ℤ) := sub_eq_zero.mp he
    exact hne (by exact_mod_cast hh))
  have hd : (δ:ℤ) ∣ (z.1:ℤ)-z.2 := dvd_sub_comm.mp (Nat.modEq_iff_dvd.mp hmod)
  have hdN : δ ∣ ((z.1:ℤ)-z.2).natAbs := by
    rwa [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hd
  exact (Nat.le_of_dvd hpos hdN).trans_lt hsmallN

theorem pairs_empty {a Y δ : ℕ} (I : Finset ℕ) (hI : I ⊆ primes a Y) (hYδ : Y ≤ δ) :
    pairs I δ=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact (not_lt_of_ge hYδ) (delta_small I hI hz)

theorem metadata {a Y δ : ℕ} (hδ : 0 < δ) (I : Finset ℕ) (hI : I ⊆ primes a Y)
    (z : Row) (hz : z ∈ pairs I δ) :
    0 < z.1 ∧ z.1.Coprime δ ∧ z.2.Coprime δ ∧ z.2.Coprime z.1 ∧
      (z.2:ZMod δ)=(z.1:ZMod δ) ∧ (z.1:ℤ)-z.2=δ*quotient δ z := by
  have hr := point_row I hI hz
  obtain ⟨hzI,hne,hmod⟩ := mem_filter.mp hz
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hzI
  refine ⟨row_positive hr,prime_coprime_small hδ (delta_small I hI hz).le (hI hz₁),
    prime_coprime_small hδ (delta_small I hI hz).le (hI hz₂),red_blue_coprime hr hr,?_,
      (quotient_equation hr).symm⟩
  simpa only [ZMod.natCast_eq_natCast_iff] using hmod.symm

end
end B33HighPrimePrimePairRows

end

section

namespace B33HighPrimePairCompatibility

open Finset B33HighPrimeHitExpansion B33HighPrimeDispersion
open scoped Classical
noncomputable section

theorem hit_product_zero {a c d δ m p q : ℕ} (hδc : δ ∣ c) (hδd : δ ∣ d)
    (ha : a.Coprime c) (hnot : ¬p ≡ q [MOD δ]) :
    hit (a:ℤ) c m p*star (hit (a:ℤ) d m q)=0 := by
  rw [B33HighPrimeFirstZero.hit_eq,B33HighPrimeFirstZero.hit_eq]
  unfold B33FinePairFactor.hit
  by_cases hc : m*p ≡ a [MOD c]
  · by_cases hd : m*q ≡ a [MOD d]
    · have h₁ := Nat.ModEq.of_dvd hδc hc
      have h₂ := Nat.ModEq.of_dvd hδd hd
      have hmp : (m*p).Coprime δ := h₁.gcd_eq.trans (ha.coprime_dvd_right hδc)
      have hm : δ.Coprime m := (Nat.coprime_mul_iff_left.mp hmp).1.symm
      exact (hnot (Nat.ModEq.cancel_left_of_coprime hm (h₁.trans h₂.symm))).elim
    · simp only [if_neg hd,star_zero,mul_zero]
  · simp only [if_neg hc,zero_mul]

theorem physicalPair_zero {a c d δ p q : ℕ} (hδc : δ ∣ c) (hδd : δ ∣ d)
    (ha : a.Coprime c) (hnot : ¬p ≡ q [MOD δ]) (M : ℝ) (hM : 0 < M) :
    physicalPair a c d p q M hM=0 := by
  unfold physicalPair
  simp only [hit_product_zero hδc hδd ha hnot,mul_zero,sum_const_zero]

theorem weighted_pair_project {a c d δ : ℕ} (hδc : δ ∣ c) (hδd : δ ∣ d)
    (b₁ b₂ : ℂ) (hb : b₁ ≠ 0 → a.Coprime c) (I : Finset ℕ) (M : ℝ) (hM : 0 < M) :
    b₁*b₂*offPair I a c d M hM=
      ∑ z ∈ B33HighPrimePrimePairRows.pairs I δ,b₁*b₂*physicalPair a c d z.1 z.2 M hM := by
  rw [offPair,mul_sum]
  symm
  apply sum_subset
  · intro z hz
    obtain ⟨hzI,hne,hmod⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzI,hne⟩
  · intro z hz hnot
    have hnmod : ¬z.1 ≡ z.2 [MOD δ] := by
      intro hh
      exact hnot (mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2,hh⟩)
    by_cases hb₀ : b₁=0
    · simp only [hb₀,zero_mul]
    · rw [physicalPair_zero hδc hδd (hb hb₀) hnmod M hM,mul_zero]

end
end B33HighPrimePairCompatibility

end

section

namespace B33HighPrimeLayerSource

open Finset B33HighPrimeWeightedPair B33HighPrimeColorSource B33HighPrimeSecondCauchy
open B33HighPrimeMoment B33NatPairPoisson B33PositivePrimeWindow
open scoped Classical SchwartzMap FourierTransform
noncomputable section

def physicalLayer (J : Finset Row) (δ A P a : ℕ) (V : Finset ℕ)
    (lam₁ lam₂ : ℕ → ℂ) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ j ∈ range P,∑ r ∈ V,∑ z ∈ J,lam₁ (A+j)*lam₂ r*
    (if (A+j).Coprime r then physicalPair δ (A+j) r a z M hM else 0)

def zeroLayer (J : Finset Row) (δ A P a : ℕ) (V : Finset ℕ)
    (lam₁ lam₂ : ℕ → ℂ) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ j ∈ range P,∑ r ∈ V,∑ z ∈ J,lam₁ (A+j)*lam₂ r*
    rowFrequency δ (A+j) r a a z.1 z.2 M hM 0

def tailLayer (J : Finset Row) (δ A P a H : ℕ) (V : Finset ℕ)
    (lam₁ lam₂ : ℕ → ℂ) (M : ℝ) (hM : 0 < M) : ℂ :=
  ∑ j ∈ range P,∑ r ∈ V,∑ z ∈ J,lam₁ (A+j)*lam₂ r*
    ∑' h : ℤ,B33FirstPoissonTail.tailTerm primeWindow M hM ((δ*(A+j)*r:ℕ):ℝ) H
      (fun h => B33ActualRowPhase.rowPhase δ (A+j) r h (a:ℤ) (a:ℤ) z.1 z.2) h

theorem layer_split (J : Finset Row) (δ R A P a H : ℕ) (V : Finset ℕ)
    (lam₁ lam₂ : ℕ → ℂ) (M : ℝ) (hM : 0 < M)
    (hδ : 0 < δ) (hR : 0 < R) (hA : 0 < A) (hV : ∀ r ∈ V,0 < r)
    (hl₁ : ∀ j ∈ range P,lam₁ (A+j) ≠ 0 → a.Coprime (δ*(A+j)))
    (hl₂ : ∀ r ∈ V,lam₂ r ≠ 0 → a.Coprime (δ*r) ∧ δ.Coprime r)
    (k : Row → ℤ)
    (hJ : ∀ z ∈ J,0 < z.1 ∧ z.1.Coprime δ ∧ z.2.Coprime δ ∧ z.2.Coprime z.1 ∧
      (z.2:ZMod δ)=(z.1:ZMod δ) ∧ (z.1:ℤ)-z.2=δ*k z) :
    physicalLayer J δ A P a V lam₁ lam₂ M hM=
      zeroLayer J δ A P a V lam₁ lam₂ M hM+
        ((M/((δ:ℝ)*(R:ℝ)^2):ℝ):ℂ)*
          (rawSource J H a δ R A P V M (𝓕 primeWindow) k 1 lam₁ lam₂+
            rawSource J H a δ R A P V M (𝓕 primeWindow) k (-1) lam₁ lam₂)+
        tailLayer J δ A P a H V lam₁ lam₂ M hM := by
  have he : physicalLayer J δ A P a V lam₁ lam₂ M hM=
      ∑ j ∈ range P,∑ r ∈ V,∑ z ∈ J,
        lam₁ (A+j)*lam₂ r*splitPair δ (A+j) r R a z k M hM H := by
    unfold physicalLayer
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro z hz
    obtain ⟨hn,hnδ,hn'δ,hnn',hshared,hk⟩ := hJ z hz
    exact weighted_gate_split hδ (by omega) (hV r hr) hR a (lam₁ (A+j)) (lam₂ r)
      (hl₁ j hj) (hl₂ r hr) z hn hnδ hn'δ hnn' k hk hshared M hM H
  have hf (s : ℤ) :
      (∑ j ∈ range P,∑ r ∈ V,∑ z ∈ J,lam₁ (A+j)*lam₂ r*
        (((M/((δ:ℝ)*(R:ℝ)^2):ℝ):ℂ)*
          (∑ u ∈ Icc 1 H,rawWeight (𝓕 primeWindow) M a δ R s z u (A+j) r*
            atom a k s z u (A+j) r)))=
      ((M/((δ:ℝ)*(R:ℝ)^2):ℝ):ℂ)*rawSource J H a δ R A P V M (𝓕 primeWindow) k s lam₁ lam₂ := by
    simp only [rawSource,baseRow,mul_sum]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro u hu
    ring
  rw [he]
  unfold zeroLayer tailLayer
  simp only [splitPair,mul_add,sum_add_distrib]
  rw [hf 1,hf (-1)]

end
end B33HighPrimeLayerSource

end
