import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBilin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DICProfile00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIFamily00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Index
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear

open scoped Classical

set_option maxHeartbeats 2600000 in
def typeISecondCompactPNats (C : ℝ) : Finset ℕ+ :=
  (Icc (1 : ℕ) ⌈5 * C⌉₊).subtype (0 < ·)

set_option maxHeartbeats 2600000 in
def typeISecondWindowPNats (V : ℝ) : Finset ℕ+ :=
  (frequencyWindow V).subtype (0 < ·)

set_option maxHeartbeats 2600000 in
theorem typeISecond_compact_reindex (u v : ℕ+) (C : ℝ)
    (G : MixedModulus (u : ℕ) (v : ℕ) → ℂ) :
    (∑ c ∈ typeISecondCompactPNats C,
      if h : (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
        G (typeISecondMixedModulus u v c h) else 0) =
      ∑ c ∈ typeISecondCCompactModuli (u : ℕ) (v : ℕ) C, G c := by
  let S := typeISecondCompactPNats C
  let T := S.filter (fun c => (u : ℕ).Coprime (DIPoisson.cellModulus v c))
  let F (c : ℕ+) : ℂ := if h : (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
    G (typeISecondMixedModulus u v c h) else 0
  change (∑ c ∈ S, F c) = _
  calc
    _ = ∑ c ∈ T, F c := by
      symm
      apply sum_subset (filter_subset _ _)
      intro c hc hct
      have hn : ¬(u : ℕ).Coprime (DIPoisson.cellModulus v c) := by
        intro h
        exact hct (mem_filter.mpr ⟨hc, h⟩)
      simp only [F, dif_neg hn]
    _ = _ := by
      apply sum_bij (fun c hc => typeISecondMixedModulus u v c (mem_filter.mp hc).2)
      · intro c hc
        have hc' : (c : ℕ) ∈ Icc 1 ⌈5 * C⌉₊ := mem_subtype.mp (mem_filter.mp hc).1
        exact (mem_typeISecondCCompactModuli _).mpr (mem_Icc.mp hc')
      · intro c hc d hd hcd
        exact Subtype.ext (congrArg (fun q : MixedModulus (u : ℕ) (v : ℕ) => q.val) hcd)
      · intro q hq
        have hq' := (mem_typeISecondCCompactModuli q).mp hq
        let c : ℕ+ := ⟨q.val, hq'.1⟩
        have hc : c ∈ S := mem_subtype.mpr (mem_Icc.mpr hq')
        have hcop : (u : ℕ).Coprime (DIPoisson.cellModulus v c) := by
          change (u : ℕ).Coprime ((v : ℕ) * q.val)
          have h := Int.isCoprime_iff_nat_coprime.mp q.property.2
          simpa only [Int.natAbs_natCast] using h
        refine ⟨c, mem_filter.mpr ⟨hc, hcop⟩, ?_⟩
        exact Subtype.ext rfl
      · intro c hc
        simp only [F, dif_pos (mem_filter.mp hc).2]

set_option maxHeartbeats 2600000 in
theorem typeISecond_fixed_pair_sum {U V : ℝ} (u : ℕ)
    (hu : u ∈ frequencyWindow U) (G : ℕ → ℂ) :
    (∑ q : coprimeDyadicPairs U V, if q.val.val.1 = u then G q.val.val.2 else 0) =
      ∑ v ∈ frequencyWindow V, if u.Coprime v then G v else 0 := by
  let S := (univ : Finset (coprimeDyadicPairs U V)).filter (fun q => q.val.val.1 = u)
  let T := (frequencyWindow V).filter (fun v => u.Coprime v)
  calc
    _ = ∑ q ∈ S, G q.val.val.2 := by simp only [S, sum_filter]
    _ = ∑ v ∈ T, G v := by
      apply sum_bij (fun q _ => q.val.val.2)
      · intro q hq
        have he := (mem_filter.mp hq).2
        have hv := (mem_product.mp q.val.property).2
        have hcop := coprimePair_coprime q
        rw [he] at hcop
        exact mem_filter.mpr ⟨hv, hcop⟩
      · intro q hq p hp he
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm) he
      · intro v hv
        have hv' := mem_filter.mp hv
        let q₀ : dyadicPairWindow U V := ⟨(u, v), mem_product.mpr ⟨hu, hv'.1⟩⟩
        let q : coprimeDyadicPairs U V := ⟨q₀, (mem_coprimeDyadicPairs q₀).mpr hv'.2⟩
        exact ⟨q, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      · intro q hq
        rfl
    _ = _ := by simp only [T, sum_filter]

set_option maxHeartbeats 2600000 in
theorem typeISecond_mixed_signs {u v : ℕ} (c : MixedModulus u v)
    (negativeH negativeW : Bool) (h w : ℕ) :
    mixedKloostermanSum c (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h) =
      mixedKloostermanSum c (w : ℤ) (typeIFirstSignedFrequency (Bool.xor negativeH negativeW) h) := by
  cases negativeH <;> cases negativeW <;>
    simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ite_false, ite_true,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  · simpa only [neg_neg] using KuznetsovRadial.mixedKloostermanSum_neg_neg c (w : ℤ) (-(h : ℤ))
  · exact KuznetsovRadial.mixedKloostermanSum_neg_neg c (w : ℤ) (h : ℤ)

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Source
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear

open scoped Classical SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def typeISecondFixedCoefficient {U V : ℝ} (u : ℕ) (negativeW : Bool)
    (B : ℕ → ℤ → ℂ) (q : coprimeDyadicPairs U V) (w : ℕ) : ℂ :=
  if q.val.val.1 = u then B q.val.val.2 (typeIFirstSignedFrequency negativeW w) else 0

set_option maxHeartbeats 2600000 in
def typeISecondCFixedCell {u v : ℕ} (D C : ℝ) (negativeH opposite : Bool)
    (h w : ℕ) (b : ℂ) (c : MixedModulus u v) : ℂ :=
  (b * ((D / ((v : ℝ) * c.val) : ℝ) : ℂ) *
    mixedKloostermanSum c (w : ℤ) (typeIFirstSignedFrequency opposite h)) *
      typeISecondCPrimitiveKernel D C ((unitRegularSign negativeH : ℤ) : ℝ) h c

set_option maxHeartbeats 2600000 in
def typeISecondCPairSource (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) : ℂ :=
  ∑ h : frequencyWindow P, ∑ w : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli u v C,
      typeISecondCFixedCell D C negativeH opposite h w (B w) c

set_option maxHeartbeats 2600000 in
def typeISecondCFullSwitch {U V : ℝ} (D C P Q : ℝ) (negativeH opposite : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  if opposite then typeISecondCOppositeFullSource D C P Q negativeH B
  else typeISecondCSameSignFullSource D C P Q negativeH B

set_option maxHeartbeats 2600000 in
theorem typeISecondCPairSource_ite (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) (p : Prop) [Decidable p] :
    typeISecondCPairSource D C P Q negativeH opposite u v (fun w => if p then B w else 0) =
      if p then typeISecondCPairSource D C P Q negativeH opposite u v B else 0 := by
  by_cases hp : p <;>
    simp only [hp, ite_true, ite_false, typeISecondCPairSource, typeISecondCFixedCell,
      zero_mul, sum_const_zero]

set_option maxHeartbeats 2600000 in
theorem typeISecondCFullSwitch_eq_pairs {U V : ℝ} (D C P Q : ℝ) (negativeH opposite : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCFullSwitch D C P Q negativeH opposite B =
      ∑ q : coprimeDyadicPairs U V,
        typeISecondCPairSource D C P Q negativeH opposite q.val.val.1 q.val.val.2 (B q) := by
  cases opposite <;> rfl

set_option maxHeartbeats 2600000 in
theorem typeISecondCFullSwitch_fixed {U V : ℝ} (D C P Q : ℝ)
    (negativeH negativeW : Bool) (u : ℕ) (hu : u ∈ frequencyWindow U) (B : ℕ → ℤ → ℂ) :
    typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
      (typeISecondFixedCoefficient (U := U) (V := V) u negativeW B) =
      ∑ v ∈ frequencyWindow V, if u.Coprime v then
        typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u v
          (fun w => B v (typeIFirstSignedFrequency negativeW w)) else 0 := by
  rw [typeISecondCFullSwitch_eq_pairs]
  calc
    _ = ∑ q : coprimeDyadicPairs U V, if q.val.val.1 = u then
        typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u q.val.val.2
          (fun w => B q.val.val.2 (typeIFirstSignedFrequency negativeW w)) else 0 := by
      apply sum_congr rfl
      intro q hq
      change typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW)
        q.val.val.1 q.val.val.2
        (fun w => if q.val.val.1 = u then B q.val.val.2 (typeIFirstSignedFrequency negativeW w) else 0) = _
      rw [typeISecondCPairSource_ite]
      by_cases he : q.val.val.1 = u
      · simp only [ite_eq_left he]
        exact congrArg (fun a : ℕ =>
          typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) a q.val.val.2
            (fun w => B q.val.val.2 (typeIFirstSignedFrequency negativeW w))) he
      · simp only [ite_eq_right he]
    _ = _ := typeISecond_fixed_pair_sum (U := U) (V := V) u hu
      (fun v => typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u v
        (fun w => B v (typeIFirstSignedFrequency negativeW w)))

set_option maxHeartbeats 2600000 in
theorem typeISecondCPairSource_finite (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) :
    typeISecondCPairSource D C P Q negativeH opposite u v B =
      ∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
        ∑ c ∈ typeISecondCCompactModuli u v C,
          typeISecondCFixedCell D C negativeH opposite h w (B w) c := by
  unfold typeISecondCPairSource
  apply typeISecond_sum_subtype_eq
  intro h
  apply typeISecond_sum_subtype_eq
  intro w
  rfl

set_option maxHeartbeats 2600000 in
theorem typeISecondCCompactModuli_empty_of_not_coprime (u v : ℕ) (C : ℝ) (huv : ¬u.Coprime v) :
    typeISecondCCompactModuli u v C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hcop := Int.isCoprime_iff_nat_coprime.mp c.property.2
  have hcop' : u.Coprime (v * c.val) := by simpa only [Int.natAbs_natCast] using hcop
  exact huv (hcop'.of_dvd_right (dvd_mul_right v c.val))

set_option maxHeartbeats 2600000 in
theorem typeISecondCPairSource_zero_of_not_coprime (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) (huv : ¬u.Coprime v) :
    typeISecondCPairSource D C P Q negativeH opposite u v B = 0 := by
  simp only [typeISecondCPairSource,
    typeISecondCCompactModuli_empty_of_not_coprime u v C huv, sum_empty, sum_const_zero]

set_option maxHeartbeats 2600000 in
theorem typeISecond_signed_cast (negative : Bool) (h : ℕ) :
    ((typeIFirstSignedFrequency negative h : ℤ) : ℝ) =
      ((unitRegularSign negative : ℤ) : ℝ) * (h : ℝ) := by
  cases negative <;> simp [typeIFirstSignedFrequency, unitRegularSign]

set_option maxHeartbeats 2600000 in
theorem typeISecond_fixed_cell (D C : ℝ) (u v c : ℕ+) (negativeH negativeW : Bool)
    (h w : ℕ) (b : ℂ) :
    b * typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C u v c
      (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h) =
      if hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
        typeISecondCFixedCell D C negativeH (Bool.xor negativeH negativeW) h w b
          (typeISecondMixedModulus u v c hu) else 0 := by
  unfold typeISecondMixedFrequency
  split_ifs with hu
  · rw [typeISecond_mixed_signs]
    unfold typeISecondCFixedCell typeISecondCPrimitiveKernel
    simp only [DIPoisson.cellModulus, PNat.mul_coe, Nat.cast_mul, Complex.real_smul,
      typeISecondMixedModulus, typeISecond_signed_cast]
    rw [show D / ((v : ℝ) * (c : ℝ)) *
        (((unitRegularSign negativeH : ℤ) : ℝ) * (h : ℝ)) =
        ((unitRegularSign negativeH : ℤ) : ℝ) * D * (h : ℝ) /
          ((v : ℝ) * (c : ℝ)) by ring]
    ring
  · simp only [mul_zero]

set_option maxHeartbeats 2600000 in
theorem typeISecond_fixed_c_sum (D C : ℝ) (u v : ℕ+) (negativeH negativeW : Bool)
    (h w : ℕ) (b : ℂ) :
    b * (∑ c ∈ typeISecondCompactPNats C,
      typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C u v c
        (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h)) =
      ∑ c ∈ typeISecondCCompactModuli (u : ℕ) (v : ℕ) C,
        typeISecondCFixedCell D C negativeH (Bool.xor negativeH negativeW) h w b c := by
  rw [mul_sum]
  simp_rw [typeISecond_fixed_cell]
  exact typeISecond_compact_reindex u v C _

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Finite
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear

open scoped Classical

set_option maxHeartbeats 2600000 in
theorem typeISecond_window_pnats_sum (V : ℝ) (G : ℕ → ℂ) :
    (∑ v ∈ typeISecondWindowPNats V, G (v : ℕ)) =
      ∑ v ∈ frequencyWindow V, G v := by
  apply sum_bij (fun (v : ℕ+) _ => (v : ℕ))
  · intro v hv
    exact mem_subtype.mp hv
  · intro v hv w hw he
    exact Subtype.ext he
  · intro v hv
    exact ⟨⟨v, frequencyWindow_pos hv⟩, mem_subtype.mpr hv, rfl⟩
  · intro v hv
    rfl

set_option maxHeartbeats 2600000 in
theorem typeISecond_fixed_pair_source (D C P Q : ℝ) (u v : ℕ+)
    (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) :
    (∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
      B v (typeIFirstSignedFrequency negativeW w) *
        ∑ c ∈ typeISecondCompactPNats C,
          typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
            (DICutoff.schwartzPhi DICutoff.order) D C u v c
            (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h)) =
      typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u v
        (fun w => B v (typeIFirstSignedFrequency negativeW w)) := by
  rw [typeISecondCPairSource_finite]
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro w hw
  exact typeISecond_fixed_c_sum D C u v negativeH negativeW h w _

set_option maxHeartbeats 2600000 in
def typeISecondFixedSignedBlock (D C P Q V : ℝ) (u : ℕ+)
    (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) : ℂ :=
  ∑ v ∈ typeISecondWindowPNats V, ∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
    B v (typeIFirstSignedFrequency negativeW w) *
      ∑ c ∈ typeISecondCompactPNats C,
        typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C u v c
          (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h)

set_option maxHeartbeats 2600000 in
theorem typeISecond_fixed_signed_dictionary {U V : ℝ} (D C P Q : ℝ) (u : ℕ+)
    (hu : (u : ℕ) ∈ frequencyWindow U) (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) :
    typeISecondFixedSignedBlock D C P Q V u negativeH negativeW B =
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (typeISecondFixedCoefficient (U := U) (V := V) u negativeW B) := by
  unfold typeISecondFixedSignedBlock
  simp_rw [typeISecond_fixed_pair_source]
  apply (typeISecond_window_pnats_sum V (fun v : ℕ =>
    typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u v
      (fun w => B v (typeIFirstSignedFrequency negativeW w)))).trans
  rw [typeISecondCFullSwitch_fixed (U := U) (V := V) D C P Q negativeH negativeW u hu B]
  apply sum_congr rfl
  intro v hv
  by_cases huv : (u : ℕ).Coprime v
  · rw [if_pos huv]
  · rw [if_neg huv, typeISecondCPairSource_zero_of_not_coprime D C P Q _ _ _ _ _ huv]

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeJointDictionary
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear

open scoped Classical

set_option maxHeartbeats 2600000 in
def sharedShortJointSignedCoefficient {U V : ℝ} (negativeW : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) (q : coprimeDyadicPairs U V) (w : ℕ) : ℂ :=
  B q.val.val.1 q.val.val.2 (typeIFirstSignedFrequency negativeW w)

set_option maxHeartbeats 2600000 in
def sharedShortJointSignedBlock (D C P Q U V : ℝ) (negativeH negativeW : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) : ℂ :=
  ∑ u ∈ typeISecondWindowPNats U,
    typeISecondFixedSignedBlock D C P Q V u negativeH negativeW (B u)

set_option maxHeartbeats 2600000 in
theorem sharedShort_joint_signed_dictionary {U V : ℝ} (D C P Q : ℝ)
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortJointSignedBlock D C P Q U V negativeH negativeW B =
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) := by
  unfold sharedShortJointSignedBlock
  have he : (∑ u ∈ typeISecondWindowPNats U,
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (typeISecondFixedCoefficient (U := U) (V := V) u negativeW (B u))) =
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) := by
    simp_rw [typeISecondCFullSwitch_eq_pairs]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    have hmem : q.val.val.1 ∈ frequencyWindow U := (mem_product.mp q.val.property).1
    have hu : (∑ u ∈ typeISecondWindowPNats U,
        typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
          (typeISecondFixedCoefficient (U := U) (V := V) u negativeW (B u) q)) =
        ∑ u ∈ typeISecondWindowPNats U,
          if q.val.val.1 = (u : ℕ) then
            typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
              (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B q) else 0 := by
      apply sum_congr rfl
      intro u hu
      change typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
        (fun w ↦ if q.val.val.1 = (u : ℕ) then B u q.val.val.2 (typeIFirstSignedFrequency negativeW w) else 0) = _
      rw [typeISecondCPairSource_ite]
      by_cases h : q.val.val.1 = (u : ℕ)
      · simp only [ite_eq_left h]
        apply congrArg (typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2)
        funext w
        change B u q.val.val.2 (typeIFirstSignedFrequency negativeW w) =
          B q.val.val.1 q.val.val.2 (typeIFirstSignedFrequency negativeW w)
        rw [h]
      · simp only [ite_eq_right h]
    rw [hu]
    let z := typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
      (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B q)
    change (∑ u ∈ typeISecondWindowPNats U, if q.val.val.1 = (u : ℕ) then z else 0) = z
    rw [typeISecond_window_pnats_sum U (fun x ↦ if q.val.val.1 = x then z else 0)]
    simp only [sum_ite_eq, hmem, ite_true]
  apply Eq.trans _ he
  apply sum_congr rfl
  intro u hu
  exact typeISecond_fixed_signed_dictionary D C P Q u (mem_subtype.mp hu) negativeH negativeW (B u)

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedCoefficient
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear

open scoped Classical

set_option maxHeartbeats 2600000 in
theorem sharedShortSignedFrequency_injective (negative : Bool) : Function.Injective (typeIFirstSignedFrequency negative) := by
  intro m n h
  cases negative <;> simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ite_false, ite_true] at h <;> omega

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SignedWindow
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin

open scoped Classical

set_option maxHeartbeats 2600000 in
def sharedShortSignedWindow (negative : Bool) (Q : ℝ) : Finset ℤ :=
  (frequencyWindow Q).image (typeIFirstSignedFrequency negative)

set_option maxHeartbeats 2600000 in
theorem sharedShortSignedWindow_sum {E : Type*} [AddCommMonoid E]
    (negative : Bool) (Q : ℝ) (F : ℤ → E) :
    (∑ w ∈ sharedShortSignedWindow negative Q, F w) =
      ∑ n ∈ frequencyWindow Q, F (typeIFirstSignedFrequency negative n) := by
  unfold sharedShortSignedWindow
  exact sum_image (fun _ _ _ _ h ↦ sharedShortSignedFrequency_injective negative h)

set_option maxHeartbeats 2600000 in
theorem sharedShortSignedWindow_ne_zero (negative : Bool) (Q : ℝ) (w : ℤ)
    (hw : w ∈ sharedShortSignedWindow negative Q) : w ≠ 0 := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hw
  have hn0 := (frequencyWindow_pos hn).ne'
  cases negative <;> simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ite_false, ite_true,
    neg_ne_zero, ne_eq, Int.natCast_eq_zero, hn0, not_false_eq_true]

set_option maxHeartbeats 2600000 in
theorem sharedShortSignedWindow_bounds (negative : Bool) {Q : ℝ} (hQ : 0 ≤ Q) (w : ℤ)
    (hw : w ∈ sharedShortSignedWindow negative Q) : Q ≤ (w.natAbs : ℝ) ∧ (w.natAbs : ℝ) ≤ 2 * Q := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hw
  have he := frequencyWindow_bounds hQ hn
  cases negative <;> simpa only [typeIFirstSignedFrequency, Bool.false_eq_true, ite_false, ite_true,
    Int.natAbs_neg, Int.natAbs_natCast] using he

set_option maxHeartbeats 2600000 in
theorem sharedShortSignedWindow_card (negative : Bool) {Q : ℝ} (hQ : 0 ≤ Q) :
    ((sharedShortSignedWindow negative Q).card : ℝ) ≤ 2 * Q :=
  (Nat.cast_le.mpr card_image_le).trans (frequencyWindow_card hQ)

end

end Erdos287.PairPrimeMoment
end

-- Adapted from Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SignedPhysicalFrequency
section
namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin

open scoped Classical SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem sharedShort_joint_signed_frequency_dictionary (D C P Q U V : ℝ)
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    (∑ h ∈ frequencyWindow P,
      DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w ↦ B u v w) (typeIFirstSignedFrequency negativeH h)) =
      sharedShortJointSignedBlock D C P Q U V negativeH negativeW B := by
  unfold sharedShortJointSignedBlock typeISecondFixedSignedBlock
  simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product, typeISecondMixedFrequency_eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro h hh
  exact sharedShortSignedWindow_sum negativeW Q _

set_option maxHeartbeats 2600000 in
theorem sharedShort_joint_signed_rounded_frequency (D C Q U V : ℝ) (negativeW : Bool) (Jh : ℕ)
    (B : ℕ → ℕ → ℤ → ℂ) :
    (∑ h ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jh)).erase 0,
      DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h) =
      ∑ negativeH : Bool, ∑ jh ∈ range (Jh + 1),
        sharedShortJointSignedBlock D C (secondHWindowScale jh) Q U V negativeH negativeW B := by
  rw [secondHRounded_signed_sum]
  apply sum_congr rfl
  intro negativeH hnegativeH
  apply sum_congr rfl
  intro jh hjh
  exact sharedShort_joint_signed_frequency_dictionary D C _ Q U V negativeH negativeW B

set_option maxHeartbeats 2600000 in
theorem sharedShortPhysicalBlock_signed_rounded_decomposition (D C Q U V : ℝ) (negativeW : Bool) (Jh : ℕ)
    (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) =
    DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) 0 +
    (∑ negativeH : Bool, ∑ jh ∈ range (Jh + 1),
      sharedShortJointSignedBlock D C (secondHWindowScale jh) Q U V negativeH negativeW B) +
    (sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) -
      ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
          (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h) := by
  let Fh (h : ℤ) := DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h
  have hzero : (0 : ℤ) ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh) := by simp [DIPoisson.finiteFrequencies]
  have he : (∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh), Fh h) =
      Fh 0 + ∑ h ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jh)).erase 0, Fh h :=
    (sum_erase_add _ Fh hzero).symm.trans (add_comm _ _)
  change _ = Fh 0 + _ + (_ - ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh), Fh h)
  rw [he, sharedShort_joint_signed_rounded_frequency]
  ring

end

end Erdos287.PairPrimeMoment
end
