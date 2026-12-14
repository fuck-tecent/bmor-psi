import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 3 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/MaassPoincare/KloostermanPhase.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open CuspMultiplicity
open scoped MatrixGroups

noncomputable section

def kloostermanSum (q : ℕ) [NeZero q] (m n : ℤ) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q) +
    (n : ZMod q) * (↑u⁻¹ : ZMod q))

lemma phase_fraction_mul_eq_stdAddChar (q : ℕ) [NeZero q] (n m a d : ℤ) :
    phase n ((a : ℝ) / q) * phase m ((d : ℝ) / q) =
      ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q) + (m : ZMod q) * (d : ZMod q)) := by
  have he : (n : ZMod q) * (a : ZMod q) + (m : ZMod q) * (d : ZMod q) = ((n * a + m * d : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [he, ZMod.stdAddChar_coe]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def rowOfUnit {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (u : (ZMod q)ˣ) : PrimitiveRow N :=
  ⟨((q : ℤ), (((u : ZMod q).val : ℕ) : ℤ)), by
    refine ⟨?_, Or.inl (by change 0 < (q : ℤ); exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)), ?_⟩
    · apply (ZMod.coe_int_isUnit_iff_isCoprime _ q).1
      simp
    · change (N : ℤ) ∣ (q : ℤ)
      exact_mod_cast hN⟩

@[simp] lemma rowOfUnit_first {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (u : (ZMod q)ˣ) :
    (rowOfUnit q hN u).val.1 = (q : ℤ) := rfl

@[simp] lemma rowOfUnit_second {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (u : (ZMod q)ˣ) :
    (rowOfUnit q hN u).val.2 = (((u : ZMod q).val : ℕ) : ℤ) := rfl

lemma rowOfUnit_topLeft_inv {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (u : (ZMod q)ˣ) :
    ((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ZMod q) = (↑u⁻¹ : ZMod q) := by
  let g := (matrixOfRow (rowOfUnit q hN u)).val
  have hrow := matrixOfRow_bottomRow (rowOfUnit q hN u)
  have hc : g 1 0 = (q : ℤ) := congrArg Prod.fst hrow
  have hd : g 1 1 = (((u : ZMod q).val : ℕ) : ℤ) := congrArg Prod.snd hrow
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hdetmod := congrArg (fun z : ℤ => (z : ZMod q)) hdet
  push_cast at hdetmod
  rw [hc, hd] at hdetmod
  simp only [Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero, ZMod.natCast_zmod_val] at hdetmod
  have hu : (u : ZMod q) * (↑u⁻¹ : ZMod q) = 1 := by exact_mod_cast u.val_inv
  change (g 0 0 : ZMod q) = _
  calc
    (g 0 0 : ZMod q) = (g 0 0 : ZMod q) * ((u : ZMod q) * (↑u⁻¹ : ZMod q)) := by rw [hu, mul_one]
    _ = ((g 0 0 : ZMod q) * (u : ZMod q)) * (↑u⁻¹ : ZMod q) := by ring
    _ = (↑u⁻¹ : ZMod q) := by rw [hdetmod, one_mul]

lemma rowOfUnit_phase {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (n m : ℤ) (u : (ZMod q)ˣ) :
    phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) *
      phase m (((u : ZMod q).val : ℝ) / q) =
      ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q) +
        (n : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, rowOfUnit_topLeft_inv, add_comm] using
    phase_fraction_mul_eq_stdAddChar q n m
      ((matrixOfRow (rowOfUnit q hN u)).val 0 0) (((u : ZMod q).val : ℕ) : ℤ)

lemma sum_rowOfUnit_phase {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (n m : ℤ) :
    (∑ u : (ZMod q)ˣ,
      phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) *
        phase m (((u : ZMod q).val : ℝ) / q)) =
      kloostermanSum q m n := by
  unfold kloostermanSum
  apply Finset.sum_congr rfl
  intro u hu
  exact rowOfUnit_phase q hN n m u

lemma sum_rowOfUnit_integral {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (n m : ℤ)
    (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (∑ u : (ZMod q)ˣ, ∫ x : ℝ, rowFourierKernel n m φ (rowOfUnit q hN u) hy x) =
      kloostermanSum q m n * ∫ t : ℝ, geometricFourierKernel n m φ (q : ℝ)
        (by exact_mod_cast NeZero.ne q) hy t := by
  calc
    (∑ u : (ZMod q)ˣ, ∫ x : ℝ, rowFourierKernel n m φ (rowOfUnit q hN u) hy x) =
        ∑ u : (ZMod q)ˣ,
          (phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) *
            phase m (((u : ZMod q).val : ℝ) / q)) *
          ∫ t : ℝ, geometricFourierKernel n m φ (q : ℝ)
            (by exact_mod_cast NeZero.ne q) hy t := by
      apply Finset.sum_congr rfl
      intro u hu
      have hc : 0 < (rowOfUnit q hN u).val.1 := by
        rw [rowOfUnit_first]
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      simpa only [rowOfUnit_first, rowOfUnit_second, Int.cast_natCast] using
        integral_rowFourierKernel_eq_geometric n m φ (rowOfUnit q hN u) hc hy
    _ = kloostermanSum q m n * ∫ t : ℝ, geometricFourierKernel n m φ (q : ℝ)
        (by exact_mod_cast NeZero.ne q) hy t := by
      rw [← Finset.sum_mul, sum_rowOfUnit_phase]

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/RowDecomposition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

def Modulus (N : ℕ) := {q : ℕ // 0 < q ∧ N ∣ q}

instance {N : ℕ} (q : Modulus N) : NeZero q.val := ⟨q.property.1.ne'⟩

abbrev RowParameters (N : ℕ) := Σ q : Modulus N, (ZMod q.val)ˣ × ℤ

abbrev PositivePrimitiveRow (N : ℕ) := {r : PrimitiveRow N // 0 < r.val.1}

def parameterRow {N : ℕ} (v : RowParameters N) : PrimitiveRow N :=
  shiftRow (rowOfUnit v.1.val v.1.property.2 v.2.1) v.2.2

@[simp] lemma parameterRow_first {N : ℕ} (v : RowParameters N) :
    (parameterRow v).val.1 = (v.1.val : ℤ) := rfl

@[simp] lemma parameterRow_second {N : ℕ} (v : RowParameters N) :
    (parameterRow v).val.2 = (((v.2.1 : ZMod v.1.val).val : ℕ) : ℤ) + (v.1.val : ℤ) * v.2.2 := rfl

lemma parameterRow_positive {N : ℕ} (v : RowParameters N) : 0 < (parameterRow v).val.1 := by
  rw [parameterRow_first]
  exact_mod_cast v.1.property.1

lemma parameterRow_injective {N : ℕ} : Function.Injective (parameterRow (N := N)) := by
  rintro ⟨q, u, k⟩ ⟨r, v, l⟩ he
  have hc := congrArg (fun t : PrimitiveRow N => t.val.1) he
  simp only [parameterRow_first] at hc
  have hqr : q = r := by
    apply Subtype.ext
    exact_mod_cast hc
  cases hqr
  have hd := congrArg (fun t : PrimitiveRow N => t.val.2) he
  simp only [parameterRow_second] at hd
  have hres := congrArg (fun z : ℤ => (z : ZMod q.val)) hd
  push_cast at hres
  simp only [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at hres
  have huv : u = v := Units.ext hres
  cases huv
  have hkl : k = l := mul_left_cancel₀ (by exact_mod_cast NeZero.ne q.val) (add_left_cancel hd)
  cases hkl
  rfl

lemma exists_parameters_of_positiveRow {N : ℕ} (r : PositivePrimitiveRow N) :
    ∃ v : RowParameters N, parameterRow v = r.val := by
  let qnat := r.val.val.1.toNat
  have hqcast : (qnat : ℤ) = r.val.val.1 := Int.toNat_of_nonneg r.property.le
  have hqpos : 0 < qnat := by dsimp [qnat]; omega
  have hN : N ∣ qnat := by
    have hh : (N : ℤ) ∣ (qnat : ℤ) := by rw [hqcast]; exact r.val.property.2.2
    exact_mod_cast hh
  let q : Modulus N := ⟨qnat, hqpos, hN⟩
  let : NeZero qnat := ⟨hqpos.ne'⟩
  have hcop : IsCoprime r.val.val.2 (qnat : ℤ) := by rw [hqcast]; exact r.val.property.1.symm
  let u : (ZMod qnat)ˣ := ZMod.unitOfIsCoprime r.val.val.2 hcop
  refine ⟨⟨q, u, r.val.val.2 / (qnat : ℤ)⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hqcast
  · change (((u : ZMod qnat).val : ℕ) : ℤ) + (qnat : ℤ) * (r.val.val.2 / (qnat : ℤ)) = r.val.val.2
    have hu : (u : ZMod qnat) = (r.val.val.2 : ZMod qnat) := rfl
    rw [hu, ZMod.val_intCast]
    exact Int.emod_add_mul_ediv _ _

noncomputable def rowDecompositionEquiv (N : ℕ) : RowParameters N ≃ PositivePrimitiveRow N :=
  Equiv.ofBijective (fun v => ⟨parameterRow v, parameterRow_positive v⟩)
    ⟨fun _ _ he => parameterRow_injective (congrArg Subtype.val he), fun r => by
      obtain ⟨v, hv⟩ := exists_parameters_of_positiveRow r
      exact ⟨v, Subtype.ext hv⟩⟩

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/GeometricExpansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups

noncomputable section

def identityRow (N : ℕ) : PrimitiveRow N := primitiveRowEquiv N (identityCoset N)

@[simp] lemma identityRow_first (N : ℕ) : (identityRow N).val.1 = 0 := by
  change (row (identityCoset N)).1 = 0
  rw [row_identityCoset]

lemma seed_identityRow (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ ((matrixOfRow (identityRow N)).val • z) = seed n φ z := by
  have he : mkCoset (matrixOfRow (identityRow N)) = identityCoset N :=
    (primitiveRowEquiv N).symm_apply_apply (identityCoset N)
  have hh := congrArg (fun q => term n φ q z) he
  change seed n φ ((matrixOfRow (identityRow N)).val • z) = seed n φ ((1 : SL(2, ℤ)) • z) at hh
  simpa only [one_smul] using hh

lemma primitiveRow_ne_identity_iff {N : ℕ} (r : PrimitiveRow N) :
    r ≠ identityRow N ↔ 0 < r.val.1 := by
  constructor
  · intro hne
    have hn := r.property.2.1.first_nonneg
    by_contra h
    have hc : r.val.1 = 0 := by omega
    apply hne
    apply (primitiveRowEquiv N).symm.injective
    have hi : (primitiveRowEquiv N).symm (identityRow N) = identityCoset N :=
      (primitiveRowEquiv N).symm_apply_apply _
    rw [hi]
    apply (eq_identityCoset_iff _).2
    change (cosetRow (matrixOfRow r).val).1 = 0
    rw [matrixOfRow_cosetRow]
    exact hc
  · intro hc he
    have hh := congrArg (fun t : PrimitiveRow N => t.val.1) he
    rw [identityRow_first] at hh
    omega

def positiveComplementEquiv (N : ℕ) :
    {r : PrimitiveRow N // r ∉ ({identityRow N} : Finset (PrimitiveRow N))} ≃ PositivePrimitiveRow N :=
  Equiv.subtypeEquivRight (fun r => by
    simp only [Finset.mem_singleton]
    exact primitiveRow_ne_identity_iff r)

lemma fourierCoefficient_series_geometric {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N n φ) m hy =
      (if m = n then φ y else 0) +
        ∑' q : Modulus N,
          kloostermanSum q.val m n * ∫ t : ℝ, geometricFourierKernel n m φ (q.val : ℝ)
            (by exact_mod_cast NeZero.ne q.val) hy t := by
  classical
  let F : PrimitiveRow N → ℂ := fun r =>
    fourierCoefficient (fun z => seed n φ ((matrixOfRow r).val • z)) m hy
  have hF : Summable F := summable_of_hasFiniteSupport
    (fourierCoefficient_rows_hasFiniteSupport hN n m φ hb hcut hy)
  have hparam : Summable (fun v : RowParameters N => F (parameterRow v)) :=
    hF.comp_injective parameterRow_injective
  have hsplit : (∑' r : PrimitiveRow N, F r) = F (identityRow N) +
      ∑' v : RowParameters N, F (parameterRow v) := by
    have hh := hF.sum_add_tsum_subtype_compl ({identityRow N} : Finset (PrimitiveRow N))
    simp only [Finset.sum_singleton] at hh
    rw [← hh]
    congr 1
    calc
      (∑' r : {r : PrimitiveRow N // r ∉ ({identityRow N} : Finset (PrimitiveRow N))}, F r.val) =
          ∑' r : PositivePrimitiveRow N, F r.val :=
        ((positiveComplementEquiv N).symm.tsum_eq (fun r => F r.val)).symm
      _ = ∑' v : RowParameters N, F (parameterRow v) :=
        ((rowDecompositionEquiv N).tsum_eq (fun r => F r.val)).symm
  have hdiag : F (identityRow N) = if m = n then φ y else 0 := by
    change fourierCoefficient (fun z => seed n φ ((matrixOfRow (identityRow N)).val • z)) m hy = _
    have he : (fun z => seed n φ ((matrixOfRow (identityRow N)).val • z)) = seed n φ :=
      funext (seed_identityRow N n φ)
    rw [he]
    exact integral_seed_phase n m φ hy
  have hblock (q : Modulus N) :
      (∑' p : (ZMod q.val)ˣ × ℤ, F (parameterRow ⟨q, p⟩)) =
      kloostermanSum q.val m n * ∫ t : ℝ, geometricFourierKernel n m φ (q.val : ℝ)
        (by exact_mod_cast NeZero.ne q.val) hy t := by
    have hq := hparam.sigma_factor q
    calc
      (∑' p : (ZMod q.val)ˣ × ℤ, F (parameterRow ⟨q, p⟩)) =
          ∑ u : (ZMod q.val)ˣ, ∫ x : ℝ, rowFourierKernel n m φ (rowOfUnit q.val q.property.2 u) hy x := by
        rw [hq.tsum_prod, tsum_fintype]
        apply Finset.sum_congr rfl
        intro u hu
        have hc : 0 < (rowOfUnit q.val q.property.2 u).val.1 := by
          rw [rowOfUnit_first]
          exact_mod_cast q.property.1
        exact (hasSum_shifted_fourierCoefficient n m hφ hb hcut _ hc hy).tsum_eq
      _ = kloostermanSum q.val m n * ∫ t : ℝ, geometricFourierKernel n m φ (q.val : ℝ)
          (by exact_mod_cast NeZero.ne q.val) hy t :=
        sum_rowOfUnit_integral q.val q.property.2 n m φ hy
  rw [fourierCoefficient_series_bottomRows hN n m hφ hb hcut hy]
  change (∑' r : PrimitiveRow N, F r) = _
  rw [hsplit, hdiag, hparam.tsum_sigma]
  congr 1
  exact tsum_congr hblock

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ExplicitKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups

lemma scaledInversion_horocycle_re (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (scaledInversion c hc • horocyclePoint t y hy).re = -t / (c ^ 2 * (t ^ 2 + y ^ 2)) := by
  have hD : t ^ 2 + y ^ 2 ≠ 0 := by nlinarith [sq_nonneg t, sq_pos_of_pos hy]
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [scaledInversion, horocyclePoint, Complex.div_re, Complex.normSq_apply]
  field_simp [hc, hD]

lemma scaledInversion_horocycle_im (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (scaledInversion c hc • horocyclePoint t y hy).im = y / (c ^ 2 * (t ^ 2 + y ^ 2)) := by
  have hD : t ^ 2 + y ^ 2 ≠ 0 := by nlinarith [sq_nonneg t, sq_pos_of_pos hy]
  rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [scaledInversion, horocyclePoint, Complex.div_im, Complex.normSq_apply]
  field_simp [hc, hD]

lemma geometricFourierKernel_explicit (n m : ℤ) (φ : ℝ → ℂ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    geometricFourierKernel n m φ c hc hy t =
      φ (y / (c ^ 2 * (t ^ 2 + y ^ 2))) *
        phase n (-t / (c ^ 2 * (t ^ 2 + y ^ 2))) * phase (-m) t := by
  unfold geometricFourierKernel seed
  rw [scaledInversion_horocycle_re, scaledInversion_horocycle_im]
  rfl

lemma geometricFourierKernel_eq_zero_of_high (n m : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) (hhigh : 1 < b * c ^ 2 * y) (t : ℝ) :
    geometricFourierKernel n m φ c hc hy t = 0 := by
  rw [geometricFourierKernel_explicit]
  have hzero : φ (y / (c ^ 2 * (t ^ 2 + y ^ 2))) = 0 := by
    by_contra hn
    have hh := hcut _ hn
    have hD : 0 < c ^ 2 * (t ^ 2 + y ^ 2) :=
      mul_pos (sq_pos_of_ne_zero hc) (by nlinarith [sq_nonneg t, sq_pos_of_pos hy])
    have h := (le_div_iff₀ hD).1 hh
    have hbase : y < b * c ^ 2 * y ^ 2 := by nlinarith
    have hnonneg := mul_nonneg (mul_nonneg hb.le (sq_nonneg c)) (sq_nonneg t)
    nlinarith
  rw [hzero, zero_mul, zero_mul]

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/FiniteModuli.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory

def activeModuli (N : ℕ) (b c : ℝ) : Set (Modulus N) :=
  {q | b * c * (q.val : ℝ) ^ 2 ≤ 1}

lemma finite_activeModuli (N : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (activeModuli N b c).Finite := by
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / (b * c))
  apply Set.Finite.of_injOn (f := fun q : Modulus N => q.val) (t := Set.Iio R)
  · intro q hq
    change b * c * (q.val : ℝ) ^ 2 ≤ 1 at hq
    have hq1 : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
    have hsq : (q.val : ℝ) ≤ (q.val : ℝ) ^ 2 := by nlinarith
    have hbound : (q.val : ℝ) ≤ 1 / (b * c) := by
      apply (le_div_iff₀ (mul_pos hb hc)).2
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_pos hb hc).le]
    exact_mod_cast lt_of_le_of_lt hbound hR
  · exact Subtype.val_injective.injOn
  · exact Set.finite_Iio R

noncomputable def activeModuliFinset (N : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : Finset (Modulus N) :=
  (finite_activeModuli N hb hc).toFinset

lemma geometric_kernel_eq_zero_of_inactive {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcut : ∀ y, φ y ≠ 0 → c ≤ y)
    (q : Modulus N) (hq : q ∉ activeModuli N b c) {y : ℝ} (hyb : b ≤ y) (t : ℝ) :
    geometricFourierKernel n m φ (q.val : ℝ) (by exact_mod_cast NeZero.ne q.val)
      (hb.trans_le hyb) t = 0 := by
  have hh : 1 < b * c * (q.val : ℝ) ^ 2 := lt_of_not_ge hq
  have hhigh : 1 < c * (q.val : ℝ) ^ 2 * y := by
    have hmul := mul_le_mul_of_nonneg_left hyb (mul_nonneg hc.le (sq_nonneg (q.val : ℝ)))
    nlinarith
  exact geometricFourierKernel_eq_zero_of_high n m φ hc hcut _ _ _ hhigh t

lemma fourierCoefficient_series_geometric_finite {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hcut : ∀ y, φ y ≠ 0 → c ≤ y) {y : ℝ} (hyb : b ≤ y) :
    fourierCoefficient (series N n φ) m (hb.trans_le hyb) =
      (if m = n then φ y else 0) +
        ∑ q ∈ activeModuliFinset N hb hc,
          kloostermanSum q.val m n * ∫ t : ℝ, geometricFourierKernel n m φ (q.val : ℝ)
            (by exact_mod_cast NeZero.ne q.val) (hb.trans_le hyb) t := by
  rw [fourierCoefficient_series_geometric hN n m hφ hc hcut]
  congr 1
  apply tsum_eq_sum
  intro q hq
  have hi : q ∉ activeModuli N b c := by
    simpa only [activeModuliFinset, Set.Finite.mem_toFinset] using hq
  simp_rw [geometric_kernel_eq_zero_of_inactive n m φ hb hc hcut q hi hyb]
  simp

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/HeightPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

def heightFourierCoefficient (F : UpperHalfPlane → ℂ) (m : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-m) x

lemma heightFourierCoefficient_eq (F : UpperHalfPlane → ℂ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F m y = fourierCoefficient F m hy := by
  unfold heightFourierCoefficient fourierCoefficient
  congr 1
  funext x
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  rfl

lemma phase_conj (n : ℤ) (x : ℝ) : conj (phase n x) = phase (-n) x := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  have h2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  simp [h2]

lemma seed_ofComplex_horocycle (n : ℤ) (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    seed n φ (UpperHalfPlane.ofComplex ⟨x, y⟩) = φ y * phase n x := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  rfl

lemma integral_seed_pairing_horizontal (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, (1 / y ^ 2 : ℝ) •
      (seed n φ (UpperHalfPlane.ofComplex ⟨x, y⟩) * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)))) =
      (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient F n y)) := by
  rw [integral_smul]
  have he (x : ℝ) :
      seed n φ (UpperHalfPlane.ofComplex ⟨x, y⟩) * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
        φ y * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
    rw [seed_ofComplex_horocycle n φ hy, map_mul, phase_conj]
    simp only [neg_neg]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_conj, integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rfl

lemma integral_seed_pairing_eq_height (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) :
    (∫ z in standardStrip, seed n φ z * conj (F z)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient F n y)) := by
  have hcont : Continuous (fun z => conj (F z)) := Complex.continuous_conj.comp hF
  have hi : IntegrableOn (fun z => seed n φ z * conj (F z)) standardStrip :=
    integrableOn_seed_mul_standardStrip n hφ hb hcut hcont
  rw [integral_standardStrip_eq_iterated hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact integral_seed_pairing_horizontal n φ F hy

lemma poincareL2_inner_eq_height {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (poincareL2 hN m hψ hc hψcut) (poincareL2 hN n hφ hb hφcut) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (series N m ψ) n y)) := by
  rw [poincareL2_inner_unfold hN n m hφ hψ hb hc hφcut hψcut]
  exact integral_seed_pairing_eq_height n hφ hb hφcut
    (series_continuous hN m hψ hc (fun y hy => (hψcut y hy).1))

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/GramKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

def rationalGeometricKernel (n m : ℤ) (φ : ℝ → ℂ) (c y t : ℝ) : ℂ :=
  φ (y / (c ^ 2 * (t ^ 2 + y ^ 2))) *
    phase n (-t / (c ^ 2 * (t ^ 2 + y ^ 2))) * phase (-m) t

lemma geometricFourierKernel_eq_rational (n m : ℤ) (φ : ℝ → ℂ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    geometricFourierKernel n m φ c hc hy t = rationalGeometricKernel n m φ c y t :=
  geometricFourierKernel_explicit n m φ c hc hy t

def gramKernel (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) (p : ℝ × ℝ) : ℂ :=
  (1 / p.1 ^ 2 : ℝ) • (φ p.1 * conj (rationalGeometricKernel m n ψ (q : ℝ) p.1 p.2))

def gramBox (b B c : ℝ) : Set (ℝ × ℝ) :=
  Icc b B ×ˢ Icc (-(B / c + 1)) (B / c + 1)

lemma gramKernel_support {b B c : ℝ} (hb : 0 < b) (hc : 0 < c) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) (q : ℕ) [NeZero q]
    {p : ℝ × ℝ} (hp : gramKernel n m φ ψ q p ≠ 0) : p ∈ gramBox b B c := by
  have hφ : φ p.1 ≠ 0 := by
    intro hzero
    apply hp
    simp only [gramKernel, hzero, zero_mul, smul_zero]
  have hy := hφcut p.1 hφ
  have hypos : 0 < p.1 := hb.trans_le hy.1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  let D := (q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2)
  have hD : 0 < D := mul_pos (by positivity) (by nlinarith [sq_nonneg p.2, sq_pos_of_pos hypos])
  have hψ : ψ (p.1 / D) ≠ 0 := by
    intro hzero
    apply hp
    change (1 / p.1 ^ 2 : ℝ) •
      (φ p.1 * conj (ψ (p.1 / D) * phase m (-p.2 / D) * phase (-n) p.2)) = 0
    rw [hzero, zero_mul, zero_mul, map_zero, mul_zero, smul_zero]
  have hden := (le_div_iff₀ hD).1 (hψcut _ hψ)
  have hbase : p.2 ^ 2 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (sq_nonneg p.2),
      mul_nonneg (sq_nonneg (q : ℝ)) (sq_nonneg p.1)]
  have hsq : p.2 ^ 2 ≤ B / c := by
    apply (le_div_iff₀ hc).2
    nlinarith [mul_le_mul_of_nonneg_left hbase hc.le]
  have habs : |p.2| ≤ B / c + 1 := by
    have hB : 0 < B := hypos.trans_le hy.2
    nlinarith [sq_abs p.2, sq_nonneg (|p.2| - 1), div_nonneg hB.le hc.le]
  exact ⟨hy, abs_le.mp habs⟩

lemma continuousOn_gramKernel (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℕ) [NeZero q] {b : ℝ} (hb : 0 < b) (B c : ℝ) :
    ContinuousOn (gramKernel n m φ ψ q) (gramBox b B c) := by
  have hyne : ∀ p ∈ gramBox b B c, p.1 ^ 2 ≠ 0 := by
    intro p hp
    exact pow_ne_zero 2 (hb.trans_le hp.1.1).ne'
  have hDne : ∀ p ∈ gramBox b B c, (q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2) ≠ 0 := by
    intro p hp
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    exact mul_ne_zero (pow_ne_zero 2 hq) (by nlinarith [sq_nonneg p.2, sq_pos_of_pos (hb.trans_le hp.1.1)])
  unfold gramKernel rationalGeometricKernel phase
  fun_prop (disch := first | (intro p hp; first | exact hyne p hp | exact hDne p hp) | assumption)

lemma integrable_gramKernel (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℕ) [NeZero q] {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    Integrable (gramKernel n m φ ψ q) := by
  have hK : IsCompact (gramBox b B c) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn (gramKernel n m φ ψ q) (gramBox b B c) :=
    (continuousOn_gramKernel n m hφ hψ q hb B c).integrableOn_compact hK
  apply hi.integrable_of_forall_notMem_eq_zero
  intro p hp
  by_contra hne
  exact hp (gramKernel_support hb hc n m φ ψ hφcut hψcut q hne)

lemma integral_gramKernel_horizontal (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) (y : ℝ) :
    (∫ t : ℝ, gramKernel n m φ ψ q (y, t)) =
      (1 / y ^ 2 : ℝ) • (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ (q : ℝ) y t)) := by
  unfold gramKernel
  dsimp only
  rw [integral_smul, integral_const_mul, integral_conj]

lemma integrable_gram_height (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℕ) [NeZero q] {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    Integrable (fun y => (1 / y ^ 2 : ℝ) •
      (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ (q : ℝ) y t))) := by
  have hi : Integrable (gramKernel n m φ ψ q) ((volume : Measure ℝ).prod volume) :=
    integrable_gramKernel n m hφ hψ q hb hc hφcut hψcut
  have hh := hi.integral_prod_left
  simpa only [integral_gramKernel_horizontal] using hh

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Gram.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

def diagonalGram (φ ψ : ℝ → ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y))

def modulusGram (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ∫ t : ℝ, gramKernel n m φ ψ q (y, t)

def gramHeightTerm (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) [NeZero q] (y : ℝ) : ℂ :=
  (1 / y ^ 2 : ℝ) •
    (φ y * conj (kloostermanSum q n m * ∫ t : ℝ, rationalGeometricKernel m n ψ (q : ℝ) y t))

lemma gramHeightTerm_eq (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) [NeZero q] (y : ℝ) :
    gramHeightTerm n m φ ψ q y =
      conj (kloostermanSum q n m) * ∫ t : ℝ, gramKernel n m φ ψ q (y, t) := by
  rw [integral_gramKernel_horizontal]
  unfold gramHeightTerm
  rw [map_mul]
  simp only [Complex.real_smul]
  ring

lemma integrableOn_gramHeightTerm (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℕ) [NeZero q] {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    IntegrableOn (gramHeightTerm n m φ ψ q) (Ioi (0 : ℝ)) := by
  have hi := (integrable_gram_height n m hφ hψ q hb hc hφcut hψcut).const_mul
    (conj (kloostermanSum q n m))
  have he : gramHeightTerm n m φ ψ q = fun y => conj (kloostermanSum q n m) *
      ((1 / y ^ 2 : ℝ) • (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ (q : ℝ) y t))) := by
    funext y
    rw [gramHeightTerm_eq, integral_gramKernel_horizontal]
  rw [he]
  exact hi.integrableOn

lemma integral_gramHeightTerm (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) [NeZero q] :
    (∫ y in Ioi (0 : ℝ), gramHeightTerm n m φ ψ q y) =
      conj (kloostermanSum q n m) * modulusGram n m φ ψ q := by
  simp_rw [gramHeightTerm_eq]
  rw [integral_const_mul]
  rfl

lemma integrableOn_diagonalHeight {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun y => (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y))) (Ioi (0 : ℝ)) := by
  have hne : ∀ y ∈ Icc b B, y ^ 2 ≠ 0 := fun y hy => pow_ne_zero 2 (hb.trans_le hy.1).ne'
  have hcont : ContinuousOn (fun y => (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y))) (Icc b B) := by
    fun_prop (disch := aesop)
  have hi : IntegrableOn (fun y => (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y))) (Icc b B) :=
    hcont.integrableOn_compact isCompact_Icc
  apply hi.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro y hy
  have hzero : φ y = 0 := by by_contra h; exact hy.2 (hcut y h)
  simp only [hzero, zero_mul, smul_zero]

lemma height_pairing_geometric_finite {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hψ : Continuous ψ) {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient (series N m ψ) n y)) =
      (if n = m then (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y)) else 0) +
        ∑ q ∈ activeModuliFinset N hb hc, gramHeightTerm n m φ ψ q.val y := by
  classical
  by_cases hzero : φ y = 0
  · simp [hzero, gramHeightTerm]
  · have hyb := (hφcut y hzero).1
    rw [heightFourierCoefficient_eq _ _ hy,
      fourierCoefficient_series_geometric_finite hN m n hψ hb hc hψcut hyb]
    simp_rw [geometricFourierKernel_eq_rational]
    by_cases hnm : n = m <;>
      simp only [hnm, ↓reduceIte, map_add, map_sum, map_zero, mul_add, mul_zero, smul_add, smul_zero,
        Finset.mul_sum, Finset.smul_sum, gramHeightTerm]

lemma poincareL2_inner_geometric {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (poincareL2 hN m hψ hc hψcut) (poincareL2 hN n hφ hb hφcut) =
      (if n = m then diagonalGram φ ψ else 0) +
        ∑ q ∈ activeModuliFinset N hb hc,
          conj (kloostermanSum q.val n m) * modulusGram n m φ ψ q.val := by
  classical
  let s := activeModuliFinset N hb hc
  have hdiag := integrableOn_diagonalHeight hφ hψ hb hφcut
  have hdiagIf : IntegrableOn (fun y => if n = m then
      (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y)) else 0) (Ioi (0 : ℝ)) := by
    by_cases hnm : n = m <;> simp only [hnm, ↓reduceIte]
    · exact hdiag
    · exact integrableOn_zero
  have hterms (q : Modulus N) : IntegrableOn (gramHeightTerm n m φ ψ q.val) (Ioi (0 : ℝ)) :=
    integrableOn_gramHeightTerm n m hφ hψ q.val hb hc hφcut (fun y hy => (hψcut y hy).1)
  have hsum : IntegrableOn (fun y => ∑ q ∈ s, gramHeightTerm n m φ ψ q.val y) (Ioi (0 : ℝ)) :=
    integrable_finsetSum s (fun q _ => hterms q)
  rw [poincareL2_inner_eq_height hN n m hφ hψ hb hc hφcut hψcut]
  calc
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (series N m ψ) n y))) =
      ∫ y in Ioi (0 : ℝ), (if n = m then (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y)) else 0) +
        ∑ q ∈ s, gramHeightTerm n m φ ψ q.val y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact height_pairing_geometric_finite hN n m hψ hb hc hφcut
        (fun y hy => (hψcut y hy).1) hy
    _ = (if n = m then diagonalGram φ ψ else 0) +
        ∑ q ∈ s, conj (kloostermanSum q.val n m) * modulusGram n m φ ψ q.val := by
      rw [integral_add hdiagIf hsum, integral_finsetSum s (fun q _ => hterms q)]
      simp_rw [integral_gramHeightTerm]
      congr 1
      by_cases hnm : n = m <;> simp [hnm, diagonalGram]

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Smoothness.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups ContDiff Topology

noncomputable section

def coordinateSeed (n : ℤ) (φ : ℝ → ℂ) (w : ℂ) : ℂ :=
  φ w.im * Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (w.re : ℂ))

lemma coordinateSeed_contDiff (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (coordinateSeed n φ) := by
  have him : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hre : ContDiff ℝ ∞ (fun w : ℂ => (w.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have hexp : ContDiff ℝ ∞ (fun w : ℂ =>
      Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (w.re : ℂ))) :=
    (contDiff_const.mul hre).cexp
  exact (hφ.comp him).mul hexp

def complexAction (g : SL(2, ℤ)) (w : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))

lemma complexAction_denom_ne_zero (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    (g 1 0 : ℂ) * w + (g 1 1 : ℂ) ≠ 0 := by
  have hh := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) ⟨w, hw⟩
  change (((g 1 0 : ℤ) : ℝ) : ℂ) * w + (((g 1 1 : ℤ) : ℝ) : ℂ) ≠ 0 at hh
  simpa only [Complex.ofReal_intCast] using hh

lemma complexAction_contDiffAt (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (complexAction g) w := by
  have hh : ContDiffAt ℂ ∞ (complexAction g) w := by
    unfold complexAction
    fun_prop (disch := exact complexAction_denom_ne_zero g hw)
  exact hh.restrict_scalars ℝ

lemma seed_action_coordinate (n : ℤ) (φ : ℝ → ℂ) (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    seed n φ (g • UpperHalfPlane.ofComplex w) = coordinateSeed n φ (complexAction g w) := by
  change coordinateSeed n φ ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ) = _
  congr 1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rfl

lemma seed_action_contDiffAt (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (fun z => seed n φ (g • UpperHalfPlane.ofComplex z)) w := by
  have hs := (coordinateSeed_contDiff n hφ).contDiffAt.comp w (complexAction_contDiffAt g hw)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with z hz
  exact seed_action_coordinate n φ g hz

lemma term_coordinate_contDiffAt {N : ℕ} (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (q : CuspCoset N) {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (fun z => term n φ q (UpperHalfPlane.ofComplex z)) w := by
  induction q using Quotient.inductionOn with | h g =>
    exact seed_action_contDiffAt n hφ g.val hw

lemma series_coordinate_contDiffAt {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ ∞ (fun z => series N n φ (UpperHalfPlane.ofComplex z)) w := by
  have hlocal := locallyFinite_term_support hN n φ hb hcut
  obtain ⟨s, hs⟩ := finsum_eventually_eq_sum hlocal (UpperHalfPlane.ofComplex w)
  have hseries : ∀ᶠ z in 𝓝 (UpperHalfPlane.ofComplex w),
      series N n φ z = ∑ q ∈ s, term n φ q z := by
    filter_upwards [hs] with z hz
    rw [show series N n φ z = ∑ᶠ q : CuspCoset N, term n φ q z from
      tsum_eq_finsum (term_hasFiniteSupport hN n φ hb hcut z)]
    exact hz
  have hcont : ContinuousAt UpperHalfPlane.ofComplex w :=
    (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) hw).continuousAt
  have he := hcont.eventually hseries
  have hfinite : ContDiffAt ℝ ∞
      (fun z => ∑ q ∈ s, term n φ q (UpperHalfPlane.ofComplex z)) w :=
    ContDiffAt.sum (fun q _ => term_coordinate_contDiffAt n hφ q hw)
  exact hfinite.congr_of_eventuallyEq he

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LaplacianSeed.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped ContDiff Topology

noncomputable section

lemma phase_hasDerivAt (n : ℤ) (x : ℝ) :
    HasDerivAt (phase n) (phase n x * ((n : ℂ) * (2 * Real.pi * Complex.I))) x := by
  have hh := (((hasDerivAt_id (x : ℂ)).const_mul
    ((n : ℂ) * (2 * Real.pi * Complex.I))).cexp).comp_ofReal
  simpa only [mul_one, id_eq] using! hh

lemma iteratedDeriv_phase (k : ℕ) (n : ℤ) :
    iteratedDeriv k (phase n) = fun x =>
      ((n : ℂ) * (2 * Real.pi * Complex.I)) ^ k * phase n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_const_mul_field, (phase_hasDerivAt n x).deriv]
    ring

def horizontalSecond (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  iteratedDeriv 2 (fun x : ℝ => f (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) z.re

def verticalSecond (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  iteratedDeriv 2 (fun y : ℝ => f (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) z.im

def hyperbolicLaplacian (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  (-(z.im ^ 2) : ℝ) • (horizontalSecond f z + verticalSecond f z)

lemma horizontalSecond_seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    horizontalSecond (seed n φ) z =
      φ z.im * (((n : ℂ) * (2 * Real.pi * Complex.I)) ^ 2 * phase n z.re) := by
  unfold horizontalSecond
  have he : (fun x : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) =
      fun x => φ z.im * phase n x := funext (seed_ofComplex_horocycle n φ z.im_pos)
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_phase]

lemma verticalSecond_seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    verticalSecond (seed n φ) z = iteratedDeriv 2 φ z.im * phase n z.re := by
  unfold verticalSecond
  have he : (fun y : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) =ᶠ[𝓝 z.im]
      (fun y => φ y * phase n z.re) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    exact seed_ofComplex_horocycle n φ hy z.re
  rw [he.iteratedDeriv_eq 2, iteratedDeriv_mul_const_field]

def laplacianHeight (n : ℤ) (φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  (y ^ 2 : ℝ) • (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y - iteratedDeriv 2 φ y)

lemma hyperbolicLaplacian_seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    hyperbolicLaplacian (seed n φ) z = seed n (laplacianHeight n φ) z := by
  rw [hyperbolicLaplacian, horizontalSecond_seed, verticalSecond_seed]
  change (-(z.im ^ 2) : ℝ) •
      (φ z.im * (((n : ℂ) * (2 * Real.pi * Complex.I)) ^ 2 * phase n z.re) +
        iteratedDeriv 2 φ z.im * phase n z.re) = laplacianHeight n φ z.im * phase n z.re
  simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring_nf
  rw [Complex.I_sq]
  ring

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LaplacianSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped ContDiff Topology

lemma complexMk_horizontal_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => (⟨x, a⟩ : ℂ)) := by
  have he : (fun x : ℝ => (⟨x, a⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (a : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  exact Complex.ofRealCLM.contDiff.add contDiff_const

lemma complexMk_vertical_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => (⟨a, y⟩ : ℂ)) := by
  have he : (fun y : ℝ => (⟨a, y⟩ : ℂ)) = fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp
  rw [he]
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

lemma horizontal_path_tendsto (z : UpperHalfPlane) :
    Filter.Tendsto (fun x : ℝ => UpperHalfPlane.ofComplex ⟨x, z.im⟩) (𝓝 z.re) (𝓝 z) := by
  have he : (fun x : ℝ => UpperHalfPlane.ofComplex ⟨x, z.im⟩) =
      fun x => horocyclePoint x z.im z.im_pos := by
    funext x
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, z.im⟩ : ℂ)) z.im_pos]
    rfl
  rw [he]
  have hh : Filter.Tendsto (fun x => horocyclePoint x z.im z.im_pos) (𝓝 z.re)
      (𝓝 (horocyclePoint z.re z.im z.im_pos)) := (horocyclePoint_continuous z.im_pos).continuousAt
  have hz : horocyclePoint z.re z.im z.im_pos = z := by apply UpperHalfPlane.ext; rfl
  rwa [hz] at hh

lemma vertical_path_tendsto (z : UpperHalfPlane) :
    Filter.Tendsto (fun y : ℝ => UpperHalfPlane.ofComplex ⟨z.re, y⟩) (𝓝 z.im) (𝓝 z) := by
  have houter : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) :=
    (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) z.im_pos).continuousAt
  change Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
    (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) at houter
  rw [UpperHalfPlane.ofComplex_apply] at houter
  have hinner : Filter.Tendsto (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) (𝓝 z.im) (𝓝 (z : ℂ)) :=
    (complexMk_vertical_contDiff z.re).continuous.continuousAt
  exact houter.comp hinner

lemma horizontal_restriction_contDiffAt {f : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    ContDiffAt ℝ 2 (fun x : ℝ => f (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) z.re := by
  have hg : ContDiffAt ℝ 2 (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) z.re :=
    (complexMk_horizontal_contDiff z.im).contDiffAt.of_le (by simp)
  simpa only [Function.comp_def] using! hf.comp z.re hg

lemma vertical_restriction_contDiffAt {f : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    ContDiffAt ℝ 2 (fun y : ℝ => f (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) z.im := by
  have hg : ContDiffAt ℝ 2 (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) z.im :=
    (complexMk_vertical_contDiff z.re).contDiffAt.of_le (by simp)
  simpa only [Function.comp_def] using! hf.comp z.im hg

lemma hyperbolicLaplacian_congr_nhds {f g : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (he : f =ᶠ[𝓝 z] g) : hyperbolicLaplacian f z = hyperbolicLaplacian g z := by
  have hx : horizontalSecond f z = horizontalSecond g z := by
    unfold horizontalSecond
    simpa only [Function.comp_def] using (he.comp_tendsto (horizontal_path_tendsto z)).iteratedDeriv_eq 2
  have hy : verticalSecond f z = verticalSecond g z := by
    unfold verticalSecond
    simpa only [Function.comp_def] using (he.comp_tendsto (vertical_path_tendsto z)).iteratedDeriv_eq 2
  simp only [hyperbolicLaplacian, hx, hy]

@[simp] lemma hyperbolicLaplacian_zero (z : UpperHalfPlane) :
    hyperbolicLaplacian (0 : UpperHalfPlane → ℂ) z = 0 := by
  simp [hyperbolicLaplacian, horizontalSecond, verticalSecond]

lemma hyperbolicLaplacian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UpperHalfPlane → ℂ)
    (z : UpperHalfPlane)
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (fun w => f i (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    hyperbolicLaplacian (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, hyperbolicLaplacian (f i) z := by
  unfold hyperbolicLaplacian horizontalSecond verticalSecond
  rw [iteratedDeriv_fun_sum (fun i hi => horizontal_restriction_contDiffAt (hf i hi)),
    iteratedDeriv_fun_sum (fun i hi => vertical_restriction_contDiffAt (hf i hi)),
    ← Finset.sum_add_distrib, Finset.smul_sum]

lemma hyperbolicLaplacian_series {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (z : UpperHalfPlane) :
    hyperbolicLaplacian (series N n φ) z =
      ∑' q : CuspCoset N, hyperbolicLaplacian (term n φ q) z := by
  classical
  obtain ⟨s, hs⟩ := (locallyFinite_term_support hN n φ hb hcut).exists_finset_support z
  have he : series N n φ =ᶠ[𝓝 z] (fun w => ∑ q ∈ s, term n φ q w) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro q hq
    by_contra hne
    exact hq (hw hne)
  have hzero (q : CuspCoset N) (hq : q ∉ s) : hyperbolicLaplacian (term n φ q) z = 0 := by
    have hzq : term n φ q =ᶠ[𝓝 z] (0 : UpperHalfPlane → ℂ) := by
      filter_upwards [hs] with w hw
      by_contra hne
      exact hq (hw hne)
    rw [hyperbolicLaplacian_congr_nhds hzq, hyperbolicLaplacian_zero]
  calc
    hyperbolicLaplacian (series N n φ) z = hyperbolicLaplacian (fun w => ∑ q ∈ s, term n φ q w) z :=
      hyperbolicLaplacian_congr_nhds he
    _ = ∑ q ∈ s, hyperbolicLaplacian (term n φ q) z :=
      hyperbolicLaplacian_finset_sum s (term n φ) z (fun q _ =>
        (term_coordinate_contDiffAt n hφ q z.im_pos).of_le (by simp))
    _ = ∑' q : CuspCoset N, hyperbolicLaplacian (term n φ q) z := (tsum_eq_sum hzero).symm

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LaplacianHeight.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ContDiff Topology

lemma contDiff_iteratedDeriv_two {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (iteratedDeriv 2 φ) := by
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  have he : iteratedDeriv 2 φ = deriv (deriv φ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rwa [he]

lemma laplacianHeight_contDiff (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (laplacianHeight n φ) := by
  have hd := contDiff_iteratedDeriv_two hφ
  unfold laplacianHeight
  fun_prop

lemma iteratedDeriv_eq_zero_outside_height_interval (k : ℕ) (φ : ℝ → ℂ) {b B y : ℝ}
    (hcut : ∀ t, φ t ≠ 0 → b ≤ t ∧ t ≤ B) (hy : y < b ∨ B < y) :
    iteratedDeriv k φ y = 0 := by
  have he : φ =ᶠ[𝓝 y] (0 : ℝ → ℂ) := by
    rcases hy with hy | hy
    · filter_upwards [isOpen_Iio.mem_nhds hy] with t ht
      by_contra hn
      exact (not_le_of_gt ht) (hcut t hn).1
    · filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      by_contra hn
      exact (not_le_of_gt ht) (hcut t hn).2
  rw [he.iteratedDeriv_eq k]
  simp

lemma laplacianHeight_support (n : ℤ) (φ : ℝ → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : laplacianHeight n φ y ≠ 0) : b ≤ y ∧ y ≤ B := by
  have hzero (hout : y < b ∨ B < y) : laplacianHeight n φ y = 0 := by
    have hφ0 : φ y = 0 := by
      by_contra hn
      rcases hout with hout | hout
      · exact (not_le_of_gt hout) (hcut y hn).1
      · exact (not_le_of_gt hout) (hcut y hn).2
    have hd := iteratedDeriv_eq_zero_outside_height_interval 2 φ hcut hout
    simp only [laplacianHeight, hφ0, hd, smul_zero, sub_self]
  by_contra hn
  apply hy
  apply hzero
  rcases lt_or_ge y b with hby | hby
  · exact Or.inl hby
  · exact Or.inr (lt_of_not_ge (fun hyB => hn ⟨hby, hyB⟩))

noncomputable def laplacianSeedL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : Lp ℂ 2 (quotientArea N) :=
  poincareL2 hN n (laplacianHeight_contDiff n hφ).continuous hb
    (fun _ hy => laplacianHeight_support n φ hcut hy)

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ConformalTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

lemma bilinear_conformal_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (a : ℂ) :
    B a a + B (Complex.I * a) (Complex.I * a) =
      (‖a‖ ^ 2 : ℝ) • (B 1 1 + B Complex.I Complex.I) := by
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simp only [Complex.real_smul, mul_one]
    exact (Complex.re_add_im a).symm
  have hIa : Complex.I * a = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]
  have hn : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hn]
  calc
    B a a + B (Complex.I * a) (Complex.I * a) =
      B (a.re • (1 : ℂ) + a.im • Complex.I) (a.re • (1 : ℂ) + a.im • Complex.I) +
      B ((-a.im) • (1 : ℂ) + a.re • Complex.I) ((-a.im) • (1 : ℂ) + a.re • Complex.I) := by
        rw [← ha, ← hIa]
    _ = (a.re ^ 2 + a.im ^ 2 : ℝ) • (B 1 1 + B Complex.I Complex.I) := by
      simp only [map_add, map_smul, add_apply, smul_apply]
      simp only [Complex.real_smul]
      push_cast
      ring

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SecondChainRule.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped ContDiff

lemma sum_orderedFinpartition_two {M : Type*} [AddCommMonoid M] (F : OrderedFinpartition 2 → M) :
    (∑ c : OrderedFinpartition 2, F c) =
      F ((OrderedFinpartition.atomic 1).extend none) +
        F ((OrderedFinpartition.atomic 1).extend (some ⟨0, by simp [OrderedFinpartition.atomic]⟩)) := by
  rw [← (OrderedFinpartition.extendEquiv 1).sum_comp F, Fintype.sum_sigma, Fintype.sum_unique]
  change (∑ o : Option (Fin 1), F ((OrderedFinpartition.atomic 1).extend o)) = _
  rw [Fintype.sum_option, Fintype.sum_unique]
  rfl

lemma iteratedDeriv_two_vcomp {F : ℂ → ℂ} {g : ℝ → ℂ} {x : ℝ}
    (hF : ContDiffAt ℝ 2 F (g x)) (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (F ∘ g) x =
      (iteratedFDeriv ℝ 2 F (g x)) ![deriv g x, deriv g x] +
        fderiv ℝ F (g x) (iteratedDeriv 2 g x) := by
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hF hg le_rfl, sum_orderedFinpartition_two]
  simp only [OrderedFinpartition.extend, OrderedFinpartition.extendLeft, OrderedFinpartition.extendMiddle,
    OrderedFinpartition.atomic]
  congr 1
  · congr 1
    ext j
    fin_cases j <;> simp [iteratedDeriv_one]
  · erw [iteratedFDeriv_one_apply]
    simp

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/NativeLaplacian.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open InnerProductSpace Laplacian
open scoped ContDiff

lemma complexMk_horizontal_hasDerivAt (y x : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := by
  have hbase : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := x))
  have he : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp
  rw [he]
  exact hbase.add_const _

lemma complexMk_vertical_hasDerivAt (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) Complex.I y := by
  have hbase : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := y))
  have he : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp
  rw [he]
  simpa only [one_mul] using! (hbase.mul_const Complex.I).const_add (x : ℂ)

lemma complexMk_horizontal_second (y x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (⟨t, y⟩ : ℂ)) x = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun _ => 1 :=
    funext (fun t => (complexMk_horizontal_hasDerivAt y t).deriv)
  rw [he]
  simp

lemma complexMk_vertical_second (x y : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (⟨x, t⟩ : ℂ)) y = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun _ => Complex.I :=
    funext (fun t => (complexMk_vertical_hasDerivAt x t).deriv)
  rw [he]
  simp

lemma horizontal_second_eq_hessian {F : ℂ → ℂ} {w : ℂ} (hF : ContDiffAt ℝ 2 F w) :
    iteratedDeriv 2 (fun x : ℝ => F ⟨x, w.im⟩) w.re =
      (iteratedFDeriv ℝ 2 F w) ![1, 1] := by
  have hline : ContDiffAt ℝ 2 (fun x : ℝ => (⟨x, w.im⟩ : ℂ)) w.re :=
    (complexMk_horizontal_contDiff w.im).contDiffAt.of_le (by simp)
  have hh := iteratedDeriv_two_vcomp hF hline
  simpa only [Function.comp_def, (complexMk_horizontal_hasDerivAt w.im w.re).deriv,
    complexMk_horizontal_second, map_zero, add_zero] using! hh

lemma vertical_second_eq_hessian {F : ℂ → ℂ} {w : ℂ} (hF : ContDiffAt ℝ 2 F w) :
    iteratedDeriv 2 (fun y : ℝ => F ⟨w.re, y⟩) w.im =
      (iteratedFDeriv ℝ 2 F w) ![Complex.I, Complex.I] := by
  have hline : ContDiffAt ℝ 2 (fun y : ℝ => (⟨w.re, y⟩ : ℂ)) w.im :=
    (complexMk_vertical_contDiff w.re).contDiffAt.of_le (by simp)
  have hh := iteratedDeriv_two_vcomp hF hline
  simpa only [Function.comp_def, (complexMk_vertical_hasDerivAt w.re w.im).deriv,
    complexMk_vertical_second, map_zero, add_zero] using! hh

lemma planeLaplacian_eq_coordinates {F : ℂ → ℂ} {w : ℂ} (hF : ContDiffAt ℝ 2 F w) :
    (Δ F) w = iteratedDeriv 2 (fun x : ℝ => F ⟨x, w.im⟩) w.re +
      iteratedDeriv 2 (fun y : ℝ => F ⟨w.re, y⟩) w.im := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, horizontal_second_eq_hessian hF,
    vertical_second_eq_hessian hF]

lemma hyperbolicLaplacian_eq_nAtive {f : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    hyperbolicLaplacian f z =
      (-(z.im ^ 2) : ℝ) • (Δ (fun w => f (UpperHalfPlane.ofComplex w))) (z : ℂ) := by
  rw [planeLaplacian_eq_coordinates hf]
  rfl

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/PlaneComposition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open InnerProductSpace Laplacian
open scoped ContDiff Topology

lemma horizontal_deriv_eq_fderiv {G : ℂ → ℂ} {w : ℂ} (hG : DifferentiableAt ℝ G w) :
    deriv (fun x : ℝ => G ⟨x, w.im⟩) w.re = fderiv ℝ G w 1 := by
  simpa only [Function.comp_def] using!
    (hG.hasFDerivAt.comp_hasDerivAt w.re (complexMk_horizontal_hasDerivAt w.im w.re)).deriv

lemma vertical_deriv_eq_fderiv {G : ℂ → ℂ} {w : ℂ} (hG : DifferentiableAt ℝ G w) :
    deriv (fun y : ℝ => G ⟨w.re, y⟩) w.im = fderiv ℝ G w Complex.I := by
  simpa only [Function.comp_def] using!
    (hG.hasFDerivAt.comp_hasDerivAt w.im (complexMk_vertical_hasDerivAt w.re w.im)).deriv

lemma planeLaplacian_comp {F G : ℂ → ℂ} {w : ℂ}
    (hF : ContDiffAt ℝ 2 F (G w)) (hG : ContDiffAt ℝ 2 G w) :
    (Δ (F ∘ G)) w =
      (iteratedFDeriv ℝ 2 F (G w)) ![fderiv ℝ G w 1, fderiv ℝ G w 1] +
      (iteratedFDeriv ℝ 2 F (G w)) ![fderiv ℝ G w Complex.I, fderiv ℝ G w Complex.I] +
      fderiv ℝ F (G w) ((Δ G) w) := by
  have hx : ContDiffAt ℝ 2 (fun x : ℝ => G ⟨x, w.im⟩) w.re :=
    hG.comp w.re ((complexMk_horizontal_contDiff w.im).contDiffAt.of_le (by simp))
  have hy : ContDiffAt ℝ 2 (fun y : ℝ => G ⟨w.re, y⟩) w.im :=
    hG.comp w.im ((complexMk_vertical_contDiff w.re).contDiffAt.of_le (by simp))
  rw [planeLaplacian_eq_coordinates (hF.comp w hG)]
  have hcx := iteratedDeriv_two_vcomp hF hx
  have hcy := iteratedDeriv_two_vcomp hF hy
  simp only [Function.comp_def] at hcx hcy ⊢
  rw [hcx, hcy, horizontal_deriv_eq_fderiv (hG.differentiableAt (by norm_num)),
    vertical_deriv_eq_fderiv (hG.differentiableAt (by norm_num)),
    planeLaplacian_eq_coordinates hG, map_add]
  abel

lemma planeLaplacian_comp_holomorphic {F G : ℂ → ℂ} {w a : ℂ}
    (hF : ContDiffAt ℝ 2 F (G w)) (hG : ContDiffAt ℂ 2 G w)
    (hd : HasDerivAt G a w) :
    (Δ (F ∘ G)) w = (‖a‖ ^ 2 : ℝ) • (Δ F) (G w) := by
  rw [planeLaplacian_comp hF (hG.restrict_scalars ℝ)]
  have hh : (Δ G) w = 0 := hG.harmonicAt.2.eq_of_nhds
  rw [hh, map_zero, add_zero, hd.complexToReal_fderiv.fderiv]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa only [mul_comm a Complex.I] using
    bilinear_conformal_trace (fderiv ℝ (fderiv ℝ F) (G w)) a

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MobiusCovariance.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open InnerProductSpace Laplacian
open scoped ContDiff MatrixGroups

lemma mobius_derivative_height (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    z.im ^ 2 * ‖(1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2‖ ^ 2 =
      (g • z).im ^ 2 := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  simp only [norm_div, norm_one, norm_pow, Complex.normSq_eq_norm_sq, div_pow]
  ring

lemma hyperbolicLaplacian_mobius {f : UpperHalfPlane → ℂ} (g : SL(2, ℤ))
    (z : UpperHalfPlane)
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) ((g • z : UpperHalfPlane) : ℂ)) :
    hyperbolicLaplacian (fun w => f (g • w)) z = hyperbolicLaplacian f (g • z) := by
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (g : GL (Fin 2) ℝ).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)
  have hg : (0 : ℝ) < (g : GL (Fin 2) ℝ).val.det := by rw [hdet]; norm_num
  have hG : ContDiffAt ℂ 2 G (z : ℂ) := (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
  have hder : HasDerivAt G
      ((1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2) (z : ℂ) := by
    simpa only [hdet, Complex.ofReal_one] using!
      (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt
  have hF : ContDiffAt ℝ 2 F (G (z : ℂ)) := by simpa only [G, UpperHalfPlane.ofComplex_apply] using hf
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [Function.comp_def, F, G, UpperHalfPlane.ofComplex_apply]
  have hs : ContDiffAt ℝ 2 (fun w => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) := by
    rw [he]
    exact hF.comp _ (hG.restrict_scalars ℝ)
  rw [hyperbolicLaplacian_eq_nAtive hs, hyperbolicLaplacian_eq_nAtive hf, he,
    planeLaplacian_comp_holomorphic hF hG hder]
  change (-(z.im ^ 2) : ℝ) •
      ((‖(1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2‖ ^ 2 : ℝ) •
        (Δ F) (G (z : ℂ))) =
    (-((g • z).im ^ 2) : ℝ) • (Δ F) ((g • z : UpperHalfPlane) : ℂ)
  rw [smul_smul, neg_mul, mobius_derivative_height]
  simp only [G, UpperHalfPlane.ofComplex_apply]

lemma hyperbolicLaplacian_term {N : ℕ} (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (q : CuspCoset N) (z : UpperHalfPlane) :
    hyperbolicLaplacian (term n φ q) z = term n (laplacianHeight n φ) q z := by
  induction q using Quotient.inductionOn with | h g =>
    change hyperbolicLaplacian (fun w => seed n φ (g.val • w)) z =
      seed n (laplacianHeight n φ) (g.val • z)
    have hs : ContDiffAt ℝ 2 (fun w => seed n φ (UpperHalfPlane.ofComplex w))
        ((g.val • z : UpperHalfPlane) : ℂ) := by
      simpa only [one_smul] using
        (seed_action_contDiffAt n hφ 1 (g.val • z).im_pos).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
    rw [hyperbolicLaplacian_mobius g.val z hs, hyperbolicLaplacian_seed]

lemma hyperbolicLaplacian_series_eq {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (z : UpperHalfPlane) :
    hyperbolicLaplacian (series N n φ) z = series N n (laplacianHeight n φ) z := by
  rw [hyperbolicLaplacian_series hN n hφ hb hcut]
  exact tsum_congr (fun q => hyperbolicLaplacian_term n hφ q z)

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/DirichletDensity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped ContDiff MatrixGroups ComplexConjugate

noncomputable section

def coordinateDerivative (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)

def dirichletDensity (f h : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  (z.im ^ 2 : ℝ) •
    (coordinateDerivative f z 1 * conj (coordinateDerivative h z 1) +
      coordinateDerivative f z Complex.I * conj (coordinateDerivative h z Complex.I))

lemma linear_conformal_pairing (L M : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a * conj (M a) + L (Complex.I * a) * conj (M (Complex.I * a)) =
      (‖a‖ ^ 2 : ℝ) • (L 1 * conj (M 1) + L Complex.I * conj (M Complex.I)) := by
  exact bilinear_conformal_trace
    ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp L ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp M)) a

lemma coordinateDerivative_mobius {f : UpperHalfPlane → ℂ} (g : SL(2, ℤ))
    (z : UpperHalfPlane)
    (hf : DifferentiableAt ℝ (fun w => f (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ)) :
    coordinateDerivative (fun w => f (g • w)) z =
      (coordinateDerivative f (g • z)).comp
        (((1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2) • (1 : ℂ →L[ℝ] ℂ)) := by
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (g : GL (Fin 2) ℝ).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)
  have hg : (0 : ℝ) < (g : GL (Fin 2) ℝ).val.det := by rw [hdet]; norm_num
  have hder : HasDerivAt G
      ((1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2) (z : ℂ) := by
    simpa only [hdet, Complex.ofReal_one] using!
      (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt
  have hF : HasFDerivAt F (coordinateDerivative f (g • z)) (G (z : ℂ)) := by
    simpa only [F, coordinateDerivative, G, UpperHalfPlane.ofComplex_apply] using hf.hasFDerivAt
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [Function.comp_def, F, G, UpperHalfPlane.ofComplex_apply]
  change fderiv ℝ (fun w => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) = _
  rw [he]
  exact (hF.comp _ hder.complexToReal_fderiv).fderiv

lemma dirichletDensity_mobius {f h : UpperHalfPlane → ℂ} (g : SL(2, ℤ))
    (z : UpperHalfPlane)
    (hf : DifferentiableAt ℝ (fun w => f (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ))
    (hh : DifferentiableAt ℝ (fun w => h (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ)) :
    dirichletDensity (fun w => f (g • w)) (fun w => h (g • w)) z =
      dirichletDensity f h (g • z) := by
  unfold dirichletDensity
  rw [coordinateDerivative_mobius g z hf, coordinateDerivative_mobius g z hh]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  have he := linear_conformal_pairing (coordinateDerivative f (g • z))
    (coordinateDerivative h (g • z)) ((1 : ℂ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ^ 2)
  rw [mul_comm Complex.I] at he
  rw [he, smul_smul, mobius_derivative_height]

lemma dirichletDensity_conj (f h : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    conj (dirichletDensity f h z) = dirichletDensity h f z := by
  simp only [dirichletDensity, Complex.real_smul, map_mul, map_add,
    Complex.conj_ofReal, starRingEnd_self_apply]
  ring

lemma dirichletDensity_self (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity f f z =
      ((z.im ^ 2 * (‖coordinateDerivative f z 1‖ ^ 2 +
        ‖coordinateDerivative f z Complex.I‖ ^ 2) : ℝ) : ℂ) := by
  simp only [dirichletDensity, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]

lemma dirichletDensity_self_re_nonneg (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    0 ≤ (dirichletDensity f f z).re := by
  rw [dirichletDensity_self, Complex.ofReal_re]
  positivity

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/FullSupport.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise NNReal ENNReal

lemma baseMeasure_absolutelyContinuous_hyperbolic :
    (volume.comap UpperHalfPlane.coe) ≪ (volume : Measure UpperHalfPlane) := by
  rw [UpperHalfPlane.volume_def]
  change (volume.comap UpperHalfPlane.coe) ≪ (volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))
  apply withDensity_absolutelyContinuous' measurable_hyperbolicDensity.coe_nnreal_ennreal.aemeasurable
  filter_upwards with z
  have hp : (0 : ℝ) < (hyperbolicDensity z : ℝ) := by
    rw [hyperbolicDensity_coe]
    positivity
  have hn : hyperbolicDensity z ≠ 0 := by exact_mod_cast hp.ne'
  exact_mod_cast hn

instance : Measure.IsOpenPosMeasure (volume : Measure UpperHalfPlane) := by
  have : Measure.IsOpenPosMeasure (volume.comap UpperHalfPlane.coe) :=
    Measure.IsOpenPosMeasure.comap (volume : Measure ℂ) UpperHalfPlane.isOpenEmbedding_coe
  exact baseMeasure_absolutelyContinuous_hyperbolic.isOpenPosMeasure

lemma continuous_invariant_eq_of_ae {N : ℕ} {f g : UpperHalfPlane → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfi : ∀ (h : effectiveGamma0 N) z, f (h • z) = f z)
    (hgi : ∀ (h : effectiveGamma0 N) z, g (h • z) = g z)
    (he : f =ᵐ[volume.restrict (congruenceDomain N)] g) : f = g := by
  let T : Set UpperHalfPlane := {z | f z ≠ g z}
  have hTm : MeasurableSet T := (isClosed_eq hf hg).measurableSet.compl
  have hTD : volume (T ∩ congruenceDomain N) = 0 := by
    have hh : (volume.restrict (congruenceDomain N)) T = 0 := (ae_iff.mp he)
    rwa [Measure.restrict_apply hTm] at hh
  have hTi (h : effectiveGamma0 N) : h • T = T := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change (f (h⁻¹ • z) ≠ g (h⁻¹ • z)) ↔ (f z ≠ g z)
    rw [hfi, hgi]
  have hT : volume T = 0 :=
    (isFundamentalDomain_congruenceDomain N).measure_zero_of_invariant T hTi hTD
  have hfull : f =ᵐ[volume] g := ae_iff.mpr hT
  exact Measure.eq_of_ae_eq hfull hf hg

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SmoothDomain.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ContDiff MatrixGroups

noncomputable section

def CoordinateSmooth (f : UpperHalfPlane → ℂ) : Prop :=
  ∀ z : UpperHalfPlane, ContDiffAt ℝ ∞ (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)

lemma CoordinateSmooth.continuous {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hh := (hf z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using hh

def smoothL2Domain (N : ℕ) : Submodule ℂ (UpperHalfPlane → ℂ) where
  carrier := {f | (∀ (g : effectiveGamma0 N) z, f (g • z) = f z) ∧
    CoordinateSmooth f ∧ MemLp f 2 (volume.restrict (congruenceDomain N))} ; add_mem' := by
    rintro f h ⟨hfi, hfs, hfl⟩ ⟨hhi, hhs, hhl⟩
    exact ⟨fun g z => by simp only [Pi.add_apply, hfi, hhi],
      fun z => (hfs z).add (hhs z), hfl.add hhl⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => contDiffAt_const, MemLp.zero⟩
  smul_mem' := by
    rintro c f ⟨hfi, hfs, hfl⟩
    refine ⟨fun g z => by simp only [Pi.smul_apply, hfi], ?_, hfl.const_smul c⟩
    intro z
    simpa only [Pi.smul_apply, smul_eq_mul] using contDiffAt_const.mul (hfs z)

def smoothSurfaceFunction {N : ℕ} (f : smoothL2Domain N) : CongruenceSurface N → ℂ :=
  Quotient.lift f.val (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    rw [← hg]
    exact f.property.1 g y)

@[simp] lemma smoothSurfaceFunction_projection {N : ℕ} (f : smoothL2Domain N) (z : UpperHalfPlane) :
    smoothSurfaceFunction f (surfaceProjection N z) = f.val z := rfl

lemma smoothSurfaceFunction_memLp {N : ℕ} (f : smoothL2Domain N) :
    MemLp (smoothSurfaceFunction f) 2 (quotientArea N) := by
  have hm : Measurable (smoothSurfaceFunction f) := measurable_from_quotient.mpr f.property.2.1.continuous.measurable
  apply (memLp_map_measure_iff hm.aestronglyMeasurable measurable_quotient_mk''.aemeasurable).mpr
  exact f.property.2.2

def smoothL2Embedding (N : ℕ) : smoothL2Domain N →ₗ[ℂ] Lp ℂ 2 (quotientArea N) where
  toFun f := (smoothSurfaceFunction_memLp f).toLp (smoothSurfaceFunction f)
  map_add' f h := by
    have he : smoothSurfaceFunction (f + h) = smoothSurfaceFunction f + smoothSurfaceFunction h := by
      funext q
      induction q using Quotient.inductionOn
      rfl
    simpa only [he] using (smoothSurfaceFunction_memLp f).toLp_add (smoothSurfaceFunction_memLp h)
  map_smul' c f := by
    have he : smoothSurfaceFunction (c • f) = c • smoothSurfaceFunction f := by
      funext q
      induction q using Quotient.inductionOn
      rfl
    simpa only [he, RingHom.id_apply] using (smoothSurfaceFunction_memLp f).toLp_const_smul c

lemma smoothL2Embedding_injective (N : ℕ) : Function.Injective (smoothL2Embedding N) := by
  intro f h he
  have hae : smoothSurfaceFunction f =ᵐ[quotientArea N] smoothSurfaceFunction h :=
    ((smoothSurfaceFunction_memLp f).toLp_eq_toLp_iff (smoothSurfaceFunction_memLp h)).mp he
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  have hs := ae_of_ae_map hπ.aemeasurable hae
  apply Subtype.ext
  exact continuous_invariant_eq_of_ae f.property.2.1.continuous h.property.2.1.continuous
    f.property.1 h.property.1 hs

def poincareSmoothL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : smoothL2Domain N :=
  ⟨series N n φ, invariant_effective_of_gamma (series_invariant n φ),
    (fun z => series_coordinate_contDiffAt hN n hφ hb (fun y hy => (hcut y hy).1) z.im_pos),
    memLp_series_fundamentalDomain hN n hφ.continuous hb hcut⟩

lemma dirichletDensity_smooth_invariant {N : ℕ} (f h : smoothL2Domain N)
    (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    dirichletDensity f.val h.val (g • z) = dirichletDensity f.val h.val z := by
  obtain ⟨γ, hγ⟩ := gammaEffectiveProjection_surjective N g
  have he : ∀ w : UpperHalfPlane, γ.val • w = g • w := by
    intro w
    rw [← hγ]
    exact (effectiveProjection_smul γ.val w).symm
  have hff : (fun w => f.val (γ.val • w)) = f.val := funext (fun w => by rw [he, f.property.1])
  have hhh : (fun w => h.val (γ.val • w)) = h.val := funext (fun w => by rw [he, h.property.1])
  have hcov := dirichletDensity_mobius γ.val z
    ((f.property.2.1 (γ.val • z)).differentiableAt (by simp))
    ((h.property.2.1 (γ.val • z)).differentiableAt (by simp))
  rw [hff, hhh, he] at hcov
  exact hcov.symm

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/HorizontalPeriodization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open Set
open scoped ContDiff Topology MatrixGroups

noncomputable section

def horizontalPeriodization (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' k : ℤ, f ((k : ℝ) +ᵥ z)

lemma locallyFinite_horizontal_support (f : UpperHalfPlane → ℂ) {A : ℝ}
    (hcut : ∀ z, f z ≠ 0 → |z.re| ≤ A) :
    LocallyFinite (fun k : ℤ => Function.support (fun z => f ((k : ℝ) +ᵥ z))) := by
  intro z
  let V : Set UpperHalfPlane := {w | |w.re - z.re| < 1}
  have hV : V ∈ 𝓝 z := by
    apply (isOpen_lt ((UpperHalfPlane.continuous_re.sub continuous_const).abs) continuous_const).mem_nhds
    simp
  refine ⟨V, hV, ?_⟩
  apply (Set.finite_Icc (-⌈A + |z.re| + 1⌉) ⌈A + |z.re| + 1⌉).subset
  rintro k ⟨w, hw, hwV⟩
  have hf := hcut ((k : ℝ) +ᵥ w) hw
  rw [UpperHalfPlane.vadd_re] at hf
  have hx : |w.re| ≤ |w.re - z.re| + |z.re| := by
    have hh := abs_add_le (w.re - z.re) z.re
    simpa only [sub_add_cancel] using hh
  have hk : |(k : ℝ)| ≤ A + |z.re| + 1 := by
    have hh := abs_sub ((k : ℝ) + w.re) w.re
    have he : (k : ℝ) + w.re - w.re = (k : ℝ) := by ring
    rw [he] at hh
    change |w.re - z.re| < 1 at hwV
    linarith
  have hb := Int.le_ceil (A + |z.re| + 1)
  have hku : (k : ℝ) ≤ (⌈A + |z.re| + 1⌉ : ℤ) := (le_abs_self _).trans (hk.trans hb)
  have hkl : -((⌈A + |z.re| + 1⌉ : ℤ) : ℝ) ≤ (k : ℝ) := by
    have hlow := (neg_abs_le (k : ℝ)).trans' (neg_le_neg (hk.trans hb))
    exact hlow
  exact ⟨by exact_mod_cast hkl, by exact_mod_cast hku⟩

lemma horizontal_terms_hasFiniteSupport (f : UpperHalfPlane → ℂ) {A : ℝ}
    (hcut : ∀ z, f z ≠ 0 → |z.re| ≤ A) (z : UpperHalfPlane) :
    (fun k : ℤ => f ((k : ℝ) +ᵥ z)).HasFiniteSupport :=
  (locallyFinite_horizontal_support f hcut).point_finite z

lemma horizontalPeriodization_translate (f : UpperHalfPlane → ℂ) (k : ℤ) (z : UpperHalfPlane) :
    horizontalPeriodization f ((k : ℝ) +ᵥ z) = horizontalPeriodization f z := by
  unfold horizontalPeriodization
  have he := (Equiv.addRight k).tsum_eq (fun j : ℤ => f ((j : ℝ) +ᵥ z))
  convert he using 1
  congr 1
  funext j
  simp only [Equiv.coe_addRight, Int.cast_add, add_vadd]

lemma horizontalPeriodization_height_support (f : UpperHalfPlane → ℂ) {b B : ℝ}
    (hcut : ∀ z, f z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) {z : UpperHalfPlane}
    (hz : horizontalPeriodization f z ≠ 0) : b ≤ z.im ∧ z.im ≤ B := by
  by_contra hn
  apply hz
  have hterms (k : ℤ) : f ((k : ℝ) +ᵥ z) = 0 := by
    by_contra hk
    have hh := hcut ((k : ℝ) +ᵥ z) hk
    rw [UpperHalfPlane.vadd_im] at hh
    exact hn hh
  simp only [horizontalPeriodization, hterms, tsum_zero]

lemma CoordinateSmooth.mobius {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f) (g : SL(2, ℤ)) :
    CoordinateSmooth (fun z => f (g • z)) := by
  intro z
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (g : GL (Fin 2) ℝ).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)
  have hg : (0 : ℝ) < (g : GL (Fin 2) ℝ).val.det := by rw [hdet]; norm_num
  have hG : ContDiffAt ℝ ∞ G (z : ℂ) := (UpperHalfPlane.analyticAt_smul hg z).contDiffAt.restrict_scalars ℝ
  have hF : ContDiffAt ℝ ∞ F (G (z : ℂ)) := by
    simpa only [G, UpperHalfPlane.ofComplex_apply] using hf (g • z)
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [F, G, Function.comp_def, UpperHalfPlane.ofComplex_apply]
  rw [he]
  exact hF.comp _ hG

lemma horizontalPeriodization_coordinateSmooth {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f)
    {A : ℝ} (hcut : ∀ z, f z ≠ 0 → |z.re| ≤ A) : CoordinateSmooth (horizontalPeriodization f) := by
  classical
  intro z
  obtain ⟨s, hs⟩ := (locallyFinite_horizontal_support f hcut).exists_finset_support z
  have he : horizontalPeriodization f =ᶠ[𝓝 z] (fun w => ∑ k ∈ s, f ((k : ℝ) +ᵥ w)) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro k hk
    by_contra hn
    exact hk (hw hn)
  have hc : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    have hh := (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) z.im_pos).continuousAt
    change Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
      (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) at hh
    simpa only [UpperHalfPlane.ofComplex_apply] using hh
  apply (ContDiffAt.sum (s := s) (fun k _ => ?_)).congr_of_eventuallyEq (he.comp_tendsto hc)
  have hh := hf.mobius (ModularGroup.T ^ k) z
  simpa only [UpperHalfPlane.modular_T_zpow_smul] using hh

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/InteriorSeed.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open Set
open scoped ContDiff Topology

lemma CoordinateSmooth.of_complex {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    CoordinateSmooth (fun z : UpperHalfPlane => g (z : ℂ)) := by
  intro z
  apply hg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

lemma compact_positive_coordinate_bounds {g : ℂ → ℂ} (hgc : HasCompactSupport g)
    (hpos : ∀ w ∈ tsupport g, 0 < w.im) :
    ∃ A b B : ℝ, 0 < b ∧
      (∀ z : UpperHalfPlane, g (z : ℂ) ≠ 0 → |z.re| ≤ A) ∧
      (∀ z : UpperHalfPlane, g (z : ℂ) ≠ 0 → b ≤ z.im ∧ z.im ≤ B) := by
  by_cases hK : (tsupport g).Nonempty
  · obtain ⟨w, hw, hmin⟩ := hgc.exists_isMinOn hK Complex.continuous_im.continuousOn
    obtain ⟨A, hA⟩ := hgc.bddAbove_image Complex.continuous_re.abs.continuousOn
    obtain ⟨B, hB⟩ := hgc.bddAbove_image Complex.continuous_im.continuousOn
    refine ⟨A, w.im, B, hpos w hw, ?_, ?_⟩
    · intro z hz
      exact hA ⟨(z : ℂ), subset_tsupport g hz, rfl⟩
    · intro z hz
      have hm := subset_tsupport g hz
      exact ⟨hmin hm, hB ⟨(z : ℂ), hm, rfl⟩⟩
  · refine ⟨0, 1, 1, by norm_num, ?_, ?_⟩ <;> intro z hz <;>
      exact False.elim (hK ⟨(z : ℂ), subset_tsupport g hz⟩)

noncomputable def interiorPeriodicSeed (g : ℂ → ℂ) : UpperHalfPlane → ℂ :=
  horizontalPeriodization (fun z => g (z : ℂ))

lemma interiorPeriodicSeed_properties {N : ℕ} {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ complexCongruenceDomain N) :
    CoordinateSmooth (interiorPeriodicSeed g) ∧ Continuous (interiorPeriodicSeed g) ∧
      (∀ (h : effectiveInfinity N) z, interiorPeriodicSeed g (h • z) = interiorPeriodicSeed g z) ∧
      ∃ b B : ℝ, 0 < b ∧
        ∀ z, interiorPeriodicSeed g z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
  have hpos : ∀ w ∈ tsupport g, 0 < w.im := by
    intro w hw
    obtain ⟨z, _, hz⟩ := hgs hw
    rw [← hz]
    exact z.im_pos
  obtain ⟨A, b, B, hb, hA, hB⟩ := compact_positive_coordinate_bounds hgc hpos
  have hs : CoordinateSmooth (interiorPeriodicSeed g) :=
    horizontalPeriodization_coordinateSmooth (CoordinateSmooth.of_complex hg) hA
  refine ⟨hs, hs.continuous, ?_, b, B, hb, ?_⟩
  · intro h z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
    rw [hk]
    exact horizontalPeriodization_translate _ k z
  · intro z hz
    exact horizontalPeriodization_height_support _ hB hz

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ParabolicDecomposition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open Set

lemma infinityTranslation_injective (N : ℕ) : Function.Injective (infinityTranslation N) := by
  intro k l he
  let z : UpperHalfPlane := ⟨Complex.I, by simp⟩
  have hh := congrArg (fun h : effectiveInfinity N => (h • z).re) he
  simp only [infinityTranslation_smul, UpperHalfPlane.vadd_re] at hh
  exact_mod_cast add_right_cancel hh

lemma infinityTranslation_surjective (N : ℕ) : Function.Surjective (infinityTranslation N) := by
  intro h
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro z
  change infinityTranslation N k • z = h • z
  rw [infinityTranslation_smul, hk]

noncomputable def infinityIntegerEquiv (N : ℕ) : ℤ ≃ effectiveInfinity N :=
  Equiv.ofBijective (infinityTranslation N) ⟨infinityTranslation_injective N, infinityTranslation_surjective N⟩

lemma effectiveCusp_class_parabolic_mul {N : ℕ} (h : effectiveInfinity N) (g : effectiveGamma0 N) :
    (Quotient.mk _ ((h : effectiveGamma0 N) * g) : EffectiveCuspCoset N) = Quotient.mk _ g := by
  symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa only [mul_inv_cancel_right] using h.property

noncomputable def parabolicProduct (N : ℕ) (p : CuspCoset N × ℤ) : effectiveGamma0 N :=
  (infinityTranslation N p.2 : effectiveGamma0 N) * cuspRepresentative p.1

lemma parabolicProduct_injective (N : ℕ) : Function.Injective (parabolicProduct N) := by
  rintro ⟨q, k⟩ ⟨r, l⟩ he
  have hh := congrArg (fun g : effectiveGamma0 N => (Quotient.mk _ g : EffectiveCuspCoset N)) he
  change Quotient.mk _ ((infinityTranslation N k : effectiveGamma0 N) * cuspRepresentative q) =
    Quotient.mk _ ((infinityTranslation N l : effectiveGamma0 N) * cuspRepresentative r) at hh
  rw [effectiveCusp_class_parabolic_mul, effectiveCusp_class_parabolic_mul,
    cuspRepresentative_class, cuspRepresentative_class] at hh
  have hqr := effectiveCuspMap_injective hh
  cases hqr
  have hkl : infinityTranslation N k = infinityTranslation N l := by
    apply Subtype.ext
    exact mul_right_cancel he
  exact Prod.ext rfl (infinityTranslation_injective N hkl)

lemma parabolicProduct_surjective (N : ℕ) : Function.Surjective (parabolicProduct N) := by
  intro g
  obtain ⟨q, hq⟩ := effectiveCuspMap_surjective (N := N) (Quotient.mk _ g)
  have hc : (Quotient.mk _ (cuspRepresentative q) : EffectiveCuspCoset N) = Quotient.mk _ g :=
    (cuspRepresentative_class q).trans hq
  have hr : g * (cuspRepresentative q)⁻¹ ∈ effectiveInfinity N :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hc)
  let h : effectiveInfinity N := ⟨g * (cuspRepresentative q)⁻¹, hr⟩
  obtain ⟨k, hk⟩ := infinityTranslation_surjective N h
  refine ⟨(q, k), ?_⟩
  change (infinityTranslation N k : effectiveGamma0 N) * cuspRepresentative q = g
  rw [hk]
  exact inv_mul_cancel_right g (cuspRepresentative q)

noncomputable def parabolicProductEquiv (N : ℕ) : CuspCoset N × ℤ ≃ effectiveGamma0 N :=
  Equiv.ofBijective (parabolicProduct N) ⟨parabolicProduct_injective N, parabolicProduct_surjective N⟩

@[simp] lemma parabolicProduct_smul (N : ℕ) (q : CuspCoset N) (k : ℤ) (z : UpperHalfPlane) :
    parabolicProduct N (q, k) • z = (k : ℝ) +ᵥ (cuspRepresentative q • z) := by
  rw [parabolicProduct, mul_smul]
  exact infinityTranslation_smul N k _

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Multiplicity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open CuspMultiplicity

lemma ncard_height_ge_le {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane)
    {b : ℝ} (hb : 0 < b) :
    ({q : CuspCoset N | b ≤ height q z}.ncard : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
  have hc := Set.ncard_le_ncard_of_injOn (s := {q : CuspCoset N | b ≤ height q z}) row
    (t := primitiveBottomRows z.re z.im b N)
    (fun q hq => ⟨(row_properties q).1, (row_properties q).2.1,
      (row_properties q).2.2, hq⟩) row_injective.injOn
    (finite_primitiveBottomRows z.re z.im_pos hb hN)
  exact le_trans (by exact_mod_cast hc) (ncard_primitiveBottomRows_le z.re z.im_pos hb hN)

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/PoincareBound/Periodization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped Pointwise ENNReal
open scoped Classical

def periodization (N : ℕ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : CuspCoset N, F (cuspRepresentative q • z)

theorem representative_height {N : ℕ} (q : CuspCoset N) (z : UpperHalfPlane) :
    (cuspRepresentative q • z).im = height q z := by
  have he : mkCoset (representative q) = q := Quotient.out_eq q
  calc
    _ = ((representative q).val • z).im := by rw [cuspRepresentative_smul]
    _ = height (mkCoset (representative q)) z := (height_mk _ z).symm
    _ = _ := congrArg (fun r => height r z) he

theorem lintegral_periodization {N : ℕ} (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hperiodic : ∀ (g : effectiveInfinity N) z, F (g • z) = F z) :
    (∫⁻ z in congruenceDomain N, ∑' q : CuspCoset N, F (cuspRepresentative q • z)) =
      ∫⁻ z in standardStrip, F z := by
  have hmeas (q : CuspCoset N) : AEMeasurable (fun z => F (cuspRepresentative q • z))
      (volume.restrict (congruenceDomain N)) :=
    (hF.comp (measurable_const_smul (cuspRepresentative q))).aemeasurable
  rw [lintegral_tsum hmeas]
  calc
    _ = ∑' q : CuspCoset N, ∫⁻ z in cuspRepresentative q • congruenceDomain N, F z := by
      apply tsum_congr
      intro q
      have h := (measurePreserving_smul (cuspRepresentative q) volume).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) F (congruenceDomain N)
      rwa [Set.image_smul] at h
    _ = ∫⁻ z in unfoldedDomain N, F z := by
      exact (lintegral_iUnion (fun q => ((isOpen_congruenceDomain N).smul (cuspRepresentative q)).measurableSet)
        (unfoldedDomain_pieces_disjoint N) F).symm
    _ = _ := (isFundamentalDomain_unfoldedDomain N).setLIntegral_eq
      (isFundamentalDomain_standardStrip N) F hperiodic

theorem periodization_norm_sq_le {N : ℕ} (hN : 0 < N) (F : UpperHalfPlane → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (z : UpperHalfPlane) :
    ENNReal.ofReal (‖periodization N F z‖ ^ 2) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∑' q : CuspCoset N, ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2) := by
  let hs := finite_height_ge hN z hb
  let s := hs.toFinset
  have hz : ∀ q ∉ s, F (cuspRepresentative q • z) = 0 := by
    intro q hq
    by_contra hne
    apply hq
    apply hs.mem_toFinset.mpr
    change b ≤ height q z
    rw [← representative_height]
    exact hcut _ hne
  have hsum : periodization N F z = ∑ q ∈ s, F (cuspRepresentative q • z) := tsum_eq_sum hz
  have hsquares : (∑' q : CuspCoset N, ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2)) =
      ∑ q ∈ s, ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2) := by
    apply tsum_eq_sum
    intro q hq
    simp only [hz q hq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero]
  have hcard : (s.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
    simpa only [s, ← Set.ncard_eq_toFinset_card _ hs] using ncard_height_ge_le hN z hb
  have hreal : ‖periodization N F z‖ ^ 2 ≤
      (s.card : ℝ) * ∑ q ∈ s, ‖F (cuspRepresentative q • z)‖ ^ 2 := by
    rw [hsum]
    calc
      _ ≤ (∑ q ∈ s, ‖F (cuspRepresentative q • z)‖) ^ 2 := by
        have hn := norm_sum_le s (fun q => F (cuspRepresentative q • z))
        have hnonneg : 0 ≤ ∑ q ∈ s, ‖F (cuspRepresentative q • z)‖ :=
          sum_nonneg (fun q _ => norm_nonneg (F (cuspRepresentative q • z)))
        nlinarith [norm_nonneg (∑ q ∈ s, F (cuspRepresentative q • z))]
      _ ≤ _ := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
          (fun q => ‖F (cuspRepresentative q • z)‖)
  rw [hsquares]
  calc
    _ ≤ ENNReal.ofReal ((s.card : ℝ) * ∑ q ∈ s, ‖F (cuspRepresentative q • z)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (s.card : ℝ) * ∑ q ∈ s,
        ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun q hq => sq_nonneg _)]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hcard) le_rfl

theorem periodization_lintegral_sq_le {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : Measurable F) (hperiodic : ∀ (g : effectiveInfinity N) z, F (g • z) = F z)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) :
    (∫⁻ z in congruenceDomain N, ENNReal.ofReal (‖periodization N F z‖ ^ 2)) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in standardStrip, ENNReal.ofReal (‖F z‖ ^ 2) := by
  calc
    _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∑' q : CuspCoset N, ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2) :=
      lintegral_mono (periodization_norm_sq_le hN F hb hcut)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_periodization _ ((hF.norm.pow_const 2).ennreal_ofReal)]
      intro g z
      rw [hperiodic]

end

end Erdos287.PoincareBound
end
end

-- Source: Erdos287/MaassPoincare/InteriorPeriodization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open Set
open scoped ContDiff Topology

lemma fullOrbit_support_subsingleton {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hcut : ∀ z, f z ≠ 0 → z ∈ congruenceDomain N) (z : UpperHalfPlane) :
    (Function.support (fun h : effectiveGamma0 N => f (h • z))).Subsingleton := by
  intro h hh k hk
  have hhD := hcut (h • z) hh
  have hkD := hcut (k • z) hk
  have he := congruenceDomain_unique (h * k⁻¹) (k • z) hkD
    (by simpa only [mul_smul, inv_smul_smul] using hhD)
  have hm := congrArg (fun g : effectiveGamma0 N => g * k) he
  simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using hm

lemma periodization_horizontal_eq_fullOrbit {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hcut : ∀ z, f z ≠ 0 → z ∈ congruenceDomain N) (z : UpperHalfPlane) :
    PoincareBound.periodization N (horizontalPeriodization f) z =
      ∑' h : effectiveGamma0 N, f (h • z) := by
  have hsub := fullOrbit_support_subsingleton f hcut z
  have hp : (Function.support (fun p : CuspCoset N × ℤ => f (parabolicProduct N p • z))).Subsingleton := by
    intro p hp q hq
    exact parabolicProduct_injective N (hsub hp hq)
  have hs : Summable (fun p : CuspCoset N × ℤ => f (parabolicProduct N p • z)) :=
    summable_of_hasFiniteSupport hp.finite
  calc
    PoincareBound.periodization N (horizontalPeriodization f) z =
        ∑' q : CuspCoset N, ∑' k : ℤ, f (parabolicProduct N (q, k) • z) := by
      unfold PoincareBound.periodization horizontalPeriodization
      simp_rw [parabolicProduct_smul]
    _ = ∑' p : CuspCoset N × ℤ, f (parabolicProduct N p • z) := hs.tsum_prod.symm
    _ = _ := (parabolicProductEquiv N).tsum_eq (fun h => f (h • z))

lemma periodization_horizontal_eq_on_fundamentalDomain {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hcut : ∀ z, f z ≠ 0 → z ∈ congruenceDomain N) {z : UpperHalfPlane} (hz : z ∈ congruenceDomain N) :
    PoincareBound.periodization N (horizontalPeriodization f) z = f z := by
  rw [periodization_horizontal_eq_fullOrbit f hcut z]
  rw [tsum_eq_single (1 : effectiveGamma0 N)]
  · simp only [one_smul]
  · intro h hh
    by_contra hn
    exact hh (congruenceDomain_unique h z hz (hcut (h • z) hn))

lemma periodization_horizontal_invariant {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hcut : ∀ z, f z ≠ 0 → z ∈ congruenceDomain N)
    (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    PoincareBound.periodization N (horizontalPeriodization f) (g • z) =
      PoincareBound.periodization N (horizontalPeriodization f) z := by
  rw [periodization_horizontal_eq_fullOrbit f hcut, periodization_horizontal_eq_fullOrbit f hcut]
  convert (Equiv.mulRight g).tsum_eq (fun h : effectiveGamma0 N => f (h • z)) using 1
  simp only [Equiv.coe_mulRight, mul_smul]

lemma periodization_coordinateSmooth {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) :
    CoordinateSmooth (PoincareBound.periodization N F) := by
  classical
  have hlocal : LocallyFinite (fun q : CuspCoset N => Function.support (fun z => F (cuspRepresentative q • z))) := by
    apply (locallyFinite_height_ge hN hb).subset
    intro q z hz
    change b ≤ height q z
    rw [← PoincareBound.representative_height]
    exact hcut _ hz
  intro z
  obtain ⟨s, hs⟩ := hlocal.exists_finset_support z
  have he : PoincareBound.periodization N F =ᶠ[𝓝 z]
      (fun w => ∑ q ∈ s, F (cuspRepresentative q • w)) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro q hq
    by_contra hn
    exact hq (hw hn)
  have hc : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    have hh := (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) z.im_pos).continuousAt
    change Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
      (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) at hh
    simpa only [UpperHalfPlane.ofComplex_apply] using hh
  apply (ContDiffAt.sum (s := s) (fun q _ => ?_)).congr_of_eventuallyEq (he.comp_tendsto hc)
  have hh := hF.mobius (representative q).val z
  simpa only [cuspRepresentative_smul] using hh

lemma interiorPeriodization_properties {N : ℕ} (hN : 0 < N) {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ complexCongruenceDomain N) :
    CoordinateSmooth (PoincareBound.periodization N (interiorPeriodicSeed g)) ∧
      (∀ (h : effectiveGamma0 N) z,
        PoincareBound.periodization N (interiorPeriodicSeed g) (h • z) =
          PoincareBound.periodization N (interiorPeriodicSeed g) z) ∧
      ∀ z ∈ congruenceDomain N,
        PoincareBound.periodization N (interiorPeriodicSeed g) z = g (z : ℂ) := by
  obtain ⟨hsm, _, _, b, B, hb, hcut⟩ := interiorPeriodicSeed_properties hgc hg hgs
  have hD : ∀ z : UpperHalfPlane, g (z : ℂ) ≠ 0 → z ∈ congruenceDomain N := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hgs (subset_tsupport g hz)
    have hh : w = z := UpperHalfPlane.ext he
    rwa [hh] at hw
  exact ⟨periodization_coordinateSmooth hN hsm hb (fun z hz => (hcut z hz).1),
    periodization_horizontal_invariant _ hD,
    fun z hz => periodization_horizontal_eq_on_fundamentalDomain _ hD hz⟩

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/PoincareBound/Fourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped ComplexConjugate
open scoped Classical

def fourierPolynomial (I : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ I, a n * phase n x

theorem integral_phase_pair (n m : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, phase n x * conj (phase m x)) = if n = m then 1 else 0 := by
  simp_rw [phase_conj, phase_mul]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_phase]
  by_cases hnm : n = m
  · simp [hnm]
  · have hne : n + -m ≠ 0 := by omega
    simp [hnm, hne]

theorem integral_fourierPolynomial_mul_conj (I : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in Ico (0 : ℝ) 1, fourierPolynomial I a x * conj (fourierPolynomial I a x)) =
      ∑ n ∈ I, a n * conj (a n) := by
  have hc (n m : ℤ) : Continuous (fun x : ℝ =>
      (a n * conj (a m)) * (phase n x * conj (phase m x))) :=
    continuous_const.mul ((phase_continuous n).mul (Complex.continuous_conj.comp (phase_continuous m)))
  have hi (n m : ℤ) : IntegrableOn (fun x : ℝ =>
      (a n * conj (a m)) * (phase n x * conj (phase m x))) (Ico (0 : ℝ) 1) :=
    ((hc n m).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have heq (x : ℝ) : fourierPolynomial I a x * conj (fourierPolynomial I a x) =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (a m)) * (phase n x * conj (phase m x)) := by
    simp only [fourierPolynomial, map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro m hm
    ring
  simp_rw [heq]
  rw [integral_finsetSum I (fun n _ => integrable_finsetSum I (fun m _ => hi n m))]
  apply sum_congr rfl
  intro n hn
  rw [integral_finsetSum I (fun m _ => hi n m)]
  simp_rw [integral_const_mul, integral_phase_pair]
  rw [sum_eq_single n]
  · simp
  · intro m hm hmn
    simp [Ne.symm hmn]
  · exact fun h => (h hn).elim

theorem integral_fourierPolynomial_norm_sq (I : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in Ico (0 : ℝ) 1, ‖fourierPolynomial I a x‖ ^ 2) = ∑ n ∈ I, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ x in Ico (0 : ℝ) 1, fourierPolynomial I a x * conj (fourierPolynomial I a x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Complex.mul_conj', Complex.ofReal_pow]
    _ = ∑ n ∈ I, a n * conj (a n) := integral_fourierPolynomial_mul_conj I a
    _ = _ := by
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro n hn
      rw [Complex.mul_conj', Complex.ofReal_pow]

def seedCombination (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ n ∈ I, a n * seed n (φ n) z

theorem seedCombination_horocycle (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    seedCombination I a φ (UpperHalfPlane.ofComplex ⟨x, y⟩) =
      fourierPolynomial I (fun n => a n * φ n y) x := by
  unfold seedCombination fourierPolynomial
  apply sum_congr rfl
  intro n hn
  rw [seed_ofComplex_horocycle n (φ n) hy]
  exact (mul_assoc _ _ _).symm

theorem integral_seedCombination_horizontal_sq (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, ‖seedCombination I a φ (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2) =
      ∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2 := by
  simp_rw [seedCombination_horocycle I a φ hy]
  rw [integral_fourierPolynomial_norm_sq]
  apply sum_congr rfl
  intro n hn
  rw [norm_mul, mul_pow]

end

end Erdos287.PoincareBound
end
end

-- Source: Erdos287/PoincareBound/Synthesis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped ENNReal ComplexConjugate
open scoped Classical

def seriesCombination (N : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (z : UpperHalfPlane) : ℂ := ∑ n ∈ I, a n * series N n (φ n) z

theorem seedCombination_continuous (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (hφ : ∀ n ∈ I, Continuous (φ n)) : Continuous (seedCombination I a φ) :=
  continuous_finsetSum I (fun n hn => continuous_const.mul (seed_continuous n (hφ n hn)))

theorem seedCombination_heightSupport (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    {b B : ℝ} (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B)
    (z : UpperHalfPlane) (hz : seedCombination I a φ z ≠ 0) : b ≤ z.im ∧ z.im ≤ B := by
  obtain ⟨n, hn, hterm⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hφnz : φ n z.im ≠ 0 := by
    intro hzero
    exact hterm (by simp only [seed, hzero, zero_mul, mul_zero])
  exact hcut n hn z.im hφnz

theorem seedCombination_periodic {N : ℕ} (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (g : effectiveInfinity N) (z : UpperHalfPlane) :
    seedCombination I a φ (g • z) = seedCombination I a φ z := by
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
  unfold seedCombination
  apply sum_congr rfl
  intro n hn
  rw [hk, seed_translate]

theorem seriesCombination_eq_periodization {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    seriesCombination N I a φ z = periodization N (seedCombination I a φ) z := by
  symm
  unfold periodization seedCombination
  have ht (q : CuspCoset N) (n : ℤ) :
      seed n (φ n) (cuspRepresentative q • z) = term n (φ n) q z := by
    rw [cuspRepresentative_smul, term_representative]
  simp_rw [ht]
  rw [Summable.tsum_finsetSum (s := I) (fun n hn =>
    (summable_term hN n (φ n) hb (hcut n hn) z).mul_left (a n))]
  simp_rw [tsum_mul_left]
  rfl

theorem integrableOn_standardStrip_of_heightSupport {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    IntegrableOn F standardStrip := by
  have hbox : IntegrableOn F (heightBox b B) :=
    hF.continuousOn.integrableOn_compact (isCompact_heightBox hb B)
  apply hbox.of_forall_sdiff_eq_zero measurableSet_standardStrip
  intro z hz
  by_contra hne
  exact hz.2 ⟨⟨hz.1.1, hz.1.2.le⟩, hcut z hne⟩

theorem integrableOn_seedCombination_sq (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (hφ : ∀ n ∈ I, Continuous (φ n)) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => ((‖seedCombination I a φ z‖ ^ 2 : ℝ) : ℂ)) standardStrip := by
  apply integrableOn_standardStrip_of_heightSupport
    (Complex.continuous_ofReal.comp ((seedCombination_continuous I a φ hφ).norm.pow 2)) hb
  intro z hz
  apply seedCombination_heightSupport I a φ hcut z
  intro hzero
  apply hz
  change ((‖seedCombination I a φ z‖ ^ 2 : ℝ) : ℂ) = 0
  simp [hzero]

theorem integrableOn_seriesCombination_sq {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => ‖seriesCombination N I a φ z‖ ^ 2) (congruenceDomain N) := by
  have hm : MemLp (seriesCombination N I a φ) 2 (volume.restrict (congruenceDomain N)) :=
    memLp_finsetSum I (fun n hn =>
      (memLp_series_fundamentalDomain hN n (hφ n hn) hb (hcut n hn)).const_mul (a n))
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem seriesCombination_integral_norm_sq_le {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in congruenceDomain N, ‖seriesCombination N I a φ z‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in standardStrip, ‖seedCombination I a φ z‖ ^ 2 := by
  have hseedc := seedCombination_continuous I a φ hφ
  have hs := periodization_lintegral_sq_le hN hseedc.measurable
    (seedCombination_periodic I a φ) hb (fun z hz => (seedCombination_heightSupport I a φ hcut z hz).1)
  have hpeq : periodization N (seedCombination I a φ) = seriesCombination N I a φ :=
    funext (fun z => (seriesCombination_eq_periodization hN I a φ hb
      (fun n hn y hy => (hcut n hn y hy).1) z).symm)
  rw [hpeq] at hs
  have hleft := integrableOn_seriesCombination_sq hN I a φ hφ hb hcut
  have hright : IntegrableOn (fun z => ‖seedCombination I a φ z‖ ^ 2) standardStrip := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
      (integrableOn_seedCombination_sq I a φ hφ hb hcut).re
  rw [← ofReal_integral_eq_lintegral_ofReal hleft (Filter.Eventually.of_forall (fun z => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hright (Filter.Eventually.of_forall (fun z => sq_nonneg _))] at hs
  have hK : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hK] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (integral_nonneg (fun z => sq_nonneg _)))).mp hs

theorem seedCombination_integral_norm_sq (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (hφ : ∀ n ∈ I, Continuous (φ n)) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, ‖seedCombination I a φ z‖ ^ 2) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  rw [integral_standardStrip_eq_iterated (integrableOn_seedCombination_sq I a φ hφ hb hcut)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [integral_smul, integral_complex_ofReal, integral_seedCombination_horizontal_sq I a φ hy]
  simp only [Complex.real_smul, Complex.ofReal_mul]

theorem seriesCombination_synthesis_bound {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in congruenceDomain N, ‖seriesCombination N I a φ z‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2) := by
  rw [← seedCombination_integral_norm_sq I a φ hφ hb hcut]
  exact seriesCombination_integral_norm_sq_le hN I a φ hφ hb hcut

end

end Erdos287.PoincareBound
end
end

-- Source: Erdos287/PoincareBound/Hilbert.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped ENNReal InnerProductSpace
open scoped Classical

def surfaceCombination (N : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (u : CongruenceSurface N) : ℂ := ∑ n ∈ I, a n * seriesOnSurface N n (φ n) u

theorem memLp_surfaceCombination {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    MemLp (surfaceCombination N I a φ) 2 (quotientArea N) :=
  memLp_finsetSum I (fun n hn =>
    (memLp_seriesOnSurface hN n (hφ n hn) hb (hcut n hn)).const_mul (a n))

def combinationL2 {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Lp ℂ 2 (quotientArea N) :=
  (memLp_surfaceCombination hN I a φ hφ hb hcut).toLp (surfaceCombination N I a φ)

theorem l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

theorem combinationL2_norm_sq_eq {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖combinationL2 hN I a φ hφ hb hcut‖ ^ 2 =
      ∫ z in congruenceDomain N, ‖seriesCombination N I a φ z‖ ^ 2 := by
  have hm : Measurable (surfaceCombination N I a φ) :=
    Finset.measurable_fun_sum I (fun n hn => measurable_const.mul
      (measurable_seriesOnSurface hN n (hφ n hn) hb (fun y hy => (hcut n hn y hy).1)))
  rw [l2_norm_sq_eq_integral]
  calc
    _ = ∫ u : CongruenceSurface N, ‖surfaceCombination N I a φ u‖ ^ 2 ∂quotientArea N := by
      apply integral_congr_ae
      filter_upwards [(memLp_surfaceCombination hN I a φ hφ hb hcut).coeFn_toLp] with u hu
      change (combinationL2 hN I a φ hφ hb hcut) u = surfaceCombination N I a φ u at hu
      rw [hu]
    _ = _ := by
      have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
      rw [quotientArea, integral_map hπ.aemeasurable
        (hm.norm.pow_const 2).aestronglyMeasurable]
      rfl

theorem combinationL2_synthesis_bound {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖combinationL2 hN I a φ hφ hb hcut‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2) := by
  rw [combinationL2_norm_sq_eq]
  exact seriesCombination_synthesis_bound hN I a φ hφ hb hcut

end

end Erdos287.PoincareBound
end
end

-- Source: Erdos287/HolomorphicSieve/Area.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ENNReal Pointwise

def cuspRectangle (a c b : ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ Icc a c ∧ b ≤ z.im}

lemma measurableSet_cuspRectangle (a c b : ℝ) : MeasurableSet (cuspRectangle a c b) :=
  (measurableSet_Icc.preimage UpperHalfPlane.continuous_re.measurable).inter
    (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet

lemma integrableOn_one_cuspRectangle (a c : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun _ : UpperHalfPlane => (1 : ℂ)) (cuspRectangle a c b) := by
  apply (integrableOn_hyperbolic_iff_complex _ _ (measurableSet_cuspRectangle a c b)).mpr
  have he : UpperHalfPlane.coe '' cuspRectangle a c b =
      Complex.measurableEquivRealProd ⁻¹' (Icc a c ×ˢ Ici b) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hw
      exact ⟨⟨w, hb.trans_le hw.2⟩, hw, rfl⟩
  rw [he]
  have hi : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ici b) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by norm_num) hb)
  have hic : IntegrableOn (fun y : ℝ => ((1 / y ^ 2 : ℝ) : ℂ)) (Ici b) := by
    change Integrable (fun y : ℝ => ((1 / y ^ 2 : ℝ) : ℂ)) (volume.restrict (Ici b))
    convert Complex.ofRealCLM.integrable_comp hi using 1
    funext y
    simp only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, one_div, Complex.ofRealCLM_apply]
  have hx : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Icc a c) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have hp := hx.mul_prod hic
  simp only [one_mul] at hp
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp
  have heF : complexAreaIntegrand (fun _ => (1 : ℂ)) =
      (fun p : ℝ × ℝ => ((1 / p.2 ^ 2 : ℝ) : ℂ)) ∘ Complex.measurableEquivRealProd := by
    funext w
    simp only [Function.comp_apply, complexAreaIntegrand, Complex.real_smul, mul_one]
    rfl
  rw [heF]
  exact (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hp

lemma volume_cuspRectangle_lt_top (a c : ℝ) {b : ℝ} (hb : 0 < b) :
    volume (cuspRectangle a c b) < ⊤ := by
  have hi := integrableOn_one_cuspRectangle a c hb
  have hf := (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℂ) ≠ 0)).mp hi
  exact (by simpa only [Measure.restrict_apply_univ] using hf.measure_univ_lt_top)

lemma volume_fdo_lt_top : volume ModularGroup.fdo < ⊤ := by
  apply (measure_mono (t := cuspRectangle (-1 / 2) (1 / 2) (1 / 2)) ?_).trans_lt
    (volume_cuspRectangle_lt_top _ _ (by norm_num))
  intro z hz
  have hre := abs_lt.mp hz.2
  have him := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
  exact ⟨⟨by linarith [hre.1], hre.2.le⟩, by nlinarith [z.im_pos]⟩

lemma volume_congruenceDomain_lt_top (N : ℕ) [NeZero N] :
    volume (congruenceDomain N) < ⊤ := by
  classical
  let := Fintype.ofFinite (CongruenceCoset N)
  apply (measure_iUnion_le _).trans_lt
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro q hq
  rw [measure_smul]
  exact volume_fdo_lt_top

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/HolomorphicSieve/Weighted.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory MaassPoincare UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

abbrev Forms (N k : ℕ) :=
  CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)

def weighted (k : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * f z

lemma weighted_continuous (k : ℕ) {f : UpperHalfPlane → ℂ} (hf : Continuous f) :
    Continuous (weighted k f) := by
  unfold weighted
  fun_prop (disch := simp [UpperHalfPlane.im_ne_zero])

lemma weighted_add (k : ℕ) (f g : UpperHalfPlane → ℂ) : weighted k (f + g) = weighted k f + weighted k g := by
  funext z
  simp only [weighted, Pi.add_apply, mul_add]

lemma weighted_smul (k : ℕ) (c : ℂ) (f : UpperHalfPlane → ℂ) :
    weighted k (c • f) = c • weighted k f := by
  funext z
  simp only [weighted, Pi.smul_apply, smul_eq_mul]
  ring

lemma halfPower_square (k : ℕ) (y : ℝ) (hy : 0 < y) : (y ^ ((k : ℝ) / 2)) ^ 2 = y ^ k := by
  rw [← Real.rpow_mul_natCast hy.le]
  norm_num only [Nat.cast_ofNat]
  have he : (k : ℝ) / 2 * (2 : ℝ) = k := by ring
  rw [he, Real.rpow_natCast]

lemma weighted_inner (k : ℕ) (f g : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    inner ℂ (weighted k f z) (weighted k g z) = petersson (k : ℤ) f g z := by
  calc
    _ = (((z.im ^ ((k : ℝ) / 2)) ^ 2 : ℝ) : ℂ) * (conj (f z) * g z) := by
      simp only [weighted, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    _ = _ := by
      rw [halfPower_square k z.im z.im_pos]
      simp only [petersson, zpow_natCast, Complex.ofReal_pow]
      ring

lemma weighted_norm_sq (k : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    ‖weighted k f z‖ ^ 2 = (petersson (k : ℤ) f f z).re := by
  rw [← weighted_inner]
  simpa only [RCLike.re_to_complex] using
    (norm_sq_eq_re_inner (𝕜 := ℂ) (weighted k f z))

lemma norm_weighted_sq (k : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    ‖weighted k f z‖ ^ 2 = z.im ^ k * ‖f z‖ ^ 2 := by
  rw [weighted, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos z.im_pos _), halfPower_square k z.im z.im_pos]

lemma weighted_norm_sq_gamma {N k : ℕ} (f : Forms N k) (g : CongruenceSubgroup.Gamma0 N)
    (z : UpperHalfPlane) : ‖weighted k f (g.val • z)‖ ^ 2 = ‖weighted k f z‖ ^ 2 := by
  have hmem : (g.val : GL (Fin 2) ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨g.val, g.property, rfl⟩
  have hh := SlashInvariantFormClass.petersson_smul (f := f) (f' := f) (τ := z) hmem
  rw [weighted_norm_sq, weighted_norm_sq]
  exact congrArg Complex.re hh

lemma weighted_norm_sq_invariant {N k : ℕ} (f : Forms N k) (g : effectiveGamma0 N)
    (z : UpperHalfPlane) : ‖weighted k f (g • z)‖ ^ 2 = ‖weighted k f z‖ ^ 2 := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective N g
  rw [gammaEffectiveProjection_smul]
  exact weighted_norm_sq_gamma f γ z

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/MaassPoincare/HeightEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma iteratedDeriv_two_eq (φ : ℝ → ℂ) : iteratedDeriv 2 φ = deriv (deriv φ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

end Erdos287.MaassPoincare
end
end

