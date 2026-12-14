import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EisensteinRing

/- Character.Basic -/
section

open HeathBrown2001

noncomputable section

namespace CubicTrace

theorem norm_mod_three_of_primary {z : EisInt} (h : z.IsPrimary) :
    z.norm % 3 = 1 := by
  have ha : z.a ≡ 1 [ZMOD 3] := h.1
  have hb : z.b ≡ 0 [ZMOD 3] := h.2
  exact (((ha.pow 2).sub (ha.mul hb)).add (hb.pow 2)).eq.trans (by decide)

theorem exists_unit_mul_primary {z : EisInt} (h : z.norm % 3 ≠ 0) :
    ∃ u : EisInt, IsUnit u ∧ (u * z).IsPrimary := by
  have hs : (z.a + z.b) % 3 ≠ 0 := by
    intro hz
    have hh : z.a + z.b ≡ 0 [ZMOD 3] := hz
    apply h
    rw [EisInt.norm, show z.a ^ 2 - z.a * z.b + z.b ^ 2 =
      (z.a + z.b) ^ 2 - 3 * (z.a * z.b) by ring, Int.sub_mul_emod_self_left]
    exact (hh.pow 2).eq.trans (by decide)
  have cases : z.a % 3 = 1 ∧ z.b % 3 = 0 ∨
      z.a % 3 = 2 ∧ z.b % 3 = 0 ∨
      z.a % 3 = 0 ∧ z.b % 3 = 1 ∨
      z.a % 3 = 0 ∧ z.b % 3 = 2 ∨
      z.a % 3 = 1 ∧ z.b % 3 = 1 ∨
      z.a % 3 = 2 ∧ z.b % 3 = 2 := by omega
  rcases cases with h₁ | h₂ | h₃ | h₄ | h₅ | h₆
  · exact ⟨1, isUnit_one, by rw [one_mul]; exact h₁⟩
  · refine ⟨⟨-1, 0⟩, (EisInt.isUnit_iff_norm_eq_one _).mpr (by decide), ?_⟩
    simp [EisInt.IsPrimary]
    omega
  · refine ⟨⟨-1, -1⟩, (EisInt.isUnit_iff_norm_eq_one _).mpr (by decide), ?_⟩
    simp [EisInt.IsPrimary]
    omega
  · refine ⟨⟨1, 1⟩, (EisInt.isUnit_iff_norm_eq_one _).mpr (by decide), ?_⟩
    simp [EisInt.IsPrimary]
    omega
  · refine ⟨⟨0, -1⟩, (EisInt.isUnit_iff_norm_eq_one _).mpr (by decide), ?_⟩
    simp [EisInt.IsPrimary]
    omega
  · refine ⟨⟨0, 1⟩, (EisInt.isUnit_iff_norm_eq_one _).mpr (by decide), ?_⟩
    simp [EisInt.IsPrimary]
    omega

def eisCharValue (z : EisInt) : ℂ :=
  if h : z.norm % 3 ≠ 0 then
    EisInt.chi3 ((Classical.choose (exists_unit_mul_primary h)) * z)
  else 0

theorem eisCharValue_at_primary_unit {z u : EisInt} (hu : IsUnit u)
    (hp : (u * z).IsPrimary) : eisCharValue z = (u * z).chi3 := by
  have hn := norm_mod_three_of_primary hp
  rw [EisInt.norm_mul, (EisInt.isUnit_iff_norm_eq_one u).mp hu, one_mul] at hn
  have h : z.norm % 3 ≠ 0 := by omega
  rw [eisCharValue, dite_eq_left h]
  let v := Classical.choose (exists_unit_mul_primary h)
  have hv : IsUnit v ∧ (v * z).IsPrimary :=
    Classical.choose_spec (exists_unit_mul_primary h)
  obtain ⟨w, rfl⟩ := hu
  have he : v * z = v * (↑w⁻¹ : EisInt) * (↑w * z) := by
    rw [mul_assoc, ← mul_assoc (↑w⁻¹ : EisInt), Units.inv_mul, one_mul]
  have eq := EisInt.eq_of_isPrimary_of_unit_mul hv.2 hp
    (hv.1.mul w⁻¹.isUnit) he
  exact congrArg EisInt.chi3 eq

theorem eisCharValue_primary {z : EisInt} (hz : z.IsPrimary) :
    eisCharValue z = z.chi3 := by
  simpa only [one_mul] using
    eisCharValue_at_primary_unit (z := z) isUnit_one (by simpa only [one_mul])

theorem eisCharValue_zero_of_three {z : EisInt} (hz : 3 ∣ z.norm) :
    eisCharValue z = 0 := by
  rw [eisCharValue, dite_eq_right (not_not.mpr (Int.emod_eq_zero_of_dvd hz))]

theorem eisCharValue_unit {u : EisInt} (hu : IsUnit u) :
    eisCharValue u = 1 := by
  obtain ⟨w, rfl⟩ := hu
  have h : ((↑w⁻¹ : EisInt) * ↑w).IsPrimary := by
    rw [Units.inv_mul]
    exact EisInt.isPrimary_one
  rw [eisCharValue_at_primary_unit w⁻¹.isUnit h, Units.inv_mul, EisInt.chi3,
    ite_eq_left EisInt.isPrimary_one, EisInt.chi3Mod2_one]

theorem eisCharValue_mul (x y : EisInt) :
    eisCharValue (x * y) = eisCharValue x * eisCharValue y := by
  by_cases hx : x.norm % 3 = 0
  · have hd := Int.dvd_of_emod_eq_zero hx
    rw [eisCharValue_zero_of_three hd, zero_mul]
    apply eisCharValue_zero_of_three
    rw [EisInt.norm_mul]
    exact dvd_mul_of_dvd_left hd _
  by_cases hy : y.norm % 3 = 0
  · have hd := Int.dvd_of_emod_eq_zero hy
    rw [eisCharValue_zero_of_three hd, mul_zero]
    apply eisCharValue_zero_of_three
    rw [EisInt.norm_mul]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨u, hu, hux⟩ := exists_unit_mul_primary hx
  obtain ⟨v, hv, hvy⟩ := exists_unit_mul_primary hy
  have hm : u * v * (x * y) = u * x * (v * y) := by ring
  have hp : (u * v * (x * y)).IsPrimary := by
    rw [hm]
    exact EisInt.isPrimary_mul hux hvy
  rw [eisCharValue_at_primary_unit (hu.mul hv) hp, hm, eisCharValue_at_primary_unit hu hux,
    eisCharValue_at_primary_unit hv hvy, EisInt.chi3_mul_of_isPrimary hux hvy]

def eisChar : EisInt →*₀ ℂ where
  toFun := eisCharValue
  map_zero' := eisCharValue_zero_of_three (by simp)
  map_one' := eisCharValue_unit isUnit_one
  map_mul' := eisCharValue_mul

theorem eisChar_associated {x y : EisInt} (h : Associated x y) : eisChar x = eisChar y := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul, show eisChar u = 1 from eisCharValue_unit u.isUnit, mul_one]

theorem norm_chi3Mod2_le (z : EisInt) : ‖z.chi3Mod2‖ ≤ 1 := by
  unfold EisInt.chi3Mod2
  rcases Int.emod_two_eq_zero_or_one z.a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one z.b with hb | hb <;>
    simp only [ha, hb] <;> norm_num [norm_pow, EisInt.norm_zeta3]

theorem norm_eisChar_le (z : EisInt) : ‖eisChar z‖ ≤ 1 := by
  change ‖eisCharValue z‖ ≤ 1
  by_cases hz : z.norm % 3 = 0
  · rw [eisCharValue_zero_of_three (Int.dvd_of_emod_eq_zero hz), norm_zero]
    exact zero_le_one
  obtain ⟨u, hu, hp⟩ := exists_unit_mul_primary hz
  rw [eisCharValue_at_primary_unit hu hp, EisInt.chi3, ite_eq_left hp]
  exact norm_chi3Mod2_le _

private theorem eisChar_periodic_aux {x y : EisInt} (h : (6 : EisInt) ∣ x - y)
    (hx : x.norm % 3 ≠ 0) : eisCharValue x = eisCharValue y := by
  obtain ⟨u, hu, hp⟩ := exists_unit_mul_primary hx
  obtain ⟨w, hw⟩ := h
  have he : u * x - u * y = 6 * (u * w) := by rw [← mul_sub, hw]; ring
  have ha := congrArg EisInt.a he
  have hb := congrArg EisInt.b he
  have h6 : (6 : EisInt).a = 6 := by decide
  have h6' : (6 : EisInt).b = 0 := by decide
  rw [EisInt.sub_a, EisInt.mul_a 6, h6, h6', zero_mul, sub_zero] at ha
  rw [EisInt.sub_b, EisInt.mul_b 6, h6, h6', zero_mul, zero_mul, add_zero, sub_zero] at hb
  have hy : (u * y).IsPrimary := by
    have h₁ := hp.1
    have h₂ := hp.2
    constructor <;> omega
  rw [eisCharValue_at_primary_unit hu hp, eisCharValue_at_primary_unit hu hy,
    EisInt.chi3, EisInt.chi3, ite_eq_left hp, ite_eq_left hy]
  exact EisInt.chi3Mod2_eq_of_mod2 (by omega) (by omega)

theorem eisChar_periodic {x y : EisInt} (h : (6 : EisInt) ∣ x - y) :
    eisChar x = eisChar y := by
  by_cases hx : x.norm % 3 = 0
  · by_cases hy : y.norm % 3 = 0
    · exact (eisCharValue_zero_of_three (Int.dvd_of_emod_eq_zero hx)).trans
        (eisCharValue_zero_of_three (Int.dvd_of_emod_eq_zero hy)).symm
    · exact (eisChar_periodic_aux (by rw [← neg_sub]; exact dvd_neg.mpr h) hy).symm
  exact eisChar_periodic_aux h hx

end CubicTrace

end

end

/- EisIso.EisIso -/
section

open NumberField HeathBrown2001

noncomputable section
namespace CubicTrace

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

def eisRoot : 𝓞 K := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

theorem eisRoot_primitive : IsPrimitiveRoot (eisRoot K) 3 :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot

theorem eisRoot_sq : eisRoot K ^ 2 + eisRoot K + 1 = 0 := by
  have h := (eisRoot_primitive K).geom_sum_eq_zero (by decide : 1 < 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one] at h
  linear_combination h

private def eisPower : PowerBasis ℤ (𝓞 K) :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).integralPowerBasis

private theorem eisPower_dim : (eisPower K).dim = 2 := by
  rw [eisPower, IsPrimitiveRoot.integralPowerBasis_dim]
  decide

def eisBasis : Module.Basis (Fin 2) ℤ (𝓞 K) :=
  (eisPower K).basis.reindex (finCongr (eisPower_dim K))

theorem eisBasis_apply (i : Fin 2) : eisBasis K i = eisRoot K ^ (i : ℕ) := by
  rw [eisBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  change (eisPower K).gen ^ (i : ℕ) = _
  rw [eisPower, IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

theorem eisBasis_zero : eisBasis K 0 = 1 := by
  rw [eisBasis_apply, Fin.val_zero, pow_zero]

theorem eisBasis_one : eisBasis K 1 = eisRoot K := by
  rw [eisBasis_apply, Fin.val_one, pow_one]

private def eisForward (z : EisInt) : 𝓞 K := (z.a : 𝓞 K) + (z.b : 𝓞 K) * eisRoot K

private theorem eisForward_basis (z : EisInt) :
    eisForward K z = z.a • eisBasis K 0 + z.b • eisBasis K 1 := by
  rw [eisBasis_zero, eisBasis_one, zsmul_eq_mul, zsmul_eq_mul, mul_one]
  rfl

private theorem eisForward_repr_zero (z : EisInt) :
    (eisBasis K).repr (eisForward K z) 0 = z.a := by
  rw [eisForward_basis, map_add, map_smul, map_smul]
  simp [Module.Basis.repr_self]

private theorem eisForward_repr_one (z : EisInt) :
    (eisBasis K).repr (eisForward K z) 1 = z.b := by
  rw [eisForward_basis, map_add, map_smul, map_smul]
  simp [Module.Basis.repr_self]

private theorem eisForward_mul (x y : EisInt) :
    eisForward K (x * y) = eisForward K x * eisForward K y := by
  simp only [eisForward, EisInt.mul_a, EisInt.mul_b, Int.cast_add,
    Int.cast_sub, Int.cast_mul]
  linear_combination -(x.b : 𝓞 K) * (y.b : 𝓞 K) * eisRoot_sq K

private theorem eisForward_add (x y : EisInt) :
    eisForward K (x + y) = eisForward K x + eisForward K y := by
  simp only [eisForward, EisInt.add_a, EisInt.add_b, Int.cast_add]
  ring

def eisIso : EisInt ≃+* 𝓞 K where
  toFun := eisForward K
  invFun := fun x => ⟨(eisBasis K).repr x 0, (eisBasis K).repr x 1⟩
  left_inv z := EisInt.ext (eisForward_repr_zero K z) (eisForward_repr_one K z)
  right_inv x := by
    rw [eisForward_basis]
    have h := (eisBasis K).sum_repr x
    rw [Fin.sum_univ_two] at h
    exact h
  map_add' := eisForward_add K
  map_mul' := eisForward_mul K

theorem eisIso_apply (z : EisInt) :
    eisIso K z = (z.a : 𝓞 K) + (z.b : 𝓞 K) * eisRoot K := rfl

theorem eisIso_omega : eisIso K EisInt.omega = eisRoot K := by
  rw [eisIso_apply]
  simp only [EisInt.omega, Int.cast_zero, Int.cast_one, one_mul, zero_add]

theorem eisIso_repr_zero (z : EisInt) :
    (eisBasis K).repr (eisIso K z) 0 = z.a := eisForward_repr_zero K z

theorem eisIso_repr_one (z : EisInt) :
    (eisBasis K).repr (eisIso K z) 1 = z.b := eisForward_repr_one K z

theorem eisIso_norm (z : EisInt) : Algebra.norm ℤ (eisIso K z) = z.norm := by
  rw [Algebra.norm_eq_matrix_det (eisBasis K), Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, eisBasis_zero, eisBasis_one,
    mul_one, ← eisIso_omega K, ← map_mul, eisIso_repr_zero, eisIso_repr_one,
    EisInt.mul_a, EisInt.mul_b, EisInt.omega, EisInt.norm]
  ring

theorem eisIso_absNorm (z : EisInt) :
    Ideal.absNorm (Ideal.span {eisIso K z}) = z.norm.natAbs := by
  rw [Ideal.absNorm_span_singleton, eisIso_norm]

theorem eisIso_symm_norm (x : 𝓞 K) :
    ((eisIso K).symm x).norm = Algebra.norm ℤ x := by
  rw [← eisIso_norm K, RingEquiv.apply_symm_apply]

theorem eisIso_symm_absNorm (x : 𝓞 K) :
    ((eisIso K).symm x).norm.natAbs = Ideal.absNorm (Ideal.span {x}) := by
  rw [eisIso_symm_norm, Ideal.absNorm_span_singleton]

theorem eisIso_isUnit (z : EisInt) : IsUnit (eisIso K z) ↔ z.norm = 1 := by
  rw [← EisInt.isUnit_iff_norm_eq_one]
  constructor
  · intro hz
    simpa only [RingEquiv.symm_apply_apply] using hz.map (eisIso K).symm
  · exact fun hz => hz.map (eisIso K)

theorem eis_isUnit_iff (x : 𝓞 K) : IsUnit x ↔ Algebra.norm ℤ x = 1 := by
  rw [← eisIso_symm_norm K, ← eisIso_isUnit K, RingEquiv.apply_symm_apply]

theorem eisIso_span_eq_iff (z w : EisInt) :
    Ideal.span {eisIso K z} = Ideal.span {eisIso K w} ↔ Associated z w := by
  rw [Ideal.span_singleton_eq_span_singleton]
  constructor
  · intro h
    simpa only [RingEquiv.symm_apply_apply] using h.map (eisIso K).symm
  · exact fun h => h.map (eisIso K)

theorem eisPID : IsPrincipalIdealRing (𝓞 K) :=
  IsPrincipalIdealRing.of_surjective (eisIso K) (eisIso K).surjective

end CubicTrace
end

end

/- Character.Character -/
section

open NumberField HeathBrown2001

noncomputable section

namespace CubicTrace

def eisIdealValue (I : Ideal EisInt) : ℂ :=
  eisChar (Submodule.IsPrincipal.generator I)

theorem eisIdealValue_mk (z : EisInt) : eisIdealValue (Ideal.span {z}) = eisChar z := by
  apply eisChar_associated
  exact Ideal.span_singleton_eq_span_singleton.mp (Ideal.span_singleton_generator _)

def eisIdealChar : Ideal EisInt →*₀ ℂ where
  toFun := eisIdealValue
  map_zero' := by
    rw [Ideal.zero_eq_bot, ← Ideal.span_singleton_zero, eisIdealValue_mk, map_zero]
  map_one' := by
    rw [Ideal.one_eq_top, ← Ideal.span_singleton_one, eisIdealValue_mk, map_one]
  map_mul' := by
    intro I J
    conv_lhs =>
      rw [← Ideal.span_singleton_generator I, ← Ideal.span_singleton_generator J,
        Ideal.span_singleton_mul_span_singleton, eisIdealValue_mk, map_mul]
    rfl

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

def ξ₃ : Ideal (𝓞 K) →*₀ ℂ :=
  eisIdealChar.comp (Ideal.mapHom (eisIso K).symm).toMonoidWithZeroHom

theorem norm_ξ₃_le (I : Ideal (𝓞 K)) : ‖ξ₃ K I‖ ≤ 1 :=
  norm_eisChar_le (Submodule.IsPrincipal.generator (I.map (eisIso K).symm))

theorem ξ₃_span (x : 𝓞 K) : ξ₃ K (Ideal.span {x}) = eisChar ((eisIso K).symm x) := by
  change eisIdealValue (Ideal.map (eisIso K).symm (Ideal.span {x})) = _
  rw [Ideal.map_span, Set.image_singleton, eisIdealValue_mk]

theorem ξ₃_eisIso (z : EisInt) :
    ξ₃ K (Ideal.span {eisIso K z}) = eisChar z := by
  rw [ξ₃_span, RingEquiv.symm_apply_apply]

theorem ξ₃_primary {z : EisInt} (hz : z.IsPrimary) :
    ξ₃ K (Ideal.span {eisIso K z}) = z.chi3 := by
  rw [ξ₃_eisIso]
  exact eisCharValue_primary hz

theorem ξ₃_ramified {z : EisInt} (h : 3 ∣ z.norm) :
    ξ₃ K (Ideal.span {eisIso K z}) = 0 := by
  rw [ξ₃_eisIso]
  exact eisCharValue_zero_of_three h

theorem ξ₃_periodic {x y : 𝓞 K} (h : x - y ∈ Ideal.span ({(6 : 𝓞 K)} : Set (𝓞 K))) :
    ξ₃ K (Ideal.span {x}) = ξ₃ K (Ideal.span {y}) := by
  rw [ξ₃_span, ξ₃_span]
  apply eisChar_periodic
  have hd := map_dvd (eisIso K).symm (Ideal.mem_span_singleton.mp h)
  rw [map_sub, map_ofNat] at hd
  exact hd

end CubicTrace

end

end

/- Character.Witness -/
section

open NumberField HeathBrown2001

noncomputable section

namespace CubicTrace

theorem exists_primary_norm_one (q : ℕ) (hq : 0 < q) :
    ∃ z : EisInt, z.IsPrimary ∧ z.chi3 = EisInt.zeta3 ∧
      ((6 * q : ℕ) : ℤ) ∣ z.norm - 1 := by
  obtain ⟨d, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have h₂ : Nat.Coprime 2 3 := by decide
  have hc : Nat.Coprime (2 ^ (d + 1)) (3 * r) :=
    (h₂.mul_right (Nat.coprime_two_left.mpr hr)).pow_left (d + 1)
  obtain ⟨t, ht, ht'⟩ := Nat.chineseRemainder hc 1 0
  have ha : (2 : ℤ) ^ (d + 1) ∣ (t : ℤ) - 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using Nat.modEq_iff_dvd.mp ht.symm
  have hb : 3 * (r : ℤ) ∣ (t : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, sub_zero] using
      Nat.modEq_iff_dvd.mp ht'.symm
  have hta : 2 ∣ (t : ℤ) - 1 :=
    dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero d)) ha
  have htb : 3 ∣ (t : ℤ) := dvd_trans (dvd_mul_right 3 (r : ℤ)) hb
  let z : EisInt := ⟨1 - (t : ℤ), (t : ℤ)⟩
  have hp : z.IsPrimary := by
    dsimp [z, EisInt.IsPrimary]
    constructor <;> omega
  refine ⟨z, hp, ?_, ?_⟩
  · rw [EisInt.chi3, ite_eq_left hp]
    have he : z.chi3Mod2 = EisInt.omega.chi3Mod2 :=
      EisInt.chi3Mod2_eq_of_mod2 (by dsimp [z, EisInt.omega]; omega)
        (by dsimp [z, EisInt.omega]; omega)
    rw [he]
    rfl
  · have hm : ((6 * (2 ^ d * r) : ℕ) : ℤ) = 2 ^ (d + 1) * (3 * (r : ℤ)) := by
      push_cast
      ring
    have hn : z.norm - 1 = 3 * (((t : ℤ) - 1) * (t : ℤ)) := by
      dsimp [z, EisInt.norm]
      ring
    rw [hm, hn]
    exact dvd_mul_of_dvd_right (mul_dvd_mul ha hb) 3

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem exists_ξ₃_norm_one_dvd (q : ℕ) (hq : 0 < q) :
    ∃ u : 𝓞 K, ((6 * q : ℕ) : ℤ) ∣ Algebra.norm ℤ u - 1 ∧
      ξ₃ K (Ideal.span {u}) = EisInt.zeta3 := by
  obtain ⟨z, hp, hc, hd⟩ := exists_primary_norm_one q hq
  refine ⟨eisIso K z, ?_, (ξ₃_primary K hp).trans hc⟩
  rw [eisIso_norm]
  exact hd

theorem exists_ξ₃_norm_one (q : ℕ) (hq : 0 < q) :
    ∃ u : 𝓞 K, (Algebra.norm ℤ u : ZMod (6 * q)) = 1 ∧
      ξ₃ K (Ideal.span {u}) = EisInt.zeta3 := by
  obtain ⟨u, hd, hu⟩ := exists_ξ₃_norm_one_dvd K q hq
  refine ⟨u, ?_, hu⟩
  simpa only [Int.cast_one] using ((ZMod.intCast_eq_intCast_iff_dvd_sub
    (1 : ℤ) (Algebra.norm ℤ u) (6 * q)).mpr hd).symm

theorem exists_ξ₃_nontrivial (q : ℕ) (hq : 0 < q) :
    ∃ u : 𝓞 K, (Algebra.norm ℤ u : ZMod q) = 1 ∧ ξ₃ K (Ideal.span {u}) ≠ 1 := by
  obtain ⟨u, hd, hu⟩ := exists_ξ₃_norm_one_dvd K q hq
  have hd' : (q : ℤ) ∣ Algebra.norm ℤ u - 1 :=
    dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hd
  refine ⟨u, ?_, hu ▸ EisInt.zeta3_ne_one⟩
  simpa only [Int.cast_one] using ((ZMod.intCast_eq_intCast_iff_dvd_sub
    (1 : ℤ) (Algebra.norm ℤ u) q).mpr hd').symm

end CubicTrace

end

end
