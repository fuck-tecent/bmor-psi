import Conjectures.QuantumProblems.SicAllDimensions.P016
import Conjectures.QuantumProblems.SicAllDimensions.P022
import Conjectures.QuantumProblems.SicAllDimensions.P024
import Conjectures.QuantumProblems.SicAllDimensions.P072
import Conjectures.QuantumProblems.SicAllDimensions.P076

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC
set_option maxHeartbeats 1000000 in
theorem natCast_sq_mul_natCast_sub_three_eq_zero (d : ℕ) (hd : 3 < d) :
    (d : ZMod (principalDilogOrder d)) ^ 2 *
      ((d : ZMod (principalDilogOrder d)) - 3) = 0 := by
  calc
    _ = ((d ^ 2 * (d - 3) : ℕ) : ZMod (principalDilogOrder d)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 3 ≤ d)]
      norm_num
    _ = 0 := ZMod.natCast_self _
set_option maxHeartbeats 1000000 in
theorem principalDilogOrder_pos (d : ℕ) (hd : 3 < d) : 0 < principalDilogOrder d := by
  unfold principalDilogOrder
  exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
set_option maxHeartbeats 1000000 in
theorem principalDilogOrder_neZero (d : ℕ) (hd : 3 < d) :
    NeZero (principalDilogOrder d) :=
  ⟨(principalDilogOrder_pos d hd).ne'⟩
set_option maxHeartbeats 1000000 in
theorem cast_principalDilogOrder_eq (d : ℕ) (hd : 3 < d) :
    (principalDilogOrder d : ℝ) = (d : ℝ) ^ 2 * ((d : ℝ) - 3) := by
  simp only [principalDilogOrder, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : 3 ≤ d)]
  norm_num
set_option maxHeartbeats 1000000 in
theorem principalRoot_pow_three_sub_one_sq (d : ℕ) (hd : 3 < d) :
    (principalRoot d ^ 3 - 1) ^ 2 =
      (principalDilogOrder d : ℝ) * principalRoot d ^ 3 := by
  have hε : principalRoot d ^ 3 ≠ 0 :=
    pow_ne_zero 3 (ne_of_gt (principalRoot_pos d hd))
  have hsum := principalJacobiFactor_add_inv d hd
  rw [principalJacobiFactor_eq_principalRoot_pow_three d hd] at hsum
  rw [cast_principalDilogOrder_eq d hd]
  have hm := congrArg (fun x : ℝ => x * principalRoot d ^ 3) hsum
  rw [add_mul, inv_mul_cancel₀ hε] at hm
  nlinarith
set_option maxHeartbeats 1000000 in
theorem sqrt_principalDilogOrder (d : ℕ) (hd : 3 < d) :
    Real.sqrt (principalDilogOrder d) = (d : ℝ) * Real.sqrt ((d : ℝ) - 3) := by
  rw [cast_principalDilogOrder_eq d hd,
    Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq (Nat.cast_nonneg d)]
set_option maxHeartbeats 1000000 in
theorem ofReal_sqrt_principalDilogOrder (d : ℕ) (hd : 3 < d) :
    ((Real.sqrt (principalDilogOrder d) : ℝ) : ℂ) =
      (d : ℂ) * ((Real.sqrt ((d : ℝ) - 3) : ℝ) : ℂ) := by
  exact_mod_cast sqrt_principalDilogOrder d hd
abbrev principalDilogGroup (d : ℕ) : AddSubgroup (Fin 2 → ZMod (principalDilogOrder d)) :=
  fixedCharacteristics (principalA d) (principalDilogOrder d)
set_option maxHeartbeats 1000000 in
theorem mem_principalDilogGroup_iff (d : ℕ) (hd : 3 < d)
    (x : Fin 2 → ZMod (principalDilogOrder d)) :
    x ∈ principalDilogGroup d ↔
      principalA d ∈ gammaSubgroup (zmodCharacteristic (principalDilogOrder d) x) := by
  have : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  exact mem_fixedCharacteristics_iff (principalA d) (principalDilogOrder d) x
set_option maxHeartbeats 1000000 in
theorem mem_principalDilogGroup_iff_coords (d : ℕ) (_hd : 3 < d)
    (x : Fin 2 → ZMod (principalDilogOrder d)) :
    x ∈ principalDilogGroup d ↔
      d * (d ^ 2 - 3 * d + 1) * x 0 - d * (d - 2) * x 1 = 0 ∧
        d * (d - 2) * x 0 - d * x 1 = 0 := by
  rw [mem_fixedCharacteristics_iff_mulVec]
  let v := (((principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).map
    (Int.castRingHom (ZMod (principalDilogOrder d)))).mulVec x
  have h₀ : v 0 = d * (d ^ 2 - 3 * d + 1) * x 0 - d * (d - 2) * x 1 := by
    simp [v, coe_principalA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have h₁ : v 1 = d * (d - 2) * x 0 - d * x 1 := by
    simp [v, coe_principalA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [← h₀, ← h₁]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h₀', h₁'⟩
    funext i
    fin_cases i
    · exact h₀'
    · exact h₁'
def principalDilogTorsion (d : ℕ) (p : IntPhaseSpace) : Fin 2 → ZMod (principalDilogOrder d) :=
  fun i => ((d * (d - 3) : ℕ) : ZMod (principalDilogOrder d)) * (p i : ZMod (principalDilogOrder d))
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsion_add (d : ℕ) (p q : IntPhaseSpace) :
    principalDilogTorsion d (p + q) = principalDilogTorsion d p + principalDilogTorsion d q := by
  funext i
  simp [principalDilogTorsion, Pi.add_apply, mul_add]
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsion_neg (d : ℕ) (p : IntPhaseSpace) :
    principalDilogTorsion d (-p) = -principalDilogTorsion d p := by
  funext i
  simp [principalDilogTorsion, Pi.neg_apply]
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsion_sub (d : ℕ) (p q : IntPhaseSpace) :
    principalDilogTorsion d (p - q) =
      principalDilogTorsion d p - principalDilogTorsion d q := by
  rw [sub_eq_add_neg, principalDilogTorsion_add, principalDilogTorsion_neg, sub_eq_add_neg]
set_option maxHeartbeats 1000000 in
@[simp]
theorem principalDilogTorsion_zero (d : ℕ) : principalDilogTorsion d 0 = 0 := by
  funext i
  simp [principalDilogTorsion]
set_option maxHeartbeats 1000000 in
private theorem principalDilogTorsion_coordinate_eq_iff (d : ℕ) (hd : 3 < d) (p q : ℤ) :
    ((d * (d - 3) : ℕ) : ZMod (principalDilogOrder d)) *
        (p : ZMod (principalDilogOrder d)) =
      ((d * (d - 3) : ℕ) : ZMod (principalDilogOrder d)) *
        (q : ZMod (principalDilogOrder d)) ↔ (p : ZMod d) = (q : ZMod d) := by
  let C : ℤ := (d * (d - 3) : ℕ)
  suffices h : ((C * p : ℤ) : ZMod (principalDilogOrder d)) =
      ((C * q : ℤ) : ZMod (principalDilogOrder d)) ↔
        (p : ZMod d) = (q : ZMod d) by
    simpa only [C, Int.cast_natCast, Int.cast_mul] using h
  rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff,
    Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hc : C ≠ 0 := by
    dsimp [C]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d) (by omega : 0 < d - 3)).ne'
  have hn : (principalDilogOrder d : ℤ) =
      C * d := by
    dsimp [C]
    simp only [principalDilogOrder, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hn, ← mul_sub]
  exact Int.mul_dvd_mul_iff_left hc
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsion_eq_iff (d : ℕ) (hd : 3 < d) (p q : IntPhaseSpace) :
    principalDilogTorsion d p = principalDilogTorsion d q ↔
      intPhaseSpaceMod d p = intPhaseSpaceMod d q := by
  simp only [funext_iff, principalDilogTorsion, intPhaseSpaceMod,
    principalDilogTorsion_coordinate_eq_iff d hd]
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsion_eq_zero_iff (d : ℕ) (hd : 3 < d) (p : IntPhaseSpace) :
    principalDilogTorsion d p = 0 ↔ intPhaseSpaceMod d p = 0 := by
  have hzero : intPhaseSpaceMod d (0 : IntPhaseSpace) = 0 := by
    funext i
    simp [intPhaseSpaceMod]
  simpa only [principalDilogTorsion_zero, hzero] using
    principalDilogTorsion_eq_iff d hd p 0
set_option maxHeartbeats 1000000 in
theorem isIntegralIndex_principalDilogTorsion_sub (d : ℕ) (hd : 3 < d)
    (p : IntPhaseSpace) :
    IsIntegralIndex
      (zmodCharacteristic (principalDilogOrder d) (principalDilogTorsion d p) -
        shiftRationalPoint d p) := by
  have : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  have hp : principalDilogTorsion d p =
      fun i => (((d * (d - 3) : ℕ) : ℤ) * p i : ZMod (principalDilogOrder d)) := by
    funext i
    simp [principalDilogTorsion]
  have hden : (principalDilogOrder d : ℚ) = (d : ℚ) * (d - 3) * d := by
    simp only [principalDilogOrder, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 3 ≤ d)]
    ring
  have hq : (fun i : Fin 2 =>
      ((((d * (d - 3) : ℕ) : ℤ) * p i : ℤ) : ℚ) / principalDilogOrder d) =
      shiftRationalPoint d p := by
    funext i
    simp only [shiftRationalPoint, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ d)]
    rw [hden]
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h3q : (d : ℚ) - 3 ≠ 0 := by exact_mod_cast (by omega : (d : ℤ) - 3 ≠ 0)
    have h3q' : -3 + (d : ℚ) ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using h3q
    field_simp [hdq, h3q, h3q']
    push_cast
    ring
  rw [hp, ← hq]
  simpa using (isIntegralIndex_zmodCharacteristic_intCast_sub
    (principalDilogOrder d) (fun i => ((d * (d - 3) : ℕ) : ℤ) * p i))
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsion_mem (d : ℕ) (hd : 3 < d) (p : IntPhaseSpace) :
    principalDilogTorsion d p ∈ principalDilogGroup d := by
  have hshift : principalA d ∈ gammaSubgroup (shiftRationalPoint d p) :=
    mem_gammaSubgroup_of_mem_Gamma (principalA_mem_Gamma d)
      (exists_intCast_mul_shiftRationalPoint d p)
  exact (mem_principalDilogGroup_iff d hd _).mpr
    (mem_gammaSubgroup_of_isIntegralIndex_sub
      (isIntegralIndex_principalDilogTorsion_sub d hd p) hshift)
def principalDilogTorsionMod (d : ℕ) [NeZero d] (c : PhaseSpaceMod d) :
    Fin 2 → ZMod (principalDilogOrder d) :=
  principalDilogTorsion d ((canonicalPhaseSpaceTransversal d).repr c)
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsionMod_intPhaseSpaceMod (d : RankOneDimension)
    (p : IntPhaseSpace) :
    principalDilogTorsionMod d (intPhaseSpaceMod d p) = principalDilogTorsion d p := by
  apply (principalDilogTorsion_eq_iff d d.property _ _).mpr
  exact (canonicalPhaseSpaceTransversal d).residue_repr _
set_option maxHeartbeats 1000000 in
@[simp]
theorem principalDilogTorsionMod_zero (d : ℕ) [NeZero d] : principalDilogTorsionMod d 0 = 0 := by
  simp [principalDilogTorsionMod, canonicalPhaseSpaceTransversal_repr_zero]
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsionMod_injective (d : RankOneDimension) :
    Function.Injective (principalDilogTorsionMod d) := by
  intro c c' h
  have h' := (principalDilogTorsion_eq_iff d d.property
    ((canonicalPhaseSpaceTransversal d).repr c)
    ((canonicalPhaseSpaceTransversal d).repr c')).mp h
  simpa only [(canonicalPhaseSpaceTransversal d).residue_repr] using h'
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsionMod_mem (d : RankOneDimension) (c : PhaseSpaceMod d) :
    principalDilogTorsionMod d c ∈ principalDilogGroup d :=
  principalDilogTorsion_mem d d.property _
def principalDilogGenerator (d : ℕ) : Fin 2 → ZMod (principalDilogOrder d) :=
  fun _ => ((d ^ 2 : ℕ) : ZMod (principalDilogOrder d))
set_option maxHeartbeats 1000000 in
theorem isIntegralIndex_principalDilogGenerator_sub (d : ℕ) (hd : 3 < d) :
    IsIntegralIndex
      (zmodCharacteristic (principalDilogOrder d) (principalDilogGenerator d) -
        fun _ => 1 / ((d : ℚ) - 3)) := by
  have : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  have hg : principalDilogGenerator d =
      fun _ : Fin 2 => ((d ^ 2 : ℕ) : ZMod (principalDilogOrder d)) := rfl
  have hq : (fun _ : Fin 2 => ((d ^ 2 : ℕ) : ℚ) / principalDilogOrder d) =
      fun _ => 1 / ((d : ℚ) - 3) := by
    funext i
    simp only [principalDilogOrder, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 3 ≤ d)]
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h3q : (d : ℚ) - 3 ≠ 0 := by exact_mod_cast (by omega : (d : ℤ) - 3 ≠ 0)
    have h3q' : -3 + (d : ℚ) ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using h3q
    field_simp [hdq, h3q, h3q']
    ring
  rw [hg, ← hq]
  convert (isIntegralIndex_zmodCharacteristic_intCast_sub
    (principalDilogOrder d) (fun _ : Fin 2 => (d ^ 2 : ℤ))) using 1
  funext i
  simp
set_option maxHeartbeats 1000000 in
theorem principalA_generator_witnesses (d : ℕ) (hd : 3 < d) :
    (((principalA d 0 0 : ℤ) : ℚ) - 1) * (1 / ((d : ℚ) - 3)) +
        ((principalA d 0 1 : ℤ) : ℚ) * (1 / ((d : ℚ) - 3)) =
        ((d : ℤ) * ((d : ℤ) - 1) : ℚ) ∧
      ((principalA d 1 0 : ℤ) : ℚ) * (1 / ((d : ℚ) - 3)) +
        (((principalA d 1 1 : ℤ) : ℚ) - 1) * (1 / ((d : ℚ) - 3)) =
        (d : ℚ) := by
  have h3 : (d : ℚ) - 3 ≠ 0 := by exact_mod_cast (by omega : (d : ℤ) - 3 ≠ 0)
  constructor
  · norm_num [coe_principalA, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [h3]
    ring
  · norm_num [coe_principalA, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [h3]
    ring
set_option maxHeartbeats 1000000 in
theorem principalA_mem_gamma_generator (d : ℕ) (hd : 3 < d) :
    principalA d ∈ gammaSubgroup (fun _ : Fin 2 => 1 / ((d : ℚ) - 3)) := by
  obtain ⟨h₁, h₂⟩ := principalA_generator_witnesses d hd
  intro i
  fin_cases i
  · exact ⟨(d : ℤ) * ((d : ℤ) - 1), by
      simpa [Fin.sum_univ_two] using h₁⟩
  · exact ⟨d, by
      simpa [Fin.sum_univ_two] using h₂⟩
set_option maxHeartbeats 1000000 in
theorem principalDilogGenerator_mem (d : ℕ) (hd : 3 < d) :
    principalDilogGenerator d ∈ principalDilogGroup d := by
  exact (mem_principalDilogGroup_iff d hd _).mpr
    (mem_gammaSubgroup_of_isIntegralIndex_sub
      (isIntegralIndex_principalDilogGenerator_sub d hd)
      (principalA_mem_gamma_generator d hd))
set_option maxHeartbeats 1000000 in
theorem principalDilogGenerator_nsmul (d : ℕ) :
    (d - 3) • principalDilogGenerator d = 0 := by
  funext i
  simp only [Pi.smul_apply, principalDilogGenerator, Pi.zero_apply, nsmul_eq_mul]
  rw [← Nat.cast_mul, show (d - 3) * d ^ 2 = principalDilogOrder d by
    simp [principalDilogOrder, mul_comm]]
  exact ZMod.natCast_self _
abbrev principalDilogGaussian (d : ℕ) (x : Fin 2 → ZMod (principalDilogOrder d)) : ℂ :=
  fixedGaussian (principalA d) (principalDilogOrder d) x
abbrev principalDilogBicharacter (d : ℕ) (x y : Fin 2 → ZMod (principalDilogOrder d)) : ℂ :=
  fixedBicharacter (principalA d) (principalDilogOrder d) x y
abbrev principalDilogMetricGroup (d : ℕ) (hd : 3 < d) [NeZero (principalDilogOrder d)] :
    MetricGroup (principalDilogGroup d) ℂ :=
  fixedMetricGroup (principalA d) (principalDilogOrder d) (det_principalA_sub_one d hd)
set_option maxHeartbeats 1000000 in
theorem principalDilogGaussian_principalDilogTorsion (d : ℕ) (hd : 3 < d) (p : IntPhaseSpace) :
    principalDilogGaussian d (principalDilogTorsion d p) =
      thetaCharacter (shiftRationalPoint d p) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  let r := shiftRationalPoint d p
  let t := zmodCharacteristic (principalDilogOrder d) (principalDilogTorsion d p)
  have hr : principalA d ∈ gammaSubgroup r :=
    principalA_mem_gammaSubgroup_shiftRationalPoint d hd p
  have he : IsIntegralIndex (t - r) :=
    isIntegralIndex_principalDilogTorsion_sub d hd p
  have hindex : r + (t - r) = t := by abel
  change thetaCharacter t _ = thetaCharacter r _
  rw [← hindex, thetaCharacter_add_of_isIntegralIndex (principalA d) hr he]
set_option maxHeartbeats 1000000 in
private theorem principalGaussian_parity (d x y : ℤ) :
    Even (((d ^ 2 - 3 * d + 1) * x - (d - 2) * y) + ((d - 2) * x - y) +
      ((d ^ 2 - 3 * d + 1) * x - (d - 2) * y) * ((d - 2) * x - y) -
      (x ^ 2 + (1 - d) * x * y + y ^ 2)) := by
  rcases Int.even_or_odd d with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Int.even_or_odd x with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    rcases Int.even_or_odd y with ⟨c, hc⟩ | ⟨c, hc⟩ <;>
    rw [ha, hb, hc, even_iff_two_dvd] <;>
    ring_nf <;>
    omega
set_option maxHeartbeats 1000000 in
private theorem principalGaussian_exp_eq (d : ℕ) [NeZero d] (p : IntPhaseSpace)
    (a b q : ℤ)
    (ha : a = ((d : ℤ) ^ 2 - 3 * d + 1) * p 0 - ((d : ℤ) - 2) * p 1)
    (hb : b = ((d : ℤ) - 2) * p 0 - p 1)
    (hq : q = (p 0) ^ 2 + (1 - (d : ℤ)) * p 0 * p 1 + (p 1) ^ 2) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((((a : ℚ) + b + a * b + a * ((p 1 : ℚ) / d) -
        b * ((p 0 : ℚ) / d)) / 2 : ℚ) : ℂ)) = standardRoot d ^ q := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hpar : Even (a + b + a * b - q) := by
    rw [ha, hb, hq]
    exact principalGaussian_parity (d : ℤ) (p 0) (p 1)
  obtain ⟨n, hn⟩ := hpar
  have hfrac : a * p 1 - b * p 0 = (2 - (d : ℤ)) * q := by
    rw [ha, hb, hq]
    ring
  have hex : ((a : ℚ) + b + a * b + a * ((p 1 : ℚ) / d) -
      b * ((p 0 : ℚ) / d)) / 2 = (q : ℚ) / d + n := by
    have hnq : (a : ℚ) + b + a * b - q = (n : ℚ) + n := by
      exact_mod_cast hn
    have hfq : (a : ℚ) * p 1 - b * p 0 = (2 - (d : ℚ)) * q := by
      exact_mod_cast hfrac
    field_simp
    linear_combination (d : ℚ) * hnq + hfq
  rw [standardRoot, ← Complex.exp_int_mul]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨n, ?_⟩
  rw [hex]
  push_cast
  ring
set_option maxHeartbeats 1000000 in
theorem thetaCharacter_shiftRationalPoint_principalA (d : ℕ) [NeZero d]
    (p : IntPhaseSpace) :
    thetaCharacter (shiftRationalPoint d p) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      standardRoot d ^ (principalOneSICForm d).eval (p 0) (p 1) := by
  let a : ℤ := ((d : ℤ) ^ 2 - 3 * d + 1) * p 0 - ((d : ℤ) - 2) * p 1
  let b : ℤ := ((d : ℤ) - 2) * p 0 - p 1
  let q : ℤ := (principalOneSICForm d).eval (p 0) (p 1)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have ha : ((principalA d 0 0 : ℚ) - 1) * (shiftRationalPoint d p) 0 +
      (principalA d 0 1 : ℚ) * (shiftRationalPoint d p) 1 = (a : ℚ) := by
    simp only [shiftRationalPoint_eq_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    simp [coe_principalA, a]
    field_simp
    ring
  have hb : (principalA d 1 0 : ℚ) * (shiftRationalPoint d p) 0 +
      ((principalA d 1 1 : ℚ) - 1) * (shiftRationalPoint d p) 1 = (b : ℚ) := by
    simp only [shiftRationalPoint_eq_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    simp [coe_principalA, b]
    field_simp
    ring
  have hq : q = (p 0) ^ 2 + (1 - (d : ℤ)) * p 0 * p 1 + (p 1) ^ 2 := by
    simp [q, principalOneSICForm, BinaryQF.eval]
  rw [thetaCharacter_eq_exp (principalA d) ha hb]
  simp only [shiftRationalPoint_eq_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact principalGaussian_exp_eq d p a b q rfl rfl hq
set_option maxHeartbeats 1000000 in
theorem thetaCharacter_shiftRationalPoint_principalA_congr (d : RankOneDimension)
    {p p' : IntPhaseSpace} (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    thetaCharacter (shiftRationalPoint d p') (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      thetaCharacter (shiftRationalPoint d p) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hp := principalA_mem_gammaSubgroup_shiftRationalPoint d d.property p
  have hcoords : ∀ i, (p' i : ZMod d) = (p i : ZMod d) := by
    intro i
    exact congrFun h i
  exact thetaCharacter_div_natCast_congr (principalA d) d hp hcoords
set_option maxHeartbeats 1000000 in
theorem thetaBicharacter_shiftRationalPoint_principalA (d : RankOneDimension)
    {r : Fin 2 → ℚ} {k : IntPhaseSpace}
    (hk : ∀ i, ratVecAction (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) r i - r i = (k i : ℚ))
    (p : IntPhaseSpace) :
    thetaBicharacter r (shiftRationalPoint d p) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      standardRoot d ^ intSymplecticForm p k := by
  have hp := principalA_mem_gammaSubgroup_shiftRationalPoint d d.property p
  have h := thetaBicharacter_div_natCast (principalA d) d hk p hp
  change thetaBicharacter r (shiftRationalPoint d p)
    (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) = _ at h
  rw [h]
  rw [standardRoot, ← Complex.exp_int_mul]
  congr 1
  push_cast
  unfold intSymplecticForm
  push_cast
  ring
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
set_option maxHeartbeats 1000000 in
private theorem principalDilogBicharacter_generator_eq_exp (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    principalDilogBicharacter d (principalDilogGenerator d) x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((((d : ℤ) * ((d : ℤ) - 1) : ℤ) : ℚ) *
          zmodCharacteristic (principalDilogOrder d) x 1 -
          (d : ℚ) * zmodCharacteristic (principalDilogOrder d) x 0 : ℚ) : ℂ)) := by
  let r : Fin 2 → ℚ := fun _ => 1 / ((d : ℚ) - 3)
  let s := zmodCharacteristic (principalDilogOrder d) x
  let t := zmodCharacteristic (principalDilogOrder d) (principalDilogGenerator d)
  have hr : principalA d ∈ gammaSubgroup r := principalA_mem_gamma_generator d hd
  have hs : principalA d ∈ gammaSubgroup s :=
    (mem_principalDilogGroup_iff d hd x).mp hx
  have he : IsIntegralIndex (t - r) :=
    isIntegralIndex_principalDilogGenerator_sub d hd
  have hindex : r + (t - r) = t := by abel
  have hperiod := thetaBicharacter_add_of_isIntegralIndex_left (principalA d) hr hs he
  rw [hindex] at hperiod
  obtain ⟨hk₁, hk₂⟩ := principalA_generator_witnesses d hd
  have hk₁' : ((principalA d 0 0 : ℚ) - 1) * r 0 +
      (principalA d 0 1 : ℚ) * r 1 =
        ((d : ℤ) * ((d : ℤ) - 1) : ℤ) := by simpa [r] using hk₁
  have hk₂' : (principalA d 1 0 : ℚ) * r 0 +
      ((principalA d 1 1 : ℚ) - 1) * r 1 = (d : ℤ) := by
    simpa [r] using hk₂
  change thetaBicharacter t s _ = _
  rw [hperiod, thetaBicharacter_eq_exp (principalA d) hk₁' hk₂' hs]
  simp [s]
set_option maxHeartbeats 1000000 in
private theorem principalDilogBicharacter_generator_eq_one_iff_dvd (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    principalDilogBicharacter d (principalDilogGenerator d) x = 1 ↔
      (((d * (d - 3) : ℕ) : ℤ) ∣
        ((d : ℤ) - 1) * (x 1).val - (x 0).val) := by
  let C : ℕ := d * (d - 3)
  let a : ℤ := ((d : ℤ) - 1) * (x 1).val - (x 0).val
  let : NeZero C := ⟨(Nat.mul_pos (by omega : 0 < d) (by omega : 0 < d - 3)).ne'⟩
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hcq : (C : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne C)
  have hn : (principalDilogOrder d : ℚ) = (d : ℚ) * C := by
    simp only [C, principalDilogOrder, Nat.cast_mul, Nat.cast_pow]
    ring
  have hphase :
      (((d : ℤ) * ((d : ℤ) - 1) : ℤ) : ℚ) *
          zmodCharacteristic (principalDilogOrder d) x 1 -
        (d : ℚ) * zmodCharacteristic (principalDilogOrder d) x 0 =
      (a : ℚ) / C := by
    simp only [zmodCharacteristic, a, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [hn]
    field_simp [hdq, hcq]
  rw [principalDilogBicharacter_generator_eq_exp d hd hx,
    exp_two_pi_I_ratCast_eq_one_iff, hphase]
  have hq : (∃ n : ℤ, (a : ℚ) / C = n) ↔ (a : ZMod C) = 0 := by
    simpa using (exists_div_sub_div_eq_intCast_iff C a 0)
  rw [hq, ZMod.intCast_zmod_eq_zero_iff_dvd]
set_option maxHeartbeats 1000000 in
theorem principalDilogBicharacter_generator_pow (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    principalDilogBicharacter d (principalDilogGenerator d) x ^ (d - 3) = 1 := by
  have : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  have hg := principalDilogGenerator_mem d hd
  rw [← fixedBicharacter_nsmul_left (principalA d) (principalDilogOrder d) hg hx,
    principalDilogGenerator_nsmul, fixedBicharacter_zero_left]
set_option maxHeartbeats 1000000 in
private theorem principalDilogGroup_row_two_dvd (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    (((d * (d - 3) : ℕ) : ℤ) ∣
      ((d : ℤ) - 2) * (x 0).val - (x 1).val) := by
  have : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  have hrow' := ((mem_principalDilogGroup_iff_coords d hd x).mp hx).2
  have hz : (((d : ℤ) * (((d : ℤ) - 2) * (x 0).val - (x 1).val) : ℤ) :
      ZMod (principalDilogOrder d)) = 0 := by
    calc
      _ = (d : ZMod (principalDilogOrder d)) *
          ((d : ZMod (principalDilogOrder d)) - 2) * x 0 - d * x 1 := by
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            ring
      _ = 0 := hrow'
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hn : (principalDilogOrder d : ℤ) =
      (d : ℤ) * ((d * (d - 3) : ℕ) : ℤ) := by
    simp only [principalDilogOrder, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hn] at hdvd
  exact (Int.mul_dvd_mul_iff_left (by exact_mod_cast (by omega : d ≠ 0))).mp hdvd
set_option maxHeartbeats 1000000 in
private theorem principalDilogGroup_pairing_dvd_iff_coords (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    (((d * (d - 3) : ℕ) : ℤ) ∣
        ((d : ℤ) - 1) * (x 1).val - (x 0).val) ↔
      (((d * (d - 3) : ℕ) : ℤ) ∣ (x 0).val) ∧
        (((d * (d - 3) : ℕ) : ℤ) ∣ (x 1).val) := by
  let C : ℤ := (d * (d - 3) : ℕ)
  let X : ℤ := (x 0).val
  let Y : ℤ := (x 1).val
  have hrow : C ∣ ((d : ℤ) - 2) * X - Y := principalDilogGroup_row_two_dvd d hd hx
  have hC : C = (d : ℤ) * ((d : ℤ) - 3) := by
    simp only [C, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ d)]
    ring
  have hcombo : ((d : ℤ) - 1) * (((d : ℤ) - 2) * X - Y) +
      (((d : ℤ) - 1) * Y - X) = C * X + X := by rw [hC]; ring
  constructor
  · intro hpair
    have hsum : C ∣ C * X + X := by
      rw [← hcombo]
      exact dvd_add (dvd_mul_of_dvd_right hrow _) hpair
    have hX : C ∣ X := by
      have h := dvd_sub hsum (dvd_mul_right C X)
      simpa [add_comm] using h
    have hY : C ∣ Y := by
      have h := dvd_sub (dvd_mul_of_dvd_left hX ((d : ℤ) - 2)) hrow
      simpa [mul_comm X ((d : ℤ) - 2)] using h
    exact ⟨hX, hY⟩
  · rintro ⟨hX, hY⟩
    exact dvd_sub (dvd_mul_of_dvd_right hY _) hX
set_option maxHeartbeats 1000000 in
private theorem principalDilogTorsion_coordinate_image_iff_dvd (d : ℕ) (hd : 3 < d)
    (z : ZMod (principalDilogOrder d)) :
    (∃ p : ℤ, ((d * (d - 3) : ℕ) : ZMod (principalDilogOrder d)) *
      (p : ZMod (principalDilogOrder d)) = z) ↔
      (((d * (d - 3) : ℕ) : ℤ) ∣ (z.val : ℤ)) := by
  have : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  let C : ℤ := (d * (d - 3) : ℕ)
  have hN : C ∣ (principalDilogOrder d : ℤ) := by
    refine ⟨d, ?_⟩
    simp only [C, principalDilogOrder, Nat.cast_mul, Nat.cast_pow]
    ring
  constructor
  · rintro ⟨p, hp⟩
    have heq : ((C * p : ℤ) : ZMod (principalDilogOrder d)) =
        (((z.val : ℕ) : ℤ) : ZMod (principalDilogOrder d)) := by
      simpa only [C, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hp
    have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp heq
    have hdiff : (principalDilogOrder d : ℤ) ∣ (z.val : ℤ) - C * p := hmod.dvd
    have h := dvd_add (dvd_trans hN hdiff) (dvd_mul_right C p)
    simpa only [C, sub_add_cancel] using h
  · intro hz
    refine ⟨(z.val : ℤ) / C, ?_⟩
    calc
      ((d * (d - 3) : ℕ) : ZMod (principalDilogOrder d)) *
          (((z.val : ℤ) / C) : ZMod (principalDilogOrder d)) =
        ((C * ((z.val : ℤ) / C) : ℤ) : ZMod (principalDilogOrder d)) := by
          simp [C]
      _ = z := by rw [Int.mul_ediv_cancel' hz]; simp
set_option maxHeartbeats 1000000 in
theorem principalDilogBicharacter_generator_eq_one_iff (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    principalDilogBicharacter d (principalDilogGenerator d) x = 1 ↔
      ∃ p : IntPhaseSpace, principalDilogTorsion d p = x := by
  rw [principalDilogBicharacter_generator_eq_one_iff_dvd d hd hx,
    principalDilogGroup_pairing_dvd_iff_coords d hd hx]
  constructor
  · rintro ⟨h₀, h₁⟩
    obtain ⟨p₀, hp₀⟩ :=
      (principalDilogTorsion_coordinate_image_iff_dvd d hd (x 0)).mpr h₀
    obtain ⟨p₁, hp₁⟩ :=
      (principalDilogTorsion_coordinate_image_iff_dvd d hd (x 1)).mpr h₁
    refine ⟨![p₀, p₁], ?_⟩
    funext i
    fin_cases i
    · simpa [principalDilogTorsion] using hp₀
    · simpa [principalDilogTorsion] using hp₁
  · rintro ⟨p, hp⟩
    constructor
    · apply (principalDilogTorsion_coordinate_image_iff_dvd d hd (x 0)).mp
      exact ⟨p 0, by simpa [principalDilogTorsion] using congrFun hp 0⟩
    · apply (principalDilogTorsion_coordinate_image_iff_dvd d hd (x 1)).mp
      exact ⟨p 1, by simpa [principalDilogTorsion] using congrFun hp 1⟩
open scoped Classical in
set_option maxHeartbeats 1000000 in
private theorem principalDilogGenerator_geometric_sum (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    ∑ j ∈ Finset.range (d - 3),
        principalDilogBicharacter d (principalDilogGenerator d) x ^ j =
      if ∃ p : IntPhaseSpace, principalDilogTorsion d p = x then (d - 3 : ℕ) else 0 := by
  let ζ := principalDilogBicharacter d (principalDilogGenerator d) x
  have hpow : ζ ^ (d - 3) = 1 := principalDilogBicharacter_generator_pow d hd hx
  by_cases hζ : ζ = 1
  · have hp := (principalDilogBicharacter_generator_eq_one_iff d hd hx).mp hζ
    simp [hp, ζ, hζ]
  · have hsum : (∑ j ∈ Finset.range (d - 3), ζ ^ j) = 0 := by
      have hgeom : (∑ j ∈ Finset.range (d - 3), ζ ^ j) * (ζ - 1) = 0 := by
        simpa [hpow] using geom_sum_mul ζ (d - 3)
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ)
    have hn := (principalDilogBicharacter_generator_eq_one_iff d hd hx).not.mp hζ
    simpa [hn, ζ] using hsum
open scoped Classical in
set_option maxHeartbeats 1000000 in
private theorem sum_principalDilogTorsion_support (d : RankOneDimension)
    [NeZero (principalDilogOrder d)]
    (f : (Fin 2 → ZMod (principalDilogOrder d)) → ℂ) :
    ∑ x : principalDilogGroup d,
        (if ∃ p : IntPhaseSpace, principalDilogTorsion d p = x.val then f x else 0) =
      ∑ c : PhaseSpaceMod d, f (principalDilogTorsionMod d c) := by
  classical
  let e : PhaseSpaceMod d → principalDilogGroup d :=
    fun c => ⟨principalDilogTorsionMod d c, principalDilogTorsionMod_mem d c⟩
  have he : Function.Injective e := by
    intro c c' h
    exact principalDilogTorsionMod_injective d (congrArg Subtype.val h)
  symm
  apply Fintype.sum_of_injective e he
    (fun c => f (principalDilogTorsionMod d c))
    (fun x => if ∃ p : IntPhaseSpace, principalDilogTorsion d p = x.val then f x else 0)
  · intro x hx
    have hn : ¬∃ p : IntPhaseSpace, principalDilogTorsion d p = x.val := by
      rintro ⟨p, hp⟩
      apply hx
      refine ⟨intPhaseSpaceMod d p, ?_⟩
      apply Subtype.ext
      exact (principalDilogTorsionMod_intPhaseSpaceMod d p).trans hp
    simp [hn]
  · intro c
    have hp : ∃ p : IntPhaseSpace,
        principalDilogTorsion d p = (e c).val :=
      ⟨(canonicalPhaseSpaceTransversal d).repr c, rfl⟩
    simp [e, hp]
set_option maxHeartbeats 1000000 in
theorem sum_sum_mul_principalDilogBicharacter_pow (d : RankOneDimension)
    [NeZero (principalDilogOrder d)]
    (f : (Fin 2 → ZMod (principalDilogOrder d)) → ℂ) :
    ∑ j ∈ Finset.range (d - 3), ∑ x : principalDilogGroup d,
        f x * principalDilogBicharacter d (principalDilogGenerator d) x ^ j =
      ((d : ℂ) - 3) * ∑ c : PhaseSpaceMod d, f (principalDilogTorsionMod d c) := by
  classical
  have hcast : ((d - 3 : ℕ) : ℂ) = (d : ℂ) - 3 := by
    simp only [Nat.cast_sub (by omega : 3 ≤ (d : ℕ))]
    norm_num
  calc
    _ = ∑ x : principalDilogGroup d,
          f x * ∑ j ∈ Finset.range (d - 3),
            principalDilogBicharacter d (principalDilogGenerator d) x ^ j := by
          rw [Finset.sum_comm]
          congr 1
          ext x
          rw [Finset.mul_sum]
    _ = ∑ x : principalDilogGroup d,
          if ∃ p : IntPhaseSpace, principalDilogTorsion d p = x.val then
            ((d : ℂ) - 3) * f x else 0 := by
          apply Fintype.sum_congr _ _
          intro x
          rw [principalDilogGenerator_geometric_sum d d.property x.property]
          split_ifs <;> simp [hcast, mul_comm]
    _ = ((d : ℂ) - 3) * ∑ x : principalDilogGroup d,
          if ∃ p : IntPhaseSpace, principalDilogTorsion d p = x.val then f x else 0 := by
          rw [Finset.mul_sum]
          apply Fintype.sum_congr _ _
          intro x
          split_ifs <;> simp
    _ = _ := by rw [sum_principalDilogTorsion_support d f]
set_option maxHeartbeats 1000000 in
theorem card_principalDilogGroup (d : ℕ) (hd : 3 < d) [NeZero (principalDilogOrder d)] :
    Fintype.card (principalDilogGroup d) = principalDilogOrder d := by
  exact card_fixedCharacteristics (principalA d) (principalDilogOrder d)
    (det_principalA_sub_one d hd)
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
open scoped Classical in
def principalDilogValue (d : ℕ) (r : Fin 2 → ℚ) : ℂ :=
  if IsIntegralIndex r then ((Real.sqrt (principalJacobiFactor d) : ℝ) : ℂ)
  else etaMultiplier (principalA d) / sfModularCocycleReal' r (principalA d) (principalRoot d)
open scoped Classical in
def principalDilogValueMinus (d : ℕ) (r : Fin 2 → ℚ) : ℂ :=
  if IsIntegralIndex r then (((Real.sqrt (principalJacobiFactor d))⁻¹ : ℝ) : ℂ)
  else etaMultiplier (principalA d) / sfModularCocycleReal' r (principalA d) (principalRoot d)
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_of_isIntegralIndex (d : ℕ) {r : Fin 2 → ℚ} (hr : IsIntegralIndex r) :
    principalDilogValue d r = ((Real.sqrt (principalJacobiFactor d) : ℝ) : ℂ) := by
  simp only [principalDilogValue, hr, ite_true]
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_of_not_isIntegralIndex (d : ℕ) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) :
    principalDilogValue d r =
      etaMultiplier (principalA d) / sfModularCocycleReal' r (principalA d) (principalRoot d) := by
  simp only [principalDilogValue, hr, ite_false]
set_option maxHeartbeats 1000000 in
theorem principalDilogValueMinus_of_isIntegralIndex (d : ℕ) {r : Fin 2 → ℚ}
    (hr : IsIntegralIndex r) :
    principalDilogValueMinus d r = (((Real.sqrt (principalJacobiFactor d))⁻¹ : ℝ) : ℂ) := by
  simp only [principalDilogValueMinus, hr, ite_true]
set_option maxHeartbeats 1000000 in
theorem principalDilogValueMinus_of_not_isIntegralIndex (d : ℕ) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) :
    principalDilogValueMinus d r = principalDilogValue d r := by
  simp only [principalDilogValueMinus, principalDilogValue, hr, ite_false]
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_ne_zero (d : ℕ) (hd : 3 < d) {r : Fin 2 → ℚ}
    (hr : principalA d ∈ gammaSubgroup r) : principalDilogValue d r ≠ 0 := by
  by_cases h : IsIntegralIndex r
  · rw [principalDilogValue_of_isIntegralIndex d h]
    exact_mod_cast Real.sqrt_ne_zero'.mpr (principalJacobiFactor_pos d hd)
  · rw [principalDilogValue_of_not_isIntegralIndex d h,
      sfModularCocycleReal'_of_mem hr]
    exact div_ne_zero (etaMultiplier_ne_zero _) <|
      sfModularCocycleRealTotal_ne_zero_of_flt_eq_self hr
        (principalRoot_irrational d hd) h
        (fltDenominator_principalA_principalRoot_pos d hd)
        (flt_principalA_principalRoot d hd)
set_option maxHeartbeats 1000000 in
theorem sqrt_principalJacobiFactor_sub_inv (d : ℕ) (hd : 3 < d) :
    Real.sqrt (principalJacobiFactor d) - (Real.sqrt (principalJacobiFactor d))⁻¹ =
      Real.sqrt (principalDilogOrder d) := by
  let s : ℝ := Real.sqrt (principalJacobiFactor d)
  have hs : 1 < s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (one_lt_principalJacobiFactor d hd)
  have hs0 : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  have hsq : s ^ 2 = principalJacobiFactor d :=
    Real.sq_sqrt (le_of_lt (principalJacobiFactor_pos d hd))
  have hsum := principalJacobiFactor_add_inv d hd
  have hcast := cast_principalDilogOrder_eq d hd
  have hnonneg : 0 ≤ s - s⁻¹ := by
    have : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
    linarith
  have hsq' : (s - s⁻¹) ^ 2 = (principalDilogOrder d : ℝ) := by
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
    have hjinv : (principalJacobiFactor d)⁻¹ = (s⁻¹) ^ 2 := by
      rw [← hsq, inv_pow]
    rw [hcast]
    nlinarith
  rw [← Real.sqrt_sq hnonneg, hsq']
set_option maxHeartbeats 1000000 in
theorem principalRoot_pow_three_sub_one_eq_sqrt_mul (d : ℕ) (hd : 3 < d) :
    principalRoot d ^ 3 - 1 =
      Real.sqrt (principalDilogOrder d) * Real.sqrt (principalRoot d ^ 3) := by
  let ε : ℝ := principalRoot d ^ 3
  let s : ℝ := Real.sqrt ε
  let n : ℝ := Real.sqrt (principalDilogOrder d)
  have hε : 1 < ε := one_lt_principalRoot_pow_three d hd
  have hs0 : s ≠ 0 := (Real.sqrt_ne_zero').mpr (by linarith)
  have hsq : s ^ 2 = ε := Real.sq_sqrt (by linarith)
  have hsub : s - s⁻¹ = n := by
    simpa [ε, s, n, principalJacobiFactor_eq_principalRoot_pow_three d hd] using
      sqrt_principalJacobiFactor_sub_inv d hd
  have hmul := congrArg (fun a : ℝ => a * s) hsub
  have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0
  dsimp [ε, s, n] at *
  nlinarith
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_congr (d : ℕ) (hd : 3 < d) {r r' : Fin 2 → ℚ}
    (hr : principalA d ∈ gammaSubgroup r) (h : IsIntegralIndex (r' - r)) :
    principalDilogValue d r' = principalDilogValue d r := by
  have hiff := isIntegralIndex_iff_of_isIntegralIndex_sub h
  by_cases hR : IsIntegralIndex r
  · rw [principalDilogValue_of_isIntegralIndex d hR,
      principalDilogValue_of_isIntegralIndex d (hiff.mpr hR)]
  · have hR' : ¬ IsIntegralIndex r' := fun hh => hR (hiff.mp hh)
    have hr' : principalA d ∈ gammaSubgroup r' := by
      rw [gammaSubgroup_eq_of_isIntegralIndex_sub h]
      exact hr
    rw [principalDilogValue_of_not_isIntegralIndex d hR,
      principalDilogValue_of_not_isIntegralIndex d hR',
      sfModularCocycleReal'_of_mem hr,
      sfModularCocycleReal'_of_mem hr']
    congr 1
    exact sfModularCocycleRealTotal_congr_of_flt_eq_self
      hr hr' (principalRoot_irrational d hd) hR
      (flt_principalA_principalRoot d hd)
      (fltDenominator_principalA_principalRoot_pos d hd) h
set_option maxHeartbeats 1000000 in
theorem principalDilogValueMinus_congr (d : ℕ) (hd : 3 < d)
    {r r' : Fin 2 → ℚ} (hr : principalA d ∈ gammaSubgroup r) (h : IsIntegralIndex (r' - r)) :
    principalDilogValueMinus d r' = principalDilogValueMinus d r := by
  have hiff := isIntegralIndex_iff_of_isIntegralIndex_sub h
  by_cases hR : IsIntegralIndex r
  · rw [principalDilogValueMinus_of_isIntegralIndex d hR,
      principalDilogValueMinus_of_isIntegralIndex d (hiff.mpr hR)]
  · have hR' : ¬ IsIntegralIndex r' := fun hh => hR (hiff.mp hh)
    rw [principalDilogValueMinus_of_not_isIntegralIndex d hR,
      principalDilogValueMinus_of_not_isIntegralIndex d hR']
    exact principalDilogValue_congr d hd hr h
set_option maxHeartbeats 1000000 in
private lemma principalDilogValue_reflection_nonintegral (d : ℕ) (hd : 3 < d)
    {r : Fin 2 → ℚ} (hr : principalA d ∈ gammaSubgroup r)
    (h : ¬ IsIntegralIndex r) :
    principalDilogValue d r * principalDilogValueMinus d (-r) =
      (thetaCharacter r (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)))⁻¹ := by
  have hn : ¬ IsIntegralIndex (-r) :=
    fun hh => h ((isIntegralIndex_neg_iff r).mp hh)
  have hrn := neg_mem_gammaSubgroup hr
  have hj := fltDenominator_principalA_principalRoot_pos d hd
  have hprod := sfModularCocycleRealTotal_mul_neg_eq_character
    (principalRoot_irrational d hd) h hr (principalA_lowerLeft_nonneg d hd)
    hj (flt_principalA_principalRoot d hd)
  have htrace : 0 < (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 +
      (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 := by
    rw [← Matrix.trace_fin_two]
    exact zero_lt_trace_principalA d hd
  rw [principalDilogValue_of_not_isIntegralIndex d h,
    principalDilogValueMinus_of_not_isIntegralIndex d hn,
    principalDilogValue_of_not_isIntegralIndex d hn,
    sfModularCocycleReal'_of_mem hr,
    sfModularCocycleReal'_of_mem hrn,
    div_mul_div_comm, ← pow_two, etaMultiplier_sq_of_trace_pos htrace, hprod]
  field_simp [etaMultiplierSq_ne_zero (principalA d),
    thetaCharacter_ne_zero r (principalA d : (Matrix (Fin 2) (Fin 2) ℤ))]
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_mul_valueMinus_neg (d : ℕ) (hd : 3 < d)
    {r : Fin 2 → ℚ} (hr : principalA d ∈ gammaSubgroup r) :
    principalDilogValue d r * principalDilogValueMinus d (-r) =
      (thetaCharacter r (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)))⁻¹ := by
  by_cases h : IsIntegralIndex r
  · have hn : IsIntegralIndex (-r) := (isIntegralIndex_neg_iff r).mpr h
    rw [principalDilogValue_of_isIntegralIndex d h,
      principalDilogValueMinus_of_isIntegralIndex d hn,
      thetaCharacter_of_isIntegralIndex (principalA d) h, inv_one]
    have hj : Real.sqrt (principalJacobiFactor d) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (principalJacobiFactor_pos d hd)
    exact_mod_cast mul_inv_cancel₀ hj
  · exact principalDilogValue_reflection_nonintegral d hd hr h
set_option maxHeartbeats 1000000 in
private lemma principalDilogValue_cocycle_principalU (d : ℕ) (hd : 3 < d)
    {r : Fin 2 → ℚ} (hr : principalA d ∈ gammaSubgroup r)
    (h : ¬ IsIntegralIndex r) :
    sfModularCocycleReal' (ratVecAction (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) r)
      (principalA d) (principalRoot d) =
    sfModularCocycleReal' r (principalA d) (principalRoot d) := by
  have hcomm := principalU_mul_principalA_mul_inv d
  have hmem : principalA d ∈ gammaSubgroup
      (ratVecAction (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) r) := by
    rw [← hcomm]
    exact mul_mul_inv_mem_gammaSubgroup_ratVecAction hr (principalU d)
  have hjA := fltDenominator_principalA_principalRoot_pos d hd
  have hjU := fltDenominator_principalU_principalRoot_pos d hd
  rw [sfModularCocycleReal'_of_mem hmem, sfModularCocycleReal'_of_mem hr]
  calc
    _ = sfModularCocycleRealTotal _
        (principalU d * principalA d * (principalU d)⁻¹)
        (mul_mul_inv_mem_gammaSubgroup_ratVecAction hr (principalU d))
        (principalRoot d) :=
      (sfModularCocycleRealTotal_congr hcomm _ hmem _).symm
    _ = sfModularCocycleRealTotal _
        (principalU d * principalA d * (principalU d)⁻¹)
        (mul_mul_inv_mem_gammaSubgroup_ratVecAction hr (principalU d))
        (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d)) := by
      rw [flt_principalU_principalRoot d hd]
    _ = _ := sfModularCocycleRealTotal_mul_mul_inv hr (principalU d)
      (principalRoot_irrational d hd) h (flt_principalA_principalRoot d hd) hjA hjU
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_ratVecAction_principalU (d : ℕ) (hd : 3 < d) {r : Fin 2 → ℚ}
    (hr : principalA d ∈ gammaSubgroup r) :
    principalDilogValue d (ratVecAction (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) r) =
      principalDilogValue d r := by
  by_cases h : IsIntegralIndex r
  · have h' := (isIntegralIndex_ratVecAction_iff (principalU d)).mpr h
    rw [principalDilogValue_of_isIntegralIndex d h',
      principalDilogValue_of_isIntegralIndex d h]
  · have h' : ¬ IsIntegralIndex (ratVecAction (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) r) :=
      (isIntegralIndex_ratVecAction_iff (principalU d)).not.mpr h
    rw [principalDilogValue_of_not_isIntegralIndex d h',
      principalDilogValue_of_not_isIntegralIndex d h,
      principalDilogValue_cocycle_principalU d hd hr h]
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_shiftRationalPoint (d : ℕ) (hd : 3 < d) (p : IntPhaseSpace)
    (hp : intPhaseSpaceMod d p ≠ 0) :
    principalDilogValue d (shiftRationalPoint d p) =
      etaMultiplier (principalA d) / principalSFModularCocycleAd d p := by
  have hnot := not_isIntegralIndex_shiftRationalPoint d (by omega) hp
  have hdiv : ¬((d : ℤ) ∣ p 0 ∧ (d : ℤ) ∣ p 1) :=
    fun hh => hp ((intPhaseSpaceMod_eq_zero_iff_dvd d p).mpr hh)
  have hpvec : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> rfl
  rw [principalDilogValue_of_not_isIntegralIndex d hnot,
    shiftRationalPoint_eq_cons,
    sfModularCocycleReal'_principalA d hd (p 0) (p 1) (Or.inr hdiv), hpvec]
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_shiftRationalPoint_eq_sqrt (d : ℕ) (hd : 3 < d)
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p = 0) :
    principalDilogValue d (shiftRationalPoint d p) =
      ((Real.sqrt (principalJacobiFactor d) : ℝ) : ℂ) := by
  have : NeZero d := ⟨by omega⟩
  have hint := isIntegralIndex_shiftRationalPoint_of_mod_eq_zero d p hp
  exact principalDilogValue_of_isIntegralIndex d hint
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_shiftRationalPoint_congr (d : ℕ) (hd : 3 < d) {p p' : IntPhaseSpace}
    (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    principalDilogValue d (shiftRationalPoint d p') =
      principalDilogValue d (shiftRationalPoint d p) := by
  have hr := principalA_mem_gammaSubgroup_shiftRationalPoint d hd p
  exact principalDilogValue_congr d hd hr
    (exists_intCast_shiftRationalPoint_sub_of_mod_eq d (by omega) h)
set_option maxHeartbeats 1000000 in
theorem inv_principalDilogValue_shiftRationalPoint (d : ℕ) (hd : 3 < d)
    (q : IntPhaseSpace) :
    (principalDilogValue d (shiftRationalPoint d q))⁻¹ =
      thetaCharacter (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) *
        principalDilogValueMinus d (shiftRationalPoint d (-q)) := by
  have hmem := principalA_mem_gammaSubgroup_shiftRationalPoint d hd q
  have hFq := principalDilogValue_ne_zero d hd hmem
  have hr := principalDilogValue_mul_valueMinus_neg d hd hmem
  rw [← shiftRationalPoint_neg] at hr
  have hχ := thetaCharacter_ne_zero (shiftRationalPoint d q)
    (principalA d : (Matrix (Fin 2) (Fin 2) ℤ))
  have hχcancel : (thetaCharacter (shiftRationalPoint d q)
      (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)))⁻¹ *
      thetaCharacter (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) = 1 :=
    inv_mul_cancel₀ hχ
  calc
    _ = (principalDilogValue d (shiftRationalPoint d q))⁻¹ *
        ((principalDilogValue d (shiftRationalPoint d q) *
            principalDilogValueMinus d (shiftRationalPoint d (-q))) *
          thetaCharacter (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ))) := by
        rw [hr, hχcancel, mul_one]
    _ = _ := by field_simp
def principalDilogE (d : ℕ) (x : Fin 2 → ZMod (principalDilogOrder d)) : ℂ :=
  principalDilogValue d (zmodCharacteristic (principalDilogOrder d) x)
def principalDilogEMinus (d : ℕ) (x : Fin 2 → ZMod (principalDilogOrder d)) : ℂ :=
  principalDilogValueMinus d (zmodCharacteristic (principalDilogOrder d) x)
set_option maxHeartbeats 1000000 in
theorem principalDilogE_zero (d : ℕ) :
    principalDilogE d 0 = ((Real.sqrt (principalJacobiFactor d) : ℝ) : ℂ) := by
  rw [principalDilogE, zmodCharacteristic_zero]
  exact principalDilogValue_of_isIntegralIndex d (fun i => ⟨0, by simp⟩)
set_option maxHeartbeats 1000000 in
theorem principalDilogEMinus_zero (d : ℕ) :
    principalDilogEMinus d 0 = (((Real.sqrt (principalJacobiFactor d))⁻¹ : ℝ) : ℂ) := by
  rw [principalDilogEMinus, zmodCharacteristic_zero]
  exact principalDilogValueMinus_of_isIntegralIndex d (fun i => ⟨0, by simp⟩)
set_option maxHeartbeats 1000000 in
theorem principalDilogEMinus_of_ne_zero (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ≠ 0) :
    principalDilogEMinus d x = principalDilogE d x := by
  let _ : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  exact principalDilogValueMinus_of_not_isIntegralIndex d
    (fun h => hx ((isIntegralIndex_zmodCharacteristic_iff _ x).mp h))
set_option maxHeartbeats 1000000 in
theorem principalDilogE_ne_zero (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    principalDilogE d x ≠ 0 := by
  exact principalDilogValue_ne_zero d hd ((mem_principalDilogGroup_iff d hd x).mp hx)
set_option maxHeartbeats 1000000 in
theorem principalDilogE_mul_principalDilogEMinus_neg (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    principalDilogE d x * principalDilogEMinus d (-x) = (principalDilogGaussian d x)⁻¹ := by
  let _ : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  have hr := (mem_principalDilogGroup_iff d hd x).mp hx
  have hsub : IsIntegralIndex
      (zmodCharacteristic (principalDilogOrder d) (-x) -
        -(zmodCharacteristic (principalDilogOrder d) x)) := by
    simpa only [sub_neg_eq_add] using
      isIntegralIndex_zmodCharacteristic_neg_add (principalDilogOrder d) x
  have hcongr := principalDilogValueMinus_congr d hd
    (neg_mem_gammaSubgroup hr) hsub
  rw [principalDilogE, principalDilogEMinus, hcongr]
  exact principalDilogValue_mul_valueMinus_neg d hd hr
set_option maxHeartbeats 1000000 in
theorem principalDilogE_mul_principalDilogE_neg (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) (hx0 : x ≠ 0) :
    principalDilogE d x * principalDilogE d (-x) = (principalDilogGaussian d x)⁻¹ := by
  rw [← principalDilogEMinus_of_ne_zero d hd (neg_ne_zero.mpr hx0)]
  exact principalDilogE_mul_principalDilogEMinus_neg d hd hx
set_option maxHeartbeats 1000000 in
theorem principalDilogE_mul_gaussian_mul_E_neg
    (d : ℕ) (hd : 3 < d) {x : Fin 2 → ZMod (principalDilogOrder d)}
    (hx : x ∈ principalDilogGroup d) (hx0 : x ≠ 0) :
    principalDilogE d x * principalDilogGaussian d x * principalDilogE d (-x) = 1 := by
  calc
    _ = (principalDilogE d x * principalDilogE d (-x)) * principalDilogGaussian d x := by ring
    _ = 1 := by
      rw [principalDilogE_mul_principalDilogE_neg d hd hx hx0]
      exact inv_mul_cancel₀ (fixedGaussian_ne_zero (principalA d) (principalDilogOrder d) x)
set_option maxHeartbeats 1000000 in
theorem principalDilogE_zero_sq (d : ℕ) (hd : 3 < d) :
    principalDilogE d 0 ^ 2 =
      (Real.sqrt (principalDilogOrder d) : ℂ) * principalDilogE d 0 + 1 := by
  rw [principalDilogE_zero]
  have hs : Real.sqrt (principalJacobiFactor d) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (principalJacobiFactor_pos d hd)
  have hreal : Real.sqrt (principalJacobiFactor d) ^ 2 =
      Real.sqrt (principalDilogOrder d) * Real.sqrt (principalJacobiFactor d) + 1 := by
    have h := sqrt_principalJacobiFactor_sub_inv d hd
    have hinv := mul_inv_cancel₀ hs
    have hmul := congrArg (fun t : ℝ => t * Real.sqrt (principalJacobiFactor d)) h
    nlinarith [hmul]
  exact_mod_cast hreal
set_option maxHeartbeats 1000000 in
theorem principalDilogE_principalDilogTorsion (d : ℕ) (hd : 3 < d) (p : IntPhaseSpace) :
    principalDilogE d (principalDilogTorsion d p) =
      principalDilogValue d (shiftRationalPoint d p) := by
  have hr := principalA_mem_gammaSubgroup_shiftRationalPoint d hd p
  exact principalDilogValue_congr d hd hr
    (isIntegralIndex_principalDilogTorsion_sub d hd p)
set_option maxHeartbeats 1000000 in
theorem finiteDilogValue_principalA (d : ℕ) :
    finiteDilogValue (principalA d) (principalRoot d) = principalDilogValue d := by
  funext r
  simp only [finiteDilogValue, principalDilogValue,
    fltDenominator_principalA_principalRoot]
end SIC
end
end

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
set_option maxHeartbeats 1000000 in
private lemma principal_sigmaSHonest_sub_int_inv (d : ℕ) (hd : 3 < d) (w : ℝ)
    (n : ℤ) (hlat : SigmaSLatticeFree (principalRoot d) w) :
    (sigmaSHonest (w - n) (principalRoot d))⁻¹ =
      qPochhammerFin n ((w : ℂ) / (principalRoot d : ℂ)) (principalRoot d) *
        (sigmaSHonest w (principalRoot d))⁻¹ := by
  have hpos := principalRoot_pos d hd
  have hshift := sigmaSHonest_lattice_shift w (principalRoot d) 0 (-n) hpos hlat
  have hq : qPochhammerFin n ((w : ℂ) / (principalRoot d : ℂ))
      (-1 / (principalRoot d : ℂ)) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _
      (one_sub_exp_dual_ne_zero hpos hlat)
  have heq : sigmaSHonest (w - n) (principalRoot d) *
      qPochhammerFin n ((w : ℂ) / (principalRoot d : ℂ))
        (-1 / (principalRoot d : ℂ)) = sigmaSHonest w (principalRoot d) := by
    simpa [qPochhammerFin, sub_eq_add_neg] using hshift
  have hperiod' : qPochhammerFin n ((w : ℂ) / (principalRoot d : ℂ))
      (-1 / (principalRoot d : ℂ)) =
        qPochhammerFin n ((w : ℂ) / (principalRoot d : ℂ)) (principalRoot d) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one] using
      qPochhammerFin_principalRoot_neg_inv d hd n
        ((w : ℂ) / (principalRoot d : ℂ))
  calc
    (sigmaSHonest (w - n) (principalRoot d))⁻¹ =
        qPochhammerFin n ((w : ℂ) / (principalRoot d : ℂ))
          (-1 / (principalRoot d : ℂ)) *
          (sigmaSHonest w (principalRoot d))⁻¹ := by
      rw [← heq, mul_inv_rev]
      simp [hq]
    _ = qPochhammerFin n ((w : ℂ) / (principalRoot d : ℂ))
          (principalRoot d) * (sigmaSHonest w (principalRoot d))⁻¹ := by
      rw [hperiod']
set_option maxHeartbeats 1000000 in
private lemma principal_faddeev_word_lattice_free (d : ℕ) (hd : 3 < d)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) :
    SigmaSLatticeFree (principalRoot d)
        (fracSymplecticFormRat r (principalRoot d)) ∧
      SigmaSLatticeFree (principalRoot d)
        (fracSymplecticFormRat r (principalRoot d) / principalRoot d) ∧
      SigmaSLatticeFree (principalRoot d)
        (fracSymplecticFormRat r (principalRoot d) / principalRoot d ^ 2) := by
  have hirr := principalRoot_irrational d hd
  refine ⟨sigmaSLatticeFree_fracSymplecticFormRat hirr hr, ?_, ?_⟩
  · have h := sigmaSLatticeFree_fracSymplecticFormRat_div hirr hr
      (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (by
        rw [fltDenominator_principalU_principalRoot]
        exact (principalRoot_pos d hd).ne')
    rwa [flt_principalU_principalRoot d hd,
      fltDenominator_principalU_principalRoot] at h
  · have h := sigmaSLatticeFree_fracSymplecticFormRat_div hirr hr
      ((principalU d ^ 2 : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (by
        rw [fltDenominator_principalU_sq_principalRoot d hd]
        exact pow_ne_zero _ (principalRoot_pos d hd).ne')
    rwa [flt_principalU_sq_principalRoot d hd,
      fltDenominator_principalU_sq_principalRoot d hd] at h
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_real_eq_inv_word_quotient (d : ℕ) (hd : 3 < d)
    (z : ℝ) (n : ℤ)
    (hlat0 : SigmaSLatticeFree (principalRoot d) z)
    (hlat1 : SigmaSLatticeFree (principalRoot d) (z / principalRoot d))
    (hlat2 : SigmaSLatticeFree (principalRoot d) (z / principalRoot d ^ 2)) :
    principalFaddeev d 0 n z =
      (wordSigmaS z (principalRoot d) (principalA d)
        (principalA_lowerLeft_nonneg d hd) /
        qPochhammerFin n ((z : ℂ) / (principalRoot d : ℂ) ^ 3)
          (principalRoot d))⁻¹ := by
  let ρ := principalRoot d
  have hpos : 0 < ρ := principalRoot_pos d hd
  have hlat2' : SigmaSLatticeFree ρ (z / ρ ^ 2 - n) := by
    simpa [sub_eq_add_neg] using hlat2.add 0 (-n)
  have hf2 := faddeevS_eq_inv_sigmaSHonest (z / ρ ^ 2 - n) ρ hpos hlat2'
  have hf1 := faddeevS_eq_inv_sigmaSHonest (z / ρ) ρ hpos hlat1
  have hf0 := faddeevS_eq_inv_sigmaSHonest z ρ hpos hlat0
  have hf2' : faddeevS ((z : ℂ) / (ρ : ℂ) ^ 2 - n) ρ =
      (sigmaSHonest (z / ρ ^ 2 - n) ρ)⁻¹ := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_intCast] using hf2
  have hf1' : faddeevS ((z : ℂ) / (ρ : ℂ)) ρ =
      (sigmaSHonest (z / ρ) ρ)⁻¹ := by
    simpa only [Complex.ofReal_div] using hf1
  have hshift := principal_sigmaSHonest_sub_int_inv d hd (z / ρ ^ 2) n hlat2
  have hquot : (((z / ρ ^ 2 : ℝ) : ℂ) / (ρ : ℂ)) = (z : ℂ) / (ρ : ℂ) ^ 3 := by
    push_cast
    ring
  rw [principalFaddeev]
  simp only [Int.cast_zero, zero_mul, add_zero]
  rw [wordSigmaS_principalA_eq_triple d hd z (principalA_lowerLeft_nonneg d hd)]
  rw [hf2', hf1', hf0, hshift, hquot]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_fracSymplecticForm (d : ℕ) (hd : 3 < d)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) (hA : principalA d ∈ gammaSubgroup r) :
    principalFaddeev d 0 (nQPInt r (principalA d))
        (fracSymplecticFormRat r (principalRoot d) : ℂ) =
      (sfModularCocycleReal' r (principalA d) (principalRoot d))⁻¹ := by
  let ρ := principalRoot d
  let z := fracSymplecticFormRat r ρ
  let n := nQPInt r (principalA d)
  have h0 := principalA_lowerLeft_nonneg d hd
  obtain ⟨hlat0, hlat1, hlat2⟩ := principal_faddeev_word_lattice_free d hd hr
  have hmod : sfModularCocycleReal' r (principalA d) ρ =
      wordSigmaS z ρ (principalA d) h0 /
        qPochhammerFin n ((z : ℂ) / (ρ : ℂ) ^ 3) ρ := by
    rw [sfModularCocycleReal'_of_mem hA,
      sfModularCocycleRealTotal_of_nonneg hA h0,
      sfModularCocycleReal_eq_of_not_isIntegralIndex hr hA h0,
      fltDenominator_principalA_principalRoot,
      principalJacobiFactor_eq_principalRoot_pow_three d hd,
      flt_principalA_principalRoot d hd]
    simp only [Complex.ofReal_pow]
    rfl
  have hprod := principalFaddeev_real_eq_inv_word_quotient d hd z n
    hlat0 hlat1 hlat2
  simpa only [z, n, ρ, ofReal_fracSymplecticFormRat] using
    hprod.trans (congrArg Inv.inv hmod.symm)
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_eq_etaMultiplier_mul_nQPInt
    (d : ℕ) (hd : 3 < d) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) (hA : principalA d ∈ gammaSubgroup r) :
    principalDilogValue d r = etaMultiplier (principalA d) *
      principalFaddeev d 0 (nQPInt r (principalA d))
        (fracSymplecticFormRat r (principalRoot d)) := by
  rw [principalDilogValue_of_not_isIntegralIndex d hr,
    principalFaddeev_fracSymplecticForm d hd hr hA]
  ring
set_option maxHeartbeats 1000000 in
private lemma principalDilogValue_faddeev_phase (d : ℕ) (hd : 3 < d)
    {r : Fin 2 → ℚ} (hA : principalA d ∈ gammaSubgroup r) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((fracSymplecticFormRat r (principalRoot d) : ℝ) : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I *
      (((fracSymplecticFormRat r (principalRoot d) : ℝ) : ℂ) /
        (principalJacobiFactor d : ℂ) +
        nQPInt r (principalA d) * (principalRoot d : ℂ))) := by
  let ρ := principalRoot d
  let z := fracSymplecticFormRat r ρ
  let N := nQPInt r (principalA d)
  have hJ : fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) ρ ≠ 0 := by
    rw [fltDenominator_principalA_principalRoot]
    exact (principalJacobiFactor_pos d hd).ne'
  obtain ⟨c, hc⟩ := div_fltDenominator_add_nQPInt_mul hA
    (flt_principalA_principalRoot d hd) hJ
  apply exp_two_pi_I_eq_of_sub_intCast _ _ (-c)
  have hc' : (z : ℂ) / (principalJacobiFactor d : ℂ) + N * (ρ : ℂ) =
      (z : ℂ) + c := by
    exact_mod_cast (by simpa only [fltDenominator_principalA_principalRoot] using hc)
  change (z : ℂ) - ((z : ℂ) / (principalJacobiFactor d : ℂ) +
      N * (ρ : ℂ)) = ((-c : ℤ) : ℂ)
  simp only [Int.cast_neg]
  linear_combination -hc'
set_option maxHeartbeats 1000000 in
theorem principalDilogValue_eq_etaMultiplier_mul
    (d : ℕ) (hd : 3 < d) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) (hA : principalA d ∈ gammaSubgroup r) :
    principalDilogValue d r = etaMultiplier (principalA d) *
      principalFaddeev d (-nQPInt r (principalA d)) 0
        (fracSymplecticFormRat r (principalRoot d)) := by
  let ρ := principalRoot d
  let z := fracSymplecticFormRat r ρ
  let N := nQPInt r (principalA d)
  obtain ⟨hlat0, _, hlat2⟩ := principal_faddeev_word_lattice_free d hd hr
  have h₀ : barnesDoubleGammaInv
      ((ρ : ℂ) - ((z : ℂ) + (0 + max (-N) 0 : ℤ) * (ρ : ℂ)))
      1 ρ ≠ 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
      Int.cast_zero, add_zero, zero_add] using
      (hlat0.add (max (-N) 0) 0).faddeevS_den_ne_zero (principalRoot_pos d hd)
  have h₂ : barnesDoubleGammaInv
      ((ρ : ℂ) - ((z : ℂ) / (ρ : ℂ) ^ 2 - (N + min (-N) 0 : ℤ)))
      1 ρ ≠ 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_zero, Complex.ofReal_neg, Int.cast_zero, zero_mul,
      zero_add, add_zero, Int.cast_neg, Int.cast_add, sub_eq_add_neg] using
      (hlat2.add 0 (-(N + min (-N) 0))).faddeevS_den_ne_zero
        (principalRoot_pos d hd)
  have hshift := principalFaddeev_indices_add d hd 0 N (-N) (z : ℂ)
    (by simpa [z, ρ, N, ofReal_fracSymplecticFormRat] using
      principalDilogValue_faddeev_phase d hd hA) h₀ h₂
  have hshift' : principalFaddeev d (-N) 0 (z : ℂ) =
      principalFaddeev d 0 N (z : ℂ) := by
    simpa only [zero_add, add_neg_cancel] using hshift
  rw [principalDilogValue_eq_etaMultiplier_mul_nQPInt d hd hr hA]
  simpa only [z, ρ, N, ofReal_fracSymplecticFormRat] using
    congrArg (etaMultiplier (principalA d) * ·) hshift'.symm
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_zero (d : ℕ) (hd : 3 < d) :
    principalFaddeev d 0 0 0 =
      (sfModularCocycleReal' 0 (principalA d) (principalRoot d))⁻¹ := by
  have hpos := principalRoot_pos d hd
  have hbase := faddeevS_eq_inv_sigmaSBase 0 (principalRoot d) hpos (by norm_num) hpos
  have hA : principalA d ∈ gammaSubgroup 0 := fun _ => ⟨0, by simp⟩
  have h0 := principalA_lowerLeft_nonneg d hd
  rw [sfModularCocycleReal'_of_mem hA,
    sfModularCocycleRealTotal_of_nonneg hA h0,
    sfModularCocycleReal_zero,
    wordSigmaS_principalA_eq_triple d hd 0 h0]
  simp only [Complex.ofReal_zero] at hbase
  simp only [principalFaddeev, zero_div, Int.cast_zero, sub_zero, zero_mul,
    zero_add, sigmaSHonest_zero, hbase, mul_inv_rev]
  ring
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_zero_eq_etaMultiplier (d : ℕ) (hd : 3 < d) :
    principalFaddeev d 0 0 0 =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d) := by
  have hA : principalA d ∈ gammaSubgroup 0 := fun _ => ⟨0, by simp⟩
  have hvalue : sfModularCocycleRealTotal 0 (principalA d) hA (principalRoot d) =
      etaMultiplier (principalA d) /
        ((Real.sqrt (fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ))
          (principalRoot d)) : ℝ) : ℂ) := by
    simpa only [etaMultiplier] using
      (sfModularCocycleRealTotal_zero_of_flt_eq_self
        (principalRoot_irrational d hd) hA
        (fltDenominator_principalA_principalRoot_pos d hd)
        (flt_principalA_principalRoot d hd))
  rw [principalFaddeev_zero d hd, sfModularCocycleReal'_of_mem hA,
    hvalue, inv_div, fltDenominator_principalA_principalRoot,
    principalJacobiFactor_eq_principalRoot_pow_three d hd]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
abbrev principalDilogUAction (d : ℕ) (x : Fin 2 → ZMod (principalDilogOrder d)) :
    Fin 2 → ZMod (principalDilogOrder d) :=
  residueMulVec (principalU d) (principalDilogOrder d) x
set_option maxHeartbeats 1000000 in
theorem principalDilogUAction_apply (d : ℕ) (x : Fin 2 → ZMod (principalDilogOrder d)) :
    principalDilogUAction d x =
      ![((d : ZMod (principalDilogOrder d)) - 1) * x 0 - x 1, x 0] := by
  funext i
  fin_cases i <;>
    simp [principalDilogUAction, residueMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      coe_principalU, Matrix.map_apply, sub_eq_add_neg]
set_option maxHeartbeats 1000000 in
theorem principalDilogUAction_mem (d : ℕ) (_hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    principalDilogUAction d x ∈ principalDilogGroup d := by
  exact residueMulVec_mem_fixedCharacteristics (principalU d) (principalA d)
    (principalDilogOrder d) (principalU_mul_principalA_mul_inv d) hx
set_option maxHeartbeats 1000000 in
theorem principalDilogUAction_principalDilogGenerator (d : ℕ) (hd : 3 < d) :
    principalDilogUAction d (principalDilogGenerator d) = principalDilogGenerator d := by
  have hN := natCast_sq_mul_natCast_sub_three_eq_zero d hd
  rw [principalDilogUAction_apply]
  funext i
  fin_cases i <;> simp [principalDilogGenerator]
  linear_combination hN
set_option maxHeartbeats 1000000 in
theorem principalDilogE_principalDilogUAction (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    principalDilogE d (principalDilogUAction d x) = principalDilogE d x := by
  let r := zmodCharacteristic (principalDilogOrder d) x
  have hr : principalA d ∈ gammaSubgroup r :=
    (mem_principalDilogGroup_iff d hd x).mp hx
  have : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  have hsub := isIntegralIndex_residueMulVec_sub
    (principalU d) (principalDilogOrder d) x
  have hrev : IsIntegralIndex
      (ratVecAction (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) r -
        zmodCharacteristic (principalDilogOrder d) (principalDilogUAction d x)) := by
    simpa only [neg_sub] using (isIntegralIndex_neg_iff _).mpr hsub
  have hr' : principalA d ∈ gammaSubgroup
      (ratVecAction (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) r) :=
    mem_gammaSubgroup_of_isIntegralIndex_sub hrev
      ((mem_principalDilogGroup_iff d hd _).mp (principalDilogUAction_mem d hd hx))
  unfold principalDilogE
  rw [principalDilogValue_congr d hd hr'
    hsub]
  exact principalDilogValue_ratVecAction_principalU d hd hr
abbrev principalDilogOfLattice (d : ℕ) (k : IntPhaseSpace) :
    Fin 2 → ZMod (principalDilogOrder d) :=
  latticeCharacteristic (principalA d) (principalDilogOrder d) k
set_option maxHeartbeats 1000000 in
theorem principalDilogOfLattice_apply (d : ℕ) (k : IntPhaseSpace) :
    principalDilogOfLattice d k =
      ![(((d : ℤ) * k 0 - (d : ℤ) * ((d : ℤ) - 2) * k 1 : ℤ) :
          ZMod (principalDilogOrder d)),
        (((d : ℤ) * ((d : ℤ) - 2) * k 0 -
          (d : ℤ) * ((d : ℤ) ^ 2 - 3 * d + 1) * k 1 : ℤ) :
          ZMod (principalDilogOrder d))] := by
  funext i
  fin_cases i <;>
    simp [principalDilogOfLattice, latticeCharacteristic, coe_principalA,
      Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring
set_option maxHeartbeats 1000000 in
theorem principalDilogOfLattice_mem (d : ℕ) (hd : 3 < d) (k : IntPhaseSpace) :
    principalDilogOfLattice d k ∈ principalDilogGroup d := by
  exact latticeCharacteristic_mem (principalA d) (principalDilogOrder d) k
    (det_principalA_sub_one d hd)
set_option maxHeartbeats 1000000 in
private theorem principalDilogOfLattice_pairing_lift_congr (d : ℕ) (hd : 3 < d)
    (k q : IntPhaseSpace) {r : Fin 2 → ℚ}
    (hk : ∀ i, ratVecAction (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) r i - r i = (k i : ℚ))
    (he : IsIntegralIndex
      (zmodCharacteristic (principalDilogOrder d) (principalDilogOfLattice d k) - r)) :
    thetaBicharacter
        (zmodCharacteristic (principalDilogOrder d) (principalDilogOfLattice d k))
        (zmodCharacteristic (principalDilogOrder d) (principalDilogTorsion d q))
        (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      thetaBicharacter r (shiftRationalPoint d q) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  let s := shiftRationalPoint d q
  let r' := zmodCharacteristic (principalDilogOrder d) (principalDilogOfLattice d k)
  let s' := zmodCharacteristic (principalDilogOrder d) (principalDilogTorsion d q)
  have hr : principalA d ∈ gammaSubgroup r :=
    mem_gammaSubgroup_of_isIntegralIndex (by
      intro i
      exact ⟨k i, by simpa [Pi.sub_apply] using hk i⟩)
  have hs : principalA d ∈ gammaSubgroup s :=
    principalA_mem_gammaSubgroup_shiftRationalPoint d hd q
  have hr' : principalA d ∈ gammaSubgroup r' :=
    mem_gammaSubgroup_of_isIntegralIndex_sub he hr
  have he' : IsIntegralIndex (s' - s) :=
    isIntegralIndex_principalDilogTorsion_sub d hd q
  have hleft := thetaBicharacter_add_of_isIntegralIndex_left (principalA d) hr hs he
  have hright := thetaBicharacter_add_of_isIntegralIndex_left (principalA d) hs hr' he'
  have hidx : r + (r' - r) = r' := by abel
  have hidx' : s + (s' - s) = s' := by abel
  rw [hidx] at hleft
  rw [hidx'] at hright
  change thetaBicharacter r' s' _ = thetaBicharacter r s _
  rw [thetaBicharacter_comm r' s', hright,
    ← thetaBicharacter_comm r' s, hleft]
set_option maxHeartbeats 1000000 in
theorem principalDilogBicharacter_ofLattice_torsion
    (d : RankOneDimension) (k q : IntPhaseSpace) :
    principalDilogBicharacter d (principalDilogOfLattice d k) (principalDilogTorsion d q) =
      standardRoot d ^ intSymplecticForm q k := by
  have : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d d.property
  let r := latticeCharacteristicLift (principalA d) (principalDilogOrder d) k
  have hk : ∀ i, ratVecAction (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) r i - r i =
      (k i : ℚ) := fun i => by
    simpa only [r, Pi.sub_apply] using congrFun
      (ratVecAction_latticeCharacteristicLift_sub (principalA d)
        (principalDilogOrder d) (det_principalA_sub_one d d.property) k) i
  have he : IsIntegralIndex
      (zmodCharacteristic (principalDilogOrder d) (principalDilogOfLattice d k) - r) := by
    simpa only [principalDilogOfLattice, r] using
      (isIntegralIndex_latticeCharacteristic_sub_lift
        (principalA d) (principalDilogOrder d) k)
  change thetaBicharacter
    (zmodCharacteristic (principalDilogOrder d) (principalDilogOfLattice d k))
    (zmodCharacteristic (principalDilogOrder d) (principalDilogTorsion d q))
    (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) = _
  rw [principalDilogOfLattice_pairing_lift_congr d d.property k q hk he]
  exact thetaBicharacter_shiftRationalPoint_principalA d hk q
def principalDilogDualVectorConj (d : ℕ) (p : IntPhaseSpace) :
    Fin 2 → ZMod (principalDilogOrder d) :=
  principalDilogOfLattice d ![-(p 0 + p 1), p 0]
set_option maxHeartbeats 1000000 in
theorem principalDilogDualVectorConj_mem (d : ℕ) (hd : 3 < d) (p : IntPhaseSpace) :
    principalDilogDualVectorConj d p ∈ principalDilogGroup d :=
  principalDilogOfLattice_mem d hd _
set_option maxHeartbeats 1000000 in
theorem principalDilogUAction_dualVectorConj (d : ℕ) (hd : 3 < d)
    (p : IntPhaseSpace) :
    principalDilogUAction d (principalDilogDualVectorConj d p) =
      principalDilogTorsion d p + principalDilogDualVectorConj d p := by
  have hN := natCast_sq_mul_natCast_sub_three_eq_zero d hd
  rw [principalDilogUAction_apply]
  funext i
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, principalDilogDualVectorConj,
      principalDilogOfLattice_apply, Fin.isValue, neg_add_rev, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Int.cast_add, Int.cast_neg, Int.cast_ofNat, Int.cast_pow,
      Int.cast_one, Fin.zero_eta, Pi.add_apply, principalDilogTorsion,
      Nat.cast_mul]
    rw [Nat.cast_sub (by omega : 3 ≤ d)]
    norm_num
    ring
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, principalDilogDualVectorConj,
      principalDilogOfLattice_apply, Fin.isValue, neg_add_rev, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Int.cast_add, Int.cast_neg, Int.cast_ofNat, Int.cast_pow,
      Int.cast_one, Fin.mk_one, Pi.add_apply, principalDilogTorsion,
      Nat.cast_mul]
    rw [Nat.cast_sub (by omega : 3 ≤ d)]
    norm_num
    linear_combination (p 0 : ZMod (principalDilogOrder d)) * hN
set_option maxHeartbeats 1000000 in
theorem principalDilogUAction_dualVectorConj_add_nsmul
    (d : ℕ) (hd : 3 < d) (p : IntPhaseSpace) (j : ℕ) :
    principalDilogUAction d (principalDilogDualVectorConj d p +
      j • principalDilogGenerator d) =
      principalDilogTorsion d p + principalDilogDualVectorConj d p +
        j • principalDilogGenerator d := by
  change residueMulVec (principalU d) (principalDilogOrder d) _ = _
  rw [residueMulVec_add, residueMulVec_nsmul]
  change principalDilogUAction d (principalDilogDualVectorConj d p) +
    j • principalDilogUAction d (principalDilogGenerator d) = _
  rw [principalDilogUAction_dualVectorConj d hd p,
    principalDilogUAction_principalDilogGenerator d hd]
set_option maxHeartbeats 1000000 in
theorem principalDilogE_dualVectorConj_add_nsmul (d : ℕ) (hd : 3 < d)
    (p : IntPhaseSpace) (j : ℕ) :
    principalDilogE d (principalDilogDualVectorConj d p + j • principalDilogGenerator d) =
      principalDilogE d
        (principalDilogTorsion d p + principalDilogDualVectorConj d p +
          j • principalDilogGenerator d) := by
  have hm : principalDilogDualVectorConj d p + j • principalDilogGenerator d ∈
      principalDilogGroup d :=
    AddSubgroup.add_mem _ (principalDilogDualVectorConj_mem d hd p)
      (AddSubgroup.nsmul_mem _ (principalDilogGenerator_mem d hd) j)
  have hU : principalDilogUAction d
      (principalDilogDualVectorConj d p + j • principalDilogGenerator d) =
      principalDilogTorsion d p + principalDilogDualVectorConj d p +
        j • principalDilogGenerator d :=
    principalDilogUAction_dualVectorConj_add_nsmul d hd p j
  rw [← hU, principalDilogE_principalDilogUAction d hd hm]
set_option maxHeartbeats 1000000 in
theorem principalDilogTorsion_add_dualVectorConj_add_nsmul_ne_zero (d : ℕ)
    (hd : 3 < d) (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p ≠ 0) (j : ℕ) :
    principalDilogTorsion d p + principalDilogDualVectorConj d p +
      j • principalDilogGenerator d ≠ 0 := by
  have hv : principalDilogTorsion d p ≠ 0 :=
    (principalDilogTorsion_eq_zero_iff d hd p).not.mpr hp
  intro h
  have hU : principalDilogUAction d
      (principalDilogDualVectorConj d p + j • principalDilogGenerator d) = 0 := by
    rw [principalDilogUAction_dualVectorConj_add_nsmul d hd p j]
    exact h
  have hz := (residueMulVec_eq_zero_iff (principalU d) (principalDilogOrder d) _).mp hU
  have hh : principalDilogTorsion d p +
      (principalDilogDualVectorConj d p + j • principalDilogGenerator d) = 0 := by
    simpa [add_assoc] using h
  rw [hz, add_zero] at hh
  exact hv hh
end SIC
end
end
