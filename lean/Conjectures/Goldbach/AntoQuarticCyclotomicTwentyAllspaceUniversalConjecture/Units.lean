import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Base
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001

/-!
Adapted from @zhengjieji, Seven.Part001 (commit 108bb05fa).
Licensed under the Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0

The real period c of a twentieth root has four conjugates. The rotation
ζ ↦ ζ³ moves c through c, c³ − 3c, −c and −(c³ − 3c). The product of
the four conjugates of 1 + c is one. The first two
units have relative norm one down to the quadratic subfield. The other
two embeddings thus have opposite logarithms, and the logarithmic
coordinates are related by quarter turns.
-/
section
open scoped ComplexConjugate
open NumberField IsCyclotomicExtension
namespace Twenty
noncomputable section

export Seven (large_den proj projection_count)

def realPeriod : O := root20 + root20 ^ 19

theorem period_equation :
    realPeriod ^ 4 - 5 * realPeriod ^ 2 + 5 = 0 := by
  have ht : root20 * realPeriod = root20 ^ 2 + 1 := by
    unfold realPeriod
    rw [mul_add, ← sq, ← pow_succ', primitive.pow_eq_one]
  apply mul_left_cancel₀ (pow_ne_zero 4 (primitive.ne_zero (by decide)))
  rw [mul_zero]
  calc
    _ = (root20 * realPeriod)^4 - 5 * root20^2 * (root20 * realPeriod)^2 +
          5 * root20^4 := by ring
    _ = 0 := by rw [ht]; linear_combination root_equation

def embedO : O →+* ℂ :=
  (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom.comp (algebraMap O K)

theorem embedO_injective : Function.Injective embedO :=
  (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).injective.comp
    RingOfIntegers.coe_injective

lemma periodRotate_period : periodRotate realPeriod = realPeriod ^ 3 - 3 * realPeriod := by
  unfold realPeriod
  rw [map_add, map_pow, periodRotate_root]
  linear_combination -3 * (root20 + root20^19) * primitive.pow_eq_one

def periodA := 1 + realPeriod
def periodB := 1 + (realPeriod ^ 3 - 3 * realPeriod)
def periodC := 1 - realPeriod
def periodD := 1 - (realPeriod ^ 3 - 3 * realPeriod)

theorem periods_product : periodA * periodB * periodC * periodD = 1 := by
  unfold periodA periodB periodC periodD
  linear_combination (realPeriod^4 - 2*realPeriod^2) * period_equation

lemma periodRotate_A : periodRotate periodA = periodB := by
  rw [periodA, map_add, map_one, periodRotate_period, periodB]

lemma periodRotate_B : periodRotate periodB = periodC := by
  rw [periodB, map_add, map_one, map_sub, map_pow, map_mul, map_ofNat,
    periodRotate_period, periodC]
  linear_combination (realPeriod^5 - 4*realPeriod^3 + 2*realPeriod) * period_equation

lemma periodRotate_C : periodRotate periodC = periodD := by
  rw [periodC, map_sub, map_one, periodRotate_period, periodD]

private def squaredUnit (x y : O) (h : x * y = 1) : Oˣ :=
  ⟨x ^ 2, y ^ 2, by rw [← mul_pow, h, one_pow],
    by rw [mul_comm, ← mul_pow, h, one_pow]⟩

def realUnit₁ : Oˣ :=
  squaredUnit (periodA * periodB) (periodC * periodD)
    (by rw [← mul_assoc, periods_product])

def realUnit₂ : Oˣ :=
  squaredUnit (periodB * periodC) (periodD * periodA)
    (by exact Eq.trans (by ac_rfl) periods_product)

def realUnit₃ : Oˣ :=
  squaredUnit (periodA * periodC) (periodB * periodD)
    (by exact Eq.trans (by ac_rfl) periods_product)

lemma realUnit₁_val : (realUnit₁ : O) = (periodA * periodB)^2 := rfl
lemma realUnit₂_val : (realUnit₂ : O) = (periodB * periodC)^2 := rfl
lemma realUnit₃_val : (realUnit₃ : O) = (periodA * periodC)^2 := rfl

lemma periodRotate_unit₁ :
    Units.map periodRotate.toMonoidHom realUnit₁ = realUnit₂ := by
  apply Units.ext
  change periodRotate ((periodA * periodB)^2) = (periodB * periodC)^2
  rw [map_pow, map_mul, periodRotate_A, periodRotate_B]

lemma periodRotate_unit₂ :
    Units.map periodRotate.toMonoidHom realUnit₂ = realUnit₁⁻¹ := by
  apply Units.ext
  change periodRotate ((periodB * periodC)^2) = (periodC * periodD)^2
  rw [map_pow, map_mul, periodRotate_B, periodRotate_C]

lemma periodRotate_unit₃ :
    Units.map periodRotate.toMonoidHom realUnit₃ = realUnit₃⁻¹ := by
  apply Units.ext
  change periodRotate ((periodA * periodC)^2) = (periodB * periodD)^2
  rw [map_pow, map_mul, periodRotate_A, periodRotate_C]

def unitPair (j n : ℤ) := realUnit₁ ^ j * realUnit₂ ^ n

def unitLog (σ : O →+* ℂ) (u : Oˣ) := Real.log ‖σ (u : O)‖

lemma unitLog_mul (σ : O →+* ℂ) (u v : Oˣ) :
    unitLog σ (u * v) = unitLog σ u + unitLog σ v := by
  unfold unitLog
  rw [Units.val_mul, map_mul, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (u.isUnit.map σ).ne_zero)
    (norm_ne_zero_iff.mpr (v.isUnit.map σ).ne_zero)]

lemma unitLog_zpow (σ : O →+* ℂ) (u : Oˣ) (j : ℤ) :
    unitLog σ (u ^ j) = (j : ℝ) * unitLog σ u := by
  have h : σ (↑(u ^ j) : O) = σ (u : O) ^ j := by
    change (↑(Units.map σ.toMonoidHom (u ^ j)) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  unfold unitLog
  rw [h, norm_zpow, Real.log_zpow]

lemma unitLog_rotate (σ : O →+* ℂ) (u : Oˣ) :
    unitLog (σ.comp periodRotate) u = unitLog σ (Units.map periodRotate.toMonoidHom u) := rfl

def logAlpha := unitLog embedO realUnit₁
def logBeta := unitLog embedO realUnit₂

lemma unitPair_log₁ (j n : ℤ) :
    unitLog embedO (unitPair j n) = (j : ℝ) * logAlpha + (n : ℝ) * logBeta := by
  rw [unitPair, unitLog_mul, unitLog_zpow, unitLog_zpow]
  rfl

lemma periodRotate_unitPair (j n : ℤ) :
    Units.map periodRotate.toMonoidHom (unitPair j n) = unitPair (-n) j := by
  rw [unitPair, map_mul, map_zpow, map_zpow, periodRotate_unit₁, periodRotate_unit₂,
    inv_zpow, unitPair, zpow_neg, mul_comm]

lemma unitPair_log₂ (j n : ℤ) :
    unitLog (embedO.comp periodRotate) (unitPair j n) =
      (j : ℝ) * logBeta + (n : ℝ) * (-logAlpha) := by
  rw [unitLog_rotate, periodRotate_unitPair, unitPair_log₁, Int.cast_neg]
  ring

lemma unitPair_log₃ (j n : ℤ) :
    unitLog ((embedO.comp periodRotate).comp periodRotate) (unitPair j n) =
      (j : ℝ) * (-logAlpha) + (n : ℝ) * (-logBeta) := by
  rw [unitLog_rotate, periodRotate_unitPair, unitPair_log₂, Int.cast_neg]
  ring

lemma unitPair_log₄ (j n : ℤ) :
    unitLog (((embedO.comp periodRotate).comp periodRotate).comp periodRotate) (unitPair j n) =
      (j : ℝ) * (-logBeta) + (n : ℝ) * logAlpha := by
  rw [unitLog_rotate, periodRotate_unitPair, unitPair_log₃, Int.cast_neg]
  ring

/-- The chosen period maps into the real line at the distinguished place. -/
lemma embedO_period_real : conj (embedO realPeriod) = embedO realPeriod := by
  have hr := primitive.map_of_injective embedO_injective
  have hn := hr.norm'_eq_one (by decide)
  have hi : conj (embedO root20) = embedO root20 ^ 19 := by
    rw [← Complex.inv_eq_conj hn]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hr.pow_eq_one])
  unfold realPeriod
  rw [map_add, map_pow, ← hi, map_add, starRingEnd_self_apply, add_comm]

lemma norm_real_square {x : ℂ} (hx : conj x = x) :
    x ^ 2 = (↑‖x ^ 2‖ : ℂ) := by
  rw [norm_pow, Complex.sq_norm, ← Complex.mul_conj, hx, sq]

lemma unitPair_real (j n : ℤ) : embedO (unitPair j n : O) = (↑‖embedO (unitPair j n : O)‖ : ℂ) := by
  have hpow (u : Oˣ) (k : ℤ) :
      embedO (↑(u ^ k) : O) = embedO (u : O) ^ k := by
    change (↑(Units.map embedO.toMonoidHom (u ^ k)) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have ha : conj (embedO periodA) = embedO periodA := by
    simp only [periodA, map_add, map_one, embedO_period_real]
  have hb : conj (embedO periodB) = embedO periodB := by
    simp only [periodB, map_add, map_one, map_sub, map_pow, map_mul, map_ofNat, embedO_period_real]
  have hc : conj (embedO periodC) = embedO periodC := by
    simp only [periodC, map_sub, map_one, embedO_period_real]
  have h₁ : embedO (realUnit₁ : O) = (↑‖embedO (realUnit₁ : O)‖ : ℂ) := by
    rw [realUnit₁_val, map_pow, map_mul]
    exact norm_real_square (by rw [map_mul, ha, hb])
  have h₂ : embedO (realUnit₂ : O) = (↑‖embedO (realUnit₂ : O)‖ : ℂ) := by
    rw [realUnit₂_val, map_pow, map_mul]
    exact norm_real_square (by rw [map_mul, hb, hc])
  rw [unitPair, Units.val_mul, map_mul, hpow, hpow, norm_mul, norm_zpow, norm_zpow,
    Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_zpow]
  exact congrArg₂ (· * ·) (congrArg (· ^ j) h₁) (congrArg (· ^ n) h₂)

theorem unitPair_embedded (j n : ℤ) :
    embedO (unitPair j n : O) =
      (↑(Real.exp ((j : ℝ) * logAlpha + (n : ℝ) * logBeta)) : ℂ) := by
  rw [← unitPair_log₁, unitLog, Real.exp_log
    (norm_pos_iff.mpr ((unitPair j n).isUnit.map embedO).ne_zero)]
  exact unitPair_real j n

theorem unitPair_eq_one_of_log_eq_zero (j n : ℤ)
    (h : (j : ℝ) * logAlpha + (n : ℝ) * logBeta = 0) : unitPair j n = 1 := by
  apply Units.ext
  apply embedO_injective
  rw [unitPair_embedded, h, Real.exp_zero, Complex.ofReal_one, Units.val_one, map_one]

theorem logAlpha_ne_zero : logAlpha ≠ 0 := by
  intro h
  have hu := unitPair_eq_one_of_log_eq_zero 1 0 (by simp [h])
  simp only [unitPair, zpow_one, zpow_zero, mul_one] at hu
  have hx : (periodA * periodB)^2 = 1 := by rw [← realUnit₁_val, hu, Units.val_one]
  unfold periodA periodB at hx
  have hc : (10 : O) = 0 := by
    linear_combination
      (-2*realPeriod^3 + 10*realPeriod - 5) * hx +
      (2*realPeriod^7 + 4*realPeriod^6 - 10*realPeriod^5 - 15*realPeriod^4 +
        14*realPeriod^3 + 8*realPeriod^2 - 4*realPeriod + 2) * period_equation
  norm_num at hc

theorem log_det_pos : 0 < logAlpha ^ 2 + logBeta ^ 2 := by
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero logAlpha_ne_zero) (sq_nonneg _)

theorem log_relation (j n : ℤ) (h : (j : ℝ) * logAlpha + (n : ℝ) * logBeta = 0) :
    j = 0 ∧ n = 0 := by
  have h₂ := unitPair_log₂ j n
  rw [unitPair_eq_one_of_log_eq_zero j n h] at h₂
  have h0 : unitLog (embedO.comp periodRotate) 1 = 0 := by simp [unitLog]
  rw [h0] at h₂
  have hj : (j : ℝ) * (logAlpha ^ 2 + logBeta ^ 2) = 0 := by
    linear_combination logAlpha * h - logBeta * h₂
  have hn : (n : ℝ) * (logAlpha ^ 2 + logBeta ^ 2) = 0 := by
    linear_combination logBeta * h + logAlpha * h₂
  exact ⟨Int.cast_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right log_det_pos.ne'),
    Int.cast_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right log_det_pos.ne')⟩

theorem logRatio_irrational : Irrational (logBeta / logAlpha) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  have hc := (div_eq_div_iff logAlpha_ne_zero (by exact_mod_cast hb : (b : ℝ) ≠ 0)).mp hab
  exact hb (log_relation (-a) b (by rw [Int.cast_neg]; linarith)).2

theorem unitPair_injective : Function.Injective (fun x : ℤ × ℤ => unitPair x.1 x.2) := by
  rintro ⟨j,n⟩ ⟨k,m⟩ h
  have hl := congrArg (unitLog embedO) h
  change unitLog embedO (unitPair j n) = unitLog embedO (unitPair k m) at hl
  rw [unitPair_log₁, unitPair_log₁] at hl
  obtain ⟨hj, hn⟩ := log_relation (j - k) (n - m) (by rw [Int.cast_sub, Int.cast_sub]; linarith)
  exact Prod.ext (sub_eq_zero.mp hj) (sub_eq_zero.mp hn)

theorem unitPair_add (j n k m : ℤ) :
    unitPair (j + k) (n + m) = unitPair j n * unitPair k m := by
  rw [unitPair, unitPair, unitPair, zpow_add, zpow_add]
  ac_rfl

theorem unitPair_zpow (j n k : ℤ) :
    unitPair j n ^ k = unitPair (j * k) (n * k) := by
  rw [unitPair, unitPair, mul_zpow, zpow_mul, zpow_mul]

lemma unitPair_zero : unitPair 0 0 = 1 := by simp [unitPair]

/-- The integer lattice acts by a faithful multiplicative group of units. -/
def unitLattice : Multiplicative (ℤ × ℤ) →* Oˣ where
  toFun a := unitPair a.toAdd.1 a.toAdd.2
  map_one' := unitPair_zero
  map_mul' _ _ := unitPair_add _ _ _ _

theorem unitLattice_injective : Function.Injective unitLattice := by
  intro a b h
  have ha : a.toAdd = b.toAdd := unitPair_injective h
  exact congrArg Multiplicative.ofAdd ha

theorem unitPair_nonTorsion {j n : ℤ} (h : (j,n) ≠ (0,0)) :
    ¬ IsOfFinOrder (unitPair j n) := by
  intro hf
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk'' : unitPair (j * k) (n * k) = unitPair 0 0 := by
    rw [← unitPair_zpow, zpow_natCast, he, unitPair_zero]
  have hprod : (j * (k : ℤ), n * (k : ℤ)) = (0,0) := unitPair_injective hk''
  obtain ⟨hj, hn⟩ := Prod.mk.inj hprod
  exact h (Prod.ext ((mul_eq_zero.mp hj).resolve_right hk')
    ((mul_eq_zero.mp hn).resolve_right hk'))

theorem realUnit₁_nonTorsion : ¬ IsOfFinOrder realUnit₁ := by
  simpa only [unitPair, zpow_one, zpow_zero, mul_one] using
    unitPair_nonTorsion (j := 1) (n := 0) (by decide)

theorem realUnit₂_nonTorsion : ¬ IsOfFinOrder realUnit₂ := by
  simpa only [unitPair, zpow_one, zpow_zero, one_mul] using
    unitPair_nonTorsion (j := 0) (n := 1) (by decide)

theorem unitPair_embedded₂ (j n : ℤ) :
    (embedO.comp periodRotate) (unitPair j n : O) =
      (↑(Real.exp ((j : ℝ) * logBeta + (n : ℝ) * (-logAlpha))) : ℂ) := by
  change embedO (↑(Units.map periodRotate.toMonoidHom (unitPair j n)) : O) = _
  rw [periodRotate_unitPair, unitPair_embedded, Int.cast_neg]
  congr 2
  ring

theorem unitPair_embedded₃ (j n : ℤ) :
    ((embedO.comp periodRotate).comp periodRotate) (unitPair j n : O) =
      (↑(Real.exp ((j : ℝ) * (-logAlpha) + (n : ℝ) * (-logBeta))) : ℂ) := by
  change (embedO.comp periodRotate) (↑(Units.map periodRotate.toMonoidHom (unitPair j n)) : O) = _
  rw [periodRotate_unitPair, unitPair_embedded₂, Int.cast_neg]
  congr 2
  ring

end
end Twenty
end

-- UnitStrip
section
namespace Twenty
noncomputable section

def unitScale (m : ℕ) (u : ℤ × ℤ) := unitPair u.1 u.2 ^ m

lemma unitScale_mul (m : ℕ) (u v : ℤ × ℤ) :
    unitScale m (u + v) = unitScale m u * unitScale m v := by
  simp only [unitScale, Prod.fst_add, Prod.snd_add, unitPair_add, mul_pow]

lemma unitScale_zero (m : ℕ) : unitScale m 0 = 1 := by
  change unitPair 0 0 ^ m = 1
  rw [unitPair_zero, one_pow]

lemma unitScale_div (m : ℕ) (u v : ℤ × ℤ) :
    unitScale m (u - v) = unitScale m u / unitScale m v := by
  rw [eq_div_iff_mul_eq', ← unitScale_mul, sub_add_cancel]

def unitScaleHom (m : ℕ) : Multiplicative (ℤ × ℤ) →* Oˣ where
  toFun a := unitScale m a.toAdd
  map_one' := unitScale_zero m
  map_mul' _ _ := unitScale_mul m _ _

lemma unitScale_injective {m : ℕ} (hm : 0 < m) : Function.Injective (unitScale m) := by
  intro u v h
  have h₀ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold unitScale at h
  rw [← zpow_natCast, ← zpow_natCast, unitPair_zpow, unitPair_zpow] at h
  have hp : (u.1 * (m : ℤ), u.2 * m) = (v.1 * (m : ℤ), v.2 * m) := unitPair_injective h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hp
  exact Prod.ext (mul_right_cancel₀ h₀ h₁) (mul_right_cancel₀ h₀ h₂)

def uLog₁ (m : ℕ) (u : ℤ × ℤ) := unitLog embedO (unitScale m u)
def uLog₂ (m : ℕ) (u : ℤ × ℤ) := unitLog (embedO.comp periodRotate) (unitScale m u)
def uLog₃ (m : ℕ) (u : ℤ × ℤ) :=
  unitLog ((embedO.comp periodRotate).comp periodRotate) (unitScale m u)

def uLog₄ (m : ℕ) (u : ℤ × ℤ) :=
  unitLog (((embedO.comp periodRotate).comp periodRotate).comp periodRotate) (unitScale m u)

lemma uLog₁_eq (m : ℕ) (u : ℤ × ℤ) :
    uLog₁ m u = (m : ℝ) * (u.1 * logAlpha + u.2 * logBeta) := by
  rw [uLog₁, unitScale, ← zpow_natCast, unitLog_zpow, Int.cast_natCast, unitPair_log₁]

lemma uLog₂_eq (m : ℕ) (u : ℤ × ℤ) :
    uLog₂ m u = (m : ℝ) * (u.1 * logBeta + u.2 * (-logAlpha)) := by
  rw [uLog₂, unitScale, ← zpow_natCast, unitLog_zpow, Int.cast_natCast, unitPair_log₂]

lemma uLog₃_eq (m : ℕ) (u : ℤ × ℤ) :
    uLog₃ m u = -uLog₁ m u := by
  rw [uLog₃, unitScale, ← zpow_natCast, unitLog_zpow, Int.cast_natCast, unitPair_log₃,
    uLog₁_eq]
  ring

lemma uLog₄_eq (m : ℕ) (u : ℤ × ℤ) :
    uLog₄ m u = -uLog₂ m u := by
  rw [uLog₄, unitScale, ← zpow_natCast, unitLog_zpow, Int.cast_natCast, unitPair_log₄,
    uLog₂_eq]
  ring

lemma uLog₁_sub (m : ℕ) (u v : ℤ × ℤ) :
    uLog₁ m (u - v) = uLog₁ m u - uLog₁ m v := by
  simp only [uLog₁_eq, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

lemma uLog₂_sub (m : ℕ) (u v : ℤ × ℤ) :
    uLog₂ m (u - v) = uLog₂ m u - uLog₂ m v := by
  simp only [uLog₂_eq, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

def unitTurn (u : ℤ × ℤ) : ℤ × ℤ := (-u.2, u.1)

lemma unitTurn_injective : Function.Injective unitTurn := by
  intro u v h
  simp only [unitTurn, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext (by omega) h.1

lemma uLog₁_turn (m : ℕ) (u : ℤ × ℤ) : uLog₁ m (unitTurn u) = uLog₂ m u := by
  simp only [uLog₁_eq, unitTurn, Int.cast_neg, uLog₂_eq]
  ring

lemma uLog₂_turn (m : ℕ) (u : ℤ × ℤ) : uLog₂ m (unitTurn u) = uLog₃ m u := by
  rw [uLog₃_eq]
  simp only [uLog₁_eq, unitTurn, Int.cast_neg, uLog₂_eq]
  ring

lemma uLog₃_turn (m : ℕ) (u : ℤ × ℤ) : uLog₃ m (unitTurn u) = uLog₄ m u := by
  rw [uLog₃_eq, uLog₁_turn, uLog₄_eq]

lemma uLog₄_turn (m : ℕ) (u : ℤ × ℤ) : uLog₄ m (unitTurn u) = uLog₁ m u := by
  rw [uLog₄_eq, uLog₂_turn, uLog₃_eq, neg_neg]

def logDet := logAlpha ^ 2 + logBeta ^ 2

def unitStripC : ℝ := (1 + 4 / |logAlpha|) * (1 + 8 * (|logAlpha| + |logBeta|) / logDet)

lemma unitStripC_pos : 0 < unitStripC := by
  have hd : 0 < logDet := log_det_pos
  unfold unitStripC
  positivity

lemma uLog₁_proj (m : ℕ) (u : ℤ × ℤ) :
    uLog₁ m u = m * logAlpha * proj (logBeta / logAlpha) u := by
  rw [uLog₁_eq, proj]
  have h := logAlpha_ne_zero
  field_simp

lemma unit_second_coord (m : ℕ) (u : ℤ × ℤ) :
    (m : ℝ) * u.2 * logDet = logBeta * uLog₁ m u - logAlpha * uLog₂ m u := by
  rw [uLog₁_eq, uLog₂_eq, logDet]
  ring

private lemma unit_second_bound {m : ℕ} (hm : 0 < m) {H : ℝ} {u v : ℤ × ℤ}
    (h₁ : |uLog₁ m u - uLog₁ m v| ≤ 2 * H) (h₂ : |uLog₂ m u - uLog₂ m v| ≤ 2 * H) :
    |(u.2 : ℝ) - v.2| ≤ 2 * (|logAlpha| + |logBeta|) * H / (m * logDet) := by
  have hd : 0 < logDet := log_det_pos
  have he := unit_second_coord m (u - v)
  rw [Prod.snd_sub, Int.cast_sub, uLog₁_sub, uLog₂_sub] at he
  rw [le_div_iff₀ (by positivity), show |(u.2 : ℝ) - v.2| * (m * logDet) =
    |m * ((u.2 : ℝ) - v.2) * logDet| by
      rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos (by positivity : 0 < (m : ℝ))]
      ring, he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg logBeta),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg logAlpha)]

private lemma unit_proj_bound {m : ℕ} (hm : 0 < m) {w : ℝ} {u v : ℤ × ℤ}
    (h₁ : |uLog₁ m u - uLog₁ m v| ≤ w) :
    |proj (logBeta / logAlpha) u - proj (logBeta / logAlpha) v| ≤ w / (m * |logAlpha|) := by
  have ha := abs_pos.mpr logAlpha_ne_zero
  rw [uLog₁_proj, uLog₁_proj, ← mul_sub, abs_mul, abs_mul, abs_of_pos
    (by positivity : 0 < (m : ℝ)), mul_comm] at h₁
  exact (le_div_iff₀ (by positivity)).mpr h₁

private lemma mem_strip {x a w : ℝ} (h : |x - a| ≤ w) :
    x ∈ Set.Icc (a - w) (a - w + 2 * w) := by
  obtain ⟨ha, hb⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

private lemma strip_factor {x k : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) :
    k * x + 1 ≤ (1 + k) * (1 + x) := by linarith

def unitStripBound (m q : ℕ) (w H : ℝ) :=
  unitStripC * (1 + q * w / m) * (1 + H / (m * q))

lemma unitStripBound_nonneg {m q : ℕ} {w H : ℝ} (hw : 0 ≤ w) (hH : 0 ≤ H) :
    0 ≤ unitStripBound m q w H := by
  have := unitStripC_pos
  unfold unitStripBound
  positivity

/-- The first projection is short. Pairwise bounds suffice and allow arbitrary
offsets in both logarithmic coordinates. -/
theorem unitStrip_count_diffs {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {w H : ℝ}
    (hw : 0 ≤ w) (hH : 0 ≤ H)
    (hw₁ : ∀ u ∈ s, ∀ v ∈ s, |uLog₁ m u - uLog₁ m v| ≤ w)
    (h₁ : ∀ u ∈ s, ∀ v ∈ s, |uLog₁ m u - uLog₁ m v| ≤ 2 * H)
    (h₂ : ∀ u ∈ s, ∀ v ∈ s, |uLog₂ m u - uLog₂ m v| ≤ 2 * H) :
    (s.card : ℝ) ≤ unitStripBound m r.den w H := by
  rcases s.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    exact unitStripBound_nonneg hw hH
  have ha := abs_pos.mpr logAlpha_ne_zero
  have hd : 0 < logDet := log_det_pos
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  let W := w / (m * |logAlpha|)
  let N := 2 * (|logAlpha| + |logBeta|) * H / (m * logDet)
  have hW : 0 ≤ W := by unfold W; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hc := projection_count hr s (proj (logBeta / logAlpha) v - W) (v.2 - N)
    (2 * W) (2 * N) (by positivity) (by positivity)
    (fun u hu => mem_strip (unit_proj_bound hm (hw₁ u hu v hv)))
    (fun u hu => mem_strip (unit_second_bound hm (h₁ u hu v hv) (h₂ u hu v hv)))
  apply hc.trans
  have he₁ : 2 * W * (2 * r.den) = 4 / |logAlpha| * (r.den * w / m) := by
    unfold W
    ring
  have he₂ : 2 * N * 2 / r.den =
      8 * (|logAlpha| + |logBeta|) / logDet * (H / (m * r.den)) := by
    unfold N
    ring
  rw [he₁, he₂]
  unfold unitStripBound unitStripC
  rw [mul_assoc (1 + 4 / |logAlpha|), mul_comm (1 + 8 * (|logAlpha| + |logBeta|) / logDet),
    ← mul_assoc (1 + 4 / |logAlpha|), mul_assoc
      ((1 + 4 / |logAlpha|) * (1 + r.den * w / m))]
  exact mul_le_mul (strip_factor (by positivity) (by positivity))
    (strip_factor (by positivity) (by positivity)) (by positivity) (by positivity)

lemma unitStrip_count_diffs₂ {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {w H : ℝ}
    (hw : 0 ≤ w) (hH : 0 ≤ H)
    (hw₂ : ∀ u ∈ s, ∀ v ∈ s, |uLog₂ m u - uLog₂ m v| ≤ w)
    (h₂ : ∀ u ∈ s, ∀ v ∈ s, |uLog₂ m u - uLog₂ m v| ≤ 2 * H)
    (h₃ : ∀ u ∈ s, ∀ v ∈ s, |uLog₃ m u - uLog₃ m v| ≤ 2 * H) :
    (s.card : ℝ) ≤ unitStripBound m r.den w H := by
  rw [← Finset.card_image_of_injective s unitTurn_injective]
  apply unitStrip_count_diffs hr hm _ hw hH
  · simpa only [Finset.forall_mem_image, uLog₁_turn] using hw₂
  · simpa only [Finset.forall_mem_image, uLog₁_turn] using h₂
  · simpa only [Finset.forall_mem_image, uLog₂_turn] using h₃

private lemma strip_gap {x y a w : ℝ} (hx : x ∈ Set.Icc a (a + w))
    (hy : y ∈ Set.Icc a (a + w)) : |x - y| ≤ w := by
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem unitStrip_count₁ {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {a b w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ H)
    (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + w))
    (h₂ : ∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + H)) :
    (s.card : ℝ) ≤ unitStripBound m r.den w H := by
  refine unitStrip_count_diffs hr hm s hw (hw.trans hwH) ?_ ?_ ?_
  · exact fun u hu v hv => strip_gap (h₁ u hu) (h₁ v hv)
  · exact fun u hu v hv => (strip_gap (h₁ u hu) (h₁ v hv)).trans (by linarith)
  · exact fun u hu v hv => (strip_gap (h₂ u hu) (h₂ v hv)).trans (by linarith)

theorem unitStrip_count₂ {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {a b w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ H)
    (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + H))
    (h₂ : ∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + w)) :
    (s.card : ℝ) ≤ unitStripBound m r.den w H := by
  refine unitStrip_count_diffs₂ hr hm s hw (hw.trans hwH) ?_ ?_ ?_
  · exact fun u hu v hv => strip_gap (h₂ u hu) (h₂ v hv)
  · exact fun u hu v hv => (strip_gap (h₂ u hu) (h₂ v hv)).trans (by linarith)
  · intro u hu v hv
    rw [uLog₃_eq, uLog₃_eq]
    obtain ⟨a₁,a₂⟩ := abs_le.mp (strip_gap (h₁ u hu) (h₁ v hv))
    obtain ⟨b₁,b₂⟩ := abs_le.mp (strip_gap (h₂ u hu) (h₂ v hv))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped Classical in
def unitNearPairs (m : ℕ) (s : Finset (ℤ × ℤ)) (w : ℝ) :=
  (s ×ˢ s).filter fun p => |uLog₁ m p.1 - uLog₁ m p.2| ≤ w

def unitNearDiffs (m : ℕ) (s : Finset (ℤ × ℤ)) (w : ℝ) :=
  (unitNearPairs m s w).image (fun p => p.1 - p.2)

open scoped Classical in
def unitNearRatios (m : ℕ) (s : Finset (ℤ × ℤ)) (w : ℝ) :=
  (unitNearDiffs m s w).image (unitScale m)

theorem mem_unitNearRatios {m : ℕ} {s : Finset (ℤ × ℤ)} {w : ℝ} {a : Oˣ} :
    a ∈ unitNearRatios m s w ↔
    ∃ u ∈ s, ∃ v ∈ s, |uLog₁ m u - uLog₁ m v| ≤ w ∧ unitScale m u / unitScale m v = a := by
  classical
  rw [unitNearRatios, unitNearDiffs, Finset.image_image]
  simp only [Finset.mem_image, unitNearPairs, Finset.mem_filter, Finset.mem_product,
    Function.comp_apply, unitScale_div]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hw⟩, ha⟩
    exact ⟨u, hu, v, hv, hw, ha⟩
  · rintro ⟨u, hu, v, hv, hw, ha⟩
    exact ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hw⟩, ha⟩

/-- Count distinct ratios, without charging for the number of pairs that
produce the same ratio. The diagonal ratio is allowed. -/
theorem unitNearRatios_count {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ H)
    (h₂ : ∀ u ∈ s, ∀ v ∈ s, |uLog₂ m u - uLog₂ m v| ≤ H) :
    ((unitNearRatios m s w).card : ℝ) ≤ unitStripBound m r.den (2 * w) (2 * H) := by
  classical
  rw [unitNearRatios, Finset.card_image_of_injective _ (unitScale_injective hm)]
  apply unitStrip_count₁ (a := -w) (b := -H) hr hm _ (by positivity) (by linarith)
  · intro x hx
    obtain ⟨⟨u,v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    have h : |uLog₁ m u - uLog₁ m v| ≤ w := (Finset.mem_filter.mp hp).2
    rw [uLog₁_sub]
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact ⟨hl, by linarith⟩
  · intro x hx
    obtain ⟨⟨u,v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    rw [uLog₂_sub]
    obtain ⟨hl, hh⟩ := abs_le.mp (h₂ u hu v hv)
    exact ⟨hl, by linarith⟩

lemma unitStripBound_dense {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    {w H : ℝ} (hw : (m : ℝ) ≤ q * w) (hH : (m : ℝ) * q ≤ H) :
    unitStripBound m q w H ≤ 4 * unitStripC * w * H / (m : ℝ) ^ 2 := by
  have hc := unitStripC_pos
  have hw' : 1 ≤ q * w / m := (one_le_div (by positivity)).mpr hw
  have hH' : 1 ≤ H / (m * q) := (one_le_div (by positivity)).mpr hH
  unfold unitStripBound
  calc
    _ ≤ unitStripC * (2 * (q * w / m)) * (2 * (H / (m * q))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc.le)
        (by linarith) (by linarith) (mul_nonneg hc.le (by linarith))
    _ = _ := by field_simp; ring

/-- Fixed width one, with one starting length for each lattice step.
The leading constant is the same at every step. -/
theorem unitStrip_long {m : ℕ} (hm : 0 < m) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ (s : Finset (ℤ × ℤ)) (a b : ℝ),
      ((∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + 1)) ∧
       (∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + H))) ∨
      ((∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + H)) ∧
       (∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + 1))) →
      (s.card : ℝ) ≤ 4 * unitStripC * H / (m : ℝ) ^ 2 := by
  obtain ⟨r, hq, hr⟩ := large_den logRatio_irrational m
  refine ⟨max 1 ((m : ℝ) * r.den), ?_⟩
  intro H hH s a b hs
  obtain ⟨h₀, h₁⟩ := max_le_iff.mp hH
  have h₂ : (m : ℝ) ≤ r.den * (1 : ℝ) := by rw [mul_one]; exact_mod_cast hq.le
  have ht := unitStripBound_dense hm r.pos h₂ h₁
  rw [mul_one] at ht
  apply le_trans _ ht
  rcases hs with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact unitStrip_count₁ hr hm s zero_le_one h₀ hA hB
  · exact unitStrip_count₂ hr hm s zero_le_one h₀ hA hB

/-- Height measured at the four real places. Retain the earlier interface name. -/
def cubicHeight (u : Oˣ) :=
  max ‖embedO (u : O)‖ (max ‖(embedO.comp periodRotate) (u : O)‖
    (max ‖((embedO.comp periodRotate).comp periodRotate) (u : O)‖
      ‖(((embedO.comp periodRotate).comp periodRotate).comp periodRotate) (u : O)‖))

lemma cubicHeight_mul (u v : Oˣ) :
    cubicHeight (u * v) ≤ cubicHeight u * cubicHeight v := by
  have h : ∀ (w : Oˣ), 0 ≤ cubicHeight w := by
    intro w
    exact (norm_nonneg _).trans (le_max_left _ _)
  unfold cubicHeight at *
  simp only [Units.val_mul, map_mul, norm_mul, max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (h u)
  · exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _) (h u)
  · exact mul_le_mul (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (norm_nonneg _) (h u)
  · exact mul_le_mul (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (norm_nonneg _) (h u)

lemma cubicHeight_le {m : ℕ} {u : ℤ × ℤ} {H : ℝ} :
    cubicHeight (unitScale m u) ≤ Real.exp H ↔
      uLog₁ m u ≤ H ∧ uLog₂ m u ≤ H ∧ uLog₃ m u ≤ H ∧ uLog₄ m u ≤ H := by
  have he (σ : O →+* ℂ) : ‖σ (unitScale m u : O)‖ ≤ Real.exp H ↔
      unitLog σ (unitScale m u) ≤ H :=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr ((unitScale m u).isUnit.map σ).ne_zero)).symm
  rw [cubicHeight, max_le_iff, max_le_iff, max_le_iff, he, he, he, he]
  rfl

lemma cubicHeight_box {m : ℕ} {u : ℤ × ℤ} {H : ℝ}
    (hu : cubicHeight (unitScale m u) ≤ Real.exp H) :
    uLog₁ m u ∈ Set.Icc (-2 * H) H ∧ uLog₂ m u ∈ Set.Icc (-2 * H) H := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cubicHeight_le.mp hu
  rw [uLog₃_eq] at h₃
  rw [uLog₄_eq] at h₄
  exact ⟨⟨by linarith, h₁⟩, ⟨by linarith, h₂⟩⟩

lemma cubicHeight_of_box (m : ℕ) (u : ℤ × ℤ) {V : ℝ}
    (hj : |(u.1 : ℝ)| ≤ V) (hn : |(u.2 : ℝ)| ≤ V) :
    cubicHeight (unitScale m u) ≤ Real.exp (2 * m * V * (|logAlpha| + |logBeta|)) := by
  have hV : 0 ≤ V := (abs_nonneg _).trans hj
  have h₁ : |uLog₁ m u| ≤ m * (V * |logAlpha| + V * |logBeta|) := by
    rw [uLog₁_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  have h₂ : |uLog₂ m u| ≤ m * (V * |logBeta| + V * |logAlpha|) := by
    rw [uLog₂_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg]
    gcongr
  rw [cubicHeight_le, uLog₃_eq, uLog₄_eq]
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  have hp : 0 ≤ m * V * (|logAlpha| + |logBeta|) := by positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem unitNearRatios_of_height {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ 3 * H)
    (hH : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp H) :
    ((unitNearRatios m s w).card : ℝ) ≤ unitStripBound m r.den (2 * w) (6 * H) := by
  rw [show 6 * H = 2 * (3 * H) by ring]
  apply unitNearRatios_count hr hm s hw hwH
  intro u hu v hv
  obtain ⟨hl, hh⟩ := (cubicHeight_box (hH u hu)).2
  obtain ⟨hl', hh'⟩ := (cubicHeight_box (hH v hv)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def scaleLength (q : ℕ) := (q : ℝ) ^ ((50 : ℝ) / 49)

lemma scaleLength_ge {q : ℕ} (hq : 0 < q) : (q : ℝ) ≤ scaleLength q := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  exact Real.self_le_rpow_of_one_le hq' (by norm_num)

lemma scaleLength_div {q : ℕ} (hq : 0 < q) :
    scaleLength q / q = scaleLength q ^ ((1 : ℝ) / 50) := by
  have hq' : 0 < (q : ℝ) := by positivity
  unfold scaleLength
  rw [← Real.rpow_mul hq'.le, show (50 : ℝ) / 49 * (1 / 50) = 50 / 49 - 1 by norm_num,
    Real.rpow_sub hq', Real.rpow_one]

/-- At L = q^(50/49), width L^(-3) gives only O(L^(1/50)) distinct ratios.
The step m stays out of the constant. -/
theorem unitNearRatios_scale {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C * scaleLength r.den)) :
    ((unitNearRatios m s (1 / (scaleLength r.den) ^ 3)).card : ℝ) ≤
      3 * unitStripC * (1 + 6 * C) * (scaleLength r.den) ^ ((1 : ℝ) / 50) := by
  let L := scaleLength r.den
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hq₁ : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hL : (r.den : ℝ) ≤ L := scaleLength_ge r.pos
  have hL₁ := hq₁.trans hL
  have hL₀ := hq.trans_le hL
  have hC₀ : 0 < C := by linarith
  have h₃ : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL₁ (show 1 ≤ 3 by decide)
  have hw : 1 / L ^ 3 ≤ 3 * (C * L) := by
    have hc := mul_le_mul_of_nonneg_right hC hL₀.le
    have hd := (div_le_one (by positivity : 0 < L ^ 3)).mpr (hL₁.trans h₃)
    linarith
  apply le_trans (unitNearRatios_of_height hr hm s (by positivity) hw hH)
  have ha : 1 + r.den * (2 * (1 / L ^ 3)) / m ≤ (3 : ℝ) := by
    have hb : (r.den : ℝ) * (1 / L ^ 3) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
      exact hL.trans h₃
    have ht : (r.den : ℝ) * (2 * (1 / L ^ 3)) / m ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hb : 1 + 6 * (C * L) / (m * r.den) ≤ (1 + 6 * C) * (L / r.den) := by
    have ht : 6 * (C * L) / (m * r.den) ≤ 6 * (C * L) / r.den := by
      apply div_le_div_of_nonneg_left (by positivity) hq
      simpa using mul_le_mul_of_nonneg_right hm₁ hq.le
    have h₁ := (one_le_div hq).mpr hL
    calc
      _ ≤ L / r.den + 6 * (C * L) / r.den := add_le_add h₁ ht
      _ = _ := by ring
  rw [← scaleLength_div r.pos, unitStripBound, mul_comm 3 unitStripC,
    mul_assoc (unitStripC * 3)]
  have hpos := unitStripC_pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpos.le) hb
    (by positivity) (by positivity)

end
end Twenty
end

