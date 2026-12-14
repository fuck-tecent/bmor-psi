import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Basic

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.QCharBasic (Apache-2.0). -/

/- Adapted from zc635, QGold5Characters (Apache-2.0). Generalized to rings of integers. -/
open NumberField
open scoped BigOperators Classical
open Complex Real Finset
noncomputable section
namespace CMGold

variable {K : Type} [Field K]

/-- The quotient ring `𝓞 K / (d)`. -/
abbrev QMod (d : 𝓞 K) := (𝓞 K) ⧸ spanI d

/-- Canonical ring homomorphism `𝓞 K →+* QMod d`. -/
def qModMk (d : 𝓞 K) : 𝓞 K →+* QMod d :=
  Ideal.Quotient.mk (spanI d)

lemma qModMk_surjective (d : 𝓞 K) : Function.Surjective (qModMk d) :=
  Ideal.Quotient.mk_surjective

lemma qModMk_eq_iff {d x y : 𝓞 K} : qModMk d x = qModMk d y ↔ d ∣ x - y := by
  rw [qModMk, Ideal.Quotient.eq, spanI, Ideal.mem_span_singleton]

lemma qModMk_eq_zero_iff {d x : 𝓞 K} : qModMk d x = 0 ↔ d ∣ x := by
  have h := qModMk_eq_iff (d := d) (x := x) (y := 0)
  simpa using h

lemma isUnit_qModMk_iff {d a : 𝓞 K} : IsUnit (qModMk d a) ↔ IsCoprime a d := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := qModMk_surjective d (u⁻¹ : (QMod d)ˣ).val
    have hmul : qModMk d (a * b) = qModMk d 1 := by
      rw [map_mul, map_one, hb, ← hu]
      exact u.mul_inv
    rw [qModMk_eq_iff] at hmul
    rcases hmul with ⟨k, hk⟩
    refine ⟨b, -k, ?_⟩
    calc b * a + -k * d = a * b - d * k := by ring
      _ = 1 := by rw [← hk]; ring
  · rintro ⟨b, c, hbc⟩
    refine isUnit_iff_exists_inv.mpr ⟨qModMk d b, ?_⟩
    rw [← map_mul, ← map_one (qModMk d), qModMk_eq_iff]
    refine ⟨-c, ?_⟩
    calc a * b - 1 = -(c * d) := by linear_combination hbc
      _ = d * (-c) := by ring

lemma qMod_subsingleton_of_isUnit {d : 𝓞 K} (hd : IsUnit d) : Subsingleton (QMod d) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := qModMk_surjective d x
  obtain ⟨b, rfl⟩ := qModMk_surjective d y
  rw [qModMk_eq_iff]
  exact hd.dvd

section
variable [NumberField K]

/-- The index of a principal ideal equals the absolute norm of its generator. -/
lemma natCard_qMod (d : 𝓞 K) : Nat.card (QMod d) = nrm d := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, absNorm_spanI]

lemma finite_qMod {d : 𝓞 K} (hd : d ≠ 0) : Finite (QMod d) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_qMod]; exact mt nrm_eq_zero.mp hd)

/-- Fintype instance on `QMod d` for nonzero `d`. -/
abbrev fintypeQMod {d : 𝓞 K} (hd : d ≠ 0) : Fintype (QMod d) :=
  @Fintype.ofFinite _ (finite_qMod hd)

/-- Cardinality of the residue ring. -/
lemma card_qMod {d : 𝓞 K} (_hd : d ≠ 0) [Fintype (QMod d)] :
    Fintype.card (QMod d) = nrm d :=
  Nat.card_eq_fintype_card.symm.trans (natCard_qMod d)

/-- Euler totient in `𝓞 K`: cardinality of `(QMod d)ˣ` for nonzero `d`, and `0` for `d = 0`. -/
def qTotient (d : 𝓞 K) : ℕ :=
  if hd : d = 0 then 0 else @Fintype.card (QMod d)ˣ (@Fintype.ofFinite _ (by
    have : Finite (QMod d) := finite_qMod hd
    exact Finite.of_injective Units.val Units.val_injective))

lemma card_qMod_units_eq_qTotient {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QMod d)ˣ] :
    Fintype.card (QMod d)ˣ = qTotient d := by
  simp only [qTotient, dite_eq_right hd]
  convert Fintype.card_congr (Equiv.refl (QMod d)ˣ)

lemma qTotient_pos {d : 𝓞 K} (hd : d ≠ 0) : 0 < qTotient d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd]
  exact Fintype.card_pos_iff.mpr ⟨1⟩

lemma qTotient_le_nrm {d : 𝓞 K} (hd : d ≠ 0) : qTotient d ≤ nrm d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd, ← card_qMod hd]
  exact Fintype.card_le_of_injective Units.val Units.val_injective

end

/- Reduction maps -/

/-- Canonical ring map `QMod d2 →+* QMod d1` whenever `d1 ∣ d2`. -/
def qModMap {d1 d2 : 𝓞 K} (h : d1 ∣ d2) : QMod d2 →+* QMod d1 :=
  Ideal.Quotient.lift (spanI d2) (qModMk d1) (by
    intro x hx
    rw [spanI, Ideal.mem_span_singleton] at hx
    exact qModMk_eq_zero_iff.mpr (dvd_trans h hx))

lemma qModMap_mk {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (a : 𝓞 K) :
    qModMap h (qModMk d2 a) = qModMk d1 a := rfl

lemma qModMap_surjective {d1 d2 : 𝓞 K} (h : d1 ∣ d2) :
    Function.Surjective (qModMap h) := by
  intro y
  obtain ⟨a, rfl⟩ := qModMk_surjective d1 y
  exact ⟨qModMk d2 a, rfl⟩

/- Multiplicative characters and orthogonality -/

/-- Multiplicative characters on `𝓞 K / (d)`. -/
abbrev QChar (d : 𝓞 K) := MulChar (QMod d) ℂ

/-- Evaluation of a character on `𝓞 K`. -/
def qCharEval {d : 𝓞 K} (χ : QChar d) (z : 𝓞 K) : ℂ :=
  χ (qModMk d z)

lemma qCharEval_mul {d : 𝓞 K} (χ : QChar d) (x y : 𝓞 K) :
    qCharEval χ (x * y) = qCharEval χ x * qCharEval χ y := by
  simp [qCharEval, map_mul]

lemma qCharEval_one {d : 𝓞 K} (χ : QChar d) : qCharEval χ 1 = 1 := by
  simp [qCharEval]

lemma qCharEval_eq_zero_of_not_isCoprime {d : 𝓞 K} (χ : QChar d) {z : 𝓞 K}
    (h : ¬ IsCoprime z d) : qCharEval χ z = 0 :=
  MulChar.map_nonunit χ (fun hu => h (isUnit_qModMk_iff.mp hu))

lemma qCharEval_ne_zero_iff {d : 𝓞 K} (χ : QChar d) (z : 𝓞 K) :
    qCharEval χ z ≠ 0 ↔ IsCoprime z d := by
  rw [qCharEval, MulChar.apply_ne_zero_iff, isUnit_qModMk_iff]

lemma qCharEval_one_apply {d : 𝓞 K} (z : 𝓞 K) :
    qCharEval (1 : QChar d) z = if IsCoprime z d then 1 else 0 := by
  by_cases hc : IsCoprime z d
  · rw [ite_eq_left hc]; exact MulChar.one_apply (isUnit_qModMk_iff.mpr hc)
  · rw [ite_eq_right hc]; exact qCharEval_eq_zero_of_not_isCoprime 1 hc

section
variable [NumberField K]

lemma norm_qChar_apply {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    ‖χ x‖ = if IsUnit x then 1 else 0 := by
  have : Finite (QMod d) := finite_qMod hd
  by_cases hu : IsUnit x
  · simp only [hu, ↓reduceIte]
    rcases hu with ⟨u, rfl⟩
    have hpow : χ (u : QMod d) ^ orderOf u = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : QMod d)‖ ^ orderOf u = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hne0 : orderOf u ≠ 0 := (orderOf_pos u).ne'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖χ (u : QMod d)‖ ^ orderOf u < 1 ^ orderOf u :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hne0
      simp at hlt1; linarith
    · have hgt1 : 1 ^ orderOf u < ‖χ (u : QMod d)‖ ^ orderOf u :=
        pow_lt_pow_left₀ hgt (by norm_num) hne0
      simp at hgt1; linarith
  · simp [hu, MulChar.map_nonunit χ hu]

lemma norm_qChar_le_one {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    ‖χ x‖ ≤ 1 := by
  rw [norm_qChar_apply hd χ x]; split_ifs <;> norm_num

lemma norm_qCharEval_le_one {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (z : 𝓞 K) :
    ‖qCharEval χ z‖ ≤ 1 :=
  norm_qChar_le_one hd χ (qModMk d z)

lemma norm_qCharEval_eq_one_of_isCoprime {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d)
    {z : 𝓞 K} (hc : IsCoprime z d) : ‖qCharEval χ z‖ = 1 := by
  rw [qCharEval, norm_qChar_apply hd, ite_eq_left (isUnit_qModMk_iff.mpr hc)]

omit [NumberField K] in
lemma qIsCoprime_unit (d : 𝓞 K) (u : (𝓞 K)ˣ) : IsCoprime (u : 𝓞 K) d :=
  isUnit_qModMk_iff.mp (u.isUnit.map (qModMk d : 𝓞 K →* QMod d))

lemma norm_qCharEval_unit {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (u : (𝓞 K)ˣ) :
    ‖qCharEval χ (u : 𝓞 K)‖ = 1 :=
  norm_qCharEval_eq_one_of_isCoprime hd χ (qIsCoprime_unit d u)

lemma star_qChar_apply {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  by_cases hu : IsUnit x
  · have hn : ‖χ x‖ = 1 := by rw [norm_qChar_apply hd χ x]; simp [hu]
    have hmul : starRingEnd ℂ (χ x) * χ x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
    have hinv : χ⁻¹ x * χ x = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    have hne : χ x ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit χ⁻¹ hu, map_zero]

/-- Fintype instance on `QChar d` for nonzero `d`. -/
abbrev fintypeQChar {d : 𝓞 K} (hd : d ≠ 0) : Fintype (QChar d) := by
  haveI : Finite (QMod d) := finite_qMod hd
  exact Fintype.ofFinite _

lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

lemma card_qChar_eq_qTotient {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)] :
    Fintype.card (QChar d) = qTotient d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  have : NeZero (Monoid.exponent (QMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QMod d)ˣ) := hasEnoughRootsOfUnity_complex _
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, card_qMod_units_eq_qTotient hd]

omit [NumberField K] in
lemma sum_qChar_apply_eq_zero_of_ne_one {d : 𝓞 K} [Fintype (QMod d)]
    {χ : QChar d} (hχ : χ ≠ 1) : ∑ x : QMod d, χ x = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

lemma sum_qChar_apply {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)] (a : QMod d) :
    ∑ χ : QChar d, χ a = if a = 1 then (qTotient d : ℂ) else 0 := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  have : NeZero (Monoid.exponent (QMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QMod d)ˣ) := hasEnoughRootsOfUnity_complex _
  by_cases ha : a = 1
  · subst ha
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte,
      card_qChar_eq_qTotient hd]
  · simp only [ha, ↓reduceIte]
    obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (QMod d) ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

/-- Second orthogonality relation for characters mod `d`. -/
lemma sum_qChar_eval_orthog {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)]
    {b : 𝓞 K} (hb : IsCoprime b d) (x : 𝓞 K) :
    ∑ χ : QChar d, starRingEnd ℂ (qCharEval χ b) * qCharEval χ x =
      if qModMk d x = qModMk d b then (qTotient d : ℂ) else 0 := by
  have hbu : IsUnit (qModMk d b) := isUnit_qModMk_iff.mpr hb
  rcases hbu with ⟨u, hu⟩
  have hrew : ∀ χ : QChar d,
      starRingEnd ℂ (qCharEval χ b) * qCharEval χ x =
      χ (((u⁻¹ : (QMod d)ˣ) : QMod d) * qModMk d x) := by
    intro χ
    unfold qCharEval
    rw [star_qChar_apply hd χ _, map_mul, ← hu]
    congr 1
    have hmul : χ (u : QMod d) * χ ((u⁻¹ : (QMod d)ˣ) : QMod d) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hinv : χ (u : QMod d) * χ⁻¹ (u : QMod d) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact mul_left_cancel₀ ((MulChar.apply_ne_zero_iff).mpr u.isUnit) (hinv.trans hmul.symm)
  simp_rw [hrew, sum_qChar_apply hd]
  have hiff : ((u⁻¹ : (QMod d)ˣ) : QMod d) * qModMk d x = 1 ↔ qModMk d x = qModMk d b := by
    rw [← hu]
    constructor
    · intro h
      have := congrArg (fun t => (u : QMod d) * t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at this
      exact this
    · intro h; rw [h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp [hiff]

/-- Orthogonality against a unit, including at a nonunit argument. -/
lemma sum_qChar_unit_orthog {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)]
    (u : (QMod d)ˣ) (a : QMod d) :
    ∑ χ : QChar d, starRingEnd ℂ (χ (u : QMod d)) * χ a =
      if a = (u : QMod d) then (qTotient d : ℂ) else 0 := by
  obtain ⟨b, hb⟩ := qModMk_surjective d (u : QMod d)
  obtain ⟨x, rfl⟩ := qModMk_surjective d a
  have hc : IsCoprime b d := isUnit_qModMk_iff.mp (hb.symm ▸ u.isUnit)
  simpa only [qCharEval, hb] using sum_qChar_eval_orthog hd hc x

end

/- Level change -/

/-- Lift a character mod `d1` to a character mod `d2` when `d1 ∣ d2`. -/
def qChangeLevel {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (χ : QChar d1) : QChar d2 :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (qModMap h : QMod d2 →* QMod d1)))

lemma qChangeLevel_apply_of_isUnit {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (χ : QChar d1)
    {x : QMod d2} (hx : IsUnit x) :
    qChangeLevel h χ x = χ (qModMap h x) := by
  rcases hx with ⟨u, rfl⟩
  unfold qChangeLevel
  rw [MulChar.ofUnitHom_coe]
  simp

lemma qChangeLevel_eval_of_isCoprime {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (χ : QChar d1)
    {a : 𝓞 K} (ha : IsCoprime a d2) :
    qCharEval (qChangeLevel h χ) a = qCharEval χ a := by
  unfold qCharEval
  rw [qChangeLevel_apply_of_isUnit h χ (isUnit_qModMk_iff.mpr ha), qModMap_mk]

lemma qChangeLevel_one {d1 d2 : 𝓞 K} (h : d1 ∣ d2) :
    qChangeLevel h (1 : QChar d1) = (1 : QChar d2) := by
  ext u
  have hx1 : IsUnit (qModMap h (u : QMod d2)) := u.isUnit.map (qModMap h : QMod d2 →* QMod d1)
  rw [qChangeLevel_apply_of_isUnit h 1 u.isUnit, MulChar.one_apply hx1, MulChar.one_apply u.isUnit]

lemma qChangeLevel_mul {d1 d2 : 𝓞 K} (h : d1 ∣ d2) (χ1 χ2 : QChar d1) :
    qChangeLevel h (χ1 * χ2) = qChangeLevel h χ1 * qChangeLevel h χ2 := by
  ext u
  rw [MulChar.mul_apply, qChangeLevel_apply_of_isUnit h _ u.isUnit,
    qChangeLevel_apply_of_isUnit h _ u.isUnit, qChangeLevel_apply_of_isUnit h _ u.isUnit,
    MulChar.mul_apply]

lemma qChangeLevel_self {d : 𝓞 K} (χ : QChar d) :
    qChangeLevel (dvd_refl d) χ = χ := by
  ext u
  rw [qChangeLevel_apply_of_isUnit (dvd_refl d) χ u.isUnit]
  obtain ⟨a, ha⟩ := qModMk_surjective d (u : QMod d)
  rw [← ha, qModMap_mk]

lemma qChangeLevel_trans {d1 d2 d3 : 𝓞 K} (h12 : d1 ∣ d2) (h23 : d2 ∣ d3) (χ : QChar d1) :
    qChangeLevel h23 (qChangeLevel h12 χ) = qChangeLevel (dvd_trans h12 h23) χ := by
  ext u
  have hx2 : IsUnit (qModMap h23 (u : QMod d3)) := u.isUnit.map (qModMap h23 : QMod d3 →* QMod d2)
  rw [qChangeLevel_apply_of_isUnit h23 _ u.isUnit,
    qChangeLevel_apply_of_isUnit h12 _ hx2,
    qChangeLevel_apply_of_isUnit (dvd_trans h12 h23) _ u.isUnit]
  obtain ⟨a, ha⟩ := qModMk_surjective d3 (u : QMod d3)
  rw [← ha, qModMap_mk, qModMap_mk, qModMap_mk]


end CMGold
end
