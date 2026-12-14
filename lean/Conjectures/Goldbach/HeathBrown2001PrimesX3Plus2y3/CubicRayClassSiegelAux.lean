import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassPolyM
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassZeroFreeRegion

/-!
# Siegel's Theorem for Ray-Class Hecke L-Functions of Q(2^(1/3))

Establishes Siegel's theorem (`1 - β >= C_ε * M^(-ε)`) for real quadratic ray-class
characters of `Q(2^(1/3))` via Estermann's 1948 elementary proof:
1. Character lifting (`RayChar.liftMul`, `RayChar.liftMulLeft`), multiplication (`RayChar.mul`),
   and Euler-factor comparison `rayHeckeLExt_liftMul_eq_prod_mul` on `{Re(s) > 2/3}`.
2. Nonnegativity of Taylor coefficients `(-1)^n F^(n)(2) / n! >= 0` for the 4-fold product
   `F(s) = L(s, χ₀) * L(s, χ₁) * L(s, χ₂) * L(s, χ₁ * χ₂)` via `F = exp ∘ G` and
   Leibniz induction.
3. Estermann's Taylor-remainder inequality on `|s - 2| <= 6/5` giving
   `λ >= (1 - β) / (2 * (2 - β)^N)` for the residue `λ` at `s = 1`.
4. `rayHeckeLExt_siegel_real_zero_free`: for every `ε > 0`, there exists `C_ε > 0` such that
   no real quadratic `χ : RayChar M` (`M >= 1`) has a real zero in `[1 - C_ε * M^(-ε), 1]`.
-/

namespace HeathBrown2001

open Complex Filter Topology BigOperators
open scoped Classical

noncomputable section

/-! ## Section 1: Character Lifting, Products, Real Quadratic Characters & Euler Factors -/

/-- Real quadratic ray-class character: nontrivial, trivial square, and zero unit shift. -/
def RayChar.isRealQuad {M : ℕ} (χ : RayChar M) : Prop :=
  χ.isNontrivial ∧ ¬ χ.sq.isNontrivial ∧ sqShift χ = 0

/-- Lift `χ : RayChar M₁` to modulus `M₁ * M₂`. -/
def RayChar.liftMul {M₁ M₂ : ℕ} (χ : RayChar M₁) : RayChar (M₁ * M₂) where
  val x := if Nat.Coprime x.norm.natAbs (M₁ * M₂) then χ.val x else 0
  map_one := by
    have h1 : Nat.Coprime (1 : CubicInt).norm.natAbs (M₁ * M₂) := by
      have : (1 : CubicInt).norm.natAbs = 1 := by unfold CubicInt.norm; norm_num
      rw [this]; exact Nat.coprime_one_left _
    rw [if_pos h1, χ.map_one]
  map_mul x y := by
    have hxy : Nat.Coprime (x * y).norm.natAbs (M₁ * M₂) ↔
        Nat.Coprime x.norm.natAbs (M₁ * M₂) ∧ Nat.Coprime y.norm.natAbs (M₁ * M₂) := by
      rw [CubicInt.norm_mul, Int.natAbs_mul, Nat.coprime_mul_iff_left]
    by_cases hx : Nat.Coprime x.norm.natAbs (M₁ * M₂) <;>
    by_cases hy : Nat.Coprime y.norm.natAbs (M₁ * M₂)
    · rw [if_pos (hxy.mpr ⟨hx, hy⟩), if_pos hx, if_pos hy, χ.map_mul]
    · rw [if_neg (fun h => hy (hxy.mp h).2), if_pos hx, if_neg hy, mul_zero]
    · rw [if_neg (fun h => hx (hxy.mp h).1), if_neg hx, zero_mul]
    · rw [if_neg (fun h => hx (hxy.mp h).1), if_neg hx, zero_mul]
  periodic x y hxy := by
    have hcop_iff : Nat.Coprime x.norm.natAbs (M₁ * M₂) ↔
        Nat.Coprime y.norm.natAbs (M₁ * M₂) := coprime_norm_of_cubicCongr hxy
    have hxy1 : cubicCongr M₁ x y := by
      rcases hxy with ⟨⟨ka, ha⟩, ⟨kb, hb⟩, ⟨kc, hc⟩⟩
      refine ⟨⟨(M₂ : ℤ) * ka, ?_⟩, ⟨(M₂ : ℤ) * kb, ?_⟩, ⟨(M₂ : ℤ) * kc, ?_⟩⟩
      · push_cast at ha; linarith
      · push_cast at hb; linarith
      · push_cast at hc; linarith
    by_cases hx : Nat.Coprime x.norm.natAbs (M₁ * M₂)
    · have hy : Nat.Coprime y.norm.natAbs (M₁ * M₂) := hcop_iff.mp hx
      rw [if_pos hx, if_pos hy, χ.periodic x y hxy1]
    · have hy : ¬ Nat.Coprime y.norm.natAbs (M₁ * M₂) := fun h => hx (hcop_iff.mpr h)
      rw [if_neg hx, if_neg hy]
  eq_zero_of_not_coprime x hx := by rw [if_neg hx]
  norm_eq_one_of_coprime x hx := by
    rw [if_pos hx]
    exact χ.norm_eq_one_of_coprime x (Nat.Coprime.coprime_dvd_right (dvd_mul_right M₁ M₂) hx)

/-- Lift `χ : RayChar M₂` to modulus `M₁ * M₂`. -/
def RayChar.liftMulLeft {M₁ M₂ : ℕ} (χ : RayChar M₂) : RayChar (M₁ * M₂) where
  val x := if Nat.Coprime x.norm.natAbs (M₁ * M₂) then χ.val x else 0
  map_one := by
    have h1 : Nat.Coprime (1 : CubicInt).norm.natAbs (M₁ * M₂) := by
      have : (1 : CubicInt).norm.natAbs = 1 := by unfold CubicInt.norm; norm_num
      rw [this]; exact Nat.coprime_one_left _
    rw [if_pos h1, χ.map_one]
  map_mul x y := by
    have hxy : Nat.Coprime (x * y).norm.natAbs (M₁ * M₂) ↔
        Nat.Coprime x.norm.natAbs (M₁ * M₂) ∧ Nat.Coprime y.norm.natAbs (M₁ * M₂) := by
      rw [CubicInt.norm_mul, Int.natAbs_mul, Nat.coprime_mul_iff_left]
    by_cases hx : Nat.Coprime x.norm.natAbs (M₁ * M₂) <;>
    by_cases hy : Nat.Coprime y.norm.natAbs (M₁ * M₂)
    · rw [if_pos (hxy.mpr ⟨hx, hy⟩), if_pos hx, if_pos hy, χ.map_mul]
    · rw [if_neg (fun h => hy (hxy.mp h).2), if_pos hx, if_neg hy, mul_zero]
    · rw [if_neg (fun h => hx (hxy.mp h).1), if_neg hx, zero_mul]
    · rw [if_neg (fun h => hx (hxy.mp h).1), if_neg hx, zero_mul]
  periodic x y hxy := by
    have hcop_iff : Nat.Coprime x.norm.natAbs (M₁ * M₂) ↔
        Nat.Coprime y.norm.natAbs (M₁ * M₂) := coprime_norm_of_cubicCongr hxy
    have hxy2 : cubicCongr M₂ x y := by
      rcases hxy with ⟨⟨ka, ha⟩, ⟨kb, hb⟩, ⟨kc, hc⟩⟩
      refine ⟨⟨(M₁ : ℤ) * ka, ?_⟩, ⟨(M₁ : ℤ) * kb, ?_⟩, ⟨(M₁ : ℤ) * kc, ?_⟩⟩
      · push_cast at ha; linarith
      · push_cast at hb; linarith
      · push_cast at hc; linarith
    by_cases hx : Nat.Coprime x.norm.natAbs (M₁ * M₂)
    · have hy : Nat.Coprime y.norm.natAbs (M₁ * M₂) := hcop_iff.mp hx
      rw [if_pos hx, if_pos hy, χ.periodic x y hxy2]
    · have hy : ¬ Nat.Coprime y.norm.natAbs (M₁ * M₂) := fun h => hx (hcop_iff.mpr h)
      rw [if_neg hx, if_neg hy]
  eq_zero_of_not_coprime x hx := by rw [if_neg hx]
  norm_eq_one_of_coprime x hx := by
    rw [if_pos hx]
    exact χ.norm_eq_one_of_coprime x (Nat.Coprime.coprime_dvd_right (dvd_mul_left M₂ M₁) hx)

lemma RayChar.val_fundUnit_eq_one_of_isRealQuad {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hrq : χ.isRealQuad) : χ.val CubicInt.fundUnit = 1 := by
  have hsq_triv := hrq.2.1
  have hsh0 := hrq.2.2
  have hfu_norm : CubicInt.fundUnit.norm.natAbs = 1 := by
    unfold CubicInt.fundUnit CubicInt.norm; norm_num
  have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by
    rw [hfu_norm]; exact Nat.coprime_one_left M
  have hsq1 : (χ.val CubicInt.fundUnit) ^ 2 = 1 := by
    have hmem : cubicMod M CubicInt.fundUnit ∈ cubicUnitResidues M := by
      refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM _, ?_⟩
      rwa [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod _)]
    have hval1 : χ.sq.val (cubicMod M CubicInt.fundUnit) = 1 := by
      by_contra hne; exact hsq_triv ⟨cubicMod M CubicInt.fundUnit, hmem, hne⟩
    have hper := χ.sq.periodic CubicInt.fundUnit (cubicMod M CubicInt.fundUnit) (cubicCongr_cubicMod _)
    have heq : χ.sq.val CubicInt.fundUnit = 1 := hper.trans hval1
    rw [pow_two]
    exact heq
  have hcases : χ.val CubicInt.fundUnit = 1 ∨ χ.val CubicInt.fundUnit = -1 := sq_eq_one_iff.mp hsq1
  rcases hcases with h1 | hm1
  · exact h1
  · exfalso
    have hth : thetaOf χ = 1 / 2 := by
      unfold thetaOf
      dsimp only
      rw [hm1, Complex.arg_neg_one]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hnotle : ¬ (Real.pi ≤ 0) := by linarith
      rw [if_neg hnotle]
      field_simp [hpi.ne']
      ring
    have hsh1 : sqShift χ = 1 := by
      unfold sqShift
      rw [hth]
      norm_num
    omega

lemma thetaOf_eq_zero_of_isRealQuad {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hrq : χ.isRealQuad) : thetaOf χ = 0 := by
  unfold thetaOf
  rw [χ.val_fundUnit_eq_one_of_isRealQuad hM hrq, Complex.arg_one]
  simp

lemma RayChar.val_eq_one_or_neg_one_of_isRealQuad {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hrq : χ.isRealQuad) (x : CubicInt) (hcop : Nat.Coprime x.norm.natAbs M) :
    χ.val x = 1 ∨ χ.val x = -1 := by
  have hmem : cubicMod M x ∈ cubicUnitResidues M := by
    refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM _, ?_⟩
    rwa [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod _)]
  have hval1 : χ.sq.val (cubicMod M x) = 1 := by
    by_contra hne; exact hrq.2.1 ⟨cubicMod M x, hmem, hne⟩
  have hsq1 : (χ.val x) ^ 2 = 1 := by
    have hper := χ.sq.periodic x (cubicMod M x) (cubicCongr_cubicMod _)
    have heq : χ.sq.val x = 1 := hper.trans hval1
    rw [pow_two]
    exact heq
  exact sq_eq_one_iff.mp hsq1

lemma RayChar.val_im_eq_zero_of_isRealQuad {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hrq : χ.isRealQuad) (x : CubicInt) : (χ.val x).im = 0 := by
  by_cases hcop : Nat.Coprime x.norm.natAbs M
  · rcases χ.val_eq_one_or_neg_one_of_isRealQuad hM hrq x hcop with h | h <;> simp [h]
  · rw [χ.eq_zero_of_not_coprime x hcop]; simp

lemma rayGrossenchar_eq_val_of_isRealQuad {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hrq : χ.isRealQuad) {z : CubicInt} (hz : 0 < sigmaReal z) :
    rayGrossenchar χ 0 0 z = χ.val z := by
  have hz0 : z ≠ 0 := by intro h; subst h; simp at hz
  unfold rayGrossenchar grossencharReal
  simp only [hz0, ↓reduceIte, hz]
  have hth : thetaOf χ = 0 := thetaOf_eq_zero_of_isRealQuad hM hrq
  have hδ : (if deltaOf χ = true then (1 : ℂ) else 1) = 1 := by cases deltaOf χ <;> rfl
  simp [hth, hδ]

lemma rayGrossenchar_real_of_isRealQuad {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hrq : χ.isRealQuad) {z : CubicInt} (hz : 0 < sigmaReal z) :
    (rayGrossenchar χ 0 0 z).im = 0 ∧
      ((rayGrossenchar χ 0 0 z).re = 1 ∨ (rayGrossenchar χ 0 0 z).re = -1 ∨
        (rayGrossenchar χ 0 0 z).re = 0) := by
  rw [rayGrossenchar_eq_val_of_isRealQuad hM hrq hz]
  refine ⟨χ.val_im_eq_zero_of_isRealQuad hM hrq z, ?_⟩
  by_cases hcop : Nat.Coprime z.norm.natAbs M
  · rcases χ.val_eq_one_or_neg_one_of_isRealQuad hM hrq z hcop with h | h
    · left; simp [h]
    · right; left; simp [h]
  · right; right; rw [χ.eq_zero_of_not_coprime z hcop]; simp

lemma rayHeckeLExt_conj_of_isRealQuad {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hrq : χ.isRealQuad) (s : ℂ) :
    rayHeckeLExt χ 0 0 (starRingEnd ℂ s) = starRingEnd ℂ (rayHeckeLExt χ 0 0 s) := by
  have h1 : rayHeckeLExt χ 0 0 (starRingEnd ℂ s) = rayHeckeLRemainder χ 0 0 (starRingEnd ℂ s) := by
    unfold rayHeckeLExt; simp only [Or.inl hrq.1, ↓reduceIte, zero_add]
  have h2 : rayHeckeLExt χ 0 0 s = rayHeckeLRemainder χ 0 0 s := by
    unfold rayHeckeLExt; simp only [Or.inl hrq.1, ↓reduceIte, zero_add]
  rw [h1, h2]
  unfold rayHeckeLRemainder
  simp only [Or.inl hrq.1, ↓reduceIte, zero_mul, sub_zero]
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte, map_mul, map_sub]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [map_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hpos : 0 < sigmaReal z := (mem_fundDomainFinset.mp hz).1.1
      have him := (rayGrossenchar_real_of_isRealQuad hM hrq hpos).1
      exact (Complex.conj_eq_iff_im.mpr him).symm
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hcpow : ∀ (k : ℕ), 0 < (k : ℝ) →
          ((k : ℂ) ^ (-starRingEnd ℂ s)) = starRingEnd ℂ ((k : ℂ) ^ (-s)) := by
        intro k hk
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'),
          Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'), ← Complex.exp_conj,
          map_mul, map_neg, ← Complex.ofReal_log hk.le, Complex.conj_ofReal]
      rw [hcpow n hn_pos, hcpow (n + 1) hn1_pos]

lemma rayHeckeLExt_im_eq_zero_of_isRealQuad {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hrq : χ.isRealQuad) (σ : ℝ) : (rayHeckeLExt χ 0 0 (σ : ℂ)).im = 0 := by
  have h := rayHeckeLExt_conj_of_isRealQuad hM hrq (σ : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

lemma liftMul_isRealQuad_of_isRealQuad {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {χ : RayChar M₁} (hrq : χ.isRealQuad) :
    ¬ (χ.liftMul (M₂ := M₂)).sq.isNontrivial ∧ sqShift (χ.liftMul (M₂ := M₂)) = 0 := by
  have hsq_triv : ¬ (χ.liftMul (M₂ := M₂)).sq.isNontrivial := by
    rintro ⟨r, hr, hne⟩
    apply hne
    have hcop : Nat.Coprime r.norm.natAbs (M₁ * M₂) := (Finset.mem_filter.mp hr).2
    have hcop1 : Nat.Coprime r.norm.natAbs M₁ :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_right M₁ M₂) hcop
    change (χ.liftMul (M₂ := M₂)).val r * (χ.liftMul (M₂ := M₂)).val r = 1
    simp only [RayChar.liftMul, if_pos hcop]
    rcases χ.val_eq_one_or_neg_one_of_isRealQuad hM₁ hrq r hcop1 with h | h <;> simp [h]
  have hfu : (χ.liftMul (M₂ := M₂)).val CubicInt.fundUnit = 1 := by
    have hfu_norm : CubicInt.fundUnit.norm.natAbs = 1 := by
      unfold CubicInt.fundUnit CubicInt.norm; norm_num
    have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs (M₁ * M₂) := by
      rw [hfu_norm]; exact Nat.coprime_one_left _
    change (if Nat.Coprime CubicInt.fundUnit.norm.natAbs (M₁ * M₂) then χ.val CubicInt.fundUnit else 0) = 1
    rw [if_pos hcop]
    exact χ.val_fundUnit_eq_one_of_isRealQuad hM₁ hrq
  have hsh0 : sqShift (χ.liftMul (M₂ := M₂)) = 0 := by
    unfold sqShift thetaOf
    rw [hfu, Complex.arg_one]
    simp
  exact ⟨hsq_triv, hsh0⟩

lemma liftMulLeft_isRealQuad_of_isRealQuad {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {χ : RayChar M₂} (hrq : χ.isRealQuad) :
    ¬ (χ.liftMulLeft (M₁ := M₁)).sq.isNontrivial ∧ sqShift (χ.liftMulLeft (M₁ := M₁)) = 0 := by
  have hsq_triv : ¬ (χ.liftMulLeft (M₁ := M₁)).sq.isNontrivial := by
    rintro ⟨r, hr, hne⟩
    apply hne
    have hcop : Nat.Coprime r.norm.natAbs (M₁ * M₂) := (Finset.mem_filter.mp hr).2
    have hcop2 : Nat.Coprime r.norm.natAbs M₂ :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_left M₂ M₁) hcop
    change (χ.liftMulLeft (M₁ := M₁)).val r * (χ.liftMulLeft (M₁ := M₁)).val r = 1
    simp only [RayChar.liftMulLeft, if_pos hcop]
    rcases χ.val_eq_one_or_neg_one_of_isRealQuad hM₂ hrq r hcop2 with h | h <;> simp [h]
  have hfu : (χ.liftMulLeft (M₁ := M₁)).val CubicInt.fundUnit = 1 := by
    have hfu_norm : CubicInt.fundUnit.norm.natAbs = 1 := by
      unfold CubicInt.fundUnit CubicInt.norm; norm_num
    have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs (M₁ * M₂) := by
      rw [hfu_norm]; exact Nat.coprime_one_left _
    change (if Nat.Coprime CubicInt.fundUnit.norm.natAbs (M₁ * M₂) then χ.val CubicInt.fundUnit else 0) = 1
    rw [if_pos hcop]
    exact χ.val_fundUnit_eq_one_of_isRealQuad hM₂ hrq
  have hsh0 : sqShift (χ.liftMulLeft (M₁ := M₁)) = 0 := by
    unfold sqShift thetaOf
    rw [hfu, Complex.arg_one]
    simp
  exact ⟨hsq_triv, hsh0⟩

/-- Finite Euler-factor product removed when lifting `χ : RayChar M₁` to `M₁ * M₂`. -/
def liftEulerFactor {M₁ : ℕ} (M₂ : ℕ) (χ : RayChar M₁) (s : ℂ) : ℂ :=
  ∏ n ∈ Finset.Icc 2 (M₂ ^ 3),
    ∏ π ∈ primeIdealNormFinset n,
      if ¬ Nat.Coprime n M₂ then (1 - rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-s)) else 1

lemma liftEulerFactor_differentiableOn {M₁ : ℕ} (M₂ : ℕ) (χ : RayChar M₁) :
    DifferentiableOn ℂ (liftEulerFactor M₂ χ) {s : ℂ | (2 : ℝ) / 3 < s.re} := by
  intro s _
  unfold liftEulerFactor
  have hprod_diff : ∀ {α : Type} (t : Finset α) (f : α → ℂ → ℂ),
      (∀ a ∈ t, DifferentiableAt ℂ (f a) s) →
      DifferentiableAt ℂ (fun w => ∏ a ∈ t, f a w) s := by
    intro α t f hf
    induction t using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
    | insert a t ha ih =>
      have h1 : (fun w => ∏ b ∈ insert a t, f b w) = fun w => f a w * ∏ b ∈ t, f b w := by
        ext w; exact Finset.prod_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a t)).mul (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have hdiff_at : DifferentiableAt ℂ (fun w : ℂ =>
      ∏ n ∈ Finset.Icc 2 (M₂ ^ 3),
        ∏ π ∈ primeIdealNormFinset n,
          if ¬ Nat.Coprime n M₂ then (1 - rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-w)) else 1) s := by
    refine hprod_diff _ _ fun n hn => hprod_diff _ _ fun π _ => ?_
    by_cases hnc : ¬ Nat.Coprime n M₂
    · simp only [if_pos hnc]
      have hn_ne : (n : ℂ) ≠ 0 := by
        have : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        exact_mod_cast (show n ≠ 0 by omega)
      have hcpow : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ (-w)) s := by
        have : (fun w : ℂ => (n : ℂ) ^ (-w)) = fun w => Complex.exp (Complex.log (n : ℂ) * (-w)) := by
          ext w; rw [Complex.cpow_def_of_ne_zero hn_ne]
        rw [this]
        exact (differentiableAt_id.neg.const_mul _).cexp
      exact (differentiableAt_const (1 : ℂ)).sub (hcpow.const_mul _)
    · simp only [if_neg hnc]; exact differentiableAt_const _
  exact hdiff_at.differentiableWithinAt

lemma liftEulerFactor_ne_zero {M₁ : ℕ} (M₂ : ℕ) (χ : RayChar M₁) {s : ℂ}
    (hs : (2 : ℝ) / 3 < s.re) : liftEulerFactor M₂ χ s ≠ 0 := by
  unfold liftEulerFactor
  refine Finset.prod_ne_zero_iff.mpr fun n hn =>
    Finset.prod_ne_zero_iff.mpr fun π _ => ?_
  by_cases hnc : ¬ Nat.Coprime n M₂
  · rw [if_pos hnc]
    intro h0
    have heq : rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnorm := congrArg norm heq
    rw [norm_one, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re] at hnorm
    have h1 : ‖rayGrossenchar χ 0 0 π‖ ≤ 1 := norm_rayGrossenchar_le_one χ 0 0 π
    have h2 : (n : ℝ) ^ (-s.re) < 1 := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      calc (n : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h2le (by linarith)
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    have hnn : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg hn_pos.le _
    nlinarith
  · rw [if_neg hnc]; exact one_ne_zero

lemma norm_liftEulerFactor_le {M₁ : ℕ} (M₂ : ℕ) (χ : RayChar M₁) {s : ℂ}
    (hs : (2 : ℝ) / 3 < s.re) :
    ‖liftEulerFactor M₂ χ s‖ ≤
      (2 : ℝ) ^ (∑ n ∈ Finset.Icc 2 (M₂ ^ 3), (primeIdealNormFinset n).card) := by
  unfold liftEulerFactor
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  gcongr with n hn
  rw [norm_prod]
  have hpt : ∀ π ∈ primeIdealNormFinset n,
      ‖if ¬ Nat.Coprime n M₂ then (1 - rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-s)) else 1‖ ≤ 2 := by
    intro π _
    by_cases hnc : ¬ Nat.Coprime n M₂
    · rw [if_pos hnc]
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hmul : ‖rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-s)‖ ≤ 1 := by
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.neg_re]
        have hle1 : (n : ℝ) ^ (-s.re) ≤ 1 := by
          calc (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
            _ = 1 := Real.rpow_zero _
        have h1' := norm_rayGrossenchar_le_one χ 0 0 π
        have hnn : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg hn_pos.le _
        nlinarith
      calc ‖1 - rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-s)‖
          ≤ ‖(1 : ℂ)‖ + ‖rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-s)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    · rw [if_neg hnc, norm_one]; norm_num
  calc ∏ π ∈ primeIdealNormFinset n,
          ‖if ¬ Nat.Coprime n M₂ then (1 - rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-s)) else 1‖
      ≤ ∏ _π ∈ primeIdealNormFinset n, (2 : ℝ) := by
          gcongr with π hπ; exact hpt π hπ
    _ = (2 : ℝ) ^ (primeIdealNormFinset n).card := by rw [Finset.prod_const]

private lemma cubicInt_dvd_ofInt_norm (π : CubicInt) : π ∣ CubicInt.ofInt π.norm := by
  refine ⟨⟨π.a ^ 2 - 2 * π.b * π.c, 2 * π.c ^ 2 - π.a * π.b, π.b ^ 2 - π.a * π.c⟩, ?_⟩
  apply CubicInt.ext <;> simp only [CubicInt.ofInt, CubicInt.norm, CubicInt.mul_a, CubicInt.mul_b,
    CubicInt.mul_c] <;> ring

private lemma cubicInt_ofInt_mul (x y : ℤ) :
    CubicInt.ofInt (x * y) = CubicInt.ofInt x * CubicInt.ofInt y := by
  apply CubicInt.ext <;> simp only [CubicInt.ofInt, CubicInt.mul_a, CubicInt.mul_b, CubicInt.mul_c] <;> ring

private lemma cubicInt_ofInt_norm_eq (x : ℤ) : (CubicInt.ofInt x).norm = x ^ 3 := by
  simp only [CubicInt.ofInt, CubicInt.norm]; ring

private lemma cubicInt_prime_dvd_ofInt_prime_factor {π : CubicInt} (hpr : Prime π) :
    ∀ {m : ℕ}, 1 ≤ m → π ∣ CubicInt.ofInt (m : ℤ) →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ π ∣ CubicInt.ofInt (q : ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hdvd
    by_cases hm1 : m = 1
    · subst hm1
      exfalso
      have h1 : CubicInt.ofInt ((1 : ℕ) : ℤ) = 1 := rfl
      rw [h1] at hdvd
      exact hpr.not_unit (isUnit_of_dvd_one hdvd)
    · obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hm1
      rcases hq_dvd with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hm
      have hprod : CubicInt.ofInt ((q * k : ℕ) : ℤ) =
          CubicInt.ofInt (q : ℤ) * CubicInt.ofInt (k : ℤ) := by
        push_cast; exact cubicInt_ofInt_mul _ _
      rw [hprod] at hdvd
      rcases hpr.dvd_or_dvd hdvd with hq | hk
      · exact ⟨q, hq_pr, dvd_mul_right q k, hq⟩
      · have hk_lt : k < q * k := by
          have := hq_pr.two_le
          nlinarith
        obtain ⟨q', hq'_pr, hq'_dvd, hq'_pi⟩ := ih k hk_lt hk1 hk
        exact ⟨q', hq'_pr, dvd_mul_of_dvd_right hq'_dvd q, hq'_pi⟩

/-- Every prime ideal in `primeIdealNormFinset n` whose norm is not coprime to `M₂ >= 1`
    satisfies `n <= M₂^3`. -/
private lemma norm_le_cube_of_not_coprime_primeIdeal {M₂ n : ℕ} (hM₂ : 1 ≤ M₂)
    (π : CubicInt) (hπ : π ∈ primeIdealNormFinset n) (hnc : ¬ Nat.Coprime n M₂) :
    n ≤ M₂ ^ 3 := by
  have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp hπ
  have hgt1 := norm_natAbs_gt_one_of_isCanonPrime hcp
  have hpos_norm : 0 < π.norm := norm_pos_of_inFundDomain hcp.1
  have hn_cast : (n : ℤ) = π.norm := by
    rw [← hnorm]; exact Int.natAbs_of_nonneg hpos_norm.le
  have hdvd_n : π ∣ CubicInt.ofInt (n : ℤ) := by
    rw [hn_cast]; exact cubicInt_dvd_ofInt_norm π
  obtain ⟨q, hq_pr, hq_dvd_n, hq_pi⟩ :=
    cubicInt_prime_dvd_ofInt_prime_factor hcp.2 (by omega) hdvd_n
  -- `π ∣ ofInt q` implies `n = π.norm.natAbs ∣ (ofInt q).norm.natAbs = q^3`.
  have hn_dvd_q3 : n ∣ q ^ 3 := by
    rcases hq_pi with ⟨w, hw⟩
    have hnm := congrArg CubicInt.norm hw
    rw [cubicInt_ofInt_norm_eq, CubicInt.norm_mul] at hnm
    have hnat := congrArg Int.natAbs hnm
    rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, hnorm] at hnat
    exact ⟨w.norm.natAbs, hnat⟩
  -- Since `¬ Coprime n M₂`, there is a prime `p ∣ gcd n M₂`, so `p ∣ n ∣ q^3`, hence `p = q`.
  have hg_gt1 : 1 < Nat.gcd n M₂ := by
    have hne1 : Nat.gcd n M₂ ≠ 1 := hnc
    have hpos : 0 < Nat.gcd n M₂ := Nat.gcd_pos_of_pos_right n (by omega)
    omega
  obtain ⟨p, hp_pr, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hg_gt1.ne'
  have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left n M₂)
  have hp_dvd_M2 : p ∣ M₂ := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right n M₂)
  have hp_dvd_q : p ∣ q := hp_pr.dvd_of_dvd_pow (dvd_trans hp_dvd_n hn_dvd_q3)
  have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hp_dvd_q
  subst hp_eq_q
  have hp_le_M2 : p ≤ M₂ := Nat.le_of_dvd (by omega) hp_dvd_M2
  exact (Nat.le_of_dvd (pow_pos hp_pr.pos 3) hn_dvd_q3).trans (Nat.pow_le_pow_left hp_le_M2 3)

/-- Summability of the terms of `rayLogL` for `Re(s) > 1`. -/
lemma summable_rayLogL_terms {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π else 0) := by
  have hdom : Summable (fun n : ℕ => 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))) :=
    (summable_idealNormCount_rpow hs).mul_left 2
  refine Summable.of_norm_bounded hdom fun n => ?_
  by_cases hn : 2 ≤ n
  · simp only [hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_rpow_le : (n : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      calc (n : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h2_le (by linarith)
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    have hterm_le : ∀ π ∈ primeIdealNormFinset n, ‖rayLogTerm χ j k s π‖ ≤ 2 * (n : ℝ) ^ (-s.re) := by
      intro π hπ
      have hnorm : π.norm.natAbs = n := (mem_primeIdealNormFinset_iff.mp hπ).2
      set z : ℂ := rayGrossenchar χ j k π * (n : ℂ) ^ (-s)
      have hz_norm : ‖z‖ ≤ (n : ℝ) ^ (-s.re) := by
        dsimp only [z]
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
        calc ‖rayGrossenchar χ j k π‖ * (n : ℝ) ^ (-s.re)
            ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
          _ = (n : ℝ) ^ (-s.re) := one_mul _
      have hz_le_half : ‖z‖ ≤ 1 / 2 := hz_norm.trans hn_rpow_le
      have hz_lt1 : ‖z‖ < 1 := by linarith
      have hlog_eq : rayLogTerm χ j k s π = ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
        unfold rayLogTerm; rw [hnorm]
      rw [hlog_eq]
      have hgeom : Summable (fun m : ℕ => ‖z‖ * ‖z‖ ^ m) :=
        (summable_geometric_of_lt_one (norm_nonneg _) hz_lt1).mul_left ‖z‖
      have hterm_m : ∀ m : ℕ, ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ≤ ‖z‖ * ‖z‖ ^ m := by
        intro m
        rw [norm_div, Complex.norm_pow, Complex.norm_natCast]
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
        calc ‖z‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ ‖z‖ ^ (m + 1) := div_le_self (by positivity) hm1
          _ = ‖z‖ * ‖z‖ ^ m := by rw [pow_succ']
      have hsumm_m : Summable (fun m : ℕ => ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_m hgeom
      have hbd : ‖∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ≤ ∑' m : ℕ, ‖z‖ * ‖z‖ ^ m :=
        (norm_tsum_le_tsum_norm hsumm_m).trans (hsumm_m.tsum_le_tsum hterm_m hgeom)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hz_lt1] at hbd
      have h1mz : (1 : ℝ) / 2 ≤ 1 - ‖z‖ := by linarith
      have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc ‖∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖
          ≤ ‖z‖ * (1 - ‖z‖)⁻¹ := hbd
        _ ≤ (n : ℝ) ^ (-s.re) * 2 := mul_le_mul hz_norm hinv (by positivity) (by positivity)
        _ = 2 * (n : ℝ) ^ (-s.re) := mul_comm _ _
    have hcard : (primeIdealNormFinset n).card ≤ idealNormCount n := by
      unfold idealNormCount
      refine Finset.card_le_card fun π hπ => ?_
      have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp hπ
      have hpos : 0 < π.norm := norm_pos_of_inFundDomain hcp.1
      have hle : (π.norm : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show π.norm ≤ (n : ℤ) by omega)
      exact Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hcp.1, hle⟩, hnorm⟩
    calc ‖∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π‖
        ≤ ∑ π ∈ primeIdealNormFinset n, ‖rayLogTerm χ j k s π‖ := norm_sum_le _ _
      _ ≤ ∑ _π ∈ primeIdealNormFinset n, (2 * (n : ℝ) ^ (-s.re)) := Finset.sum_le_sum hterm_le
      _ = ((primeIdealNormFinset n).card : ℝ) * (2 * (n : ℝ) ^ (-s.re)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (idealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-s.re)) := by
          gcongr
      _ = 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) := by ring
  · simp only [hn, ↓reduceIte, norm_zero]
    positivity

/-- Euler-factor identity on `{Re(s) > 1}` for lifting `χ : RayChar M₁` to `M₁ * M₂`. -/
lemma rayHeckeL_liftMul_eq_prod_mul {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (χ : RayChar M₁) {s : ℂ} (hs : 1 < s.re) :
    rayHeckeL (χ.liftMul (M₂ := M₂)) 0 0 s =
      liftEulerFactor M₂ χ s * rayHeckeL χ 0 0 s := by
  rw [← exp_rayLogL_eq_rayHeckeL (χ.liftMul (M₂ := M₂)) 0 0 hs,
    ← exp_rayLogL_eq_rayHeckeL χ 0 0 hs]
  have hterm_eq : ∀ (n : ℕ) (π : CubicInt), π ∈ primeIdealNormFinset n →
      rayLogTerm (χ.liftMul (M₂ := M₂)) 0 0 s π =
        if Nat.Coprime n M₂ then rayLogTerm χ 0 0 s π else 0 := by
    intro n π hπ
    have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp hπ
    have hpos : 0 < sigmaReal π := hcp.1.1
    have hπ0 : π ≠ 0 := by intro h; subst h; simp at hpos
    have hth_eq : thetaOf (χ.liftMul (M₂ := M₂)) = thetaOf χ := by
      unfold thetaOf
      have hfu_norm : CubicInt.fundUnit.norm.natAbs = 1 := by
        unfold CubicInt.fundUnit CubicInt.norm; norm_num
      have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs (M₁ * M₂) := by
        rw [hfu_norm]; exact Nat.coprime_one_left _
      have hval : (χ.liftMul (M₂ := M₂)).val CubicInt.fundUnit = χ.val CubicInt.fundUnit := by
        change (if Nat.Coprime CubicInt.fundUnit.norm.natAbs (M₁ * M₂) then χ.val CubicInt.fundUnit else 0) = _
        rw [if_pos hcop]
      rw [hval]
    have hδ_eq : deltaOf (χ.liftMul (M₂ := M₂)) = deltaOf χ := by
      unfold deltaOf
      have hm1_norm : (-1 : CubicInt).norm.natAbs = 1 := by
        unfold CubicInt.norm; norm_num
      have hcop : Nat.Coprime (-1 : CubicInt).norm.natAbs (M₁ * M₂) := by
        rw [hm1_norm]; exact Nat.coprime_one_left _
      have hval : (χ.liftMul (M₂ := M₂)).val (-1) = χ.val (-1) := by
        change (if Nat.Coprime (-1 : CubicInt).norm.natAbs (M₁ * M₂) then χ.val (-1) else 0) = _
        rw [if_pos hcop]
      rw [hval]
    by_cases hcop2 : Nat.Coprime n M₂
    · rw [if_pos hcop2]
      have hgr_eq : rayGrossenchar (χ.liftMul (M₂ := M₂)) 0 0 π = rayGrossenchar χ 0 0 π := by
        unfold rayGrossenchar grossencharReal
        simp only [hπ0, ↓reduceIte, hth_eq, hδ_eq]
        congr 1
        by_cases hcop1 : Nat.Coprime π.norm.natAbs M₁
        · have hcop12 : Nat.Coprime π.norm.natAbs (M₁ * M₂) :=
            Nat.Coprime.mul_right hcop1 (hnorm.symm ▸ hcop2)
          change (if Nat.Coprime π.norm.natAbs (M₁ * M₂) then χ.val π else 0) = _
          rw [if_pos hcop12]
        · have hnc12 : ¬ Nat.Coprime π.norm.natAbs (M₁ * M₂) := fun h =>
            hcop1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right M₁ M₂) h)
          change (if Nat.Coprime π.norm.natAbs (M₁ * M₂) then χ.val π else 0) = _
          rw [if_neg hnc12]
          exact (χ.eq_zero_of_not_coprime π hcop1).symm
      unfold rayLogTerm
      rw [hgr_eq]
    · rw [if_neg hcop2]
      have hnc12 : ¬ Nat.Coprime π.norm.natAbs (M₁ * M₂) := fun h =>
        hcop2 (hnorm ▸ Nat.Coprime.coprime_dvd_right (dvd_mul_left M₂ M₁) h)
      have hgr0 : rayGrossenchar (χ.liftMul (M₂ := M₂)) 0 0 π = 0 := by
        unfold rayGrossenchar
        have hval0 : (χ.liftMul (M₂ := M₂)).val π = 0 := by
          change (if Nat.Coprime π.norm.natAbs (M₁ * M₂) then χ.val π else 0) = 0
          rw [if_neg hnc12]
        rw [hval0, zero_mul]
      unfold rayLogTerm
      simp [hgr0]
  have hsum_lift : Summable (fun n : ℕ =>
      if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm (χ.liftMul (M₂ := M₂)) 0 0 s π else 0) :=
    summable_rayLogL_terms (χ.liftMul (M₂ := M₂)) 0 0 hs
  have hsum_orig : Summable (fun n : ℕ =>
      if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm χ 0 0 s π else 0) :=
    summable_rayLogL_terms χ 0 0 hs
  have hdiff_eq : rayLogL χ 0 0 s - rayLogL (χ.liftMul (M₂ := M₂)) 0 0 s =
      ∑ n ∈ Finset.Icc 2 (M₂ ^ 3), ∑ π ∈ primeIdealNormFinset n,
        if ¬ Nat.Coprime n M₂ then rayLogTerm χ 0 0 s π else 0 := by
    unfold rayLogL
    rw [← hsum_orig.tsum_sub hsum_lift]
    rw [tsum_eq_sum (s := Finset.Icc 2 (M₂ ^ 3))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      simp only [hn2, ↓reduceIte, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun π hπ => ?_
      rw [hterm_eq n π hπ]
      by_cases hc : Nat.Coprime n M₂
      · rw [if_pos hc, if_neg (not_not.mpr hc), sub_self]
      · rw [if_neg hc, if_pos hc, sub_zero]
    · intro n hn
      by_cases hn2 : 2 ≤ n
      · simp only [hn2, ↓reduceIte, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun π hπ => ?_
        have hcop2 : Nat.Coprime n M₂ := by
          by_contra hnc
          have hle := norm_le_cube_of_not_coprime_primeIdeal hM₂ π hπ hnc
          exact hn (Finset.mem_Icc.mpr ⟨hn2, hle⟩)
        rw [hterm_eq n π hπ, if_pos hcop2, sub_self]
      · simp [hn2]
  -- Evaluate `Complex.exp (- (rayLogL χ - rayLogL (χ.liftMul))) = liftEulerFactor M₂ χ s`:
  have hexp_neg : Complex.exp (-(rayLogL χ 0 0 s - rayLogL (χ.liftMul (M₂ := M₂)) 0 0 s)) =
      liftEulerFactor M₂ χ s := by
    rw [hdiff_eq, ← Finset.sum_neg_distrib, Complex.exp_sum]
    unfold liftEulerFactor
    refine Finset.prod_congr rfl fun n hn => ?_
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun π hπ => ?_
    by_cases hnc : ¬ Nat.Coprime n M₂
    · rw [if_pos hnc, if_pos hnc]
      have hnorm : π.norm.natAbs = n := (mem_primeIdealNormFinset_iff.mp hπ).2
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      set z : ℂ := rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-s)
      have hz_lt1 : ‖z‖ < 1 := by
        dsimp only [z]
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.neg_re]
        have h1 := norm_rayGrossenchar_le_one χ 0 0 π
        have h2 : (n : ℝ) ^ (-s.re) < 1 := by
          calc (n : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn2) (by linarith)
            _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
            _ = 1 := Real.rpow_zero 2
        have hnn : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg hn_pos.le _
        nlinarith
      have hlog_eq : -rayLogTerm χ 0 0 s π = Complex.log (1 - z) := by
        have h1 := Complex.hasSum_taylorSeries_neg_log hz_lt1
        have h2 : rayLogTerm χ 0 0 s π = ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
          unfold rayLogTerm; rw [hnorm]
        have h3 : ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) = -Complex.log (1 - z) := by
          have hshift := h1.tsum_eq
          rw [← hshift, h1.summable.tsum_eq_zero_add]
          simp
        rw [h2, h3, neg_neg]
      rw [hlog_eq, Complex.exp_log]
      intro h0
      have h1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hz_lt1
      linarith
    · rw [if_neg hnc, if_neg hnc, neg_zero, Complex.exp_zero]
  calc Complex.exp (rayLogL (χ.liftMul (M₂ := M₂)) 0 0 s)
      = Complex.exp (-(rayLogL χ 0 0 s - rayLogL (χ.liftMul (M₂ := M₂)) 0 0 s) +
          rayLogL χ 0 0 s) := by congr 1; ring
    _ = Complex.exp (-(rayLogL χ 0 0 s - rayLogL (χ.liftMul (M₂ := M₂)) 0 0 s)) *
          Complex.exp (rayLogL χ 0 0 s) := Complex.exp_add _ _
    _ = liftEulerFactor M₂ χ s * Complex.exp (rayLogL χ 0 0 s) := by rw [hexp_neg]

private lemma isPreconnected_halfSpace_diff_one :
    IsPreconnected ({w : ℂ | (2 : ℝ) / 3 < w.re} \ {(1 : ℂ)}) := by
  let S : Set ℂ := {w : ℂ | (2 : ℝ) / 3 < w.re} \ {(1 : ℂ)}
  have hline : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ S) → JoinedIn S a b := by
    intro a b h
    exact JoinedIn.ofLine AffineMap.lineMap_continuous.continuousOn
      (AffineMap.lineMap_apply_zero a b) (AffineMap.lineMap_apply_one a b)
      (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)
  have hS_path : IsPathConnected S := by
    refine ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, fun z hz => ?_⟩
    by_cases hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap (2 : ℂ) z t ∈ S
    · exact hline (2 : ℂ) z hseg
    · have hz_im0 : z.im = 0 := by
        by_contra hne
        apply hseg
        intro t ht
        refine ⟨?_, ?_⟩
        · simp [AffineMap.lineMap_apply_module, Complex.real_smul]
          have h1 : (2 : ℝ) / 3 < z.re := hz.1
          nlinarith [ht.1, ht.2, mul_nonneg ht.1 (show (0 : ℝ) ≤ z.re - 2 / 3 by linarith)]
        · intro heq
          have him := congrArg Complex.im heq
          simp [AffineMap.lineMap_apply_module, Complex.real_smul] at him
          have ht0 : t = 0 := by
            rcases him with h | h
            · exact h
            · exact absurd h hne
          subst ht0
          simp [AffineMap.lineMap_apply_module] at heq
      have hp1 : JoinedIn S (2 : ℂ) (1 + I) := hline (2 : ℂ) (1 + I) fun t ht => by
        refine ⟨?_, ?_⟩
        · simp [AffineMap.lineMap_apply_module, Complex.real_smul]
          nlinarith [ht.1, ht.2]
        · intro heq
          have him := congrArg Complex.im heq
          simp [AffineMap.lineMap_apply_module, Complex.real_smul] at him
          have ht0 : t = 0 := by linarith
          subst ht0
          simp [AffineMap.lineMap_apply_module] at heq
      have hp2 : JoinedIn S (1 + I) z := hline (1 + I) z fun t ht => by
        refine ⟨?_, ?_⟩
        · simp [AffineMap.lineMap_apply_module, Complex.real_smul]
          have h1 : (2 : ℝ) / 3 < z.re := hz.1
          nlinarith [ht.1, ht.2, mul_nonneg ht.1 (show (0 : ℝ) ≤ z.re - 2 / 3 by linarith)]
        · intro heq
          have him := congrArg Complex.im heq
          simp only [AffineMap.lineMap_apply_module, Complex.add_im, Complex.real_smul,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.I_im,
            hz_im0, mul_zero, zero_mul, zero_add, mul_one] at him
          have ht1 : t = 1 := by linarith
          subst ht1
          simp [AffineMap.lineMap_apply_module] at heq
          exact hz.2 heq
      exact hp1.trans hp2
  exact hS_path.isConnected.isPreconnected

/-- Analytic continuation of `rayHeckeL_liftMul_eq_prod_mul` to `{Re(s) > 2/3} \ {1}`. -/
theorem rayHeckeLExt_liftMul_eq_prod_mul {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (χ : RayChar M₁) {s : ℂ} (hs : (2 : ℝ) / 3 < s.re) (hs1 : s ≠ 1) :
    rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0 s =
      liftEulerFactor M₂ χ s * rayHeckeLExt χ 0 0 s := by
  have hM12 : 1 ≤ M₁ * M₂ := Nat.mul_pos (by omega) (by omega)
  let S : Set ℂ := {w : ℂ | (2 : ℝ) / 3 < w.re} \ {(1 : ℂ)}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf1_diff : DifferentiableOn ℂ (rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0) S :=
    fun w hw => (differentiableAt_rayHeckeLExt hM12 _ 0 0 hw.1 hw.2).differentiableWithinAt
  have hf1_an : AnalyticOnNhd ℂ (rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0) S :=
    hf1_diff.analyticOnNhd hS_open
  have hf2_diff : DifferentiableOn ℂ (fun w => liftEulerFactor M₂ χ w * rayHeckeLExt χ 0 0 w) S :=
    fun w hw => ((liftEulerFactor_differentiableOn M₂ χ w hw.1).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw.1) |>.mul
      (differentiableAt_rayHeckeLExt hM₁ χ 0 0 hw.1 hw.2)).differentiableWithinAt
  have hf2_an : AnalyticOnNhd ℂ (fun w => liftEulerFactor M₂ χ w * rayHeckeLExt χ 0 0 w) S :=
    hf2_diff.analyticOnNhd hS_open
  have hev : rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0 =ᶠ[𝓝 (2 : ℂ)]
      (fun w => liftEulerFactor M₂ χ w * rayHeckeLExt χ 0 0 w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re})] with w hw
    rw [rayHeckeLExt_eq_of_re_gt_one hM12 _ 0 0 hw, rayHeckeLExt_eq_of_re_gt_one hM₁ χ 0 0 hw]
    exact rayHeckeL_liftMul_eq_prod_mul hM₁ hM₂ χ hw
  exact hf1_an.eqOn_of_preconnected_of_eventuallyEq hf2_an isPreconnected_halfSpace_diff_one
    ⟨by norm_num, by norm_num⟩ hev ⟨hs, hs1⟩

/-- Removable-singularity product `(s - 1) * rayHeckeLExt χ 0 0 s` for trivial `χ`. -/
def rayTrivProd {M : ℕ} (χ : RayChar M) (w : ℂ) : ℂ :=
  if w = 1 then (rayPrincipalResidue M : ℂ) else (w - 1) * rayHeckeLExt χ 0 0 w

/-- Holomorphicity of `rayTrivProd χ` on `{Re(w) > 2/3}` when `¬ χ.isNontrivial`. -/
lemma differentiableOn_rayTrivProd {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (hnot : ¬ χ.isNontrivial) :
    DifferentiableOn ℂ (rayTrivProd χ) {w : ℂ | (2 : ℝ) / 3 < w.re} := by
  have hg_diff_ne1 : DifferentiableOn ℂ (rayTrivProd χ) ({w : ℂ | (2 : ℝ) / 3 < w.re} \ {1}) := by
    intro w ⟨hw, hw1⟩
    have hev : rayTrivProd χ =ᶠ[𝓝 w] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
      filter_upwards [isOpen_ne.mem_nhds hw1] with z hz; simp only [rayTrivProd, hz, ↓reduceIte]
    exact (((differentiableAt_id.sub (differentiableAt_const _)).mul
      (differentiableAt_rayHeckeLExt hM χ 0 0 hw hw1)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hg_cont1 : ContinuousAt (rayTrivProd χ) 1 := by
    have hlim_zeta : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one
    have hrem_cont : ContinuousAt (rayHeckeLRemainder χ 0 0) 1 :=
      ((differentiableOn_rayHeckeLRemainder hM χ 0 0).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num))).continuousAt
    have hlim_rem : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder χ 0 0 w) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder χ 0 0 w)
          (𝓝[≠] (1 : ℂ)) (𝓝 (((1 : ℂ) - 1) * rayHeckeLRemainder χ 0 0 1)) :=
        ((continuousAt_id.sub continuousAt_const).mul hrem_cont).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    have heq : rayTrivProd χ =ᶠ[𝓝[≠] (1 : ℂ)] fun w =>
        (rayPrincipalResidue M : ℂ) * ((w - 1) * riemannZeta w) + (w - 1) * rayHeckeLRemainder χ 0 0 w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 1 := hw
      have hnot' : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [hnot]
      simp only [rayTrivProd, hw', ↓reduceIte, rayHeckeLExt, hnot']; ring
    have ht := (hlim_zeta.const_mul (rayPrincipalResidue M : ℂ)).add hlim_rem
    have ht' : Tendsto (fun w : ℂ => (rayPrincipalResidue M : ℂ) * ((w - 1) * riemannZeta w) +
        (w - 1) * rayHeckeLRemainder χ 0 0 w) (𝓝[≠] (1 : ℂ)) (𝓝 (rayPrincipalResidue M : ℂ)) := by
      simpa using ht
    exact continuousAt_iff_punctured_nhds.mpr (by simpa [rayTrivProd] using ht'.congr' heq.symm)
  have hg_diff1 : DifferentiableAt ℂ (rayTrivProd χ) 1 := by
    have h1 : DifferentiableOn ℂ (rayTrivProd χ) (Metric.ball (1 : ℂ) (1 / 4) \ {1}) :=
      hg_diff_ne1.mono fun w ⟨hw, hw1⟩ => ⟨by
        have hdist : ‖w - 1‖ < (1 : ℝ) / 4 := by
          simpa [Metric.mem_ball, Complex.dist_eq] using hw
        have hre : |w.re - 1| ≤ ‖w - 1‖ := by
          have := Complex.abs_re_le_norm (w - 1); simpa using this
        have hlo_re : -((1 : ℝ) / 4) ≤ w.re - 1 := (abs_le.mp (hre.trans hdist.le)).1
        show (2 : ℝ) / 3 < w.re
        linarith, hw1⟩
    have hlo : (fun w : ℂ => rayTrivProd χ w - rayTrivProd χ 1) =o[𝓝[≠] (1 : ℂ)] fun w => (w - 1)⁻¹ := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have hlim : Tendsto (fun w : ℂ => (w - 1) * (rayTrivProd χ w - rayTrivProd χ 1)) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
          have h2 : ContinuousAt (fun w : ℂ => (w - 1) * (rayTrivProd χ w - rayTrivProd χ 1)) 1 :=
            (continuousAt_id.sub continuousAt_const).mul (hg_cont1.sub continuousAt_const)
          simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have : w - 1 ≠ 0 := sub_ne_zero.mpr hw
        field_simp [this]
      · filter_upwards [self_mem_nhdsWithin] with w hw h0
        exfalso; exact inv_ne_zero (sub_ne_zero.mpr hw) h0
    have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))) h1 hlo
    have hlim_eq : limUnder (𝓝[≠] (1 : ℂ)) (rayTrivProd χ) = rayTrivProd χ 1 :=
      (continuousAt_iff_punctured_nhds.mp hg_cont1).limUnder_eq
    have heq_upd : Function.update (rayTrivProd χ) 1 (limUnder (𝓝[≠] (1 : ℂ)) (rayTrivProd χ)) = rayTrivProd χ := by
      rw [hlim_eq]; exact Function.update_eq_self _ _
    rw [heq_upd] at hupd
    exact hupd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  intro w hw
  by_cases hw1 : w = 1
  · subst hw1; exact hg_diff1.differentiableWithinAt
  · exact (hg_diff_ne1.differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton).mem_nhds
        ⟨hw, hw1⟩)).differentiableWithinAt

/-- If `χ : RayChar M₁` is nontrivial, then its lift `χ.liftMul : RayChar (M₁ * M₂)` is also nontrivial. -/
lemma liftMul_isNontrivial {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {χ : RayChar M₁} (hnt : χ.isNontrivial) :
    (χ.liftMul (M₂ := M₂)).isNontrivial := by
  have hM12 : 1 ≤ M₁ * M₂ := Nat.mul_pos (by omega) (by omega)
  by_contra htriv
  have h1 : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0 w)
      (𝓝[≠] (1 : ℂ)) (𝓝 ((rayPrincipalResidue (M₁ * M₂) : ℂ))) := by
    have hcont : ContinuousAt (rayTrivProd (χ.liftMul (M₂ := M₂))) 1 :=
      ((differentiableOn_rayTrivProd hM12 _ htriv 1 (by norm_num)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
    have hev : (fun w : ℂ => (w - 1) * rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0 w) =ᶠ[𝓝[≠] (1 : ℂ)]
        rayTrivProd (χ.liftMul (M₂ := M₂)) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 1 := hw
      simp [rayTrivProd, hw']
    have hlim : Tendsto (rayTrivProd (χ.liftMul (M₂ := M₂))) (𝓝[≠] (1 : ℂ))
        (𝓝 (rayTrivProd (χ.liftMul (M₂ := M₂)) 1)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [rayTrivProd] using hlim.congr' hev.symm
  have h2 : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0 w)
      (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hcont_f : ContinuousAt (fun w : ℂ => (w - 1) * (liftEulerFactor M₂ χ w * rayHeckeLExt χ 0 0 w)) 1 := by
      have hc1 : ContinuousAt (fun w : ℂ => w - 1) 1 := continuousAt_id.sub continuousAt_const
      have hc2 : ContinuousAt (liftEulerFactor M₂ χ) 1 :=
        ((liftEulerFactor_differentiableOn M₂ χ 1 (by norm_num)).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
      have hc3 : ContinuousAt (rayHeckeLExt χ 0 0) 1 :=
        (differentiableAt_rayHeckeLExt_nontrivial hM₁ χ 0 0 (Or.inl hnt) (by norm_num)).continuousAt
      exact hc1.mul (hc2.mul hc3)
    have hev : (fun w : ℂ => (w - 1) * rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0 w) =ᶠ[𝓝[≠] (1 : ℂ)]
        (fun w : ℂ => (w - 1) * (liftEulerFactor M₂ χ w * rayHeckeLExt χ 0 0 w)) := by
      have hopen : {w : ℂ | (2 : ℝ) / 3 < w.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hw hw1
      rw [rayHeckeLExt_liftMul_eq_prod_mul hM₁ hM₂ χ hw hw1]
    have hlim : Tendsto (fun w : ℂ => (w - 1) * (liftEulerFactor M₂ χ w * rayHeckeLExt χ 0 0 w))
        (𝓝[≠] (1 : ℂ)) (𝓝 (((1 : ℂ) - 1) * (liftEulerFactor M₂ χ 1 * rayHeckeLExt χ 0 0 1))) :=
      hcont_f.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlim.congr' hev.symm
  have heq : ((rayPrincipalResidue (M₁ * M₂) : ℂ)) = 0 := tendsto_nhds_unique h1 h2
  have hpos := rayPrincipalResidue_pos hM12
  exact hpos.ne' (Complex.ofReal_eq_zero.mp heq)

/-- At `s = 1` as well when `χ` is nontrivial. -/
lemma rayHeckeLExt_liftMul_eq_prod_mul_at_one {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {χ : RayChar M₁} (hnt : χ.isNontrivial) :
    rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0 1 =
      liftEulerFactor M₂ χ 1 * rayHeckeLExt χ 0 0 1 := by
  have hM12 : 1 ≤ M₁ * M₂ := Nat.mul_pos (by omega) (by omega)
  have hnt12 := liftMul_isNontrivial hM₁ hM₂ hnt
  have hc1 : ContinuousAt (rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0) 1 :=
    (differentiableAt_rayHeckeLExt_nontrivial hM12 _ 0 0 (Or.inl hnt12) (by norm_num)).continuousAt
  have hc2 : ContinuousAt (fun w : ℂ => liftEulerFactor M₂ χ w * rayHeckeLExt χ 0 0 w) 1 :=
    (((liftEulerFactor_differentiableOn M₂ χ 1 (by norm_num)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt).mul
    (differentiableAt_rayHeckeLExt_nontrivial hM₁ χ 0 0 (Or.inl hnt) (by norm_num)).continuousAt
  have hev : rayHeckeLExt (χ.liftMul (M₂ := M₂)) 0 0 =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun w : ℂ => liftEulerFactor M₂ χ w * rayHeckeLExt χ 0 0 w) := by
    have hopen : {w : ℂ | (2 : ℝ) / 3 < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hw hw1
    exact rayHeckeLExt_liftMul_eq_prod_mul hM₁ hM₂ χ hw hw1
  exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
    ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- Symmetric versions for `liftMulLeft` (by casting `M₁ * M₂ = M₂ * M₁`). -/
lemma rayHeckeLExt_liftMulLeft_eq_prod_mul {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (χ : RayChar M₂) {s : ℂ} (hs : (2 : ℝ) / 3 < s.re) (hs1 : s ≠ 1) :
    rayHeckeLExt (χ.liftMulLeft (M₁ := M₁)) 0 0 s =
      liftEulerFactor M₁ χ s * rayHeckeLExt χ 0 0 s := by
  -- Identical pointwise values to `χ.liftMul` under `M₁ * M₂ = M₂ * M₁`.
  have hM12 : 1 ≤ M₁ * M₂ := Nat.mul_pos (by omega) (by omega)
  have hM21 : 1 ≤ M₂ * M₁ := Nat.mul_pos (by omega) (by omega)
  have hval_eq : ∀ x : CubicInt,
      (χ.liftMulLeft (M₁ := M₁)).val x = (χ.liftMul (M₂ := M₁)).val x := by
    intro x
    simp only [RayChar.liftMulLeft, RayChar.liftMul, mul_comm M₁ M₂]
  have hnt_iff : (χ.liftMulLeft (M₁ := M₁)).isNontrivial ↔ (χ.liftMul (M₂ := M₁)).isNontrivial := by
    unfold RayChar.isNontrivial
    simp only [mul_comm M₁ M₂, hval_eq]
  have hth_eq : thetaOf (χ.liftMulLeft (M₁ := M₁)) = thetaOf (χ.liftMul (M₂ := M₁)) := by
    unfold thetaOf; rw [hval_eq]
  have hδ_eq : deltaOf (χ.liftMulLeft (M₁ := M₁)) = deltaOf (χ.liftMul (M₂ := M₁)) := by
    unfold deltaOf; rw [hval_eq]
  have hgr_eq : ∀ z : CubicInt,
      rayGrossenchar (χ.liftMulLeft (M₁ := M₁)) 0 0 z =
        rayGrossenchar (χ.liftMul (M₂ := M₁)) 0 0 z := by
    intro z; unfold rayGrossenchar grossencharReal; rw [hval_eq, hth_eq, hδ_eq]
  have hres_eq : rayPrincipalResidue (M₁ * M₂) = rayPrincipalResidue (M₂ * M₁) := by
    rw [mul_comm]
  have hext_eq : rayHeckeLExt (χ.liftMulLeft (M₁ := M₁)) 0 0 s =
      rayHeckeLExt (χ.liftMul (M₂ := M₁)) 0 0 s := by
    unfold rayHeckeLExt rayHeckeLRemainder
    simp only [hnt_iff, hres_eq, hgr_eq]
  rw [hext_eq]
  exact rayHeckeLExt_liftMul_eq_prod_mul hM₂ hM₁ χ hs hs1

lemma liftMulLeft_isNontrivial {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {χ : RayChar M₂} (hnt : χ.isNontrivial) :
    (χ.liftMulLeft (M₁ := M₁)).isNontrivial := by
  have h := liftMul_isNontrivial hM₂ hM₁ hnt
  unfold RayChar.isNontrivial at h ⊢
  simpa only [mul_comm M₁ M₂, RayChar.liftMulLeft, RayChar.liftMul] using h

lemma rayHeckeLExt_liftMulLeft_eq_prod_mul_at_one {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {χ : RayChar M₂} (hnt : χ.isNontrivial) :
    rayHeckeLExt (χ.liftMulLeft (M₁ := M₁)) 0 0 1 =
      liftEulerFactor M₁ χ 1 * rayHeckeLExt χ 0 0 1 := by
  have hM12 : 1 ≤ M₁ * M₂ := Nat.mul_pos (by omega) (by omega)
  have hnt12 := liftMulLeft_isNontrivial hM₁ hM₂ hnt
  have hc1 : ContinuousAt (rayHeckeLExt (χ.liftMulLeft (M₁ := M₁)) 0 0) 1 :=
    (differentiableAt_rayHeckeLExt_nontrivial hM12 _ 0 0 (Or.inl hnt12) (by norm_num)).continuousAt
  have hc2 : ContinuousAt (fun w : ℂ => liftEulerFactor M₁ χ w * rayHeckeLExt χ 0 0 w) 1 :=
    (((liftEulerFactor_differentiableOn M₁ χ 1 (by norm_num)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt).mul
    (differentiableAt_rayHeckeLExt_nontrivial hM₂ χ 0 0 (Or.inl hnt) (by norm_num)).continuousAt
  have hev : rayHeckeLExt (χ.liftMulLeft (M₁ := M₁)) 0 0 =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun w : ℂ => liftEulerFactor M₁ χ w * rayHeckeLExt χ 0 0 w) := by
    have hopen : {w : ℂ | (2 : ℝ) / 3 < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hw hw1
    exact rayHeckeLExt_liftMulLeft_eq_prod_mul hM₁ hM₂ χ hw hw1
  exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
    ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- Trivial character at modulus `M >= 1` has the exact same zeros as `M = 1` on `{Re(s) > 2/3} \ {1}`. -/
theorem rayHeckeLExt_trivial_eq_zero_iff_one {M : ℕ} (hM : 1 ≤ M) {s : ℂ}
    (hs : (2 : ℝ) / 3 < s.re) (hs1 : s ≠ 1) :
    rayHeckeLExt (RayChar.trivial M) 0 0 s = 0 ↔
      rayHeckeLExt (RayChar.trivial 1) 0 0 s = 0 := by
  have hval_eq : ∀ x : CubicInt,
      (RayChar.trivial M).val x = ((RayChar.trivial 1).liftMul (M₂ := M)).val x := by
    intro x
    simp [RayChar.trivial, RayChar.liftMul]
  have hnt_iff : (RayChar.trivial M).isNontrivial ↔ ((RayChar.trivial 1).liftMul (M₂ := M)).isNontrivial := by
    unfold RayChar.isNontrivial
    simp only [one_mul, hval_eq]
  have hth_eq : thetaOf (RayChar.trivial M) = thetaOf ((RayChar.trivial 1).liftMul (M₂ := M)) := by
    unfold thetaOf; rw [hval_eq]
  have hδ_eq : deltaOf (RayChar.trivial M) = deltaOf ((RayChar.trivial 1).liftMul (M₂ := M)) := by
    unfold deltaOf; rw [hval_eq]
  have hgr_eq : ∀ z : CubicInt,
      rayGrossenchar (RayChar.trivial M) 0 0 z =
        rayGrossenchar ((RayChar.trivial 1).liftMul (M₂ := M)) 0 0 z := by
    intro z; unfold rayGrossenchar grossencharReal; rw [hval_eq, hth_eq, hδ_eq]
  have hext_eq : rayHeckeLExt (RayChar.trivial M) 0 0 s =
      rayHeckeLExt ((RayChar.trivial 1).liftMul (M₂ := M)) 0 0 s := by
    unfold rayHeckeLExt rayHeckeLRemainder
    simp only [hnt_iff, one_mul, hgr_eq]
  rw [hext_eq, rayHeckeLExt_liftMul_eq_prod_mul le_rfl hM (RayChar.trivial 1) hs hs1,
    mul_eq_zero]
  have hne := liftEulerFactor_ne_zero M (RayChar.trivial 1) hs
  tauto

end

end HeathBrown2001
