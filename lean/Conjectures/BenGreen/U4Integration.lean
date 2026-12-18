import Mathlib
import Conjectures.BenGreen.U4Integration.Lampert

namespace U4Int

open scoped BigOperators Classical
open Finset

abbrev VSpace (p n : ℕ) := Fin n → ZMod p

private noncomputable local instance fintypeLinearMap {p : ℕ} [Fact p.Prime]
    {A B : Type*} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]
    [AddCommGroup B] [Module (ZMod p) B] [Fintype B] :
    Fintype (A →ₗ[ZMod p] B) := by
  have : Finite (A →ₗ[ZMod p] B) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Fintype.ofFinite (A →ₗ[ZMod p] B)

/-! ### Section 4: Dot Product & Step 1 Bias Bound -/

private def dotV {p n : ℕ} (a x : VSpace p n) : ZMod p :=
  ∑ i : Fin n, a i * x i

private lemma dotV_comm {p n : ℕ} (a x : VSpace p n) :
    dotV a x = dotV x a := by
  unfold dotV
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private lemma dotV_add_left {p n : ℕ} (a b x : VSpace p n) :
    dotV (a + b) x = dotV a x + dotV b x := by
  simp [dotV, add_mul, Finset.sum_add_distrib]

private lemma dotV_add_right {p n : ℕ} (a x y : VSpace p n) :
    dotV a (x + y) = dotV a x + dotV a y := by
  simp [dotV, mul_add, Finset.sum_add_distrib]

private lemma dotV_sub_left {p n : ℕ} (a b x : VSpace p n) :
    dotV (a - b) x = dotV a x - dotV b x := by
  simp [dotV, sub_mul, Finset.sum_sub_distrib]

private lemma dotV_sub_right {p n : ℕ} (a x y : VSpace p n) :
    dotV a (x - y) = dotV a x - dotV a y := by
  simp [dotV, mul_sub, Finset.sum_sub_distrib]

private lemma dotV_smul_left {p n : ℕ} (c : ZMod p) (a x : VSpace p n) :
    dotV (c • a) x = c * dotV a x := by
  simp [dotV, mul_assoc, Finset.mul_sum]

private lemma dotV_smul_right {p n : ℕ} (c : ZMod p) (a x : VSpace p n) :
    dotV a (c • x) = c * dotV a x := by
  rw [dotV_comm, dotV_smul_left, dotV_comm]

private def halfMidEquiv {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] :
    (G × G) ≃ (G × G) where
  toFun xy := (xy.1 + (2 : ZMod p)⁻¹ • xy.2, xy.1 - (2 : ZMod p)⁻¹ • xy.2)
  invFun ab := ((2 : ZMod p)⁻¹ • (ab.1 + ab.2), ab.1 - ab.2)
  left_inv := by
    intro ⟨x, u⟩
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
    ext
    · simp only
      calc (2 : ZMod p)⁻¹ • ((x + (2 : ZMod p)⁻¹ • u) + (x - (2 : ZMod p)⁻¹ • u))
          = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • x) := by congr 1; rw [two_smul]; abel
        _ = ((2 : ZMod p)⁻¹ * 2) • x := by rw [smul_smul]
        _ = x := by rw [inv_mul_cancel₀ h2, one_smul]
    · simp only
      calc (x + (2 : ZMod p)⁻¹ • u) - (x - (2 : ZMod p)⁻¹ • u)
          = (2 : ZMod p) • ((2 : ZMod p)⁻¹ • u) := by rw [two_smul]; abel
        _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) • u := by rw [smul_smul]
        _ = u := by rw [mul_inv_cancel₀ h2, one_smul]
  right_inv := by
    intro ⟨a, b⟩
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
    ext
    · simp only
      calc (2 : ZMod p)⁻¹ • (a + b) + (2 : ZMod p)⁻¹ • (a - b)
          = (2 : ZMod p)⁻¹ • ((a + b) + (a - b)) := (smul_add _ _ _).symm
        _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • a) := by congr 1; rw [two_smul]; abel
        _ = ((2 : ZMod p)⁻¹ * 2) • a := by rw [smul_smul]
        _ = a := by rw [inv_mul_cancel₀ h2, one_smul]
    · simp only
      calc (2 : ZMod p)⁻¹ • (a + b) - (2 : ZMod p)⁻¹ • (a - b)
          = (2 : ZMod p)⁻¹ • ((a + b) - (a - b)) := (smul_sub _ _ _).symm
        _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • b) := by congr 1; rw [two_smul]; abel
        _ = ((2 : ZMod p)⁻¹ * 2) • b := by rw [smul_smul]
        _ = b := by rw [inv_mul_cancel₀ h2, one_smul]

private def buildPhi {p n : ℕ} [Fact p.Prime]
    (T : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] VSpace p n)) :
    VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] ZMod p)) :=
  { toFun := fun u =>
      { toFun := fun v =>
          { toFun := fun w => dotV (T v w) u - dotV (T w v) u
            map_add' := fun w₁ w₂ => by simp [dotV_add_left]; ring
            map_smul' := fun c w => by simp [dotV_smul_left]; ring }
        map_add' := fun v₁ v₂ => LinearMap.ext (fun w => by simp [dotV_add_left]; ring)
        map_smul' := fun c v => LinearMap.ext (fun w => by simp [dotV_smul_left]; ring) }
    map_add' := fun u₁ u₂ => LinearMap.ext (fun v => LinearMap.ext (fun w => by
      simp [dotV_add_right]; ring))
    map_smul' := fun c u => LinearMap.ext (fun v => LinearMap.ext (fun w => by
      simp [dotV_smul_right]; ring)) }

private lemma step1_expand_J {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ)
    (f : VSpace p n → ℂ)
    (S : VSpace p n →ₗ[ZMod p] VSpace p n)
    (T : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] VSpace p n))
    (b : VSpace p n)
    (L : VSpace p n →ₗ[ZMod p] VSpace p n)
    (hM : ∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x) :
    (((∑ h : VSpace p n,
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n,
          f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
          eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖ ^ 2) /
      ((p : ℝ) ^ n) : ℝ) : ℂ) =
      ((Fintype.card (VSpace p n) : ℂ)⁻¹) * ∑ u : VSpace p n, eChar p (-dotV b u) *
        (((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
          ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n,
            (f (y₁ + (2 : ZMod p)⁻¹ • u) * star (f (y₁ - (2 : ZMod p)⁻¹ • u)) *
              eChar p (-(2 : ZMod p)⁻¹ * dotV (T y₁ u) y₁ -
                (2 : ZMod p)⁻¹ * dotV (S u) y₁ - dotV (L y₁) u)) *
            (star (f (y₂ + (2 : ZMod p)⁻¹ • u)) * f (y₂ - (2 : ZMod p)⁻¹ • u) *
              eChar p ((2 : ZMod p)⁻¹ * dotV (T y₂ u) y₂ -
                (2 : ZMod p)⁻¹ * dotV (S u) y₂ + dotV (L y₂) u)) *
            eChar p (-(2 : ZMod p)⁻¹ * buildPhi T u y₁ y₂)) := by
  have hcardV : Fintype.card (VSpace p n) = p ^ n := by simp [VSpace, ZMod.card]
  have hcardVc : (Fintype.card (VSpace p n) : ℂ) = (p : ℂ) ^ n := by exact_mod_cast hcardV
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hSsym : ∀ x y : VSpace p n, dotV (S x) y = dotV (S y) x := fun x y => by simpa using hM 0 x y
  have hTsym : ∀ h x y : VSpace p n, dotV (T h x) y = dotV (T h y) x := by
    intro h x y
    have hm := hM h x y
    have hs := hSsym x y
    simp only [LinearMap.add_apply, dotV_add_left] at hm
    linear_combination hm - hs
  let a : VSpace p n → ℂ := fun h => ((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n,
    f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
    eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))
  let g_u : VSpace p n → VSpace p n → ℂ := fun u y₁ =>
    f (y₁ + (2 : ZMod p)⁻¹ • u) * star (f (y₁ - (2 : ZMod p)⁻¹ • u)) *
      eChar p (-(2 : ZMod p)⁻¹ * dotV (T y₁ u) y₁ - (2 : ZMod p)⁻¹ * dotV (S u) y₁ - dotV (L y₁) u)
  let h_u : VSpace p n → VSpace p n → ℂ := fun u y₂ =>
    star (f (y₂ + (2 : ZMod p)⁻¹ • u)) * f (y₂ - (2 : ZMod p)⁻¹ • u) *
      eChar p ((2 : ZMod p)⁻¹ * dotV (T y₂ u) y₂ - (2 : ZMod p)⁻¹ * dotV (S u) y₂ + dotV (L y₂) u)
  -- Step 1: expand |a h|^2
  have h1 : (((∑ h : VSpace p n, ‖a h‖ ^ 2) / ((p : ℝ) ^ n) : ℝ) : ℂ) =
      ((p : ℂ) ^ n)⁻¹ ^ 3 * ∑ h : VSpace p n, ∑ x₁ : VSpace p n, ∑ x₂ : VSpace p n,
        f (x₁ + (2 : ZMod p)⁻¹ • h) * star (f (x₁ - (2 : ZMod p)⁻¹ • h)) *
        star (f (x₂ + (2 : ZMod p)⁻¹ • h)) * f (x₂ - (2 : ZMod p)⁻¹ • h) *
        eChar p (-(dotV ((S + T h) x₁) x₁ / 2 + dotV (b + L h) x₁) +
                 (dotV ((S + T h) x₂) x₂ / 2 + dotV (b + L h) x₂)) := by
    have hJ_c : (((∑ h : VSpace p n, ‖a h‖ ^ 2) / ((p : ℝ) ^ n) : ℝ) : ℂ) =
        ((p : ℂ) ^ n)⁻¹ * ∑ h : VSpace p n, a h * star (a h) := by
      rw [div_eq_inv_mul]
      push_cast
      congr 1
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [← Complex.ofReal_pow, ← mul_star_eq_norm_sq]
    rw [hJ_c]
    have ha_sq : ∀ h : VSpace p n, a h * star (a h) =
        ((p : ℂ) ^ n)⁻¹ ^ 2 * ∑ x₁ : VSpace p n, ∑ x₂ : VSpace p n,
          f (x₁ + (2 : ZMod p)⁻¹ • h) * star (f (x₁ - (2 : ZMod p)⁻¹ • h)) *
          star (f (x₂ + (2 : ZMod p)⁻¹ • h)) * f (x₂ - (2 : ZMod p)⁻¹ • h) *
          eChar p (-(dotV ((S + T h) x₁) x₁ / 2 + dotV (b + L h) x₁) +
                   (dotV ((S + T h) x₂) x₂ / 2 + dotV (b + L h) x₂)) := by
      intro h
      dsimp only [a]
      rw [star_mul', star_sum_C, star_inv₀, star_pow]
      have hsp : star (p : ℂ) = (p : ℂ) := by simp
      rw [hsp]
      trans ((p : ℂ) ^ n)⁻¹ ^ 2 *
          ((∑ x₁ : VSpace p n, f (x₁ + (2 : ZMod p)⁻¹ • h) * star (f (x₁ - (2 : ZMod p)⁻¹ • h)) *
              eChar p (-(dotV ((S + T h) x₁) x₁ / 2 + dotV (b + L h) x₁))) *
           (∑ x₂ : VSpace p n, star (f (x₂ + (2 : ZMod p)⁻¹ • h) *
              star (f (x₂ - (2 : ZMod p)⁻¹ • h)) *
              eChar p (-(dotV ((S + T h) x₂) x₂ / 2 + dotV (b + L h) x₂)))))
      · ring
      · congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x₂ _ => ?_)
        rw [star_mul', star_mul', star_star, star_eChar, neg_neg]
        calc _
            = f (x₁ + (2 : ZMod p)⁻¹ • h) * star (f (x₁ - (2 : ZMod p)⁻¹ • h)) *
              star (f (x₂ + (2 : ZMod p)⁻¹ • h)) * f (x₂ - (2 : ZMod p)⁻¹ • h) *
              (eChar p (-(dotV ((S + T h) x₁) x₁ / 2 + dotV (b + L h) x₁)) *
                eChar p (dotV ((S + T h) x₂) x₂ / 2 + dotV (b + L h) x₂)) := by ring
          _ = f (x₁ + (2 : ZMod p)⁻¹ • h) * star (f (x₁ - (2 : ZMod p)⁻¹ • h)) *
              star (f (x₂ + (2 : ZMod p)⁻¹ • h)) * f (x₂ - (2 : ZMod p)⁻¹ • h) *
              eChar p (-(dotV ((S + T h) x₁) x₁ / 2 + dotV (b + L h) x₁) +
                (dotV ((S + T h) x₂) x₂ / 2 + dotV (b + L h) x₂)) := by rw [← eChar_add]
    simp_rw [ha_sq, ← Finset.mul_sum]
    ring
  -- Step 2: reindex (x₁, x₂) ↦ (x + 2⁻¹•u, x - 2⁻¹•u)
  have h2step : ∀ h : VSpace p n,
      ∑ x₁ : VSpace p n, ∑ x₂ : VSpace p n,
        f (x₁ + (2 : ZMod p)⁻¹ • h) * star (f (x₁ - (2 : ZMod p)⁻¹ • h)) *
        star (f (x₂ + (2 : ZMod p)⁻¹ • h)) * f (x₂ - (2 : ZMod p)⁻¹ • h) *
        eChar p (-(dotV ((S + T h) x₁) x₁ / 2 + dotV (b + L h) x₁) +
                 (dotV ((S + T h) x₂) x₂ / 2 + dotV (b + L h) x₂)) =
      ∑ u : VSpace p n, ∑ x : VSpace p n,
        f ((x + (2 : ZMod p)⁻¹ • u) + (2 : ZMod p)⁻¹ • h) *
        star (f ((x + (2 : ZMod p)⁻¹ • u) - (2 : ZMod p)⁻¹ • h)) *
        star (f ((x - (2 : ZMod p)⁻¹ • u) + (2 : ZMod p)⁻¹ • h)) *
        f ((x - (2 : ZMod p)⁻¹ • u) - (2 : ZMod p)⁻¹ • h) *
        eChar p (-dotV (S u) x - dotV (T h u) x - dotV b u - dotV (L h) u) := by
    intro h
    conv_rhs => rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv (halfMidEquiv hp (G := VSpace p n)) _ _ (fun ⟨x, u⟩ => ?_)
    simp only [halfMidEquiv, Equiv.coe_fn_mk]
    congr 2
    have hsym := hM h x u
    have hq :
        dotV ((S + T h) (x + (2 : ZMod p)⁻¹ • u)) (x + (2 : ZMod p)⁻¹ • u) / 2 -
        dotV ((S + T h) (x - (2 : ZMod p)⁻¹ • u)) (x - (2 : ZMod p)⁻¹ • u) / 2 =
        dotV ((S + T h) u) x := by
      simp only [map_add, map_sub, map_smul, dotV_add_left, dotV_add_right,
        dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right, div_eq_mul_inv]
      rw [hsym]
      field_simp [h2]
      ring
    have hlin : dotV (b + L h) (x + (2 : ZMod p)⁻¹ • u) -
        dotV (b + L h) (x - (2 : ZMod p)⁻¹ • u) = dotV b u + dotV (L h) u := by
      simp only [dotV_add_left, dotV_add_right, dotV_sub_right, dotV_smul_right]
      field_simp [h2]
      ring
    have hST : dotV ((S + T h) u) x = dotV (S u) x + dotV (T h u) x := by
      simp [dotV_add_left]
    linear_combination hq + hlin + hST
  -- Step 3: reindex (x, h) ↦ (y₁, y₂)
  have h3step : ∀ u : VSpace p n,
      ∑ h : VSpace p n, ∑ x : VSpace p n,
        f ((x + (2 : ZMod p)⁻¹ • u) + (2 : ZMod p)⁻¹ • h) *
        star (f ((x + (2 : ZMod p)⁻¹ • u) - (2 : ZMod p)⁻¹ • h)) *
        star (f ((x - (2 : ZMod p)⁻¹ • u) + (2 : ZMod p)⁻¹ • h)) *
        f ((x - (2 : ZMod p)⁻¹ • u) - (2 : ZMod p)⁻¹ • h) *
        eChar p (-dotV (S u) x - dotV (T h u) x - dotV b u - dotV (L h) u) =
      eChar p (-dotV b u) * ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n,
        g_u u y₁ * h_u u y₂ * eChar p (-(2 : ZMod p)⁻¹ * buildPhi T u y₁ y₂) := by
    intro u
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    trans ∑ y12 : VSpace p n × VSpace p n,
        eChar p (-dotV b u) *
          (g_u u y12.1 * h_u u y12.2 * eChar p (-(2 : ZMod p)⁻¹ * buildPhi T u y12.1 y12.2))
    · refine Fintype.sum_equiv (halfMidEquiv hp (G := VSpace p n)) _ _ (fun ⟨x, h⟩ => ?_)
      simp only [halfMidEquiv, Equiv.coe_fn_mk, g_u, h_u]
      set y₁ : VSpace p n := x + (2 : ZMod p)⁻¹ • h
      set y₂ : VSpace p n := x - (2 : ZMod p)⁻¹ • h
      have ha1 : (x + (2 : ZMod p)⁻¹ • u) + (2 : ZMod p)⁻¹ • h = y₁ + (2 : ZMod p)⁻¹ • u := by
        dsimp [y₁]; abel
      have ha2 : (x + (2 : ZMod p)⁻¹ • u) - (2 : ZMod p)⁻¹ • h = y₂ + (2 : ZMod p)⁻¹ • u := by
        dsimp [y₂]; abel
      have ha3 : (x - (2 : ZMod p)⁻¹ • u) + (2 : ZMod p)⁻¹ • h = y₁ - (2 : ZMod p)⁻¹ • u := by
        dsimp [y₁]; abel
      have ha4 : (x - (2 : ZMod p)⁻¹ • u) - (2 : ZMod p)⁻¹ • h = y₂ - (2 : ZMod p)⁻¹ • u := by
        dsimp [y₂]; abel
      rw [ha1, ha2, ha3, ha4]
      have hphase :
          -dotV (S u) x - dotV (T h u) x - dotV b u - dotV (L h) u =
          -dotV b u +
            (-(2 : ZMod p)⁻¹ * dotV (T y₁ u) y₁ - (2 : ZMod p)⁻¹ * dotV (S u) y₁ - dotV (L y₁) u) +
            ((2 : ZMod p)⁻¹ * dotV (T y₂ u) y₂ - (2 : ZMod p)⁻¹ * dotV (S u) y₂ + dotV (L y₂) u) +
            (-(2 : ZMod p)⁻¹ * buildPhi T u y₁ y₂) := by
        have hx_eq : x = (2 : ZMod p)⁻¹ • (y₁ + y₂) := by
          dsimp [y₁, y₂]
          calc x = ((2 : ZMod p)⁻¹ * 2) • x := by rw [inv_mul_cancel₀ h2, one_smul]
            _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • x) := (smul_smul _ _ _).symm
            _ = (2 : ZMod p)⁻¹ • ((x + (2 : ZMod p)⁻¹ • h) + (x - (2 : ZMod p)⁻¹ • h)) := by
              congr 1; rw [two_smul]; abel
        have hh_eq : h = y₁ - y₂ := by
          dsimp [y₁, y₂]
          calc h = ((2 : ZMod p) * (2 : ZMod p)⁻¹) • h := by rw [mul_inv_cancel₀ h2, one_smul]
            _ = (2 : ZMod p) • ((2 : ZMod p)⁻¹ • h) := (smul_smul _ _ _).symm
            _ = (x + (2 : ZMod p)⁻¹ • h) - (x - (2 : ZMod p)⁻¹ • h) := by
              rw [two_smul]; abel
        have hPhi : buildPhi T u y₁ y₂ = dotV (T y₁ u) y₂ - dotV (T y₂ u) y₁ := by
          change dotV (T y₁ y₂) u - dotV (T y₂ y₁) u = dotV (T y₁ u) y₂ - dotV (T y₂ u) y₁
          rw [hTsym y₁ y₂ u, hTsym y₂ y₁ u]
        rw [hPhi]
        have hTsub : T h u = T y₁ u - T y₂ u := by
          rw [hh_eq, map_sub, LinearMap.sub_apply]
        have hLsub : L h = L y₁ - L y₂ := by
          rw [hh_eq, map_sub]
        rw [hTsub, hLsub, dotV_sub_left, dotV_sub_left, hx_eq]
        simp only [dotV_smul_right, dotV_add_right]
        ring
      rw [hphase, eChar_add, eChar_add, eChar_add]
      ring
    · rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y₁ _ => (Finset.mul_sum _ _ _).symm)
  change (((∑ h : VSpace p n, ‖a h‖ ^ 2) / ((p : ℝ) ^ n) : ℝ) : ℂ) = _
  rw [h1]
  simp_rw [h2step]
  rw [Finset.sum_comm]
  simp_rw [h3step]
  rw [hcardVc]
  calc ((p : ℂ) ^ n)⁻¹ ^ 3 * ∑ u : VSpace p n, eChar p (-dotV b u) *
          ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n,
            g_u u y₁ * h_u u y₂ * eChar p (-(2 : ZMod p)⁻¹ * buildPhi T u y₁ y₂)
      = ((p : ℂ) ^ n)⁻¹ * ∑ u : VSpace p n, ((p : ℂ) ^ n)⁻¹ ^ 2 *
          (eChar p (-dotV b u) * ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n,
            g_u u y₁ * h_u u y₂ * eChar p (-(2 : ZMod p)⁻¹ * buildPhi T u y₁ y₂)) := by
        rw [← Finset.mul_sum]; ring
    _ = ((p : ℂ) ^ n)⁻¹ * ∑ u : VSpace p n, eChar p (-dotV b u) *
          (((p : ℂ) ^ n)⁻¹ ^ 2 * ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n,
            g_u u y₁ * h_u u y₂ * eChar p (-(2 : ZMod p)⁻¹ * buildPhi T u y₁ y₂)) := by
        congr 1; refine Finset.sum_congr rfl (fun u _ => by ring)

private lemma step1_bias_bound {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ)
    (f : VSpace p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : VSpace p n →ₗ[ZMod p] VSpace p n)
    (T : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] VSpace p n))
    (b : VSpace p n)
    (L : VSpace p n →ₗ[ZMod p] VSpace p n)
    (hM : ∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x) :
    ((∑ h : VSpace p n,
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n,
          f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
          eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖ ^ 2) /
      ((p : ℝ) ^ n)) ^ 2 ≤
      ((Finset.univ.filter (fun uv : VSpace p n × VSpace p n =>
        ∀ w : VSpace p n, buildPhi T uv.1 uv.2 w = 0)).card : ℝ) /
        ((Fintype.card (VSpace p n) : ℝ) ^ 2) := by
  have hcardV : Fintype.card (VSpace p n) = p ^ n := by simp [VSpace, ZMod.card]
  have hcardVr : (Fintype.card (VSpace p n) : ℝ) = (p : ℝ) ^ n := by exact_mod_cast hcardV
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  set J : ℝ := (∑ h : VSpace p n,
      ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n,
        f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
        eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖ ^ 2) / ((p : ℝ) ^ n)
  have hJnonneg : 0 ≤ J := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hNpos.le
  let g_u : VSpace p n → VSpace p n → ℂ := fun u y₁ =>
    f (y₁ + (2 : ZMod p)⁻¹ • u) * star (f (y₁ - (2 : ZMod p)⁻¹ • u)) *
      eChar p (-(2 : ZMod p)⁻¹ * dotV (T y₁ u) y₁ - (2 : ZMod p)⁻¹ * dotV (S u) y₁ - dotV (L y₁) u)
  let h_u : VSpace p n → VSpace p n → ℂ := fun u y₂ =>
    star (f (y₂ + (2 : ZMod p)⁻¹ • u)) * f (y₂ - (2 : ZMod p)⁻¹ • u) *
      eChar p ((2 : ZMod p)⁻¹ * dotV (T y₂ u) y₂ - (2 : ZMod p)⁻¹ * dotV (S u) y₂ + dotV (L y₂) u)
  have hg_bdd : ∀ u y, ‖g_u u y‖ ≤ 1 := by
    intro u y
    simp only [g_u, norm_mul, norm_star, norm_eChar, mul_one]
    calc ‖f (y + (2 : ZMod p)⁻¹ • u)‖ * ‖f (y - (2 : ZMod p)⁻¹ • u)‖
        ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hh_bdd : ∀ u y, ‖h_u u y‖ ≤ 1 := by
    intro u y
    simp only [h_u, norm_mul, norm_star, norm_eChar, mul_one]
    calc ‖f (y + (2 : ZMod p)⁻¹ • u)‖ * ‖f (y - (2 : ZMod p)⁻¹ • u)‖
        ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hJ_eq := step1_expand_J hp n f S T b L hM
  have hB_ker : ∀ u : VSpace p n,
      Fintype.card (LinearMap.ker ((-(2 : ZMod p)⁻¹) • buildPhi T u)) =
        Fintype.card (LinearMap.ker (buildPhi T u)) := by
    intro u
    have hc : (-(2 : ZMod p)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2)
    have hker : LinearMap.ker ((-(2 : ZMod p)⁻¹) • buildPhi T u) =
        LinearMap.ker (buildPhi T u) := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.smul_apply]
      exact ⟨fun h => (smul_eq_zero.mp h).resolve_left hc, fun h => by rw [h, smul_zero]⟩
    rw [hker]
  have hJ_tri :
      J ≤ (Fintype.card (VSpace p n) : ℝ)⁻¹ * ∑ u : VSpace p n,
        ‖((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
          ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
            eChar p ((-(2 : ZMod p)⁻¹ • buildPhi T u) y₁ y₂)‖ := by
    have hnormJ : J = ‖((J : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hJnonneg]
    rw [hnormJ, hJ_eq, norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    calc ‖∑ u : VSpace p n, eChar p (-dotV b u) *
            (((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
              ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
                eChar p (-(2 : ZMod p)⁻¹ * buildPhi T u y₁ y₂))‖
        ≤ ∑ u : VSpace p n, ‖eChar p (-dotV b u) *
            (((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
              ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
                eChar p (-(2 : ZMod p)⁻¹ * buildPhi T u y₁ y₂))‖ := norm_sum_le _ _
      _ = ∑ u : VSpace p n, ‖((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
            ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
              eChar p ((-(2 : ZMod p)⁻¹ • buildPhi T u) y₁ y₂)‖ := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [norm_mul, norm_eChar, one_mul]
          rfl
  have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (VSpace p n))
    (fun u => ‖((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
      ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
        eChar p ((-(2 : ZMod p)⁻¹ • buildPhi T u) y₁ y₂)‖)
  have hJ2_le :
      J ^ 2 ≤ (Fintype.card (VSpace p n) : ℝ)⁻¹ * ∑ u : VSpace p n,
        (Fintype.card (LinearMap.ker (buildPhi T u)) : ℝ) / (Fintype.card (VSpace p n) : ℝ) := by
    calc J ^ 2
        ≤ ((Fintype.card (VSpace p n) : ℝ)⁻¹ * ∑ u : VSpace p n,
            ‖((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
              ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
                eChar p ((-(2 : ZMod p)⁻¹ • buildPhi T u) y₁ y₂)‖) ^ 2 :=
          pow_le_pow_left₀ hJnonneg hJ_tri 2
      _ = ((Fintype.card (VSpace p n) : ℝ)⁻¹) ^ 2 * (∑ u : VSpace p n,
            ‖((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
              ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
                eChar p ((-(2 : ZMod p)⁻¹ • buildPhi T u) y₁ y₂)‖) ^ 2 := mul_pow _ _ 2
      _ ≤ ((Fintype.card (VSpace p n) : ℝ)⁻¹) ^ 2 * ((Fintype.card (VSpace p n) : ℝ) *
            ∑ u : VSpace p n,
              ‖((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
                ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
                  eChar p ((-(2 : ZMod p)⁻¹ • buildPhi T u) y₁ y₂)‖ ^ 2) := by
          gcongr; simpa using hcs
      _ = (Fintype.card (VSpace p n) : ℝ)⁻¹ * ∑ u : VSpace p n,
            ‖((Fintype.card (VSpace p n) : ℂ)⁻¹) ^ 2 *
              ∑ y₁ : VSpace p n, ∑ y₂ : VSpace p n, g_u u y₁ * h_u u y₂ *
                eChar p ((-(2 : ZMod p)⁻¹ • buildPhi T u) y₁ y₂)‖ ^ 2 := by
          have hpos : (Fintype.card (VSpace p n) : ℝ) ≠ 0 := by rw [hcardVr]; exact hNpos.ne'
          field_simp [hpos]
      _ ≤ (Fintype.card (VSpace p n) : ℝ)⁻¹ * ∑ u : VSpace p n,
            (Fintype.card (LinearMap.ker (buildPhi T u)) : ℝ) / (Fintype.card (VSpace p n) : ℝ) := by
          gcongr with u _
          rw [← hB_ker u]
          exact bilinear_bias_bound (-(2 : ZMod p)⁻¹ • buildPhi T u) (g_u u) (h_u u)
            (hg_bdd u) (hh_bdd u)
  have hZ_eq : ∑ u : VSpace p n, Fintype.card (LinearMap.ker (buildPhi T u)) =
      (Finset.univ.filter (fun uv : VSpace p n × VSpace p n =>
        ∀ w : VSpace p n, buildPhi T uv.1 uv.2 w = 0)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun uv : VSpace p n × VSpace p n =>
        ∀ w : VSpace p n, buildPhi T uv.1 uv.2 w = 0))
      (t := (Finset.univ : Finset (VSpace p n))) (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Fintype.card_subtype]
    symm
    refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      rw [LinearMap.mem_ker]
      refine LinearMap.ext (fun w => ?_)
      rw [← huv.2]; exact huv.1 w
    · intro uv₁ huv₁ uv₂ huv₂ h2
      simp only [Finset.mem_filter] at huv₁ huv₂
      exact Prod.ext (huv₁.2.trans huv₂.2.symm) h2
    · intro v hv
      refine ⟨(u, v), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨fun w => ?_, trivial⟩
      have h0 : buildPhi T u v = 0 := hv
      rw [h0]; rfl
  have hrhs :
      (Fintype.card (VSpace p n) : ℝ)⁻¹ * ∑ u : VSpace p n,
        (Fintype.card (LinearMap.ker (buildPhi T u)) : ℝ) / (Fintype.card (VSpace p n) : ℝ) =
      ((Finset.univ.filter (fun uv : VSpace p n × VSpace p n =>
        ∀ w : VSpace p n, buildPhi T uv.1 uv.2 w = 0)).card : ℝ) /
        ((Fintype.card (VSpace p n) : ℝ) ^ 2) := by
    rw [← Finset.sum_div, ← hZ_eq]
    push_cast
    ring
  rw [hrhs] at hJ2_le
  exact hJ2_le

/-! ### Section 5: Fourier Analysis on Subspaces & Two-Function Skew Estimate -/

private noncomputable def hatF {p : ℕ} [Fact p.Prime]
    {X : Type*} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    (A : X → ℂ) (ξ : X →ₗ[ZMod p] ZMod p) : ℂ :=
  ((Fintype.card X : ℂ)⁻¹) * ∑ x : X, A x * eChar p (-ξ x)

private lemma sum_eChar_dual_eq {p : ℕ} [Fact p.Prime]
    {X : Type*} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    (d : X) :
    ∑ ξ : (X →ₗ[ZMod p] ZMod p), eChar p (ξ d) =
      if d = 0 then (Fintype.card X : ℂ) else 0 := by
  have : FiniteDimensional (ZMod p) X := finiteDimensional_of_fintype p X
  let ev : (X →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] ZMod p := Module.Dual.eval (ZMod p) X d
  have hcard : Fintype.card (X →ₗ[ZMod p] ZMod p) = Fintype.card X := by
    rw [card_eq_pow_finrank_zmod p (X →ₗ[ZMod p] ZMod p), card_eq_pow_finrank_zmod p X,
      Subspace.dual_finrank_eq]
  have hsum := sum_eChar_linear_eq ev
  change ∑ ξ : (X →ₗ[ZMod p] ZMod p), eChar p (ξ d) =
    if ev = 0 then (Fintype.card (X →ₗ[ZMod p] ZMod p) : ℂ) else 0 at hsum
  rw [hsum, hcard]
  have hev0 : ev = 0 ↔ d = 0 := by
    constructor
    · intro h
      have hker : d ∈ LinearMap.ker (Module.Dual.eval (ZMod p) X) := h
      rw [Module.eval_ker] at hker
      exact (Submodule.mem_bot (ZMod p)).mp hker
    · intro h
      dsimp only [ev]
      rw [h]; ext ξ; simp
  by_cases hd : d = 0
  · rw [ite_true_of hd, ite_true_of (hev0.mpr hd)]
  · rw [ite_false_of hd, ite_false_of (fun h => hd (hev0.mp h))]

private lemma parseval_subspace {p : ℕ} [Fact p.Prime]
    {X : Type*} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    (A : X → ℂ) :
    ∑ ξ : (X →ₗ[ZMod p] ZMod p), ‖hatF A ξ‖ ^ 2 =
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖A x‖ ^ 2 := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  suffices hC :
      ((∑ ξ : (X →ₗ[ZMod p] ZMod p), ‖hatF A ξ‖ ^ 2 : ℝ) : ℂ) =
        (((Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖A x‖ ^ 2 : ℝ) : ℂ) by
    exact_mod_cast hC
  push_cast
  have hterm : ∀ ξ : (X →ₗ[ZMod p] ZMod p),
      (‖hatF A ξ‖ : ℂ) ^ 2 =
        ((Fintype.card X : ℂ)⁻¹) ^ 2 * ∑ x₁ : X, ∑ x₂ : X,
          A x₁ * star (A x₂) * eChar p (ξ (x₂ - x₁)) := by
    intro ξ
    rw [← Complex.ofReal_pow, ← mul_star_eq_norm_sq]
    dsimp only [hatF]
    rw [star_mul', star_sum_C, star_inv₀]
    have hsn : star (Fintype.card X : ℂ) = (Fintype.card X : ℂ) := by simp
    rw [hsn]
    trans ((Fintype.card X : ℂ)⁻¹) ^ 2 *
        ((∑ x₁ : X, A x₁ * eChar p (-ξ x₁)) * (∑ x₂ : X, star (A x₂ * eChar p (-ξ x₂))))
    · ring
    · congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      rw [star_mul', star_eChar, neg_neg, map_sub, eChar_sub, star_eChar]
      ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ x₁ : X, ∑ ξ : (X →ₗ[ZMod p] ZMod p), ∑ x₂ : X,
        A x₁ * star (A x₂) * eChar p (ξ (x₂ - x₁)) =
      ∑ x₁ : X, ∑ x₂ : X, A x₁ * star (A x₂) *
        (if x₂ - x₁ = 0 then (Fintype.card X : ℂ) else 0) := by
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.mul_sum, sum_eChar_dual_eq]
  rw [hswap]
  have hdiag :
      ∑ x₁ : X, ∑ x₂ : X, A x₁ * star (A x₂) *
        (if x₂ - x₁ = 0 then (Fintype.card X : ℂ) else 0) =
      (Fintype.card X : ℂ) * ∑ x : X, (‖A x‖ : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    have hinner :
        ∑ x₂ : X, A x₁ * star (A x₂) * (if x₂ - x₁ = 0 then (Fintype.card X : ℂ) else 0) =
          A x₁ * star (A x₁) * (Fintype.card X : ℂ) := by
      rw [Finset.sum_eq_single x₁]
      · simp
      · intro x₂ _ hne
        have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne
        rw [ite_false_of hsub, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x₁) h
    rw [hinner, mul_star_eq_norm_sq, Complex.ofReal_pow, mul_comm]
  rw [hdiag]
  have hXc : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast hXpos.ne'
  field_simp [hXc]

private lemma hatF_conv {p : ℕ} [Fact p.Prime]
    {X : Type*} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    (A B : X → ℂ) (ξ : X →ₗ[ZMod p] ZMod p) :
    hatF (fun w : X => ((Fintype.card X : ℂ)⁻¹) * ∑ y : X, A y * star (B (y - w))) ξ =
      hatF A ξ * star (hatF B ξ) := by
  dsimp only [hatF]
  rw [star_mul', star_sum_C, star_inv₀]
  have hsn : star (Fintype.card X : ℂ) = (Fintype.card X : ℂ) := by simp
  rw [hsn]
  have h1 :
      ∑ w : X, (((Fintype.card X : ℂ)⁻¹) * ∑ y : X, A y * star (B (y - w))) * eChar p (-ξ w) =
        ((Fintype.card X : ℂ)⁻¹) * ∑ y : X, ∑ w : X,
          A y * star (B (y - w)) * eChar p (-ξ w) := by
    calc ∑ w : X, (((Fintype.card X : ℂ)⁻¹) * ∑ y : X, A y * star (B (y - w))) * eChar p (-ξ w)
        = ∑ w : X, ((Fintype.card X : ℂ)⁻¹) *
            ((∑ y : X, A y * star (B (y - w))) * eChar p (-ξ w)) :=
          Finset.sum_congr rfl (fun w _ => mul_assoc _ _ _)
      _ = ((Fintype.card X : ℂ)⁻¹) *
            ∑ w : X, (∑ y : X, A y * star (B (y - w))) * eChar p (-ξ w) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((Fintype.card X : ℂ)⁻¹) *
            ∑ w : X, ∑ y : X, A y * star (B (y - w)) * eChar p (-ξ w) :=
          congrArg (((Fintype.card X : ℂ)⁻¹) * ·)
            (Finset.sum_congr rfl (fun w _ => Finset.sum_mul (Finset.univ : Finset X)
              (fun y => A y * star (B (y - w))) (eChar p (-ξ w))))
      _ = ((Fintype.card X : ℂ)⁻¹) *
            ∑ y : X, ∑ w : X, A y * star (B (y - w)) * eChar p (-ξ w) :=
          congrArg (((Fintype.card X : ℂ)⁻¹) * ·) Finset.sum_comm
  rw [h1]
  have h2 : ∀ y : X,
      ∑ w : X, A y * star (B (y - w)) * eChar p (-ξ w) =
        (A y * eChar p (-ξ y)) * ∑ y' : X, star (B y') * eChar p (ξ y') := by
    intro y
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun w => ?_)
    simp only [Equiv.subLeft_apply]
    have hph : -ξ w = -ξ y + ξ (y - w) := by rw [map_sub]; ring
    rw [hph, eChar_add]
    ring
  simp_rw [h2, ← Finset.sum_mul]
  have h3 : ∑ y' : X, star (B y') * eChar p (ξ y') =
      ∑ y' : X, star (B y' * eChar p (-ξ y')) := by
    refine Finset.sum_congr rfl (fun y' _ => ?_)
    rw [star_mul', star_eChar, neg_neg]
  rw [h3]
  ring

private lemma two_function_bias_part {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {X : Type*} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    (H₁ H₂ : X → ℂ) (hH₁ : ∀ x, ‖H₁ x‖ ≤ 1) (hH₂ : ∀ x, ‖H₂ x‖ ≤ 1)
    (Ω : X →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p))
    (hΩskew : ∀ x y : X, Ω x y = -Ω y x) :
    (Fintype.card (LinearMap.range Ω) : ℝ) *
      ((Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
          H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
            eChar p (-Ω w z)‖ ^ 2) ^ 2 ≤ 1 := by
  have : FiniteDimensional (ZMod p) X := finiteDimensional_of_fintype p X
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hXpos_nat : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨0⟩
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hXpos_nat
  have hΩdiag : ∀ x : X, Ω x x = 0 := by
    intro x
    have h := hΩskew x x
    have h2x : (2 : ZMod p) * Ω x x = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2x).resolve_left h2
  set K : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
    ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
      H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
        eChar p (-Ω w z)‖ ^ 2
  have hKnonneg : 0 ≤ K :=
    mul_nonneg (inv_nonneg.mpr hXpos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  let Ψ : X → X → ℂ := fun x a => H₁ (x + a) * H₂ (x - a)
  have hΨ_bdd : ∀ x a, ‖Ψ x a‖ ≤ 1 := by
    intro x a
    simp only [Ψ, norm_mul]
    calc ‖H₁ (x + a)‖ * ‖H₂ (x - a)‖ ≤ 1 * 1 :=
          mul_le_mul (hH₁ _) (hH₂ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let triEquiv : (X × (X × X)) ≃ (X × (X × X)) :=
    { toFun := fun xab =>
        (xab.2.1 + xab.2.2,
          (xab.1 + (2 : ZMod p)⁻¹ • (xab.2.1 - xab.2.2),
           xab.1 - (2 : ZMod p)⁻¹ • (xab.2.1 - xab.2.2)))
      invFun := fun wz12 =>
        ((2 : ZMod p)⁻¹ • (wz12.2.1 + wz12.2.2),
          ((2 : ZMod p)⁻¹ • (wz12.1 + (wz12.2.1 - wz12.2.2)),
           (2 : ZMod p)⁻¹ • (wz12.1 - (wz12.2.1 - wz12.2.2))))
      left_inv := by
        intro ⟨x, a, b⟩
        have hsm : ∀ v : X, (2 : ZMod p)⁻¹ • ((2 : ZMod p) • v) = v := fun v => by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        have hsm2 : ∀ v : X, (2 : ZMod p) • ((2 : ZMod p)⁻¹ • v) = v := fun v => by
          rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
        have hdiff : (x + (2 : ZMod p)⁻¹ • (a - b)) - (x - (2 : ZMod p)⁻¹ • (a - b)) = a - b := by
          calc _ = (2 : ZMod p) • ((2 : ZMod p)⁻¹ • (a - b)) := by rw [two_smul]; abel
            _ = a - b := hsm2 (a - b)
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · calc (2 : ZMod p)⁻¹ • ((x + (2 : ZMod p)⁻¹ • (a - b)) + (x - (2 : ZMod p)⁻¹ • (a - b)))
              = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • x) := by congr 1; rw [two_smul]; abel
            _ = x := hsm x
        · dsimp only; rw [hdiff]
          calc (2 : ZMod p)⁻¹ • ((a + b) + (a - b))
              = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • a) := by congr 1; rw [two_smul]; abel
            _ = a := hsm a
        · dsimp only; rw [hdiff]
          calc (2 : ZMod p)⁻¹ • ((a + b) - (a - b))
              = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • b) := by congr 1; rw [two_smul]; abel
            _ = b := hsm b
      right_inv := by
        intro ⟨w, z₁, z₂⟩
        have hsm : ∀ v : X, (2 : ZMod p)⁻¹ • ((2 : ZMod p) • v) = v := fun v => by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        have hdiff : (2 : ZMod p)⁻¹ • (w + (z₁ - z₂)) - (2 : ZMod p)⁻¹ • (w - (z₁ - z₂)) =
            z₁ - z₂ := by
          calc _ = (2 : ZMod p)⁻¹ • ((w + (z₁ - z₂)) - (w - (z₁ - z₂))) := (smul_sub _ _ _).symm
            _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • (z₁ - z₂)) := by congr 1; rw [two_smul]; abel
            _ = z₁ - z₂ := hsm (z₁ - z₂)
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · calc (2 : ZMod p)⁻¹ • (w + (z₁ - z₂)) + (2 : ZMod p)⁻¹ • (w - (z₁ - z₂))
              = (2 : ZMod p)⁻¹ • ((w + (z₁ - z₂)) + (w - (z₁ - z₂))) := (smul_add _ _ _).symm
            _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • w) := by congr 1; rw [two_smul]; abel
            _ = w := hsm w
        · dsimp only; rw [hdiff]
          calc (2 : ZMod p)⁻¹ • (z₁ + z₂) + (2 : ZMod p)⁻¹ • (z₁ - z₂)
              = (2 : ZMod p)⁻¹ • ((z₁ + z₂) + (z₁ - z₂)) := (smul_add _ _ _).symm
            _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • z₁) := by congr 1; rw [two_smul]; abel
            _ = z₁ := hsm z₁
        · dsimp only; rw [hdiff]
          calc (2 : ZMod p)⁻¹ • (z₁ + z₂) - (2 : ZMod p)⁻¹ • (z₁ - z₂)
              = (2 : ZMod p)⁻¹ • ((z₁ + z₂) - (z₁ - z₂)) := (smul_sub _ _ _).symm
            _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • z₂) := by congr 1; rw [two_smul]; abel
            _ = z₂ := hsm z₂ }
  have hK_eq : ((K : ℝ) : ℂ) =
      ((Fintype.card X : ℂ)⁻¹) * ∑ x : X,
        (((Fintype.card X : ℂ)⁻¹) ^ 2 *
          ∑ a : X, ∑ b : X, Ψ x a * star (Ψ x b) * eChar p (((2 : ZMod p) • Ω) a b)) := by
    have h1 : ((K : ℝ) : ℂ) =
        ((Fintype.card X : ℂ)⁻¹) ^ 3 * ∑ w : X, ∑ z₁ : X, ∑ z₂ : X,
          H₁ (z₁ + (2 : ZMod p)⁻¹ • w) * star (H₂ (z₁ - (2 : ZMod p)⁻¹ • w)) *
          star (H₁ (z₂ + (2 : ZMod p)⁻¹ • w)) * H₂ (z₂ - (2 : ZMod p)⁻¹ • w) *
          eChar p (-Ω w (z₁ - z₂)) := by
      dsimp only [K]
      push_cast
      have hterm : ∀ w : X,
          (‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
            H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
              eChar p (-Ω w z)‖ : ℂ) ^ 2 =
          ((Fintype.card X : ℂ)⁻¹) ^ 2 * ∑ z₁ : X, ∑ z₂ : X,
            H₁ (z₁ + (2 : ZMod p)⁻¹ • w) * star (H₂ (z₁ - (2 : ZMod p)⁻¹ • w)) *
            star (H₁ (z₂ + (2 : ZMod p)⁻¹ • w)) * H₂ (z₂ - (2 : ZMod p)⁻¹ • w) *
            eChar p (-Ω w (z₁ - z₂)) := by
        intro w
        rw [← Complex.ofReal_pow, ← mul_star_eq_norm_sq, star_mul', star_sum_C, star_inv₀]
        have hsn : star (Fintype.card X : ℂ) = (Fintype.card X : ℂ) := by simp
        rw [hsn]
        trans ((Fintype.card X : ℂ)⁻¹) ^ 2 *
            ((∑ z₁ : X, H₁ (z₁ + (2 : ZMod p)⁻¹ • w) * star (H₂ (z₁ - (2 : ZMod p)⁻¹ • w)) *
                eChar p (-Ω w z₁)) *
             (∑ z₂ : X, star (H₁ (z₂ + (2 : ZMod p)⁻¹ • w) * star (H₂ (z₂ - (2 : ZMod p)⁻¹ • w)) *
                eChar p (-Ω w z₂))))
        · ring
        · congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun z₁ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z₂ _ => ?_)
          rw [star_mul', star_mul', star_star, star_eChar, neg_neg]
          have hph : -Ω w z₁ + Ω w z₂ = -Ω w (z₁ - z₂) := by rw [map_sub]; ring
          calc _
              = H₁ (z₁ + (2 : ZMod p)⁻¹ • w) * star (H₂ (z₁ - (2 : ZMod p)⁻¹ • w)) *
                star (H₁ (z₂ + (2 : ZMod p)⁻¹ • w)) * H₂ (z₂ - (2 : ZMod p)⁻¹ • w) *
                (eChar p (-Ω w z₁) * eChar p (Ω w z₂)) := by ring
            _ = H₁ (z₁ + (2 : ZMod p)⁻¹ • w) * star (H₂ (z₁ - (2 : ZMod p)⁻¹ • w)) *
                star (H₁ (z₂ + (2 : ZMod p)⁻¹ • w)) * H₂ (z₂ - (2 : ZMod p)⁻¹ • w) *
                eChar p (-Ω w (z₁ - z₂)) := by rw [← eChar_add, hph]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [h1]
    have hreidx :
        ∑ w : X, ∑ z₁ : X, ∑ z₂ : X,
          H₁ (z₁ + (2 : ZMod p)⁻¹ • w) * star (H₂ (z₁ - (2 : ZMod p)⁻¹ • w)) *
          star (H₁ (z₂ + (2 : ZMod p)⁻¹ • w)) * H₂ (z₂ - (2 : ZMod p)⁻¹ • w) *
          eChar p (-Ω w (z₁ - z₂)) =
        ∑ x : X, ∑ a : X, ∑ b : X,
          Ψ x a * star (Ψ x b) * eChar p (((2 : ZMod p) • Ω) a b) := by
      simp_rw [← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_equiv triEquiv _ _ (fun ⟨x, a, b⟩ => ?_)
      simp only [triEquiv, Equiv.coe_fn_mk, Ψ, star_mul', LinearMap.smul_apply, smul_eq_mul]
      have hsm : ∀ v : X, (2 : ZMod p) • ((2 : ZMod p)⁻¹ • v) = v := fun v => by
        rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
      have hadd_ab : (2 : ZMod p)⁻¹ • (a - b) + (2 : ZMod p)⁻¹ • (a + b) = a := by
        rw [← smul_add]
        calc (2 : ZMod p)⁻¹ • ((a - b) + (a + b))
            = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • a) := by congr 1; rw [two_smul]; abel
          _ = ((2 : ZMod p)⁻¹ * 2) • a := smul_smul _ _ _
          _ = a := by rw [inv_mul_cancel₀ h2, one_smul]
      have he1 : (x + (2 : ZMod p)⁻¹ • (a - b)) + (2 : ZMod p)⁻¹ • (a + b) = x + a := by
        rw [add_assoc, hadd_ab]
      have he2 : (x + (2 : ZMod p)⁻¹ • (a - b)) - (2 : ZMod p)⁻¹ • (a + b) = x - b := by
        have : (2 : ZMod p)⁻¹ • (a - b) - (2 : ZMod p)⁻¹ • (a + b) = -b := by
          rw [← smul_sub]
          calc (2 : ZMod p)⁻¹ • ((a - b) - (a + b))
              = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • (-b)) := by congr 1; rw [two_smul]; abel
            _ = ((2 : ZMod p)⁻¹ * 2) • (-b) := smul_smul _ _ _
            _ = -b := by rw [inv_mul_cancel₀ h2, one_smul]
        calc (x + (2 : ZMod p)⁻¹ • (a - b)) - (2 : ZMod p)⁻¹ • (a + b)
            = x + ((2 : ZMod p)⁻¹ • (a - b) - (2 : ZMod p)⁻¹ • (a + b)) := add_sub_assoc _ _ _
          _ = x + -b := by rw [this]
          _ = x - b := (sub_eq_add_neg x b).symm
      have he3 : (x - (2 : ZMod p)⁻¹ • (a - b)) + (2 : ZMod p)⁻¹ • (a + b) = x + b := by
        have hb : (2 : ZMod p)⁻¹ • (a + b) - (2 : ZMod p)⁻¹ • (a - b) = b := by
          rw [← smul_sub]
          calc (2 : ZMod p)⁻¹ • ((a + b) - (a - b))
              = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • b) := by congr 1; rw [two_smul]; abel
            _ = ((2 : ZMod p)⁻¹ * 2) • b := smul_smul _ _ _
            _ = b := by rw [inv_mul_cancel₀ h2, one_smul]
        calc (x - (2 : ZMod p)⁻¹ • (a - b)) + (2 : ZMod p)⁻¹ • (a + b)
            = x + ((2 : ZMod p)⁻¹ • (a + b) - (2 : ZMod p)⁻¹ • (a - b)) := by abel
          _ = x + b := by rw [hb]
      have he4 : (x - (2 : ZMod p)⁻¹ • (a - b)) - (2 : ZMod p)⁻¹ • (a + b) = x - a := by
        rw [sub_sub, hadd_ab]
      have he5 : (x + (2 : ZMod p)⁻¹ • (a - b)) - (x - (2 : ZMod p)⁻¹ • (a - b)) = a - b := by
        calc _ = (2 : ZMod p) • ((2 : ZMod p)⁻¹ • (a - b)) := by rw [two_smul]; abel
          _ = a - b := hsm (a - b)
      have hph : -Ω (a + b) (a - b) = 2 * Ω a b := by
        simp only [map_add, map_sub, LinearMap.add_apply, hΩdiag a, hΩdiag b, hΩskew b a]
        ring
      rw [he1, he2, he3, he4, he5, hph]
      ring
    rw [hreidx]
    simp_rw [← Finset.mul_sum]
    ring
  have hK_tri :
      K ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
        ‖((Fintype.card X : ℂ)⁻¹) ^ 2 *
          ∑ a : X, ∑ b : X, Ψ x a * star (Ψ x b) * eChar p (((2 : ZMod p) • Ω) a b)‖ := by
    have hnorm : K = ‖((K : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hKnonneg]
    rw [hnorm, hK_eq, norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    exact norm_sum_le _ _
  have hker2 : Fintype.card (LinearMap.ker ((2 : ZMod p) • Ω)) =
      Fintype.card (LinearMap.ker Ω) := by
    have hker : LinearMap.ker ((2 : ZMod p) • Ω) = LinearMap.ker Ω := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.smul_apply]
      exact ⟨fun h => (smul_eq_zero.mp h).resolve_left h2, fun h => by rw [h, smul_zero]⟩
    rw [hker]
  have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset X)
    (fun x => ‖((Fintype.card X : ℂ)⁻¹) ^ 2 *
      ∑ a : X, ∑ b : X, Ψ x a * star (Ψ x b) * eChar p (((2 : ZMod p) • Ω) a b)‖)
  have hK2_ker : K ^ 2 ≤ (Fintype.card (LinearMap.ker Ω) : ℝ) / (Fintype.card X : ℝ) := by
    calc K ^ 2
        ≤ ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
            ‖((Fintype.card X : ℂ)⁻¹) ^ 2 *
              ∑ a : X, ∑ b : X, Ψ x a * star (Ψ x b) * eChar p (((2 : ZMod p) • Ω) a b)‖) ^ 2 :=
          pow_le_pow_left₀ hKnonneg hK_tri 2
      _ = ((Fintype.card X : ℝ)⁻¹) ^ 2 * (∑ x : X,
            ‖((Fintype.card X : ℂ)⁻¹) ^ 2 *
              ∑ a : X, ∑ b : X, Ψ x a * star (Ψ x b) * eChar p (((2 : ZMod p) • Ω) a b)‖) ^ 2 :=
          mul_pow _ _ 2
      _ ≤ ((Fintype.card X : ℝ)⁻¹) ^ 2 * ((Fintype.card X : ℝ) * ∑ x : X,
            ‖((Fintype.card X : ℂ)⁻¹) ^ 2 *
              ∑ a : X, ∑ b : X, Ψ x a * star (Ψ x b) * eChar p (((2 : ZMod p) • Ω) a b)‖ ^ 2) := by
          gcongr; simpa using hcs
      _ = (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
            ‖((Fintype.card X : ℂ)⁻¹) ^ 2 *
              ∑ a : X, ∑ b : X, Ψ x a * star (Ψ x b) * eChar p (((2 : ZMod p) • Ω) a b)‖ ^ 2 := by
          field_simp [hXpos.ne']
      _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x : X,
            (Fintype.card (LinearMap.ker Ω) : ℝ) / (Fintype.card X : ℝ) := by
          gcongr with x _
          rw [← hker2]
          exact bilinear_bias_bound ((2 : ZMod p) • Ω) (Ψ x) (fun b => star (Ψ x b))
            (hΨ_bdd x) (fun b => by rw [norm_star]; exact hΨ_bdd x b)
      _ = (Fintype.card (LinearMap.ker Ω) : ℝ) / (Fintype.card X : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hXpos.ne']
  have hcard_mul : Fintype.card (LinearMap.ker Ω) * Fintype.card (LinearMap.range Ω) =
      Fintype.card X := by
    rw [card_eq_pow_finrank_zmod p (LinearMap.range Ω)]
    exact card_ker_mul_pow_rkB Ω
  have hcard_mul_r : (Fintype.card (LinearMap.ker Ω) : ℝ) *
      (Fintype.card (LinearMap.range Ω) : ℝ) = (Fintype.card X : ℝ) := by
    exact_mod_cast hcard_mul
  calc (Fintype.card (LinearMap.range Ω) : ℝ) * K ^ 2
      ≤ (Fintype.card (LinearMap.range Ω) : ℝ) *
          ((Fintype.card (LinearMap.ker Ω) : ℝ) / (Fintype.card X : ℝ)) := by gcongr
    _ = ((Fintype.card (LinearMap.ker Ω) : ℝ) * (Fintype.card (LinearMap.range Ω) : ℝ)) /
          (Fintype.card X : ℝ) := by ring
    _ = (Fintype.card X : ℝ) / (Fintype.card X : ℝ) := by rw [hcard_mul_r]
    _ = 1 := div_self hXpos.ne'

private lemma two_function_fourier_part {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {X : Type*} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    (H₁ H₂ : X → ℂ) (hH₂ : ∀ x, ‖H₂ x‖ ≤ 1)
    (Ω : X →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p))
    (hΩskew : ∀ x y : X, Ω x y = -Ω y x) :
    ∃ ξ₀ : X →ₗ[ZMod p] ZMod p,
      (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
          H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
            eChar p (-Ω w z)‖ ^ 2 ≤
      (Fintype.card (LinearMap.range Ω) : ℝ) * ‖hatF H₁ ξ₀‖ ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hXpos_nat : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨0⟩
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hXpos_nat
  have hΩdiag : ∀ x : X, Ω x x = 0 := by
    intro x
    have h := hΩskew x x
    have h2x : (2 : ZMod p) * Ω x x = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2x).resolve_left h2
  obtain ⟨ξ₀, _, hξ₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (X →ₗ[ZMod p] ZMod p))
    (fun ξ => ‖hatF H₁ ξ‖ ^ 2) ⟨0, Finset.mem_univ 0⟩
  have hξ₀ : ∀ ξ : X →ₗ[ZMod p] ZMod p, ‖hatF H₁ ξ‖ ^ 2 ≤ ‖hatF H₁ ξ₀‖ ^ 2 :=
    fun ξ => hξ₀max ξ (Finset.mem_univ ξ)
  refine ⟨ξ₀, ?_⟩
  have hinner_eq : ∀ w : X,
      ((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
        H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
          eChar p (-Ω w z) =
      ((Fintype.card X : ℂ)⁻¹) * ∑ y : X,
        (H₁ y * eChar p (-Ω w y)) * star (H₂ (y - w)) := by
    intro w
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight ((2 : ZMod p)⁻¹ • w)) _ _ (fun z => ?_)
    change H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) * eChar p (-Ω w z) =
      H₁ (z + (2 : ZMod p)⁻¹ • w) * eChar p (-Ω w (z + (2 : ZMod p)⁻¹ • w)) *
        star (H₂ ((z + (2 : ZMod p)⁻¹ • w) - w))
    have harg : (z + (2 : ZMod p)⁻¹ • w) - w = z - (2 : ZMod p)⁻¹ • w := by
      have hw : (2 : ZMod p)⁻¹ • w + (2 : ZMod p)⁻¹ • w = w := by
        rw [← add_smul]
        have : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by field_simp [h2]; ring
        rw [this, one_smul]
      calc (z + (2 : ZMod p)⁻¹ • w) - w
          = (z + (2 : ZMod p)⁻¹ • w) - ((2 : ZMod p)⁻¹ • w + (2 : ZMod p)⁻¹ • w) := by rw [hw]
        _ = z - (2 : ZMod p)⁻¹ • w := by abel
    have hOm : Ω w (z + (2 : ZMod p)⁻¹ • w) = Ω w z := by
      rw [map_add, map_smul, hΩdiag w, smul_zero, add_zero]
    rw [harg, hOm]
    ring
  set R : Finset (X →ₗ[ZMod p] ZMod p) := Finset.univ.image Ω
  have hRcard : R.card = Fintype.card (LinearMap.range Ω) := by
    rw [Fintype.card_subtype]
    congr 1
    ext φ
    simp [R, LinearMap.mem_range]
  have hK_sum :
      (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
          H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
            eChar p (-Ω w z)‖ ^ 2 ≤
      ∑ γ ∈ R, (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ y : X,
          (H₁ y * eChar p (-γ y)) * star (H₂ (y - w))‖ ^ 2 := by
    simp_rw [hinner_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => ?_)) (inv_nonneg.mpr hXpos.le)
    exact Finset.single_le_sum
      (f := fun γ : X →ₗ[ZMod p] ZMod p =>
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ y : X, (H₁ y * eChar p (-γ y)) * star (H₂ (y - w))‖ ^ 2)
      (fun _ _ => sq_nonneg _)
      (Finset.mem_image_of_mem Ω (Finset.mem_univ w))
  have hgamma_le : ∀ γ : X →ₗ[ZMod p] ZMod p,
      (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ y : X,
          (H₁ y * eChar p (-γ y)) * star (H₂ (y - w))‖ ^ 2 ≤
      ‖hatF H₁ ξ₀‖ ^ 2 := by
    intro γ
    let Gγ : X → ℂ := fun y => H₁ y * eChar p (-γ y)
    rw [← parseval_subspace (p := p)
      (fun w : X => ((Fintype.card X : ℂ)⁻¹) * ∑ y : X, Gγ y * star (H₂ (y - w)))]
    have hhat : ∀ ξ : X →ₗ[ZMod p] ZMod p,
        ‖hatF (fun w : X => ((Fintype.card X : ℂ)⁻¹) * ∑ y : X, Gγ y * star (H₂ (y - w))) ξ‖ ^ 2 =
          ‖hatF H₁ (γ + ξ)‖ ^ 2 * ‖hatF H₂ ξ‖ ^ 2 := by
      intro ξ
      rw [hatF_conv Gγ H₂ ξ, norm_mul, norm_star, mul_pow]
      have hG : hatF Gγ ξ = hatF H₁ (γ + ξ) := by
        dsimp only [hatF, Gγ]
        refine congrArg (((Fintype.card X : ℂ)⁻¹) * ·) (Finset.sum_congr rfl (fun y _ => ?_))
        rw [mul_assoc, ← eChar_add]
        refine congrArg (fun z : ZMod p => H₁ y * eChar p z) ?_
        rw [LinearMap.add_apply]; ring
      rw [hG]
    simp_rw [hhat]
    have hH2_l2 : (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖H₂ x‖ ^ 2 ≤ 1 := by
      have hsum_le : ∑ x : X, ‖H₂ x‖ ^ 2 ≤ (Fintype.card X : ℝ) := by
        calc ∑ x : X, ‖H₂ x‖ ^ 2 ≤ ∑ _x : X, (1 : ℝ) :=
              Finset.sum_le_sum (fun x _ => by have := hH₂ x; nlinarith [norm_nonneg (H₂ x)])
          _ = (Fintype.card X : ℝ) := by simp
      calc (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖H₂ x‖ ^ 2
          ≤ (Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hXpos.le)
        _ = 1 := inv_mul_cancel₀ hXpos.ne'
    calc ∑ ξ : X →ₗ[ZMod p] ZMod p, ‖hatF H₁ (γ + ξ)‖ ^ 2 * ‖hatF H₂ ξ‖ ^ 2
        ≤ ∑ ξ : X →ₗ[ZMod p] ZMod p, ‖hatF H₁ ξ₀‖ ^ 2 * ‖hatF H₂ ξ‖ ^ 2 :=
          Finset.sum_le_sum (fun ξ _ => mul_le_mul_of_nonneg_right (hξ₀ (γ + ξ)) (sq_nonneg _))
      _ = ‖hatF H₁ ξ₀‖ ^ 2 * ∑ ξ : X →ₗ[ZMod p] ZMod p, ‖hatF H₂ ξ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = ‖hatF H₁ ξ₀‖ ^ 2 * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖H₂ x‖ ^ 2) := by
          rw [parseval_subspace H₂]
      _ ≤ ‖hatF H₁ ξ₀‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hH2_l2 (sq_nonneg _)
      _ = ‖hatF H₁ ξ₀‖ ^ 2 := mul_one _
  calc (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
          ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
            H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
              eChar p (-Ω w z)‖ ^ 2
      ≤ ∑ γ ∈ R, (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
          ‖((Fintype.card X : ℂ)⁻¹) * ∑ y : X,
            (H₁ y * eChar p (-γ y)) * star (H₂ (y - w))‖ ^ 2 := hK_sum
    _ ≤ ∑ _γ ∈ R, ‖hatF H₁ ξ₀‖ ^ 2 :=
        Finset.sum_le_sum (fun γ _ => hgamma_le γ)
    _ = (R.card : ℝ) * ‖hatF H₁ ξ₀‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Fintype.card (LinearMap.range Ω) : ℝ) * ‖hatF H₁ ξ₀‖ ^ 2 := by
        rw [hRcard]

private lemma two_function_skew_bound {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {X : Type*} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    (H₁ H₂ : X → ℂ) (hH₁ : ∀ x, ‖H₁ x‖ ≤ 1) (hH₂ : ∀ x, ‖H₂ x‖ ≤ 1)
    (Ω : X →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p))
    (hΩskew : ∀ x y : X, Ω x y = -Ω y x) :
    ∃ ξ : X →ₗ[ZMod p] ZMod p,
      ((Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
          H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
            eChar p (-Ω w z)‖ ^ 2) ^ 3 ≤ ‖hatF H₁ ξ‖ ^ 2 := by
  have hK2 := two_function_bias_part hp H₁ H₂ hH₁ hH₂ Ω hΩskew
  obtain ⟨ξ₀, hKf⟩ := two_function_fourier_part hp H₁ H₂ hH₂ Ω hΩskew
  set K : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
    ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
      H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
        eChar p (-Ω w z)‖ ^ 2
  refine ⟨ξ₀, ?_⟩
  calc K ^ 3 = K ^ 2 * K := by ring
    _ ≤ K ^ 2 * ((Fintype.card (LinearMap.range Ω) : ℝ) * ‖hatF H₁ ξ₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hKf (sq_nonneg K)
    _ = ((Fintype.card (LinearMap.range Ω) : ℝ) * K ^ 2) * ‖hatF H₁ ξ₀‖ ^ 2 := by ring
    _ ≤ 1 * ‖hatF H₁ ξ₀‖ ^ 2 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
    _ = ‖hatF H₁ ξ₀‖ ^ 2 := one_mul _

/-! ### Section 6: `MvPolynomial` Degree ≤ 3 Construction & Lifting to `V` -/

private lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → MvPolynomial σ R) (d : ℕ)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact hg a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma totalDegree_affine_coord {p n : ℕ} [Fact p.Prime] (c' : VSpace p n) (i : Fin n) :
    (MvPolynomial.X i - MvPolynomial.C (c' i) : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_X]
  · rw [MvPolynomial.totalDegree_C]; omega

private lemma mvPoly_of_cubic_forms {p n : ℕ} [Fact p.Prime]
    (T₃ : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] ZMod p)))
    (B₂ : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] ZMod p))
    (L₁ : VSpace p n →ₗ[ZMod p] ZMod p)
    (c' : VSpace p n) :
    ∃ ψ : MvPolynomial (Fin n) (ZMod p),
      ψ.totalDegree ≤ 3 ∧
      ∀ x : VSpace p n,
        MvPolynomial.eval x ψ =
          T₃ (x - c') (x - c') (x - c') + B₂ (x - c') (x - c') + L₁ (x - c') := by
  let Q : Fin n → MvPolynomial (Fin n) (ZMod p) :=
    fun i => MvPolynomial.X i - MvPolynomial.C (c' i)
  let eBasis : Fin n → VSpace p n := fun i => Pi.single i (1 : ZMod p)
  have hdecomp : ∀ v : VSpace p n, v = ∑ i : Fin n, v i • eBasis i := by
    intro v
    ext j
    simp [eBasis, Finset.sum_apply, Pi.single_apply]
  let ψ₃ : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      MvPolynomial.C (T₃ (eBasis i) (eBasis j) (eBasis k)) * (Q i * (Q j * Q k))
  let ψ₂ : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, ∑ j : Fin n,
      MvPolynomial.C (B₂ (eBasis i) (eBasis j)) * (Q i * Q j)
  let ψ₁ : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, MvPolynomial.C (L₁ (eBasis i)) * Q i
  refine ⟨ψ₃ + ψ₂ + ψ₁, ?_, ?_⟩
  · have hQdeg : ∀ i : Fin n, (Q i).totalDegree ≤ 1 := totalDegree_affine_coord c'
    have hdeg3 : ψ₃.totalDegree ≤ 3 := by
      refine totalDegree_sum_le _ _ 3 (fun i _ => totalDegree_sum_le _ _ 3 (fun j _ =>
        totalDegree_sum_le _ _ 3 (fun k _ => ?_)))
      have hi := hQdeg i
      have hj := hQdeg j
      have hk := hQdeg k
      calc (MvPolynomial.C (T₃ (eBasis i) (eBasis j) (eBasis k)) * (Q i * (Q j * Q k))).totalDegree
          ≤ (MvPolynomial.C (T₃ (eBasis i) (eBasis j) (eBasis k))).totalDegree +
              (Q i * (Q j * Q k)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + ((Q i).totalDegree + (Q j * Q k).totalDegree) := by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) 0
        _ ≤ 0 + ((Q i).totalDegree + ((Q j).totalDegree + (Q k).totalDegree)) :=
            Nat.add_le_add_left (Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) _) 0
        _ ≤ 3 := by omega
    have hdeg2 : ψ₂.totalDegree ≤ 3 := by
      refine totalDegree_sum_le _ _ 3 (fun i _ => totalDegree_sum_le _ _ 3 (fun j _ => ?_))
      have hi := hQdeg i
      have hj := hQdeg j
      calc (MvPolynomial.C (B₂ (eBasis i) (eBasis j)) * (Q i * Q j)).totalDegree
          ≤ (MvPolynomial.C (B₂ (eBasis i) (eBasis j))).totalDegree + (Q i * Q j).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + ((Q i).totalDegree + (Q j).totalDegree) := by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) 0
        _ ≤ 3 := by omega
    have hdeg1 : ψ₁.totalDegree ≤ 3 := by
      refine totalDegree_sum_le _ _ 3 (fun i _ => ?_)
      have hi := hQdeg i
      calc (MvPolynomial.C (L₁ (eBasis i)) * Q i).totalDegree
          ≤ (MvPolynomial.C (L₁ (eBasis i))).totalDegree + (Q i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by rw [MvPolynomial.totalDegree_C]; omega
        _ ≤ 3 := by omega
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hdeg1)
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hdeg3 hdeg2)
  · intro x
    have hQeval : ∀ i : Fin n, MvPolynomial.eval x (Q i) = (x - c') i := by
      intro i; simp [Q]
    have hev3 : MvPolynomial.eval x ψ₃ = T₃ (x - c') (x - c') (x - c') := by
      set v := x - c'
      have h1 : ∀ a b : VSpace p n, T₃ v a b = ∑ i : Fin n, v i * T₃ (eBasis i) a b := by
        intro a b
        conv_lhs => rw [hdecomp v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h2 : ∀ (i : Fin n) (b : VSpace p n),
          T₃ (eBasis i) v b = ∑ j : Fin n, v j * T₃ (eBasis i) (eBasis j) b := by
        intro i b
        conv_lhs => rw [hdecomp v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h3 : ∀ i j : Fin n, T₃ (eBasis i) (eBasis j) v =
          ∑ k : Fin n, v k * T₃ (eBasis i) (eBasis j) (eBasis k) := by
        intro i j
        conv_lhs => rw [hdecomp v]
        simp only [map_sum, map_smul, smul_eq_mul]
      have hexp : T₃ v v v = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          v i * (v j * (v k * T₃ (eBasis i) (eBasis j) (eBasis k))) := by
        rw [h1 v v]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [h2 i v, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [h3 i j, Finset.mul_sum, Finset.mul_sum]
      rw [hexp]
      simp only [ψ₃, map_sum, map_mul, MvPolynomial.eval_C, hQeval]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => by ring)))
    have hev2 : MvPolynomial.eval x ψ₂ = B₂ (x - c') (x - c') := by
      set v := x - c'
      have h1 : ∀ b : VSpace p n, B₂ v b = ∑ i : Fin n, v i * B₂ (eBasis i) b := by
        intro b
        conv_lhs => rw [hdecomp v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h2 : ∀ i : Fin n, B₂ (eBasis i) v = ∑ j : Fin n, v j * B₂ (eBasis i) (eBasis j) := by
        intro i
        conv_lhs => rw [hdecomp v]
        simp only [map_sum, map_smul, smul_eq_mul]
      have hexp : B₂ v v = ∑ i : Fin n, ∑ j : Fin n,
          v i * (v j * B₂ (eBasis i) (eBasis j)) := by
        rw [h1 v]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [h2 i, Finset.mul_sum]
      rw [hexp]
      simp only [ψ₂, map_sum, map_mul, MvPolynomial.eval_C, hQeval]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    have hev1 : MvPolynomial.eval x ψ₁ = L₁ (x - c') := by
      set v := x - c'
      conv_rhs => rw [hdecomp v]
      simp only [map_sum, map_smul, smul_eq_mul, ψ₁, map_mul, MvPolynomial.eval_C, hQeval]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    simp only [map_add, hev3, hev2, hev1]

private lemma step5_lift_to_V {p : ℕ} [Fact p.Prime] (n : ℕ)
    (X : Submodule (ZMod p) (VSpace p n))
    (c' : VSpace p n) (g : VSpace p n → ℂ) :
    ∃ γ : VSpace p n,
      ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, g (c' + z.1)‖ ≤
        (p : ℝ) ^ codim X * ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ x)‖ := by
  have : FiniteDimensional (ZMod p) (VSpace p n) := finiteDimensional_of_fintype p (VSpace p n)
  have hcardV : Fintype.card (VSpace p n) = p ^ n := by simp [VSpace, ZMod.card]
  have hcardVc : (Fintype.card (VSpace p n) : ℂ) = (p : ℂ) ^ n := by exact_mod_cast hcardV
  let dotMap : VSpace p n →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p) :=
    { toFun := fun γ =>
        { toFun := fun z => dotV γ z.1
          map_add' := fun z₁ z₂ => dotV_add_right γ z₁.1 z₂.1
          map_smul' := fun r z => by simpa using dotV_smul_right r γ z.1 }
      map_add' := fun γ₁ γ₂ => LinearMap.ext (fun z => dotV_add_left γ₁ γ₂ z.1)
      map_smul' := fun r γ => LinearMap.ext (fun z => by simpa using dotV_smul_left r γ z.1) }
  set Xperp : Submodule (ZMod p) (VSpace p n) := LinearMap.ker dotMap
  have hdot_surj : Function.Surjective dotMap := by
    intro φ
    obtain ⟨Y, hY⟩ := Submodule.exists_isCompl X
    let π : VSpace p n →ₗ[ZMod p] X := Submodule.projectionOnto X Y hY
    let γ : VSpace p n := fun i => φ (π (Pi.single i (1 : ZMod p)))
    refine ⟨γ, LinearMap.ext (fun z => ?_)⟩
    change dotV γ z.1 = φ z
    have hdecomp : z.1 = ∑ i : Fin n, z.1 i • Pi.single i (1 : ZMod p) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hπz : π z.1 = z := Submodule.projectionOnto_apply_left hY z
    calc dotV γ z.1
        = ∑ i : Fin n, z.1 i * φ (π (Pi.single i 1)) := by
          unfold dotV; refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      _ = φ (π (∑ i : Fin n, z.1 i • Pi.single i 1)) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = φ (π z.1) := by rw [← hdecomp]
      _ = φ z := by rw [hπz]
  have hXperp_finrank : Module.finrank (ZMod p) Xperp = codim X := by
    have h1 := LinearMap.finrank_range_add_finrank_ker dotMap
    rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top, Subspace.dual_finrank_eq] at h1
    change Module.finrank (ZMod p) X + Module.finrank (ZMod p) Xperp =
      Module.finrank (ZMod p) (VSpace p n) at h1
    have h2 := finrank_add_codim X
    omega
  have hXperp_card : Fintype.card Xperp = p ^ codim X := by
    rw [card_eq_pow_finrank_zmod p Xperp, hXperp_finrank]
  have hXperp_card_pos : 0 < Fintype.card Xperp := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_prod : Fintype.card X * Fintype.card Xperp = Fintype.card (VSpace p n) := by
    rw [hXperp_card]; exact card_mul_pow_codim X
  have hmem_X_iff : ∀ v : VSpace p n, v ∈ X ↔ ∀ γ : Xperp, dotV γ.1 v = 0 := by
    let dotMap2 : VSpace p n →ₗ[ZMod p] (Xperp →ₗ[ZMod p] ZMod p) :=
      { toFun := fun v =>
          { toFun := fun γ => dotV γ.1 v
            map_add' := fun γ₁ γ₂ => dotV_add_left γ₁.1 γ₂.1 v
            map_smul' := fun r γ => by simpa using dotV_smul_left r γ.1 v }
        map_add' := fun v₁ v₂ => LinearMap.ext (fun γ => dotV_add_right γ.1 v₁ v₂)
        map_smul' := fun r v => LinearMap.ext (fun γ => by simpa using dotV_smul_right r γ.1 v) }
    have hsurj2 : Function.Surjective dotMap2 := by
      intro φ
      obtain ⟨Y, hY⟩ := Submodule.exists_isCompl Xperp
      let π : VSpace p n →ₗ[ZMod p] Xperp := Submodule.projectionOnto Xperp Y hY
      let v : VSpace p n := fun i => φ (π (Pi.single i (1 : ZMod p)))
      refine ⟨v, LinearMap.ext (fun γ => ?_)⟩
      change dotV γ.1 v = φ γ
      have hdecomp : γ.1 = ∑ i : Fin n, γ.1 i • Pi.single i (1 : ZMod p) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hπγ : π γ.1 = γ := Submodule.projectionOnto_apply_left hY γ
      calc dotV γ.1 v
          = ∑ i : Fin n, γ.1 i * φ (π (Pi.single i 1)) := rfl
        _ = φ (π (∑ i : Fin n, γ.1 i • Pi.single i 1)) := by
            simp only [map_sum, map_smul, smul_eq_mul]
        _ = φ (π γ.1) := by rw [← hdecomp]
        _ = φ γ := by rw [hπγ]
    have hX_le : X ≤ LinearMap.ker dotMap2 := by
      intro v hv
      rw [LinearMap.mem_ker]
      refine LinearMap.ext (fun γ => ?_)
      have hγ : dotMap γ.1 = 0 := γ.2
      have hv0 : dotMap γ.1 ⟨v, hv⟩ = 0 := by rw [hγ]; rfl
      exact hv0
    have hfin_eq : Module.finrank (ZMod p) X = Module.finrank (ZMod p) (LinearMap.ker dotMap2) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker dotMap2
      rw [LinearMap.range_eq_top.mpr hsurj2, finrank_top, Subspace.dual_finrank_eq,
        hXperp_finrank] at h1
      have h2 := finrank_add_codim X
      omega
    have hX_eq : X = LinearMap.ker dotMap2 := Submodule.eq_of_le_of_finrank_eq hX_le hfin_eq
    intro v
    rw [hX_eq, LinearMap.mem_ker]
    constructor
    · intro h γ; change dotMap2 v γ = 0; rw [h]; rfl
    · intro h; exact LinearMap.ext h
  have hind : ∀ x : VSpace p n,
      ∑ γ : Xperp, eChar p (dotV γ.1 (x - c')) =
        if x - c' ∈ X then (Fintype.card Xperp : ℂ) else 0 := by
    intro x
    let ℓ : Xperp →ₗ[ZMod p] ZMod p :=
      { toFun := fun γ => dotV γ.1 (x - c')
        map_add' := fun γ₁ γ₂ => dotV_add_left γ₁.1 γ₂.1 (x - c')
        map_smul' := fun r γ => by simpa using dotV_smul_left r γ.1 (x - c') }
    have hsum := sum_eChar_linear_eq ℓ
    have h0 : ℓ = 0 ↔ x - c' ∈ X := by
      rw [hmem_X_iff]
      constructor
      · intro h γ; change ℓ γ = 0; rw [h]; rfl
      · intro h; exact LinearMap.ext h
    change ∑ γ : Xperp, eChar p (dotV γ.1 (x - c')) =
      if ℓ = 0 then (Fintype.card Xperp : ℂ) else 0 at hsum
    rw [hsum]
    by_cases hx : x - c' ∈ X
    · rw [ite_true_of hx, ite_true_of (h0.mpr hx)]
    · rw [ite_false_of hx, ite_false_of (fun h => hx (h0.mp h))]
  have havg_eq :
      ((Fintype.card X : ℂ)⁻¹) * ∑ z : X, g (c' + z.1) =
        ∑ γ : Xperp, eChar p (-dotV γ.1 c') *
          (((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ.1 x)) := by
    have hprod_c : (Fintype.card X : ℂ) * (Fintype.card Xperp : ℂ) = (p : ℂ) ^ n := by
      rw [← hcardVc]; exact_mod_cast hcard_prod
    have hXperp_ne : (Fintype.card Xperp : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hXperp_card_pos.ne'
    have hX_ne : (Fintype.card X : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
    have hrhs :
        ∑ γ : Xperp, eChar p (-dotV γ.1 c') *
          (((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ.1 x)) =
        ((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * ∑ γ : Xperp, eChar p (dotV γ.1 (x - c')) := by
      trans ((p : ℂ) ^ n)⁻¹ * ∑ γ : Xperp, ∑ x : VSpace p n,
          g x * eChar p (dotV γ.1 (x - c'))
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        rw [← mul_assoc, mul_comm (eChar p (-dotV γ.1 c')), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [dotV_sub_right, sub_eq_add_neg, eChar_add, eChar_neg]
        ring
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
    rw [hrhs]
    simp_rw [hind]
    have hfilt :
        ∑ x : VSpace p n, g x * (if x - c' ∈ X then (Fintype.card Xperp : ℂ) else 0) =
          (Fintype.card Xperp : ℂ) * ∑ z : X, g (c' + z.1) := by
      rw [Finset.mul_sum]
      have h1 :
          ∑ x : VSpace p n, g x * (if x - c' ∈ X then (Fintype.card Xperp : ℂ) else 0) =
            ∑ x ∈ Finset.univ.filter (fun x : VSpace p n => x - c' ∈ X),
              g x * (Fintype.card Xperp : ℂ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : x - c' ∈ X
        · rw [ite_true_of hx, ite_true_of hx]
        · rw [ite_false_of hx, ite_false_of hx, mul_zero]
      rw [h1]
      symm
      refine Finset.sum_bij (fun (z : X) _ => c' + z.1) ?_ ?_ ?_ ?_
      · intro z _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left]
        exact z.2
      · intro z₁ _ z₂ _ h
        exact Subtype.ext (add_left_cancel h)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x - c', hx⟩, Finset.mem_univ _, add_sub_cancel c' x⟩
      · intro z _; ring
    rw [hfilt, ← hprod_c]
    field_simp [hX_ne, hXperp_ne]
  obtain ⟨γ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Xperp)
    (fun γ : Xperp => ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ.1 x)‖)
    ⟨0, Finset.mem_univ 0⟩
  refine ⟨γ₀.1, ?_⟩
  rw [havg_eq]
  calc ‖∑ γ : Xperp, eChar p (-dotV γ.1 c') *
          (((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ.1 x))‖
      ≤ ∑ γ : Xperp, ‖eChar p (-dotV γ.1 c') *
          (((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ.1 x))‖ := norm_sum_le _ _
    _ = ∑ γ : Xperp, ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ.1 x)‖ :=
        Finset.sum_congr rfl (fun γ _ => by rw [norm_mul, norm_eChar, one_mul])
    _ ≤ ∑ _γ : Xperp, ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ₀.1 x)‖ :=
        Finset.sum_le_sum (fun γ _ => hmax γ (Finset.mem_univ γ))
    _ = (Fintype.card Xperp : ℝ) * ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ₀.1 x)‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (p : ℝ) ^ codim X * ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (dotV γ₀.1 x)‖ := by
        rw [hXperp_card]; push_cast; rfl

/-! ### Section 7: Coset Selection, Cubic Integration, and Main Theorem Assembly -/

private lemma step3_select_coset {p : ℕ} [Fact p.Prime] (n : ℕ)
    (F : VSpace p n → VSpace p n → ℂ) (X : Submodule (ZMod p) (VSpace p n)) :
    ∃ h₀ c : VSpace p n,
      (∑ h : VSpace p n, ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, F h x‖ ^ 2) / ((p : ℝ) ^ n) ≤
      (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F (h₀ + w.1) (c + z.1)‖ ^ 2 := by
  have hcardV : Fintype.card (VSpace p n) = p ^ n := by simp [VSpace, ZMod.card]
  set N : ℝ := (p : ℝ) ^ n
  have hcardVr : (Fintype.card (VSpace p n) : ℝ) = N := by dsimp only [N]; exact_mod_cast hcardV
  have hNpos : (0 : ℝ) < N := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  have hXpos_nat : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨0⟩
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hXpos_nat
  let a : VSpace p n → ℂ := fun h => ((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, F h x
  set J : ℝ := (∑ h : VSpace p n, ‖a h‖ ^ 2) / N
  have havg_c : ∀ h : VSpace p n,
      a h = ((p : ℂ) ^ n)⁻¹ * ∑ c : VSpace p n,
        ((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1) := by
    intro h
    dsimp only [a]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hshift : ∀ z : X, ∑ c : VSpace p n, F h (c + z.1) = ∑ x : VSpace p n, F h x := fun z =>
      Fintype.sum_equiv (Equiv.addRight z.1) _ _ (fun _ => rfl)
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hXc : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hXpos_nat.ne'
    field_simp [hXc]
  have ha_sq_le : ∀ h : VSpace p n,
      ‖a h‖ ^ 2 ≤ N⁻¹ * ∑ c : VSpace p n,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ ^ 2 := by
    intro h
    have htri : ‖a h‖ ≤ N⁻¹ * ∑ c : VSpace p n,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ := by
      rw [havg_c h, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      gcongr; exact norm_sum_le _ _
    have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (VSpace p n))
      (fun c => ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖)
    calc ‖a h‖ ^ 2
        ≤ (N⁻¹ * ∑ c : VSpace p n, ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (N⁻¹) ^ 2 * (∑ c : VSpace p n, ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖) ^ 2 :=
          mul_pow _ _ 2
      _ ≤ (N⁻¹) ^ 2 * (N * ∑ c : VSpace p n,
            ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ ^ 2) := by
          gcongr; simpa [hcardVr] using hcs
      _ = N⁻¹ * ∑ c : VSpace p n, ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ ^ 2 := by
          field_simp [hNpos.ne']
  have hJ_le_avg :
      J ≤ (N⁻¹) ^ 2 * ∑ h₀ : VSpace p n, ∑ c : VSpace p n, (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F (h₀ + w.1) (c + z.1)‖ ^ 2 := by
    have h1 : J ≤ (N⁻¹) ^ 2 * ∑ h : VSpace p n, ∑ c : VSpace p n,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ ^ 2 := by
      dsimp only [J]
      rw [div_eq_inv_mul]
      calc N⁻¹ * ∑ h : VSpace p n, ‖a h‖ ^ 2
          ≤ N⁻¹ * ∑ h : VSpace p n, (N⁻¹ * ∑ c : VSpace p n,
              ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ ^ 2) := by
            gcongr with h _; exact ha_sq_le h
        _ = (N⁻¹) ^ 2 * ∑ h : VSpace p n, ∑ c : VSpace p n,
              ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
    refine h1.trans_eq ?_
    congr 1
    have hre : ∀ c : VSpace p n,
        ∑ h : VSpace p n, ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ ^ 2 =
          ∑ h₀ : VSpace p n, (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
            ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F (h₀ + w.1) (c + z.1)‖ ^ 2 := by
      intro c
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsh : ∀ w : X,
          ∑ h₀ : VSpace p n, ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F (h₀ + w.1) (c + z.1)‖ ^ 2 =
            ∑ h : VSpace p n, ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F h (c + z.1)‖ ^ 2 := fun w =>
        Fintype.sum_equiv (Equiv.addRight w.1) _ _ (fun _ => rfl)
      simp_rw [hsh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hXpos.ne']
    rw [Finset.sum_comm]
    simp_rw [hre]
    rw [Finset.sum_comm]
  by_contra hno
  push Not at hno
  have hlt :
      ∑ h₀ : VSpace p n, ∑ c : VSpace p n, (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
        ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F (h₀ + w.1) (c + z.1)‖ ^ 2 <
      ∑ _h₀ : VSpace p n, ∑ _c : VSpace p n, J :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun h₀ _ =>
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun c _ => hno h₀ c))
  have hconst : ∑ _h₀ : VSpace p n, ∑ _c : VSpace p n, J = N ^ 2 * J := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardVr]
    ring
  rw [hconst] at hlt
  have hlt2 : (N⁻¹) ^ 2 * ∑ h₀ : VSpace p n, ∑ c : VSpace p n, (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
      ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F (h₀ + w.1) (c + z.1)‖ ^ 2 <
      (N⁻¹) ^ 2 * (N ^ 2 * J) :=
    mul_lt_mul_of_pos_left hlt (pow_pos (inv_pos.mpr hNpos) 2)
  have hsimp : (N⁻¹) ^ 2 * (N ^ 2 * J) = J := by field_simp [hNpos.ne']
  linarith

private lemma step3_phase_identity {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ)
    (S : VSpace p n →ₗ[ZMod p] VSpace p n)
    (T : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] VSpace p n))
    (b : VSpace p n)
    (L : VSpace p n →ₗ[ZMod p] VSpace p n)
    (hM : ∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x)
    (X : Submodule (ZMod p) (VSpace p n))
    (hXsym : ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, buildPhi T u v w = 0)
    (h₀ c : VSpace p n)
    (Λsym Λskew : X →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p))
    (hΛsplit : ∀ w z : X, dotV (T w.1 c) z.1 + dotV (L w.1) z.1 = Λsym w z + Λskew w z)
    (hΛsym_sym : ∀ w z : X, Λsym w z = Λsym z w)
    (w z : X) :
    -(dotV ((S + T (h₀ + w.1)) (c + z.1)) (c + z.1) / 2 + dotV (b + L (h₀ + w.1)) (c + z.1)) =
      (-(dotV ((S + T (h₀ + w.1)) c) c / 2 + dotV (b + L (h₀ + w.1)) c) +
        (24 : ZMod p)⁻¹ * dotV (T w.1 w.1) w.1 + (8 : ZMod p)⁻¹ * dotV ((S + T h₀) w.1) w.1) +
      (-((6 : ZMod p)⁻¹ * dotV (T (z + (2 : ZMod p)⁻¹ • w).1 (z + (2 : ZMod p)⁻¹ • w).1)
            (z + (2 : ZMod p)⁻¹ • w).1 +
          (2 : ZMod p)⁻¹ * Λsym (z + (2 : ZMod p)⁻¹ • w) (z + (2 : ZMod p)⁻¹ • w) +
          (4 : ZMod p)⁻¹ * dotV ((S + T h₀) (z + (2 : ZMod p)⁻¹ • w).1) (z + (2 : ZMod p)⁻¹ • w).1 +
          (2 : ZMod p)⁻¹ * dotV ((S + T h₀) c + b + L h₀) (z + (2 : ZMod p)⁻¹ • w).1)) +
      ((6 : ZMod p)⁻¹ * dotV (T (z - (2 : ZMod p)⁻¹ • w).1 (z - (2 : ZMod p)⁻¹ • w).1)
            (z - (2 : ZMod p)⁻¹ • w).1 +
          (2 : ZMod p)⁻¹ * Λsym (z - (2 : ZMod p)⁻¹ • w) (z - (2 : ZMod p)⁻¹ • w) -
          (4 : ZMod p)⁻¹ * dotV ((S + T h₀) (z - (2 : ZMod p)⁻¹ • w).1) (z - (2 : ZMod p)⁻¹ • w).1 -
          (2 : ZMod p)⁻¹ * dotV ((S + T h₀) c + b + L h₀) (z - (2 : ZMod p)⁻¹ • w).1) +
      (-Λskew w z) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  have h6 : (6 : ZMod p) ≠ 0 := six_ne_zero_zmod hp
  have h8 : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = (2 : ZMod p) * 4 := by norm_num
    rw [this]; exact mul_ne_zero h2 h4
  have h24 : (24 : ZMod p) ≠ 0 := by
    have : (24 : ZMod p) = (6 : ZMod p) * 4 := by norm_num
    rw [this]; exact mul_ne_zero h6 h4
  have hSsym : ∀ x y : VSpace p n, dotV (S x) y = dotV (S y) x := fun x y => by simpa using hM 0 x y
  have hTsym23 : ∀ h x y : VSpace p n, dotV (T h x) y = dotV (T h y) x := by
    intro h x y
    have hm := hM h x y
    have hs := hSsym x y
    simp only [LinearMap.add_apply, dotV_add_left] at hm
    linear_combination hm - hs
  have hTsym12X : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dotV (T x y) z = dotV (T y x) z := by
    intro x hx y hy z hz
    have h0 := hXsym z hz x hx y hy
    change dotV (T x y) z - dotV (T y x) z = 0 at h0
    exact sub_eq_zero.mp h0
  let M0 := S + T h₀
  have hM0sym : ∀ x y : VSpace p n, dotV (M0 x) y = dotV (M0 y) x := hM h₀
  have hcubic :
      (6 : ZMod p)⁻¹ * dotV (T (z + (2 : ZMod p)⁻¹ • w).1 (z + (2 : ZMod p)⁻¹ • w).1)
          (z + (2 : ZMod p)⁻¹ • w).1 -
      (6 : ZMod p)⁻¹ * dotV (T (z - (2 : ZMod p)⁻¹ • w).1 (z - (2 : ZMod p)⁻¹ • w).1)
          (z - (2 : ZMod p)⁻¹ • w).1 =
      (2 : ZMod p)⁻¹ * dotV (T w.1 z.1) z.1 + (24 : ZMod p)⁻¹ * dotV (T w.1 w.1) w.1 := by
    have hs1 : dotV (T z.1 w.1) z.1 = dotV (T w.1 z.1) z.1 := hTsym12X z.1 z.2 w.1 w.2 z.1 z.2
    have hs2 : dotV (T z.1 z.1) w.1 = dotV (T w.1 z.1) z.1 := by rw [hTsym23 z.1 z.1 w.1, hs1]
    have hs3 : dotV (T z.1 w.1) w.1 = dotV (T w.1 z.1) w.1 := hTsym12X z.1 z.2 w.1 w.2 w.1 w.2
    have hs4 : dotV (T w.1 w.1) z.1 = dotV (T w.1 z.1) w.1 := hTsym23 w.1 w.1 z.1
    simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul,
      map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, dotV_add_left, dotV_add_right, dotV_sub_left, dotV_sub_right,
      dotV_smul_left, dotV_smul_right]
    rw [hs1, hs2, hs3, hs4]
    field_simp [h2, h3, h4, h6, h24]
    ring
  have hsym_diff :
      (2 : ZMod p)⁻¹ * Λsym (z + (2 : ZMod p)⁻¹ • w) (z + (2 : ZMod p)⁻¹ • w) -
      (2 : ZMod p)⁻¹ * Λsym (z - (2 : ZMod p)⁻¹ • w) (z - (2 : ZMod p)⁻¹ • w) =
      Λsym w z := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hΛsym_sym z w]
    field_simp [h2]
    ring
  have hquad_sum :
      (4 : ZMod p)⁻¹ * dotV (M0 (z + (2 : ZMod p)⁻¹ • w).1) (z + (2 : ZMod p)⁻¹ • w).1 +
      (4 : ZMod p)⁻¹ * dotV (M0 (z - (2 : ZMod p)⁻¹ • w).1) (z - (2 : ZMod p)⁻¹ • w).1 =
      (2 : ZMod p)⁻¹ * dotV (M0 z.1) z.1 + (8 : ZMod p)⁻¹ * dotV (M0 w.1) w.1 := by
    simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul,
      map_add, map_sub, map_smul, dotV_add_left, dotV_add_right,
      dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right]
    rw [hM0sym z.1 w.1]
    field_simp [h2, h4, h8]
    ring
  have hlin_sum :
      (2 : ZMod p)⁻¹ * dotV (M0 c + b + L h₀) (z + (2 : ZMod p)⁻¹ • w).1 +
      (2 : ZMod p)⁻¹ * dotV (M0 c + b + L h₀) (z - (2 : ZMod p)⁻¹ • w).1 =
      dotV (M0 c + b + L h₀) z.1 := by
    simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul,
      dotV_add_right, dotV_sub_right, dotV_smul_right]
    field_simp [h2]
    ring
  have hlhs_exp :
      dotV ((S + T (h₀ + w.1)) (c + z.1)) (c + z.1) / 2 + dotV (b + L (h₀ + w.1)) (c + z.1) =
      (dotV ((S + T (h₀ + w.1)) c) c / 2 + dotV (b + L (h₀ + w.1)) c) +
      (2 : ZMod p)⁻¹ * dotV (T w.1 z.1) z.1 + (2 : ZMod p)⁻¹ * dotV (M0 z.1) z.1 +
      (dotV (T w.1 c) z.1 + dotV (L w.1) z.1) + dotV (M0 c + b + L h₀) z.1 := by
    simp only [div_eq_mul_inv, M0, map_add, LinearMap.add_apply, dotV_add_left, dotV_add_right]
    have hTcz : dotV (T w.1 z.1) c = dotV (T w.1 c) z.1 := hTsym23 w.1 z.1 c
    have hM0cz : dotV (S z.1) c + dotV (T h₀ z.1) c = dotV (S c) z.1 + dotV (T h₀ c) z.1 := by
      have := hM h₀ z.1 c
      simpa [LinearMap.add_apply, dotV_add_left] using this
    field_simp [h2]
    linear_combination hTcz + hM0cz
  have hΛ := hΛsplit w z
  linear_combination -hlhs_exp + hcubic + hsym_diff + hquad_sum + hlin_sum - hΛ

private lemma step3_extend_poly {p : ℕ} [Fact p.Prime] (n : ℕ)
    (f : VSpace p n → ℂ)
    (T : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] VSpace p n))
    (M0 : VSpace p n →ₗ[ZMod p] VSpace p n)
    (X : Submodule (ZMod p) (VSpace p n))
    (Λsym : X →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p))
    (ℓ0 ξ₀ : X →ₗ[ZMod p] ZMod p)
    (c' : VSpace p n) :
    ∃ ψ₀ : MvPolynomial (Fin n) (ZMod p),
      ψ₀.totalDegree ≤ 3 ∧
      hatF (fun z : X => f (c' + z.1) * eChar p (-((6 : ZMod p)⁻¹ * dotV (T z.1 z.1) z.1 +
        (2 : ZMod p)⁻¹ * Λsym z z + (4 : ZMod p)⁻¹ * dotV (M0 z.1) z.1 +
        (2 : ZMod p)⁻¹ * ℓ0 z))) ξ₀ =
      ((Fintype.card X : ℂ)⁻¹) *
        ∑ z : X, f (c' + z.1) * eChar p (-MvPolynomial.eval (c' + z.1) ψ₀) := by
  obtain ⟨Y, hY⟩ := Submodule.exists_isCompl X
  let π : VSpace p n →ₗ[ZMod p] X := Submodule.projectionOnto X Y hY
  let T₃ : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] ZMod p)) :=
    { toFun := fun v₁ =>
        { toFun := fun v₂ =>
            { toFun := fun v₃ => (6 : ZMod p)⁻¹ * dotV (T v₁ v₂) v₃
              map_add' := fun a b => by simp [dotV_add_right]; ring
              map_smul' := fun r a => by simp [dotV_smul_right]; ring }
          map_add' := fun a b => LinearMap.ext (fun v₃ => by simp [dotV_add_left]; ring)
          map_smul' := fun r a => LinearMap.ext (fun v₃ => by simp [dotV_smul_left]; ring) }
      map_add' := fun a b => LinearMap.ext (fun v₂ => LinearMap.ext (fun v₃ => by
        simp [dotV_add_left]; ring))
      map_smul' := fun r a => LinearMap.ext (fun v₂ => LinearMap.ext (fun v₃ => by
        simp [dotV_smul_left]; ring)) }
  let B₂ : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] ZMod p) :=
    { toFun := fun v₁ =>
        { toFun := fun v₂ => (2 : ZMod p)⁻¹ * Λsym (π v₁) (π v₂) + (4 : ZMod p)⁻¹ * dotV (M0 v₁) v₂
          map_add' := fun a b => by simp [dotV_add_right]; ring
          map_smul' := fun r a => by simp [dotV_smul_right]; ring }
      map_add' := fun a b => LinearMap.ext (fun v₂ => by simp [dotV_add_left]; ring)
      map_smul' := fun r a => LinearMap.ext (fun v₂ => by simp [dotV_smul_left]; ring) }
  let L₁ : VSpace p n →ₗ[ZMod p] ZMod p :=
    { toFun := fun v => (2 : ZMod p)⁻¹ * ℓ0 (π v) + ξ₀ (π v)
      map_add' := fun a b => by simp; ring
      map_smul' := fun r a => by simp; ring }
  obtain ⟨ψ₀, hψ₀_deg, hψ₀_eval⟩ := mvPoly_of_cubic_forms T₃ B₂ L₁ c'
  refine ⟨ψ₀, hψ₀_deg, ?_⟩
  dsimp only [hatF]
  refine congrArg (((Fintype.card X : ℂ)⁻¹) * ·) (Finset.sum_congr rfl (fun z _ => ?_))
  rw [mul_assoc, ← eChar_add]
  refine congrArg (fun a : ZMod p => f (c' + z.1) * eChar p a) ?_
  have hsub : (c' + z.1) - c' = z.1 := add_sub_cancel_left c' z.1
  have hπz : π z.1 = z := Submodule.projectionOnto_apply_left hY z
  have hT3 : T₃ z.1 z.1 z.1 = (6 : ZMod p)⁻¹ * dotV (T z.1 z.1) z.1 := rfl
  have hB2 : B₂ z.1 z.1 = (2 : ZMod p)⁻¹ * Λsym z z + (4 : ZMod p)⁻¹ * dotV (M0 z.1) z.1 := by
    change (2 : ZMod p)⁻¹ * Λsym (π z.1) (π z.1) + (4 : ZMod p)⁻¹ * dotV (M0 z.1) z.1 = _
    rw [hπz]
  have hL1 : L₁ z.1 = (2 : ZMod p)⁻¹ * ℓ0 z + ξ₀ z := by
    change (2 : ZMod p)⁻¹ * ℓ0 (π z.1) + ξ₀ (π z.1) = _
    rw [hπz]
  rw [hψ₀_eval (c' + z.1), hsub, hT3, hB2, hL1]
  ring

private lemma step3_coset_integration {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ)
    (f : VSpace p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : VSpace p n →ₗ[ZMod p] VSpace p n)
    (T : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] VSpace p n))
    (b : VSpace p n)
    (L : VSpace p n →ₗ[ZMod p] VSpace p n)
    (hM : ∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x)
    (X : Submodule (ZMod p) (VSpace p n))
    (hXsym : ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, buildPhi T u v w = 0) :
    ∃ (c' : VSpace p n) (ψ₀ : MvPolynomial (Fin n) (ZMod p)),
      ψ₀.totalDegree ≤ 3 ∧
      ((∑ h : VSpace p n,
          ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n,
            f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
            eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖ ^ 2) /
        ((p : ℝ) ^ n)) ^ 2 ≤
      ‖((Fintype.card X : ℂ)⁻¹) *
        ∑ z : X, f (c' + z.1) * eChar p (-MvPolynomial.eval (c' + z.1) ψ₀)‖ := by
  have hcardV : Fintype.card (VSpace p n) = p ^ n := by simp [VSpace, ZMod.card]
  set N : ℝ := (p : ℝ) ^ n
  have hcardVr : (Fintype.card (VSpace p n) : ℝ) = N := by dsimp only [N]; exact_mod_cast hcardV
  have hNpos : (0 : ℝ) < N := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  let F : VSpace p n → VSpace p n → ℂ := fun h x =>
    f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
    eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))
  let a : VSpace p n → ℂ := fun h => ((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, F h x
  set J : ℝ := (∑ h : VSpace p n, ‖a h‖ ^ 2) / N
  have hJnonneg : 0 ≤ J := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hNpos.le
  have hJle1 : J ≤ 1 := by
    have ha_le : ∀ h : VSpace p n, ‖a h‖ ≤ 1 := by
      intro h
      dsimp only [a, F]
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      calc N⁻¹ * ‖∑ x : VSpace p n, f (x + (2 : ZMod p)⁻¹ • h) *
              star (f (x - (2 : ZMod p)⁻¹ • h)) *
              eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖
          ≤ N⁻¹ * ∑ x : VSpace p n, ‖f (x + (2 : ZMod p)⁻¹ • h) *
              star (f (x - (2 : ZMod p)⁻¹ • h)) *
              eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ N⁻¹ * ∑ _x : VSpace p n, (1 : ℝ) := by
            gcongr with x _
            rw [norm_mul, norm_mul, norm_star, norm_eChar, mul_one]
            calc ‖f (x + (2 : ZMod p)⁻¹ • h)‖ * ‖f (x - (2 : ZMod p)⁻¹ • h)‖
                ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardVr,
              inv_mul_cancel₀ hNpos.ne']
    have hsum : ∑ h : VSpace p n, ‖a h‖ ^ 2 ≤ N := by
      calc ∑ h : VSpace p n, ‖a h‖ ^ 2 ≤ ∑ _h : VSpace p n, (1 : ℝ) :=
            Finset.sum_le_sum (fun h _ => by have := ha_le h; nlinarith [norm_nonneg (a h)])
        _ = N := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardVr]
    exact (div_le_one hNpos).mpr hsum
  obtain ⟨h₀, c, hJ_le_K⟩ := step3_select_coset n F X
  let M0 : VSpace p n →ₗ[ZMod p] VSpace p n := S + T h₀
  let Λ : X →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p) :=
    { toFun := fun w =>
        { toFun := fun z => dotV (T w.1 c) z.1 + dotV (L w.1) z.1
          map_add' := fun z₁ z₂ => by simp [dotV_add_right]; ring
          map_smul' := fun r z => by simp [dotV_smul_right]; ring }
      map_add' := fun w₁ w₂ => LinearMap.ext (fun z => by simp [dotV_add_left]; ring)
      map_smul' := fun r w => LinearMap.ext (fun z => by simp [dotV_smul_left]; ring) }
  let Λsym : X →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p) := (2 : ZMod p)⁻¹ • (Λ + Λ.flip)
  let Λskew : X →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p) := (2 : ZMod p)⁻¹ • (Λ - Λ.flip)
  have hΛsplit : ∀ w z : X, dotV (T w.1 c) z.1 + dotV (L w.1) z.1 = Λsym w z + Λskew w z := by
    intro w z
    change Λ w z = Λsym w z + Λskew w z
    simp only [Λsym, Λskew, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, smul_eq_mul]
    field_simp [h2]; ring
  have hΛsym_sym : ∀ w z : X, Λsym w z = Λsym z w := by
    intro w z
    simp only [Λsym, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, smul_eq_mul]
    ring
  have hΛskew_skew : ∀ w z : X, Λskew w z = -Λskew z w := by
    intro w z
    simp only [Λskew, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply, smul_eq_mul]
    ring
  let ℓ0 : X →ₗ[ZMod p] ZMod p :=
    { toFun := fun z => dotV (M0 c + b + L h₀) z.1
      map_add' := fun z₁ z₂ => dotV_add_right _ z₁.1 z₂.1
      map_smul' := fun r z => by simpa using dotV_smul_right r _ z.1 }
  let P1 : X → ZMod p := fun z =>
    (6 : ZMod p)⁻¹ * dotV (T z.1 z.1) z.1 + (2 : ZMod p)⁻¹ * Λsym z z +
    (4 : ZMod p)⁻¹ * dotV (M0 z.1) z.1 + (2 : ZMod p)⁻¹ * ℓ0 z
  let P2 : X → ZMod p := fun z =>
    (6 : ZMod p)⁻¹ * dotV (T z.1 z.1) z.1 + (2 : ZMod p)⁻¹ * Λsym z z -
    (4 : ZMod p)⁻¹ * dotV (M0 z.1) z.1 - (2 : ZMod p)⁻¹ * ℓ0 z
  let c' : VSpace p n := c + (2 : ZMod p)⁻¹ • h₀
  let c'' : VSpace p n := c - (2 : ZMod p)⁻¹ • h₀
  let H₁ : X → ℂ := fun z => f (c' + z.1) * eChar p (-P1 z)
  let H₂ : X → ℂ := fun z => f (c'' + z.1) * eChar p (-P2 z)
  have hH₁_bdd : ∀ z : X, ‖H₁ z‖ ≤ 1 := fun z => by
    simp only [H₁, norm_mul, norm_eChar, mul_one]; exact hf _
  have hH₂_bdd : ∀ z : X, ‖H₂ z‖ ≤ 1 := fun z => by
    simp only [H₂, norm_mul, norm_eChar, mul_one]; exact hf _
  have hnorm_eq : ∀ w : X,
      ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X, F (h₀ + w.1) (c + z.1)‖ =
      ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
        H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
          eChar p (-Λskew w z)‖ := by
    intro w
    let rowConst : ZMod p :=
      -(dotV ((S + T (h₀ + w.1)) c) c / 2 + dotV (b + L (h₀ + w.1)) c) +
      (24 : ZMod p)⁻¹ * dotV (T w.1 w.1) w.1 + (8 : ZMod p)⁻¹ * dotV (M0 w.1) w.1
    have hterm_eq : ∀ z : X,
        F (h₀ + w.1) (c + z.1) =
          eChar p rowConst *
            (H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
              eChar p (-Λskew w z)) := by
      intro z
      dsimp only [F, H₁, H₂]
      have ha1 : (c + z.1) + (2 : ZMod p)⁻¹ • (h₀ + w.1) =
          c' + (z + (2 : ZMod p)⁻¹ • w).1 := by
        simp only [c', Submodule.coe_add, SetLike.val_smul, smul_add]; abel
      have ha2 : (c + z.1) - (2 : ZMod p)⁻¹ • (h₀ + w.1) =
          c'' + (z - (2 : ZMod p)⁻¹ • w).1 := by
        simp only [c'', Submodule.coe_sub, SetLike.val_smul, smul_add]; abel
      rw [ha1, ha2, star_mul', star_eChar, neg_neg]
      have hphase :
          -(dotV ((S + T (h₀ + w.1)) (c + z.1)) (c + z.1) / 2 +
            dotV (b + L (h₀ + w.1)) (c + z.1)) =
          rowConst + (-P1 (z + (2 : ZMod p)⁻¹ • w)) + P2 (z - (2 : ZMod p)⁻¹ • w) + (-Λskew w z) :=
        step3_phase_identity hp n S T b L hM X hXsym h₀ c Λsym Λskew hΛsplit hΛsym_sym w z
      rw [hphase, eChar_add, eChar_add, eChar_add]
      ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    rw [mul_left_comm, norm_mul, norm_eChar, one_mul]
  obtain ⟨ξ₀, hξ₀⟩ := two_function_skew_bound hp H₁ H₂ hH₁_bdd hH₂_bdd Λskew hΛskew_skew
  have hK_eq_ge : J ≤ (Fintype.card X : ℝ)⁻¹ * ∑ w : X,
      ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
        H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
          eChar p (-Λskew w z)‖ ^ 2 := by
    change J ≤ _ at hJ_le_K
    simpa only [hnorm_eq] using hJ_le_K
  have hJ2_le_hat : J ^ 2 ≤ ‖hatF H₁ ξ₀‖ := by
    have hJ4_le : (J ^ 2) ^ 2 ≤ ‖hatF H₁ ξ₀‖ ^ 2 := by
      calc (J ^ 2) ^ 2 = J ^ 3 * J := by ring
        _ ≤ J ^ 3 * 1 := mul_le_mul_of_nonneg_left hJle1 (pow_nonneg hJnonneg 3)
        _ = J ^ 3 := mul_one _
        _ ≤ ((Fintype.card X : ℝ)⁻¹ * ∑ w : X,
              ‖((Fintype.card X : ℂ)⁻¹) * ∑ z : X,
                H₁ (z + (2 : ZMod p)⁻¹ • w) * star (H₂ (z - (2 : ZMod p)⁻¹ • w)) *
                  eChar p (-Λskew w z)‖ ^ 2) ^ 3 := pow_le_pow_left₀ hJnonneg hK_eq_ge 3
        _ ≤ ‖hatF H₁ ξ₀‖ ^ 2 := hξ₀
    nlinarith [norm_nonneg (hatF H₁ ξ₀), sq_nonneg J]
  obtain ⟨ψ₀, hψ₀_deg, hψ₀_eq⟩ := step3_extend_poly n f T M0 X Λsym ℓ0 ξ₀ c'
  refine ⟨c', ψ₀, hψ₀_deg, ?_⟩
  have hhat_eq : hatF H₁ ξ₀ =
      ((Fintype.card X : ℂ)⁻¹) *
        ∑ z : X, f (c' + z.1) * eChar p (-MvPolynomial.eval (c' + z.1) ψ₀) := hψ₀_eq
  rw [← hhat_eq]
  exact hJ2_le_hat

private lemma u4_integration_proof (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ)
    (f : VSpace p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : VSpace p n →ₗ[ZMod p] VSpace p n)
    (T : VSpace p n →ₗ[ZMod p] (VSpace p n →ₗ[ZMod p] VSpace p n))
    (b : VSpace p n)
    (L : VSpace p n →ₗ[ZMod p] VSpace p n)
    (hM : ∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x) :
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
      ((∑ h : VSpace p n,
          ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n,
            f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
            eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖ ^ 2) /
        ((p : ℝ) ^ n)) ^ 216 ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ := by
  set N : ℝ := (p : ℝ) ^ n
  have hNpos : (0 : ℝ) < N := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  have hcardV : Fintype.card (VSpace p n) = p ^ n := by simp [VSpace, ZMod.card]
  have hcardVr : (Fintype.card (VSpace p n) : ℝ) = N := by dsimp only [N]; exact_mod_cast hcardV
  let a : VSpace p n → ℂ := fun h => ((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n,
    f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
    eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))
  set J : ℝ := (∑ h : VSpace p n, ‖a h‖ ^ 2) / N
  have hJnonneg : 0 ≤ J := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hNpos.le
  by_cases hJ0 : J = 0
  · refine ⟨0, by simp, ?_⟩
    rw [hJ0, zero_pow (by norm_num)]
    exact norm_nonneg _
  · have hJpos : 0 < J := lt_of_le_of_ne hJnonneg (Ne.symm hJ0)
    have hJle1 : J ≤ 1 := by
      have ha_le : ∀ h : VSpace p n, ‖a h‖ ≤ 1 := by
        intro h
        dsimp only [a]
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        calc N⁻¹ * ‖∑ x : VSpace p n, f (x + (2 : ZMod p)⁻¹ • h) *
                star (f (x - (2 : ZMod p)⁻¹ • h)) *
                eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖
            ≤ N⁻¹ * ∑ x : VSpace p n, ‖f (x + (2 : ZMod p)⁻¹ • h) *
                star (f (x - (2 : ZMod p)⁻¹ • h)) *
                eChar p (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))‖ := by
              gcongr; exact norm_sum_le _ _
          _ ≤ N⁻¹ * ∑ _x : VSpace p n, (1 : ℝ) := by
              gcongr with x _
              rw [norm_mul, norm_mul, norm_star, norm_eChar, mul_one]
              calc ‖f (x + (2 : ZMod p)⁻¹ • h)‖ * ‖f (x - (2 : ZMod p)⁻¹ • h)‖
                  ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardVr,
                inv_mul_cancel₀ hNpos.ne']
      have hsum : ∑ h : VSpace p n, ‖a h‖ ^ 2 ≤ N := by
        calc ∑ h : VSpace p n, ‖a h‖ ^ 2 ≤ ∑ _h : VSpace p n, (1 : ℝ) :=
              Finset.sum_le_sum (fun h _ => by have := ha_le h; nlinarith [norm_nonneg (a h)])
          _ = N := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardVr]
      exact (div_le_one hNpos).mpr hsum
    have hZ := step1_bias_bound hp n f hf S T b L hM
    obtain ⟨X, hXsym, hXcod⟩ := lampert_subspace hp (buildPhi T) hJpos hJle1 hZ
    obtain ⟨c', ψ₀, hψ₀_deg, hψ₀_cor⟩ := step3_coset_integration hp n f hf S T b L hM X hXsym
    obtain ⟨γ, hγ⟩ := step5_lift_to_V n X c'
      (fun x => f x * eChar p (-MvPolynomial.eval x ψ₀))
    let ψ_lin : MvPolynomial (Fin n) (ZMod p) :=
      ∑ i : Fin n, MvPolynomial.C (γ i) * MvPolynomial.X i
    let ψ : MvPolynomial (Fin n) (ZMod p) := ψ₀ - ψ_lin
    have hψ_deg : ψ.totalDegree ≤ 3 := by
      have hlin_deg : ψ_lin.totalDegree ≤ 3 := by
        refine totalDegree_sum_le _ _ 3 (fun i _ => ?_)
        calc (MvPolynomial.C (γ i) * MvPolynomial.X i).totalDegree
            ≤ (MvPolynomial.C (γ i)).totalDegree + (MvPolynomial.X i).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
          _ ≤ 3 := by omega
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hψ₀_deg hlin_deg)
    have hψ_eval : ∀ x : VSpace p n, MvPolynomial.eval x ψ = MvPolynomial.eval x ψ₀ - dotV γ x := by
      intro x
      simp only [ψ, ψ_lin, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        dotV]
    refine ⟨ψ, hψ_deg, ?_⟩
    have hsum_eq :
        ∑ x : VSpace p n, f x * eChar p (-MvPolynomial.eval x ψ₀) * eChar p (dotV γ x) =
        ∑ x : VSpace p n, f x * ZMod.stdAddChar (-MvPolynomial.eval x ψ) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [mul_assoc, ← eChar_add, hψ_eval x]
      have hph : -MvPolynomial.eval x ψ₀ + dotV γ x = -(MvPolynomial.eval x ψ₀ - dotV γ x) := by
        ring
      rw [hph]
      rfl
    rw [hsum_eq] at hγ
    have h72 : J ^ 72 ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, f x * ZMod.stdAddChar (-MvPolynomial.eval x ψ)‖ := by
      calc J ^ 72 = J ^ 70 * J ^ 2 := by ring
        _ ≤ J ^ 70 * ‖((Fintype.card X : ℂ)⁻¹) *
              ∑ z : X, f (c' + z.1) * eChar p (-MvPolynomial.eval (c' + z.1) ψ₀)‖ :=
            mul_le_mul_of_nonneg_left hψ₀_cor (pow_nonneg hJnonneg 70)
        _ ≤ J ^ 70 * ((p : ℝ) ^ codim X *
              ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, f x * ZMod.stdAddChar (-MvPolynomial.eval x ψ)‖) :=
            mul_le_mul_of_nonneg_left hγ (pow_nonneg hJnonneg 70)
        _ = ((p : ℝ) ^ codim X * J ^ 70) *
              ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, f x * ZMod.stdAddChar (-MvPolynomial.eval x ψ)‖ := by
            ring
        _ ≤ 1 * ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, f x * ZMod.stdAddChar (-MvPolynomial.eval x ψ)‖ :=
            mul_le_mul_of_nonneg_right hXcod (norm_nonneg _)
        _ = ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, f x * ZMod.stdAddChar (-MvPolynomial.eval x ψ)‖ :=
            one_mul _
    have h216 : J ^ 216 ≤ J ^ 72 := pow_le_pow_of_le_one hJnonneg hJle1 (by norm_num)
    exact h216.trans h72

end U4Int

theorem Conjectures.BenGreen.U4Integration : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    let dot := fun (a x : V) => ∑ i, a i * x i
    let e := fun z : ZMod p => (ZMod.stdAddChar z : ℂ)
    ∀ (S : V →ₗ[ZMod p] V) (T : V →ₗ[ZMod p] (V →ₗ[ZMod p] V)) (b : V) (L : V →ₗ[ZMod p] V),
    let M := fun h => S + T h
    (∀ h x y, dot (M h x) y = dot (M h y) x) →
    let a := fun h : V => ((p : ℂ)^n)⁻¹ * ∑ x : V,
      f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
      e (-(dot (M h x) x / 2 + dot (b + L h) x))
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
    ((∑ h : V, ‖a h‖^2) / N)^216 ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  intro p _ hp n V N f hf dot e S T b L M hM a
  exact U4Int.u4_integration_proof p hp n f hf S T b L hM
