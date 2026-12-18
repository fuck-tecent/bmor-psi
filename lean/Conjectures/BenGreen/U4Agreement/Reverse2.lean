import Mathlib
import Conjectures.BenGreen.U4Agreement.Common
import Conjectures.BenGreen.U4Agreement.Forward
import Conjectures.BenGreen.U4Agreement.Reverse1A
import Conjectures.BenGreen.U4Agreement.Reverse1B

namespace Conjectures.BenGreen.U4AgreementAux

open scoped BigOperators Classical
open Finset

/-! ## Section 6: Reverse Part 2 (weighted agreement → trilinear symmetry → cubic twist → `inv₂`) -/

section ReversePart2

variable {p : ℕ} [Fact p.Prime]

abbrev Trilin (p n : ℕ) :=
  (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p

private lemma dot_smul_l {n : ℕ} (c : ZMod p) (u v : Fin n → ZMod p) :
    dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private lemma dot_smul_r {n : ℕ} (c : ZMod p) (u v : Fin n → ZMod p) :
    dot u (c • v) = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

noncomputable def trilinSub {n : ℕ} (A B : Trilin p n) : Trilin p n :=
  A + (-1 : ZMod p) • B

private lemma trilinSub_apply {n : ℕ} (A B : Trilin p n) (x y z : Fin n → ZMod p) :
    trilinSub A B x y z = A x y z - B x y z := by
  change A x y z + (-1 : ZMod p) * B x y z = A x y z - B x y z
  ring

/-- One-step Cauchy-Schwarz elimination of an `h`-independent unit phase `c` and `F x`. -/
lemma cs_elim_g1 (n : ℕ) (F : (Fin n → ZMod p) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (c : ℂ) (hc : ‖c‖ ≤ 1) (ψ : (Fin n → ZMod p) → ℂ) :
    ‖((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : Fin n → ZMod p, ∑ h : Fin n → ZMod p, g1 h F x * c * ψ h‖ ^ 2 ≤
      (((p : ℂ) ^ (3 * n))⁻¹ * ∑ h' : Fin n → ZMod p, ∑ y : Fin n → ZMod p, ∑ k : Fin n → ZMod p,
        g1 k F y * (ψ (h' + k) * star (ψ h'))).re := by
  let G := Fin n → ZMod p
  let inner : G → ℂ := fun x => ((p : ℂ) ^ n)⁻¹ * ∑ h : G, star (F (x + h)) * ψ h
  have hfact : ((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : G, ∑ h : G, g1 h F x * c * ψ h =
      ((p : ℂ) ^ n)⁻¹ * ∑ x : G, (F x * c) * inner x := by
    have hpow : ((p : ℂ) ^ (2 * n))⁻¹ = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ := by
      rw [← mul_inv, ← pow_add]; congr 2; omega
    rw [hpow, mul_assoc]
    apply congrArg (HMul.hMul _)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [inner]
    rw [← mul_assoc, mul_comm (F x * c), mul_assoc]
    apply congrArg (HMul.hMul _)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp only [g1]; ring
  have hle1 : ‖((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : G, ∑ h : G, g1 h F x * c * ψ h‖ ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ x : G, ‖inner x‖ := by
    rw [hfact, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (p_pow_pos n)))
    calc ‖∑ x : G, (F x * c) * inner x‖
        ≤ ∑ x : G, ‖(F x * c) * inner x‖ := norm_sum_le _ _
      _ ≤ ∑ x : G, ‖inner x‖ := Finset.sum_le_sum (fun x _ => by
          rw [norm_mul, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hF x) hc))
  have hcs : ‖((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : G, ∑ h : G, g1 h F x * c * ψ h‖ ^ 2 ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ x : G, ‖inner x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2
    have hav := avg_sq_le (fun x : G => ‖inner x‖)
    have hcard : (Fintype.card G : ℝ) = (p : ℝ) ^ n := by exact_mod_cast card_vec (p := p) n
    rw [hcard] at hav
    exact le_trans hsq hav
  refine le_trans hcs (le_of_eq ?_)
  have hinner_sq : ∀ x : G, ‖inner x‖ ^ 2 =
      ((p : ℝ) ^ (2 * n))⁻¹ *
        (∑ h : G, ∑ h' : G, star (F (x + h)) * F (x + h') * (ψ h * star (ψ h'))).re := by
    intro x
    dsimp only [inner]
    rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul, mul_comm n 2]
    apply congrArg (HMul.hMul _)
    rw [norm_sq_sum_eq_re]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun h' _ => ?_))
    simp only [star_mul', star_star]; ring
  simp_rw [hinner_sq, ← Finset.mul_sum]
  rw [← mul_assoc, ← mul_inv, ← pow_add, show n + 2 * n = 3 * n by omega, ← Complex.re_sum]
  have hcast : ((p : ℂ) ^ (3 * n))⁻¹ = ↑(((p : ℝ) ^ (3 * n))⁻¹) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul]
  apply congrArg (HMul.hMul _)
  apply congrArg Complex.re
  -- Reindex (x, h, h') ↔ (h', y, k) with y = x + h', k = h - h'
  let e3 : (G × G × G) ≃ (G × G × G) :=
    { toFun := fun t => (t.2.2, t.1 + t.2.2, t.2.1 - t.2.2)
      invFun := fun s => (s.2.1 - s.1, s.1 + s.2.2, s.1)
      left_inv := fun ⟨x, h, h'⟩ => by
        dsimp only; refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> abel_nf
      right_inv := fun ⟨h', y, k⟩ => by
        dsimp only; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> abel_nf }
  have hL : ∑ x : G, ∑ h : G, ∑ h' : G, star (F (x + h)) * F (x + h') * (ψ h * star (ψ h')) =
      ∑ t : G × G × G, star (F (t.1 + t.2.1)) * F (t.1 + t.2.2) * (ψ t.2.1 * star (ψ t.2.2)) := by
    simp only [Fintype.sum_prod_type]
  have hR : ∑ h' : G, ∑ y : G, ∑ k : G, g1 k F y * (ψ (h' + k) * star (ψ h')) =
      ∑ s : G × G × G, g1 s.2.2 F s.2.1 * (ψ (s.1 + s.2.2) * star (ψ s.1)) := by
    simp only [Fintype.sum_prod_type]
  rw [hL, hR]
  refine Fintype.sum_equiv e3 _ _ (fun ⟨x, h, h'⟩ => ?_)
  change star (F (x + h)) * F (x + h') * (ψ h * star (ψ h')) =
    F (x + h') * star (F (x + h' + (h - h'))) * (ψ (h' + (h - h')) * star (ψ h'))
  have e1 : x + h' + (h - h') = x + h := by abel_nf
  have e2 : h' + (h - h') = h := by abel_nf
  rw [e1, e2]; ring

/-- Two Cauchy-Schwarz steps convert weighted quadratic agreement into trilinear `U^3`-derivative correlation. -/
lemma weighted_agreement_to_trilinear (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (Q : Fin n → MvPolynomial (Fin (n + n)) (ZMod p)) (hQ : ∀ i, (Q i).totalDegree ≤ 2)
    (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ ((p : ℝ) ^ (2 * n))⁻¹ *
      ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i))) :
    ∃ T : Trilin p n,
      γ ^ 4 ≤ ‖((p : ℂ) ^ (4 * n))⁻¹ *
        ∑ x : Fin n → ZMod p, ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
          g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (T h₁ h₂ h₃)‖ := by
  let G := Fin n → ZMod p
  obtain ⟨R₁, R₂, B, hQ_split⟩ := decompose_quad_hh n Q hQ
  -- Construct trilinear form T(h₁, h₂, h₃) = -dot (B h₁ h₂) h₃
  let T : Trilin p n :=
    { toFun := fun h₁ =>
        { toFun := fun h₂ =>
            { toFun := fun h₃ => -(dot (B h₁ h₂) h₃)
              map_add' := fun u v => by rw [dot_add_right, neg_add]
              map_smul' := fun c u => by simp [dot_smul_r] }
          map_add' := fun u v => by
            apply LinearMap.ext; intro h₃
            change -(dot (B h₁ (u + v)) h₃) = -(dot (B h₁ u) h₃) + -(dot (B h₁ v) h₃)
            rw [map_add, dot_add_left, neg_add]
          map_smul' := fun c u => by
            apply LinearMap.ext; intro h₃
            change -(dot (B h₁ (c • u)) h₃) = c * -(dot (B h₁ u) h₃)
            rw [map_smul, dot_smul_l]; ring }
      map_add' := fun u v => by
        apply LinearMap.ext; intro h₂; apply LinearMap.ext; intro h₃
        change -(dot ((B (u + v)) h₂) h₃) = -(dot (B u h₂) h₃) + -(dot (B v h₂) h₃)
        rw [map_add, LinearMap.add_apply, dot_add_left, neg_add]
      map_smul' := fun c u => by
        apply LinearMap.ext; intro h₂; apply LinearMap.ext; intro h₃
        change -(dot ((B (c • u)) h₂) h₃) = c * -(dot (B u h₂) h₃)
        rw [map_smul, LinearMap.smul_apply, dot_smul_l]; ring }
  refine ⟨T, ?_⟩
  let γ₀ : ℝ := ((p : ℝ) ^ (2 * n))⁻¹ *
    ∑ h₁ : G, ∑ h₂ : G, wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i))
  have hγ₀_nonneg : 0 ≤ γ₀ := le_trans hγ0 hγ
  -- Step 1: Express γ₀ as average over (h₁, h₃) of an inner (x, h₂) sum
  have hγ₀_eq : ((γ₀ : ℝ) : ℂ) = ((p : ℂ) ^ (2 * n))⁻¹ * ∑ h₁ : G, ∑ h₃ : G,
      (((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : G, ∑ h₂ : G,
        g1 h₂ (g2 h₁ h₃ f) x * (ZMod.stdAddChar (-(dot (R₁ h₁) h₃)) : ℂ) *
          (ZMod.stdAddChar (-(dot (R₂ h₂) h₃) + T h₁ h₂ h₃) : ℂ)) := by
    simp only [γ₀]
    push_cast
    simp_rw [wWeight_eq_g3, ← Finset.mul_sum]
    have hpull_L : ((p : ℂ) ^ (2 * n))⁻¹ *
        (((p : ℂ) ^ (2 * n))⁻¹ * ∑ h₁ : G, ∑ h₂ : G, ∑ x : G, ∑ h₃ : G,
          g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (-(dot (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) h₃))) =
        ((p : ℂ) ^ (2 * n))⁻¹ * ((p : ℂ) ^ (2 * n))⁻¹ *
          ∑ h₁ : G, ∑ h₃ : G, ∑ x : G, ∑ h₂ : G,
            g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (-(dot (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) h₃)) := by
      rw [← mul_assoc]
      apply congrArg (HMul.hMul _)
      refine Finset.sum_congr rfl (fun h₁ _ => ?_)
      calc ∑ h₂ : G, ∑ x : G, ∑ h₃ : G,
            g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (-(dot (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) h₃))
          = ∑ x : G, ∑ h₂ : G, ∑ h₃ : G, _ := Finset.sum_comm
        _ = ∑ x : G, ∑ h₃ : G, ∑ h₂ : G, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ h₃ : G, ∑ x : G, ∑ h₂ : G, _ := Finset.sum_comm
    rw [hpull_L, mul_assoc]
    apply congrArg (HMul.hMul _)
    apply congrArg (HMul.hMul _)
    refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₃ _ => ?_))
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₂ _ => ?_))
    have hg3 : g3 h₁ h₂ h₃ f x = g1 h₂ (g2 h₁ h₃ f) x := by
      change g1 h₁ (g1 h₂ (g1 h₃ f)) x = g1 h₂ (g1 h₁ (g1 h₃ f)) x
      exact g1_comm h₁ h₂ (g1 h₃ f) x
    rw [hg3, mul_assoc]
    apply congrArg (HMul.hMul _)
    rw [← stdAddChar_add, hQ_split h₁ h₂]
    apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, dot_add_left]
    ring
  -- Step 2: Cauchy-Schwarz over (h₁, h₃) + cs_elim_g1 kills R₁
  let S2 : G → ℂ := fun h₂' =>
    ((p : ℂ) ^ (4 * n))⁻¹ * ∑ h₁ : G, ∑ h₃ : G, ∑ y : G, ∑ k₂ : G,
      g3 h₁ k₂ h₃ f y *
        (ZMod.stdAddChar (-(dot (R₂ (h₂' + k₂) - R₂ h₂') h₃) + T h₁ k₂ h₃) : ℂ)
  have hstep1 : γ₀ ^ 2 ≤ ((p : ℝ) ^ n)⁻¹ * ∑ h₂' : G, (S2 h₂').re := by
    let inner1 : G × G → ℂ := fun p13 =>
      ((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : G, ∑ h₂ : G,
        g1 h₂ (g2 p13.1 p13.2 f) x * (ZMod.stdAddChar (-(dot (R₁ p13.1) p13.2)) : ℂ) *
          (ZMod.stdAddChar (-(dot (R₂ h₂) p13.2) + T p13.1 h₂ p13.2) : ℂ)
    have hγ_le : γ₀ ≤ ((p : ℝ) ^ (2 * n))⁻¹ * ∑ p13 : G × G, ‖inner1 p13‖ := by
      have habs : γ₀ = ‖((γ₀ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hγ₀_nonneg]
      rw [habs, hγ₀_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (p_pow_pos (2 * n))))
      have hpair : ∑ h₁ : G, ∑ h₃ : G, inner1 (h₁, h₃) = ∑ p13 : G × G, inner1 p13 :=
        (Fintype.sum_prod_type inner1).symm
      change ‖∑ h₁ : G, ∑ h₃ : G, inner1 (h₁, h₃)‖ ≤ _
      rw [hpair]
      exact norm_sum_le _ _
    have hcs1 : γ₀ ^ 2 ≤ ((p : ℝ) ^ (2 * n))⁻¹ * ∑ p13 : G × G, ‖inner1 p13‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ hγ₀_nonneg hγ_le 2
      have hav := avg_sq_le (fun p13 : G × G => ‖inner1 p13‖)
      have hcard : (Fintype.card (G × G) : ℝ) = (p : ℝ) ^ (2 * n) := by
        simp [G, Fintype.card_prod, ← pow_add, two_mul]
      rw [hcard] at hav
      exact le_trans hsq hav
    have hcs_in : ∀ p13 : G × G, ‖inner1 p13‖ ^ 2 ≤
        (((p : ℂ) ^ (3 * n))⁻¹ * ∑ h₂' : G, ∑ y : G, ∑ k₂ : G,
          g3 p13.1 k₂ p13.2 f y *
            (ZMod.stdAddChar (-(dot (R₂ (h₂' + k₂) - R₂ h₂') p13.2) + T p13.1 k₂ p13.2) : ℂ)).re := by
      intro ⟨h₁, h₃⟩
      have hbound := cs_elim_g1 n (g2 h₁ h₃ f) (norm_g2_le h₁ h₃ f hf)
        (ZMod.stdAddChar (-(dot (R₁ h₁) h₃))) (le_of_eq (norm_stdAddChar _))
        (fun h₂ => (ZMod.stdAddChar (-(dot (R₂ h₂) h₃) + T h₁ h₂ h₃) : ℂ))
      refine le_trans hbound (le_of_eq ?_)
      apply congrArg Complex.re
      apply congrArg (HMul.hMul _)
      refine Finset.sum_congr rfl (fun h₂' _ => Finset.sum_congr rfl (fun y _ =>
        Finset.sum_congr rfl (fun k₂ _ => ?_)))
      have hg3 : g1 k₂ (g2 h₁ h₃ f) y = g3 h₁ k₂ h₃ f y :=
        (g1_comm h₁ k₂ (g1 h₃ f) y).symm
      rw [hg3]
      apply congrArg (HMul.hMul _)
      rw [star_stdAddChar, ← stdAddChar_add]
      apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
      have hT : (T h₁) (h₂' + k₂) h₃ - (T h₁) h₂' h₃ = (T h₁) k₂ h₃ := by
        rw [map_add, LinearMap.add_apply]; ring
      rw [dot_sub_left]
      linear_combination hT
    have hle2 : ((p : ℝ) ^ (2 * n))⁻¹ * ∑ p13 : G × G, ‖inner1 p13‖ ^ 2 ≤
        ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : G, ∑ h₃ : G,
          (((p : ℂ) ^ (3 * n))⁻¹ * ∑ h₂' : G, ∑ y : G, ∑ k₂ : G,
            g3 h₁ k₂ h₃ f y *
              (ZMod.stdAddChar (-(dot (R₂ (h₂' + k₂) - R₂ h₂') h₃) + T h₁ k₂ h₃) : ℂ)).re := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (p_pow_pos (2 * n))))
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum (fun h₁ _ => Finset.sum_le_sum (fun h₃ _ => hcs_in (h₁, h₃)))
    refine le_trans (le_trans hcs1 hle2) (le_of_eq ?_)
    have hcast3 : ((p : ℂ) ^ (3 * n))⁻¹ = ↑(((p : ℝ) ^ (3 * n))⁻¹) := by push_cast; rfl
    have hcast4 : ((p : ℂ) ^ (4 * n))⁻¹ = ↑(((p : ℝ) ^ (4 * n))⁻¹) := by push_cast; rfl
    simp_rw [hcast3, Complex.re_ofReal_mul, ← Finset.mul_sum]
    simp_rw [S2, hcast4, Complex.re_ofReal_mul, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_assoc]
    have hpow : ((p : ℝ) ^ (2 * n))⁻¹ * ((p : ℝ) ^ (3 * n))⁻¹ =
        ((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ (4 * n))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]; congr 2; omega
    rw [hpow]
    apply congrArg (HMul.hMul _)
    simp_rw [← Complex.re_sum]
    apply congrArg Complex.re
    calc ∑ h₁ : G, ∑ h₃ : G, ∑ h₂' : G, ∑ y : G, ∑ k₂ : G,
          g3 h₁ k₂ h₃ f y * (ZMod.stdAddChar (-(dot (R₂ (h₂' + k₂) - R₂ h₂') h₃) + T h₁ k₂ h₃) : ℂ)
        = ∑ h₁ : G, ∑ h₂' : G, ∑ h₃ : G, ∑ y : G, ∑ k₂ : G, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h₂' : G, ∑ h₁ : G, ∑ h₃ : G, ∑ y : G, ∑ k₂ : G, _ := Finset.sum_comm
  -- Pick h₂' maximizing (S2 h₂').re
  have hneG : (Finset.univ : Finset G).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨h₂', _, hh₂'_max⟩ := Finset.exists_max_image (Finset.univ : Finset G) (fun h => (S2 h).re) hneG
  have hγ2_le : γ₀ ^ 2 ≤ ‖S2 h₂'‖ := by
    have havg : ((p : ℝ) ^ n)⁻¹ * ∑ h : G, (S2 h).re ≤ (S2 h₂').re := by
      calc ((p : ℝ) ^ n)⁻¹ * ∑ h : G, (S2 h).re
          ≤ ((p : ℝ) ^ n)⁻¹ * ∑ _h : G, (S2 h₂').re :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun h _ => hh₂'_max h (Finset.mem_univ h)))
              (inv_nonneg.mpr (le_of_lt (p_pow_pos n)))
        _ = (S2 h₂').re := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G, card_vec, Nat.cast_pow,
              ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (p_pow_pos n)), one_mul]
    exact le_trans hstep1 (le_trans havg (Complex.re_le_norm _))
  -- Step 3: Second Cauchy-Schwarz over (k₂, h₃) kills R₂'(k₂) := R₂ (h₂' + k₂) - R₂ h₂'
  let R₂' : G → G := fun k₂ => R₂ (h₂' + k₂) - R₂ h₂'
  let inner2 : G × G → ℂ := fun p23 =>
    ((p : ℂ) ^ (2 * n))⁻¹ * ∑ y : G, ∑ h₁ : G,
      g1 h₁ (g2 p23.1 p23.2 f) y * (ZMod.stdAddChar (-(dot (R₂' p23.1) p23.2)) : ℂ) *
        (ZMod.stdAddChar (T h₁ p23.1 p23.2) : ℂ)
  have hS2_eq : S2 h₂' = ((p : ℂ) ^ (2 * n))⁻¹ * ∑ p23 : G × G, inner2 p23 := by
    dsimp only [S2, inner2]
    rw [Fintype.sum_prod_type]
    have hpow : ((p : ℂ) ^ (4 * n))⁻¹ = ((p : ℂ) ^ (2 * n))⁻¹ * ((p : ℂ) ^ (2 * n))⁻¹ := by
      rw [← mul_inv, ← pow_add]; congr 2; omega
    rw [hpow, mul_assoc]
    apply congrArg (HMul.hMul _)
    have hswap : ∑ h₁ : G, ∑ h₃ : G, ∑ y : G, ∑ k₂ : G,
          g3 h₁ k₂ h₃ f y * (ZMod.stdAddChar (-(dot (R₂' k₂) h₃) + T h₁ k₂ h₃) : ℂ) =
        ∑ k₂ : G, ∑ h₃ : G, ∑ y : G, ∑ h₁ : G,
          g3 h₁ k₂ h₃ f y * (ZMod.stdAddChar (-(dot (R₂' k₂) h₃) + T h₁ k₂ h₃) : ℂ) := by
      calc ∑ h₁ : G, ∑ h₃ : G, ∑ y : G, ∑ k₂ : G,
            g3 h₁ k₂ h₃ f y * (ZMod.stdAddChar (-(dot (R₂' k₂) h₃) + T h₁ k₂ h₃) : ℂ)
          = ∑ h₁ : G, ∑ h₃ : G, ∑ k₂ : G, ∑ y : G, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ h₁ : G, ∑ k₂ : G, ∑ h₃ : G, ∑ y : G, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ k₂ : G, ∑ h₁ : G, ∑ h₃ : G, ∑ y : G, _ := Finset.sum_comm
        _ = ∑ k₂ : G, ∑ h₃ : G, ∑ h₁ : G, ∑ y : G, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ k₂ : G, ∑ h₃ : G, ∑ y : G, ∑ h₁ : G, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    change ((p : ℂ) ^ (2 * n))⁻¹ * ∑ h₁ : G, ∑ h₃ : G, ∑ y : G, ∑ k₂ : G,
        g3 h₁ k₂ h₃ f y * (ZMod.stdAddChar (-(dot (R₂' k₂) h₃) + T h₁ k₂ h₃) : ℂ) = _
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h₃ _ => ?_)
    apply congrArg (HMul.hMul _)
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun h₁ _ => ?_))
    rw [mul_assoc]
    have hg3 : g3 h₁ k₂ h₃ f y = g1 h₁ (g2 k₂ h₃ f) y := rfl
    rw [hg3]
    apply congrArg (HMul.hMul _)
    exact stdAddChar_add (-(dot (R₂' k₂) h₃)) (T h₁ k₂ h₃)
  have hγ4_le : γ₀ ^ 4 ≤
      (((p : ℂ) ^ (4 * n))⁻¹ * ∑ x : G, ∑ k₁ : G, ∑ k₂ : G, ∑ h₃ : G,
        g3 k₁ k₂ h₃ f x * ZMod.stdAddChar (T k₁ k₂ h₃)).re := by
    have hnorm_le : ‖S2 h₂'‖ ≤ ((p : ℝ) ^ (2 * n))⁻¹ * ∑ p23 : G × G, ‖inner2 p23‖ := by
      rw [hS2_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt (p_pow_pos (2 * n))))
    have hcs2 : γ₀ ^ 4 ≤ ((p : ℝ) ^ (2 * n))⁻¹ * ∑ p23 : G × G, ‖inner2 p23‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (sq_nonneg _) (le_trans hγ2_le hnorm_le) 2
      rw [show (γ₀ ^ 2) ^ 2 = γ₀ ^ 4 by ring] at hsq
      have hav := avg_sq_le (fun p23 : G × G => ‖inner2 p23‖)
      have hcard : (Fintype.card (G × G) : ℝ) = (p : ℝ) ^ (2 * n) := by
        simp [G, Fintype.card_prod, ← pow_add, two_mul]
      rw [hcard] at hav
      exact le_trans hsq hav
    have hcs_in2 : ∀ p23 : G × G, ‖inner2 p23‖ ^ 2 ≤
        (((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : G, ∑ k₁ : G,
          g3 k₁ p23.1 p23.2 f x * (ZMod.stdAddChar (T k₁ p23.1 p23.2) : ℂ)).re := by
      intro ⟨k₂, h₃⟩
      have hbound := cs_elim_g1 n (g2 k₂ h₃ f) (norm_g2_le k₂ h₃ f hf)
        (ZMod.stdAddChar (-(dot (R₂' k₂) h₃))) (le_of_eq (norm_stdAddChar _))
        (fun h₁ => (ZMod.stdAddChar (T h₁ k₂ h₃) : ℂ))
      refine le_trans hbound (le_of_eq ?_)
      apply congrArg Complex.re
      have hterm : ∀ h₁' x k₁ : G,
          g1 k₁ (g2 k₂ h₃ f) x * ((ZMod.stdAddChar (T (h₁' + k₁) k₂ h₃) : ℂ) *
            star (ZMod.stdAddChar (T h₁' k₂ h₃) : ℂ)) =
          g3 k₁ k₂ h₃ f x * (ZMod.stdAddChar (T k₁ k₂ h₃) : ℂ) := by
        intro h₁' x k₁
        apply congrArg (HMul.hMul _)
        rw [star_stdAddChar, ← stdAddChar_add]
        apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply]; ring
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_vec, Nat.cast_pow, ← mul_assoc]
      have hfac : ((p : ℂ) ^ (3 * n))⁻¹ * (p : ℂ) ^ n = ((p : ℂ) ^ (2 * n))⁻¹ := by
        have h3 : (p : ℂ) ^ (3 * n) = (p : ℂ) ^ n * (p : ℂ) ^ (2 * n) := by
          rw [← pow_add]; congr 1; omega
        rw [h3]
        field_simp [p_pow_ne_zero_C (p := p) n, p_pow_ne_zero_C (p := p) (2 * n)]
      rw [hfac]
    have hle3 : ((p : ℝ) ^ (2 * n))⁻¹ * ∑ p23 : G × G, ‖inner2 p23‖ ^ 2 ≤
        ((p : ℝ) ^ (2 * n))⁻¹ * ∑ k₂ : G, ∑ h₃ : G,
          (((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : G, ∑ k₁ : G,
            g3 k₁ k₂ h₃ f x * (ZMod.stdAddChar (T k₁ k₂ h₃) : ℂ)).re := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (p_pow_pos (2 * n))))
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum (fun k₂ _ => Finset.sum_le_sum (fun h₃ _ => hcs_in2 (k₂, h₃)))
    refine le_trans (le_trans hcs2 hle3) (le_of_eq ?_)
    have hcast2 : ((p : ℂ) ^ (2 * n))⁻¹ = ↑(((p : ℝ) ^ (2 * n))⁻¹) := by push_cast; rfl
    have hcast4 : ((p : ℂ) ^ (4 * n))⁻¹ = ↑(((p : ℝ) ^ (4 * n))⁻¹) := by push_cast; rfl
    simp_rw [hcast2, Complex.re_ofReal_mul, ← Finset.mul_sum]
    rw [hcast4, Complex.re_ofReal_mul, ← mul_assoc]
    have hpow : ((p : ℝ) ^ (2 * n))⁻¹ * ((p : ℝ) ^ (2 * n))⁻¹ = ((p : ℝ) ^ (4 * n))⁻¹ := by
      rw [← mul_inv, ← pow_add]; congr 2; omega
    rw [hpow]
    apply congrArg (HMul.hMul _)
    simp_rw [← Complex.re_sum]
    apply congrArg Complex.re
    calc ∑ k₂ : G, ∑ h₃ : G, ∑ x : G, ∑ k₁ : G, g3 k₁ k₂ h₃ f x * ZMod.stdAddChar (T k₁ k₂ h₃)
        = ∑ k₂ : G, ∑ x : G, ∑ h₃ : G, ∑ k₁ : G, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x : G, ∑ k₂ : G, ∑ h₃ : G, ∑ k₁ : G, _ := Finset.sum_comm
      _ = ∑ x : G, ∑ k₂ : G, ∑ k₁ : G, ∑ h₃ : G, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ x : G, ∑ k₁ : G, ∑ k₂ : G, ∑ h₃ : G, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  exact le_trans (pow_le_pow_left₀ hγ0 hγ 4) (le_trans hγ4_le (Complex.re_le_norm _))

/-- 6-line Bilinear Symmetry Lemma:
    `‖𝔼_{x, h₁, h₂} g2 h₁ h₂ F x * e_p(B h₁ h₂)‖^2 ≤ (𝔼_{h₁, h₂} e_p(B h₁ h₂ - B h₂ h₁)).re`. -/
lemma bilinear_sym_bound (n : ℕ) (F : (Fin n → ZMod p) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    ‖((p : ℂ) ^ (3 * n))⁻¹ * ∑ x : Fin n → ZMod p, ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        g2 h₁ h₂ F x * ZMod.stdAddChar (B h₁ h₂)‖ ^ 2 ≤
      (((p : ℂ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        (ZMod.stdAddChar (B h₁ h₂ - B h₂ h₁) : ℂ)).re := by
  let G := Fin n → ZMod p
  let inner : G → G → ℂ := fun u v =>
    ((p : ℂ) ^ n)⁻¹ * ∑ x : G,
      F x * F (u + v - x) * ZMod.stdAddChar (-(B u x) - B x v + B x x)
  -- Step 1: Change variables u = x + h₁, v = x + h₂
  have hchg : ((p : ℂ) ^ (3 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G,
        g2 h₁ h₂ F x * ZMod.stdAddChar (B h₁ h₂) =
      ((p : ℂ) ^ (2 * n))⁻¹ * ∑ u : G, ∑ v : G,
        (star (F u) * star (F v) * ZMod.stdAddChar (B u v)) * inner u v := by
    have hpow : ((p : ℂ) ^ (3 * n))⁻¹ = ((p : ℂ) ^ (2 * n))⁻¹ * ((p : ℂ) ^ n)⁻¹ := by
      rw [← mul_inv, ← pow_add]; congr 2; omega
    rw [hpow, mul_assoc]
    apply congrArg (HMul.hMul _)
    have h1 : ∀ x : G, ∑ h₁ : G, ∑ h₂ : G, g2 h₁ h₂ F x * ZMod.stdAddChar (B h₁ h₂) =
        ∑ u : G, ∑ v : G,
          (star (F u) * star (F v) * ZMod.stdAddChar (B u v)) *
            (F x * F (u + v - x) * ZMod.stdAddChar (-(B u x) - B x v + B x x)) := by
      intro x
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h₁ => ?_)
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h₂ => ?_)
      change g2 h₁ h₂ F x * ZMod.stdAddChar (B h₁ h₂) =
        (star (F (x + h₁)) * star (F (x + h₂)) * ZMod.stdAddChar (B (x + h₁) (x + h₂))) *
          (F x * F (x + h₁ + (x + h₂) - x) *
            ZMod.stdAddChar (-(B (x + h₁) x) - B x (x + h₂) + B x x))
      have he : x + h₁ + (x + h₂) - x = x + h₁ + h₂ := by abel
      rw [he]
      have hg2 : g2 h₁ h₂ F x =
          F x * star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) := by
        simp only [g2, g1, star_mul', star_star]; ring
      rw [hg2]
      have hB : B (x + h₁) (x + h₂) + (-(B (x + h₁) x) - B x (x + h₂) + B x x) = B h₁ h₂ := by
        simp only [map_add, LinearMap.add_apply]; ring
      have hch : (ZMod.stdAddChar (B (x + h₁) (x + h₂)) : ℂ) *
            (ZMod.stdAddChar (-(B (x + h₁) x) - B x (x + h₂) + B x x) : ℂ) =
          ZMod.stdAddChar (B h₁ h₂) := by
        rw [← stdAddChar_add, hB]
      calc F x * star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) * ZMod.stdAddChar (B h₁ h₂)
          = F x * star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) *
              ((ZMod.stdAddChar (B (x + h₁) (x + h₂)) : ℂ) *
                ZMod.stdAddChar (-(B (x + h₁) x) - B x (x + h₂) + B x x)) := by rw [hch]
        _ = _ := by ring
    simp_rw [h1]
    have hswap : ∑ x : G, ∑ u : G, ∑ v : G,
          (star (F u) * star (F v) * ZMod.stdAddChar (B u v)) *
            (F x * F (u + v - x) * ZMod.stdAddChar (-(B u x) - B x v + B x x)) =
        ∑ u : G, ∑ v : G, ∑ x : G,
          (star (F u) * star (F v) * ZMod.stdAddChar (B u v)) *
            (F x * F (u + v - x) * ZMod.stdAddChar (-(B u x) - B x v + B x x)) := by
      calc _ = ∑ u : G, ∑ x : G, ∑ v : G, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    dsimp only [inner]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((p : ℂ) ^ n)⁻¹, mul_assoc]
  -- Step 2: Triangle inequality + Cauchy-Schwarz over (u, v)
  have hcs : ‖((p : ℂ) ^ (3 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G,
        g2 h₁ h₂ F x * ZMod.stdAddChar (B h₁ h₂)‖ ^ 2 ≤
      ((p : ℝ) ^ (2 * n))⁻¹ * ∑ u : G, ∑ v : G, ‖inner u v‖ ^ 2 := by
    have htri : ‖((p : ℂ) ^ (3 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G,
          g2 h₁ h₂ F x * ZMod.stdAddChar (B h₁ h₂)‖ ≤
        ((p : ℝ) ^ (2 * n))⁻¹ * ∑ uv : G × G, ‖inner uv.1 uv.2‖ := by
      rw [hchg, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (p_pow_pos (2 * n))))
      have hpair : ∑ u : G, ∑ v : G,
            (star (F u) * star (F v) * ZMod.stdAddChar (B u v)) * inner u v =
          ∑ uv : G × G,
            (star (F uv.1) * star (F uv.2) * ZMod.stdAddChar (B uv.1 uv.2)) * inner uv.1 uv.2 :=
        (Fintype.sum_prod_type (fun uv : G × G =>
          (star (F uv.1) * star (F uv.2) * ZMod.stdAddChar (B uv.1 uv.2)) * inner uv.1 uv.2)).symm
      rw [hpair]
      calc ‖∑ uv : G × G, _‖
          ≤ ∑ uv : G × G, ‖(star (F uv.1) * star (F uv.2) * ZMod.stdAddChar (B uv.1 uv.2)) *
              inner uv.1 uv.2‖ := norm_sum_le _ _
        _ ≤ ∑ uv : G × G, ‖inner uv.1 uv.2‖ := Finset.sum_le_sum (fun uv _ => by
            rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_stdAddChar, mul_one]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hF uv.1) (hF uv.2)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hav := avg_sq_le (fun uv : G × G => ‖inner uv.1 uv.2‖)
    have hcard : (Fintype.card (G × G) : ℝ) = (p : ℝ) ^ (2 * n) := by
      simp [G, Fintype.card_prod, ← pow_add, two_mul]
    rw [hcard] at hav
    rw [← Fintype.sum_prod_type (fun uv : G × G => ‖inner uv.1 uv.2‖ ^ 2)]
    exact le_trans hsq hav
  -- Step 3: Expand ‖inner u v‖^2, substitute s = u + v, sum over u inside
  have hexp : ((p : ℝ) ^ (2 * n))⁻¹ * ∑ u : G, ∑ v : G, ‖inner u v‖ ^ 2 =
      (((p : ℂ) ^ (4 * n))⁻¹ * ∑ s : G, ∑ x : G, ∑ x' : G,
        (F x * F (s - x) * star (F x') * star (F (s - x')) *
          ZMod.stdAddChar (B x x - B x' x' - B (x - x') s)) *
        (∑ u : G, (ZMod.stdAddChar (B (x - x') u - B u (x - x')) : ℂ))).re := by
    have hsq : ∀ u v : G, ‖inner u v‖ ^ 2 =
        ((p : ℝ) ^ (2 * n))⁻¹ *
          (∑ x : G, ∑ x' : G,
            F x * F (u + v - x) * star (F x') * star (F (u + v - x')) *
              ZMod.stdAddChar (B x x - B x' x' - B u (x - x') - B (x - x') v)).re := by
      intro u v
      dsimp only [inner]
      rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul, mul_comm n 2]
      apply congrArg (HMul.hMul _)
      rw [norm_sq_sum_eq_re]
      apply congrArg Complex.re
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
      simp only [star_mul', star_stdAddChar]
      have hph : (ZMod.stdAddChar (-(B u x) - B x v + B x x) : ℂ) *
            (ZMod.stdAddChar (-(-(B u x') - B x' v + B x' x')) : ℂ) =
          ZMod.stdAddChar (B x x - B x' x' - B u (x - x') - B (x - x') v) := by
        rw [← stdAddChar_add]
        apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
        simp only [map_sub, LinearMap.sub_apply]; ring
      calc F x * F (u + v - x) * ZMod.stdAddChar (-(B u x) - B x v + B x x) *
            (star (F x') * star (F (u + v - x')) *
              ZMod.stdAddChar (-(-(B u x') - B x' v + B x' x')))
          = F x * F (u + v - x) * star (F x') * star (F (u + v - x')) *
              ((ZMod.stdAddChar (-(B u x) - B x v + B x x) : ℂ) *
                ZMod.stdAddChar (-(-(B u x') - B x' v + B x' x'))) := by ring
        _ = _ := by rw [hph]
    simp_rw [hsq, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_inv, ← pow_add, show 2 * n + 2 * n = 4 * n by omega]
    have hcast4 : ((p : ℂ) ^ (4 * n))⁻¹ = ↑(((p : ℝ) ^ (4 * n))⁻¹) := by push_cast; rfl
    rw [hcast4, Complex.re_ofReal_mul]
    apply congrArg (HMul.hMul _)
    simp_rw [← Complex.re_sum]
    apply congrArg Complex.re
    -- Substitute s = u + v (i.e. v = s - u)
    have hsub : ∀ u : G, ∑ v : G, ∑ x : G, ∑ x' : G,
          F x * F (u + v - x) * star (F x') * star (F (u + v - x')) *
            ZMod.stdAddChar (B x x - B x' x' - B u (x - x') - B (x - x') v) =
        ∑ s : G, ∑ x : G, ∑ x' : G,
          (F x * F (s - x) * star (F x') * star (F (s - x')) *
            ZMod.stdAddChar (B x x - B x' x' - B (x - x') s)) *
          (ZMod.stdAddChar (B (x - x') u - B u (x - x')) : ℂ) := by
      intro u
      refine Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun v => ?_)
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
      change F x * F (u + v - x) * star (F x') * star (F (u + v - x')) *
          ZMod.stdAddChar (B x x - B x' x' - B u (x - x') - B (x - x') v) =
        (F x * F (u + v - x) * star (F x') * star (F (u + v - x')) *
          ZMod.stdAddChar (B x x - B x' x' - B (x - x') (u + v))) *
        ZMod.stdAddChar (B (x - x') u - B u (x - x'))
      rw [mul_assoc (F x * F (u + v - x) * star (F x') * star (F (u + v - x')))]
      apply congrArg (HMul.hMul _)
      rw [← stdAddChar_add]
      apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
      rw [map_add]; ring
    simp_rw [hsub]
    calc ∑ u : G, ∑ s : G, ∑ x : G, ∑ x' : G,
          (F x * F (s - x) * star (F x') * star (F (s - x')) *
            ZMod.stdAddChar (B x x - B x' x' - B (x - x') s)) *
          (ZMod.stdAddChar (B (x - x') u - B u (x - x')) : ℂ)
        = ∑ s : G, ∑ u : G, ∑ x : G, ∑ x' : G, _ := Finset.sum_comm
      _ = ∑ s : G, ∑ x : G, ∑ u : G, ∑ x' : G, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ s : G, ∑ x : G, ∑ x' : G, ∑ u : G, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = _ := Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun x _ =>
            Finset.sum_congr rfl (fun x' _ => (Finset.mul_sum _ _ _).symm)))
  -- Step 4: Evaluate inner u-sum via sum_stdAddChar_linear (nonneg real!), apply triangle inequality
  have hu_nonneg : ∀ d : G, ∃ r : ℝ, 0 ≤ r ∧
      ∑ u : G, (ZMod.stdAddChar (B d u - B u d) : ℂ) = (r : ℂ) := by
    intro d
    let L : G →ₗ[ZMod p] ZMod p :=
      { toFun := fun u => B d u - B u d
        map_add' := fun u v => by simp only [map_add, LinearMap.add_apply]; ring
        map_smul' := fun c u => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL := sum_stdAddChar_linear L
    change ∑ u : G, (ZMod.stdAddChar (B d u - B u d) : ℂ) = if L = 0 then (p : ℂ) ^ n else 0 at hL
    rw [hL]
    split_ifs
    · exact ⟨(p : ℝ) ^ n, le_of_lt (p_pow_pos n), by push_cast; rfl⟩
    · exact ⟨0, le_refl 0, by simp⟩
  refine le_trans hcs ?_
  rw [hexp]
  have hcast4 : ((p : ℂ) ^ (4 * n))⁻¹ = ↑(((p : ℝ) ^ (4 * n))⁻¹) := by push_cast; rfl
  have hcast2 : ((p : ℂ) ^ (2 * n))⁻¹ = ↑(((p : ℝ) ^ (2 * n))⁻¹) := by push_cast; rfl
  rw [hcast4, Complex.re_ofReal_mul, hcast2, Complex.re_ofReal_mul]
  rw [Complex.re_sum]
  have htri : ∑ s : G, (∑ x : G, ∑ x' : G,
        (F x * F (s - x) * star (F x') * star (F (s - x')) *
          ZMod.stdAddChar (B x x - B x' x' - B (x - x') s)) *
        (∑ u : G, (ZMod.stdAddChar (B (x - x') u - B u (x - x')) : ℂ))).re ≤
      ∑ s : G, ∑ x : G, ∑ x' : G, (∑ u : G, (ZMod.stdAddChar (B (x - x') u - B u (x - x')) : ℂ)).re := by
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_le_sum (fun x' _ => ?_)
    rcases hu_nonneg (x - x') with ⟨r, hr0, hr_eq⟩
    rw [hr_eq, Complex.ofReal_re]
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    refine mul_le_of_le_one_left hr0 ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_stdAddChar, mul_one]
    exact mul_le_one_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      (norm_nonneg _)
      (mul_le_one_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        (mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hF _) (hF _)) (hF _))
      (hF _)
  refine le_trans (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt (p_pow_pos (4 * n))))) (le_of_eq ?_)
  have hshift : ∀ x' : G, ∑ x : G, (∑ u : G, (ZMod.stdAddChar (B (x - x') u - B u (x - x')) : ℂ)).re =
      ∑ h₁ : G, (∑ u : G, (ZMod.stdAddChar (B h₁ u - B u h₁) : ℂ)).re := by
    intro x'
    exact Fintype.sum_equiv (Equiv.subRight x') _ _ (fun _ => rfl)
  have hswap : ∑ x : G, ∑ x' : G,
        (∑ u : G, (ZMod.stdAddChar (B (x - x') u - B u (x - x')) : ℂ)).re =
      (p : ℝ) ^ n * ∑ h₁ : G, (∑ u : G, (ZMod.stdAddChar (B h₁ u - B u h₁) : ℂ)).re := by
    rw [Finset.sum_comm]
    simp_rw [hshift]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G, card_vec, Nat.cast_pow]
  rw [hswap]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G, card_vec, Nat.cast_pow,
    ← mul_assoc]
  have hpow : ((p : ℝ) ^ (4 * n))⁻¹ * (p : ℝ) ^ n * (p : ℝ) ^ n = ((p : ℝ) ^ (2 * n))⁻¹ := by
    have h4 : (p : ℝ) ^ (4 * n) = (p : ℝ) ^ n * (p : ℝ) ^ n * (p : ℝ) ^ (2 * n) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h4]
    field_simp [ne_of_gt (p_pow_pos n (p := p)), ne_of_gt (p_pow_pos (2 * n) (p := p))]
  rw [hpow, Complex.re_sum]

/-- Trilinear bias `tbias T = (𝔼_{x, y, z} e_p(T x y z)).re`. -/
noncomputable def tbias {n : ℕ} (T : Trilin p n) : ℝ :=
  (((p : ℂ) ^ (3 * n))⁻¹ *
    ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, ∑ z : Fin n → ZMod p,
      (ZMod.stdAddChar (T x y z) : ℂ)).re

lemma tbias_eq_complex {n : ℕ} (T : Trilin p n) :
    ((tbias T : ℝ) : ℂ) =
      ((p : ℂ) ^ (3 * n))⁻¹ *
        ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, ∑ z : Fin n → ZMod p,
          (ZMod.stdAddChar (T x y z) : ℂ) := by
  let G := Fin n → ZMod p
  have hinner : ∀ x y : G, ∑ z : G, (ZMod.stdAddChar (T x y z) : ℂ) =
      ↑(if T x y = 0 then (p : ℝ) ^ n else 0) := by
    intro x y
    rw [sum_stdAddChar_linear (T x y)]
    split_ifs <;> simp
  have hreal : ((p : ℂ) ^ (3 * n))⁻¹ * ∑ x : G, ∑ y : G, ∑ z : G, (ZMod.stdAddChar (T x y z) : ℂ) =
      ↑(((p : ℝ) ^ (3 * n))⁻¹ * ∑ x : G, ∑ y : G, if T x y = 0 then (p : ℝ) ^ n else 0) := by
    simp_rw [hinner]; push_cast; rfl
  unfold tbias
  rw [hreal, Complex.ofReal_re]

lemma tbias_nonneg {n : ℕ} (T : Trilin p n) : 0 ≤ tbias T := by
  let G := Fin n → ZMod p
  have hinner : ∀ x y : G, ∑ z : G, (ZMod.stdAddChar (T x y z) : ℂ) =
      ↑(if T x y = 0 then (p : ℝ) ^ n else 0) := by
    intro x y
    rw [sum_stdAddChar_linear (T x y)]
    split_ifs <;> simp
  unfold tbias
  have hcast : ((p : ℂ) ^ (3 * n))⁻¹ * ∑ x : G, ∑ y : G, ∑ z : G, (ZMod.stdAddChar (T x y z) : ℂ) =
      ↑(((p : ℝ) ^ (3 * n))⁻¹ * ∑ x : G, ∑ y : G, if T x y = 0 then (p : ℝ) ^ n else 0) := by
    simp_rw [hinner]; push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt (p_pow_pos (3 * n))))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_)))
  split_ifs
  · exact le_of_lt (p_pow_pos n)
  · exact le_refl 0

/-- 3-line Subadditivity of 3-Tensor Bias: `tbias A * tbias B ≤ tbias (A + B)`. -/
lemma trilinear_bias_subadd {n : ℕ} (A B : Trilin p n) :
    tbias A * tbias B ≤ tbias (A + B) := by
  let G := Fin n → ZMod p
  -- Slice density μ_T(x) = |ker(T x)| / p^n
  let kerSub : Trilin p n → G → Submodule (ZMod p) G := fun T x => LinearMap.ker (T x)
  let μT : Trilin p n → G → ℝ := fun T x =>
    ((Finset.univ.filter (fun y : G => y ∈ kerSub T x)).card : ℝ) / (p : ℝ) ^ n
  have hμ_eq : ∀ (T : Trilin p n) (x : G),
      ((p : ℂ) ^ (2 * n))⁻¹ * ∑ y : G, ∑ z : G, (ZMod.stdAddChar (T x y z) : ℂ) =
        ((μT T x : ℝ) : ℂ) := by
    intro T x
    have hz : ∀ y : G, ∑ z : G, (ZMod.stdAddChar (T x y z) : ℂ) =
        if y ∈ kerSub T x then (p : ℂ) ^ n else 0 := by
      intro y
      rw [sum_stdAddChar_linear (T x y)]
      have hiff : T x y = 0 ↔ y ∈ kerSub T x := Iff.rfl
      simp only [hiff]
    simp_rw [hz, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [μT]
    push_cast
    have h2 : (p : ℂ) ^ (2 * n) = (p : ℂ) ^ n * (p : ℂ) ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [h2]
    field_simp [p_pow_ne_zero_C (p := p) n]
  have htbias_avg : ∀ T : Trilin p n, tbias T = ((p : ℝ) ^ n)⁻¹ * ∑ x : G, μT T x := by
    intro T
    have hc : ((tbias T : ℝ) : ℂ) = ↑(((p : ℝ) ^ n)⁻¹ * ∑ x : G, μT T x) := by
      rw [tbias_eq_complex]
      have h3 : ((p : ℂ) ^ (3 * n))⁻¹ = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ (2 * n))⁻¹ := by
        rw [← mul_inv, ← pow_add]; congr 2; omega
      rw [h3, mul_assoc]
      push_cast
      apply congrArg (HMul.hMul _)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => hμ_eq T x)
    exact_mod_cast hc
  -- Pointwise subadditivity: μ_A(x) * μ_B(x) ≤ μ_{A+B}(x) via finrank_sup_add_finrank_inf_eq
  have hpt : ∀ x : G, μT A x * μT B x ≤ μT (A + B) x := by
    intro x
    let UA := kerSub A x
    let UB := kerSub B x
    let UAB := kerSub (A + B) x
    have hinf_le : UA ⊓ UB ≤ UAB := by
      intro y hy
      simp only [UAB, UA, UB, kerSub, Submodule.mem_inf, LinearMap.mem_ker] at hy ⊢
      change (A x + B x) y = 0
      rw [LinearMap.add_apply, hy.1, hy.2, add_zero]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    have hsup_le : Module.finrank (ZMod p) (UA ⊔ UB : Submodule (ZMod p) G) ≤ n := by
      have h1 := Submodule.finrank_le (UA ⊔ UB : Submodule (ZMod p) G)
      have h2 : Module.finrank (ZMod p) G = n := by simp [G]
      omega
    have hinf_dim : Module.finrank (ZMod p) (UA ⊓ UB : Submodule (ZMod p) G) ≤
        Module.finrank (ZMod p) UAB := Submodule.finrank_mono hinf_le
    have hdim_ineq : Module.finrank (ZMod p) UA + Module.finrank (ZMod p) UB ≤
        n + Module.finrank (ZMod p) UAB := by omega
    have hcard_sub : ∀ U : Submodule (ZMod p) G,
        (Finset.univ.filter (fun y : G => y ∈ U)).card = p ^ Module.finrank (ZMod p) U := by
      intro U
      have h1 : (Finset.univ.filter (fun y : G => y ∈ U)).card = Fintype.card U := by
        rw [← Fintype.card_subtype]
      rw [h1, Module.card_eq_pow_finrank (K := ZMod p) (V := U), ZMod.card]
    have hpow_le : p ^ (Module.finrank (ZMod p) UA + Module.finrank (ZMod p) UB) ≤
        p ^ (n + Module.finrank (ZMod p) UAB) :=
      Nat.pow_le_pow_right (Fact.out : p.Prime).pos hdim_ineq
    have hcard_ineq : ((Finset.univ.filter (fun y : G => y ∈ UA)).card : ℝ) *
          ((Finset.univ.filter (fun y : G => y ∈ UB)).card : ℝ) ≤
        (p : ℝ) ^ n * ((Finset.univ.filter (fun y : G => y ∈ UAB)).card : ℝ) := by
      have hnat : (Finset.univ.filter (fun y : G => y ∈ UA)).card *
            (Finset.univ.filter (fun y : G => y ∈ UB)).card ≤
          p ^ n * (Finset.univ.filter (fun y : G => y ∈ UAB)).card := by
        rw [hcard_sub UA, hcard_sub UB, hcard_sub UAB, ← pow_add, ← pow_add]
        exact hpow_le
      exact_mod_cast hnat
    simp only [μT, UA, UB, UAB] at hcard_ineq ⊢
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (p_pow_pos n) (p_pow_pos n)) (p_pow_pos n)]
    nlinarith [p_pow_pos (p := p) n]
  -- Fourier transform of μ_T is real and nonnegative
  have hhat_nonneg : ∀ (T : Trilin p n) (ξ : G), ∃ c : ℝ, 0 ≤ c ∧
      ((p : ℂ) ^ n)⁻¹ * ∑ x : G, (μT T x : ℂ) * ZMod.stdAddChar (-(dot ξ x)) = (c : ℂ) := by
    intro T ξ
    have hrew : ((p : ℂ) ^ n)⁻¹ * ∑ x : G, (μT T x : ℂ) * ZMod.stdAddChar (-(dot ξ x)) =
        ((p : ℂ) ^ (3 * n))⁻¹ * ∑ y : G, ∑ z : G, ∑ x : G,
          (ZMod.stdAddChar (T x y z - dot ξ x) : ℂ) := by
      have h1 : ∀ x : G, (μT T x : ℂ) * (ZMod.stdAddChar (-(dot ξ x)) : ℂ) =
          ((p : ℂ) ^ (2 * n))⁻¹ * ∑ y : G, ∑ z : G, (ZMod.stdAddChar (T x y z - dot ξ x) : ℂ) := by
        intro x
        rw [← hμ_eq T x, mul_assoc]
        apply congrArg (HMul.hMul _)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [← stdAddChar_add]; congr 1; ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [← mul_assoc, ← mul_inv, ← pow_add, show n + 2 * n = 3 * n by omega]
      apply congrArg (HMul.hMul _)
      calc ∑ x : G, ∑ y : G, ∑ z : G, (ZMod.stdAddChar (T x y z - dot ξ x) : ℂ)
          = ∑ y : G, ∑ x : G, ∑ z : G, _ := Finset.sum_comm
        _ = ∑ y : G, ∑ z : G, ∑ x : G, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hrew]
    have hlin : ∀ y z : G, ∑ x : G, (ZMod.stdAddChar (T x y z - dot ξ x) : ℂ) =
        ↑(if (∀ x : G, T x y z = dot ξ x) then (p : ℝ) ^ n else 0) := by
      intro y z
      let L : G →ₗ[ZMod p] ZMod p :=
        { toFun := fun x => T x y z - dot ξ x
          map_add' := fun u v => by
            rw [map_add, LinearMap.add_apply, LinearMap.add_apply, dot_add_right]; ring
          map_smul' := fun c u => by
            rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, dot_smul_r]
            simp only [smul_eq_mul, RingHom.id_apply]; ring }
      have hL := sum_stdAddChar_linear L
      change ∑ x : G, (ZMod.stdAddChar (T x y z - dot ξ x) : ℂ) = if L = 0 then (p : ℂ) ^ n else 0 at hL
      rw [hL]
      have hiff : L = 0 ↔ ∀ x : G, T x y z = dot ξ x := by
        constructor
        · intro h x; exact sub_eq_zero.mp (congr_fun (congr_arg DFunLike.coe h) x)
        · intro h; apply LinearMap.ext; intro x; exact sub_eq_zero.mpr (h x)
      by_cases hc : L = 0
      · have _hc' : ∀ x : G, T x y z = dot ξ x := hiff.mp hc
        simp only [hc, ite_true]
        split_ifs
        push_cast; rfl
      · have _hc' : ¬ ∀ x : G, T x y z = dot ξ x := fun h => hc (hiff.mpr h)
        simp only [hc, ite_false]
        split_ifs
        exact Complex.ofReal_zero.symm
    simp_rw [hlin]
    refine ⟨((p : ℝ) ^ (3 * n))⁻¹ * ∑ y : G, ∑ z : G, if (∀ x : G, T x y z = dot ξ x) then (p : ℝ) ^ n else 0,
      ?_, by push_cast; rfl⟩
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt (p_pow_pos (3 * n))))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_)))
    split_ifs
    · exact le_of_lt (p_pow_pos n)
    · exact le_refl 0
  choose hA hA0 hA_eq using hhat_nonneg A
  choose hB hB0 hB_eq using hhat_nonneg B
  -- Parseval: ∑ ξ, hA ξ * hB ξ = 𝔼_x μ_A(x) * μ_B(x)
  have hParseval : ∑ ξ : G, hA ξ * hB ξ = ((p : ℝ) ^ n)⁻¹ * ∑ x : G, μT A x * μT B x := by
    have hC : ((∑ ξ : G, hA ξ * hB ξ : ℝ) : ℂ) =
        ↑(((p : ℝ) ^ n)⁻¹ * ∑ x : G, μT A x * μT B x) := by
      push_cast
      have hterm : ∀ ξ : G, (hA ξ : ℂ) * (hB ξ : ℂ) =
          ((p : ℂ) ^ (2 * n))⁻¹ * ∑ x₁ : G, ∑ x₂ : G,
            ((μT A x₁ * μT B x₂ : ℝ) : ℂ) * (ZMod.stdAddChar (dot (x₂ - x₁) ξ) : ℂ) := by
        intro ξ
        have hBstar : (hB ξ : ℂ) = star (hB ξ : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        have hconj : star (((p : ℂ) ^ n)⁻¹ * ∑ x₂ : G, (μT B x₂ : ℂ) * ZMod.stdAddChar (-(dot ξ x₂))) =
            ((p : ℂ) ^ n)⁻¹ * ∑ x₂ : G, (μT B x₂ : ℂ) * ZMod.stdAddChar (dot ξ x₂) := by
          rw [Complex.star_def, map_mul, map_inv₀, map_pow, Complex.conj_natCast, map_sum]
          apply congrArg (HMul.hMul _)
          refine Finset.sum_congr rfl (fun x₂ _ => ?_)
          rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_stdAddChar, neg_neg]
        rw [hBstar, ← hA_eq ξ, ← hB_eq ξ, hconj]
        have hpow : ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ = ((p : ℂ) ^ (2 * n))⁻¹ := by
          rw [← mul_inv, ← pow_add]; congr 2; omega
        calc (((p : ℂ) ^ n)⁻¹ * ∑ x₁ : G, (μT A x₁ : ℂ) * ZMod.stdAddChar (-(dot ξ x₁))) *
              (((p : ℂ) ^ n)⁻¹ * ∑ x₂ : G, (μT B x₂ : ℂ) * ZMod.stdAddChar (dot ξ x₂))
            = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
              ((∑ x₁ : G, (μT A x₁ : ℂ) * ZMod.stdAddChar (-(dot ξ x₁))) *
               (∑ x₂ : G, (μT B x₂ : ℂ) * ZMod.stdAddChar (dot ξ x₂))) := by ring
          _ = ((p : ℂ) ^ (2 * n))⁻¹ * ∑ x₁ : G, ∑ x₂ : G,
                ((μT A x₁ * μT B x₂ : ℝ) : ℂ) * (ZMod.stdAddChar (dot (x₂ - x₁) ξ) : ℂ) := by
                rw [hpow]
                apply congrArg (HMul.hMul _)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun x₁ _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun x₂ _ => ?_)
                have hph : (ZMod.stdAddChar (-(dot ξ x₁)) : ℂ) * (ZMod.stdAddChar (dot ξ x₂) : ℂ) =
                    ZMod.stdAddChar (dot (x₂ - x₁) ξ) := by
                  rw [← stdAddChar_add]
                  apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
                  rw [dot_comm (x₂ - x₁) ξ, dot_sub_right]; ring
                push_cast
                calc (μT A x₁ : ℂ) * ZMod.stdAddChar (-(dot ξ x₁)) *
                      ((μT B x₂ : ℂ) * ZMod.stdAddChar (dot ξ x₂))
                    = (μT A x₁ : ℂ) * (μT B x₂ : ℂ) *
                        ((ZMod.stdAddChar (-(dot ξ x₁)) : ℂ) * ZMod.stdAddChar (dot ξ x₂)) := by ring
                  _ = _ := by rw [hph]
      simp_rw [hterm, ← Finset.mul_sum]
      have hswap : ∑ ξ : G, ∑ x₁ : G, ∑ x₂ : G,
            ((μT A x₁ * μT B x₂ : ℝ) : ℂ) * (ZMod.stdAddChar (dot (x₂ - x₁) ξ) : ℂ) =
          ∑ x₁ : G, ∑ x₂ : G, ∑ ξ : G,
            ((μT A x₁ * μT B x₂ : ℝ) : ℂ) * (ZMod.stdAddChar (dot (x₂ - x₁) ξ) : ℂ) := by
        calc _ = ∑ x₁ : G, ∑ ξ : G, ∑ x₂ : G, _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hswap]
      have horth : ∀ x₁ x₂ : G, ∑ ξ : G,
            ((μT A x₁ * μT B x₂ : ℝ) : ℂ) * (ZMod.stdAddChar (dot (x₂ - x₁) ξ) : ℂ) =
          if x₂ - x₁ = 0 then ((μT A x₁ * μT B x₂ : ℝ) : ℂ) * (p : ℂ) ^ n else 0 := by
        intro x₁ x₂
        rw [← Finset.mul_sum, sum_stdAddChar_dot]
        split_ifs <;> simp
      simp_rw [horth]
      have hdiag : ∀ x₁ : G, ∑ x₂ : G,
            (if x₂ - x₁ = 0 then ((μT A x₁ * μT B x₂ : ℝ) : ℂ) * (p : ℂ) ^ n else 0) =
          ((μT A x₁ * μT B x₁ : ℝ) : ℂ) * (p : ℂ) ^ n := by
        intro x₁
        rw [Finset.sum_eq_single x₁]
        · simp only [sub_self, ite_true]
        · intro x₂ _ hne
          have hne' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne
          simp only [hne', ite_false]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdiag, ← Finset.sum_mul]
      have hfac : ((p : ℂ) ^ (2 * n))⁻¹ * (p : ℂ) ^ n = ((p : ℂ) ^ n)⁻¹ := by
        have h2 : (p : ℂ) ^ (2 * n) = (p : ℂ) ^ n * (p : ℂ) ^ n := by
          rw [← pow_add]; congr 1; omega
        rw [h2]; field_simp [p_pow_ne_zero_C (p := p) n]
      calc ((p : ℂ) ^ (2 * n))⁻¹ * ((∑ i : G, ((μT A i * μT B i : ℝ) : ℂ)) * (p : ℂ) ^ n)
          = (((p : ℂ) ^ (2 * n))⁻¹ * (p : ℂ) ^ n) * ∑ i : G, ((μT A i * μT B i : ℝ) : ℂ) := by ring
        _ = ((p : ℂ) ^ n)⁻¹ * ∑ x : G, (μT A x : ℂ) * (μT B x : ℂ) := by
            rw [hfac]; push_cast; rfl
    exact_mod_cast hC
  have hA0_eq : hA 0 = tbias A := by
    have hC : ((hA 0 : ℝ) : ℂ) = ((tbias A : ℝ) : ℂ) := by
      rw [← hA_eq 0, htbias_avg A]
      push_cast
      apply congrArg (HMul.hMul _)
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hd : dot (0 : G) x = 0 := by simp [G, dot]
      rw [hd, neg_zero, stdAddChar_zero, mul_one]
    exact_mod_cast hC
  have hB0_eq : hB 0 = tbias B := by
    have hC : ((hB 0 : ℝ) : ℂ) = ((tbias B : ℝ) : ℂ) := by
      rw [← hB_eq 0, htbias_avg B]
      push_cast
      apply congrArg (HMul.hMul _)
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hd : dot (0 : G) x = 0 := by simp [G, dot]
      rw [hd, neg_zero, stdAddChar_zero, mul_one]
    exact_mod_cast hC
  calc tbias A * tbias B
      = hA 0 * hB 0 := by rw [hA0_eq, hB0_eq]
    _ ≤ ∑ ξ : G, hA ξ * hB ξ :=
        Finset.single_le_sum (fun ξ _ => mul_nonneg (hA0 ξ) (hB0 ξ)) (Finset.mem_univ (0 : G))
    _ = ((p : ℝ) ^ n)⁻¹ * ∑ x : G, μT A x * μT B x := hParseval
    _ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : G, μT (A + B) x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt x))
          (inv_nonneg.mpr (le_of_lt (p_pow_pos n)))
    _ = tbias (A + B) := (htbias_avg (A + B)).symm

/-- Permutation constructors on trilinear forms. -/
def trilinPerm12 {n : ℕ} (T : Trilin p n) : Trilin p n :=
  { toFun := fun x =>
      { toFun := fun y => T y x
        map_add' := fun u v => by
          apply LinearMap.ext; intro z; simp [map_add, LinearMap.add_apply]
        map_smul' := fun c u => by
          apply LinearMap.ext; intro z; simp [map_smul, LinearMap.smul_apply] }
    map_add' := fun u v => by
      apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      change T y (u + v) z = T y u z + T y v z; simp [map_add]
    map_smul' := fun c u => by
      apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      change T y (c • u) z = c * T y u z; simp [map_smul] }

def trilinPerm23 {n : ℕ} (T : Trilin p n) : Trilin p n :=
  { toFun := fun x =>
      { toFun := fun y =>
          { toFun := fun z => T x z y
            map_add' := fun u v => by simp [map_add]
            map_smul' := fun c u => by simp [map_smul] }
        map_add' := fun u v => by
          apply LinearMap.ext; intro z; change T x z (u + v) = T x z u + T x z v; simp [map_add]
        map_smul' := fun c u => by
          apply LinearMap.ext; intro z; change T x z (c • u) = c * T x z u; simp [map_smul] }
    map_add' := fun u v => by
      apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      change T (u + v) z y = T u z y + T v z y; simp [map_add]
    map_smul' := fun c u => by
      apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      change T (c • u) z y = c * T u z y; simp [map_smul] }

def trilinPerm13 {n : ℕ} (T : Trilin p n) : Trilin p n :=
  trilinPerm12 (trilinPerm23 (trilinPerm12 T))

def trilinPerm123 {n : ℕ} (T : Trilin p n) : Trilin p n :=
  trilinPerm23 (trilinPerm12 T)

def trilinPerm132 {n : ℕ} (T : Trilin p n) : Trilin p n :=
  trilinPerm12 (trilinPerm23 T)

lemma tbias_perm12 {n : ℕ} (T : Trilin p n) : tbias (trilinPerm12 T) = tbias T := by
  unfold tbias
  apply congrArg Complex.re
  apply congrArg (HMul.hMul _)
  exact Finset.sum_comm

lemma tbias_perm23 {n : ℕ} (T : Trilin p n) : tbias (trilinPerm23 T) = tbias T := by
  unfold tbias
  apply congrArg Complex.re
  apply congrArg (HMul.hMul _)
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

lemma tbias_perm13 {n : ℕ} (T : Trilin p n) : tbias (trilinPerm13 T) = tbias T := by
  unfold trilinPerm13
  rw [tbias_perm12, tbias_perm23, tbias_perm12]

lemma tbias_smul {n : ℕ} (T : Trilin p n) (c : ZMod p) (hc : c ≠ 0) :
    tbias (c • T) = tbias T := by
  unfold tbias
  apply congrArg Complex.re
  apply congrArg (HMul.hMul _)
  let e : (Fin n → ZMod p) ≃ (Fin n → ZMod p) :=
    { toFun := fun x => c • x
      invFun := fun x => c⁻¹ • x
      left_inv := fun x => by ext i; simp [← mul_assoc, inv_mul_cancel₀ hc]
      right_inv := fun x => by ext i; simp [← mul_assoc, mul_inv_cancel₀ hc] }
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
  change c * T x y z = T (c • x) y z
  simp [map_smul]

lemma six_ne_zero (hp5 : 5 ≤ p) : (6 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h
  have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hp := (Fact.out : p.Prime)
  interval_cases p
  · norm_num at hdvd
  · norm_num at hp

/-- Symmetrized trilinear form `T_sym = 6⁻¹ • ∑_{σ ∈ S₃} T^σ` and `μ ^ 14 ≤ tbias (trilinSub T T_sym)`. -/
noncomputable def trilinSym {n : ℕ} (T : Trilin p n) : Trilin p n :=
  (6 : ZMod p)⁻¹ • (T + trilinPerm12 T + trilinPerm23 T + trilinPerm13 T +
    trilinPerm123 T + trilinPerm132 T)

lemma trilinear_sym_diff_bias (hp5 : 5 ≤ p) (n : ℕ)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (T : Trilin p n) :
    let μ := ‖((p : ℂ) ^ (4 * n))⁻¹ *
      ∑ x : Fin n → ZMod p, ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
        g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (T h₁ h₂ h₃)‖
    μ ^ 14 ≤ tbias (trilinSub T (trilinSym T)) := by
  intro μ
  let G := Fin n → ZMod p
  -- Helper: μ^2 ≤ tbias (trilinSub T (trilinPerm12 T)) directly from bilinear_sym_bound
  have hbound12 : ∀ (S : Trilin p n),
      let ν := ‖((p : ℂ) ^ (4 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
        g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (S h₁ h₂ h₃)‖
      ν ^ 2 ≤ tbias (trilinSub S (trilinPerm12 S)) := by
    intro S ν
    let slice : G → ℂ := fun h₃ =>
      ((p : ℂ) ^ (3 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G,
        g2 h₁ h₂ (g1 h₃ f) x * ZMod.stdAddChar (S h₁ h₂ h₃)
    have hsplit : ((p : ℂ) ^ (4 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
          g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (S h₁ h₂ h₃) =
        ((p : ℂ) ^ n)⁻¹ * ∑ h₃ : G, slice h₃ := by
      have hpow : ((p : ℂ) ^ (4 * n))⁻¹ = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ (3 * n))⁻¹ := by
        rw [← mul_inv, ← pow_add]; congr 2; omega
      rw [hpow, mul_assoc]
      apply congrArg (HMul.hMul _)
      dsimp only [slice]
      rw [← Finset.mul_sum]
      apply congrArg (HMul.hMul _)
      calc ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (S h₁ h₂ h₃)
          = ∑ x : G, ∑ h₁ : G, ∑ h₃ : G, ∑ h₂ : G, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ x : G, ∑ h₃ : G, ∑ h₁ : G, ∑ h₂ : G, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ h₃ : G, ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, _ := Finset.sum_comm
    have hν_le : ν ≤ ((p : ℝ) ^ n)⁻¹ * ∑ h₃ : G, ‖slice h₃‖ := by
      dsimp only [ν]
      rw [hsplit, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt (p_pow_pos (p := p) n)))
    have hcs : ν ^ 2 ≤ ((p : ℝ) ^ n)⁻¹ * ∑ h₃ : G, ‖slice h₃‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hν_le 2
      have hav := avg_sq_le (fun h₃ : G => ‖slice h₃‖)
      have hcard : (Fintype.card G : ℝ) = (p : ℝ) ^ n := by exact_mod_cast card_vec (p := p) n
      rw [hcard] at hav
      exact le_trans hsq hav
    have hbil : ∀ h₃ : G, ‖slice h₃‖ ^ 2 ≤
        (((p : ℂ) ^ (2 * n))⁻¹ * ∑ h₁ : G, ∑ h₂ : G,
          (ZMod.stdAddChar (S h₁ h₂ h₃ - S h₂ h₁ h₃) : ℂ)).re := by
      intro h₃
      let B₃ : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p :=
        { toFun := fun h₁ =>
            { toFun := fun h₂ => S h₁ h₂ h₃
              map_add' := fun u v => by simp [map_add]
              map_smul' := fun c u => by simp [map_smul] }
          map_add' := fun u v => by
            apply LinearMap.ext; intro h₂; change S (u + v) h₂ h₃ = S u h₂ h₃ + S v h₂ h₃
            simp [map_add]
          map_smul' := fun c u => by
            apply LinearMap.ext; intro h₂; change S (c • u) h₂ h₃ = c * S u h₂ h₃
            simp [map_smul] }
      exact bilinear_sym_bound n (g1 h₃ f) (norm_g1_le h₃ f hf) B₃
    refine le_trans hcs ?_
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun h₃ _ => hbil h₃))
      (inv_nonneg.mpr (le_of_lt (p_pow_pos n)))) (le_of_eq ?_)
    unfold tbias
    have hcast2 : ((p : ℂ) ^ (2 * n))⁻¹ = ↑(((p : ℝ) ^ (2 * n))⁻¹) := by push_cast; rfl
    have hcast3 : ((p : ℂ) ^ (3 * n))⁻¹ = ↑(((p : ℝ) ^ (3 * n))⁻¹) := by push_cast; rfl
    simp_rw [hcast2, Complex.re_ofReal_mul, ← Finset.mul_sum]
    rw [hcast3, Complex.re_ofReal_mul, ← mul_assoc, ← mul_inv, ← pow_add,
      show n + 2 * n = 3 * n by omega, ← Complex.re_sum]
    apply congrArg (HMul.hMul _)
    apply congrArg Complex.re
    calc ∑ h₃ : G, ∑ h₁ : G, ∑ h₂ : G, (ZMod.stdAddChar (S h₁ h₂ h₃ - S h₂ h₁ h₃) : ℂ)
        = ∑ h₁ : G, ∑ h₃ : G, ∑ h₂ : G, _ := Finset.sum_comm
      _ = ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, (ZMod.stdAddChar (S h₁ h₂ h₃ - S h₂ h₁ h₃) : ℂ) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, (ZMod.stdAddChar (trilinSub S (trilinPerm12 S) h₁ h₂ h₃) : ℂ) :=
            Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ =>
              Finset.sum_congr rfl (fun h₃ _ => by rw [trilinSub_apply]; rfl)))
  -- Derive μ^2 bounds for (12), (23), (13) using g3 symmetry
  have h12 : μ ^ 2 ≤ tbias (trilinSub T (trilinPerm12 T)) := hbound12 T
  have h23 : μ ^ 2 ≤ tbias (trilinSub T (trilinPerm23 T)) := by
    have hμ_eq : μ = ‖((p : ℂ) ^ (4 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
        g3 h₁ h₂ h₃ f x * ZMod.stdAddChar ((trilinPerm13 T) h₁ h₂ h₃)‖ := by
      simp only [μ]
      apply congrArg norm; apply congrArg (HMul.hMul _)
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hswap : ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (T h₁ h₂ h₃) =
          ∑ h₃ : G, ∑ h₂ : G, ∑ h₁ : G, g3 h₃ h₂ h₁ f x * ZMod.stdAddChar (T h₁ h₂ h₃) := by
        calc ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (T h₁ h₂ h₃)
            = ∑ h₁ : G, ∑ h₃ : G, ∑ h₂ : G, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ h₃ : G, ∑ h₁ : G, ∑ h₂ : G, _ := Finset.sum_comm
          _ = ∑ h₃ : G, ∑ h₂ : G, ∑ h₁ : G, g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (T h₁ h₂ h₃) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := Finset.sum_congr rfl (fun h₃ _ => Finset.sum_congr rfl (fun h₂ _ =>
                Finset.sum_congr rfl (fun h₁ _ => by rw [g3_comm13])))
      exact hswap
    have hb := hbound12 (trilinPerm13 T)
    rw [← hμ_eq] at hb
    have hpeq : trilinPerm13 (trilinSub T (trilinPerm23 T)) =
        trilinSub (trilinPerm13 T) (trilinPerm12 (trilinPerm13 T)) := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      change trilinSub T (trilinPerm23 T) z y x =
        trilinSub (trilinPerm13 T) (trilinPerm12 (trilinPerm13 T)) x y z
      rw [trilinSub_apply, trilinSub_apply]; rfl
    rw [← tbias_perm13 (trilinSub T (trilinPerm23 T)), hpeq]
    exact hb
  have h13 : μ ^ 2 ≤ tbias (trilinSub T (trilinPerm13 T)) := by
    have hμ_eq : μ = ‖((p : ℂ) ^ (4 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
        g3 h₁ h₂ h₃ f x * ZMod.stdAddChar ((trilinPerm23 T) h₁ h₂ h₃)‖ := by
      simp only [μ]
      apply congrArg norm; apply congrArg (HMul.hMul _)
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ => ?_))
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h₃ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))
      rw [g3_comm23]; rfl
    have hb := hbound12 (trilinPerm23 T)
    rw [← hμ_eq] at hb
    have hpeq : trilinPerm23 (trilinSub T (trilinPerm13 T)) =
        trilinSub (trilinPerm23 T) (trilinPerm12 (trilinPerm23 T)) := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      change trilinSub T (trilinPerm13 T) x z y =
        trilinSub (trilinPerm23 T) (trilinPerm12 (trilinPerm23 T)) x y z
      rw [trilinSub_apply, trilinSub_apply]; rfl
    rw [← tbias_perm23 (trilinSub T (trilinPerm13 T)), hpeq]
    exact hb
  -- 3-cycles: μ^4 ≤ tbias (trilinSub T (trilinPerm123 T)) and tbias (trilinSub T (trilinPerm132 T))
  have h123 : μ ^ 4 ≤ tbias (trilinSub T (trilinPerm123 T)) := by
    have hdec : trilinSub T (trilinPerm123 T) =
        trilinSub T (trilinPerm23 T) + trilinPerm23 (trilinSub T (trilinPerm12 T)) := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      simp only [LinearMap.add_apply, trilinSub_apply, trilinPerm12, trilinPerm23, trilinPerm123,
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    rw [hdec]
    calc μ ^ 4 = μ ^ 2 * μ ^ 2 := by ring
      _ ≤ tbias (trilinSub T (trilinPerm23 T)) * tbias (trilinSub T (trilinPerm12 T)) :=
          mul_le_mul h23 h12 (sq_nonneg _) (tbias_nonneg _)
      _ = tbias (trilinSub T (trilinPerm23 T)) * tbias (trilinPerm23 (trilinSub T (trilinPerm12 T))) := by
          rw [tbias_perm23]
      _ ≤ tbias (trilinSub T (trilinPerm23 T) + trilinPerm23 (trilinSub T (trilinPerm12 T))) :=
          trilinear_bias_subadd _ _
  have h132 : μ ^ 4 ≤ tbias (trilinSub T (trilinPerm132 T)) := by
    have hdec : trilinSub T (trilinPerm132 T) =
        trilinSub T (trilinPerm12 T) + trilinPerm12 (trilinSub T (trilinPerm23 T)) := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      simp only [LinearMap.add_apply, trilinSub_apply, trilinPerm12, trilinPerm23, trilinPerm132,
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    rw [hdec]
    calc μ ^ 4 = μ ^ 2 * μ ^ 2 := by ring
      _ ≤ tbias (trilinSub T (trilinPerm12 T)) * tbias (trilinSub T (trilinPerm23 T)) :=
          mul_le_mul h12 h23 (sq_nonneg _) (tbias_nonneg _)
      _ = tbias (trilinSub T (trilinPerm12 T)) * tbias (trilinPerm12 (trilinSub T (trilinPerm23 T))) := by
          rw [tbias_perm12]
      _ ≤ tbias (trilinSub T (trilinPerm12 T) + trilinPerm12 (trilinSub T (trilinPerm23 T))) :=
          trilinear_bias_subadd _ _
  -- Combine all 5 terms: 6 • (T - T_sym) = ∑_{σ ≠ id} (T - T^σ)
  have h6ne : (6 : ZMod p) ≠ 0 := six_ne_zero hp5
  have h6D : (6 : ZMod p) • trilinSub T (trilinSym T) =
      trilinSub T (trilinPerm12 T) + trilinSub T (trilinPerm23 T) + trilinSub T (trilinPerm13 T) +
      trilinSub T (trilinPerm123 T) + trilinSub T (trilinPerm132 T) := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, trilinSub_apply,
      trilinSym, trilinPerm12, trilinPerm23, trilinPerm13, trilinPerm123, trilinPerm132,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h6ne, one_mul]
    ring
  rw [← tbias_smul (trilinSub T (trilinSym T)) 6 h6ne, h6D]
  have s1 := trilinear_bias_subadd (trilinSub T (trilinPerm12 T)) (trilinSub T (trilinPerm23 T))
  have s2 := trilinear_bias_subadd (trilinSub T (trilinPerm12 T) + trilinSub T (trilinPerm23 T))
    (trilinSub T (trilinPerm13 T))
  have s3 := trilinear_bias_subadd
    (trilinSub T (trilinPerm12 T) + trilinSub T (trilinPerm23 T) + trilinSub T (trilinPerm13 T))
    (trilinSub T (trilinPerm123 T))
  have s4 := trilinear_bias_subadd
    (trilinSub T (trilinPerm12 T) + trilinSub T (trilinPerm23 T) + trilinSub T (trilinPerm13 T) +
      trilinSub T (trilinPerm123 T))
    (trilinSub T (trilinPerm132 T))
  have b2 : μ ^ 4 ≤ tbias (trilinSub T (trilinPerm12 T) + trilinSub T (trilinPerm23 T)) :=
    le_trans (by rw [show μ ^ 4 = μ ^ 2 * μ ^ 2 by ring]; exact mul_le_mul h12 h23 (sq_nonneg _) (tbias_nonneg _)) s1
  have b3 : μ ^ 6 ≤ tbias (trilinSub T (trilinPerm12 T) + trilinSub T (trilinPerm23 T) +
      trilinSub T (trilinPerm13 T)) :=
    le_trans (by rw [show μ ^ 6 = μ ^ 4 * μ ^ 2 by ring]; exact mul_le_mul b2 h13 (sq_nonneg _) (tbias_nonneg _)) s2
  have b4 : μ ^ 10 ≤ tbias (trilinSub T (trilinPerm12 T) + trilinSub T (trilinPerm23 T) +
      trilinSub T (trilinPerm13 T) + trilinSub T (trilinPerm123 T)) :=
    le_trans (by rw [show μ ^ 10 = μ ^ 6 * μ ^ 4 by ring]; exact mul_le_mul b3 h123 (by positivity) (tbias_nonneg _)) s3
  exact le_trans
    (by rw [show μ ^ 14 = μ ^ 10 * μ ^ 4 by ring]; exact mul_le_mul b4 h132 (by positivity) (tbias_nonneg _)) s4

/-- Third additive difference of `x ↦ c * T x x x` is `c * ∑_{σ ∈ S₃} T^σ`. -/
lemma d3_trilin_diag {n : ℕ} (T : Trilin p n) (c : ZMod p) (h₁ h₂ h₃ x : Fin n → ZMod p) :
    d3 h₁ h₂ h₃ (fun y => c * T y y y) x =
      c * (T h₁ h₂ h₃ + T h₂ h₁ h₃ + T h₁ h₃ h₂ + T h₃ h₁ h₂ + T h₂ h₃ h₁ + T h₃ h₂ h₁) := by
  have hd1 : ∀ y : Fin n → ZMod p,
      d1 h₃ (fun u => c * T u u u) y =
        c * (T y y h₃ + T y h₃ y + T h₃ y y + T y h₃ h₃ + T h₃ y h₃ + T h₃ h₃ y + T h₃ h₃ h₃) := by
    intro y
    simp only [d1, map_add, LinearMap.add_apply]; ring
  have hd2 : ∀ y : Fin n → ZMod p,
      d2 h₂ h₃ (fun u => c * T u u u) y =
        c * (T y h₂ h₃ + T h₂ y h₃ + T y h₃ h₂ + T h₃ y h₂ + T h₂ h₃ y + T h₃ h₂ y +
             T h₂ h₂ h₃ + T h₂ h₃ h₂ + T h₃ h₂ h₂ + T h₂ h₃ h₃ + T h₃ h₂ h₃ + T h₃ h₃ h₂) := by
    intro y
    change d1 h₃ (fun u => c * T u u u) (y + h₂) - d1 h₃ (fun u => c * T u u u) y = _
    rw [hd1 (y + h₂), hd1 y]
    simp only [map_add, LinearMap.add_apply]; ring
  change d2 h₂ h₃ (fun u => c * T u u u) (x + h₁) - d2 h₂ h₃ (fun u => c * T u u u) x = _
  rw [hd2 (x + h₁), hd2 x]
  simp only [map_add, LinearMap.add_apply]; ring

/-- Cubic twist + translation + `box_U3`:
    gives degree-≤ 3 `P` such that `g(x) = f(x) e_p(-P(x))` satisfies
    `μ ^ 120 ≤ p^(-4n) * (u3Sum g).re`. -/
lemma symmetrize_cubic_twist (hp5 : 5 ≤ p) (n : ℕ)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (T : Trilin p n) :
    let μ := ‖((p : ℂ) ^ (4 * n))⁻¹ *
      ∑ x : Fin n → ZMod p, ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
        g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (T h₁ h₂ h₃)‖
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 ∧
      μ ^ 120 ≤
        ((p : ℝ) ^ (4 * n))⁻¹ *
          (u3Sum (fun x : Fin n → ZMod p => f x * ZMod.stdAddChar (-(MvPolynomial.eval x P)))).re := by
  intro μ
  let G := Fin n → ZMod p
  obtain ⟨P, hP_deg, hP_eval⟩ := trilinear_to_cubic_poly n T (6 : ZMod p)⁻¹
  refine ⟨P, hP_deg, ?_⟩
  let g : G → ℂ := fun x => f x * ZMod.stdAddChar (-(MvPolynomial.eval x P))
  have hg : ∀ x : G, ‖g x‖ ≤ 1 := fun x => by
    simp only [g, norm_mul, norm_stdAddChar, mul_one]; exact hf x
  let D : Trilin p n := trilinSub T (trilinSym T)
  have hbias_ge : μ ^ 14 ≤ tbias D := trilinear_sym_diff_bias hp5 n f hf T
  -- Step 1: Express μ in terms of g and D
  have hμ_g : μ = ‖((p : ℂ) ^ (4 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
      g3 h₁ h₂ h₃ g x * ZMod.stdAddChar (D h₁ h₂ h₃)‖ := by
    simp only [μ]
    apply congrArg norm; apply congrArg (HMul.hMul _)
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ =>
      Finset.sum_congr rfl (fun h₂ _ => Finset.sum_congr rfl (fun h₃ _ => ?_))))
    have hg3 : g3 h₁ h₂ h₃ g x =
        g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (trilinSym T h₁ h₂ h₃) := by
      have hmul := g3_mul h₁ h₂ h₃ f (fun y => (ZMod.stdAddChar (-(MvPolynomial.eval y P)) : ℂ)) x
      change g3 h₁ h₂ h₃ g x = _
      rw [hmul]
      apply congrArg (HMul.hMul _)
      rw [g3_stdAddChar]
      apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
      have hd_neg : d3 h₁ h₂ h₃ (fun y => -(MvPolynomial.eval y P)) x =
          -(d3 h₁ h₂ h₃ (fun y => MvPolynomial.eval y P) x) := by
        simp only [d3, d2, d1]; ring
      rw [hd_neg, neg_neg]
      have hev : (fun y => MvPolynomial.eval y P) = (fun y => (6 : ZMod p)⁻¹ * T y y y) :=
        funext hP_eval
      rw [hev, d3_trilin_diag]
      simp only [trilinSym, trilinPerm12, trilinPerm23, trilinPerm13, trilinPerm123, trilinPerm132,
        LinearMap.smul_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      ring
    rw [hg3, mul_assoc, ← stdAddChar_add]
    apply congrArg (HMul.hMul _)
    apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
    dsimp only [D]
    rw [trilinSub_apply]
    ring
  -- Step 2: Multiply by tbias D = tbias ((-1) • D) and shift kᵢ ↦ hᵢ + kᵢ
  have hnegD : ((tbias D : ℝ) : ℂ) =
      ((p : ℂ) ^ (3 * n))⁻¹ * ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G,
        (ZMod.stdAddChar (-(D k₁ k₂ k₃)) : ℂ) := by
    have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h1 : tbias ((-1 : ZMod p) • D) = tbias D := tbias_smul D (-1) hm1
    rw [← h1, tbias_eq_complex]
    apply congrArg (HMul.hMul _)
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ =>
      Finset.sum_congr rfl (fun k₃ _ => ?_)))
    apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
    change (-1 : ZMod p) * D k₁ k₂ k₃ = -(D k₁ k₂ k₃)
    ring
  let Sx : G → G → G → G → ℂ := fun x k₁ k₂ k₃ =>
    ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
      star (g (x + h₁ + h₂ + h₃)) *
      (g x * star (g (x + h₂)) * star (g (x + h₃)) * g (x + h₂ + h₃) *
        ZMod.stdAddChar (-(D k₁ h₂ h₃ + D k₁ h₂ k₃ + D k₁ k₂ h₃ + D k₁ k₂ k₃))) *
      (star (g (x + h₁)) * g (x + h₁ + h₃) *
        ZMod.stdAddChar (-(D h₁ k₂ h₃ + D h₁ k₂ k₃))) *
      (g (x + h₁ + h₂) * ZMod.stdAddChar (-(D h₁ h₂ k₃)))
  have hprod_eq : μ * tbias D =
      ‖((p : ℂ) ^ (7 * n))⁻¹ * ∑ x : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, Sx x k₁ k₂ k₃‖ := by
    have htb0 : 0 ≤ tbias D := tbias_nonneg D
    have hnorm_tb : tbias D = ‖((tbias D : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg htb0]
    rw [hμ_g, hnorm_tb, ← norm_mul, hnegD]
    apply congrArg norm
    have hpow : ((p : ℂ) ^ (4 * n))⁻¹ * ((p : ℂ) ^ (3 * n))⁻¹ = ((p : ℂ) ^ (7 * n))⁻¹ := by
      rw [← mul_inv, ← pow_add]; congr 2; omega
    calc (((p : ℂ) ^ (4 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
            g3 h₁ h₂ h₃ g x * ZMod.stdAddChar (D h₁ h₂ h₃)) *
          (((p : ℂ) ^ (3 * n))⁻¹ * ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G,
            (ZMod.stdAddChar (-(D k₁ k₂ k₃)) : ℂ))
        = ((p : ℂ) ^ (7 * n))⁻¹ *
          ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G,
            g3 h₁ h₂ h₃ g x * ZMod.stdAddChar (D h₁ h₂ h₃ - D k₁ k₂ k₃) := by
          rw [← hpow, mul_mul_mul_comm]
          apply congrArg (HMul.hMul _)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun h₁ _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun h₂ _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun h₃ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k₁ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k₂ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k₃ _ => ?_)
          rw [mul_assoc, ← stdAddChar_add]
          apply congrArg (HMul.hMul _)
          apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
          ring
      _ = ((p : ℂ) ^ (7 * n))⁻¹ *
          ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G,
            g3 h₁ h₂ h₃ g x * ZMod.stdAddChar (D h₁ h₂ h₃ - D (h₁ + k₁) (h₂ + k₂) (h₃ + k₃)) := by
          apply congrArg (HMul.hMul _)
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ =>
            Finset.sum_congr rfl (fun h₂ _ => Finset.sum_congr rfl (fun h₃ _ => ?_))))
          refine (Fintype.sum_equiv (Equiv.addLeft h₁) _ _ (fun k₁ => ?_)).symm
          refine Fintype.sum_equiv (Equiv.addLeft h₂) _ _ (fun k₂ => ?_)
          exact Fintype.sum_equiv (Equiv.addLeft h₃) _ _ (fun k₃ => rfl)
      _ = ((p : ℂ) ^ (7 * n))⁻¹ * ∑ x : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, Sx x k₁ k₂ k₃ := by
          apply congrArg (HMul.hMul _)
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have hswap : ∀ F : G → G → G → G → G → G → ℂ,
              ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, F h₁ h₂ h₃ k₁ k₂ k₃ =
              ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, F h₁ h₂ h₃ k₁ k₂ k₃ := by
            intro F
            calc ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, F h₁ h₂ h₃ k₁ k₂ k₃
                = ∑ h₁ : G, ∑ h₂ : G, ∑ k₁ : G, ∑ h₃ : G, ∑ k₂ : G, ∑ k₃ : G, _ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
              _ = ∑ h₁ : G, ∑ k₁ : G, ∑ h₂ : G, ∑ h₃ : G, ∑ k₂ : G, ∑ k₃ : G, _ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = ∑ k₁ : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, ∑ k₂ : G, ∑ k₃ : G, _ := Finset.sum_comm
              _ = ∑ k₁ : G, ∑ h₁ : G, ∑ h₂ : G, ∑ k₂ : G, ∑ h₃ : G, ∑ k₃ : G, _ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
                      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
              _ = ∑ k₁ : G, ∑ h₁ : G, ∑ k₂ : G, ∑ h₂ : G, ∑ h₃ : G, ∑ k₃ : G, _ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
              _ = ∑ k₁ : G, ∑ k₂ : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, ∑ k₃ : G, _ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = ∑ k₁ : G, ∑ k₂ : G, ∑ h₁ : G, ∑ h₂ : G, ∑ k₃ : G, ∑ h₃ : G, _ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
                      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))))
              _ = ∑ k₁ : G, ∑ k₂ : G, ∑ h₁ : G, ∑ k₃ : G, ∑ h₂ : G, ∑ h₃ : G, _ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
                      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
              _ = ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, _ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          rw [hswap]
          refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ =>
            Finset.sum_congr rfl (fun k₃ _ => Finset.sum_congr rfl (fun h₁ _ =>
              Finset.sum_congr rfl (fun h₂ _ => Finset.sum_congr rfl (fun h₃ _ => ?_))))))
          rw [g3_expand]
          have hD_cancel : D h₁ h₂ h₃ - D (h₁ + k₁) (h₂ + k₂) (h₃ + k₃) =
              -(D k₁ h₂ h₃ + D k₁ h₂ k₃ + D k₁ k₂ h₃ + D k₁ k₂ k₃) +
              -(D h₁ k₂ h₃ + D h₁ k₂ k₃) + -(D h₁ h₂ k₃) := by
            simp only [map_add, LinearMap.add_apply]; ring
          have hch : (ZMod.stdAddChar (D h₁ h₂ h₃ - D (h₁ + k₁) (h₂ + k₂) (h₃ + k₃)) : ℂ) =
              (ZMod.stdAddChar (-(D k₁ h₂ h₃ + D k₁ h₂ k₃ + D k₁ k₂ h₃ + D k₁ k₂ k₃)) : ℂ) *
              (ZMod.stdAddChar (-(D h₁ k₂ h₃ + D h₁ k₂ k₃)) : ℂ) *
              (ZMod.stdAddChar (-(D h₁ h₂ k₃)) : ℂ) := by
            rw [hD_cancel, stdAddChar_add, stdAddChar_add]
          rw [hch]; ring
  -- Step 3: Bound each ‖Sx x k₁ k₂ k₃‖^8 via box_U3 on G
  have hSx_box : ∀ x k₁ k₂ k₃ : G, ‖Sx x k₁ k₂ k₃‖ ^ 8 ≤ (p : ℝ) ^ (20 * n) * (u3Sum g).re := by
    intro x k₁ k₂ k₃
    let ψ0 : G → ℂ := fun u => star (g (x + u))
    let φ₁ : G → G → ℂ := fun h₂ h₃ =>
      g x * star (g (x + h₂)) * star (g (x + h₃)) * g (x + h₂ + h₃) *
        ZMod.stdAddChar (-(D k₁ h₂ h₃ + D k₁ h₂ k₃ + D k₁ k₂ h₃ + D k₁ k₂ k₃))
    let φ₂ : G → G → ℂ := fun h₁ h₃ =>
      star (g (x + h₁)) * g (x + h₁ + h₃) * ZMod.stdAddChar (-(D h₁ k₂ h₃ + D h₁ k₂ k₃))
    let φ₃ : G → G → ℂ := fun h₁ h₂ =>
      g (x + h₁ + h₂) * ZMod.stdAddChar (-(D h₁ h₂ k₃))
    have hφ₁ : ∀ h₂ h₃ : G, ‖φ₁ h₂ h₃‖ ≤ 1 := fun h₂ h₃ => by
      simp only [φ₁, norm_mul, norm_star, norm_stdAddChar, mul_one]
      exact mul_le_one_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (norm_nonneg _)
        (mul_le_one_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
          (mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hg _) (hg _)) (hg _))
        (hg _)
    have hφ₂ : ∀ h₁ h₃ : G, ‖φ₂ h₁ h₃‖ ≤ 1 := fun h₁ h₃ => by
      simp only [φ₂, norm_mul, norm_star, norm_stdAddChar, mul_one]
      exact mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hg _) (hg _)
    have hφ₃ : ∀ h₁ h₂ : G, ‖φ₃ h₁ h₂‖ ≤ 1 := fun h₁ h₂ => by
      simp only [φ₃, norm_mul, norm_stdAddChar, mul_one]; exact hg _
    have hbox := box_U3 (H := G) ψ0 φ₁ φ₂ φ₃ hφ₁ hφ₂ hφ₃
    have hsum_eq : Sx x k₁ k₂ k₃ =
        ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G, ψ0 (h₁ + h₂ + h₃) * φ₁ h₂ h₃ * φ₂ h₁ h₃ * φ₃ h₁ h₂ := by
      dsimp only [Sx, ψ0, φ₁, φ₂, φ₃]
      refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ =>
        Finset.sum_congr rfl (fun h₃ _ => ?_)))
      have ea : x + (h₁ + h₂ + h₃) = x + h₁ + h₂ + h₃ := by abel
      rw [ea]
    rw [hsum_eq]
    have hcardG : (Fintype.card G : ℝ) ^ 20 = (p : ℝ) ^ (20 * n) := by
      have hc : (Fintype.card G : ℝ) = (p : ℝ) ^ n := by exact_mod_cast card_vec (p := p) n
      rw [hc, ← pow_mul, mul_comm n 20]
    have hu3 : (u3Sum ψ0).re = (u3Sum g).re := by
      change (u3Sum (fun u => star (g (x + u)))).re = (u3Sum g).re
      rw [u3Sum_star (fun u => g (x + u)), u3Sum_shift x g]
    rw [hcardG, hu3] at hbox
    exact hbox
  -- Step 4: Maximize ‖Sx x k₁ k₂ k₃‖ over G^4 and raise to 8th power
  have hne4 : (Finset.univ : Finset (G × G × G × G)).Nonempty :=
    ⟨(0, 0, 0, 0), Finset.mem_univ _⟩
  obtain ⟨t0, _, ht0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (G × G × G × G))
    (fun t => ‖Sx t.1 t.2.1 t.2.2.1 t.2.2.2‖) hne4
  have hle_max : μ * tbias D ≤ ((p : ℝ) ^ (3 * n))⁻¹ * ‖Sx t0.1 t0.2.1 t0.2.2.1 t0.2.2.2‖ := by
    rw [hprod_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have htri : ‖∑ x : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, Sx x k₁ k₂ k₃‖ ≤
        (p : ℝ) ^ (4 * n) * ‖Sx t0.1 t0.2.1 t0.2.2.1 t0.2.2.2‖ := by
      have hprod : ∑ x : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, Sx x k₁ k₂ k₃ =
          ∑ t : G × G × G × G, Sx t.1 t.2.1 t.2.2.1 t.2.2.2 := by
        simp only [Fintype.sum_prod_type]
      rw [hprod]
      calc ‖∑ t : G × G × G × G, Sx t.1 t.2.1 t.2.2.1 t.2.2.2‖
          ≤ ∑ t : G × G × G × G, ‖Sx t.1 t.2.1 t.2.2.1 t.2.2.2‖ := norm_sum_le _ _
        _ ≤ ∑ _t : G × G × G × G, ‖Sx t0.1 t0.2.1 t0.2.2.1 t0.2.2.2‖ :=
            Finset.sum_le_sum (fun t _ => ht0_max t (Finset.mem_univ t))
        _ = (p : ℝ) ^ (4 * n) * ‖Sx t0.1 t0.2.1 t0.2.2.1 t0.2.2.2‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
              G, card_vec, Nat.cast_pow, ← pow_add]
            congr 2; omega
    calc ((p : ℝ) ^ (7 * n))⁻¹ * ‖∑ x : G, ∑ k₁ : G, ∑ k₂ : G, ∑ k₃ : G, Sx x k₁ k₂ k₃‖
        ≤ ((p : ℝ) ^ (7 * n))⁻¹ * ((p : ℝ) ^ (4 * n) * ‖Sx t0.1 t0.2.1 t0.2.2.1 t0.2.2.2‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt (p_pow_pos (7 * n))))
      _ = ((p : ℝ) ^ (3 * n))⁻¹ * ‖Sx t0.1 t0.2.1 t0.2.2.1 t0.2.2.2‖ := by
          have h7 : (p : ℝ) ^ (7 * n) = (p : ℝ) ^ (4 * n) * (p : ℝ) ^ (3 * n) := by
            rw [← pow_add]; congr 1; omega
          rw [h7]
          field_simp [ne_of_gt (p_pow_pos (4 * n) (p := p)), ne_of_gt (p_pow_pos (3 * n) (p := p))]
  have h15 : μ ^ 15 ≤ μ * tbias D := by
    rw [show μ ^ 15 = μ * μ ^ 14 by ring]
    exact mul_le_mul_of_nonneg_left hbias_ge (norm_nonneg _)
  have h120 := pow_le_pow_left₀ (by positivity) (le_trans h15 hle_max) 8
  rw [show (μ ^ 15) ^ 8 = μ ^ 120 by ring, mul_pow, inv_pow, ← pow_mul,
    show 3 * n * 8 = 24 * n by omega] at h120
  calc μ ^ 120
      ≤ ((p : ℝ) ^ (24 * n))⁻¹ * ‖Sx t0.1 t0.2.1 t0.2.2.1 t0.2.2.2‖ ^ 8 := h120
    _ ≤ ((p : ℝ) ^ (24 * n))⁻¹ * ((p : ℝ) ^ (20 * n) * (u3Sum g).re) :=
        mul_le_mul_of_nonneg_left (hSx_box t0.1 t0.2.1 t0.2.2.1 t0.2.2.2)
          (inv_nonneg.mpr (le_of_lt (p_pow_pos (24 * n))))
    _ = ((p : ℝ) ^ (4 * n))⁻¹ * (u3Sum g).re := by
        have h24 : (p : ℝ) ^ (24 * n) = (p : ℝ) ^ (20 * n) * (p : ℝ) ^ (4 * n) := by
          rw [← pow_add]; congr 1; omega
        rw [h24]
        field_simp [ne_of_gt (p_pow_pos (20 * n) (p := p)), ne_of_gt (p_pow_pos (4 * n) (p := p))]

/-- Full Reverse Transfer: `inv₂ c A` + `agr d E` → `U^4` inverse with correlation
    `c * (d * δ ^ (256 * E)) ^ (120 * A)`. -/
lemma reverse_transfer (hp5 : 5 ≤ p) (A c : ℝ) (_hA : 1 ≤ A) (_hc0 : 0 < c) (_hc1 : c ≤ 1)
    (hinv2 : ∀ n : ℕ,
      let V := Fin n → ZMod p
      ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let D := fun h : Fin (2 + 1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
      δ ^ (2 ^ (2 + 1) : ℕ) ≤ ((((p : ℂ) ^ n) ^ (2 + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2 + 1) → V, D h x).re →
      ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
      c * δ ^ A ≤ ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖)
    (d E : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) (hE0 : 0 < E)
    (hagr : ∀ (n' m' : ℕ) (a : (Fin n' → ZMod p) → Fin m' → ZMod p),
      let V := Fin n' → ZMod p
      let ok := fun z : V × (Fin 3 → V) =>
        (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0
      ∃ Q : Fin m' → MvPolynomial (Fin n') (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) ∧
        d * (((Finset.univ.filter ok).card : ℝ) / (p : ℝ) ^ (4 * n')) ^ E ≤
          ((Finset.univ.filter (fun x => ∀ i, a x i = MvPolynomial.eval x (Q i))).card : ℝ) /
            (p : ℝ) ^ n')
    (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hU4 : δ ^ (2 ^ (3 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ *
        ∑ x : Fin n → ZMod p, ∑ h : Fin (3 + 1) → Fin n → ZMod p,
          (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f x).re) :
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
      c * (d * δ ^ (256 * E)) ^ (120 * A) ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ := by
  let G := Fin n → ZMod p
  let γ : ℝ := d * δ ^ (256 * E)
  have hγ_pos : 0 < γ := mul_pos hd0 (Real.rpow_pos_of_pos hδ0 _)
  have hγ_le1 : γ ≤ 1 := by
    have hrp : δ ^ (256 * E) ≤ 1 := Real.rpow_le_one (le_of_lt hδ0) hδ1 (by positivity)
    exact mul_le_one_nonneg (le_of_lt hd0) (Real.rpow_nonneg (le_of_lt hδ0) _) hd1 hrp
  -- Part 1: weighted quadratic agreement
  obtain ⟨Q, hQ_deg, hQ_w⟩ := reverse_weighted_agreement d E hd0 hd1 hE0 hagr n f hf δ hδ0 hδ1 hU4
  -- Part 2a: trilinear correlation
  obtain ⟨T, hT_corr⟩ := weighted_agreement_to_trilinear n f hf Q hQ_deg γ (le_of_lt hγ_pos) hQ_w
  -- Part 2b: symmetrize cubic twist
  obtain ⟨P, hP_deg, hP_u3⟩ := symmetrize_cubic_twist hp5 n f hf T
  let g : G → ℂ := fun x => f x * ZMod.stdAddChar (-(MvPolynomial.eval x P))
  have hg : ∀ x : G, ‖g x‖ ≤ 1 := fun x => by
    simp only [g, norm_mul, norm_stdAddChar, mul_one]; exact hf x
  -- Threshold θ = γ ^ 120 ∈ (0, 1], abstracted to avoid deep npowRec unfolding
  obtain ⟨θ, hθ_eq⟩ : ∃ θ : ℝ, θ = (γ ^ 10) ^ 12 := ⟨(γ ^ 10) ^ 12, rfl⟩
  have hθ_pos : 0 < θ := by
    rw [hθ_eq]
    exact pow_pos (pow_pos hγ_pos 10) 12
  have hθ_le1 : θ ≤ 1 := by
    rw [hθ_eq]
    exact pow_le_one₀ (pow_nonneg (le_of_lt hγ_pos) 10) (pow_le_one₀ (le_of_lt hγ_pos) hγ_le1)
  have hU3_eq : ((((p : ℂ) ^ n) ^ (2 + 2 : ℕ))⁻¹ *
      ∑ x : G, ∑ h : Fin (2 + 1) → G,
        (List.ofFn h).foldr (fun u g' x => g' x * star (g' (x + u))) g x).re =
      ((p : ℝ) ^ (4 * n))⁻¹ * (u3Sum g).re := by
    have hcast : (((p : ℂ) ^ n) ^ (2 + 2 : ℕ))⁻¹ = ↑(((p : ℝ) ^ (4 * n))⁻¹) := by
      push_cast; rw [← pow_mul, mul_comm n 4]
    rw [hcast, Complex.re_ofReal_mul]
    apply congrArg (HMul.hMul _)
    apply congrArg Complex.re
    let e3 : (Fin 3 → G) ≃ G × G × G :=
      { toFun := fun h => (h 0, h 1, h 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun h => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    unfold u3Sum
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine (Fintype.sum_equiv e3 _ (fun t : G × G × G => g3 t.1 t.2.1 t.2.2 g x) (fun h => ?_)).trans ?_
    · exact foldr_g3_eq g h x
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)
  have hU3_g : θ ^ (2 ^ (2 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (2 + 2 : ℕ))⁻¹ *
        ∑ x : G, ∑ h : Fin (2 + 1) → G,
          (List.ofFn h).foldr (fun u g' x => g' x * star (g' (x + u))) g x).re := by
    rw [hU3_eq]
    let μ := ‖((p : ℂ) ^ (4 * n))⁻¹ * ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
      g3 h₁ h₂ h₃ f x * ZMod.stdAddChar (T h₁ h₂ h₃)‖
    have hγ8_le_μ : γ ^ 8 ≤ μ :=
      le_trans (pow_le_pow_of_le_one (le_of_lt hγ_pos) hγ_le1 (by omega)) hT_corr
    have hpow8 : θ ^ (2 ^ (2 + 1) : ℕ) = ((γ ^ 8) ^ 10) ^ 12 := by
      rw [show (2 ^ (2 + 1) : ℕ) = 8 by norm_num, hθ_eq]; ring
    have hμ_step : ((γ ^ 8) ^ 10) ^ 12 ≤ (μ ^ 10) ^ 12 :=
      pow_le_pow_left₀ (pow_nonneg (pow_nonneg (le_of_lt hγ_pos) 8) 10)
        (pow_le_pow_left₀ (pow_nonneg (le_of_lt hγ_pos) 8) hγ8_le_μ 10) 12
    have hμ_eq : (μ ^ 10) ^ 12 = μ ^ 120 := by ring
    rw [hpow8]
    exact le_trans hμ_step (by rw [hμ_eq]; exact hP_u3)
  -- Apply hinv2 to g at threshold θ
  obtain ⟨Q₂, hQ₂_deg, hQ₂_corr⟩ := hinv2 n g hg θ hθ_pos hθ_le1 hU3_g
  refine ⟨P + Q₂, ?_, ?_⟩
  · have h := MvPolynomial.totalDegree_add P Q₂
    omega
  · have hsum_eq : ∑ x : G, g x * ZMod.stdAddChar (-(MvPolynomial.eval x Q₂)) =
        ∑ x : G, f x * ZMod.stdAddChar (-(MvPolynomial.eval x (P + Q₂))) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [g, map_add, mul_assoc, ← stdAddChar_add]
      apply congrArg (HMul.hMul _)
      apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
      ring
    rw [← hsum_eq]
    have hpow_eq : (d * δ ^ (256 * E)) ^ (120 * A) = θ ^ A := by
      have hθ120 : θ = γ ^ (120 : ℕ) := by rw [hθ_eq]; ring
      rw [hθ120, ← Real.rpow_natCast γ 120, ← Real.rpow_mul (le_of_lt hγ_pos)]
      norm_cast
    rw [hpow_eq]
    exact hQ₂_corr

end ReversePart2

end Conjectures.BenGreen.U4AgreementAux
