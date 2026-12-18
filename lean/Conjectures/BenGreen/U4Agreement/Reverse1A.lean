import Mathlib
import Conjectures.BenGreen.U4Agreement.Common
import Conjectures.BenGreen.U4Agreement.Forward

namespace Conjectures.BenGreen.U4AgreementAux

open scoped BigOperators Classical
open Finset

/-! ## Section 5A: Reverse Part 1 building blocks (`one_step_genconvolv`, cubes, Chernoff, quad family) -/

section ReversePart1A

variable {p : ℕ} [Fact p.Prime]

lemma avg_sq_le {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 2 ≤
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x ^ 2 := by
  have hc : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ x : α, g x) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ x : α, g x ^ 2 := by
    simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := g)
  rw [mul_pow, inv_pow]
  have hne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hc
  have h1 : ((Fintype.card α : ℝ) ^ 2)⁻¹ * (∑ x : α, g x) ^ 2 ≤
      ((Fintype.card α : ℝ) ^ 2)⁻¹ * ((Fintype.card α : ℝ) * ∑ x : α, g x ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))
  refine le_trans h1 ?_
  have heq : ((Fintype.card α : ℝ) ^ 2)⁻¹ * ((Fintype.card α : ℝ) * ∑ x : α, g x ^ 2) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x ^ 2 := by
    field_simp [hne]
  exact le_of_eq heq

lemma avg_pow16_le {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 16 ≤
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x ^ 16 := by
  have hc0 : (0 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h0 : 0 ≤ (Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x :=
    mul_nonneg hc0 (Finset.sum_nonneg (fun x _ => hg x))
  have h2 := avg_sq_le g
  have h4 : ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 4 ≤
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x ^ 4 := by
    have s := pow_le_pow_left₀ (sq_nonneg _) h2 2
    have t := avg_sq_le (fun x => g x ^ 2)
    have e1 : (((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 2) ^ 2 =
        ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 4 := by ring
    have e2 : ∀ x, (g x ^ 2) ^ 2 = g x ^ 4 := fun x => by ring
    simp_rw [e2] at t
    rw [e1] at s
    exact le_trans s t
  have h8 : ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 8 ≤
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x ^ 8 := by
    have s := pow_le_pow_left₀ (by positivity) h4 2
    have t := avg_sq_le (fun x => g x ^ 4)
    have e1 : (((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 4) ^ 2 =
        ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 8 := by ring
    have e2 : ∀ x, (g x ^ 4) ^ 2 = g x ^ 8 := fun x => by ring
    simp_rw [e2] at t
    rw [e1] at s
    exact le_trans s t
  have s := pow_le_pow_left₀ (by positivity) h8 2
  have t := avg_sq_le (fun x => g x ^ 8)
  have e1 : (((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 8) ^ 2 =
      ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x) ^ 16 := by ring
  have e2 : ∀ x, (g x ^ 8) ^ 2 = g x ^ 16 := fun x => by ring
  simp_rw [e2] at t
  rw [e1] at s
  exact le_trans s t

/-- Spectral weight `w(h₁, h₂, ξ) = ‖𝔼_x Δ_{h₁, h₂} f(x) e_p(ξ · x)‖²`. -/
noncomputable def wWeight (n : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (u : (Fin n → ZMod p) × (Fin n → ZMod p)) (ξ : Fin n → ZMod p) : ℝ :=
  ‖((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, g2 u.1 u.2 f x * ZMod.stdAddChar (dot ξ x)‖ ^ 2

/-- Slice average `Φ_r(h₁, h₂) = 𝔼_x Δ_{h₁, h₂, r} f(x)`. -/
noncomputable def phiR (n : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (r : Fin n → ZMod p) (u : (Fin n → ZMod p) × (Fin n → ZMod p)) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, g3 u.1 u.2 r f x

/-- Slice `L²` energy `J(r) = 𝔼_{h₁, h₂} ‖Φ_r(h₁, h₂)‖²`. -/
noncomputable def JVal (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (r : Fin n → ZMod p) : ℝ :=
  ((p : ℝ) ^ (2 * n))⁻¹ *
    ∑ u : (Fin n → ZMod p) × (Fin n → ZMod p), ‖phiR n f r u‖ ^ 2

lemma wWeight_nonneg (n : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (u : (Fin n → ZMod p) × (Fin n → ZMod p)) (ξ : Fin n → ZMod p) :
    0 ≤ wWeight n f u ξ := sq_nonneg _

lemma JVal_nonneg (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (r : Fin n → ZMod p) :
    0 ≤ JVal n f r :=
  mul_nonneg (inv_nonneg.mpr (le_of_lt (p_pow_pos (2 * n))))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma g3_eq_g1_g2 {H : Type*} [AddCommGroup H] (h₁ h₂ h₃ : H) (f : H → ℂ) (x : H) :
    g3 h₁ h₂ h₃ f x = g1 h₃ (g2 h₁ h₂ f) x := by
  have h : g3 h₁ h₂ h₃ f x = g1 h₁ (g1 h₂ (g1 h₃ f)) x := rfl
  rw [h]
  have e1 : g1 h₂ (g1 h₃ f) = g1 h₃ (g1 h₂ f) := funext (fun u => g1_comm h₂ h₃ f u)
  rw [e1]
  exact g1_comm h₁ h₃ (g1 h₂ f) x

lemma wWeight_eq_g3 (n : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (u : (Fin n → ZMod p) × (Fin n → ZMod p)) (ξ : Fin n → ZMod p) :
    ((wWeight n f u ξ : ℝ) : ℂ) =
      ((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
        g3 u.1 u.2 h₃ f x * ZMod.stdAddChar (-(dot ξ h₃)) := by
  unfold wWeight
  set Z : ℂ := ((p : ℂ) ^ n)⁻¹ *
    ∑ x : Fin n → ZMod p, g2 u.1 u.2 f x * ZMod.stdAddChar (dot ξ x)
  have hZ : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * star Z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
  rw [hZ]
  simp only [Z, star_mul', star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast,
    map_sum, map_mul]
  have hpow : ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ = ((p : ℂ) ^ (2 * n))⁻¹ := by
    rw [← mul_inv, ← pow_add]; congr 2; omega
  have hstep1 : (((p : ℂ) ^ n)⁻¹ * ∑ x, g2 u.1 u.2 f x * ZMod.stdAddChar (dot ξ x)) *
        (((p : ℂ) ^ n)⁻¹ * ∑ y, (starRingEnd ℂ) (g2 u.1 u.2 f y) *
          (starRingEnd ℂ) (ZMod.stdAddChar (dot ξ y) : ℂ)) =
      ((p : ℂ) ^ (2 * n))⁻¹ *
        ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
          (g2 u.1 u.2 f x * star (g2 u.1 u.2 f y)) *
          ((ZMod.stdAddChar (dot ξ x) : ℂ) * star (ZMod.stdAddChar (dot ξ y) : ℂ)) := by
    calc _ = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
          ((∑ x, g2 u.1 u.2 f x * ZMod.stdAddChar (dot ξ x)) *
           (∑ y, star (g2 u.1 u.2 f y) * star (ZMod.stdAddChar (dot ξ y) : ℂ))) := by
            simp only [Complex.star_def]; ring
      _ = _ := by
            rw [hpow]
            apply congrArg (HMul.hMul _)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [hstep1]
  apply congrArg (HMul.hMul _)
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h₃ => ?_)).symm
  change g3 u.1 u.2 h₃ f x * ZMod.stdAddChar (-(dot ξ h₃)) =
    (g2 u.1 u.2 f x * star (g2 u.1 u.2 f (x + h₃))) *
    ((ZMod.stdAddChar (dot ξ x) : ℂ) * star (ZMod.stdAddChar (dot ξ (x + h₃)) : ℂ))
  have hA : g3 u.1 u.2 h₃ f x = g2 u.1 u.2 f x * star (g2 u.1 u.2 f (x + h₃)) :=
    g3_eq_g1_g2 u.1 u.2 h₃ f x
  have hB : (ZMod.stdAddChar (-(dot ξ h₃)) : ℂ) =
      (ZMod.stdAddChar (dot ξ x) : ℂ) * star (ZMod.stdAddChar (dot ξ (x + h₃)) : ℂ) := by
    rw [star_stdAddChar, ← stdAddChar_add, dot_add_right]
    exact congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ)) (by ring)
  rw [hA, hB]

lemma phiR_eq_sum_wWeight (n : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (r : Fin n → ZMod p) (u : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    phiR n f r u =
      ∑ ξ : Fin n → ZMod p, (wWeight n f u ξ : ℂ) * ZMod.stdAddChar (dot ξ r) := by
  symm
  have h1 : ∀ ξ : Fin n → ZMod p,
      (wWeight n f u ξ : ℂ) * (ZMod.stdAddChar (dot ξ r) : ℂ) =
      ((p : ℂ) ^ (2 * n))⁻¹ * ∑ x : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
        g3 u.1 u.2 h₃ f x * (ZMod.stdAddChar (dot ξ (r - h₃)) : ℂ) := by
    intro ξ
    rw [wWeight_eq_g3, mul_assoc]
    apply congrArg (HMul.hMul _)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun h₃ _ => ?_)
    rw [mul_assoc]
    apply congrArg (HMul.hMul _)
    rw [← stdAddChar_add, dot_sub_right]
    exact congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ)) (by ring)
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have hswap : ∑ ξ : Fin n → ZMod p, ∑ x : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
        g3 u.1 u.2 h₃ f x * (ZMod.stdAddChar (dot ξ (r - h₃)) : ℂ) =
      ∑ x : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p, ∑ ξ : Fin n → ZMod p,
        g3 u.1 u.2 h₃ f x * (ZMod.stdAddChar (dot ξ (r - h₃)) : ℂ) := by
    calc _ = ∑ x : Fin n → ZMod p, ∑ ξ : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
              g3 u.1 u.2 h₃ f x * (ZMod.stdAddChar (dot ξ (r - h₃)) : ℂ) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  have hinner : ∀ x : Fin n → ZMod p,
      ∑ h₃ : Fin n → ZMod p, ∑ ξ : Fin n → ZMod p,
        g3 u.1 u.2 h₃ f x * (ZMod.stdAddChar (dot ξ (r - h₃)) : ℂ) =
      g3 u.1 u.2 r f x * (p : ℂ) ^ n := by
    intro x
    have horth : ∀ h₃ : Fin n → ZMod p,
        ∑ ξ : Fin n → ZMod p, g3 u.1 u.2 h₃ f x * (ZMod.stdAddChar (dot ξ (r - h₃)) : ℂ) =
        if r - h₃ = 0 then g3 u.1 u.2 h₃ f x * (p : ℂ) ^ n else 0 := by
      intro h₃
      rw [← Finset.mul_sum]
      have hcomm : ∀ ξ : Fin n → ZMod p, dot ξ (r - h₃) = dot (r - h₃) ξ :=
        fun ξ => dot_comm ξ (r - h₃)
      simp_rw [hcomm]
      rw [sum_stdAddChar_dot]
      split_ifs <;> simp
    simp_rw [horth]
    rw [Finset.sum_eq_single r]
    · simp only [sub_self, ite_true]
    · intro h₃ _ hne
      have hne' : r - h₃ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      simp only [hne', ite_false]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  unfold phiR
  rw [← Finset.sum_mul, ← mul_assoc]
  have hpow : (p : ℂ) ^ (2 * n) = (p : ℂ) ^ n * (p : ℂ) ^ n := by
    rw [← pow_add]; congr 1; omega
  have hne : (p : ℂ) ^ n ≠ 0 := p_pow_ne_zero_C n
  have hfac : ((p : ℂ) ^ (2 * n))⁻¹ * (p : ℂ) ^ n = ((p : ℂ) ^ n)⁻¹ := by
    rw [hpow]; field_simp [hne]
  rw [mul_comm (((p : ℂ) ^ (2 * n))⁻¹ * _), ← mul_assoc, mul_comm ((p : ℂ) ^ n), hfac]

lemma norm_phiR_le (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (r : Fin n → ZMod p) (u : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    ‖phiR n f r u‖ ≤ 1 := by
  unfold phiR
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have htri : ‖∑ x : Fin n → ZMod p, g3 u.1 u.2 r f x‖ ≤ (p : ℝ) ^ n := by
    calc ‖∑ x : Fin n → ZMod p, g3 u.1 u.2 r f x‖
        ≤ ∑ x : Fin n → ZMod p, ‖g3 u.1 u.2 r f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin n → ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum (fun x _ => norm_g3_le u.1 u.2 r f hf x)
      _ = (p : ℝ) ^ n := by simp
  calc ((p : ℝ) ^ n)⁻¹ * ‖∑ x : Fin n → ZMod p, g3 u.1 u.2 r f x‖
      ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt (p_pow_pos n)))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt (p_pow_pos n))

lemma sum_wWeight_le_one (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (u : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    ∑ ξ : Fin n → ZMod p, wWeight n f u ξ ≤ 1 := by
  have h0 := phiR_eq_sum_wWeight n f 0 u
  have hsum_eq : phiR n f 0 u = ((∑ ξ : Fin n → ZMod p, wWeight n f u ξ : ℝ) : ℂ) := by
    rw [h0]
    push_cast
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have hd : dot ξ (0 : Fin n → ZMod p) = 0 := by simp [dot]
    rw [hd, stdAddChar_zero, mul_one]
  have hre : ∑ ξ : Fin n → ZMod p, wWeight n f u ξ = (phiR n f 0 u).re := by
    rw [hsum_eq, Complex.ofReal_re]
  rw [hre]
  exact le_trans (Complex.re_le_norm _) (norm_phiR_le n f hf 0 u)

lemma avg_JVal_eq_u4 (n : ℕ) (f : (Fin n → ZMod p) → ℂ) :
    ((p : ℝ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, JVal n f r =
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ *
        ∑ x : Fin n → ZMod p, ∑ h : Fin (3 + 1) → Fin n → ZMod p,
          (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f x).re := by
  have hfold : ∑ x : Fin n → ZMod p, ∑ h : Fin (3 + 1) → Fin n → ZMod p,
        (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f x =
      ∑ x : Fin n → ZMod p, ∑ h : Fin 4 → Fin n → ZMod p, g4 (h 0) (h 1) (h 2) (h 3) f x :=
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h _ => foldr_g4_eq f h x))
  rw [hfold]
  have hcast : (((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ = ↑(((p : ℝ) ^ (5 * n))⁻¹) := by
    push_cast; rw [← pow_mul, mul_comm n 5]
  rw [hcast, Complex.re_ofReal_mul, u4Sum_eq_sum_norm_sq]
  unfold JVal phiR
  have hnorm_in : ∀ r : Fin n → ZMod p, ∀ u : (Fin n → ZMod p) × (Fin n → ZMod p),
      ‖((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, g3 u.1 u.2 r f x‖ ^ 2 =
        ((p : ℝ) ^ (2 * n))⁻¹ * ‖∑ x : Fin n → ZMod p, g3 u.1 u.2 r f x‖ ^ 2 := by
    intro r u
    rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul, mul_comm n 2]
  simp_rw [hnorm_in, ← Finset.mul_sum]
  have hpow : ((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ (2 * n))⁻¹ * ((p : ℝ) ^ (2 * n))⁻¹ =
      ((p : ℝ) ^ (5 * n))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]; congr 2; omega
  rw [← mul_assoc, ← mul_assoc, hpow]
  apply congrArg (HMul.hMul _)
  simp_rw [Fintype.sum_prod_type]
  calc ∑ r : Fin n → ZMod p, ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        ‖∑ x : Fin n → ZMod p, g3 h₁ h₂ r f x‖ ^ 2
      = ∑ h₁ : Fin n → ZMod p, ∑ r : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
          ‖∑ x : Fin n → ZMod p, g3 h₁ h₂ r f x‖ ^ 2 := Finset.sum_comm
    _ = ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p, ∑ r : Fin n → ZMod p,
          ‖∑ x : Fin n → ZMod p, g3 h₁ h₂ r f x‖ ^ 2 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Standalone 5-variable affine bijection for generalized convolution. -/
private lemma genconvolv_bij {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G → ℂ) (Ψ : G × G → ℂ) (a b : G × G) :
    ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G,
      (star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) * Ψ (h₁, h₂) *
       F (x + h₁') * F (x + h₂') * star (F (x + h₁' + h₂')) * star (Ψ (h₁', h₂'))) =
    ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, ∑ c : G × G,
      Ψ (a + b + c) *
      (star (F (z₁ + z₂ + z₃ + b.1 - b.2 - c.2)) *
        F (z₂ + z₃ - b.2 - c.1 - c.2) * star (F (z₃ - c.1 - c.2))) *
      (star (F (z₁ + z₂ + z₃ - a.1 + a.2 - c.1)) * F (z₁ + z₃ - a.1 - c.1 - c.2)) *
      (F (z₁ + z₂ + z₃ + a.2 + b.1) * star (Ψ (a.1 - z₁, b.2 - z₂))) := by
  let K : G → G → G → G → G → ℂ := fun x h₁ h₂ h₁' h₂' =>
    star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) * Ψ (h₁, h₂) *
    F (x + h₁') * F (x + h₂') * star (F (x + h₁' + h₂')) * star (Ψ (h₁', h₂'))
  let e5 : (G × G × G × G × G) ≃ (G × G × G × G × G) :=
    { toFun := fun t =>
        let c₁ := t.1; let c₂ := t.2.1; let z₁ := t.2.2.1; let z₂ := t.2.2.2.1; let z₃ := t.2.2.2.2
        (z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂, a.1 + b.1 + c₁, a.2 + b.2 + c₂, a.1 - z₁, b.2 - z₂)
      invFun := fun s =>
        let x := s.1; let h₁ := s.2.1; let h₂ := s.2.2.1; let h₁' := s.2.2.2.1; let h₂' := s.2.2.2.2
        (h₁ - a.1 - b.1, h₂ - a.2 - b.2, a.1 - h₁', b.2 - h₂',
          x + h₁ + h₂ + h₁' + h₂' - a.1 - a.2 - b.1 - b.2)
      left_inv := fun ⟨c₁, c₂, z₁, z₂, z₃⟩ => by
        dsimp only
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> abel_nf
      right_inv := fun ⟨x, h₁, h₂, h₁', h₂'⟩ => by
        dsimp only
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> abel_nf }
  have hL : ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂' =
      ∑ s : G × G × G × G × G, K s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  change ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂' = _
  rw [hL]
  rw [← Fintype.sum_equiv e5
    (fun t => K (e5 t).1 (e5 t).2.1 (e5 t).2.2.1 (e5 t).2.2.2.1 (e5 t).2.2.2.2)
    (fun s => K s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) (fun _ => rfl)]
  have hR : ∑ t : G × G × G × G × G,
        K (e5 t).1 (e5 t).2.1 (e5 t).2.2.1 (e5 t).2.2.2.1 (e5 t).2.2.2.2 =
      ∑ c₁ : G, ∑ c₂ : G, ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G,
        K (z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂) (a.1 + b.1 + c₁) (a.2 + b.2 + c₂) (a.1 - z₁) (b.2 - z₂) := by
    simp only [Fintype.sum_prod_type]
    rfl
  rw [hR]
  let J : G × G → G → G → G → ℂ := fun c z₁ z₂ z₃ =>
    Ψ (a + b + c) *
    (star (F (z₁ + z₂ + z₃ + b.1 - b.2 - c.2)) *
      F (z₂ + z₃ - b.2 - c.1 - c.2) * star (F (z₃ - c.1 - c.2))) *
    (star (F (z₁ + z₂ + z₃ - a.1 + a.2 - c.1)) * F (z₁ + z₃ - a.1 - c.1 - c.2)) *
    (F (z₁ + z₂ + z₃ + a.2 + b.1) * star (Ψ (a.1 - z₁, b.2 - z₂)))
  have hterm : ∀ c₁ c₂ z₁ z₂ z₃ : G,
      K (z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂) (a.1 + b.1 + c₁) (a.2 + b.2 + c₂) (a.1 - z₁) (b.2 - z₂) =
      J (c₁, c₂) z₁ z₂ z₃ := by
    intro c₁ c₂ z₁ z₂ z₃
    simp only [K, J]
    have e1 : z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂ + (a.1 + b.1 + c₁) =
        z₁ + z₂ + z₃ + b.1 - b.2 - c₂ := by abel
    have e2 : z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂ + (a.2 + b.2 + c₂) =
        z₁ + z₂ + z₃ - a.1 + a.2 - c₁ := by abel
    have e3 : z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂ + (a.1 + b.1 + c₁) + (a.2 + b.2 + c₂) =
        z₁ + z₂ + z₃ + a.2 + b.1 := by abel
    have e4 : z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂ + (a.1 - z₁) =
        z₂ + z₃ - b.2 - c₁ - c₂ := by abel
    have e5' : z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂ + (b.2 - z₂) =
        z₁ + z₃ - a.1 - c₁ - c₂ := by abel
    have e6 : z₁ + z₂ + z₃ - a.1 - b.2 - c₁ - c₂ + (a.1 - z₁) + (b.2 - z₂) =
        z₃ - c₁ - c₂ := by abel
    have e7 : (a.1 + b.1 + c₁, a.2 + b.2 + c₂) = a + b + (c₁, c₂) := rfl
    rw [e3, e1, e2, e6, e4, e5', e7]
    ring
  simp_rw [hterm]
  have hprod : ∑ c₁ : G, ∑ c₂ : G, ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, J (c₁, c₂) z₁ z₂ z₃ =
      ∑ c : G × G, ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, J c z₁ z₂ z₃ :=
    (Fintype.sum_prod_type (fun c : G × G => ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, J c z₁ z₂ z₃)).symm
  rw [hprod]
  calc ∑ c : G × G, ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, J c z₁ z₂ z₃
      = ∑ z₁ : G, ∑ c : G × G, ∑ z₂ : G, ∑ z₃ : G, J c z₁ z₂ z₃ := Finset.sum_comm
    _ = ∑ z₁ : G, ∑ z₂ : G, ∑ c : G × G, ∑ z₃ : G, J c z₁ z₂ z₃ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, ∑ c : G × G, J c z₁ z₂ z₃ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

private lemma sum5_swap_ab_z {H G : Type*} [Fintype H] [Fintype G]
    (M : H → H → G → G → G → ℂ) :
    ∑ a : H, ∑ b : H, ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, M a b z₁ z₂ z₃ =
      ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, ∑ a : H, ∑ b : H, M a b z₁ z₂ z₃ := by
  calc ∑ a : H, ∑ b : H, ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, M a b z₁ z₂ z₃
      = ∑ a : H, ∑ z₁ : G, ∑ b : H, ∑ z₂ : G, ∑ z₃ : G, M a b z₁ z₂ z₃ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ z₁ : G, ∑ a : H, ∑ b : H, ∑ z₂ : G, ∑ z₃ : G, M a b z₁ z₂ z₃ := Finset.sum_comm
    _ = ∑ z₁ : G, ∑ a : H, ∑ z₂ : G, ∑ b : H, ∑ z₃ : G, M a b z₁ z₂ z₃ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ z₁ : G, ∑ z₂ : G, ∑ a : H, ∑ b : H, ∑ z₃ : G, M a b z₁ z₂ z₃ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ z₁ : G, ∑ z₂ : G, ∑ a : H, ∑ z₃ : G, ∑ b : H, M a b z₁ z₂ z₃ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
    _ = ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, ∑ a : H, ∑ b : H, M a b z₁ z₂ z₃ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

/-- One-step generalized convolution bound: `J(r)^16 ≤ p^(-8n) * (u3Sum (phiR r)).re`. -/
lemma one_step_genconvolv (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (r : Fin n → ZMod p) :
    JVal n f r ^ 16 ≤
      ((p : ℝ) ^ (8 * n))⁻¹ * (u3Sum (phiR n f r)).re := by
  let G := Fin n → ZMod p
  let H := G × G
  let F : G → ℂ := g1 r f
  have hF : ∀ x : G, ‖F x‖ ≤ 1 := fun x => norm_g1_le r f hf x
  let Ψ : H → ℂ := fun u => star (phiR n f r u)
  have hΨ : ∀ u : H, ‖Ψ u‖ ≤ 1 := fun u => by
    simp only [Ψ, norm_star]; exact norm_phiR_le n f hf r u
  -- Step 1: Express J(r) as an expectation over x of F(x) * inner(x)
  let inner : G → ℂ := fun x =>
    ((p : ℂ) ^ (2 * n))⁻¹ * ∑ h₁ : G, ∑ h₂ : G,
      star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) * Ψ (h₁, h₂)
  have hJ_eq : ((JVal n f r : ℝ) : ℂ) =
      ((p : ℂ) ^ n)⁻¹ * ∑ x : G, F x * inner x := by
    have hnorm_sq : ∀ u : H, ((‖phiR n f r u‖ : ℂ) ^ 2) = phiR n f r u * Ψ u := by
      intro u
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
    unfold JVal
    push_cast
    simp_rw [hnorm_sq]
    unfold phiR
    dsimp only [inner]
    rw [Fintype.sum_prod_type]
    have hpull1 : ((p : ℂ) ^ (2 * n))⁻¹ * ∑ h₁ : G, ∑ h₂ : G,
          (((p : ℂ) ^ n)⁻¹ * ∑ x : G, g3 h₁ h₂ r f x) * Ψ (h₁, h₂) =
        ((p : ℂ) ^ (2 * n))⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ∑ h₁ : G, ∑ h₂ : G, ∑ x : G, g3 h₁ h₂ r f x * Ψ (h₁, h₂) := by
      rw [mul_assoc]
      apply congrArg (HMul.hMul _)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h₂ _ => ?_)
      rw [mul_assoc, Finset.sum_mul]
    rw [hpull1]
    have hpull2 : ((p : ℂ) ^ n)⁻¹ * ∑ x : G, F x *
          (((p : ℂ) ^ (2 * n))⁻¹ * ∑ h₁ : G, ∑ h₂ : G,
            star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) * Ψ (h₁, h₂)) =
        ((p : ℂ) ^ (2 * n))⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ∑ x : G, ∑ h₁ : G, ∑ h₂ : G,
            F x * (star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) * Ψ (h₁, h₂)) := by
      rw [mul_comm ((p : ℂ) ^ (2 * n))⁻¹, mul_assoc]
      apply congrArg (HMul.hMul _)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← mul_assoc, mul_comm (F x), mul_assoc]
      apply congrArg (HMul.hMul _)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h₁ _ => ?_)
      rw [Finset.mul_sum]
    rw [hpull2]
    apply congrArg (HMul.hMul _)
    have hswap : ∑ h₁ : G, ∑ h₂ : G, ∑ x : G, g3 h₁ h₂ r f x * Ψ (h₁, h₂) =
        ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, g3 h₁ h₂ r f x * Ψ (h₁, h₂) := by
      calc ∑ h₁ : G, ∑ h₂ : G, ∑ x : G, g3 h₁ h₂ r f x * Ψ (h₁, h₂)
          = ∑ h₁ : G, ∑ x : G, ∑ h₂ : G, g3 h₁ h₂ r f x * Ψ (h₁, h₂) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, g3 h₁ h₂ r f x * Ψ (h₁, h₂) := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ =>
      Finset.sum_congr rfl (fun h₂ _ => ?_)))
    have hg3 : g3 h₁ h₂ r f x =
        F x * star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) := by
      change g2 h₁ h₂ F x = _
      simp only [g2, g1, star_mul', star_star]
      ring
    rw [hg3]; ring
  -- Step 2: Cauchy-Schwarz over x gives J(r)^2 ≤ 𝔼_x ‖inner x‖^2
  have hJ_sq : JVal n f r ^ 2 ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : G, ‖inner x‖ ^ 2 := by
    have hJ_le : JVal n f r ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : G, ‖inner x‖ := by
      have habs : JVal n f r = ‖((JVal n f r : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (JVal_nonneg n f r)]
      rw [habs, hJ_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (p_pow_pos n)))
      calc ‖∑ x : G, F x * inner x‖
          ≤ ∑ x : G, ‖F x * inner x‖ := norm_sum_le _ _
        _ ≤ ∑ x : G, ‖inner x‖ := Finset.sum_le_sum (fun x _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hF x))
    have hsq := pow_le_pow_left₀ (JVal_nonneg n f r) hJ_le 2
    have hcs := avg_sq_le (fun x : G => ‖inner x‖)
    have hcard : (Fintype.card G : ℝ) = (p : ℝ) ^ n := by exact_mod_cast card_vec (p := p) n
    rw [hcard] at hcs
    exact le_trans hsq hcs
  -- Step 3: Expand 𝔼_x ‖inner x‖^2 into a 5-variable sum
  let K : G → G → G → G → G → ℂ := fun x h₁ h₂ h₁' h₂' =>
    star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) * Ψ (h₁, h₂) *
    F (x + h₁') * F (x + h₂') * star (F (x + h₁' + h₂')) * star (Ψ (h₁', h₂'))
  have h5sum : ((p : ℝ) ^ n)⁻¹ * ∑ x : G, ‖inner x‖ ^ 2 =
      (((p : ℝ) ^ (5 * n))⁻¹ *
        (∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂').re) := by
    have hinner_sq : ∀ x : G, ‖inner x‖ ^ 2 =
        ((p : ℝ) ^ (4 * n))⁻¹ *
          (∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂').re := by
      intro x
      dsimp only [inner]
      rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul,
        show 2 * n * 2 = 4 * n by omega]
      apply congrArg (HMul.hMul _)
      have hpair : ∑ h₁ : G, ∑ h₂ : G,
            star (F (x + h₁)) * star (F (x + h₂)) * F (x + h₁ + h₂) * Ψ (h₁, h₂) =
          ∑ u : H, star (F (x + u.1)) * star (F (x + u.2)) * F (x + u.1 + u.2) * Ψ u :=
        (Fintype.sum_prod_type (fun u : H =>
          star (F (x + u.1)) * star (F (x + u.2)) * F (x + u.1 + u.2) * Ψ u)).symm
      rw [hpair, norm_sq_sum_eq_re]
      apply congrArg Complex.re
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun h₁' _ => Finset.sum_congr rfl (fun h₂' _ => ?_))
      simp only [K, star_mul', star_star]
      ring
    simp_rw [hinner_sq, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_inv, ← pow_add, show n + 4 * n = 5 * n by omega, Complex.re_sum]
  -- Step 4: Average over (a, b) ∈ H × H via genconvolv_bij
  let M : H → H → G → G → G → ℂ := fun a b z₁ z₂ z₃ =>
    ∑ c : H,
      Ψ (a + b + c) *
      (star (F (z₁ + z₂ + z₃ + b.1 - b.2 - c.2)) *
        F (z₂ + z₃ - b.2 - c.1 - c.2) * star (F (z₃ - c.1 - c.2))) *
      (star (F (z₁ + z₂ + z₃ - a.1 + a.2 - c.1)) * F (z₁ + z₃ - a.1 - c.1 - c.2)) *
      (F (z₁ + z₂ + z₃ + a.2 + b.1) * star (Ψ (a.1 - z₁, b.2 - z₂)))
  let T : G → G → G → ℂ := fun z₁ z₂ z₃ => ∑ a : H, ∑ b : H, M a b z₁ z₂ z₃
  have havg_ab : (p : ℂ) ^ (4 * n) *
        (∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂') =
      ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, T z₁ z₂ z₃ := by
    have hcardH : (Fintype.card H : ℂ) = (p : ℂ) ^ (2 * n) := by
      simp [H, G, Fintype.card_prod, ← pow_add, two_mul]
    calc (p : ℂ) ^ (4 * n) * (∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂')
        = ∑ _a : H, ∑ _b : H, ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂' := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardH, ← mul_assoc,
            ← pow_add]
          congr 2; omega
      _ = ∑ a : H, ∑ b : H, ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, M a b z₁ z₂ z₃ :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => genconvolv_bij F Ψ a b))
      _ = ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, T z₁ z₂ z₃ := sum5_swap_ab_z M
  -- Step 5: Bound each T(z₁, z₂, z₃) via box_U3
  have hT_box : ∀ z₁ z₂ z₃ : G,
      ‖T z₁ z₂ z₃‖ ^ 8 ≤ (p : ℝ) ^ (40 * n) * (u3Sum (phiR n f r)).re := by
    intro z₁ z₂ z₃
    let φ₁ : H → H → ℂ := fun b c =>
      star (F (z₁ + z₂ + z₃ + b.1 - b.2 - c.2)) *
        F (z₂ + z₃ - b.2 - c.1 - c.2) * star (F (z₃ - c.1 - c.2))
    let φ₂ : H → H → ℂ := fun a c =>
      star (F (z₁ + z₂ + z₃ - a.1 + a.2 - c.1)) * F (z₁ + z₃ - a.1 - c.1 - c.2)
    let φ₃ : H → H → ℂ := fun a b =>
      F (z₁ + z₂ + z₃ + a.2 + b.1) * star (Ψ (a.1 - z₁, b.2 - z₂))
    have hφ₁ : ∀ b c : H, ‖φ₁ b c‖ ≤ 1 := fun b c => by
      simp only [φ₁, norm_mul, norm_star]
      exact mul_le_one_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        (mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hF _) (hF _)) (hF _)
    have hφ₂ : ∀ a c : H, ‖φ₂ a c‖ ≤ 1 := fun a c => by
      simp only [φ₂, norm_mul, norm_star]
      exact mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hF _) (hF _)
    have hφ₃ : ∀ a b : H, ‖φ₃ a b‖ ≤ 1 := fun a b => by
      simp only [φ₃, norm_mul, norm_star]
      exact mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hF _) (hΨ _)
    have hbox := box_U3 (H := H) Ψ φ₁ φ₂ φ₃ hφ₁ hφ₂ hφ₃
    have hcardH : (Fintype.card H : ℝ) ^ 20 = (p : ℝ) ^ (40 * n) := by
      have hc : (Fintype.card H : ℝ) = (p : ℝ) ^ (2 * n) := by
        simp [H, G, Fintype.card_prod, ← pow_add, two_mul]
      rw [hc, ← pow_mul]; congr 1; omega
    have hu3 : (u3Sum Ψ).re = (u3Sum (phiR n f r)).re := u3Sum_star (phiR n f r)
    rw [hcardH, hu3] at hbox
    exact hbox
  -- Step 6: Maximize ‖T z₁ z₂ z₃‖ over (z₁, z₂, z₃) ∈ G × G × G
  have hne3 : (Finset.univ : Finset (G × G × G)).Nonempty :=
    ⟨(0, 0, 0), Finset.mem_univ _⟩
  obtain ⟨z0, _, hz0_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (G × G × G))
      (fun z => ‖T z.1 z.2.1 z.2.2‖) hne3
  have hJ2_le : JVal n f r ^ 2 ≤ ((p : ℝ) ^ (6 * n))⁻¹ * ‖T z0.1 z0.2.1 z0.2.2‖ := by
    have h1 : JVal n f r ^ 2 ≤ ((p : ℝ) ^ (9 * n))⁻¹ *
        ‖∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, T z₁ z₂ z₃‖ := by
      rw [h5sum] at hJ_sq
      have hre_eq : (∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂').re =
          ((p : ℝ) ^ (4 * n))⁻¹ * (∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, T z₁ z₂ z₃).re := by
        have hdiv : ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₁' : G, ∑ h₂' : G, K x h₁ h₂ h₁' h₂' =
            ↑(((p : ℝ) ^ (4 * n))⁻¹) * ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, T z₁ z₂ z₃ := by
          rw [← havg_ab]
          push_cast
          rw [← mul_assoc, inv_mul_cancel₀ (p_pow_ne_zero_C (4 * n)), one_mul]
        rw [hdiv, Complex.re_ofReal_mul]
      rw [hre_eq, ← mul_assoc, ← mul_inv, ← pow_add, show 5 * n + 4 * n = 9 * n by omega] at hJ_sq
      exact le_trans hJ_sq
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (inv_nonneg.mpr (le_of_lt (p_pow_pos (9 * n)))))
    have htri : ‖∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, T z₁ z₂ z₃‖ ≤
        (p : ℝ) ^ (3 * n) * ‖T z0.1 z0.2.1 z0.2.2‖ := by
      have hprod : ∑ z₁ : G, ∑ z₂ : G, ∑ z₃ : G, T z₁ z₂ z₃ =
          ∑ z : G × G × G, T z.1 z.2.1 z.2.2 := by
        simp only [Fintype.sum_prod_type]
      rw [hprod]
      calc ‖∑ z : G × G × G, T z.1 z.2.1 z.2.2‖
          ≤ ∑ z : G × G × G, ‖T z.1 z.2.1 z.2.2‖ := norm_sum_le _ _
        _ ≤ ∑ _z : G × G × G, ‖T z0.1 z0.2.1 z0.2.2‖ :=
            Finset.sum_le_sum (fun z _ => hz0_max z (Finset.mem_univ z))
        _ = (p : ℝ) ^ (3 * n) * ‖T z0.1 z0.2.1 z0.2.2‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
              G, card_vec, Nat.cast_pow, ← pow_add]
            congr 2; omega
    calc JVal n f r ^ 2
        ≤ ((p : ℝ) ^ (9 * n))⁻¹ * ((p : ℝ) ^ (3 * n) * ‖T z0.1 z0.2.1 z0.2.2‖) :=
          le_trans h1 (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt (p_pow_pos (9 * n)))))
      _ = ((p : ℝ) ^ (6 * n))⁻¹ * ‖T z0.1 z0.2.1 z0.2.2‖ := by
          have h9 : (p : ℝ) ^ (9 * n) = (p : ℝ) ^ (3 * n) * (p : ℝ) ^ (6 * n) := by
            rw [← pow_add]; congr 1; omega
          rw [h9]
          field_simp [ne_of_gt (p_pow_pos (3 * n) (p := p)), ne_of_gt (p_pow_pos (6 * n) (p := p))]
  have h16 := pow_le_pow_left₀ (sq_nonneg _) hJ2_le 8
  rw [show (JVal n f r ^ 2) ^ 8 = JVal n f r ^ 16 by ring, mul_pow, inv_pow, ← pow_mul,
    show 6 * n * 8 = 48 * n by omega] at h16
  calc JVal n f r ^ 16
      ≤ ((p : ℝ) ^ (48 * n))⁻¹ * ‖T z0.1 z0.2.1 z0.2.2‖ ^ 8 := h16
    _ ≤ ((p : ℝ) ^ (48 * n))⁻¹ * ((p : ℝ) ^ (40 * n) * (u3Sum (phiR n f r)).re) :=
        mul_le_mul_of_nonneg_left (hT_box z0.1 z0.2.1 z0.2.2)
          (inv_nonneg.mpr (le_of_lt (p_pow_pos (48 * n))))
    _ = ((p : ℝ) ^ (8 * n))⁻¹ * (u3Sum (phiR n f r)).re := by
        have h48 : (p : ℝ) ^ (48 * n) = (p : ℝ) ^ (40 * n) * (p : ℝ) ^ (8 * n) := by
          rw [← pow_add]; congr 1; omega
        rw [h48]
        field_simp [ne_of_gt (p_pow_pos (40 * n) (p := p)), ne_of_gt (p_pow_pos (8 * n) (p := p))]

/-- Combining `avg_JVal_eq_u4`, `avg_pow16_le`, and `one_step_genconvolv`:
    `δ ^ 256 ≤ p ^ (-9n) * ∑_r (u3Sum (phiR r)).re`. -/
lemma avg_U3_phiR_ge (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ)
    (hU4 : δ ^ (2 ^ (3 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ *
        ∑ x : Fin n → ZMod p, ∑ h : Fin (3 + 1) → Fin n → ZMod p,
          (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f x).re) :
    δ ^ 256 ≤ ((p : ℝ) ^ (9 * n))⁻¹ * ∑ r : Fin n → ZMod p, (u3Sum (phiR n f r)).re := by
  have h16 : δ ^ 16 ≤ ((p : ℝ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, JVal n f r := by
    rw [avg_JVal_eq_u4]
    simpa only [show (2 ^ (3 + 1) : ℕ) = 16 by norm_num] using hU4
  have hpow := pow_le_pow_left₀ (by positivity) h16 16
  rw [show (δ ^ 16) ^ 16 = δ ^ 256 by ring] at hpow
  have hj := avg_pow16_le (JVal n f) (JVal_nonneg n f)
  have hcard : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by
    exact_mod_cast card_vec (p := p) n
  rw [hcard] at hj
  have hstep : ((p : ℝ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, JVal n f r ^ 16 ≤
      ((p : ℝ) ^ (9 * n))⁻¹ * ∑ r : Fin n → ZMod p, (u3Sum (phiR n f r)).re := by
    have hsum : ∑ r : Fin n → ZMod p, JVal n f r ^ 16 ≤
        ∑ r : Fin n → ZMod p, ((p : ℝ) ^ (8 * n))⁻¹ * (u3Sum (phiR n f r)).re :=
      Finset.sum_le_sum (fun r _ => one_step_genconvolv n f hf r)
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt (p_pow_pos (p := p) n)))
    refine le_trans hmul (le_of_eq ?_)
    rw [← mul_assoc, ← mul_inv, ← pow_add, show n + 8 * n = 9 * n by omega]
  exact le_trans hpow (le_trans hj hstep)

/-! ### Cube expansion, finite product weights, Chernoff & quadratic evaluation family -/

abbrev Cube3 := Bool × Bool × Bool

def cubeVert {H : Type*} [AddCommGroup H] (u d₁ d₂ d₃ : H) (ω : Cube3) : H :=
  u + (if ω.1 then d₁ else 0) + (if ω.2.1 then d₂ else 0) + (if ω.2.2 then d₃ else 0)

def cubeSign (p : ℕ) (ω : Cube3) : ZMod p :=
  (if ω.1 then (-1 : ZMod p) else 1) *
  (if ω.2.1 then (-1 : ZMod p) else 1) *
  (if ω.2.2 then (-1 : ZMod p) else 1)

lemma d3_eq_neg_cubeSum {H : Type*} [AddCommGroup H] {m : ℕ}
    (a : H → Fin m → ZMod p) (u d₁ d₂ d₃ : H) :
    d3 d₁ d₂ d₃ a u = - ∑ ω : Cube3, cubeSign p ω • a (cubeVert u d₁ d₂ d₃ ω) := by
  ext j
  simp only [d3, d2, d1, Pi.sub_apply, Pi.neg_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    cubeVert, cubeSign, Bool.false_eq_true, ite_true, ite_false, add_zero,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma avg_g3_phiR_eq_cube_wWeight (n : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (u d₁ d₂ d₃ : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (((p : ℂ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, g3 d₁ d₂ d₃ (phiR n f r) u).re =
      ∑ ξ : Cube3 → (Fin n → ZMod p),
        if (∑ ω : Cube3, cubeSign p ω • ξ ω) = 0 then
          ∏ ω : Cube3, wWeight n f (cubeVert u d₁ d₂ d₃ ω) (ξ ω)
        else 0 := by
  have hterm : ∀ r : Fin n → ZMod p,
      g3 d₁ d₂ d₃ (phiR n f r) u =
        ∏ ω : Cube3, ∑ ξ : Fin n → ZMod p,
          (wWeight n f (cubeVert u d₁ d₂ d₃ ω) ξ : ℂ) *
            ZMod.stdAddChar (cubeSign p ω * dot ξ r) := by
    intro r
    rw [g3_expand]
    have hpos : ∀ v, phiR n f r v =
        ∑ ξ : Fin n → ZMod p, (wWeight n f v ξ : ℂ) * ZMod.stdAddChar (dot ξ r) :=
      fun v => phiR_eq_sum_wWeight n f r v
    have hneg : ∀ v, star (phiR n f r v) =
        ∑ ξ : Fin n → ZMod p, (wWeight n f v ξ : ℂ) * ZMod.stdAddChar (-(dot ξ r)) := by
      intro v
      rw [phiR_eq_sum_wWeight, Complex.star_def, map_sum]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_stdAddChar]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, cubeVert, cubeSign,
      Bool.false_eq_true, ite_true, ite_false, add_zero, one_mul, mul_one, neg_mul, mul_neg, neg_neg]
    simp only [hneg]
    simp only [hpos]
    ring
  have hprod_sum : ∀ r : Fin n → ZMod p,
      g3 d₁ d₂ d₃ (phiR n f r) u =
        ∑ ξ : Cube3 → (Fin n → ZMod p),
          (∏ ω : Cube3, (wWeight n f (cubeVert u d₁ d₂ d₃ ω) (ξ ω) : ℂ)) *
            ZMod.stdAddChar (dot (∑ ω : Cube3, cubeSign p ω • ξ ω) r) := by
    intro r
    rw [hterm r, Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    rw [Finset.prod_mul_distrib]
    apply congrArg (HMul.hMul _)
    rw [← stdAddChar_sum]
    apply congrArg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [hprod_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hsum_r : ∀ ξ : Cube3 → (Fin n → ZMod p),
      ((p : ℂ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p,
          (∏ ω : Cube3, (wWeight n f (cubeVert u d₁ d₂ d₃ ω) (ξ ω) : ℂ)) *
            ZMod.stdAddChar (dot (∑ ω : Cube3, cubeSign p ω • ξ ω) r) =
      if (∑ ω : Cube3, cubeSign p ω • ξ ω) = 0 then
        ↑(∏ ω : Cube3, wWeight n f (cubeVert u d₁ d₂ d₃ ω) (ξ ω))
      else 0 := by
    intro ξ
    rw [← Finset.mul_sum, sum_stdAddChar_dot]
    split_ifs with h0
    · rw [← mul_assoc, mul_comm ((p : ℂ) ^ n)⁻¹, mul_assoc,
        inv_mul_cancel₀ (p_pow_ne_zero_C n), mul_one]
      push_cast; rfl
    · simp
  simp_rw [hsum_r]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun ξ _ => ?_)
  split_ifs
  · exact Complex.ofReal_re _
  · exact Complex.zero_re

/-- Marginalization of a product probability weight onto an injective tuple of coordinates. -/
lemma prod_weight_marginal {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [Fintype ι] [DecidableEq ι]
    (μ : α → β → ℝ) (hsum : ∀ x, ∑ y : β, μ x y = 1)
    (v : ι → α) (hv : Function.Injective v)
    (F : (ι → β) → ℝ) :
    ∑ a : α → β, (∏ x : α, μ x (a x)) * F (fun i => a (v i)) =
      ∑ y : ι → β, (∏ i : ι, μ (v i) (y i)) * F y := by
  let S : Finset α := Finset.univ.image v
  let e : (α → β) ≃ (ι → β) × ({x : α // x ∉ S} → β) :=
    { toFun := fun a => (fun i => a (v i), fun x => a x.1)
      invFun := fun p x =>
        if hx : x ∈ S then p.1 (Classical.choose (Finset.mem_image.mp hx))
        else p.2 ⟨x, hx⟩
      left_inv := fun a => by
        funext x
        by_cases hx : x ∈ S
        · simp only [hx, dite_true]
          have hch := (Classical.choose_spec (Finset.mem_image.mp hx)).2
          rw [hch]
        · simp only [hx, dite_false]
      right_inv := fun ⟨y, g⟩ => by
        refine Prod.ext ?_ ?_
        · funext i
          have hi : v i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          simp only [hi, dite_true]
          have hch := (Classical.choose_spec (Finset.mem_image.mp hi)).2
          rw [hv hch]
        · funext ⟨x, hx⟩
          simp only [hx, dite_false] }
  rw [Fintype.sum_equiv e
    (fun a => (∏ x : α, μ x (a x)) * F (fun i => a (v i)))
    (fun p => (∏ i : ι, μ (v i) (p.1 i)) * (∏ x : {x : α // x ∉ S}, μ x.1 (p.2 x)) * F p.1)
    (fun a => ?_)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hpull : ∑ g : {x : α // x ∉ S} → β,
          (∏ i : ι, μ (v i) (y i)) * (∏ x : {x : α // x ∉ S}, μ x.1 (g x)) * F y =
        (∏ i : ι, μ (v i) (y i)) * F y *
          ∑ g : {x : α // x ∉ S} → β, ∏ x : {x : α // x ∉ S}, μ x.1 (g x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g _ => by ring)
    have hprod1 : ∑ g : {x : α // x ∉ S} → β, ∏ x : {x : α // x ∉ S}, μ x.1 (g x) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one (fun x _ => hsum x.1)
    rw [hpull, hprod1, mul_one]
  · dsimp only [e]
    rw [← Finset.prod_mul_prod_compl S (fun x => μ x (a x))]
    congr 1
    have hS : ∏ x ∈ S, μ x (a x) = ∏ i : ι, μ (v i) (a (v i)) := by
      simp only [S]
      exact Finset.prod_image (fun i _ j _ hij => hv hij)
    have hSc : ∏ x ∈ Sᶜ, μ x (a x) = ∏ x : {x : α // x ∉ S}, μ x.1 (a x.1) :=
      Finset.prod_subtype Sᶜ (fun _ => Finset.mem_compl) (fun x => μ x (a x))
    rw [hS, hSc]
    rfl

/-- Exponential generating function under a product weight. -/
lemma prod_weight_exp {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (μ : α → β → ℝ) (f : α → β → ℝ) :
    ∑ a : α → β, (∏ x : α, μ x (a x)) * Real.exp (∑ x : α, f x (a x)) =
      ∏ x : α, ∑ y : β, μ x y * Real.exp (f x y) := by
  have h : ∀ a : α → β,
      (∏ x : α, μ x (a x)) * Real.exp (∑ x : α, f x (a x)) =
      ∏ x : α, (μ x (a x) * Real.exp (f x (a x))) := by
    intro a
    rw [Real.exp_sum, Finset.prod_mul_distrib]
  simp_rw [h]
  exact (Fintype.prod_sum (fun x y => μ x y * Real.exp (f x y))).symm

/-- Elementary Chernoff factor bound for `t ∈ [0, 1]` and `q ∈ [0, 1]`. -/
lemma chernoff_factor_bound {t q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * Real.exp t + (1 - q) ≤ Real.exp (q * t + t ^ 2) := by
  have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have hb := Real.exp_bound habs (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  have hexp : Real.exp t ≤ 1 + t + t ^ 2 := by
    have h1 := (abs_le.mp hb).2
    rw [abs_of_nonneg ht0] at h1
    nlinarith [sq_nonneg t]
  have hlin : q * Real.exp t + (1 - q) ≤ 1 + (q * t + t ^ 2) := by
    nlinarith [sq_nonneg t]
  exact le_trans hlin (by linarith [Real.add_one_le_exp (q * t + t ^ 2)])

private lemma cube_pair_solve_t1 {G : Type*} [AddCommGroup G] [Fintype G]
    (ω₁ ω₂ : Cube3) (h1 : ω₁.1 ≠ ω₂.1) :
    (Finset.univ.filter (fun q : G × G × G × G =>
      cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₁ = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₂)).card =
    Fintype.card (G × G × G) := by
  refine Finset.card_bij (fun q _ => (q.1, q.2.2.1, q.2.2.2))
    (fun _ _ => Finset.mem_univ _) (fun q₁ hq₁ q₂ hq₂ heq => ?_) (fun ⟨z, t₂, t₃⟩ _ => ?_)
  · simp only [Prod.mk.injEq] at heq
    have e1 := (Finset.mem_filter.mp hq₁).2
    have e2 := (Finset.mem_filter.mp hq₂).2
    rcases heq with ⟨hz, ht2, ht3⟩
    have ht1 : q₁.2.1 = q₂.2.1 := by
      simp only [cubeVert] at e1 e2
      rw [hz, ht2, ht3] at e1
      cases hω1 : ω₁.1 <;> cases hω2 : ω₂.1
      · exact absurd (hω1.trans hω2.symm) h1
      · rw [hω1, hω2] at e1 e2
        simp only [Bool.false_eq_true, ite_true, ite_false, add_zero] at e1 e2
        have d1 : q₂.1 + (if ω₁.2.1 then q₂.2.2.1 else 0) + (if ω₁.2.2 then q₂.2.2.2 else 0) =
            q₂.1 + q₁.2.1 + (if ω₂.2.1 then q₂.2.2.1 else 0) + (if ω₂.2.2 then q₂.2.2.2 else 0) := e1
        have d2 : q₂.1 + (if ω₁.2.1 then q₂.2.2.1 else 0) + (if ω₁.2.2 then q₂.2.2.2 else 0) =
            q₂.1 + q₂.2.1 + (if ω₂.2.1 then q₂.2.2.1 else 0) + (if ω₂.2.2 then q₂.2.2.2 else 0) := e2
        have hdiff : q₁.2.1 - q₂.2.1 = 0 := by
          have hsub : (q₂.1 + q₁.2.1 + (if ω₂.2.1 then q₂.2.2.1 else 0) + (if ω₂.2.2 then q₂.2.2.2 else 0)) -
              (q₂.1 + q₂.2.1 + (if ω₂.2.1 then q₂.2.2.1 else 0) + (if ω₂.2.2 then q₂.2.2.2 else 0)) = 0 := by
            rw [← d1, ← d2, sub_self]
          rw [← hsub]; abel
        exact sub_eq_zero.mp hdiff
      · rw [hω1, hω2] at e1 e2
        simp only [Bool.false_eq_true, ite_true, ite_false, add_zero] at e1 e2
        have hdiff : q₁.2.1 - q₂.2.1 = 0 := by
          have hsub : (q₂.1 + q₁.2.1 + (if ω₁.2.1 then q₂.2.2.1 else 0) + (if ω₁.2.2 then q₂.2.2.2 else 0)) -
              (q₂.1 + q₂.2.1 + (if ω₁.2.1 then q₂.2.2.1 else 0) + (if ω₁.2.2 then q₂.2.2.2 else 0)) = 0 := by
            rw [e1, e2, sub_self]
          rw [← hsub]; abel
        exact sub_eq_zero.mp hdiff
      · exact absurd (hω1.trans hω2.symm) h1
    exact Prod.ext hz (Prod.ext ht1 (Prod.ext ht2 ht3))
  · cases hω1 : ω₁.1 <;> cases hω2 : ω₂.1
    · exact absurd (hω1.trans hω2.symm) h1
    · refine ⟨(z, (if ω₁.2.1 then t₂ else 0) + (if ω₁.2.2 then t₃ else 0) -
          (if ω₂.2.1 then t₂ else 0) - (if ω₂.2.2 then t₃ else 0), t₂, t₃), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cubeVert, hω1, hω2,
        Bool.false_eq_true, ite_true, ite_false, add_zero]
      abel
    · refine ⟨(z, (if ω₂.2.1 then t₂ else 0) + (if ω₂.2.2 then t₃ else 0) -
          (if ω₁.2.1 then t₂ else 0) - (if ω₁.2.2 then t₃ else 0), t₂, t₃), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cubeVert, hω1, hω2,
        Bool.false_eq_true, ite_true, ite_false, add_zero]
      abel
    · exact absurd (hω1.trans hω2.symm) h1

/-- Collision bound: for `k : ℕ`, at most `56 * p^(3k)` cubes in `𝔽_p^k` have a repeated vertex. -/
lemma cube_collision_bound (k : ℕ) :
    ((Finset.univ.filter (fun q : (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) =>
        ¬ Function.Injective (cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2))).card : ℝ) ≤
      56 * (p : ℝ) ^ (3 * k) := by
  let Vk := Fin k → ZMod p
  let badPairs : Finset (Cube3 × Cube3) := Finset.univ.filter (fun pr : Cube3 × Cube3 => pr.1 ≠ pr.2)
  have hbad_card : badPairs.card = 56 := by decide
  have hsub : Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
        ¬ Function.Injective (cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2)) ⊆
      badPairs.biUnion (fun pr =>
        Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
          cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 pr.1 = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 pr.2)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [Function.Injective] at hq
    push Not at hq
    rcases hq with ⟨ω₁, ω₂, heq, hne⟩
    refine Finset.mem_biUnion.mpr ⟨(ω₁, ω₂), ?_, ?_⟩
    · simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact heq
  have hpair_card : ∀ pr ∈ badPairs,
      (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
        cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 pr.1 = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 pr.2)).card =
      p ^ (3 * k) := by
    intro ⟨ω₁, ω₂⟩ hpr
    have hne : ω₁ ≠ ω₂ := (Finset.mem_filter.mp hpr).2
    have hdiff : ω₁.1 ≠ ω₂.1 ∨ ω₁.2.1 ≠ ω₂.2.1 ∨ ω₁.2.2 ≠ ω₂.2.2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    have hcard3 : Fintype.card (Vk × Vk × Vk) = p ^ (3 * k) := by
      simp [Vk, Fintype.card_prod, ← pow_add]; congr 1; omega
    rw [← hcard3]
    rcases hdiff with h1 | h2 | h3
    · convert cube_pair_solve_t1 (G := Vk) ω₁ ω₂ h1
    · -- Swap coordinates 1 and 2 via bijection
      let ω₁' : Cube3 := (ω₁.2.1, ω₁.1, ω₁.2.2)
      let ω₂' : Cube3 := (ω₂.2.1, ω₂.1, ω₂.2.2)
      have hsw : (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
          cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₁ = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₂)).card =
        (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
          cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₁' = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₂')).card := by
        refine Finset.card_bij (fun q _ => (q.1, q.2.2.1, q.2.1, q.2.2.2)) ?_ ?_ ?_
        · intro q hq
          have he := (Finset.mem_filter.mp hq).2
          simp only [cubeVert] at he
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [cubeVert, ω₁', ω₂']
          abel_nf at he ⊢; exact he
        · intro q₁ _ q₂ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2.2.1 (Prod.ext h.2.1 h.2.2.2))
        · intro q hq
          refine ⟨(q.1, q.2.2.1, q.2.1, q.2.2.2), ?_, rfl⟩
          have he := (Finset.mem_filter.mp hq).2
          simp only [cubeVert, ω₁', ω₂'] at he
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [cubeVert]
          abel_nf at he ⊢; exact he
      change (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
          cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₁ = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₂)).card = _
      rw [hsw]; convert cube_pair_solve_t1 (G := Vk) ω₁' ω₂' h2
    · -- Swap coordinates 1 and 3 via bijection
      let ω₁' : Cube3 := (ω₁.2.2, ω₁.2.1, ω₁.1)
      let ω₂' : Cube3 := (ω₂.2.2, ω₂.2.1, ω₂.1)
      have hsw : (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
          cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₁ = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₂)).card =
        (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
          cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₁' = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₂')).card := by
        refine Finset.card_bij (fun q _ => (q.1, q.2.2.2, q.2.2.1, q.2.1)) ?_ ?_ ?_
        · intro q hq
          have he := (Finset.mem_filter.mp hq).2
          simp only [cubeVert] at he
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [cubeVert, ω₁', ω₂']
          abel_nf at he ⊢; exact he
        · intro q₁ _ q₂ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2.2.2 (Prod.ext h.2.2.1 h.2.1))
        · intro q hq
          refine ⟨(q.1, q.2.2.2, q.2.2.1, q.2.1), ?_, rfl⟩
          have he := (Finset.mem_filter.mp hq).2
          simp only [cubeVert, ω₁', ω₂'] at he
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [cubeVert]
          abel_nf at he ⊢; exact he
      change (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
          cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₁ = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 ω₂)).card = _
      rw [hsw]; convert cube_pair_solve_t1 (G := Vk) ω₁' ω₂' h3
  have hle_nat : (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
        ¬ Function.Injective (cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2))).card ≤ 56 * p ^ (3 * k) := by
    calc _ ≤ (badPairs.biUnion (fun pr =>
            Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
              cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 pr.1 = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 pr.2))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ pr ∈ badPairs,
            (Finset.univ.filter (fun q : Vk × Vk × Vk × Vk =>
              cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 pr.1 = cubeVert q.1 q.2.1 q.2.2.1 q.2.2.2 pr.2)).card :=
            Finset.card_biUnion_le
      _ = ∑ _pr ∈ badPairs, p ^ (3 * k) := Finset.sum_congr rfl hpair_card
      _ = 56 * p ^ (3 * k) := by rw [Finset.sum_const, hbad_card, smul_eq_mul]
  exact_mod_cast hle_nat

/-- Every degree-≤ 2 polynomial evaluates as constant + linear + upper-triangular quadratic terms. -/
lemma quad_eval_decomp {N : ℕ} (q : MvPolynomial (Fin N) (ZMod p)) (hq : q.totalDegree ≤ 2)
    (x : Fin N → ZMod p) :
    MvPolynomial.eval x q =
      q.coeff 0 +
      (∑ i : Fin N, q.coeff (Finsupp.single i 1) * x i) +
      ∑ i : Fin N, ∑ j : Fin N,
        (if i ≤ j then q.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0) * x i * x j := by
  have hsupp : ∀ s ∈ q.support, s = 0 ∨ (∃ i : Fin N, s = Finsupp.single i 1) ∨
      (∃ i j : Fin N, i ≤ j ∧ s = Finsupp.single i 1 + Finsupp.single j 1) := by
    intro s hs
    have hd : s.sum (fun _ k => k) ≤ 2 :=
      le_trans (Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum (fun _ k => k)) hs) hq
    have hsum_eq : ∑ i ∈ s.support, s i = s.sum (fun _ k => k) := rfl
    by_cases h0 : s.support = ∅
    · left; exact Finsupp.support_eq_empty.mp h0
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hsi : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hrest_le : ∑ j ∈ s.support.erase i, s j ≤ 2 - s i := by
        have := Finset.add_sum_erase s.support (fun j => s j) hi
        omega
      by_cases hsi2 : s i = 2
      · right; right
        refine ⟨i, i, le_refl i, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [hsi2]
        · have hj0 : s j = 0 := by
            by_contra hne
            have hmem : j ∈ s.support.erase i :=
              Finset.mem_erase.mpr ⟨hji, Finsupp.mem_support_iff.mpr hne⟩
            have hle := Finset.single_le_sum (f := fun l => s l) (fun _ _ => Nat.zero_le _) hmem
            omega
          simp [hj0, Ne.symm hji]
      · have hsi1 : s i = 1 := by
          have := Finset.single_le_sum (f := fun l => s l) (fun _ _ => Nat.zero_le _) hi
          omega
        by_cases her : s.support.erase i = ∅
        · right; left
          refine ⟨i, ?_⟩
          ext j
          by_cases hji : j = i
          · subst hji; simp [hsi1]
          · have hj0 : s j = 0 := by
              by_contra hne
              have hmem : j ∈ s.support.erase i :=
                Finset.mem_erase.mpr ⟨hji, Finsupp.mem_support_iff.mpr hne⟩
              rw [her] at hmem; exact absurd hmem (Finset.notMem_empty _)
            simp [hj0, Ne.symm hji]
        · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr her
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hsj1 : s j = 1 := by
            have hpos : 1 ≤ s j :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hj).2)
            have hle := Finset.single_le_sum (f := fun l => s l) (fun _ _ => Nat.zero_le _) hj
            omega
          have hseq : s = Finsupp.single i 1 + Finsupp.single j 1 := by
            ext k
            by_cases hki : k = i
            · subst hki; simp [hsi1, Ne.symm hji]
            · by_cases hkj : k = j
              · subst hkj; simp [hsj1, hji]
              · have hk0 : s k = 0 := by
                  by_contra hne
                  have hk_er : k ∈ (s.support.erase i).erase j :=
                    Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finsupp.mem_support_iff.mpr hne⟩⟩
                  have hsum_er := Finset.add_sum_erase (s.support.erase i) (fun l => s l) hj
                  have hle := Finset.single_le_sum (f := fun l => s l) (fun _ _ => Nat.zero_le _) hk_er
                  omega
                simp [hk0, Ne.symm hki, Ne.symm hkj]
          right; right
          rcases le_total i j with hij | hji_le
          · exact ⟨i, j, hij, hseq⟩
          · exact ⟨j, i, hji_le, hseq.trans (add_comm _ _)⟩
  let S0 : Finset (Fin N →₀ ℕ) := {0}
  let S1 : Finset (Fin N →₀ ℕ) := Finset.univ.image (fun i : Fin N => Finsupp.single i 1)
  let P2 : Finset (Fin N × Fin N) := Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 ≤ ij.2)
  let S2 : Finset (Fin N →₀ ℕ) := P2.image (fun ij => Finsupp.single ij.1 1 + Finsupp.single ij.2 1)
  have hsub : q.support ⊆ S0 ∪ S1 ∪ S2 := by
    intro s hs
    rcases hsupp s hs with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    rw [Finset.mem_singleton] at hs0
    rcases Finset.mem_image.mp hs1 with ⟨i, _, hi⟩
    have := congr_fun (congr_arg DFunLike.coe (hi.trans hs0)) i
    simp at this
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro s hs01 hs2
    rcases Finset.mem_image.mp hs2 with ⟨⟨i, j⟩, _, hij⟩
    have hdeg2 : s.sum (fun _ k => k) = 2 := by
      rw [← hij, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    rcases Finset.mem_union.mp hs01 with hs0 | hs1
    · rw [Finset.mem_singleton] at hs0; subst hs0; simp at hdeg2
    · rcases Finset.mem_image.mp hs1 with ⟨k, _, rfl⟩
      rw [Finsupp.sum_single_index rfl] at hdeg2; omega
  have heval_sum : MvPolynomial.eval x q =
      ∑ s ∈ S0 ∪ S1 ∪ S2, q.coeff s * ∏ i : Fin N, x i ^ s i := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset hsub (fun s _ hs => ?_)
    have hc0 : q.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
    rw [hc0, zero_mul]
  rw [heval_sum, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  congr 1
  · congr 1
    · simp [S0]
    · rw [Finset.sum_image (fun i _ j _ hij => by
        have := congr_fun (congr_arg DFunLike.coe hij) i
        simp only [Finsupp.single_apply, ite_true] at this
        by_contra hne
        simp [Ne.symm hne] at this)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
  · have hinj2 : Set.InjOn (fun ij : Fin N × Fin N => Finsupp.single ij.1 1 + Finsupp.single ij.2 1) P2 := by
      intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
      have hle1 : i₁ ≤ j₁ := (Finset.mem_filter.mp h1).2
      have hle2 : i₂ ≤ j₂ := (Finset.mem_filter.mp h2).2
      have hval : ∀ k, (Finsupp.single i₁ 1 + Finsupp.single j₁ 1 : Fin N →₀ ℕ) k =
          (Finsupp.single i₂ 1 + Finsupp.single j₂ 1 : Fin N →₀ ℕ) k :=
        fun k => congr_fun (congr_arg DFunLike.coe heq) k
      have hi1_mem : i₁ = i₂ ∨ i₁ = j₂ := by
        have := hval i₁
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at this
        by_contra h; push Not at h
        simp [Ne.symm h.1, Ne.symm h.2] at this
      have hj1_mem : j₁ = i₂ ∨ j₁ = j₂ := by
        have := hval j₁
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at this
        by_contra h; push Not at h
        simp [Ne.symm h.1, Ne.symm h.2] at this
      have hi2_mem : i₂ = i₁ ∨ i₂ = j₁ := by
        have := hval i₂
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at this
        by_contra h; push Not at h
        simp only [Ne.symm h.1, Ne.symm h.2, ite_false, add_zero] at this
        omega
      have hj2_mem : j₂ = i₁ ∨ j₂ = j₁ := by
        have := hval j₂
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at this
        by_contra h; push Not at h
        simp only [Ne.symm h.1, Ne.symm h.2, ite_false, add_zero] at this
        omega
      have hmin : i₁ = i₂ := le_antisymm
        (by rcases hi2_mem with h | h <;> [exact le_of_eq h.symm; exact h ▸ hle1])
        (by rcases hi1_mem with h | h <;> [exact le_of_eq h.symm; exact h ▸ hle2])
      have hmax : j₁ = j₂ := le_antisymm
        (by rcases hj1_mem with h | h <;> [exact h ▸ hle2; exact le_of_eq h])
        (by rcases hj2_mem with h | h <;> [exact h ▸ hle1; exact le_of_eq h])
      exact Prod.ext hmin hmax
    rw [Finset.sum_image hinj2]
    have hP2_sum : ∑ ij ∈ P2, q.coeff (Finsupp.single ij.1 1 + Finsupp.single ij.2 1) *
          ∏ k : Fin N, x k ^ ((Finsupp.single ij.1 1 + Finsupp.single ij.2 1 : Fin N →₀ ℕ) k) =
        ∑ ij : Fin N × Fin N,
          (if ij.1 ≤ ij.2 then q.coeff (Finsupp.single ij.1 1 + Finsupp.single ij.2 1) else 0) *
            x ij.1 * x ij.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ⟨i, j⟩ _ => ?_)
      split_ifs with hij
      · rw [mul_assoc]; congr 1
        have hpow_add : ∀ k : Fin N,
            x k ^ ((Finsupp.single i 1 + Finsupp.single j 1 : Fin N →₀ ℕ) k) =
            x k ^ (Finsupp.single i (1 : ℕ) k) * x k ^ (Finsupp.single j (1 : ℕ) k) := by
          intro k; rw [Finsupp.add_apply, pow_add]
        simp_rw [hpow_add, Finset.prod_mul_distrib]
        have hpi : ∏ k : Fin N, x k ^ (Finsupp.single i (1 : ℕ) k) = x i := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro k _ hki; simp [hki]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hpj : ∏ k : Fin N, x k ^ (Finsupp.single j (1 : ℕ) k) = x j := by
          rw [Finset.prod_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hpi, hpj]
      · simp
    rw [hP2_sum, Fintype.sum_prod_type]

/-- Explicit parameter space for degree-≤ 2 evaluation maps `𝔽_p^N → 𝔽_p^M`. -/
abbrev QuadParams (p N M : ℕ) :=
  Fin M → ZMod p × (Fin N → ZMod p) × (Fin N → Fin N → ZMod p)

def evalQuadParams {N M : ℕ} (θ : QuadParams p N M) :
    (Fin N → ZMod p) → (Fin M → ZMod p) :=
  fun x j =>
    (θ j).1 + (∑ i : Fin N, (θ j).2.1 i * x i) +
      ∑ i₁ : Fin N, ∑ i₂ : Fin N, (θ j).2.2 i₁ i₂ * x i₁ * x i₂

noncomputable def quadEvalSet (N M : ℕ) :
    Finset ((Fin N → ZMod p) → (Fin M → ZMod p)) :=
  Finset.univ.image (evalQuadParams (p := p) (N := N) (M := M))

lemma quadEvalSet_card_le (N M : ℕ) :
    ((quadEvalSet (p := p) N M).card : ℝ) ≤ (p : ℝ) ^ (M * (N + 1) ^ 2) := by
  have h1 : (quadEvalSet (p := p) N M).card ≤ Fintype.card (QuadParams p N M) :=
    Finset.card_image_le
  have h2 : Fintype.card (QuadParams p N M) = p ^ (M * (1 + N + N * N)) := by
    simp only [QuadParams, Fintype.card_pi, Fintype.card_prod, ZMod.card,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, ← pow_add, ← pow_succ', ← pow_mul]
    congr 1; ring
  have h3 : p ^ (M * (1 + N + N * N)) ≤ p ^ (M * (N + 1) ^ 2) :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.mul_le_mul_left M (by nlinarith))
  exact_mod_cast le_trans h1 (h2 ▸ h3)

lemma mem_quadEvalSet_of_deg_le_two {N M : ℕ}
    (Q : Fin M → MvPolynomial (Fin N) (ZMod p)) (hQ : ∀ j, (Q j).totalDegree ≤ 2) :
    (fun x j => MvPolynomial.eval x (Q j)) ∈ quadEvalSet (p := p) N M := by
  let θ : QuadParams p N M := fun j =>
    ((Q j).coeff 0,
     fun i => (Q j).coeff (Finsupp.single i 1),
     fun i₁ i₂ => if i₁ ≤ i₂ then (Q j).coeff (Finsupp.single i₁ 1 + Finsupp.single i₂ 1) else 0)
  refine Finset.mem_image.mpr ⟨θ, Finset.mem_univ _, ?_⟩
  funext x j
  exact (quad_eval_decomp (Q j) (hQ j) x).symm

lemma poly_of_mem_quadEvalSet {N M : ℕ} {g : (Fin N → ZMod p) → (Fin M → ZMod p)}
    (hg : g ∈ quadEvalSet (p := p) N M) :
    ∃ Q : Fin M → MvPolynomial (Fin N) (ZMod p), (∀ j, (Q j).totalDegree ≤ 2) ∧
      ∀ x j, MvPolynomial.eval x (Q j) = g x j := by
  rcases Finset.mem_image.mp hg with ⟨θ, _, rfl⟩
  let Q : Fin M → MvPolynomial (Fin N) (ZMod p) := fun j =>
    MvPolynomial.C (θ j).1 +
    (∑ i : Fin N, MvPolynomial.C ((θ j).2.1 i) * MvPolynomial.X i) +
    ∑ i₁ : Fin N, ∑ i₂ : Fin N,
      MvPolynomial.C ((θ j).2.2 i₁ i₂) * MvPolynomial.X i₁ * MvPolynomial.X i₂
  refine ⟨Q, ?_, ?_⟩
  · intro j
    have hd1 : (∑ i : Fin N, MvPolynomial.C ((θ j).2.1 i) * MvPolynomial.X i).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
      have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C ((θ j).2.1 i)) (MvPolynomial.X i)
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at hm; omega
    have hd2 : (∑ i₁ : Fin N, ∑ i₂ : Fin N,
        MvPolynomial.C ((θ j).2.2 i₁ i₂) * MvPolynomial.X i₁ * MvPolynomial.X i₂).totalDegree ≤ 2 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i₁ _ => ?_)
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i₂ _ => ?_)
      have h1 := MvPolynomial.totalDegree_mul
        (MvPolynomial.C ((θ j).2.2 i₁ i₂) * MvPolynomial.X i₁) (MvPolynomial.X i₂)
      have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C ((θ j).2.2 i₁ i₂)) (MvPolynomial.X i₁)
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at h2
      rw [MvPolynomial.totalDegree_X] at h1
      omega
    have ha1 := MvPolynomial.totalDegree_add
      (MvPolynomial.C (θ j).1 + ∑ i : Fin N, MvPolynomial.C ((θ j).2.1 i) * MvPolynomial.X i)
      (∑ i₁ : Fin N, ∑ i₂ : Fin N,
        MvPolynomial.C ((θ j).2.2 i₁ i₂) * MvPolynomial.X i₁ * MvPolynomial.X i₂)
    have ha2 := MvPolynomial.totalDegree_add
      (MvPolynomial.C (θ j).1) (∑ i : Fin N, MvPolynomial.C ((θ j).2.1 i) * MvPolynomial.X i)
    rw [MvPolynomial.totalDegree_C] at ha2
    change (MvPolynomial.C (θ j).1 + _ + _).totalDegree ≤ 2
    omega
  · intro x j
    simp only [Q, evalQuadParams, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma totalDegree_prod_le {ι τ : Type*} (s : Finset ι)
    (g : ι → MvPolynomial τ (ZMod p)) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.totalDegree_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

lemma totalDegree_aeval_le_of_deg_le_one {σ τ : Type*}
    (f : σ → MvPolynomial τ (ZMod p)) (hf : ∀ v, (f v).totalDegree ≤ 1)
    (P : MvPolynomial σ (ZMod p)) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  have hsum : MvPolynomial.aeval f P =
      ∑ s ∈ P.support, MvPolynomial.aeval f (MvPolynomial.monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  have hm : MvPolynomial.aeval f (MvPolynomial.monomial s (P.coeff s)) =
      MvPolynomial.C (P.coeff s) * ∏ v ∈ s.support, (f v) ^ (s v) := by
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finsupp.prod, map_pow,
      MvPolynomial.aeval_X]
  rw [hm]
  have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff s)) (∏ v ∈ s.support, (f v) ^ (s v))
  rw [MvPolynomial.totalDegree_C, zero_add] at h1
  have h2 := totalDegree_prod_le s.support (fun v => (f v) ^ (s v))
  have h3 : ∑ v ∈ s.support, ((f v) ^ (s v)).totalDegree ≤ s.sum (fun _ e => e) := by
    refine Finset.sum_le_sum (fun v _ => ?_)
    calc ((f v) ^ (s v)).totalDegree ≤ s v * (f v).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ s v * 1 := Nat.mul_le_mul_left _ (hf v)
      _ = s v := mul_one _
  have h4 : s.sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum (fun _ e => e)) hs
  omega

/-- Restricting a degree-≤ 2 polynomial on `Fin (N + k)` by fixing the last `k` coordinates. -/
lemma restrict_quad_slice {N k : ℕ} (P : MvPolynomial (Fin (N + k)) (ZMod p))
    (hP : P.totalDegree ≤ 2) (z : Fin k → ZMod p) :
    ∃ Q : MvPolynomial (Fin N) (ZMod p), Q.totalDegree ≤ 2 ∧
      ∀ u : Fin N → ZMod p, MvPolynomial.eval u Q = MvPolynomial.eval (Fin.append u z) P := by
  let sub : Fin (N + k) → MvPolynomial (Fin N) (ZMod p) :=
    Fin.addCases (fun i => MvPolynomial.X i) (fun j => MvPolynomial.C (z j))
  refine ⟨MvPolynomial.aeval sub P, ?_, ?_⟩
  · refine le_trans (totalDegree_aeval_le_of_deg_le_one sub ?_ P) hP
    intro v
    refine Fin.addCases (fun i => ?_) (fun j => ?_) v
    · simp only [sub, Fin.addCases_left, MvPolynomial.totalDegree_X]; omega
    · simp only [sub, Fin.addCases_right, MvPolynomial.totalDegree_C]; omega
  · intro u
    have hcomp : ∀ R : MvPolynomial (Fin (N + k)) (ZMod p),
        MvPolynomial.eval u (MvPolynomial.aeval sub R) = MvPolynomial.eval (Fin.append u z) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p₁ v ih =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]
        congr 1
        refine Fin.addCases (fun i => ?_) (fun j => ?_) v
        · simp [sub]
        · simp [sub]
    exact hcomp P

lemma cube_lt_two_pow : ∀ m : ℕ, 10 ≤ m → m ^ 3 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have hk10 : (10 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hz : ((k : ℤ) + 1) ^ 3 ≤ 2 * (k : ℤ) ^ 3 := by nlinarith [sq_nonneg ((k : ℤ) - 10)]
      exact_mod_cast hz
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

end ReversePart1A

end Conjectures.BenGreen.U4AgreementAux
