import Mathlib
import Conjectures.BenGreen.U4Agreement.Common

namespace Conjectures.BenGreen.U4AgreementAux

open scoped BigOperators Classical
open Finset

/-! ## Section 4: Forward transfer (`inv c C → agr (c^4) (5*C/4)`) -/

section ForwardTransfer

variable {p : ℕ} [Fact p.Prime]

lemma sum_splitVec {α : Type*} [AddCommMonoid α] (n m : ℕ)
    (F : (Fin (n + m) → ZMod p) → α) :
    ∑ z : Fin (n + m) → ZMod p, F z =
      ∑ x : Fin n → ZMod p, ∑ y : Fin m → ZMod p, F (Fin.append x y) := by
  refine (Fintype.sum_equiv (splitVec n m) F
    (fun xy => F (Fin.append xy.1 xy.2))
    (fun z => ?_)).trans (Fintype.sum_prod_type _)
  congr 1
  exact ((splitVec n m).left_inv z).symm

lemma fin_append_add {n m : ℕ} (x₁ x₂ : Fin n → ZMod p) (y₁ y₂ : Fin m → ZMod p) :
    Fin.append x₁ y₁ + Fin.append x₂ y₂ = Fin.append (x₁ + x₂) (y₁ + y₂) := by
  ext k
  change Fin.append x₁ y₁ k + Fin.append x₂ y₂ k = Fin.append (x₁ + x₂) (y₁ + y₂) k
  by_cases hk : (k : ℕ) < n
  · have : k = Fin.castAdd m ⟨k.1, hk⟩ := by ext; rfl
    rw [this, Fin.append_left, Fin.append_left, Fin.append_left]; rfl
  · have hk' : (k : ℕ) - n < m := by omega
    have : k = Fin.natAdd n ⟨k.1 - n, hk'⟩ := by ext; simp; omega
    rw [this, Fin.append_right, Fin.append_right, Fin.append_right]; rfl

lemma g4_eq_g1_g3 {H : Type*} [AddCommGroup H] (h₁ h₂ h₃ h₄ : H) (f : H → ℂ) (x : H) :
    g4 h₁ h₂ h₃ h₄ f x = g1 h₄ (g3 h₁ h₂ h₃ f) x := by
  have h : g4 h₁ h₂ h₃ h₄ f x = g1 h₁ (g1 h₂ (g1 h₃ (g1 h₄ f))) x := rfl
  rw [h]
  have s1 : ∀ u, g1 h₃ (g1 h₄ f) u = g1 h₄ (g1 h₃ f) u := fun u => g1_comm h₃ h₄ f u
  have s2 : ∀ u, g1 h₂ (g1 h₄ (g1 h₃ f)) u = g1 h₄ (g1 h₂ (g1 h₃ f)) u :=
    fun u => g1_comm h₂ h₄ (g1 h₃ f) u
  have s3 : g1 h₁ (g1 h₄ (g1 h₂ (g1 h₃ f))) x = g1 h₄ (g1 h₁ (g1 h₂ (g1 h₃ f))) x :=
    g1_comm h₁ h₄ (g1 h₂ (g1 h₃ f)) x
  have e1 : g1 h₃ (g1 h₄ f) = g1 h₄ (g1 h₃ f) := funext s1
  have e2 : g1 h₂ (g1 h₄ (g1 h₃ f)) = g1 h₄ (g1 h₂ (g1 h₃ f)) := funext s2
  rw [e1, e2, s3]
  rfl

lemma u4Sum_eq_sum_norm_sq {H : Type*} [AddCommGroup H] [Fintype H] (f : H → ℂ) :
    (∑ x : H, ∑ h : Fin 4 → H, g4 (h 0) (h 1) (h 2) (h 3) f x).re =
      ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, ‖∑ x : H, g3 h₁ h₂ h₃ f x‖ ^ 2 := by
  let e4 : (Fin 4 → H) ≃ H × H × H × H :=
    { toFun := fun h => (h 0, h 1, h 2, h 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun h => by
        ext i; fin_cases i <;> rfl
      right_inv := fun t => by rfl }
  have hsum : ∑ x : H, ∑ h : Fin 4 → H, g4 (h 0) (h 1) (h 2) (h 3) f x =
      ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, ∑ x : H, ∑ y : H,
        g3 h₁ h₂ h₃ f x * star (g3 h₁ h₂ h₃ f y) := by
    have h1 : ∀ x : H, ∑ h : Fin 4 → H, g4 (h 0) (h 1) (h 2) (h 3) f x =
        ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, ∑ h₄ : H, g4 h₁ h₂ h₃ h₄ f x := by
      intro x
      refine (Fintype.sum_equiv e4 _
        (fun t : H × H × H × H => g4 t.1 t.2.1 t.2.2.1 t.2.2.2 f x)
        (fun _ => rfl)).trans ?_
      simp only [Fintype.sum_prod_type]
    simp_rw [h1]
    calc ∑ x : H, ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, ∑ h₄ : H, g4 h₁ h₂ h₃ h₄ f x
        = ∑ h₁ : H, ∑ x : H, ∑ h₂ : H, ∑ h₃ : H, ∑ h₄ : H, g4 h₁ h₂ h₃ h₄ f x := Finset.sum_comm
      _ = ∑ h₁ : H, ∑ h₂ : H, ∑ x : H, ∑ h₃ : H, ∑ h₄ : H, g4 h₁ h₂ h₃ h₄ f x :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, ∑ x : H, ∑ h₄ : H, g4 h₁ h₂ h₃ h₄ f x :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, ∑ x : H, ∑ y : H,
            g3 h₁ h₂ h₃ f x * star (g3 h₁ h₂ h₃ f y) := by
            refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ =>
              Finset.sum_congr rfl (fun h₃ _ => Finset.sum_congr rfl (fun x _ => ?_))))
            refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h₄ => ?_)
            exact g4_eq_g1_g3 h₁ h₂ h₃ h₄ f x
  rw [hsum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun h₁ _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun h₂ _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun h₃ _ => ?_)
  exact (norm_sq_sum_eq_re Finset.univ (fun x => g3 h₁ h₂ h₃ f x)).symm

/-- Encoding a vector map `a : V → W` into a unit-modulus function on `V × W ≃ Fin (n + m) → ZMod p`. -/
noncomputable def encFn (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p) :
    (Fin (n + m) → ZMod p) → ℂ :=
  fun z => ZMod.stdAddChar (dot (a (splitVec n m z).1) (splitVec n m z).2)

lemma norm_encFn_le (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p) (z : Fin (n + m) → ZMod p) :
    ‖encFn n m a z‖ ≤ 1 := by
  rw [encFn, norm_stdAddChar]

lemma d3_dot_append {n m : ℕ} (a : (Fin n → ZMod p) → Fin m → ZMod p)
    (h₁ h₂ h₃ x : Fin n → ZMod p) (k₁ k₂ k₃ y : Fin m → ZMod p) :
    d3 (Fin.append h₁ k₁) (Fin.append h₂ k₂) (Fin.append h₃ k₃)
      (fun z => dot (a (splitVec n m z).1) (splitVec n m z).2) (Fin.append x y) =
      dot (d3 h₁ h₂ h₃ a x) y +
      dot (d2 h₂ h₃ a (x + h₁)) k₁ +
      dot (d2 h₁ h₃ a (x + h₂)) k₂ +
      dot (d2 h₁ h₂ a (x + h₃)) k₃ := by
  have hsp : ∀ (u : Fin n → ZMod p) (v : Fin m → ZMod p),
      (splitVec n m (Fin.append u v)) = (u, v) :=
    fun u v => (splitVec n m).right_inv (u, v)
  simp only [d3, d2, d1, fin_append_add, hsp]
  simp only [dot_add_right, dot_sub_left]
  have e1 : x + h₂ + h₁ + h₃ = x + h₁ + h₂ + h₃ := by abel
  have e2 : x + h₂ + h₁ = x + h₁ + h₂ := by abel
  have e3 : x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ := by abel
  have e4 : x + h₃ + h₁ = x + h₁ + h₃ := by abel
  have e5 : x + h₃ + h₂ = x + h₂ + h₃ := by abel
  rw [e1, e2, e3, e4, e5]
  ring

private lemma amgm_5 (p1 p2 p3 s : ℝ) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hs : 0 < s) :
    (1 : ℝ) ≤ (2 / 5 : ℝ) * (Real.sqrt (p1 * p2 * p3) / s ^ 3) +
      (1 / 5 : ℝ) * s ^ 2 * (p1⁻¹ + p2⁻¹ + p3⁻¹) := by
  let wt : Fin 4 → ℝ := ![2 / 5, 1 / 5, 1 / 5, 1 / 5]
  let zt : Fin 4 → ℝ := ![Real.sqrt (p1 * p2 * p3) / s ^ 3, s ^ 2 / p1, s ^ 2 / p2, s ^ 2 / p3]
  have hw0 : wt 0 = 2 / 5 := rfl
  have hw1 : wt 1 = 1 / 5 := rfl
  have hw2 : wt 2 = 1 / 5 := rfl
  have hw3 : wt 3 = 1 / 5 := rfl
  have hz0 : zt 0 = Real.sqrt (p1 * p2 * p3) / s ^ 3 := rfl
  have hz1 : zt 1 = s ^ 2 / p1 := rfl
  have hz2 : zt 2 = s ^ 2 / p2 := rfl
  have hz3 : zt 3 = s ^ 2 / p3 := rfl
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ wt zt
    (fun i _ => by fin_cases i <;> norm_num [wt])
    (by simp [Fin.sum_univ_four, hw0, hw1, hw2, hw3]; norm_num)
    (fun i _ => by fin_cases i <;> simp [zt] <;> positivity)
  have hprod : ∏ i : Fin 4, zt i ^ wt i = 1 := by
    rw [Fin.prod_univ_four, hw0, hw1, hw2, hw3, hz0, hz1, hz2, hz3]
    have hsq : (Real.sqrt (p1 * p2 * p3) / s ^ 3) ^ ((2 : ℝ) / 5) =
        ((p1 * p2 * p3) / s ^ 6) ^ ((1 : ℝ) / 5) := by
      have h25 : ((2 : ℝ) / 5) = (2 : ℕ) * ((1 : ℝ) / 5) := by norm_num
      rw [h25, Real.rpow_mul (by positivity), Real.rpow_natCast, div_pow,
        Real.sq_sqrt (by positivity)]
      congr 2; ring
    rw [hsq]
    rw [← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (p1 * p2 * p3 / s ^ 6) * (s ^ 2 / p1) * (s ^ 2 / p2) * (s ^ 2 / p3) = 1 := by
      field_simp [ne_of_gt hp1, ne_of_gt hp2, ne_of_gt hp3, ne_of_gt hs]
    rw [h1, Real.one_rpow]
  rw [hprod, Fin.sum_univ_four, hw0, hw1, hw2, hw3, hz0, hz1, hz2, hz3] at ham
  linarith [show (1 / 5 : ℝ) * (s ^ 2 / p1) + (1 / 5 : ℝ) * (s ^ 2 / p2) + (1 / 5 : ℝ) * (s ^ 2 / p3) =
    (1 / 5 : ℝ) * s ^ 2 * (p1⁻¹ + p2⁻¹ + p3⁻¹) by ring]

private lemma sum_eq_fiber_sq {α β : Type*} [Fintype β] (S : Finset α) (f : α → β) :
    (∑ x ∈ S, ∑ x' ∈ S, if f x' = f x then (1 : ℂ) else 0) =
      ∑ w : β, ((S.filter (fun x => f x = w)).card : ℂ) ^ 2 := by
  have hL : ∀ w : β, ((S.filter (fun x => f x = w)).card : ℂ) ^ 2 =
      ∑ x ∈ S, ∑ x' ∈ S, if f x = w ∧ f x' = w then (1 : ℂ) else 0 := by
    intro w
    have h1 : ∀ x ∈ S, ∑ x' ∈ S, (if f x = w ∧ f x' = w then (1 : ℂ) else 0) =
        if f x = w then ((S.filter (fun x' => f x' = w)).card : ℂ) else 0 := by
      intro x _
      by_cases hx : f x = w
      · simp only [hx, true_and, ite_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      · simp only [hx, false_and, ite_false, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sq]
  symm
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.sum_eq_single (f x)]
  · simp only [true_and]
  · intro w _ hne; simp only [hne.symm, false_and, ite_false]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma u4_encFn_eq_fiber_sq (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p) :
    let V := Fin n → ZMod p
    let W := Fin m → ZMod p
    let q : V → V → V → W → W → W → ℝ := fun h₁ h₂ h₃ w₁ w₂ w₃ =>
      ((Finset.univ.filter (fun x : V =>
        d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃)).card : ℝ) /
        (p : ℝ) ^ n
    ((((p : ℂ) ^ (n + m)) ^ (3 + 2 : ℕ))⁻¹ *
      ∑ z : Fin (n + m) → ZMod p, ∑ h : Fin (3 + 1) → Fin (n + m) → ZMod p,
        (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) (encFn n m a) z).re =
      (∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
        q h₁ h₂ h₃ w₁ w₂ w₃ ^ 2) / (p : ℝ) ^ (3 * n) := by
  intro V W q
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos n
  have hfold : ∑ z : Fin (n + m) → ZMod p, ∑ h : Fin (3 + 1) → Fin (n + m) → ZMod p,
        (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) (encFn n m a) z =
      ∑ z : Fin (n + m) → ZMod p, ∑ h : Fin 4 → Fin (n + m) → ZMod p,
        g4 (h 0) (h 1) (h 2) (h 3) (encFn n m a) z := by
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun h _ => ?_))
    exact foldr_g4_eq (encFn n m a) h z
  rw [hfold]
  have hcast : (((p : ℂ) ^ (n + m)) ^ (3 + 2 : ℕ))⁻¹ = ↑(((p : ℝ) ^ (5 * (n + m)))⁻¹) := by
    push_cast; rw [← pow_mul, mul_comm (n + m) 5]
  rw [hcast, Complex.re_ofReal_mul, u4Sum_eq_sum_norm_sq]
  have h3 : ∑ u₁ : Fin (n + m) → ZMod p, ∑ u₂ : Fin (n + m) → ZMod p, ∑ u₃ : Fin (n + m) → ZMod p,
        ‖∑ z : Fin (n + m) → ZMod p, g3 u₁ u₂ u₃ (encFn n m a) z‖ ^ 2 =
      ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W,
        ‖∑ x : V, ∑ y : W, g3 (Fin.append h₁ k₁) (Fin.append h₂ k₂) (Fin.append h₃ k₃)
          (encFn n m a) (Fin.append x y)‖ ^ 2 := by
    simp_rw [sum_splitVec n m]
    refine Finset.sum_congr rfl (fun h₁ _ => ?_)
    calc ∑ k₁ : W, ∑ h₂ : V, ∑ k₂ : W, ∑ h₃ : V, ∑ k₃ : W,
          ‖∑ x : V, ∑ y : W, g3 (Fin.append h₁ k₁) (Fin.append h₂ k₂) (Fin.append h₃ k₃)
            (encFn n m a) (Fin.append x y)‖ ^ 2
        = ∑ h₂ : V, ∑ k₁ : W, ∑ k₂ : W, ∑ h₃ : V, ∑ k₃ : W, _ := Finset.sum_comm
      _ = ∑ h₂ : V, ∑ k₁ : W, ∑ h₃ : V, ∑ k₂ : W, ∑ k₃ : W, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ h₂ : V, ∑ h₃ : V, ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [h3]
  have hfix : ∀ h₁ h₂ h₃ : V,
      ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W,
        ‖∑ x : V, ∑ y : W, g3 (Fin.append h₁ k₁) (Fin.append h₂ k₂) (Fin.append h₃ k₃)
          (encFn n m a) (Fin.append x y)‖ ^ 2 =
      (p : ℝ) ^ (5 * m + 2 * n) *
        ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W, q h₁ h₂ h₃ w₁ w₂ w₃ ^ 2 := by
    intro h₁ h₂ h₃
    let Sx : Finset V := Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0)
    have hy_eval : ∀ k₁ k₂ k₃ : W,
        ∑ x : V, ∑ y : W, g3 (Fin.append h₁ k₁) (Fin.append h₂ k₂) (Fin.append h₃ k₃)
          (encFn n m a) (Fin.append x y) =
        (p : ℂ) ^ m * ∑ x ∈ Sx,
          (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x) k₁ + dot (d2 h₁ h₃ a x) k₂ +
            dot (d2 h₁ h₂ a x) k₃)) : ℂ) := by
      intro k₁ k₂ k₃
      have hstep : ∀ x : V,
          ∑ y : W, g3 (Fin.append h₁ k₁) (Fin.append h₂ k₂) (Fin.append h₃ k₃)
            (encFn n m a) (Fin.append x y) =
          if d3 h₁ h₂ h₃ a x = 0 then
            (p : ℂ) ^ m * (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x) k₁ + dot (d2 h₁ h₃ a x) k₂ +
              dot (d2 h₁ h₂ a x) k₃)) : ℂ)
          else 0 := by
        intro x
        have hterm : ∀ y : W,
            g3 (Fin.append h₁ k₁) (Fin.append h₂ k₂) (Fin.append h₃ k₃)
              (encFn n m a) (Fin.append x y) =
            (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a (x + h₁)) k₁ + dot (d2 h₁ h₃ a (x + h₂)) k₂ +
              dot (d2 h₁ h₂ a (x + h₃)) k₃)) : ℂ) *
              ZMod.stdAddChar (dot (-(d3 h₁ h₂ h₃ a x)) y) := by
          intro y
          unfold encFn
          rw [g3_stdAddChar, d3_dot_append, dot_neg_left, ← stdAddChar_add]
          congr 1; ring
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        have hdot := sum_stdAddChar_dot (-(d3 h₁ h₂ h₃ a x))
        rw [hdot]
        simp only [neg_eq_zero]
        split_ifs with h0
        · have h1 : d2 h₂ h₃ a (x + h₁) = d2 h₂ h₃ a x :=
            sub_eq_zero.mp h0
          have h2 : d2 h₁ h₃ a (x + h₂) = d2 h₁ h₃ a x := by
            rw [d3_comm12] at h0; exact sub_eq_zero.mp h0
          have h3' : d2 h₁ h₂ a (x + h₃) = d2 h₁ h₂ a x := by
            rw [d3_comm13, d3_comm23] at h0; exact sub_eq_zero.mp h0
          rw [h1, h2, h3', mul_comm]
        · simp
      simp_rw [hstep]
      rw [← Finset.sum_filter, ← Finset.mul_sum]
    simp_rw [hy_eval]
    have hnorm_pm : ∀ z : ℂ, ‖(p : ℂ) ^ m * z‖ ^ 2 = (p : ℝ) ^ (2 * m) * ‖z‖ ^ 2 := by
      intro z
      rw [norm_mul, mul_pow, norm_pow, Complex.norm_natCast, ← pow_mul, mul_comm m 2]
    simp_rw [hnorm_pm, ← Finset.mul_sum]
    have hC : (∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, ∑ x ∈ Sx, ∑ x' ∈ Sx,
        (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x) k₁ + dot (d2 h₁ h₃ a x) k₂ +
          dot (d2 h₁ h₂ a x) k₃)) : ℂ) *
        star (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x') k₁ + dot (d2 h₁ h₃ a x') k₂ +
          dot (d2 h₁ h₂ a x') k₃)) : ℂ)) =
        ((p : ℂ) ^ (3 * m)) * ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
          ((Finset.univ.filter (fun x : V =>
            d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃)).card : ℂ) ^ 2 := by
      have hswap : ∀ F : W → W → W → V → V → ℂ,
          ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, ∑ x ∈ Sx, ∑ x' ∈ Sx, F k₁ k₂ k₃ x x' =
          ∑ x ∈ Sx, ∑ x' ∈ Sx, ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, F k₁ k₂ k₃ x x' := by
        intro F
        calc ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, ∑ x ∈ Sx, ∑ x' ∈ Sx, F k₁ k₂ k₃ x x'
            = ∑ k₁ : W, ∑ k₂ : W, ∑ x ∈ Sx, ∑ k₃ : W, ∑ x' ∈ Sx, F k₁ k₂ k₃ x x' :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          _ = ∑ k₁ : W, ∑ x ∈ Sx, ∑ k₂ : W, ∑ k₃ : W, ∑ x' ∈ Sx, F k₁ k₂ k₃ x x' :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ x ∈ Sx, ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, ∑ x' ∈ Sx, F k₁ k₂ k₃ x x' :=
                Finset.sum_comm
          _ = ∑ x ∈ Sx, ∑ k₁ : W, ∑ k₂ : W, ∑ x' ∈ Sx, ∑ k₃ : W, F k₁ k₂ k₃ x x' :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
          _ = ∑ x ∈ Sx, ∑ k₁ : W, ∑ x' ∈ Sx, ∑ k₂ : W, ∑ k₃ : W, F k₁ k₂ k₃ x x' :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          _ = ∑ x ∈ Sx, ∑ x' ∈ Sx, ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, F k₁ k₂ k₃ x x' :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hswap]
      have horth : ∀ x x' : V,
          ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W,
            (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x) k₁ + dot (d2 h₁ h₃ a x) k₂ +
              dot (d2 h₁ h₂ a x) k₃)) : ℂ) *
            star (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x') k₁ + dot (d2 h₁ h₃ a x') k₂ +
              dot (d2 h₁ h₂ a x') k₃)) : ℂ) =
          if d2 h₂ h₃ a x' = d2 h₂ h₃ a x ∧ d2 h₁ h₃ a x' = d2 h₁ h₃ a x ∧
             d2 h₁ h₂ a x' = d2 h₁ h₂ a x
          then (p : ℂ) ^ (3 * m) else 0 := by
        intro x x'
        have hfac : ∀ k₁ k₂ k₃ : W,
            (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x) k₁ + dot (d2 h₁ h₃ a x) k₂ +
              dot (d2 h₁ h₂ a x) k₃)) : ℂ) *
            star (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x') k₁ + dot (d2 h₁ h₃ a x') k₂ +
              dot (d2 h₁ h₂ a x') k₃)) : ℂ) =
            (ZMod.stdAddChar (dot (d2 h₂ h₃ a x' - d2 h₂ h₃ a x) k₁) : ℂ) *
            (ZMod.stdAddChar (dot (d2 h₁ h₃ a x' - d2 h₁ h₃ a x) k₂) : ℂ) *
            (ZMod.stdAddChar (dot (d2 h₁ h₂ a x' - d2 h₁ h₂ a x) k₃) : ℂ) := by
          intro k₁ k₂ k₃
          rw [star_stdAddChar, ← stdAddChar_add, ← stdAddChar_add, ← stdAddChar_add]
          congr 1
          simp only [dot_sub_left]; ring
        have hprod3 : ∀ (f₁ f₂ f₃ : W → ℂ),
            ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, f₁ k₁ * f₂ k₂ * f₃ k₃ =
              (∑ k₁ : W, f₁ k₁) * (∑ k₂ : W, f₂ k₂) * (∑ k₃ : W, f₃ k₃) := by
          intro f₁ f₂ f₃
          calc ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, f₁ k₁ * f₂ k₂ * f₃ k₃
              = ∑ k₁ : W, ∑ k₂ : W, (f₁ k₁ * f₂ k₂) * (∑ k₃ : W, f₃ k₃) := by
                  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
                  rw [← Finset.mul_sum]
            _ = ∑ k₁ : W, (∑ k₂ : W, f₁ k₁ * f₂ k₂) * (∑ k₃ : W, f₃ k₃) := by
                  refine Finset.sum_congr rfl (fun _ _ => (Finset.sum_mul _ _ _).symm)
            _ = (∑ k₁ : W, ∑ k₂ : W, f₁ k₁ * f₂ k₂) * (∑ k₃ : W, f₃ k₃) :=
                  (Finset.sum_mul _ _ _).symm
            _ = ((∑ k₁ : W, f₁ k₁) * (∑ k₂ : W, f₂ k₂)) * (∑ k₃ : W, f₃ k₃) := by
                  congr 1
                  calc ∑ k₁ : W, ∑ k₂ : W, f₁ k₁ * f₂ k₂
                      = ∑ k₁ : W, f₁ k₁ * ∑ k₂ : W, f₂ k₂ :=
                          Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
                    _ = (∑ k₁ : W, f₁ k₁) * ∑ k₂ : W, f₂ k₂ := (Finset.sum_mul _ _ _).symm
        simp_rw [hfac]
        rw [hprod3]
        have hs1 := sum_stdAddChar_dot (d2 h₂ h₃ a x' - d2 h₂ h₃ a x)
        have hs2 := sum_stdAddChar_dot (d2 h₁ h₃ a x' - d2 h₁ h₃ a x)
        have hs3 := sum_stdAddChar_dot (d2 h₁ h₂ a x' - d2 h₁ h₂ a x)
        rw [hs1, hs2, hs3]
        simp only [sub_eq_zero]
        by_cases c1 : d2 h₂ h₃ a x' = d2 h₂ h₃ a x <;>
        by_cases c2 : d2 h₁ h₃ a x' = d2 h₁ h₃ a x <;>
        by_cases c3 : d2 h₁ h₂ a x' = d2 h₁ h₂ a x <;>
        simp only [c1, c2, c3, and_self, and_false, false_and, ite_true, ite_false, mul_zero, zero_mul]
        rw [← pow_add, ← pow_add]; congr 1; omega
      simp_rw [horth]
      have hcnt : ∑ x ∈ Sx, ∑ x' ∈ Sx,
            (if d2 h₂ h₃ a x' = d2 h₂ h₃ a x ∧ d2 h₁ h₃ a x' = d2 h₁ h₃ a x ∧
                d2 h₁ h₂ a x' = d2 h₁ h₂ a x
             then (p : ℂ) ^ (3 * m) else 0) =
          (p : ℂ) ^ (3 * m) * ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
            ((Finset.univ.filter (fun x : V =>
              d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃)).card : ℂ) ^ 2 := by
        let φ : V → W × W × W := fun x => (d2 h₂ h₃ a x, d2 h₁ h₃ a x, d2 h₁ h₂ a x)
        have hpull : ∑ x ∈ Sx, ∑ x' ∈ Sx,
              (if d2 h₂ h₃ a x' = d2 h₂ h₃ a x ∧ d2 h₁ h₃ a x' = d2 h₁ h₃ a x ∧
                  d2 h₁ h₂ a x' = d2 h₁ h₂ a x
               then (p : ℂ) ^ (3 * m) else 0) =
            (p : ℂ) ^ (3 * m) * ∑ x ∈ Sx, ∑ x' ∈ Sx, if φ x' = φ x then (1 : ℂ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          have heq : (φ x' = φ x) ↔ (d2 h₂ h₃ a x' = d2 h₂ h₃ a x ∧
              d2 h₁ h₃ a x' = d2 h₁ h₃ a x ∧ d2 h₁ h₂ a x' = d2 h₁ h₂ a x) := by
            simp only [φ, Prod.mk.injEq]
          by_cases hc : φ x' = φ x
          · simp only [hc, heq.mp hc, and_self, ite_true, mul_one]
          · have hc' : ¬ (d2 h₂ h₃ a x' = d2 h₂ h₃ a x ∧ d2 h₁ h₃ a x' = d2 h₁ h₃ a x ∧
                d2 h₁ h₂ a x' = d2 h₁ h₂ a x) := fun h => hc (heq.mpr h)
            simp only [hc, hc', ite_false, mul_zero]
        rw [hpull]
        congr 1
        have hfib : (∑ x ∈ Sx, ∑ x' ∈ Sx, if φ x' = φ x then (1 : ℂ) else 0) =
            ∑ w : W × W × W, ((Sx.filter (fun x => φ x = w)).card : ℂ) ^ 2 := by
          convert sum_eq_fiber_sq Sx φ
        rw [hfib]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun w₁ _ => ?_)
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun w₂ _ => Finset.sum_congr rfl (fun w₃ _ => ?_))
        congr 3
        ext x
        simp only [Sx, φ, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact hcnt
    have hre : ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W,
        ‖∑ x ∈ Sx, (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x) k₁ + dot (d2 h₁ h₃ a x) k₂ +
          dot (d2 h₁ h₂ a x) k₃)) : ℂ)‖ ^ 2 =
        (p : ℝ) ^ (3 * m) * ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
          ((Finset.univ.filter (fun x : V =>
            d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃)).card : ℝ) ^ 2 := by
      have hL : ∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W,
          ‖∑ x ∈ Sx, (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x) k₁ + dot (d2 h₁ h₃ a x) k₂ +
            dot (d2 h₁ h₂ a x) k₃)) : ℂ)‖ ^ 2 =
          (∑ k₁ : W, ∑ k₂ : W, ∑ k₃ : W, ∑ x ∈ Sx, ∑ x' ∈ Sx,
            (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x) k₁ + dot (d2 h₁ h₃ a x) k₂ +
              dot (d2 h₁ h₂ a x) k₃)) : ℂ) *
            star (ZMod.stdAddChar (-(dot (d2 h₂ h₃ a x') k₁ + dot (d2 h₁ h₃ a x') k₂ +
              dot (d2 h₁ h₂ a x') k₃)) : ℂ)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun k₂ _ => ?_)
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun k₃ _ => ?_)
        exact norm_sq_sum_eq_re Sx _
      rw [hL, hC]
      have hR : ((p : ℂ) ^ (3 * m) * ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
          ((Finset.univ.filter (fun x : V =>
            d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃)).card : ℂ) ^ 2) =
          ↑((p : ℝ) ^ (3 * m) * ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
            ((Finset.univ.filter (fun x : V =>
              d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃)).card : ℝ) ^ 2) := by
        push_cast; rfl
      rw [hR, Complex.ofReal_re]
    rw [hre]
    have hq : ∀ w₁ w₂ w₃ : W,
        ((Finset.univ.filter (fun x : V =>
          d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃)).card : ℝ) ^ 2 =
        (p : ℝ) ^ (2 * n) * q h₁ h₂ h₃ w₁ w₂ w₃ ^ 2 := by
      intro w₁ w₂ w₃
      simp only [q, div_pow]
      have hne : ((p : ℝ) ^ n) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hpn_pos)
      rw [← pow_mul, mul_comm n 2] at hne ⊢
      field_simp [hne]
    simp_rw [hq, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    congr 2; omega
  simp_rw [hfix, ← Finset.mul_sum]
  set Qsum : ℝ := ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
    q h₁ h₂ h₃ w₁ w₂ w₃ ^ 2
  have hpow : (p : ℝ) ^ (5 * (n + m)) = (p : ℝ) ^ (5 * m + 2 * n) * (p : ℝ) ^ (3 * n) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  field_simp [ne_of_gt (p_pow_pos (5 * m + 2 * n) (p := p)), ne_of_gt (p_pow_pos (3 * n) (p := p))]

/-- Forward Half 1: `ε ^ 5 ≤ ‖encFn n m a‖_{U^4}^{16}`. -/
lemma u4_encFn_ge_success_pow5 (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p) :
    let V := Fin n → ZMod p
    let ok := fun z : V × (Fin 3 → V) =>
      (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0
    let eps : ℝ := ((Finset.univ.filter ok).card : ℝ) / (p : ℝ) ^ (4 * n)
    eps ^ 5 ≤
      ((((p : ℂ) ^ (n + m)) ^ (3 + 2 : ℕ))⁻¹ *
        ∑ z : Fin (n + m) → ZMod p, ∑ h : Fin (3 + 1) → Fin (n + m) → ZMod p,
          (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) (encFn n m a) z).re := by
  intro V ok eps
  let W := Fin m → ZMod p
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos n
  let q : V → V → V → W → W → W → ℝ := fun h₁ h₂ h₃ w₁ w₂ w₃ =>
    ((Finset.univ.filter (fun x : V =>
      d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃)).card : ℝ) /
      (p : ℝ) ^ n
  have hU4_eq := u4_encFn_eq_fiber_sq n m a
  dsimp only at hU4_eq
  rw [hU4_eq]
  -- Step 2: Fiber densities pf(u, v; w)
  let pf : V → V → W → ℝ := fun u v w =>
    ((Finset.univ.filter (fun x : V => d2 u v a x = w)).card : ℝ) / (p : ℝ) ^ n
  have hpf_nonneg : ∀ u v w, 0 ≤ pf u v w := fun u v w =>
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hpn_pos)
  have hpf_sum : ∀ u v : V, ∑ w : W, pf u v w = 1 := by
    intro u v
    simp only [pf, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (ne_of_gt hpn_pos)]
    have hpart : ∑ w : W, (Finset.univ.filter (fun x : V => d2 u v a x = w)).card =
        Fintype.card V := by
      rw [← Finset.card_biUnion]
      · have hun : Finset.univ.biUnion (fun w : W => Finset.univ.filter (fun x : V => d2 u v a x = w)) =
            Finset.univ := by
          ext x; simp
        rw [hun, Finset.card_univ]
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
    rw [← Nat.cast_sum, hpart, card_vec]
    simp
  -- Step 3: Key fiber inverse identity
  have hfiber1 : ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
      ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
        (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ = (p : ℝ) ^ (4 * n) := by
    calc ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹
        = ∑ h₂ : V, ∑ h₁ : V, ∑ h₃ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ := Finset.sum_comm
      _ = ∑ h₂ : V, ∑ h₃ : V, ∑ h₁ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h₂ : V, ∑ h₃ : V, (p : ℝ) ^ (2 * n) := by
            refine Finset.sum_congr rfl (fun h₂ _ => Finset.sum_congr rfl (fun h₃ _ => ?_))
            -- Partition (x, h₁) by w = d2 h₂ h₃ a x
            have hinner : ∑ h₁ : V, ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
                  (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ =
                ∑ w : W, ∑ x : V, ∑ y : V,
                  if d2 h₂ h₃ a x = w ∧ d2 h₂ h₃ a y = w then (pf h₂ h₃ w)⁻¹ else 0 := by
              have h1 : ∀ h₁ : V, ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
                    (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ =
                  ∑ x : V, if d2 h₂ h₃ a (x + h₁) = d2 h₂ h₃ a x then (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ else 0 := by
                intro h₁
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                have : d3 h₁ h₂ h₃ a x = 0 ↔ d2 h₂ h₃ a (x + h₁) = d2 h₂ h₃ a x := sub_eq_zero
                simp only [this]
              simp_rw [h1]
              rw [Finset.sum_comm]
              have h2 : ∀ x : V, ∑ h₁ : V,
                    (if d2 h₂ h₃ a (x + h₁) = d2 h₂ h₃ a x then (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ else 0) =
                  ∑ y : V, if d2 h₂ h₃ a y = d2 h₂ h₃ a x then (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ else 0 := by
                intro x
                exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
              simp_rw [h2]
              have h3 : ∀ x : V, ∑ y : V,
                    (if d2 h₂ h₃ a y = d2 h₂ h₃ a x then (pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ else 0) =
                  ∑ w : W, ∑ y : V, if d2 h₂ h₃ a x = w ∧ d2 h₂ h₃ a y = w then (pf h₂ h₃ w)⁻¹ else 0 := by
                intro x
                rw [Finset.sum_eq_single (d2 h₂ h₃ a x)]
                · refine Finset.sum_congr rfl (fun y _ => by simp)
                · intro w _ hne
                  exact Finset.sum_eq_zero (fun y _ => by simp [hne.symm])
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [h3]
              exact Finset.sum_comm
            rw [hinner]
            have hterm : ∀ w : W, ∑ x : V, ∑ y : V,
                  (if d2 h₂ h₃ a x = w ∧ d2 h₂ h₃ a y = w then (pf h₂ h₃ w)⁻¹ else 0) =
                (p : ℝ) ^ (2 * n) * pf h₂ h₃ w := by
              intro w
              set Fw := Finset.univ.filter (fun x : V => d2 h₂ h₃ a x = w)
              have hcnt : ∑ x : V, ∑ y : V,
                    (if d2 h₂ h₃ a x = w ∧ d2 h₂ h₃ a y = w then (pf h₂ h₃ w)⁻¹ else 0) =
                  ((Fw.card : ℝ) ^ 2) * (pf h₂ h₃ w)⁻¹ := by
                have hrow : ∀ x : V, ∑ y : V,
                      (if d2 h₂ h₃ a x = w ∧ d2 h₂ h₃ a y = w then (pf h₂ h₃ w)⁻¹ else 0) =
                    if d2 h₂ h₃ a x = w then (Fw.card : ℝ) * (pf h₂ h₃ w)⁻¹ else 0 := by
                  intro x
                  by_cases hx : d2 h₂ h₃ a x = w
                  · simp only [hx, true_and, ite_true, ← Finset.sum_filter, Fw, Finset.sum_const, nsmul_eq_mul]
                  · simp only [hx, ite_false]
                    exact Finset.sum_eq_zero (fun y _ => by simp)
                simp_rw [hrow, ← Finset.sum_filter, Fw, Finset.sum_const, nsmul_eq_mul]
                ring
              rw [hcnt]
              by_cases hc : Fw.card = 0
              · simp [pf, Fw, hc]
              · have hc_pos : (0 : ℝ) < (Fw.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
                have hpf_pos : 0 < pf h₂ h₃ w := div_pos hc_pos hpn_pos
                have hfc : (Fw.card : ℝ) = (p : ℝ) ^ n * pf h₂ h₃ w := by
                  simp only [pf, Fw]; field_simp [ne_of_gt hpn_pos]
                rw [hfc]
                have hne : pf h₂ h₃ w ≠ 0 := ne_of_gt hpf_pos
                rw [mul_pow, ← pow_mul, mul_comm n 2]
                field_simp [hne]
            simp_rw [hterm, ← Finset.mul_sum, hpf_sum, mul_one]
      _ = (p : ℝ) ^ (4 * n) := by
            simp only [Finset.sum_const, Finset.card_univ, V, card_vec, nsmul_eq_mul, Nat.cast_pow]
            rw [← pow_add, ← pow_add]; congr 1; omega
  have hfiber2 : ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
      ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
        (pf h₁ h₃ (d2 h₁ h₃ a x))⁻¹ = (p : ℝ) ^ (4 * n) := by
    rw [← hfiber1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ =>
      Finset.sum_congr rfl (fun h₃ _ => ?_)))
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, d3_comm12]
  have hfiber3 : ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
      ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
        (pf h₁ h₂ (d2 h₁ h₂ a x))⁻¹ = (p : ℝ) ^ (4 * n) := by
    rw [← hfiber1]
    calc ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            (pf h₁ h₂ (d2 h₁ h₂ a x))⁻¹
        = ∑ h₁ : V, ∑ h₃ : V, ∑ h₂ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            (pf h₁ h₂ (d2 h₁ h₂ a x))⁻¹ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h₃ : V, ∑ h₁ : V, ∑ h₂ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            (pf h₁ h₂ (d2 h₁ h₂ a x))⁻¹ := Finset.sum_comm
      _ = ∑ h₃ : V, ∑ h₁ : V, ∑ h₂ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₃ h₁ h₂ a x = 0),
            (pf h₁ h₂ (d2 h₁ h₂ a x))⁻¹ := by
            refine Finset.sum_congr rfl (fun h₃ _ => Finset.sum_congr rfl (fun h₁ _ =>
              Finset.sum_congr rfl (fun h₂ _ => Finset.sum_congr ?_ (fun _ _ => rfl))))
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [d3_comm13, d3_comm23]
  -- Step 4: Define A and prove A^2 ≤ RHS by Cauchy-Schwarz
  set A : ℝ := (∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
      ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
        Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) * pf h₁ h₃ (d2 h₁ h₃ a x) * pf h₁ h₂ (d2 h₁ h₂ a x))) /
      (p : ℝ) ^ (4 * n)
  have hA_eq_q : A = (∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
      q h₁ h₂ h₃ w₁ w₂ w₃ * Real.sqrt (pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃)) / (p : ℝ) ^ (3 * n) := by
    have hinner : ∀ h₁ h₂ h₃ : V,
        (∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
          Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) * pf h₁ h₃ (d2 h₁ h₃ a x) * pf h₁ h₂ (d2 h₁ h₂ a x))) =
        (p : ℝ) ^ n * ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
          q h₁ h₂ h₃ w₁ w₂ w₃ * Real.sqrt (pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃) := by
      intro h₁ h₂ h₃
      rw [Finset.mul_sum]
      have hterm : ∀ w₁ : W, (p : ℝ) ^ n * ∑ w₂ : W, ∑ w₃ : W,
            q h₁ h₂ h₃ w₁ w₂ w₃ * Real.sqrt (pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃) =
          ∑ w₂ : W, ∑ w₃ : W, ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            if d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃
            then Real.sqrt (pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃) else 0 := by
        intro w₁
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w₂ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w₃ _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hf : (Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0)).filter
            (fun x => d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃) =
            Finset.univ.filter (fun x : V =>
              d3 h₁ h₂ h₃ a x = 0 ∧ d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hf]
        simp only [q]
        field_simp [ne_of_gt hpn_pos]
      simp_rw [hterm]
      -- Swap x to the outside
      calc ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) * pf h₁ h₃ (d2 h₁ h₃ a x) * pf h₁ h₂ (d2 h₁ h₂ a x))
          = ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
              if d2 h₂ h₃ a x = w₁ ∧ d2 h₁ h₃ a x = w₂ ∧ d2 h₁ h₂ a x = w₃
              then Real.sqrt (pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃) else 0 := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [Finset.sum_eq_single (d2 h₂ h₃ a x)]
              · rw [Finset.sum_eq_single (d2 h₁ h₃ a x)]
                · rw [Finset.sum_eq_single (d2 h₁ h₂ a x)]
                  · simp
                  · intro w₃ _ hne; simp [hne.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro w₂ _ hne
                  exact Finset.sum_eq_zero (fun _ _ => by simp [hne.symm])
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro w₁ _ hne
                exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hne.symm]))
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ w₁ : W, ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            ∑ w₂ : W, ∑ w₃ : W, _ := Finset.sum_comm
        _ = ∑ w₁ : W, ∑ w₂ : W, ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            ∑ w₃ : W, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
            ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0), _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    simp only [A]
    simp_rw [hinner, ← Finset.mul_sum]
    have hpow : (p : ℝ) ^ (4 * n) = (p : ℝ) ^ n * (p : ℝ) ^ (3 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_div_mul_left _ _ (ne_of_gt hpn_pos)]
  have hA_sq_le : A ^ 2 ≤
      (∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
        q h₁ h₂ h₃ w₁ w₂ w₃ ^ 2) / (p : ℝ) ^ (3 * n) := by
    rw [hA_eq_q, div_pow]
    let I := (V × V × V) × (W × W × W)
    let f1 : I → ℝ := fun t => q t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2
    let f2 : I → ℝ := fun t =>
      Real.sqrt (pf t.1.2.1 t.1.2.2 t.2.1 * pf t.1.1 t.1.2.2 t.2.2.1 * pf t.1.1 t.1.2.1 t.2.2.2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) f1 f2
    have hsum_f12 : ∑ t : I, f1 t * f2 t =
        ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
          q h₁ h₂ h₃ w₁ w₂ w₃ * Real.sqrt (pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃) := by
      simp only [I, f1, f2, Fintype.sum_prod_type]
    have hsum_f1sq : ∑ t : I, f1 t ^ 2 =
        ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
          q h₁ h₂ h₃ w₁ w₂ w₃ ^ 2 := by
      simp only [I, f1, Fintype.sum_prod_type]
    have hsum_f2sq : ∑ t : I, f2 t ^ 2 = (p : ℝ) ^ (3 * n) := by
      simp only [I, f2, Fintype.sum_prod_type]
      have hsq : ∀ h₁ h₂ h₃ w₁ w₂ w₃,
          Real.sqrt (pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃) ^ 2 =
            pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃ := fun h₁ h₂ h₃ w₁ w₂ w₃ =>
        Real.sq_sqrt (mul_nonneg (mul_nonneg (hpf_nonneg _ _ _) (hpf_nonneg _ _ _)) (hpf_nonneg _ _ _))
      simp_rw [hsq, ← Finset.mul_sum, hpf_sum, mul_one, ← Finset.mul_sum, hpf_sum, mul_one, hpf_sum]
      simp only [Finset.sum_const, Finset.card_univ, V, card_vec, nsmul_eq_mul, Nat.cast_pow, mul_one]
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hsum_f12, hsum_f1sq, hsum_f2sq] at hcs
    have h3pos : (0 : ℝ) < (p : ℝ) ^ (3 * n) := p_pow_pos (3 * n)
    rw [div_le_div_iff₀ (pow_pos h3pos 2) h3pos]
    calc (∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
            q h₁ h₂ h₃ w₁ w₂ w₃ * Real.sqrt (pf h₂ h₃ w₁ * pf h₁ h₃ w₂ * pf h₁ h₂ w₃)) ^ 2 *
            (p : ℝ) ^ (3 * n)
        ≤ ((∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
              q h₁ h₂ h₃ w₁ w₂ w₃ ^ 2) * (p : ℝ) ^ (3 * n)) * (p : ℝ) ^ (3 * n) :=
            mul_le_mul_of_nonneg_right hcs (le_of_lt h3pos)
      _ = (∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ w₁ : W, ∑ w₂ : W, ∑ w₃ : W,
            q h₁ h₂ h₃ w₁ w₂ w₃ ^ 2) * ((p : ℝ) ^ (3 * n)) ^ 2 := by ring
  -- Step 5: A > 0 (using the trivial cube h₁ = h₂ = h₃ = 0, x = 0)
  have hA_pos : 0 < A := by
    refine div_pos ?_ (p_pow_pos (4 * n))
    have h0in : (0 : V) ∈ Finset.univ.filter (fun x : V => d3 (0 : V) 0 0 a x = 0) := by
      simp [d3_zero]
    have hpf0 : pf (0 : V) 0 (d2 (0 : V) 0 a 0) = 1 := by
      simp only [pf, d2, d1, add_zero, sub_self, Finset.filter_true, Finset.card_univ, V, card_vec,
        Nat.cast_pow]
      exact div_self (ne_of_gt hpn_pos)
    have hterm_pos : (0 : ℝ) < Real.sqrt (pf (0 : V) 0 (d2 0 0 a 0) *
        pf 0 0 (d2 0 0 a 0) * pf 0 0 (d2 0 0 a 0)) := by
      rw [hpf0]; norm_num
    have hle1 : Real.sqrt (pf (0 : V) 0 (d2 0 0 a 0) *
          pf 0 0 (d2 0 0 a 0) * pf 0 0 (d2 0 0 a 0)) ≤
        ∑ x ∈ Finset.univ.filter (fun x : V => d3 (0 : V) 0 0 a x = 0),
          Real.sqrt (pf 0 0 (d2 0 0 a x) * pf 0 0 (d2 0 0 a x) * pf 0 0 (d2 0 0 a x)) :=
      Finset.single_le_sum (fun _ _ => Real.sqrt_nonneg _) h0in
    have hle2 : ∑ x ∈ Finset.univ.filter (fun x : V => d3 (0 : V) 0 0 a x = 0),
          Real.sqrt (pf 0 0 (d2 0 0 a x) * pf 0 0 (d2 0 0 a x) * pf 0 0 (d2 0 0 a x)) ≤
        ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) * pf h₁ h₃ (d2 h₁ h₃ a x) * pf h₁ h₂ (d2 h₁ h₂ a x)) := by
      have s3 := Finset.single_le_sum (f := fun h₃ : V =>
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 (0 : V) 0 h₃ a x = 0),
            Real.sqrt (pf 0 h₃ (d2 0 h₃ a x) * pf 0 h₃ (d2 0 h₃ a x) * pf 0 0 (d2 0 0 a x)))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Finset.mem_univ (0 : V))
      have s2 := Finset.single_le_sum (f := fun h₂ : V => ∑ h₃ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 (0 : V) h₂ h₃ a x = 0),
            Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) * pf 0 h₃ (d2 0 h₃ a x) * pf 0 h₂ (d2 0 h₂ a x)))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)))
        (Finset.mem_univ (0 : V))
      have s1 := Finset.single_le_sum (f := fun h₁ : V => ∑ h₂ : V, ∑ h₃ : V,
          ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
            Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) * pf h₁ h₃ (d2 h₁ h₃ a x) * pf h₁ h₂ (d2 h₁ h₂ a x)))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)))) (Finset.mem_univ (0 : V))
      exact le_trans s3 (le_trans s2 s1)
    exact lt_of_lt_of_le hterm_pos (le_trans hle1 hle2)
  -- Step 6: 5-term weighted AM-GM gives eps^5 ≤ A^2
  have heps_eq : eps = (∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
      ((Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0)).card : ℝ)) / (p : ℝ) ^ (4 * n) := by
    simp only [eps]
    congr 1
    let e3 : (Fin 3 → V) ≃ V × V × V :=
      { toFun := fun h => (h 0, h 1, h 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun h => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    have hcard : (Finset.univ.filter ok).card =
        ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, (Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0)).card := by
      rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : V, ∑ h : Fin 3 → V, (if ok (x, h) then (1 : ℕ) else 0) =
          ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, if d3 h₁ h₂ h₃ a x = 0 then (1 : ℕ) else 0 := by
        intro x
        refine (Fintype.sum_equiv e3 _ (fun t : V × V × V => if d3 t.1 t.2.1 t.2.2 a x = 0 then (1 : ℕ) else 0)
          (fun h => ?_)).trans ?_
        · change (if (List.ofFn h).foldr (fun u g y => g (y + u) - g y) a x = 0 then (1 : ℕ) else 0) =
            if d3 (h 0) (h 1) (h 2) a x = 0 then (1 : ℕ) else 0
          rw [foldr_d3_eq]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun h₁ _ => Fintype.sum_prod_type _)
      have h1' : ∑ x : V, ∑ h : Fin 3 → V, (if ok (x, h) then (1 : ℕ) else 0) =
          ∑ x : V, ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, (if d3 h₁ h₂ h₃ a x = 0 then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun x _ => by convert h1 x)
      rw [show (∑ x : V, ∑ h : Fin 3 → V, if ok (x, h) then (1 : ℕ) else 0) =
          ∑ x : V, ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, (if d3 h₁ h₂ h₃ a x = 0 then (1 : ℕ) else 0) from h1']
      calc ∑ x : V, ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, (if d3 h₁ h₂ h₃ a x = 0 then 1 else 0)
          = ∑ h₁ : V, ∑ x : V, ∑ h₂ : V, ∑ h₃ : V, _ := Finset.sum_comm
        _ = ∑ h₁ : V, ∑ h₂ : V, ∑ x : V, ∑ h₃ : V, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ x : V, (if d3 h₁ h₂ h₃ a x = 0 then 1 else 0) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, (Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0)).card := by
              refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
                Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)))
    rw [hcard]
    simp only [Nat.cast_sum]
  set s : ℝ := A ^ ((1 : ℝ) / 5)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hA_pos _
  have hs5 : s ^ 5 = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hA_pos)]
    norm_num
  have hpoint : ∀ h₁ h₂ h₃ x : V,
      (1 : ℝ) ≤ (2 / 5 : ℝ) * (Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) *
          pf h₁ h₃ (d2 h₁ h₃ a x) * pf h₁ h₂ (d2 h₁ h₂ a x)) / s ^ 3) +
        (1 / 5 : ℝ) * s ^ 2 * ((pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ +
          (pf h₁ h₃ (d2 h₁ h₃ a x))⁻¹ + (pf h₁ h₂ (d2 h₁ h₂ a x))⁻¹) := by
    intro h₁ h₂ h₃ x
    have hp_pos_of : ∀ u v : V, 0 < pf u v (d2 u v a x) := by
      intro u v
      refine div_pos ?_ hpn_pos
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, by simp⟩)
    exact amgm_5 _ _ _ s (hp_pos_of h₂ h₃) (hp_pos_of h₁ h₃) (hp_pos_of h₁ h₂) hs_pos
  have heps_le_s2 : eps ≤ s ^ 2 := by
    have hsum_le : ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
          ((Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0)).card : ℝ) ≤
        (2 / 5 : ℝ) * ((p : ℝ) ^ (4 * n) * A / s ^ 3) +
        (1 / 5 : ℝ) * s ^ 2 * ((p : ℝ) ^ (4 * n) + (p : ℝ) ^ (4 * n) + (p : ℝ) ^ (4 * n)) := by
      have hcard_one : ∀ h₁ h₂ h₃ : V,
          ((Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0)).card : ℝ) =
          ∑ _x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0), (1 : ℝ) := by
        intro h₁ h₂ h₃; simp
      simp_rw [hcard_one]
      calc ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
            ∑ _x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0), (1 : ℝ)
          ≤ ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
            ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
              ((2 / 5 : ℝ) * (Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) *
                  pf h₁ h₃ (d2 h₁ h₃ a x) * pf h₁ h₂ (d2 h₁ h₂ a x)) / s ^ 3) +
                (1 / 5 : ℝ) * s ^ 2 * ((pf h₂ h₃ (d2 h₂ h₃ a x))⁻¹ +
                  (pf h₁ h₃ (d2 h₁ h₃ a x))⁻¹ + (pf h₁ h₂ (d2 h₁ h₂ a x))⁻¹)) := by
              refine Finset.sum_le_sum (fun h₁ _ => Finset.sum_le_sum (fun h₂ _ =>
                Finset.sum_le_sum (fun h₃ _ => Finset.sum_le_sum (fun x _ => hpoint h₁ h₂ h₃ x))))
        _ = (2 / 5 : ℝ) * ((p : ℝ) ^ (4 * n) * A / s ^ 3) +
            (1 / 5 : ℝ) * s ^ 2 * ((p : ℝ) ^ (4 * n) + (p : ℝ) ^ (4 * n) + (p : ℝ) ^ (4 * n)) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
              rw [hfiber1, hfiber2, hfiber3]
              have hA_mul : ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V,
                  ∑ x ∈ Finset.univ.filter (fun x : V => d3 h₁ h₂ h₃ a x = 0),
                    Real.sqrt (pf h₂ h₃ (d2 h₂ h₃ a x) * pf h₁ h₃ (d2 h₁ h₃ a x) * pf h₁ h₂ (d2 h₁ h₂ a x)) =
                  (p : ℝ) ^ (4 * n) * A := by
                simp only [A]
                field_simp [ne_of_gt (p_pow_pos (4 * n))]
              rw [hA_mul]
    rw [heps_eq]
    have h4pos : (0 : ℝ) < (p : ℝ) ^ (4 * n) := p_pow_pos (4 * n)
    rw [div_le_iff₀ h4pos]
    have hAs3 : (p : ℝ) ^ (4 * n) * A / s ^ 3 = (p : ℝ) ^ (4 * n) * s ^ 2 := by
      rw [← hs5]
      field_simp [ne_of_gt hs_pos]
    linarith [hsum_le, hAs3]
  have heps_nonneg : 0 ≤ eps := div_nonneg (Nat.cast_nonneg _) (le_of_lt (p_pow_pos (4 * n)))
  calc eps ^ 5 ≤ (s ^ 2) ^ 5 := pow_le_pow_left₀ heps_nonneg heps_le_s2 5
    _ = (s ^ 5) ^ 2 := by ring
    _ = A ^ 2 := by rw [hs5]
    _ ≤ _ := hA_sq_le

/-- Exact quadratic Gauss sum modulus squared for a symmetric matrix over `ZMod p` (`p ≥ 5`). -/
lemma quad_gauss_norm_sq (hp5 : 5 ≤ p) (m : ℕ)
    (S : Matrix (Fin m) (Fin m) (ZMod p)) (hS : ∀ j k, S j k = S k j)
    (v : Fin m → ZMod p) :
    ‖((p : ℂ) ^ m)⁻¹ * ∑ y : Fin m → ZMod p,
        (ZMod.stdAddChar (dot v y - dot (S.mulVec y) y) : ℂ)‖ ^ 2 =
      ((Finset.univ.filter (fun w : Fin m → ZMod p => S.mulVec w = v)).card : ℝ) / (p : ℝ) ^ m := by
  let W := Fin m → ZMod p
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := p_pow_pos m
  have hsym_dot : ∀ u w : W, dot (S.mulVec u) w = dot u (S.mulVec w) := by
    intro u w
    simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [hS j k]; ring
  -- Step 1: Expand square and average over y
  have hC : (∑ y : W, ∑ y' : W,
        (ZMod.stdAddChar (dot v y - dot (S.mulVec y) y) : ℂ) *
        star (ZMod.stdAddChar (dot v y' - dot (S.mulVec y') y') : ℂ)) =
      (p : ℂ) ^ m * ∑ k ∈ Finset.univ.filter (fun k : W => S.mulVec k = 0),
        (ZMod.stdAddChar (dot v k) : ℂ) := by
    have hshift : ∑ y : W, ∑ y' : W,
          (ZMod.stdAddChar (dot v y - dot (S.mulVec y) y) : ℂ) *
          star (ZMod.stdAddChar (dot v y' - dot (S.mulVec y') y') : ℂ) =
        ∑ y' : W, ∑ k : W,
          (ZMod.stdAddChar (dot v k - dot (S.mulVec k) k) : ℂ) *
          (ZMod.stdAddChar (dot (-(2 • S.mulVec k)) y') : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y' _ => ?_)
      refine (Fintype.sum_equiv (Equiv.addLeft y') _ _ (fun k => ?_)).symm
      change (ZMod.stdAddChar (dot v k - dot (S.mulVec k) k) : ℂ) *
          ZMod.stdAddChar (dot (-(2 • S.mulVec k)) y') =
        ZMod.stdAddChar (dot v (y' + k) - dot (S.mulVec (y' + k)) (y' + k)) *
        star (ZMod.stdAddChar (dot v y' - dot (S.mulVec y') y'))
      rw [star_stdAddChar, ← stdAddChar_add, ← stdAddChar_add]
      congr 1
      have hmul : S.mulVec (y' + k) = S.mulVec y' + S.mulVec k := Matrix.mulVec_add S y' k
      have h2sm : dot (-(2 • S.mulVec k)) y' = -(2 * dot (S.mulVec k) y') := by
        simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change ((2 : ℕ) • S.mulVec k i) * y' i = 2 * (S.mulVec k i * y' i)
        rw [nsmul_eq_mul]; push_cast; ring
      rw [hmul, dot_add_right, dot_add_left, dot_add_right, dot_add_right, hsym_dot y' k,
        dot_comm y' (S.mulVec k), h2sm]
      ring
    rw [hshift, Finset.sum_comm]
    have hinner : ∀ k : W, ∑ y' : W,
          (ZMod.stdAddChar (dot v k - dot (S.mulVec k) k) : ℂ) *
          (ZMod.stdAddChar (dot (-(2 • S.mulVec k)) y') : ℂ) =
        if S.mulVec k = 0 then (p : ℂ) ^ m * (ZMod.stdAddChar (dot v k) : ℂ) else 0 := by
      intro k
      rw [← Finset.mul_sum, sum_stdAddChar_dot]
      have hiff : -(2 • S.mulVec k) = 0 ↔ S.mulVec k = 0 := by
        rw [neg_eq_zero]
        constructor
        · intro h
          ext j
          have hj : (2 : ZMod p) * S.mulVec k j = 0 := by
            have := congrFun h j
            simpa [Pi.smul_apply, nsmul_eq_mul] using this
          exact (mul_eq_zero.mp hj).resolve_left h2ne
        · intro h; rw [h, smul_zero]
      simp only [hiff]
      split_ifs with hk
      · rw [hk, dot_zero_left, sub_zero, mul_comm]
      · simp
    simp_rw [hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  -- Step 2: Identify range (mulVecLin S) = (ker (mulVecLin S))⊥
  let L : W →ₗ[ZMod p] W := Matrix.mulVecLin S
  let K : Submodule (ZMod p) W := LinearMap.ker L
  let R : Submodule (ZMod p) W := LinearMap.range L
  let Kperp : Submodule (ZMod p) W :=
    { carrier := {u : W | ∀ k ∈ K, dot u k = 0}
      zero_mem' := fun k _ => dot_zero_left k, add_mem' := fun hu hv k hk => by rw [dot_add_left, hu k hk, hv k hk, add_zero]
      smul_mem' := fun c u hu k hk => by
        have hsm : dot (c • u) k = c * dot u k := by
          simp only [dot, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by change (c * u i) * k i = c * (u i * k i); ring)
        rw [hsm, hu k hk, mul_zero] }
  have hR_le : R ≤ Kperp := by
    rintro u ⟨w, rfl⟩ k hk
    have hk0 : S.mulVec k = 0 := hk
    change dot (S.mulVec w) k = 0
    rw [hsym_dot, hk0, dot_zero_right]
  have hR_eq : R = Kperp := by
    apply Submodule.eq_of_le_of_finrank_eq hR_le
    -- Define ev : W →ₗ (K →ₗ ZMod p) via u ↦ (k ↦ dot u k.1)
    let ev : W →ₗ[ZMod p] (K →ₗ[ZMod p] ZMod p) :=
      { toFun := fun u =>
          { toFun := fun k => dot u k.1
            map_add' := fun k₁ k₂ => dot_add_right u k₁.1 k₂.1
            map_smul' := fun c k => by
              simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul, dot]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by
                change u i * (c * k.1 i) = c * (u i * k.1 i); ring) }
        map_add' := fun u₁ u₂ => by
          apply LinearMap.ext; intro k
          exact dot_add_left u₁ u₂ k.1
        map_smul' := fun c u => by
          apply LinearMap.ext; intro k
          change dot (c • u) k.1 = c * dot u k.1
          simp only [dot, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by
            change (c * u i) * k.1 i = c * (u i * k.1 i); ring) }
    have hker_ev : LinearMap.ker ev = Kperp := by
      ext u
      simp only [LinearMap.mem_ker, Kperp, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro h k hk
        have := LinearMap.congr_fun h ⟨k, hk⟩
        exact this
      · intro h
        apply LinearMap.ext; intro k
        exact h k.1 k.2
    have hsurj_ev : Function.Surjective ev := by
      intro φ
      obtain ⟨K', hcompl⟩ := Submodule.exists_isCompl K
      let π : W →ₗ[ZMod p] K := K.projectionOnto K' hcompl
      let Φ : W →ₗ[ZMod p] ZMod p := φ.comp π
      let u : W := fun i => Φ (Pi.single i 1)
      refine ⟨u, ?_⟩
      apply LinearMap.ext; intro k
      change dot u k.1 = φ k
      have hk_exp : k.1 = ∑ i : Fin m, k.1 i • Pi.single i (1 : ZMod p) := by
        ext j; simp [Pi.single_apply]
      have hΦk : Φ k.1 = φ k := by
        simp only [Φ, LinearMap.comp_apply, π]
        congr 1
        exact Submodule.projectionOnto_apply_left hcompl k
      rw [← hΦk]
      conv_rhs => rw [hk_exp]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dot, u]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hrange_ev : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj_ev
    have hrn_ev := LinearMap.finrank_range_add_finrank_ker ev
    rw [hrange_ev, finrank_top, hker_ev] at hrn_ev
    have hdual_rank : Module.finrank (ZMod p) (K →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) K :=
      Subspace.dual_finrank_eq
    have hrn_L := LinearMap.finrank_range_add_finrank_ker L
    change Module.finrank (ZMod p) R + Module.finrank (ZMod p) K = Module.finrank (ZMod p) W at hrn_L
    omega
  -- Step 3: Evaluate ∑ k ∈ K, e_p(dot v k) and match card of fiber
  have hchar_sum : ∑ k ∈ Finset.univ.filter (fun k : W => S.mulVec k = 0),
        (ZMod.stdAddChar (dot v k) : ℂ) =
      ((Finset.univ.filter (fun w : W => S.mulVec w = v)).card : ℂ) := by
    have hfK : Finset.univ.filter (fun k : W => S.mulVec k = 0) =
        Finset.univ.filter (fun k : W => k ∈ K) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, L, LinearMap.mem_ker]
      rfl
    rw [hfK, sum_stdAddChar_subspace K v]
    have hmem : (∀ k ∈ K, dot v k = 0) ↔ ∃ w : W, S.mulVec w = v := by
      have : (∀ k ∈ K, dot v k = 0) ↔ v ∈ Kperp := Iff.rfl
      rw [this, ← hR_eq]
      rfl
    split_ifs with hv
    · rcases hmem.mp hv with ⟨w₀, hw₀⟩
      congr 1
      refine Finset.card_bij (fun k _ => w₀ + k) ?_ ?_ ?_
      · intro k hk
        have hk0 : S.mulVec k = 0 := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Matrix.mulVec_add, hw₀, hk0, add_zero]
      · intro k₁ _ k₂ _ h; exact add_left_cancel h
      · intro w hw
        have hwv : S.mulVec w = v := (Finset.mem_filter.mp hw).2
        refine ⟨w - w₀, ?_, add_sub_cancel w₀ w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, L, LinearMap.mem_ker]
        change S.mulVec (w - w₀) = 0
        rw [Matrix.mulVec_sub, hwv, hw₀, sub_self]
    · have hnone : Finset.univ.filter (fun w : W => S.mulVec w = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ hw
        exact hv (hmem.mpr ⟨w, hw⟩)
      rw [hnone, Finset.card_empty, Nat.cast_zero]
  rw [hchar_sum] at hC
  -- Step 4: Take real parts and normalize
  have hnorm_lhs : ‖((p : ℂ) ^ m)⁻¹ * ∑ y : W,
        (ZMod.stdAddChar (dot v y - dot (S.mulVec y) y) : ℂ)‖ ^ 2 =
      ((p : ℝ) ^ (2 * m))⁻¹ * ‖∑ y : W,
        (ZMod.stdAddChar (dot v y - dot (S.mulVec y) y) : ℂ)‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul, mul_comm m 2]
  rw [hnorm_lhs, norm_sq_sum_eq_re, hC]
  have hcast : ((p : ℂ) ^ m * ((Finset.univ.filter (fun w : W => S.mulVec w = v)).card : ℂ)) =
      ↑((p : ℝ) ^ m * ((Finset.univ.filter (fun w : W => S.mulVec w = v)).card : ℝ)) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  have h2m : (p : ℝ) ^ (2 * m) = (p : ℝ) ^ m * (p : ℝ) ^ m := by
    rw [← pow_add]; congr 1; omega
  rw [h2m]
  field_simp [ne_of_gt hpm_pos]
  rfl

/-- Forward Half 2: Correlation with a degree-≤ 3 polynomial `ψ(x, y)` satisfies `M^4 ≤ hit a Q'`
    for some degree-≤ 2 vector polynomial `Q'`. -/
lemma cubic_restrict_quad (hp5 : 5 ≤ p) (n m : ℕ)
    (a : (Fin n → ZMod p) → Fin m → ZMod p)
    (ψ : MvPolynomial (Fin (n + m)) (ZMod p)) (hψ : ψ.totalDegree ≤ 3) :
    ∃ Q : Fin m → MvPolynomial (Fin n) (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) ∧
      ‖((p : ℂ) ^ (n + m))⁻¹ * ∑ z : Fin (n + m) → ZMod p,
          encFn n m a z * ZMod.stdAddChar (-(MvPolynomial.eval z ψ))‖ ^ 4 ≤
        ((Finset.univ.filter (fun x : Fin n → ZMod p =>
          ∀ i, a x i = MvPolynomial.eval x (Q i))).card : ℝ) / (p : ℝ) ^ n := by
  let V := Fin n → ZMod p
  let W := Fin m → ZMod p
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos n
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := p_pow_pos m
  obtain ⟨ψx, ψy, Q₀, Mlin, hQ₀deg, hMsym, hψ_eval⟩ := decompose_cubic_xy hp5 n m ψ hψ
  let S : ℂ := ((p : ℂ) ^ (n + m))⁻¹ * ∑ z : Fin (n + m) → ZMod p,
    encFn n m a z * ZMod.stdAddChar (-(MvPolynomial.eval z ψ))
  let diff : V → W := fun x => fun j => a x j - MvPolynomial.eval x (Q₀ j)
  -- Rewrite S over V × W
  have hS_eq : S = ((p : ℂ) ^ m)⁻¹ * ∑ y : W, (ZMod.stdAddChar (-(ψy y)) : ℂ) *
      (((p : ℂ) ^ n)⁻¹ * ∑ x : V,
        (ZMod.stdAddChar (-(ψx x) + dot (diff x) y - dot ((Mlin x).mulVec y) y) : ℂ)) := by
    simp only [S]
    rw [sum_splitVec n m (fun z => encFn n m a z * ZMod.stdAddChar (-(MvPolynomial.eval z ψ))),
      Finset.sum_comm]
    rw [pow_add, mul_inv, mul_comm ((p : ℂ) ^ n)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← mul_assoc, mul_comm (ZMod.stdAddChar (-(ψy y)) : ℂ) ((p : ℂ) ^ n)⁻¹, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hsp : splitVec n m (Fin.append x y) = (x, y) := (splitVec n m).right_inv (x, y)
    simp only [encFn, hsp, hψ_eval x y, ← stdAddChar_add]
    congr 1
    have hd : dot (diff x) y = dot (a x) y - dot (fun j => MvPolynomial.eval x (Q₀ j)) y := by
      simp only [diff, dot, sub_mul, Finset.sum_sub_distrib]
    rw [hd]; ring
  -- Step 1: Cauchy-Schwarz in y to eliminate ψy
  have hCS1 : ‖S‖ ^ 2 ≤
      ((p : ℝ) ^ (2 * n))⁻¹ * (∑ x₁ : V, ∑ x₂ : V,
        (ZMod.stdAddChar (ψx x₂ - ψx x₁) : ℂ) *
        (((p : ℂ) ^ m)⁻¹ * ∑ y : W,
          (ZMod.stdAddChar (dot (diff x₁ - diff x₂) y - dot ((Mlin (x₁ - x₂)).mulVec y) y) : ℂ))).re := by
    rw [hS_eq, norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow]
    have hcs := norm_sum_mul_sq_le (Finset.univ : Finset W)
      (fun y => (ZMod.stdAddChar (-(ψy y)) : ℂ))
      (fun y => ((p : ℂ) ^ n)⁻¹ * ∑ x : V,
        (ZMod.stdAddChar (-(ψx x) + dot (diff x) y - dot ((Mlin x).mulVec y) y) : ℂ))
      (fun y _ => by rw [norm_stdAddChar])
    have hcardW : ((Finset.univ : Finset W).card : ℝ) = (p : ℝ) ^ m := by
      simp only [Finset.card_univ, W, card_vec, Nat.cast_pow]
    rw [hcardW] at hcs
    have h1 : (((p : ℝ) ^ m) ^ 2)⁻¹ * ((p : ℝ) ^ m * ∑ y : W,
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V,
          (ZMod.stdAddChar (-(ψx x) + dot (diff x) y - dot ((Mlin x).mulVec y) y) : ℂ)‖ ^ 2) =
        ((p : ℝ) ^ m)⁻¹ * ∑ y : W,
          ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V,
            (ZMod.stdAddChar (-(ψx x) + dot (diff x) y - dot ((Mlin x).mulVec y) y) : ℂ)‖ ^ 2 := by
      field_simp [ne_of_gt hpm_pos]
    refine le_trans (mul_le_mul_of_nonneg_left hcs (by positivity)) ?_
    rw [h1]
    apply le_of_eq
    have hnorm_n : ∀ y : W,
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V,
          (ZMod.stdAddChar (-(ψx x) + dot (diff x) y - dot ((Mlin x).mulVec y) y) : ℂ)‖ ^ 2 =
        ((p : ℝ) ^ (2 * n))⁻¹ * (∑ x₁ : V, ∑ x₂ : V,
          (ZMod.stdAddChar (-(ψx x₁) + dot (diff x₁) y - dot ((Mlin x₁).mulVec y) y) : ℂ) *
          star (ZMod.stdAddChar (-(ψx x₂) + dot (diff x₂) y - dot ((Mlin x₂).mulVec y) y) : ℂ)).re := by
      intro y
      rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow,
        ← pow_mul, mul_comm n 2, norm_sq_sum_eq_re]
    simp_rw [hnorm_n]
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    have hre : ((p : ℝ) ^ m)⁻¹ * ∑ y : W, (∑ x₁ : V, ∑ x₂ : V,
          (ZMod.stdAddChar (-(ψx x₁) + dot (diff x₁) y - dot ((Mlin x₁).mulVec y) y) : ℂ) *
          star (ZMod.stdAddChar (-(ψx x₂) + dot (diff x₂) y - dot ((Mlin x₂).mulVec y) y) : ℂ)).re =
        (((p : ℂ) ^ m)⁻¹ * ∑ y : W, ∑ x₁ : V, ∑ x₂ : V,
          (ZMod.stdAddChar (-(ψx x₁) + dot (diff x₁) y - dot ((Mlin x₁).mulVec y) y) : ℂ) *
          star (ZMod.stdAddChar (-(ψx x₂) + dot (diff x₂) y - dot ((Mlin x₂).mulVec y) y) : ℂ)).re := by
      have hc : ((p : ℂ) ^ m)⁻¹ = ↑(((p : ℝ) ^ m)⁻¹) := by push_cast; rfl
      rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hre]
    congr 1
    rw [Finset.sum_comm]
    have hsw : ∑ x₁ : V, ∑ y : W, ∑ x₂ : V,
          (ZMod.stdAddChar (-(ψx x₁) + dot (diff x₁) y - dot ((Mlin x₁).mulVec y) y) : ℂ) *
          star (ZMod.stdAddChar (-(ψx x₂) + dot (diff x₂) y - dot ((Mlin x₂).mulVec y) y) : ℂ) =
        ∑ x₁ : V, ∑ x₂ : V, ∑ y : W,
          (ZMod.stdAddChar (ψx x₂ - ψx x₁) : ℂ) *
          (ZMod.stdAddChar (dot (diff x₁ - diff x₂) y - dot ((Mlin (x₁ - x₂)).mulVec y) y) : ℂ) := by
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [star_stdAddChar, ← stdAddChar_add, ← stdAddChar_add]
      congr 1
      have hlin : Mlin (x₁ - x₂) = Mlin x₁ - Mlin x₂ := map_sub Mlin x₁ x₂
      rw [hlin, Matrix.sub_mulVec, dot_sub_left, dot_sub_left]; ring
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.mul_sum]; ring
  -- Step 2: Cauchy-Schwarz in (x₁, x₂) to eliminate ψx
  have hCS2 : ‖S‖ ^ 4 ≤
      ((p : ℝ) ^ (2 * n))⁻¹ * ∑ x₁ : V, ∑ x₂ : V,
        ‖((p : ℂ) ^ m)⁻¹ * ∑ y : W,
          (ZMod.stdAddChar (dot (diff x₁ - diff x₂) y - dot ((Mlin (x₁ - x₂)).mulVec y) y) : ℂ)‖ ^ 2 := by
    have h1 : ‖S‖ ^ 2 ≤ ((p : ℝ) ^ (2 * n))⁻¹ * ‖∑ p' : V × V,
        (ZMod.stdAddChar (ψx p'.2 - ψx p'.1) : ℂ) *
        (((p : ℂ) ^ m)⁻¹ * ∑ y : W,
          (ZMod.stdAddChar (dot (diff p'.1 - diff p'.2) y - dot ((Mlin (p'.1 - p'.2)).mulVec y) y) : ℂ))‖ := by
      refine le_trans hCS1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Fintype.sum_prod_type]
      exact Complex.re_le_norm _
    have hsq : ‖S‖ ^ 4 ≤ (((p : ℝ) ^ (2 * n)) ^ 2)⁻¹ * ‖∑ p' : V × V,
        (ZMod.stdAddChar (ψx p'.2 - ψx p'.1) : ℂ) *
        (((p : ℂ) ^ m)⁻¹ * ∑ y : W,
          (ZMod.stdAddChar (dot (diff p'.1 - diff p'.2) y - dot ((Mlin (p'.1 - p'.2)).mulVec y) y) : ℂ))‖ ^ 2 := by
      calc ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = _ := by rw [mul_pow, inv_pow]
    have hcs := norm_sum_mul_sq_le (Finset.univ : Finset (V × V))
      (fun p' => (ZMod.stdAddChar (ψx p'.2 - ψx p'.1) : ℂ))
      (fun p' => ((p : ℂ) ^ m)⁻¹ * ∑ y : W,
        (ZMod.stdAddChar (dot (diff p'.1 - diff p'.2) y - dot ((Mlin (p'.1 - p'.2)).mulVec y) y) : ℂ))
      (fun p' _ => by rw [norm_stdAddChar])
    have hcard : ((Finset.univ : Finset (V × V)).card : ℝ) = (p : ℝ) ^ (2 * n) := by
      simp only [Finset.card_univ, Fintype.card_prod, V, card_vec, Nat.cast_pow, ← pow_add, two_mul]
    rw [hcard] at hcs
    conv_rhs at hcs => rw [Fintype.sum_prod_type]
    refine le_trans hsq ?_
    refine le_trans (mul_le_mul_of_nonneg_left hcs (by positivity)) ?_
    apply le_of_eq
    field_simp [ne_of_gt (p_pow_pos (2 * n))]
  -- Step 3: Apply quad_gauss_norm_sq and average over (x₂, w)
  have hG : ∀ x₁ x₂ : V,
      ‖((p : ℂ) ^ m)⁻¹ * ∑ y : W,
        (ZMod.stdAddChar (dot (diff x₁ - diff x₂) y - dot ((Mlin (x₁ - x₂)).mulVec y) y) : ℂ)‖ ^ 2 =
      ((Finset.univ.filter (fun w : W => (Mlin (x₁ - x₂)).mulVec w = diff x₁ - diff x₂)).card : ℝ) /
        (p : ℝ) ^ m := fun x₁ x₂ =>
    quad_gauss_norm_sq hp5 m (Mlin (x₁ - x₂)) (hMsym (x₁ - x₂)) (diff x₁ - diff x₂)
  simp_rw [hG] at hCS2
  -- Rewrite double sum as average over (x₂, w) of hit(a, Q_{x₂, w})
  have havg : ((p : ℝ) ^ (2 * n))⁻¹ * ∑ x₁ : V, ∑ x₂ : V,
        ((Finset.univ.filter (fun w : W => (Mlin (x₁ - x₂)).mulVec w = diff x₁ - diff x₂)).card : ℝ) /
          (p : ℝ) ^ m =
      ((p : ℝ) ^ (n + m))⁻¹ * ∑ x₂ : V, ∑ w : W,
        ((Finset.univ.filter (fun x₁ : V =>
          a x₁ = (fun j => MvPolynomial.eval x₁ (Q₀ j)) + (Mlin x₁).mulVec w +
            (diff x₂ - (Mlin x₂).mulVec w))).card : ℝ) / (p : ℝ) ^ n := by
    have hiff : ∀ x₁ x₂ : V, ∀ w : W,
        (Mlin (x₁ - x₂)).mulVec w = diff x₁ - diff x₂ ↔
        a x₁ = (fun j => MvPolynomial.eval x₁ (Q₀ j)) + (Mlin x₁).mulVec w +
          (diff x₂ - (Mlin x₂).mulVec w) := by
      intro x₁ x₂ w
      rw [map_sub, Matrix.sub_mulVec]
      constructor <;> intro h <;> ext j
      · have hj : (Mlin x₁).mulVec w j - (Mlin x₂).mulVec w j =
            (a x₁ j - MvPolynomial.eval x₁ (Q₀ j)) - (a x₂ j - MvPolynomial.eval x₂ (Q₀ j)) :=
          congrFun h j
        change a x₁ j = MvPolynomial.eval x₁ (Q₀ j) + (Mlin x₁).mulVec w j +
          ((a x₂ j - MvPolynomial.eval x₂ (Q₀ j)) - (Mlin x₂).mulVec w j)
        linear_combination -hj
      · have hj : a x₁ j = MvPolynomial.eval x₁ (Q₀ j) + (Mlin x₁).mulVec w j +
            ((a x₂ j - MvPolynomial.eval x₂ (Q₀ j)) - (Mlin x₂).mulVec w j) :=
          congrFun h j
        change (Mlin x₁).mulVec w j - (Mlin x₂).mulVec w j =
          (a x₁ j - MvPolynomial.eval x₁ (Q₀ j)) - (a x₂ j - MvPolynomial.eval x₂ (Q₀ j))
        linear_combination -hj
    have hcnt : ∑ x₁ : V, ∑ x₂ : V,
          ((Finset.univ.filter (fun w : W => (Mlin (x₁ - x₂)).mulVec w = diff x₁ - diff x₂)).card : ℝ) =
        ∑ x₂ : V, ∑ w : W,
          ((Finset.univ.filter (fun x₁ : V =>
            a x₁ = (fun j => MvPolynomial.eval x₁ (Q₀ j)) + (Mlin x₁).mulVec w +
              (diff x₂ - (Mlin x₂).mulVec w))).card : ℝ) := by
      have h1 : ∀ x₁ x₂ : V,
          ((Finset.univ.filter (fun w : W => (Mlin (x₁ - x₂)).mulVec w = diff x₁ - diff x₂)).card : ℝ) =
          ∑ w : W, if (Mlin (x₁ - x₂)).mulVec w = diff x₁ - diff x₂ then (1 : ℝ) else 0 := by
        intro x₁ x₂
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h2 : ∀ x₂ : V, ∀ w : W,
          ((Finset.univ.filter (fun x₁ : V =>
            a x₁ = (fun j => MvPolynomial.eval x₁ (Q₀ j)) + (Mlin x₁).mulVec w +
              (diff x₂ - (Mlin x₂).mulVec w))).card : ℝ) =
          ∑ x₁ : V, if (Mlin (x₁ - x₂)).mulVec w = diff x₁ - diff x₂ then (1 : ℝ) else 0 := by
        intro x₂ w
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        simp only [hiff x₁ x₂ w]
      simp_rw [h1, h2]
      calc ∑ x₁ : V, ∑ x₂ : V, ∑ w : W, _
          = ∑ x₂ : V, ∑ x₁ : V, ∑ w : W, _ := Finset.sum_comm
        _ = ∑ x₂ : V, ∑ w : W, ∑ x₁ : V, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    simp_rw [← Finset.sum_div]
    rw [hcnt]
    set Nsum : ℝ := ∑ x₂ : V, ∑ w : W,
      ((Finset.univ.filter (fun x₁ : V =>
        a x₁ = (fun j => MvPolynomial.eval x₁ (Q₀ j)) + (Mlin x₁).mulVec w +
          (diff x₂ - (Mlin x₂).mulVec w))).card : ℝ)
    have hpow1 : (p : ℝ) ^ (2 * n) = (p : ℝ) ^ n * (p : ℝ) ^ n := by rw [← pow_add]; congr 1; omega
    have hpow2 : (p : ℝ) ^ (n + m) = (p : ℝ) ^ n * (p : ℝ) ^ m := pow_add _ n m
    rw [hpow1, hpow2]
    field_simp [ne_of_gt hpn_pos, ne_of_gt hpm_pos]
  rw [havg] at hCS2
  -- Pigeonhole over (x₂, w) ∈ V × W
  let hitVal : V × W → ℝ := fun p' =>
    ((Finset.univ.filter (fun x₁ : V =>
      a x₁ = (fun j => MvPolynomial.eval x₁ (Q₀ j)) + (Mlin x₁).mulVec p'.2 +
        (diff p'.1 - (Mlin p'.1).mulVec p'.2))).card : ℝ) / (p : ℝ) ^ n
  have hex : ∃ p' : V × W, ‖S‖ ^ 4 ≤ hitVal p' := by
    by_contra hall
    push Not at hall
    have hlt : ∑ p' : V × W, hitVal p' < ∑ _p' : V × W, ‖S‖ ^ 4 :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := V × W)) (fun p' _ => hall p')
    have hcardVW : ∑ _p' : V × W, ‖S‖ ^ 4 = (p : ℝ) ^ (n + m) * ‖S‖ ^ 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
      simp only [V, W, card_vec, Nat.cast_pow, ← pow_add]
    rw [hcardVW] at hlt
    have hge : (p : ℝ) ^ (n + m) * ‖S‖ ^ 4 ≤ ∑ p' : V × W, hitVal p' := by
      have hpos := p_pow_pos (n + m) (p := p)
      have hprod : ∑ x₂ : V, ∑ w : W, hitVal (x₂, w) = ∑ p' : V × W, hitVal p' :=
        (Fintype.sum_prod_type hitVal).symm
      rw [← hprod]
      have := mul_le_mul_of_nonneg_left hCS2 (le_of_lt hpos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at this
    linarith
  rcases hex with ⟨⟨x₂, w⟩, hle⟩
  -- Construct degree-≤ 2 polynomial Q j corresponding to Q₀ j + (Mlin x · w)_j + const
  let c_const : Fin m → ZMod p := diff x₂ - (Mlin x₂).mulVec w
  let Q : Fin m → MvPolynomial (Fin n) (ZMod p) := fun j =>
    Q₀ j + (∑ i : Fin n, MvPolynomial.C ((Mlin (Pi.single i 1)).mulVec w j) * MvPolynomial.X i) +
      MvPolynomial.C (c_const j)
  refine ⟨Q, ?_, ?_⟩
  · intro j
    have hlin_deg : (∑ i : Fin n, MvPolynomial.C ((Mlin (Pi.single i 1)).mulVec w j) *
        MvPolynomial.X i).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
      have hm := MvPolynomial.totalDegree_mul
        (MvPolynomial.C ((Mlin (Pi.single i 1)).mulVec w j)) (MvPolynomial.X i)
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at hm
      omega
    have h1 := MvPolynomial.totalDegree_add
      (Q₀ j + ∑ i : Fin n, MvPolynomial.C ((Mlin (Pi.single i 1)).mulVec w j) * MvPolynomial.X i)
      (MvPolynomial.C (c_const j))
    have h2 := MvPolynomial.totalDegree_add (Q₀ j)
      (∑ i : Fin n, MvPolynomial.C ((Mlin (Pi.single i 1)).mulVec w j) * MvPolynomial.X i)
    rw [MvPolynomial.totalDegree_C] at h1
    have hQ0 := hQ₀deg j
    change (Q₀ j + (∑ i : Fin n, MvPolynomial.C ((Mlin (Pi.single i 1)).mulVec w j) *
      MvPolynomial.X i) + MvPolynomial.C (c_const j)).totalDegree ≤ 2
    omega
  · have hQ_eval : ∀ x₁ : V, ∀ j : Fin m,
        MvPolynomial.eval x₁ (Q j) =
          MvPolynomial.eval x₁ (Q₀ j) + (Mlin x₁).mulVec w j + c_const j := by
      intro x₁ j
      simp only [Q, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      congr 2
      have hx : x₁ = ∑ i : Fin n, x₁ i • Pi.single i (1 : ZMod p) := by
        ext r; simp [Pi.single_apply]
      conv_rhs => rw [hx]
      rw [map_sum]
      simp only [map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hfilt : Finset.univ.filter (fun x₁ : V =>
          a x₁ = (fun j => MvPolynomial.eval x₁ (Q₀ j)) + (Mlin x₁).mulVec w + c_const) =
        Finset.univ.filter (fun x₁ : V => ∀ j, a x₁ j = MvPolynomial.eval x₁ (Q j)) := by
      ext x₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Pi.add_apply, hQ_eval]
    simpa only [S, hitVal, c_const, hfilt] using hle

/-- Full Forward Transfer: `inv c C → agr (c^4) (5*C/4)`. -/
lemma forward_transfer (hp5 : 5 ≤ p) (c C : ℝ) (hc : 0 < c) (_hC : 0 < C)
    (hinv : ∀ n : ℕ,
      let V := Fin n → ZMod p
      ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let D := fun h : Fin (3 + 1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
      δ ^ (2 ^ (3 + 1) : ℕ) ≤ ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3 + 1) → V, D h x).re →
      ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
      c * δ ^ C ≤ ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) :
    ∀ (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p),
      let V := Fin n → ZMod p
      let ok := fun z : V × (Fin 3 → V) =>
        (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0
      let eps := ((Finset.univ.filter ok).card : ℝ) / (p : ℝ) ^ (4 * n)
      ∃ Q : Fin m → MvPolynomial (Fin n) (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) ∧
        c ^ 4 * eps ^ (5 * C / 4) ≤
          ((Finset.univ.filter (fun x => ∀ i, a x i = MvPolynomial.eval x (Q i))).card : ℝ) / (p : ℝ) ^ n := by
  intro n m a V ok eps
  have heps_pos : 0 < eps := by
    refine div_pos ?_ (p_pow_pos (4 * n))
    have h0 : ((0 : V), (0 : Fin 3 → V)) ∈ Finset.univ.filter ok := by
      simp [ok]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h0⟩)
  have heps_le1 : eps ≤ 1 := by
    refine (div_le_one (p_pow_pos (4 * n))).mpr ?_
    have hle : (Finset.univ.filter ok).card ≤ Fintype.card (V × (Fin 3 → V)) :=
      Finset.card_filter_le _ _
    have hc : Fintype.card (V × (Fin 3 → V)) = p ^ (4 * n) := by
      simp [V, Fintype.card_prod, ← pow_mul, ← pow_add]
      congr 1; omega
    exact_mod_cast (hc ▸ hle)
  set δ : ℝ := eps ^ ((5 : ℝ) / 16)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos heps_pos _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one (le_of_lt heps_pos) heps_le1 (by norm_num)
  have hδ16 : δ ^ (2 ^ (3 + 1) : ℕ) = eps ^ 5 := by
    rw [show (2 ^ (3 + 1) : ℕ) = 16 by norm_num]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt heps_pos)]
    norm_num
  have hU4 := u4_encFn_ge_success_pow5 n m a
  dsimp only at hU4
  change eps ^ 5 ≤ _ at hU4
  rw [← hδ16] at hU4
  obtain ⟨ψ, hψdeg, hψcorr⟩ := hinv (n + m) (encFn n m a) (norm_encFn_le n m a) δ hδ_pos hδ_le1 hU4
  obtain ⟨Q, hQdeg, hQhit⟩ := cubic_restrict_quad hp5 n m a ψ hψdeg
  refine ⟨Q, hQdeg, ?_⟩
  have hpow4 : (c * δ ^ C) ^ 4 = c ^ 4 * eps ^ (5 * C / 4) := by
    rw [mul_pow, ← Real.rpow_natCast (δ ^ C) 4, ← Real.rpow_mul (le_of_lt hδ_pos),
      ← Real.rpow_mul (le_of_lt heps_pos)]
    congr 2; ring
  have h0le : 0 ≤ c * δ ^ C := mul_nonneg (le_of_lt hc) (Real.rpow_nonneg (le_of_lt hδ_pos) C)
  calc c ^ 4 * eps ^ (5 * C / 4) = (c * δ ^ C) ^ 4 := hpow4.symm
    _ ≤ _ := pow_le_pow_left₀ h0le hψcorr 4
    _ ≤ _ := hQhit

end ForwardTransfer

end Conjectures.BenGreen.U4AgreementAux
