import Mathlib

namespace Conjectures.BenGreen.U4AgreementAux

open scoped BigOperators Classical
open Finset

lemma mul_le_one_nonneg {a b : ℝ} (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ 1) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  calc a * b ≤ 1 * 1 := mul_le_mul ha hb hb0 zero_le_one
    _ = 1 := one_mul 1

/-! ## Section 1: Character orthogonality and Gowers/additive differences -/

section BasicChar

variable {p : ℕ} [Fact p.Prime]

lemma card_vec (n : ℕ) : Fintype.card (Fin n → ZMod p) = p ^ n := by
  simp [ZMod.card]

lemma p_pos : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

lemma p_ne_zero_C : (p : ℂ) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma p_pow_pos (k : ℕ) : (0 : ℝ) < (p : ℝ) ^ k :=
  pow_pos p_pos k

lemma p_pow_ne_zero_C (k : ℕ) : ((p : ℂ) ^ k) ≠ 0 :=
  pow_ne_zero k p_ne_zero_C

lemma norm_stdAddChar (x : ZMod p) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma star_stdAddChar (x : ZMod p) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

lemma stdAddChar_add (x y : ZMod p) :
    (ZMod.stdAddChar (x + y) : ℂ) = ZMod.stdAddChar x * ZMod.stdAddChar y :=
  AddChar.map_add_eq_mul _ x y

lemma stdAddChar_sub (x y : ZMod p) :
    (ZMod.stdAddChar (x - y) : ℂ) = ZMod.stdAddChar x * star (ZMod.stdAddChar y) := by
  rw [sub_eq_add_neg, stdAddChar_add, star_stdAddChar]

lemma stdAddChar_zero : (ZMod.stdAddChar (0 : ZMod p) : ℂ) = 1 :=
  AddChar.map_zero_eq_one _

lemma stdAddChar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, stdAddChar_add, ih]

lemma stdAddChar_eq_one_iff (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) = 1 ↔ x = 0 := by
  constructor
  · intro h
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hp0 : (p : ℂ) ≠ 0 := p_ne_zero_C
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (x.val : ℂ) = (k : ℂ) * (p : ℂ) := by
      have hmul : (2 * Real.pi * Complex.I * (x.val : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) * (p : ℂ) := by
        have := congrArg (· * (p : ℂ)) hk
        simp only [div_mul_cancel₀ _ hp0] at this
        exact this
      have h2 : (2 * Real.pi * Complex.I) * (x.val : ℂ) = (2 * Real.pi * Complex.I) * ((k : ℂ) * (p : ℂ)) := by
        rw [hmul]; ring
      exact mul_left_cancel₀ hpi h2
    have h1z : (x.val : ℤ) = k * (p : ℤ) := by
      exact_mod_cast h1
    have hlt : x.val < p := x.val_lt
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hkneg | hkpos
      · have : k * (p : ℤ) < 0 := mul_neg_of_neg_of_pos hkneg (by exact_mod_cast (Fact.out : p.Prime).pos)
        omega
      · have : (p : ℤ) ≤ k * (p : ℤ) := le_mul_of_one_le_left (by positivity) (by omega)
        omega
    rw [hk0, zero_mul] at h1z
    have hval0 : x.val = 0 := by omega
    exact (ZMod.val_eq_zero x).mp hval0
  · rintro rfl
    exact stdAddChar_zero

lemma sum_stdAddChar_mul (a : ZMod p) :
    ∑ x : ZMod p, (ZMod.stdAddChar (a * x) : ℂ) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ZMod.card]
  · have hne : (ZMod.stdAddChar a : ℂ) ≠ 1 := by
      intro h
      exact ha ((stdAddChar_eq_one_iff a).mp h)
    set S : ℂ := ∑ x : ZMod p, (ZMod.stdAddChar (a * x) : ℂ)
    set z : ℂ := (ZMod.stdAddChar a : ℂ)
    have hshift : z * S = S := by
      simp only [S, z, Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x + 1) (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => add_right_cancel h)
        (fun y _ => ⟨y - 1, Finset.mem_univ _, sub_add_cancel y 1⟩)
        (fun x _ => ?_)
      rw [mul_add, mul_one, stdAddChar_add, mul_comm]
    have hsub : (z - 1) * S = 0 := by
      calc (z - 1) * S = z * S - S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

def dot {m : ℕ} (u v : Fin m → ZMod p) : ZMod p :=
  ∑ i : Fin m, u i * v i

lemma dot_comm {m : ℕ} (u v : Fin m → ZMod p) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma dot_add_left {m : ℕ} (u₁ u₂ v : Fin m → ZMod p) :
    dot (u₁ + u₂) v = dot u₁ v + dot u₂ v := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {m : ℕ} (u v₁ v₂ : Fin m → ZMod p) :
    dot u (v₁ + v₂) = dot u v₁ + dot u v₂ := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {m : ℕ} (u₁ u₂ v : Fin m → ZMod p) :
    dot (u₁ - u₂) v = dot u₁ v - dot u₂ v := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {m : ℕ} (u v₁ v₂ : Fin m → ZMod p) :
    dot u (v₁ - v₂) = dot u v₁ - dot u v₂ := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_neg_left {m : ℕ} (u v : Fin m → ZMod p) : dot (-u) v = -dot u v := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dot_neg_right {m : ℕ} (u v : Fin m → ZMod p) : dot u (-v) = -dot u v := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dot_zero_left {m : ℕ} (v : Fin m → ZMod p) : dot (0 : Fin m → ZMod p) v = 0 := by
  simp [dot]

lemma dot_zero_right {m : ℕ} (u : Fin m → ZMod p) : dot u (0 : Fin m → ZMod p) = 0 := by
  simp [dot]

lemma sum_stdAddChar_dot {m : ℕ} (a : Fin m → ZMod p) :
    ∑ y : Fin m → ZMod p, (ZMod.stdAddChar (dot a y) : ℂ) =
      if a = 0 then (p : ℂ) ^ m else 0 := by
  have hprod : ∑ y : Fin m → ZMod p, (ZMod.stdAddChar (dot a y) : ℂ) =
      ∏ i : Fin m, ∑ t : ZMod p, (ZMod.stdAddChar (a i * t) : ℂ) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    exact stdAddChar_sum Finset.univ (fun i => a i * y i)
  rw [hprod]
  simp_rw [sum_stdAddChar_mul]
  split_ifs with ha
  · subst ha
    simp
  · have hex : ∃ i : Fin m, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

lemma avg_stdAddChar_dot {m : ℕ} (a : Fin m → ZMod p) :
    ((p : ℂ) ^ m)⁻¹ * ∑ y : Fin m → ZMod p, (ZMod.stdAddChar (dot a y) : ℂ) =
      if a = 0 then 1 else 0 := by
  rw [sum_stdAddChar_dot]
  split_ifs
  · exact inv_mul_cancel₀ (p_pow_ne_zero_C m)
  · simp

lemma avg_stdAddChar_neg_dot {m : ℕ} (a : Fin m → ZMod p) :
    ((p : ℂ) ^ m)⁻¹ * ∑ y : Fin m → ZMod p, (ZMod.stdAddChar (-dot a y) : ℂ) =
      if a = 0 then 1 else 0 := by
  have h : ∑ y : Fin m → ZMod p, (ZMod.stdAddChar (-dot a y) : ℂ) =
      ∑ y : Fin m → ZMod p, (ZMod.stdAddChar (dot (-a) y) : ℂ) := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [dot_neg_left]
  rw [h, avg_stdAddChar_dot]
  simp

lemma sum_stdAddChar_linear {n : ℕ} (L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    ∑ x : Fin n → ZMod p, (ZMod.stdAddChar (L x) : ℂ) =
      if L = 0 then (p : ℂ) ^ n else 0 := by
  let a : Fin n → ZMod p := fun i => L (Pi.single i 1)
  have hL : ∀ x : Fin n → ZMod p, L x = dot a x := by
    intro x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod p) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dot, a]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have ha0 : a = 0 ↔ L = 0 := by
    constructor
    · intro h
      apply LinearMap.ext; intro x
      rw [hL x, h, dot_zero_left]
      rfl
    · intro h
      ext i
      simp [a, h]
  simp_rw [hL, sum_stdAddChar_dot, ha0]

lemma sum_stdAddChar_subspace {n : ℕ} (U : Submodule (ZMod p) (Fin n → ZMod p))
    (v : Fin n → ZMod p) :
    ∑ x ∈ (Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U)),
      (ZMod.stdAddChar (dot v x) : ℂ) =
      if ∀ x ∈ U, dot v x = 0 then ((Finset.univ.filter (fun x => x ∈ U)).card : ℂ) else 0 := by
  split_ifs with hv
  · calc ∑ x ∈ Finset.univ.filter (fun x => x ∈ U), (ZMod.stdAddChar (dot v x) : ℂ)
        = ∑ x ∈ Finset.univ.filter (fun x => x ∈ U), (1 : ℂ) := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [hv x (Finset.mem_filter.mp hx).2, stdAddChar_zero]
      _ = ((Finset.univ.filter (fun x => x ∈ U)).card : ℂ) := by simp
  · push Not at hv
    rcases hv with ⟨u₀, hu₀, hne⟩
    have hchar : (ZMod.stdAddChar (dot v u₀) : ℂ) ≠ 1 := by
      intro h
      exact hne ((stdAddChar_eq_one_iff _).mp h)
    have hshift : (ZMod.stdAddChar (dot v u₀) : ℂ) *
        ∑ x ∈ Finset.univ.filter (fun x => x ∈ U), (ZMod.stdAddChar (dot v x) : ℂ) =
        ∑ x ∈ Finset.univ.filter (fun x => x ∈ U), (ZMod.stdAddChar (dot v x) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x + u₀) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact U.add_mem hx hu₀
      · intro x₁ _ x₂ _ h
        exact add_right_cancel h
      · intro y hy
        refine ⟨y - u₀, ?_, sub_add_cancel y u₀⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact U.sub_mem hy hu₀
      · intro x _
        rw [dot_add_right, stdAddChar_add]
        ring
    have hsub : ((ZMod.stdAddChar (dot v u₀) : ℂ) - 1) *
        ∑ x ∈ Finset.univ.filter (fun x => x ∈ U), (ZMod.stdAddChar (dot v x) : ℂ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hchar)

end BasicChar

/-! ## Section 2: Additive & Gowers differences, and generic U^3 box inequality -/

section Differences

variable {H : Type*} [AddCommGroup H]

def d1 {A : Type*} [AddCommGroup A] (h : H) (g : H → A) (x : H) : A :=
  g (x + h) - g x

def d2 {A : Type*} [AddCommGroup A] (h₁ h₂ : H) (g : H → A) (x : H) : A :=
  d1 h₁ (d1 h₂ g) x

def d3 {A : Type*} [AddCommGroup A] (h₁ h₂ h₃ : H) (g : H → A) (x : H) : A :=
  d1 h₁ (d2 h₂ h₃ g) x

def d4 {A : Type*} [AddCommGroup A] (h₁ h₂ h₃ h₄ : H) (g : H → A) (x : H) : A :=
  d1 h₁ (d3 h₂ h₃ h₄ g) x

lemma foldr_d3_eq {A : Type*} [AddCommGroup A] (a : H → A) (h : Fin 3 → H) (x : H) :
    (List.ofFn h).foldr (fun u g y => g (y + u) - g y) a x = d3 (h 0) (h 1) (h 2) a x := by
  simp [List.ofFn_succ, d3, d2, d1]

lemma d1_comm {A : Type*} [AddCommGroup A] (h₁ h₂ : H) (g : H → A) (x : H) :
    d1 h₁ (d1 h₂ g) x = d1 h₂ (d1 h₁ g) x := by
  simp only [d1, add_right_comm]
  abel

lemma d2_comm {A : Type*} [AddCommGroup A] (h₁ h₂ : H) (g : H → A) (x : H) :
    d2 h₁ h₂ g x = d2 h₂ h₁ g x :=
  d1_comm h₁ h₂ g x

lemma d3_comm12 {A : Type*} [AddCommGroup A] (h₁ h₂ h₃ : H) (g : H → A) (x : H) :
    d3 h₁ h₂ h₃ g x = d3 h₂ h₁ h₃ g x := by
  simp only [d3]
  exact d1_comm h₁ h₂ (d1 h₃ g) x

lemma d3_comm23 {A : Type*} [AddCommGroup A] (h₁ h₂ h₃ : H) (g : H → A) (x : H) :
    d3 h₁ h₂ h₃ g x = d3 h₁ h₃ h₂ g x := by
  simp only [d3, d1, d2_comm h₂ h₃ g]

lemma d3_comm13 {A : Type*} [AddCommGroup A] (h₁ h₂ h₃ : H) (g : H → A) (x : H) :
    d3 h₁ h₂ h₃ g x = d3 h₃ h₂ h₁ g x := by
  rw [d3_comm12, d3_comm23, d3_comm12]

lemma d3_eq_d2_sub {A : Type*} [AddCommGroup A] (h₁ h₂ h₃ : H) (g : H → A) (x : H) :
    d3 h₁ h₂ h₃ g x = d2 h₂ h₃ g (x + h₁) - d2 h₂ h₃ g x := rfl

lemma d3_zero {A : Type*} [AddCommGroup A] (g : H → A) (x : H) :
    d3 (0 : H) 0 0 g x = 0 := by
  simp [d3, d2, d1]

def g1 (h : H) (f : H → ℂ) (x : H) : ℂ :=
  f x * star (f (x + h))

def g2 (h₁ h₂ : H) (f : H → ℂ) (x : H) : ℂ :=
  g1 h₁ (g1 h₂ f) x

def g3 (h₁ h₂ h₃ : H) (f : H → ℂ) (x : H) : ℂ :=
  g1 h₁ (g2 h₂ h₃ f) x

def g4 (h₁ h₂ h₃ h₄ : H) (f : H → ℂ) (x : H) : ℂ :=
  g1 h₁ (g3 h₂ h₃ h₄ f) x

lemma foldr_g3_eq (f : H → ℂ) (h : Fin 3 → H) (x : H) :
    (List.ofFn h).foldr (fun u g y => g y * star (g (y + u))) f x =
      g3 (h 0) (h 1) (h 2) f x := by
  simp [List.ofFn_succ, g3, g2, g1]

lemma foldr_g4_eq (f : H → ℂ) (h : Fin 4 → H) (x : H) :
    (List.ofFn h).foldr (fun u g y => g y * star (g (y + u))) f x =
      g4 (h 0) (h 1) (h 2) (h 3) f x := by
  simp [List.ofFn_succ, g4, g3, g2, g1]

lemma g1_comm (h₁ h₂ : H) (f : H → ℂ) (x : H) :
    g1 h₁ (g1 h₂ f) x = g1 h₂ (g1 h₁ f) x := by
  simp only [g1, star_mul', star_star, add_right_comm]
  ring

lemma g2_comm (h₁ h₂ : H) (f : H → ℂ) (x : H) :
    g2 h₁ h₂ f x = g2 h₂ h₁ f x :=
  g1_comm h₁ h₂ f x

lemma g3_comm12 (h₁ h₂ h₃ : H) (f : H → ℂ) (x : H) :
    g3 h₁ h₂ h₃ f x = g3 h₂ h₁ h₃ f x :=
  g1_comm h₁ h₂ (g1 h₃ f) x

lemma g3_comm23 (h₁ h₂ h₃ : H) (f : H → ℂ) (x : H) :
    g3 h₁ h₂ h₃ f x = g3 h₁ h₃ h₂ f x := by
  simp only [g3, g1, g2_comm h₂ h₃ f]

lemma g3_comm13 (h₁ h₂ h₃ : H) (f : H → ℂ) (x : H) :
    g3 h₁ h₂ h₃ f x = g3 h₃ h₂ h₁ f x := by
  rw [g3_comm12, g3_comm23, g3_comm12]

lemma g1_mul (h : H) (f₁ f₂ : H → ℂ) (x : H) :
    g1 h (fun y => f₁ y * f₂ y) x = g1 h f₁ x * g1 h f₂ x := by
  simp only [g1, star_mul']
  ring

lemma g2_mul (h₁ h₂ : H) (f₁ f₂ : H → ℂ) (x : H) :
    g2 h₁ h₂ (fun y => f₁ y * f₂ y) x = g2 h₁ h₂ f₁ x * g2 h₁ h₂ f₂ x := by
  simp only [g2, g1, star_mul']
  ring

lemma g3_mul (h₁ h₂ h₃ : H) (f₁ f₂ : H → ℂ) (x : H) :
    g3 h₁ h₂ h₃ (fun y => f₁ y * f₂ y) x = g3 h₁ h₂ h₃ f₁ x * g3 h₁ h₂ h₃ f₂ x := by
  simp only [g3, g2, g1, star_mul', star_star]
  ring

lemma norm_g1_le (h : H) (f : H → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (x : H) :
    ‖g1 h f x‖ ≤ 1 := by
  rw [g1, norm_mul, norm_star]
  exact mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hf _) (hf _)

lemma norm_g2_le (h₁ h₂ : H) (f : H → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (x : H) :
    ‖g2 h₁ h₂ f x‖ ≤ 1 :=
  norm_g1_le h₁ _ (norm_g1_le h₂ f hf) x

lemma norm_g3_le (h₁ h₂ h₃ : H) (f : H → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (x : H) :
    ‖g3 h₁ h₂ h₃ f x‖ ≤ 1 :=
  norm_g1_le h₁ _ (norm_g2_le h₂ h₃ f hf) x

lemma g1_stdAddChar {p : ℕ} [Fact p.Prime] (h : H) (P : H → ZMod p) (x : H) :
    g1 h (fun y => (ZMod.stdAddChar (P y) : ℂ)) x =
      ZMod.stdAddChar (-(d1 h P x)) := by
  simp only [g1, d1, star_stdAddChar, ← stdAddChar_add]
  congr 1
  abel

lemma g2_stdAddChar {p : ℕ} [Fact p.Prime] (h₁ h₂ : H) (P : H → ZMod p) (x : H) :
    g2 h₁ h₂ (fun y => (ZMod.stdAddChar (P y) : ℂ)) x =
      ZMod.stdAddChar (d2 h₁ h₂ P x) := by
  simp only [g2, g1, d2, d1, star_stdAddChar, ← stdAddChar_add]
  congr 1
  abel

lemma g3_stdAddChar {p : ℕ} [Fact p.Prime] (h₁ h₂ h₃ : H) (P : H → ZMod p) (x : H) :
    g3 h₁ h₂ h₃ (fun y => (ZMod.stdAddChar (P y) : ℂ)) x =
      ZMod.stdAddChar (-(d3 h₁ h₂ h₃ P x)) := by
  simp only [g3, g2_stdAddChar, g1, d3, d1, star_stdAddChar, ← stdAddChar_add]
  congr 1
  abel

lemma g3_expand (h₁ h₂ h₃ : H) (f : H → ℂ) (x : H) :
    g3 h₁ h₂ h₃ f x =
      f x * star (f (x + h₁)) * star (f (x + h₂)) * star (f (x + h₃)) *
      f (x + h₁ + h₂) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
      star (f (x + h₁ + h₂ + h₃)) := by
  simp only [g3, g2, g1, star_mul', star_star, add_assoc]
  ring

lemma g3_star (h₁ h₂ h₃ : H) (f : H → ℂ) (x : H) :
    g3 h₁ h₂ h₃ (fun y => star (f y)) x = star (g3 h₁ h₂ h₃ f x) := by
  simp only [g3, g2, g1, star_mul', star_star]

lemma g3_shift (a h₁ h₂ h₃ : H) (f : H → ℂ) (x : H) :
    g3 h₁ h₂ h₃ (fun y => f (a + y)) x = g3 h₁ h₂ h₃ f (a + x) := by
  simp only [g3, g2, g1, add_assoc]

/-! ### Complex Cauchy-Schwarz helper and generic U^3 box inequality -/

lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have h2 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (∑ i ∈ s, (1 : ℝ) * ‖f i‖) ^ 2 ≤
      (∑ i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  exact le_trans h2 h3

lemma norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖b i‖ := by
    calc ‖∑ i ∈ s, a i * b i‖
        ≤ ∑ i ∈ s, ‖a i * b i‖ := norm_sum_le s _
      _ ≤ ∑ i ∈ s, ‖b i‖ := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (ha i hi)
  have h2 : ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖b i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖b i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  exact le_trans h2 h3

lemma norm_sq_sum_eq_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = (∑ i ∈ s, ∑ j ∈ s, f i * star (f j)).re := by
  have h : (↑(‖∑ i ∈ s, f i‖ ^ 2) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, f i * star (f j) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [starRingEnd_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [← h, Complex.ofReal_re]

variable [Fintype H]

def u3Sum (g : H → ℂ) : ℂ :=
  ∑ x : H, ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, g3 h₁ h₂ h₃ g x

lemma u3Sum_eq_sum_norm_sq (g : H → ℂ) :
    (u3Sum g).re = ∑ h₁ : H, ∑ h₂ : H, ‖∑ x : H, g2 h₁ h₂ g x‖ ^ 2 := by
  have h : u3Sum g = ∑ h₁ : H, ∑ h₂ : H, ∑ x : H, ∑ y : H,
      g2 h₁ h₂ g x * star (g2 h₁ h₂ g y) := by
    unfold u3Sum
    calc ∑ x : H, ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, g3 h₁ h₂ h₃ g x
        = ∑ h₁ : H, ∑ h₂ : H, ∑ x : H, ∑ h₃ : H, g3 h₁ h₂ h₃ g x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun h₁ _ => ?_)
            rw [Finset.sum_comm]
      _ = ∑ h₁ : H, ∑ h₂ : H, ∑ x : H, ∑ y : H, g2 h₁ h₂ g x * star (g2 h₁ h₂ g y) := by
            refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ =>
              Finset.sum_congr rfl (fun x _ => ?_)))
            refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h₃ => ?_)
            rw [g3_comm13, g3_comm23]
            rfl
  rw [h]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))
  rw [norm_sq_sum_eq_re]
  simp only [Complex.re_sum]

lemma u3Sum_re_nonneg (g : H → ℂ) : 0 ≤ (u3Sum g).re := by
  rw [u3Sum_eq_sum_norm_sq]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma u3Sum_star (g : H → ℂ) : (u3Sum (fun y => star (g y))).re = (u3Sum g).re := by
  have h : u3Sum (fun y => star (g y)) = star (u3Sum g) := by
    simp only [u3Sum, g3_star, star_sum]
  rw [h]
  simp

lemma u3Sum_shift (a : H) (g : H → ℂ) : u3Sum (fun y => g (a + y)) = u3Sum g := by
  unfold u3Sum
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun x => ?_)
  change ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, g3 h₁ h₂ h₃ (fun y => g (a + y)) x =
    ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, g3 h₁ h₂ h₃ g (a + x)
  simp only [g3_shift]

omit [AddCommGroup H] in
private lemma sum4_swap_bc_aa' {α : Type*} [AddCommMonoid α] (F : H → H → H → H → α) :
    ∑ b : H, ∑ c : H, ∑ a : H, ∑ a' : H, F a a' b c =
      ∑ a : H, ∑ a' : H, ∑ b : H, ∑ c : H, F a a' b c := by
  calc ∑ b : H, ∑ c : H, ∑ a : H, ∑ a' : H, F a a' b c
      = ∑ b : H, ∑ a : H, ∑ c : H, ∑ a' : H, F a a' b c :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a : H, ∑ b : H, ∑ c : H, ∑ a' : H, F a a' b c := Finset.sum_comm
    _ = ∑ a : H, ∑ b : H, ∑ a' : H, ∑ c : H, F a a' b c :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ a : H, ∑ a' : H, ∑ b : H, ∑ c : H, F a a' b c :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

omit [AddCommGroup H] in
private lemma sum3_swap_c_bb' {α : Type*} [AddCommMonoid α] (G : H → H → H → α) :
    ∑ c : H, ∑ b : H, ∑ b' : H, G b b' c = ∑ b : H, ∑ b' : H, ∑ c : H, G b b' c := by
  calc ∑ c : H, ∑ b : H, ∑ b' : H, G b b' c
      = ∑ b : H, ∑ c : H, ∑ b' : H, G b b' c := Finset.sum_comm
    _ = ∑ b : H, ∑ b' : H, ∑ c : H, G b b' c :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private lemma box_U3_step1 (g : H → ℂ) (φ₁ φ₂ φ₃ : H → H → ℂ)
    (hφ₁ : ∀ b c, ‖φ₁ b c‖ ≤ 1) :
    ‖∑ a : H, ∑ b : H, ∑ c : H, g (a + b + c) * φ₁ b c * φ₂ a c * φ₃ a b‖ ^ 2 ≤
      (Fintype.card H : ℝ) ^ 2 * (∑ a : H, ∑ a' : H, ∑ b : H, ∑ c : H,
        g (a + b + c) * star (g (a' + b + c)) *
        (φ₂ a c * star (φ₂ a' c)) * (φ₃ a b * star (φ₃ a' b))).re := by
  have hrew : ∑ a : H, ∑ b : H, ∑ c : H, g (a + b + c) * φ₁ b c * φ₂ a c * φ₃ a b =
      ∑ p : H × H, φ₁ p.1 p.2 * ∑ a : H, g (a + p.1 + p.2) * φ₂ a p.2 * φ₃ a p.1 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [hrew]
  have hcs := norm_sum_mul_sq_le (Finset.univ : Finset (H × H))
    (fun p => φ₁ p.1 p.2)
    (fun p => ∑ a : H, g (a + p.1 + p.2) * φ₂ a p.2 * φ₃ a p.1)
    (fun p _ => hφ₁ p.1 p.2)
  have hcard : ((Finset.univ : Finset (H × H)).card : ℝ) = (Fintype.card H : ℝ) ^ 2 := by
    simp [sq]
  rw [hcard] at hcs
  have heq : ∑ p : H × H, ‖∑ a : H, g (a + p.1 + p.2) * φ₂ a p.2 * φ₃ a p.1‖ ^ 2 =
      (∑ a : H, ∑ a' : H, ∑ b : H, ∑ c : H,
        g (a + b + c) * star (g (a' + b + c)) *
        (φ₂ a c * star (φ₂ a' c)) * (φ₃ a b * star (φ₃ a' b))).re := by
    rw [Fintype.sum_prod_type]
    rw [← sum4_swap_bc_aa' (fun a a' b c =>
      g (a + b + c) * star (g (a' + b + c)) *
      (φ₂ a c * star (φ₂ a' c)) * (φ₃ a b * star (φ₃ a' b)))]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [norm_sq_sum_eq_re]
    congr 1
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => by
      simp only [star_mul']; ring))
  rw [heq] at hcs
  exact hcs

private lemma box_U3_step2 (g : H → ℂ) (φ₂ φ₃ : H → H → ℂ)
    (hφ₂ : ∀ a c, ‖φ₂ a c‖ ≤ 1) :
    ‖∑ a : H, ∑ a' : H, ∑ b : H, ∑ c : H,
        g (a + b + c) * star (g (a' + b + c)) *
        (φ₂ a c * star (φ₂ a' c)) * (φ₃ a b * star (φ₃ a' b))‖ ^ 2 ≤
      (Fintype.card H : ℝ) ^ 3 * (∑ a : H, ∑ a' : H, ∑ b : H, ∑ b' : H, ∑ c : H,
        (g (a + b + c) * star (g (a' + b + c)) * star (g (a + b' + c)) * g (a' + b' + c)) *
        (φ₃ a b * star (φ₃ a' b) * star (φ₃ a b') * φ₃ a' b')).re := by
  have hrew : ∑ a : H, ∑ a' : H, ∑ b : H, ∑ c : H,
        g (a + b + c) * star (g (a' + b + c)) *
        (φ₂ a c * star (φ₂ a' c)) * (φ₃ a b * star (φ₃ a' b)) =
      ∑ p : (H × H) × H, (φ₂ p.1.1 p.2 * star (φ₂ p.1.2 p.2)) *
        ∑ b : H, g (p.1.1 + b + p.2) * star (g (p.1.2 + b + p.2)) *
          (φ₃ p.1.1 b * star (φ₃ p.1.2 b)) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  rw [hrew]
  have hcs := norm_sum_mul_sq_le (Finset.univ : Finset ((H × H) × H))
    (fun p => φ₂ p.1.1 p.2 * star (φ₂ p.1.2 p.2))
    (fun p => ∑ b : H, g (p.1.1 + b + p.2) * star (g (p.1.2 + b + p.2)) *
        (φ₃ p.1.1 b * star (φ₃ p.1.2 b)))
    (fun p _ => by
      rw [norm_mul, norm_star]
      exact mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hφ₂ p.1.1 p.2) (hφ₂ p.1.2 p.2))
  have hcard : ((Finset.univ : Finset ((H × H) × H)).card : ℝ) = (Fintype.card H : ℝ) ^ 3 := by
    simp; ring
  rw [hcard] at hcs
  have heq : ∑ p : (H × H) × H,
        ‖∑ b : H, g (p.1.1 + b + p.2) * star (g (p.1.2 + b + p.2)) *
          (φ₃ p.1.1 b * star (φ₃ p.1.2 b))‖ ^ 2 =
      (∑ a : H, ∑ a' : H, ∑ b : H, ∑ b' : H, ∑ c : H,
        (g (a + b + c) * star (g (a' + b + c)) * star (g (a + b' + c)) * g (a' + b' + c)) *
        (φ₃ a b * star (φ₃ a' b) * star (φ₃ a b') * φ₃ a' b')).re := by
    simp only [Fintype.sum_prod_type]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [← sum3_swap_c_bb' (fun b b' c =>
      (g (a + b + c) * star (g (a' + b + c)) * star (g (a + b' + c)) * g (a' + b' + c)) *
      (φ₃ a b * star (φ₃ a' b) * star (φ₃ a b') * φ₃ a' b'))]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [norm_sq_sum_eq_re]
    congr 1
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => by
      simp only [star_mul', star_star]; ring))
  rw [heq] at hcs
  exact hcs

private lemma box_U3_step3 (g : H → ℂ) (φ₃ : H → H → ℂ)
    (hφ₃ : ∀ a b, ‖φ₃ a b‖ ≤ 1) :
    ‖∑ a : H, ∑ a' : H, ∑ b : H, ∑ b' : H, ∑ c : H,
        (g (a + b + c) * star (g (a' + b + c)) * star (g (a + b' + c)) * g (a' + b' + c)) *
        (φ₃ a b * star (φ₃ a' b) * star (φ₃ a b') * φ₃ a' b')‖ ^ 2 ≤
      (Fintype.card H : ℝ) ^ 6 * (u3Sum g).re := by
  set N : ℝ := (Fintype.card H : ℝ)
  have hrew : ∑ a : H, ∑ a' : H, ∑ b : H, ∑ b' : H, ∑ c : H,
        (g (a + b + c) * star (g (a' + b + c)) * star (g (a + b' + c)) * g (a' + b' + c)) *
        (φ₃ a b * star (φ₃ a' b) * star (φ₃ a b') * φ₃ a' b') =
      ∑ p : (H × H) × (H × H),
        (φ₃ p.1.1 p.2.1 * star (φ₃ p.1.2 p.2.1) * star (φ₃ p.1.1 p.2.2) * φ₃ p.1.2 p.2.2) *
        ∑ c : H, g (p.1.1 + p.2.1 + c) * star (g (p.1.2 + p.2.1 + c)) *
          star (g (p.1.1 + p.2.2 + c)) * g (p.1.2 + p.2.2 + c) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ =>
      Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  rw [hrew]
  have hcs := norm_sum_mul_sq_le (Finset.univ : Finset ((H × H) × (H × H)))
    (fun p => φ₃ p.1.1 p.2.1 * star (φ₃ p.1.2 p.2.1) * star (φ₃ p.1.1 p.2.2) * φ₃ p.1.2 p.2.2)
    (fun p => ∑ c : H, g (p.1.1 + p.2.1 + c) * star (g (p.1.2 + p.2.1 + c)) *
        star (g (p.1.1 + p.2.2 + c)) * g (p.1.2 + p.2.2 + c))
    (fun p _ => by
      simp only [norm_mul, norm_star]
      have h1 := mul_le_one_nonneg (norm_nonneg _) (norm_nonneg _) (hφ₃ p.1.1 p.2.1) (hφ₃ p.1.2 p.2.1)
      have h2 := mul_le_one_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) h1 (hφ₃ p.1.1 p.2.2)
      exact mul_le_one_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (norm_nonneg _) h2 (hφ₃ p.1.2 p.2.2))
  have hcard : ((Finset.univ : Finset ((H × H) × (H × H))).card : ℝ) = N ^ 4 := by
    simp [N]; ring
  rw [hcard] at hcs
  have hinner : ∑ p : (H × H) × (H × H),
      ‖∑ c : H, g (p.1.1 + p.2.1 + c) * star (g (p.1.2 + p.2.1 + c)) *
        star (g (p.1.1 + p.2.2 + c)) * g (p.1.2 + p.2.2 + c)‖ ^ 2 =
      N ^ 2 * (u3Sum g).re := by
    set K : H → H → H → H → H → H → ℂ := fun a a' b b' c c' =>
      (g (a + b + c) * star (g (a' + b + c)) * star (g (a + b' + c)) * g (a' + b' + c)) *
      star (g (a + b + c') * star (g (a' + b + c')) * star (g (a + b' + c')) * g (a' + b' + c'))
    have hstep1 : ∀ a b : H, ∑ a' : H, ∑ b' : H, ∑ c : H, ∑ c' : H, K a a' b b' c c' = u3Sum g := by
      intro a b
      have h1 : ∑ a' : H, ∑ b' : H, ∑ c : H, ∑ c' : H, K a a' b b' c c' =
          ∑ h₁ : H, ∑ h₂ : H, ∑ x : H, ∑ h₃ : H, g3 h₁ h₂ h₃ g x := by
        refine (Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun h₁ => ?_)).symm
        refine Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun h₂ => ?_)
        refine Fintype.sum_equiv (Equiv.addLeft (-(a + b))) _ _ (fun x => ?_)
        refine Fintype.sum_equiv (Equiv.addLeft (-(a + b) + x)) _ _ (fun h₃ => ?_)
        change g3 h₁ h₂ h₃ g x = K a (a + h₁) b (b + h₂) (-(a + b) + x) (-(a + b) + x + h₃)
        simp only [K, star_mul', star_star]
        have e0 : a + b + (-(a + b) + x) = x := by abel
        have e1 : a + h₁ + b + (-(a + b) + x) = x + h₁ := by abel
        have e2 : a + (b + h₂) + (-(a + b) + x) = x + h₂ := by abel
        have e3 : a + h₁ + (b + h₂) + (-(a + b) + x) = x + h₁ + h₂ := by abel
        have e4 : a + b + (-(a + b) + x + h₃) = x + h₃ := by abel
        have e5 : a + h₁ + b + (-(a + b) + x + h₃) = x + h₁ + h₃ := by abel
        have e6 : a + (b + h₂) + (-(a + b) + x + h₃) = x + h₂ + h₃ := by abel
        have e7 : a + h₁ + (b + h₂) + (-(a + b) + x + h₃) = x + h₁ + h₂ + h₃ := by abel
        rw [e0, e1, e2, e3, e4, e5, e6, e7, g3_expand]
        ring
      rw [h1]
      unfold u3Sum
      calc ∑ h₁ : H, ∑ h₂ : H, ∑ x : H, ∑ h₃ : H, g3 h₁ h₂ h₃ g x
          = ∑ h₁ : H, ∑ x : H, ∑ h₂ : H, ∑ h₃ : H, g3 h₁ h₂ h₃ g x :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ x : H, ∑ h₁ : H, ∑ h₂ : H, ∑ h₃ : H, g3 h₁ h₂ h₃ g x := Finset.sum_comm
    have hC : (∑ p : (H × H) × (H × H), ∑ c : H, ∑ c' : H, K p.1.1 p.1.2 p.2.1 p.2.2 c c') =
        ((Fintype.card H : ℂ) ^ 2) * u3Sum g := by
      simp only [Fintype.sum_prod_type]
      calc ∑ a : H, ∑ a' : H, ∑ b : H, ∑ b' : H, ∑ c : H, ∑ c' : H, K a a' b b' c c'
          = ∑ a : H, ∑ b : H, ∑ a' : H, ∑ b' : H, ∑ c : H, ∑ c' : H, K a a' b b' c c' :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ a : H, ∑ b : H, u3Sum g :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hstep1 a b))
        _ = ((Fintype.card H : ℂ) ^ 2) * u3Sum g := by simp [sq, mul_assoc]
    have hL : ∑ p : (H × H) × (H × H),
        ‖∑ c : H, g (p.1.1 + p.2.1 + c) * star (g (p.1.2 + p.2.1 + c)) *
          star (g (p.1.1 + p.2.2 + c)) * g (p.1.2 + p.2.2 + c)‖ ^ 2 =
        (∑ p : (H × H) × (H × H), ∑ c : H, ∑ c' : H, K p.1.1 p.1.2 p.2.1 p.2.2 c c').re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      exact norm_sq_sum_eq_re Finset.univ _
    rw [hL, hC]
    have hcast : ((Fintype.card H : ℂ) ^ 2) = ↑(N ^ 2) := by simp [N]
    rw [hcast, Complex.re_ofReal_mul]
  rw [hinner] at hcs
  calc ‖_‖ ^ 2 ≤ N ^ 4 * (N ^ 2 * (u3Sum g).re) := hcs
    _ = N ^ 6 * (u3Sum g).re := by ring

/-- Generic 3-variable Gowers-Cauchy-Schwarz box inequality on any finite abelian group H. -/
lemma box_U3 (g : H → ℂ) (φ₁ φ₂ φ₃ : H → H → ℂ)
    (hφ₁ : ∀ b c, ‖φ₁ b c‖ ≤ 1)
    (hφ₂ : ∀ a c, ‖φ₂ a c‖ ≤ 1)
    (hφ₃ : ∀ a b, ‖φ₃ a b‖ ≤ 1) :
    ‖∑ a : H, ∑ b : H, ∑ c : H, g (a + b + c) * φ₁ b c * φ₂ a c * φ₃ a b‖ ^ 8 ≤
      (Fintype.card H : ℝ) ^ 20 * (u3Sum g).re := by
  set N : ℝ := (Fintype.card H : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set L : ℝ := ‖∑ a : H, ∑ b : H, ∑ c : H, g (a + b + c) * φ₁ b c * φ₂ a c * φ₃ a b‖
  set I1 : ℂ := ∑ a : H, ∑ a' : H, ∑ b : H, ∑ c : H,
      g (a + b + c) * star (g (a' + b + c)) *
      (φ₂ a c * star (φ₂ a' c)) * (φ₃ a b * star (φ₃ a' b))
  set I2 : ℂ := ∑ a : H, ∑ a' : H, ∑ b : H, ∑ b' : H, ∑ c : H,
      (g (a + b + c) * star (g (a' + b + c)) * star (g (a + b' + c)) * g (a' + b' + c)) *
      (φ₃ a b * star (φ₃ a' b) * star (φ₃ a b') * φ₃ a' b')
  have hS1 := box_U3_step1 g φ₁ φ₂ φ₃ hφ₁
  have hS2 := box_U3_step2 g φ₂ φ₃ hφ₂
  have hS3 := box_U3_step3 g φ₃ hφ₃
  have h1 : L ^ 2 ≤ N ^ 2 * ‖I1‖ :=
    le_trans hS1 (mul_le_mul_of_nonneg_left (Complex.re_le_norm I1) (sq_nonneg N))
  have h2 : L ^ 4 ≤ N ^ 7 * ‖I2‖ := by
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (N ^ 2 * ‖I1‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg L) h1 2
      _ = N ^ 4 * ‖I1‖ ^ 2 := by ring
      _ ≤ N ^ 4 * (N ^ 3 * ‖I2‖) :=
            mul_le_mul_of_nonneg_left
              (le_trans hS2 (mul_le_mul_of_nonneg_left (Complex.re_le_norm I2) (pow_nonneg hN0 3)))
              (pow_nonneg hN0 4)
      _ = N ^ 7 * ‖I2‖ := by ring
  calc L ^ 8 = (L ^ 4) ^ 2 := by ring
    _ ≤ (N ^ 7 * ‖I2‖) ^ 2 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 4) h2 2
    _ = N ^ 14 * ‖I2‖ ^ 2 := by ring
    _ ≤ N ^ 14 * (N ^ 6 * (u3Sum g).re) := mul_le_mul_of_nonneg_left hS3 (pow_nonneg hN0 14)
    _ = N ^ 20 * (u3Sum g).re := by ring

end Differences

/-! ## Section 3: Multivariate polynomial decompositions and constructions -/

section PolyHelpers

variable {p : ℕ} [Fact p.Prime]

/-- Split `Fin (n + m) → ZMod p` into `(Fin n → ZMod p) × (Fin m → ZMod p)`. -/
def splitVec (n m : ℕ) : (Fin (n + m) → ZMod p) ≃ (Fin n → ZMod p) × (Fin m → ZMod p) where
  toFun z := (fun i => z (Fin.castAdd m i), fun j => z (Fin.natAdd n j))
  invFun xy := Fin.append xy.1 xy.2
  left_inv z := by
    ext k
    dsimp only
    by_cases hk : (k : ℕ) < n
    · have : k = Fin.castAdd m ⟨k.1, hk⟩ := by ext; rfl
      rw [this, Fin.append_left]
    · have hk' : (k : ℕ) - n < m := by omega
      have : k = Fin.natAdd n ⟨k.1 - n, hk'⟩ := by ext; simp; omega
      rw [this, Fin.append_right]
  right_inv xy := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

lemma fin_sum_add_split {α : Type*} [AddCommMonoid α] (n m : ℕ) (f : Fin (n + m) → α) :
    ∑ k : Fin (n + m), f k = (∑ i : Fin n, f (Fin.castAdd m i)) + ∑ j : Fin m, f (Fin.natAdd n j) :=
  Fin.sum_univ_add f

/-- Degree-≤ 3 polynomial in `(x, y)` splits as `ψ_x(x) + ⟨Q(x), y⟩ + ⟨M(x) y, y⟩ + ψ_y(y)`
    where `Q` has totalDegree ≤ 2 and `M(x)` is linear in `x` and symmetric. -/
lemma decompose_cubic_xy (hp5 : 5 ≤ p) (n m : ℕ)
    (ψ : MvPolynomial (Fin (n + m)) (ZMod p)) (hψ : ψ.totalDegree ≤ 3) :
    ∃ (ψx : (Fin n → ZMod p) → ZMod p)
      (ψy : (Fin m → ZMod p) → ZMod p)
      (Q : Fin m → MvPolynomial (Fin n) (ZMod p))
      (M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin m) (Fin m) (ZMod p)),
      (∀ j, (Q j).totalDegree ≤ 2) ∧
      (∀ x j k, M x j k = M x k j) ∧
      (∀ x y, MvPolynomial.eval (Fin.append x y) ψ =
        ψx x + dot (fun j => MvPolynomial.eval x (Q j)) y +
        dot (Matrix.mulVec (M x) y) y + ψy y) := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  -- Partition support of ψ by x-degree and y-degree
  let dx : (Fin (n + m) →₀ ℕ) → ℕ := fun s => ∑ i : Fin n, s (Fin.castAdd m i)
  let dy : (Fin (n + m) →₀ ℕ) → ℕ := fun s => ∑ j : Fin m, s (Fin.natAdd n j)
  have hdeg_add : ∀ s : Fin (n + m) →₀ ℕ, dx s + dy s = s.sum (fun _ e => e) := by
    intro s
    have h1 : s.sum (fun _ e => e) = ∑ k : Fin (n + m), s k := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [h1, fin_sum_add_split]
  have hdeg_le : ∀ s ∈ ψ.support, dx s + dy s ≤ 3 := by
    intro s hs
    rw [hdeg_add]
    have hlt : ¬ ψ.totalDegree < ∑ k ∈ s.support, s k := by
      intro h
      exact (MvPolynomial.mem_support_iff.mp hs) (MvPolynomial.coeff_eq_zero_of_totalDegree_lt h)
    have hsum : s.sum (fun _ e => e) = ∑ k ∈ s.support, s k := rfl
    rw [hsum]
    omega
  -- Monomial projection onto Fin n
  let projX : (Fin (n + m) →₀ ℕ) → (Fin n →₀ ℕ) := fun s =>
    Finsupp.equivFunOnFinite.symm (fun i => s (Fin.castAdd m i))
  have hprojX_apply : ∀ s i, projX s i = s (Fin.castAdd m i) := fun s i => rfl
  have hprojX_deg : ∀ s, (projX s).sum (fun _ e => e) = dx s := by
    intro s
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  -- Part 1: dy s = 0 -> ψx
  let S0 := ψ.support.filter (fun s => dy s = 0)
  -- Part 2: dy s = 1 -> Q
  let S1 := ψ.support.filter (fun s => dy s = 1)
  -- Part 3: dy s = 2 ∧ dx s = 1 -> M
  let S21 := ψ.support.filter (fun s => dy s = 2 ∧ dx s = 1)
  -- Part 4: (dy s = 2 ∧ dx s = 0) ∨ dy s = 3 -> ψy (all have dx s = 0!)
  let Sy := ψ.support.filter (fun s => (dy s = 2 ∧ dx s = 0) ∨ dy s = 3)
  -- Check disjoint partition of ψ.support
  have hpart : ∀ s ∈ ψ.support,
      (dy s = 0) ∨ (dy s = 1) ∨ (dy s = 2 ∧ dx s = 1) ∨ ((dy s = 2 ∧ dx s = 0) ∨ dy s = 3) := by
    intro s hs
    have h3 := hdeg_le s hs
    omega
  -- Define ψx
  let ψx : (Fin n → ZMod p) → ZMod p := fun x =>
    ∑ s ∈ S0, ψ.coeff s * ∏ i : Fin n, x i ^ s (Fin.castAdd m i)
  -- Define ψy
  let ψy : (Fin m → ZMod p) → ZMod p := fun y =>
    ∑ s ∈ Sy, ψ.coeff s * ∏ j : Fin m, y j ^ s (Fin.natAdd n j)
  -- Define Q j
  let Q : Fin m → MvPolynomial (Fin n) (ZMod p) := fun j =>
    ∑ s ∈ S1.filter (fun s => s (Fin.natAdd n j) = 1),
      MvPolynomial.monomial (projX s) (ψ.coeff s)
  -- Define M using bilinear coefficients extracted from S21
  let c3 : Fin n → Fin m → Fin m → ZMod p := fun i j k =>
    ∑ s ∈ S21.filter (fun s => s (Fin.castAdd m i) = 1 ∧
      ((j = k ∧ s (Fin.natAdd n j) = 2) ∨
       (j ≠ k ∧ s (Fin.natAdd n j) = 1 ∧ s (Fin.natAdd n k) = 1))),
      if j = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s
  let M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin m) (Fin m) (ZMod p) :=
    { toFun := fun x j k => ∑ i : Fin n, x i * c3 i j k
      map_add' := fun x₁ x₂ => by
        ext j k
        change ∑ i : Fin n, (x₁ i + x₂ i) * c3 i j k =
          (∑ i : Fin n, x₁ i * c3 i j k) + ∑ i : Fin n, x₂ i * c3 i j k
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext j k
        change ∑ i : Fin n, (r * x i) * c3 i j k = r * ∑ i : Fin n, x i * c3 i j k
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  refine ⟨ψx, ψy, Q, M, ?_, ?_, ?_⟩
  · -- totalDegree (Q j) ≤ 2
    intro j
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro s hs
    have hs1 : s ∈ S1 := (Finset.mem_filter.mp hs).1
    have hsup : s ∈ ψ.support := (Finset.mem_filter.mp hs1).1
    have hdy1 : dy s = 1 := (Finset.mem_filter.mp hs1).2
    have hdx2 : dx s ≤ 2 := by have := hdeg_le s hsup; omega
    by_cases hc : ψ.coeff s = 0
    · simp [hc]
    · rw [MvPolynomial.totalDegree_monomial _ hc, hprojX_deg]
      exact hdx2
  · -- M x j k = M x k j
    intro x j k
    change ∑ i : Fin n, x i * c3 i j k = ∑ i : Fin n, x i * c3 i k j
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    simp only [c3]
    refine Finset.sum_congr ?_ (fun s _ => ?_)
    · ext s
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hs, hi, hjk⟩ <;> refine ⟨hs, hi, ?_⟩
      · rcases hjk with ⟨rfl, h2⟩ | ⟨hne, h1, h2⟩
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨hne.symm, h2, h1⟩
      · rcases hjk with ⟨rfl, h2⟩ | ⟨hne, h1, h2⟩
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨hne.symm, h2, h1⟩
    · by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
  · -- Evaluation identity
    intro x y
    have heval_mon : ∀ s : Fin (n + m) →₀ ℕ,
        MvPolynomial.eval (Fin.append x y) (MvPolynomial.monomial s (ψ.coeff s)) =
          ψ.coeff s * (∏ i : Fin n, x i ^ s (Fin.castAdd m i)) *
            (∏ j : Fin m, y j ^ s (Fin.natAdd n j)) := by
      intro s
      rw [MvPolynomial.eval_monomial]
      have hprod : s.prod (fun k e => Fin.append x y k ^ e) =
          ∏ k : Fin (n + m), Fin.append x y k ^ s k :=
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
      rw [hprod, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, mul_assoc]
    conv_lhs => rw [MvPolynomial.as_sum ψ]
    rw [map_sum]
    simp_rw [heval_mon]
    -- Split ψ.support into S0, S1, S21, Sy
    have hsplit : ∀ f : (Fin (n + m) →₀ ℕ) → ZMod p,
        ∑ s ∈ ψ.support, f s =
          (∑ s ∈ S0, f s) + (∑ s ∈ S1, f s) + (∑ s ∈ S21, f s) + (∑ s ∈ Sy, f s) := by
      intro f
      have h12 : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun s _ h0 h1 => by omega)
      have h123 : Disjoint (S0 ∪ S1) S21 := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr (fun s _ h0 h2 => by omega),
               Finset.disjoint_filter.mpr (fun s _ h1 h2 => by omega)⟩
      have h1234 : Disjoint ((S0 ∪ S1) ∪ S21) Sy := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
        exact ⟨⟨Finset.disjoint_filter.mpr (fun s _ h0 hy => by omega),
                Finset.disjoint_filter.mpr (fun s _ h1 hy => by omega)⟩,
               Finset.disjoint_filter.mpr (fun s _ h2 hy => by omega)⟩
      have hunion : ((S0 ∪ S1) ∪ S21) ∪ Sy = ψ.support := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, S0, S1, S21, Sy]
        constructor
        · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h
          rcases hpart s h with h0 | h1 | h21 | hy
          · exact Or.inl (Or.inl (Or.inl ⟨h, h0⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨h, h1⟩))
          · exact Or.inl (Or.inr ⟨h, h21⟩)
          · exact Or.inr ⟨h, hy⟩
      rw [← hunion, Finset.sum_union h1234, Finset.sum_union h123, Finset.sum_union h12]
    rw [hsplit]
    -- Match each of the 4 parts
    have hP0 : ∑ s ∈ S0, ψ.coeff s * (∏ i : Fin n, x i ^ s (Fin.castAdd m i)) *
        (∏ j : Fin m, y j ^ s (Fin.natAdd n j)) = ψx x := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hdy0 : ∑ j : Fin m, s (Fin.natAdd n j) = 0 := (Finset.mem_filter.mp hs).2
      have hall0 : ∀ j : Fin m, s (Fin.natAdd n j) = 0 := by
        intro j
        have := Finset.sum_eq_zero_iff.mp hdy0 j (Finset.mem_univ j)
        exact this
      simp [hall0]
    have hPy : ∑ s ∈ Sy, ψ.coeff s * (∏ i : Fin n, x i ^ s (Fin.castAdd m i)) *
        (∏ j : Fin m, y j ^ s (Fin.natAdd n j)) = ψy y := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hsup : s ∈ ψ.support := (Finset.mem_filter.mp hs).1
      have hdx0 : ∑ i : Fin n, s (Fin.castAdd m i) = 0 := by
        have h3 : dx s + dy s ≤ 3 := hdeg_le s hsup
        have hy : (dy s = 2 ∧ dx s = 0) ∨ dy s = 3 := (Finset.mem_filter.mp hs).2
        have : dx s = 0 := by omega
        exact this
      have hall0 : ∀ i : Fin n, s (Fin.castAdd m i) = 0 := fun i =>
        Finset.sum_eq_zero_iff.mp hdx0 i (Finset.mem_univ i)
      simp [hall0]
    have hP1 : ∑ s ∈ S1, ψ.coeff s * (∏ i : Fin n, x i ^ s (Fin.castAdd m i)) *
        (∏ j : Fin m, y j ^ s (Fin.natAdd n j)) =
        dot (fun j => MvPolynomial.eval x (Q j)) y := by
      simp only [dot, Q, map_sum, MvPolynomial.eval_monomial]
      have hsub : ∀ j : Fin m,
          (∑ s ∈ S1.filter (fun s => s (Fin.natAdd n j) = 1),
            ψ.coeff s * (projX s).prod (fun i e => x i ^ e)) * y j =
          ∑ s ∈ S1, if s (Fin.natAdd n j) = 1 then
            ψ.coeff s * (∏ i : Fin n, x i ^ s (Fin.castAdd m i)) * y j else 0 := by
        intro j
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        split_ifs
        · congr 2
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rfl
        · ring
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hdy1 : ∑ j : Fin m, s (Fin.natAdd n j) = 1 := (Finset.mem_filter.mp hs).2
      have hex : ∃ j₀ : Fin m, s (Fin.natAdd n j₀) = 1 ∧ ∀ j ≠ j₀, s (Fin.natAdd n j) = 0 := by
        have hne : ∃ j₀ : Fin m, s (Fin.natAdd n j₀) ≠ 0 := by
          by_contra h
          push Not at h
          have : ∑ j : Fin m, s (Fin.natAdd n j) = 0 := Finset.sum_eq_zero (fun j _ => h j)
          omega
        rcases hne with ⟨j₀, hj₀⟩
        have hle : s (Fin.natAdd n j₀) ≤ ∑ j : Fin m, s (Fin.natAdd n j) :=
          Finset.single_le_sum (f := fun j => s (Fin.natAdd n j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
        have heq1 : s (Fin.natAdd n j₀) = 1 := by omega
        refine ⟨j₀, heq1, fun j hj => ?_⟩
        have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin m => s (Fin.natAdd n k)) (Finset.mem_univ j₀)
        have hrest : ∑ k ∈ Finset.univ.erase j₀, s (Fin.natAdd n k) = 0 := by omega
        exact Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      rcases hex with ⟨j₀, hj₀, hother⟩
      have hprod_y : ∏ j : Fin m, y j ^ s (Fin.natAdd n j) = y j₀ := by
        rw [Finset.prod_eq_single j₀]
        · rw [hj₀, pow_one]
        · intro j _ hne; rw [hother j hne, pow_zero]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      have hsum_j : ∑ j : Fin m, (if s (Fin.natAdd n j) = 1 then
            ψ.coeff s * (∏ i : Fin n, x i ^ s (Fin.castAdd m i)) * y j else 0) =
          ψ.coeff s * (∏ i : Fin n, x i ^ s (Fin.castAdd m i)) * y j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne; simp [hother j hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hprod_y, hsum_j]
    have hP21 : ∑ s ∈ S21, ψ.coeff s * (∏ i : Fin n, x i ^ s (Fin.castAdd m i)) *
        (∏ j : Fin m, y j ^ s (Fin.natAdd n j)) =
        dot (Matrix.mulVec (M x) y) y := by
      -- Expand RHS as sum over s ∈ S21
      have hrhs : dot (Matrix.mulVec (M x) y) y =
          ∑ s ∈ S21, ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m,
            if s (Fin.castAdd m i) = 1 ∧
              ((j = k ∧ s (Fin.natAdd n j) = 2) ∨
               (j ≠ k ∧ s (Fin.natAdd n j) = 1 ∧ s (Fin.natAdd n k) = 1))
            then (if j = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s) * x i * y j * y k
            else 0 := by
        simp only [dot, Matrix.mulVec, dotProduct, M, LinearMap.coe_mk, c3]
        -- Expand dot (M x *ᵥ y) y = ∑ j, ∑ k, ∑ i, x i * c3 i j k * y k * y j
        calc ∑ j : Fin m, (∑ k : Fin m, (∑ i : Fin n, x i *
                ∑ s ∈ S21.filter (fun s => s (Fin.castAdd m i) = 1 ∧
                  ((j = k ∧ s (Fin.natAdd n j) = 2) ∨
                   (j ≠ k ∧ s (Fin.natAdd n j) = 1 ∧ s (Fin.natAdd n k) = 1))),
                  if j = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s) * y k) * y j
            = ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin n, ∑ s ∈ S21,
                if s (Fin.castAdd m i) = 1 ∧
                  ((j = k ∧ s (Fin.natAdd n j) = 2) ∨
                   (j ≠ k ∧ s (Fin.natAdd n j) = 1 ∧ s (Fin.natAdd n k) = 1))
                then (if j = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s) * x i * y j * y k
                else 0 := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
                refine Finset.sum_congr rfl (fun s _ => ?_)
                split_ifs <;> ring
          _ = ∑ j : Fin m, ∑ k : Fin m, ∑ s ∈ S21, ∑ i : Fin n, _ :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          _ = ∑ j : Fin m, ∑ s ∈ S21, ∑ k : Fin m, ∑ i : Fin n, _ :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ s ∈ S21, ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin n, _ := Finset.sum_comm
          _ = ∑ s ∈ S21, ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin m, _ :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          _ = ∑ s ∈ S21, ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m, _ :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hrhs]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hdy2 : ∑ j : Fin m, s (Fin.natAdd n j) = 2 := (Finset.mem_filter.mp hs).2.1
      have hdx1 : ∑ i : Fin n, s (Fin.castAdd m i) = 1 := (Finset.mem_filter.mp hs).2.2
      -- Unique i₀ with s (castAdd m i₀) = 1
      have hexi : ∃ i₀ : Fin n, s (Fin.castAdd m i₀) = 1 ∧ ∀ i ≠ i₀, s (Fin.castAdd m i) = 0 := by
        have hne : ∃ i₀ : Fin n, s (Fin.castAdd m i₀) ≠ 0 := by
          by_contra h; push Not at h
          have : ∑ i : Fin n, s (Fin.castAdd m i) = 0 := Finset.sum_eq_zero (fun i _ => h i)
          omega
        rcases hne with ⟨i₀, hi₀⟩
        have hle := Finset.single_le_sum (f := fun i => s (Fin.castAdd m i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        have heq1 : s (Fin.castAdd m i₀) = 1 := by omega
        refine ⟨i₀, heq1, fun i hi => ?_⟩
        have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin n => s (Fin.castAdd m k)) (Finset.mem_univ i₀)
        have hrest : ∑ k ∈ Finset.univ.erase i₀, s (Fin.castAdd m k) = 0 := by omega
        exact Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      rcases hexi with ⟨i₀, hi₀, hiother⟩
      have hprod_x : ∏ i : Fin n, x i ^ s (Fin.castAdd m i) = x i₀ := by
        rw [Finset.prod_eq_single i₀]
        · rw [hi₀, pow_one]
        · intro i _ hne; rw [hiother i hne, pow_zero]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hprod_x]
      -- Collapse ∑ i on RHS to i₀
      have hsum_i : ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m,
            (if s (Fin.castAdd m i) = 1 ∧
              ((j = k ∧ s (Fin.natAdd n j) = 2) ∨
               (j ≠ k ∧ s (Fin.natAdd n j) = 1 ∧ s (Fin.natAdd n k) = 1))
            then (if j = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s) * x i * y j * y k
            else 0) =
          ∑ j : Fin m, ∑ k : Fin m,
            if ((j = k ∧ s (Fin.natAdd n j) = 2) ∨
                (j ≠ k ∧ s (Fin.natAdd n j) = 1 ∧ s (Fin.natAdd n k) = 1))
            then (if j = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s) * x i₀ * y j * y k
            else 0 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hne
          refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => ?_))
          simp [hiother i hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum_i]
      -- Now split cases on dy = 2: either one j₀ has value 2, or two distinct j₁, j₂ have value 1
      by_cases htwo : ∃ j₀ : Fin m, s (Fin.natAdd n j₀) = 2
      · rcases htwo with ⟨j₀, hj₀⟩
        have hjother : ∀ j ≠ j₀, s (Fin.natAdd n j) = 0 := by
          intro j hj
          have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin m => s (Fin.natAdd n k)) (Finset.mem_univ j₀)
          have hrest : ∑ k ∈ Finset.univ.erase j₀, s (Fin.natAdd n k) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hprod_y : ∏ j : Fin m, y j ^ s (Fin.natAdd n j) = y j₀ * y j₀ := by
          rw [Finset.prod_eq_single j₀]
          · rw [hj₀, sq]
          · intro j _ hne; rw [hjother j hne, pow_zero]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [hprod_y]
        rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single j₀]
          · simp [hj₀]; ring
          · intro k _ hne; simp [hjother k hne, hj₀, hne.symm]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro j _ hne
          refine Finset.sum_eq_zero (fun k _ => ?_)
          simp [hjother j hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · push Not at htwo
        -- Every entry is ≤ 1, so there exist distinct j₁, j₂ with value 1 and all others 0
        have hle1 : ∀ j : Fin m, s (Fin.natAdd n j) ≤ 1 := by
          intro j
          have hle := Finset.single_le_sum (f := fun k => s (Fin.natAdd n k))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hne2 := htwo j
          omega
        have hex1 : ∃ j₁ : Fin m, s (Fin.natAdd n j₁) = 1 := by
          by_contra h; push Not at h
          have hall0 : ∀ j, s (Fin.natAdd n j) = 0 := fun j => by have := hle1 j; have := h j; omega
          have : ∑ j : Fin m, s (Fin.natAdd n j) = 0 := Finset.sum_eq_zero (fun j _ => hall0 j)
          omega
        rcases hex1 with ⟨j₁, hj₁⟩
        have hsum_er : ∑ k ∈ Finset.univ.erase j₁, s (Fin.natAdd n k) = 1 := by
          have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin m => s (Fin.natAdd n k)) (Finset.mem_univ j₁)
          omega
        have hex2 : ∃ j₂ ∈ Finset.univ.erase j₁, s (Fin.natAdd n j₂) = 1 := by
          by_contra h; push Not at h
          have hall0 : ∀ k ∈ Finset.univ.erase j₁, s (Fin.natAdd n k) = 0 := fun k hk => by
            have := hle1 k; have := h k hk; omega
          have : ∑ k ∈ Finset.univ.erase j₁, s (Fin.natAdd n k) = 0 := Finset.sum_eq_zero hall0
          omega
        rcases hex2 with ⟨j₂, hj₂mem, hj₂⟩
        have hne12 : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂mem).1.symm
        have hjother : ∀ j : Fin m, j ≠ j₁ → j ≠ j₂ → s (Fin.natAdd n j) = 0 := by
          intro j h1 h2
          have hadd := Finset.add_sum_erase (Finset.univ.erase j₁)
            (fun k : Fin m => s (Fin.natAdd n k)) hj₂mem
          have hrest : ∑ k ∈ (Finset.univ.erase j₁).erase j₂, s (Fin.natAdd n k) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hrest j
            (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j⟩⟩)
        have hprod_y : ∏ j : Fin m, y j ^ s (Fin.natAdd n j) = y j₁ * y j₂ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁), hj₁, pow_one]
          congr 1
          rw [Finset.prod_eq_single j₂]
          · rw [hj₂, pow_one]
          · intro j hj hne2
            rw [hjother j (Finset.mem_erase.mp hj).1 hne2, pow_zero]
          · intro h; exact absurd hj₂mem h
        rw [hprod_y]
        -- Collapse double sum over (j, k) to {(j₁, j₂), (j₂, j₁)}
        have hsum_jk : ∑ j : Fin m, ∑ k : Fin m,
              (if ((j = k ∧ s (Fin.natAdd n j) = 2) ∨
                   (j ≠ k ∧ s (Fin.natAdd n j) = 1 ∧ s (Fin.natAdd n k) = 1))
               then (if j = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s) * x i₀ * y j * y k
               else 0) =
            (2 : ZMod p)⁻¹ * ψ.coeff s * x i₀ * y j₁ * y j₂ +
            (2 : ZMod p)⁻¹ * ψ.coeff s * x i₀ * y j₂ * y j₁ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
          have hterm1 : ∑ k : Fin m,
              (if ((j₁ = k ∧ s (Fin.natAdd n j₁) = 2) ∨
                   (j₁ ≠ k ∧ s (Fin.natAdd n j₁) = 1 ∧ s (Fin.natAdd n k) = 1))
               then (if j₁ = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s) * x i₀ * y j₁ * y k
               else 0) = (2 : ZMod p)⁻¹ * ψ.coeff s * x i₀ * y j₁ * y j₂ := by
            rw [Finset.sum_eq_single j₂]
            · simp [hne12, hj₁, hj₂]
            · intro k _ hne
              by_cases hk1 : k = j₁
              · subst hk1; simp [hj₁]
              · simp [hjother k hk1 hne, hj₁]
            · intro h; exact absurd (Finset.mem_univ j₂) h
          have hterm2 : ∑ j ∈ Finset.univ.erase j₁, ∑ k : Fin m,
              (if ((j = k ∧ s (Fin.natAdd n j) = 2) ∨
                   (j ≠ k ∧ s (Fin.natAdd n j) = 1 ∧ s (Fin.natAdd n k) = 1))
               then (if j = k then ψ.coeff s else (2 : ZMod p)⁻¹ * ψ.coeff s) * x i₀ * y j * y k
               else 0) = (2 : ZMod p)⁻¹ * ψ.coeff s * x i₀ * y j₂ * y j₁ := by
            rw [Finset.sum_eq_single j₂]
            · rw [Finset.sum_eq_single j₁]
              · simp [hne12.symm, hj₁, hj₂]
              · intro k _ hne
                by_cases hk2 : k = j₂
                · subst hk2; simp [hj₂]
                · simp [hjother k hne hk2, hj₂]
              · intro h; exact absurd (Finset.mem_univ j₁) h
            · intro j hj hne2
              refine Finset.sum_eq_zero (fun k _ => ?_)
              simp [hjother j (Finset.mem_erase.mp hj).1 hne2]
            · intro h; exact absurd hj₂mem h
          rw [hterm1, hterm2]
        rw [hsum_jk]
        have h2mul : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by
          have : ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) * 2 = 2 := by
            calc ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) * 2
                = (2 : ZMod p)⁻¹ * 2 + (2 : ZMod p)⁻¹ * 2 := add_mul _ _ _
              _ = 1 + 1 := by rw [inv_mul_cancel₀ h2ne]
              _ = 2 := by ring
          have h' : ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ - 1) * 2 = 0 := by
            linear_combination this
          exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right h2ne)
        calc ψ.coeff s * x i₀ * (y j₁ * y j₂)
            = ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) * (ψ.coeff s * x i₀ * y j₁ * y j₂) := by
                rw [h2mul, one_mul]; ring
          _ = (2 : ZMod p)⁻¹ * ψ.coeff s * x i₀ * y j₁ * y j₂ +
              (2 : ZMod p)⁻¹ * ψ.coeff s * x i₀ * y j₂ * y j₁ := by ring
    rw [hP0, hP1, hP21, hPy]

/-- Degree-≤ 2 polynomial in `(h₁, h₂) ∈ G × G` splits as `R₁(h₁) + R₂(h₂) + B(h₁, h₂)`
    where `B` is bilinear. -/
lemma decompose_quad_hh (n : ℕ) (Q : Fin n → MvPolynomial (Fin (n + n)) (ZMod p))
    (hQ : ∀ r, (Q r).totalDegree ≤ 2) :
    ∃ (R₁ R₂ : (Fin n → ZMod p) → (Fin n → ZMod p))
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)),
      ∀ h₁ h₂ : Fin n → ZMod p,
        (fun r => MvPolynomial.eval (Fin.append h₁ h₂) (Q r)) = R₁ h₁ + R₂ h₂ + B h₁ h₂ := by
  let dL : (Fin (n + n) →₀ ℕ) → ℕ := fun s => ∑ i : Fin n, s (Fin.castAdd n i)
  let dR : (Fin (n + n) →₀ ℕ) → ℕ := fun s => ∑ j : Fin n, s (Fin.natAdd n j)
  have hdeg : ∀ r, ∀ s ∈ (Q r).support, dL s + dR s ≤ 2 := by
    intro r s hs
    have h1 : dL s + dR s = ∑ k ∈ s.support, s k := by
      have hsum : s.sum (fun _ e => e) = ∑ k : Fin (n + n), s k :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      rw [fin_sum_add_split] at hsum
      exact hsum.symm
    have hlt : ¬ (Q r).totalDegree < ∑ k ∈ s.support, s k := by
      intro h
      exact (MvPolynomial.mem_support_iff.mp hs) (MvPolynomial.coeff_eq_zero_of_totalDegree_lt h)
    have hr := hQ r
    omega
  let R₁ : (Fin n → ZMod p) → (Fin n → ZMod p) := fun h₁ r =>
    ∑ s ∈ (Q r).support.filter (fun s => dR s = 0),
      (Q r).coeff s * ∏ i : Fin n, h₁ i ^ s (Fin.castAdd n i)
  let R₂ : (Fin n → ZMod p) → (Fin n → ZMod p) := fun h₂ r =>
    ∑ s ∈ (Q r).support.filter (fun s => dL s = 0 ∧ dR s ≠ 0),
      (Q r).coeff s * ∏ j : Fin n, h₂ j ^ s (Fin.natAdd n j)
  let cB : Fin n → Fin n → Fin n → ZMod p := fun r i j =>
    ∑ s ∈ (Q r).support.filter (fun s => dL s = 1 ∧ dR s = 1 ∧
      s (Fin.castAdd n i) = 1 ∧ s (Fin.natAdd n j) = 1),
      (Q r).coeff s
  let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun h₁ =>
        { toFun := fun h₂ r => ∑ i : Fin n, ∑ j : Fin n, cB r i j * h₁ i * h₂ j
          map_add' := fun u v => by
            ext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            ext r
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring)) }
      map_add' := fun u v => by
        apply LinearMap.ext; intro h₂; ext r
        change ∑ i : Fin n, ∑ j : Fin n, cB r i j * (u i + v i) * h₂ j =
          (∑ i : Fin n, ∑ j : Fin n, cB r i j * u i * h₂ j) +
          ∑ i : Fin n, ∑ j : Fin n, cB r i j * v i * h₂ j
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        apply LinearMap.ext; intro h₂; ext r
        change ∑ i : Fin n, ∑ j : Fin n, cB r i j * (c * u i) * h₂ j =
          c * ∑ i : Fin n, ∑ j : Fin n, cB r i j * u i * h₂ j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring) }
  refine ⟨R₁, R₂, B, fun h₁ h₂ => ?_⟩
  ext r
  change MvPolynomial.eval (Fin.append h₁ h₂) (Q r) =
    R₁ h₁ r + R₂ h₂ r + ∑ i : Fin n, ∑ j : Fin n, cB r i j * h₁ i * h₂ j
  conv_lhs => rw [MvPolynomial.as_sum (Q r)]
  rw [map_sum]
  have hev : ∀ s : Fin (n + n) →₀ ℕ,
      MvPolynomial.eval (Fin.append h₁ h₂) (MvPolynomial.monomial s ((Q r).coeff s)) =
        (Q r).coeff s * (∏ i : Fin n, h₁ i ^ s (Fin.castAdd n i)) *
          (∏ j : Fin n, h₂ j ^ s (Fin.natAdd n j)) := by
    intro s
    rw [MvPolynomial.eval_monomial]
    have hprod : s.prod (fun k e => Fin.append h₁ h₂ k ^ e) =
        ∏ k : Fin (n + n), Fin.append h₁ h₂ k ^ s k :=
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    rw [hprod, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]
  simp_rw [hev]
  set A1 := (Q r).support.filter (fun s => dR s = 0)
  set A2 := (Q r).support.filter (fun s => dL s = 0 ∧ dR s ≠ 0)
  set A3 := (Q r).support.filter (fun s => dL s = 1 ∧ dR s = 1)
  have hd12 : Disjoint A1 A2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2 h1)
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega),
           Finset.disjoint_filter.mpr (fun _ _ h2 h3 => by omega)⟩
  have hunion : (A1 ∪ A2) ∪ A3 = (Q r).support := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, A1, A2, A3]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      have h2 := hdeg r s h
      by_cases hr0 : dR s = 0
      · exact Or.inl (Or.inl ⟨h, hr0⟩)
      · by_cases hl0 : dL s = 0
        · exact Or.inl (Or.inr ⟨h, hl0, hr0⟩)
        · exact Or.inr ⟨h, by omega, by omega⟩
  rw [← hunion, Finset.sum_union hd123, Finset.sum_union hd12]
  have h1 : ∑ s ∈ A1, (Q r).coeff s * (∏ i : Fin n, h₁ i ^ s (Fin.castAdd n i)) *
      (∏ j : Fin n, h₂ j ^ s (Fin.natAdd n j)) = R₁ h₁ r := by
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have h0 : ∀ j : Fin n, s (Fin.natAdd n j) = 0 := fun j =>
      Finset.sum_eq_zero_iff.mp (Finset.mem_filter.mp hs).2 j (Finset.mem_univ j)
    simp only [h0, pow_zero, Finset.prod_const_one, mul_one]
  have h2 : ∑ s ∈ A2, (Q r).coeff s * (∏ i : Fin n, h₁ i ^ s (Fin.castAdd n i)) *
      (∏ j : Fin n, h₂ j ^ s (Fin.natAdd n j)) = R₂ h₂ r := by
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have h0 : ∀ i : Fin n, s (Fin.castAdd n i) = 0 := fun i =>
      Finset.sum_eq_zero_iff.mp (Finset.mem_filter.mp hs).2.1 i (Finset.mem_univ i)
    simp only [h0, pow_zero, Finset.prod_const_one, mul_one]
  have h3 : ∑ s ∈ A3, (Q r).coeff s * (∏ i : Fin n, h₁ i ^ s (Fin.castAdd n i)) *
      (∏ j : Fin n, h₂ j ^ s (Fin.natAdd n j)) =
      ∑ i : Fin n, ∑ j : Fin n, cB r i j * h₁ i * h₂ j := by
    have hrhs : ∑ i : Fin n, ∑ j : Fin n, cB r i j * h₁ i * h₂ j =
        ∑ s ∈ A3, ∑ i : Fin n, ∑ j : Fin n,
          if s (Fin.castAdd n i) = 1 ∧ s (Fin.natAdd n j) = 1
          then (Q r).coeff s * h₁ i * h₂ j else 0 := by
      have hrew : ∀ i j : Fin n, cB r i j * h₁ i * h₂ j =
          ∑ s ∈ A3, if s (Fin.castAdd n i) = 1 ∧ s (Fin.natAdd n j) = 1
            then (Q r).coeff s * h₁ i * h₂ j else 0 := by
        intro i j
        simp only [cB]
        rw [Finset.sum_mul, Finset.sum_mul]
        have hf : (Q r).support.filter (fun s => dL s = 1 ∧ dR s = 1 ∧
            s (Fin.castAdd n i) = 1 ∧ s (Fin.natAdd n j) = 1) =
            A3.filter (fun s => s (Fin.castAdd n i) = 1 ∧ s (Fin.natAdd n j) = 1) := by
          ext s; simp only [Finset.mem_filter, A3]; tauto
        rw [hf, Finset.sum_filter]
      simp_rw [hrew]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ s ∈ A3, _
          = ∑ i : Fin n, ∑ s ∈ A3, ∑ j : Fin n, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ s ∈ A3, ∑ i : Fin n, ∑ j : Fin n, _ := Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hL1 : ∑ i : Fin n, s (Fin.castAdd n i) = 1 := (Finset.mem_filter.mp hs).2.1
    have hR1 : ∑ j : Fin n, s (Fin.natAdd n j) = 1 := (Finset.mem_filter.mp hs).2.2
    have huniq : ∀ (g : Fin n → ℕ), ∑ i : Fin n, g i = 1 →
        ∃ i₀ : Fin n, g i₀ = 1 ∧ ∀ i ≠ i₀, g i = 0 := by
      intro g hg
      have hne : ∃ i₀, g i₀ ≠ 0 := by
        by_contra h; push Not at h
        have : ∑ i : Fin n, g i = 0 := Finset.sum_eq_zero (fun i _ => h i)
        omega
      rcases hne with ⟨i₀, hi₀⟩
      have hle := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      have heq1 : g i₀ = 1 := by omega
      refine ⟨i₀, heq1, fun i hi => ?_⟩
      have hadd := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)
      have hrest : ∑ k ∈ Finset.univ.erase i₀, g k = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    rcases huniq (fun i => s (Fin.castAdd n i)) hL1 with ⟨i₀, hi₀, hiother⟩
    rcases huniq (fun j => s (Fin.natAdd n j)) hR1 with ⟨j₀, hj₀, hjother⟩
    have hpx : ∏ i : Fin n, h₁ i ^ s (Fin.castAdd n i) = h₁ i₀ := by
      rw [Finset.prod_eq_single i₀]
      · rw [hi₀, pow_one]
      · intro i _ hne; rw [hiother i hne, pow_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hpy : ∏ j : Fin n, h₂ j ^ s (Fin.natAdd n j) = h₂ j₀ := by
      rw [Finset.prod_eq_single j₀]
      · rw [hj₀, pow_one]
      · intro j _ hne; rw [hjother j hne, pow_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hpx, hpy]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp only [hi₀, hj₀, and_self, ite_true]
      · intro j _ hne
        simp only [hjother j hne, Nat.zero_ne_one, and_false, ite_false]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro i _ hne
      refine Finset.sum_eq_zero (fun j _ => ?_)
      simp only [hiother i hne, Nat.zero_ne_one, false_and, ite_false]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [h1, h2, h3]

/-- Construct a degree-≤ 3 polynomial `P` evaluating to `c * T(x, x, x)` for any trilinear form `T`. -/
lemma trilinear_to_cubic_poly (n : ℕ)
    (T : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (c : ZMod p) :
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 ∧
      ∀ x : Fin n → ZMod p, MvPolynomial.eval x P = c * T x x x := by
  let P : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      MvPolynomial.C (c * T (Pi.single k 1) (Pi.single j 1) (Pi.single i 1)) *
        MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k
  refine ⟨P, ?_, ?_⟩
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k _ => ?_)
    have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (c * T (Pi.single k 1) (Pi.single j 1) (Pi.single i 1)) *
        MvPolynomial.X i * MvPolynomial.X j) (MvPolynomial.X k)
    have h2 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (c * T (Pi.single k 1) (Pi.single j 1) (Pi.single i 1)) *
        MvPolynomial.X i) (MvPolynomial.X j)
    have h3 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (c * T (Pi.single k 1) (Pi.single j 1) (Pi.single i 1))) (MvPolynomial.X i)
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at h3
    rw [MvPolynomial.totalDegree_X] at h2 h1
    omega
  · intro x
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod p) := by
      ext m; simp [Pi.single_apply]
    conv_rhs =>
      rw [hx]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)

end PolyHelpers

end Conjectures.BenGreen.U4AgreementAux
