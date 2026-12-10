import Mathlib
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak

-- Global Walsh L^infty and Gowers U^2 exponent-2 bounds over finite fields of characteristic two.
-- Derived from the verified Conjectures.Goldbach.F2tExp2QuadAnfSarnak (which adapts
-- CappuChira's fq-char2-full-chowla-collapse Part30a, MIT License) via finite Walsh-Fourier
-- orthogonality and Parseval lifting on (Fin n -> K).

namespace GoldbachF2tExp2WalshU2

open scoped BigOperators Classical

private lemma char2_add_self {K : Type} [Field K] [CharP K 2] (a : K) : a + a = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc a + a = (2 : K) * a := by ring
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

private lemma vec_add_self {K : Type} [Field K] [CharP K 2] {n : ℕ} (v : Fin n → K) :
    v + v = 0 := by
  ext i
  exact char2_add_self (v i)

private lemma vec_add_eq_zero_iff {K : Type} [Field K] [CharP K 2] {n : ℕ} (u v : Fin n → K) :
    u + v = 0 ↔ v = u := by
  constructor
  · intro h
    have h1 : v = (u + v) + u := by
      rw [add_comm u v, add_assoc, vec_add_self, add_zero]
    rw [h, zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact vec_add_self u

private lemma vec_add_add_cancel {K : Type} [Field K] [CharP K 2] {n : ℕ} (x y : Fin n → K) :
    x + (x + y) = y := by
  rw [← add_assoc, vec_add_self, zero_add]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma hom_add_self {K : Type} [Field K] {n : ℕ}
    (γ : (Fin n → K) →+ ZMod 2) : γ + γ = 0 :=
  DFunLike.ext _ _ (fun v => zmod2_add_self (γ v))

private lemma hom_anf_deg_le_two {K : Type} [Field K] {n : ℕ}
    (γ : (Fin n → K) →+ ZMod 2)
    (ds : Fin 3 → (Fin n → K)) (x : Fin n → K) :
    (∑ ε : Fin 3 → Bool, γ (x + ∑ j : Fin 3, if ε j then ds j else 0)) = 0 := by
  have hrew : ∀ ε : Fin 3 → Bool,
      γ (x + ∑ j : Fin 3, if ε j then ds j else 0) =
        γ x + ∑ j : Fin 3, if ε j then γ (ds j) else 0 := by
    intro ε
    rw [map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hε : ε j <;> simp [hε]
  simp_rw [hrew, Finset.sum_add_distrib]
  have h1 : (∑ _ε : Fin 3 → Bool, γ x) = 0 := by
    generalize γ x = a
    fin_cases a <;> decide
  have h2 : (∑ ε : Fin 3 → Bool, ∑ j : Fin 3, if ε j then γ (ds j) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    generalize γ (ds j) = a
    fin_cases j <;> fin_cases a <;> decide
  rw [h1, h2, add_zero]

private def sign2 (a : ZMod 2) : ℝ :=
  if a = 0 then (1 : ℝ) else (-1 : ℝ)

private lemma sign2_zero : sign2 0 = 1 := by simp [sign2]

private lemma sign2_one : sign2 1 = -1 := by simp [sign2]

private lemma sign2_add (a b : ZMod 2) : sign2 (a + b) = sign2 a * sign2 b := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_add, sign2_zero, one_mul]
  · have ha1 : a = 1 := zmod2_eq_one_of_ne_zero ha
    subst ha1
    by_cases hb : b = 0
    · subst hb
      rw [add_zero, sign2_zero, mul_one]
    · have hb1 : b = 1 := zmod2_eq_one_of_ne_zero hb
      subst hb1
      rw [zmod2_add_self, sign2_zero, sign2_one]
      norm_num

private lemma exists_separating_hom {K : Type} [Field K] [CharP K 2] {n : ℕ}
    {v : Fin n → K} (hv : v ≠ 0) :
    ∃ γ : (Fin n → K) →+ ZMod 2, γ v = 1 := by
  have hi : ∃ i : Fin n, v i ≠ 0 := by
    by_contra! hall
    exact hv (funext hall)
  obtain ⟨i, hvi⟩ := hi
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let b := Module.Basis.ofVectorSpace (ZMod 2) K
  have ht : ∃ t, b.repr (v i) t ≠ 0 := by
    by_contra! hall
    apply hvi
    apply b.repr.injective
    ext t
    simpa using hall t
  obtain ⟨t, hvt⟩ := ht
  let φ : K →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply t).comp b.repr.toLinearMap
  let γ : (Fin n → K) →+ ZMod 2 :=
    { toFun := fun w => φ (w i)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨γ, zmod2_eq_one_of_ne_zero ?_⟩
  simpa [γ, φ] using hvt

private lemma sum_hom_sign2 {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    [Fintype ((Fin n → K) →+ ZMod 2)] (v : Fin n → K) :
    (∑ γ : ((Fin n → K) →+ ZMod 2), sign2 (γ v)) =
      if v = 0 then (Fintype.card ((Fin n → K) →+ ZMod 2) : ℝ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [sign2_zero]
  · simp only [hv, ↓reduceIte]
    obtain ⟨γ₀, hγ₀⟩ := exists_separating_hom hv
    let e : ((Fin n → K) →+ ZMod 2) ≃ ((Fin n → K) →+ ZMod 2) :=
      { toFun := fun γ => γ + γ₀
        invFun := fun γ => γ + γ₀
        left_inv := fun γ => by dsimp only; rw [add_assoc, hom_add_self, add_zero]
        right_inv := fun γ => by dsimp only; rw [add_assoc, hom_add_self, add_zero] }
    have hshift :
        (∑ γ : ((Fin n → K) →+ ZMod 2), sign2 (γ v)) =
          -(∑ γ : ((Fin n → K) →+ ZMod 2), sign2 (γ v)) := by
      calc ∑ γ : ((Fin n → K) →+ ZMod 2), sign2 (γ v)
          = ∑ γ : ((Fin n → K) →+ ZMod 2), sign2 ((e γ) v) :=
            (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        _ = ∑ γ : ((Fin n → K) →+ ZMod 2), (sign2 (γ v) * (-1 : ℝ)) := by
            refine Finset.sum_congr rfl (fun γ _ => ?_)
            change sign2 (γ v + γ₀ v) = sign2 (γ v) * (-1 : ℝ)
            rw [sign2_add, hγ₀, sign2_one]
        _ = -(∑ γ : ((Fin n → K) →+ ZMod 2), sign2 (γ v)) := by
            rw [← Finset.sum_mul]
            ring
    linarith

private lemma sum_vec_sign2 {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (γ : (Fin n → K) →+ ZMod 2) :
    (∑ v : Fin n → K, sign2 (γ v)) =
      if γ = 0 then (Fintype.card K : ℝ) ^ n else 0 := by
  by_cases hγ : γ = 0
  · subst hγ
    simp [sign2_zero, Fintype.card_fin]
  · simp only [hγ, ↓reduceIte]
    have hv₀ : ∃ v₀ : Fin n → K, γ v₀ ≠ 0 := by
      by_contra! hall
      exact hγ (DFunLike.ext _ _ hall)
    obtain ⟨v₀, hv₀⟩ := hv₀
    have hv1 : γ v₀ = 1 := zmod2_eq_one_of_ne_zero hv₀
    let e : (Fin n → K) ≃ (Fin n → K) :=
      { toFun := fun v => v + v₀
        invFun := fun v => v + v₀
        left_inv := fun v => by dsimp only; rw [add_assoc, vec_add_self, add_zero]
        right_inv := fun v => by dsimp only; rw [add_assoc, vec_add_self, add_zero] }
    have hshift :
        (∑ v : Fin n → K, sign2 (γ v)) = -(∑ v : Fin n → K, sign2 (γ v)) := by
      calc ∑ v : Fin n → K, sign2 (γ v)
          = ∑ v : Fin n → K, sign2 (γ (e v)) :=
            (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        _ = ∑ v : Fin n → K, (sign2 (γ v) * (-1 : ℝ)) := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            change sign2 (γ (v + v₀)) = sign2 (γ v) * (-1 : ℝ)
            rw [map_add, sign2_add, hv1, sign2_one]
        _ = -(∑ v : Fin n → K, sign2 (γ v)) := by
            rw [← Finset.sum_mul]
            ring
    linarith

private lemma card_hom_eq_pow {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    [Fintype ((Fin n → K) →+ ZMod 2)] :
    (Fintype.card ((Fin n → K) →+ ZMod 2) : ℝ) = (Fintype.card K : ℝ) ^ n := by
  have h1 :
      (∑ v : Fin n → K, ∑ γ : ((Fin n → K) →+ ZMod 2), sign2 (γ v)) =
        (Fintype.card ((Fin n → K) →+ ZMod 2) : ℝ) := by
    simp_rw [sum_hom_sign2]
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin n → K)]
    simp
  have h2 :
      (∑ γ : ((Fin n → K) →+ ZMod 2), ∑ v : Fin n → K, sign2 (γ v)) =
        (Fintype.card K : ℝ) ^ n := by
    simp_rw [sum_vec_sign2]
    rw [Finset.sum_ite_eq' Finset.univ (0 : (Fin n → K) →+ ZMod 2)]
    simp
  rw [← h1, ← h2]
  exact Finset.sum_comm

private lemma parseval_sq {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    [Fintype ((Fin n → K) →+ ZMod 2)] (f : (Fin n → K) → ℝ) :
    (∑ γ : ((Fin n → K) →+ ZMod 2), (∑ x : Fin n → K, f x * sign2 (γ x)) ^ 2) =
      (Fintype.card K : ℝ) ^ n * ∑ x : Fin n → K, (f x) ^ 2 := by
  have hexp : ∀ γ : ((Fin n → K) →+ ZMod 2),
      (∑ x : Fin n → K, f x * sign2 (γ x)) ^ 2 =
        ∑ x : Fin n → K, ∑ y : Fin n → K, f x * f y * sign2 (γ (x + y)) := by
    intro γ
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [map_add, sign2_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ x : Fin n → K,
      (∑ γ : ((Fin n → K) →+ ZMod 2), ∑ y : Fin n → K, f x * f y * sign2 (γ (x + y))) =
        ∑ y : Fin n → K, f x * f y * (∑ γ : ((Fin n → K) →+ ZMod 2), sign2 (γ (x + y))) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum]
  simp_rw [hswap, sum_hom_sign2, vec_add_eq_zero_iff, card_hom_eq_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single x]
  · simp [sq, mul_comm]
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

private lemma parseval_gowers_u2 {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    [Fintype ((Fin n → K) →+ ZMod 2)] (f : (Fin n → K) → ℝ) :
    (∑ γ : ((Fin n → K) →+ ZMod 2), (∑ x : Fin n → K, f x * sign2 (γ x)) ^ 4) =
      (Fintype.card K : ℝ) ^ n *
        ∑ x : Fin n → K, ∑ a : Fin n → K, ∑ b : Fin n → K,
          f x * f (x + a) * f (x + b) * f (x + a + b) := by
  have hexp : ∀ γ : ((Fin n → K) →+ ZMod 2),
      (∑ x : Fin n → K, f x * sign2 (γ x)) ^ 4 =
        ∑ x : Fin n → K, ∑ y : Fin n → K, ∑ z : Fin n → K, ∑ w : Fin n → K,
          f x * f y * f z * f w * sign2 (γ (x + y + z + w)) := by
    intro γ
    have h4 : (∑ x : Fin n → K, f x * sign2 (γ x)) ^ 4 =
        (∑ x : Fin n → K, f x * sign2 (γ x)) *
        ((∑ y : Fin n → K, f y * sign2 (γ y)) *
        ((∑ z : Fin n → K, f z * sign2 (γ z)) *
        (∑ w : Fin n → K, f w * sign2 (γ w)))) := by ring
    rw [h4]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [map_add, map_add, map_add, sign2_add, sign2_add, sign2_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin n → K,
      (∑ γ : ((Fin n → K) →+ ZMod 2), ∑ y : Fin n → K, ∑ z : Fin n → K, ∑ w : Fin n → K,
        f x * f y * f z * f w * sign2 (γ (x + y + z + w))) =
      ∑ y : Fin n → K, ∑ z : Fin n → K, ∑ w : Fin n → K,
        f x * f y * f z * f w * (∑ γ : ((Fin n → K) →+ ZMod 2), sign2 (γ (x + y + z + w))) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← Finset.mul_sum]
  simp_rw [h1, sum_hom_sign2, vec_add_eq_zero_iff, card_hom_eq_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hcol : ∀ y z : Fin n → K,
      (∑ w : Fin n → K,
        f x * f y * f z * f w * (if w = x + y + z then (Fintype.card K : ℝ) ^ n else 0)) =
      (Fintype.card K : ℝ) ^ n * (f x * f y * f z * f (x + y + z)) := by
    intro y z
    rw [Finset.sum_eq_single (x + y + z)]
    · simp [mul_comm]
    · intro w _ hw
      simp [hw]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  simp_rw [hcol, ← Finset.mul_sum]
  congr 1
  let ex : (Fin n → K) ≃ (Fin n → K) :=
    { toFun := fun a => x + a
      invFun := fun a => x + a
      left_inv := fun a => vec_add_add_cancel x a
      right_inv := fun a => vec_add_add_cancel x a }
  rw [← Fintype.sum_equiv ex _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Fintype.sum_equiv ex _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hxyz : x + (x + a) + (x + b) = x + a + b := by
    rw [vec_add_add_cancel]
    abel
  change f x * f (x + a) * f (x + b) * f (x + (x + a) + (x + b)) =
    f x * f (x + a) * f (x + b) * f (x + a + b)
  rw [hxyz]

private lemma gowers_u2_of_walsh_linfty {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (f : (Fin n → K) → ℝ) (hf : ∀ x, |f x| ≤ 1) {B : ℝ}
    (hW : ∀ γ : ((Fin n → K) →+ ZMod 2),
      (1 / (Fintype.card K : ℝ) ^ n) * |∑ x : Fin n → K, f x * sign2 (γ x)| ≤ B) :
    (1 / (Fintype.card K : ℝ) ^ (3 * n)) *
      ∑ x : Fin n → K, ∑ a : Fin n → K, ∑ b : Fin n → K,
        f x * f (x + a) * f (x + b) * f (x + a + b) ≤ B ^ 2 := by
  have : Finite ((Fin n → K) →+ ZMod 2) :=
    Finite.of_injective (fun γ : (Fin n → K) →+ ZMod 2 => (γ : (Fin n → K) → ZMod 2))
      (fun _ _ h => DFunLike.coe_injective h)
  let _ : Fintype ((Fin n → K) →+ ZMod 2) := Fintype.ofFinite _
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set Q : ℝ := (Fintype.card K : ℝ) ^ n
  have hQpos : 0 < Q := pow_pos hqpos n
  have hQ3 : (Fintype.card K : ℝ) ^ (3 * n) = Q ^ 3 := by
    dsimp only [Q]
    rw [mul_comm 3 n, pow_mul]
  let S : ((Fin n → K) →+ ZMod 2) → ℝ := fun γ => ∑ x : Fin n → K, f x * sign2 (γ x)
  have hSsq : ∀ γ, (S γ) ^ 2 ≤ (Q * B) ^ 2 := by
    intro γ
    have h1 := hW γ
    have h2 : |S γ| ≤ Q * B := by
      dsimp only [S, Q] at *
      rwa [one_div_mul_eq_div, div_le_iff₀ hQpos, mul_comm B Q] at h1
    have h3 : |S γ| ^ 2 ≤ (Q * B) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h2 2
    simpa only [sq_abs] using h3
  have hsum4 : (∑ γ : ((Fin n → K) →+ ZMod 2), (S γ) ^ 4) ≤
      (Q * B) ^ 2 * ∑ γ : ((Fin n → K) →+ ZMod 2), (S γ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun γ _ => ?_)
    calc (S γ) ^ 4 = (S γ) ^ 2 * (S γ) ^ 2 := by ring
      _ ≤ (Q * B) ^ 2 * (S γ) ^ 2 := mul_le_mul_of_nonneg_right (hSsq γ) (sq_nonneg _)
  have hsum2 : (∑ γ : ((Fin n → K) →+ ZMod 2), (S γ) ^ 2) ≤ Q ^ 2 := by
    rw [parseval_sq f]
    have hf2 : ∑ x : Fin n → K, (f x) ^ 2 ≤ Q := by
      calc ∑ x : Fin n → K, (f x) ^ 2
          ≤ ∑ _x : Fin n → K, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
              have h1 := pow_le_pow_left₀ (abs_nonneg (f x)) (hf x) 2
              simpa only [sq_abs, one_pow] using h1)
        _ = Q := by simp [Q, Fintype.card_fin]
    calc Q * ∑ x : Fin n → K, (f x) ^ 2 ≤ Q * Q := mul_le_mul_of_nonneg_left hf2 hQpos.le
      _ = Q ^ 2 := by ring
  have hu2_eq :
      (∑ γ : ((Fin n → K) →+ ZMod 2), (S γ) ^ 4) =
        Q * ∑ x : Fin n → K, ∑ a : Fin n → K, ∑ b : Fin n → K,
          f x * f (x + a) * f (x + b) * f (x + a + b) :=
    parseval_gowers_u2 f
  have hcomb :
      Q * ∑ x : Fin n → K, ∑ a : Fin n → K, ∑ b : Fin n → K,
        f x * f (x + a) * f (x + b) * f (x + a + b) ≤ Q ^ 4 * B ^ 2 := by
    calc Q * ∑ x : Fin n → K, ∑ a : Fin n → K, ∑ b : Fin n → K,
          f x * f (x + a) * f (x + b) * f (x + a + b)
        = ∑ γ : ((Fin n → K) →+ ZMod 2), (S γ) ^ 4 := hu2_eq.symm
      _ ≤ (Q * B) ^ 2 * ∑ γ : ((Fin n → K) →+ ZMod 2), (S γ) ^ 2 := hsum4
      _ ≤ (Q * B) ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
      _ = Q ^ 4 * B ^ 2 := by ring
  rw [hQ3, one_div_mul_eq_div, div_le_iff₀ (pow_pos hQpos 3)]
  have hQ4 : Q ^ 4 * B ^ 2 = Q * (B ^ 2 * Q ^ 3) := by ring
  rw [hQ4] at hcomb
  exact le_of_mul_le_mul_left hcomb hQpos

end GoldbachF2tExp2WalshU2

theorem Conjectures.Goldbach.F2tExp2WalshLinftyGowersU2 : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let q : ℕ := Fintype.card K; let evenFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin m → K, ∏ i : Fin L, muK ((monicPoly m c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let oddFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin (m + 1) → K, ∏ i : Fin L, muK ((degLTPoly (m + 1) c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let evenFullSpaceFibreL1K : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|evenFibreSumK m (degLTPoly m c)| : ℝ) / (q : ℝ) ^ m; let oddFullSpaceFibreL1K : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|oddFibreSumK m (monicPoly m c)| : ℝ) / (q : ℝ) ^ (m + 1); let fullSpaceFibreL1K : ℕ → ℝ := fun n => @ite ℝ (Even n) (Classical.propDecidable _) (evenFullSpaceFibreL1K (n / 2)) (oddFullSpaceFibreL1K (n / 2)); let fullSpaceCorrK : ℕ → ℝ := fun n => (1 / (q : ℝ) ^ n) * ((∑ c : Fin n → K, ∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ); let monicIrredFinsetK : ℕ → Finset (Polynomial K) := fun m => @Finset.filter (Polynomial K) Irreducible (Classical.decPred _) (@Finset.image (Fin m → K) (Polynomial K) (Classical.decEq _) (monicPoly m) Finset.univ); let Iq : ℕ → ℕ := fun m => (monicIrredFinsetK m).card; (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (n : ℕ) (γ : (Fin n → K) →+ ZMod 2), 2 ≤ n → (1 / (q : ℝ) ^ n) * |∑ c : Fin n → K, (∏ i : Fin L, (muK (monicPoly n c + h i) : ℝ)) * (if γ c = 0 then (1 : ℝ) else (-1 : ℝ))| ≤ C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ∧ (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 2 ≤ n → let f : (Fin n → K) → ℝ := fun c => ∏ i : Fin L, (muK (monicPoly n c + h i) : ℝ); (1 / (q : ℝ) ^ (3 * n)) * ∑ x : Fin n → K, ∑ a : Fin n → K, ∑ b : Fin n → K, f x * f (x + a) * f (x + b) * f (x + a + b) ≤ C₂ * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4)) := by
  intro K _ _ _ L hL h hh
  classical
  obtain ⟨C₁, hC₁, hquad⟩ := Conjectures.Goldbach.F2tExp2QuadAnfSarnak K L hL h hh
  have hwalsh :
      ∀ (n : ℕ) (γ : (Fin n → K) →+ ZMod 2), 2 ≤ n →
        (1 / (Fintype.card K : ℝ) ^ n) *
          |∑ c : Fin n → K,
            (∏ i : Fin L,
              ((@ite ℤ (Squarefree (Polynomial.X ^ n +
                  (∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) + h i))
                (Classical.propDecidable _)
                ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _
                  (Polynomial.X ^ n +
                    (∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) + h i)).card) 0 : ℤ) : ℝ)) *
              (if γ c = 0 then (1 : ℝ) else (-1 : ℝ))| ≤
          C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
    intro n γ hn
    have hq := hquad n (fun c => γ c) hn (GoldbachF2tExp2WalshU2.hom_anf_deg_le_two γ)
    convert hq using 3
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Int.cast_prod]
  refine ⟨⟨C₁, hC₁, hwalsh⟩, ⟨C₁ ^ 2, pow_pos hC₁ 2, fun n hn => ?_⟩⟩
  dsimp only
  set f : (Fin n → K) → ℝ := fun c =>
    ∏ i : Fin L,
      ((@ite ℤ (Squarefree (Polynomial.X ^ n +
          (∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) + h i))
        (Classical.propDecidable _)
        ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _
          (Polynomial.X ^ n +
            (∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) + h i)).card) 0 : ℤ) : ℝ)
  have hf : ∀ x : Fin n → K, |f x| ≤ 1 := by
    intro x
    dsimp only [f]
    have hgen : ∀ s : Finset (Fin L),
        |∏ i ∈ s,
          ((@ite ℤ (Squarefree (Polynomial.X ^ n +
              (∑ j : Fin n, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)) + h i))
            (Classical.propDecidable _)
            ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _
              (Polynomial.X ^ n +
                (∑ j : Fin n, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)) + h i)).card) 0 : ℤ) : ℝ)| ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, abs_mul]
        have h1 :
            |((@ite ℤ (Squarefree (Polynomial.X ^ n +
                (∑ j : Fin n, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)) + h a))
              (Classical.propDecidable _)
              ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _
                (Polynomial.X ^ n +
                  (∑ j : Fin n, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)) + h a)).card) 0 : ℤ) : ℝ)| ≤ 1 := by
          split_ifs <;> simp [abs_pow]
        nlinarith [abs_nonneg (((@ite ℤ (Squarefree (Polynomial.X ^ n +
                (∑ j : Fin n, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)) + h a))
              (Classical.propDecidable _)
              ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _
                (Polynomial.X ^ n +
                  (∑ j : Fin n, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)) + h a)).card) 0 : ℤ) : ℝ)),
          abs_nonneg (∏ i ∈ s,
            ((@ite ℤ (Squarefree (Polynomial.X ^ n +
                (∑ j : Fin n, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)) + h i))
              (Classical.propDecidable _)
              ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _
                (Polynomial.X ^ n +
                  (∑ j : Fin n, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)) + h i)).card) 0 : ℤ) : ℝ))]
    exact hgen Finset.univ
  have hu2 := GoldbachF2tExp2WalshU2.gowers_u2_of_walsh_linfty f hf
    (fun γ => by simpa only [GoldbachF2tExp2WalshU2.sign2, f] using hwalsh n γ hn)
  have hBsq : (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) ^ 2 =
      C₁ ^ 2 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4 := by ring
  rwa [hBsq] at hu2
