import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelSieve
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Box and Interval U3 Norms, Local Congruence Densities, and CRT Factorization

Defines `u3BoxPow8` and `u3GowersPow8` (with `u3GowersPow8_nonneg`), computes local
congruence densities `localDensity W b p A` in `(ZMod p)^4`, and establishes CRT
factorization of `globalSols` via `ZMod.chineseRemainder`.
-/

namespace MrtTt2018

open Finset Real

noncomputable section

/-- Integer 3-cube corner offset `ω · h`. -/
def cubeOffsetZ (h₁ h₂ h₃ : ℤ) (ω : Fin 3 → Bool) : ℤ :=
  (if ω 0 then h₁ else 0) + (if ω 1 then h₂ else 0) + (if ω 2 then h₃ else 0)

/-- Natural 3-cube corner `n + ω · h`. -/
def cubeCorner (n h₁ h₂ h₃ : ℕ) (ω : Fin 3 → Bool) : ℕ :=
  n + (if ω 0 then h₁ else 0) + (if ω 1 then h₂ else 0) + (if ω 2 then h₃ else 0)

/-- Linear form `v 0 + ω · (v 1, v 2, v 3)` on `Fin 4 → ℤ`. -/
def linForm (ω : Fin 3 → Bool) (v : Fin 4 → ℤ) : ℤ :=
  v 0 + cubeOffsetZ (v 1) (v 2) (v 3) ω

/-- Linear form `v 0 + ω · (v 1, v 2, v 3)` on `Fin 4 → ZMod m`. -/
def linFormZMod {m : ℕ} (ω : Fin 3 → Bool) (v : Fin 4 → ZMod m) : ZMod m :=
  v 0 + (if ω 0 then v 1 else 0) + (if ω 1 then v 2 else 0) + (if ω 2 then v 3 else 0)

/-- Box `U^3([1, H])` 8th power: `H⁻⁴ ∑_{n,h₁,h₂,h₃ ∈ Icc 1 H} ∏_{ω ∈ {0,1}³} f(n + ω·h)`. -/
def u3BoxPow8 (H : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((H : ℝ) ^ 4)⁻¹ *
    ∑ n ∈ Finset.Icc 1 H, ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H, ∑ h₃ ∈ Finset.Icc 1 H,
      ∏ ω : Fin 3 → Bool, f (cubeCorner n h₁ h₂ h₃ ω)

/-- Interval-supported Gowers `U^3([1, H])` 8th power (nonnegative for every `f`). -/
def u3GowersPow8 (H : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((H : ℝ) ^ 4)⁻¹ *
    ∑ n ∈ Finset.Icc (1 : ℤ) H,
      ∑ h₁ ∈ Finset.Icc (-(H : ℤ)) H, ∑ h₂ ∈ Finset.Icc (-(H : ℤ)) H,
        ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H,
          ∏ ω : Fin 3 → Bool,
            (if 1 ≤ n + cubeOffsetZ h₁ h₂ h₃ ω ∧ n + cubeOffsetZ h₁ h₂ h₃ ω ≤ H then
              f (n + cubeOffsetZ h₁ h₂ h₃ ω).toNat else 0)

private lemma prod_fin3Bool_split (g : (Fin 3 → Bool) → ℝ) :
    (∏ ω : Fin 3 → Bool, g ω) =
      (∏ τ : Fin 2 → Bool, g (fun i => if h : i.val < 2 then τ ⟨i.val, h⟩ else false)) *
      (∏ τ : Fin 2 → Bool, g (fun i => if h : i.val < 2 then τ ⟨i.val, h⟩ else true)) := by
  let e : (Fin 3 → Bool) ≃ Bool × (Fin 2 → Bool) :=
    { toFun := fun ω => (ω 2, fun j => ω ⟨j.val, by omega⟩)
      invFun := fun p i => if h : i.val < 2 then p.2 ⟨i.val, h⟩ else p.1
      left_inv := fun ω => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨b, τ⟩ => by
        ext j
        · rfl
        · fin_cases j <;> rfl }
  rw [← Equiv.prod_comp e.symm, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  rfl

/-- `u3GowersPow8 H f` is always nonnegative (sum of squares over `h₁, h₂`). -/
theorem u3GowersPow8_nonneg (H : ℕ) (f : ℕ → ℝ) : 0 ≤ u3GowersPow8 H f := by
  unfold u3GowersPow8
  refine mul_nonneg (by positivity) ?_
  let g : ℤ → ℝ := fun x => if 1 ≤ x ∧ x ≤ H then f x.toNat else 0
  have hswap :
      ∑ n ∈ Finset.Icc (1 : ℤ) H, ∑ h₁ ∈ Finset.Icc (-(H : ℤ)) H,
        ∑ h₂ ∈ Finset.Icc (-(H : ℤ)) H, ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H,
          ∏ ω : Fin 3 → Bool, g (n + cubeOffsetZ h₁ h₂ h₃ ω) =
      ∑ h₁ ∈ Finset.Icc (-(H : ℤ)) H, ∑ h₂ ∈ Finset.Icc (-(H : ℤ)) H,
        ∑ n ∈ Finset.Icc (1 : ℤ) H, ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H,
          ∏ ω : Fin 3 → Bool, g (n + cubeOffsetZ h₁ h₂ h₃ ω) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
  rw [show (∑ n ∈ Finset.Icc (1 : ℤ) H, ∑ h₁ ∈ Finset.Icc (-(H : ℤ)) H,
      ∑ h₂ ∈ Finset.Icc (-(H : ℤ)) H, ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H,
        ∏ ω : Fin 3 → Bool,
          (if 1 ≤ n + cubeOffsetZ h₁ h₂ h₃ ω ∧ n + cubeOffsetZ h₁ h₂ h₃ ω ≤ H then
            f (n + cubeOffsetZ h₁ h₂ h₃ ω).toNat else 0)) =
      ∑ h₁ ∈ Finset.Icc (-(H : ℤ)) H, ∑ h₂ ∈ Finset.Icc (-(H : ℤ)) H,
        ∑ n ∈ Finset.Icc (1 : ℤ) H, ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H,
          ∏ ω : Fin 3 → Bool, g (n + cubeOffsetZ h₁ h₂ h₃ ω) from hswap]
  refine Finset.sum_nonneg fun h₁ _ => Finset.sum_nonneg fun h₂ _ => ?_
  let F : ℤ → ℝ := fun x =>
    ∏ τ : Fin 2 → Bool, g (x + (if τ 0 then h₁ else 0) + (if τ 1 then h₂ else 0))
  have hprod : ∀ n h₃ : ℤ,
      (∏ ω : Fin 3 → Bool, g (n + cubeOffsetZ h₁ h₂ h₃ ω)) = F n * F (n + h₃) := by
    intro n h₃
    rw [prod_fin3Bool_split]
    congr 1
    · refine Finset.prod_congr rfl fun τ _ => by
        congr 1
        simp only [cubeOffsetZ, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num; ring
    · refine Finset.prod_congr rfl fun τ _ => by
        congr 1
        simp only [cubeOffsetZ, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num; ring
  have hF0 : ∀ m : ℤ, ¬ (1 ≤ m ∧ m ≤ H) → F m = 0 := by
    intro m hm
    refine Finset.prod_eq_zero (i := fun _ => false) (mem_univ _) ?_
    simp [g, hm]
  have hinner : ∀ n ∈ Finset.Icc (1 : ℤ) H,
      ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H, F n * F (n + h₃) =
        F n * ∑ m ∈ Finset.Icc (1 : ℤ) H, F m := by
    intro n hn
    rw [← Finset.mul_sum]; congr 1
    have hshift :
        ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H, F (n + h₃) =
          ∑ m ∈ Finset.Icc (n - H) (n + H), F m := by
      refine Finset.sum_nbij (fun h₃ => n + h₃) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro h₃ hh; simp only [mem_Icc] at hh ⊢; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro m hm; simp only [mem_coe, mem_Icc] at hm
        exact ⟨m - n, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    rw [hshift]
    have hsub : Finset.Icc (1 : ℤ) H ⊆ Finset.Icc (n - H) (n + H) := by
      intro m hm; simp only [mem_Icc] at hn hm ⊢; omega
    exact (Finset.sum_subset hsub fun m _ hm => hF0 m (by simpa [mem_Icc] using hm)).symm
  have hsq : ∑ n ∈ Finset.Icc (1 : ℤ) H, ∑ h₃ ∈ Finset.Icc (-(H : ℤ)) H,
      ∏ ω : Fin 3 → Bool, g (n + cubeOffsetZ h₁ h₂ h₃ ω) =
      (∑ n ∈ Finset.Icc (1 : ℤ) H, F n) ^ 2 := by
    rw [Finset.sum_congr rfl fun n hn =>
      (Finset.sum_congr rfl fun h₃ _ => hprod n h₃).trans (hinner n hn),
      ← Finset.sum_mul, sq]
  rw [hsq]; exact sq_nonneg _

/-! ## Local Congruence Densities in `(ZMod p)^4` -/

/-- Local solution set in `(ZMod p)^4` for corner subset `A`. -/
def localSols (W b p : ℕ) [NeZero p] (A : Finset (Fin 3 → Bool)) : Finset (Fin 4 → ZMod p) :=
  Finset.univ.filter (fun v => ∀ ω ∈ A, (W : ZMod p) * linFormZMod ω v + (b : ZMod p) = 0)

/-- Local congruence density `β_p(A) = #(localSols W b p A) / p^4`. -/
def localDensity (W b p : ℕ) [NeZero p] (A : Finset (Fin 3 → Bool)) : ℝ :=
  ((localSols W b p A).card : ℝ) / ((p : ℝ) ^ 4)

lemma localDensity_nonneg (W b p : ℕ) [NeZero p] (A : Finset (Fin 3 → Bool)) :
    0 ≤ localDensity W b p A := by
  unfold localDensity; positivity

lemma localDensity_empty (W b p : ℕ) [NeZero p] :
    localDensity W b p ∅ = 1 := by
  unfold localDensity localSols
  have hp0 : p ≠ 0 := NeZero.ne p
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp0)
  simp only [notMem_empty, false_implies, implies_true, filter_true, card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  exact div_self (pow_ne_zero 4 hpR.ne')

lemma localDensity_singleton {W b p : ℕ} [NeZero p] (hcop : Nat.Coprime W p)
    (ω : Fin 3 → Bool) :
    localDensity W b p {ω} = (p : ℝ)⁻¹ := by
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime W hcop
  have hu : (u : ZMod p) = (W : ZMod p) := ZMod.coe_unitOfCoprime W hcop
  let uinv : ZMod p := (u⁻¹ : (ZMod p)ˣ)
  have hmul1 : (W : ZMod p) * uinv = 1 := by
    rw [← hu]; exact Units.mul_inv u
  have hmul2 : uinv * (W : ZMod p) = 1 := by
    rw [← hu]; exact Units.inv_mul u
  let c : ZMod p := -(uinv * (b : ZMod p))
  let off : (Fin 3 → ZMod p) → ZMod p := fun u =>
    (if ω 0 then u 0 else 0) + (if ω 1 then u 1 else 0) + (if ω 2 then u 2 else 0)
  let φ : (Fin 3 → ZMod p) → (Fin 4 → ZMod p) := fun x i =>
    match i with
    | ⟨0, _⟩ => c - off x
    | ⟨1, _⟩ => x 0
    | ⟨2, _⟩ => x 1
    | ⟨3, _⟩ => x 2
  have hcard : (localSols W b p {ω}).card = Fintype.card (Fin 3 → ZMod p) := by
    symm
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x _
      simp only [localSols, mem_filter, mem_univ, true_and, mem_singleton, forall_eq]
      have hlin : linFormZMod ω (φ x) = c := by dsimp only [linFormZMod, φ, off]; ring
      rw [hlin]
      dsimp only [c]
      rw [mul_neg, ← mul_assoc, hmul1, one_mul, neg_add_cancel]
    · intro u₁ _ u₂ _ heq
      funext j
      fin_cases j
      · exact congrFun heq 1
      · exact congrFun heq 2
      · exact congrFun heq 3
    · intro v hv
      simp only [localSols, mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hv
      let x : Fin 3 → ZMod p := fun j => v ⟨j.val + 1, by omega⟩
      refine ⟨x, mem_univ x, ?_⟩
      have hlin : linFormZMod ω v = c := by
        have h1 : (W : ZMod p) * linFormZMod ω v = -(b : ZMod p) := eq_neg_of_add_eq_zero_left hv
        have h2 := congrArg (fun t => uinv * t) h1
        rw [← mul_assoc, hmul2, one_mul] at h2
        rw [h2]; dsimp only [c]; ring
      funext i
      fin_cases i
      · change c - (((if ω 0 then v 1 else 0) + (if ω 1 then v 2 else 0)) + (if ω 2 then v 3 else 0)) = v 0
        have : linFormZMod ω v = v 0 + (((if ω 0 then v 1 else 0) + (if ω 1 then v 2 else 0)) +
            (if ω 2 then v 3 else 0)) := by dsimp only [linFormZMod]; ring
        rw [this] at hlin
        exact (eq_sub_of_add_eq hlin).symm
      · rfl
      · rfl
      · rfl
  unfold localDensity
  rw [hcard, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p))
  push_cast; field_simp [hpR.ne']

lemma localDensity_le_inv_sq {W b p : ℕ} [NeZero p] (hcop : Nat.Coprime W p)
    {A : Finset (Fin 3 → Bool)} (hA : 2 ≤ A.card) :
    localDensity W b p A ≤ ((p : ℝ) ^ 2)⁻¹ := by
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime W hcop
  have hu : (u : ZMod p) = (W : ZMod p) := ZMod.coe_unitOfCoprime W hcop
  let uinv : ZMod p := (u⁻¹ : (ZMod p)ˣ)
  have hmul2 : uinv * (W : ZMod p) = 1 := by rw [← hu]; exact Units.inv_mul u
  have hcancel : ∀ x : ZMod p, (W : ZMod p) * x = 0 → x = 0 := by
    intro x hx
    have := congrArg (fun t => uinv * t) hx
    rwa [← mul_assoc, hmul2, one_mul, mul_zero] at this
  obtain ⟨ω₁, hω₁, ω₂, hω₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hj : ∃ j : Fin 3, ω₁ j ≠ ω₂ j := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j, hjd⟩ := hj
  have hlin_eq : ∀ v ∈ localSols W b p A, linFormZMod ω₁ v = linFormZMod ω₂ v := by
    intro v hv
    have h1 := (mem_filter.mp hv).2 ω₁ hω₁
    have h2 := (mem_filter.mp hv).2 ω₂ hω₂
    have hsub : (W : ZMod p) * (linFormZMod ω₁ v - linFormZMod ω₂ v) = 0 := by
      calc _ = ((W : ZMod p) * linFormZMod ω₁ v + (b : ZMod p)) -
              ((W : ZMod p) * linFormZMod ω₂ v + (b : ZMod p)) := by ring
        _ = 0 - 0 := by rw [h1, h2]
        _ = 0 := sub_self 0
    exact sub_eq_zero.mp (hcancel _ hsub)
  have hlin_val : ∀ v ∈ localSols W b p A, ∀ v' ∈ localSols W b p A,
      linFormZMod ω₁ v = linFormZMod ω₁ v' := by
    intro v hv v' hv'
    have h1 := (mem_filter.mp hv).2 ω₁ hω₁
    have h2 := (mem_filter.mp hv').2 ω₁ hω₁
    have hsub : (W : ZMod p) * (linFormZMod ω₁ v - linFormZMod ω₁ v') = 0 := by
      calc _ = ((W : ZMod p) * linFormZMod ω₁ v + (b : ZMod p)) -
              ((W : ZMod p) * linFormZMod ω₁ v' + (b : ZMod p)) := by ring
        _ = 0 - 0 := by rw [h1, h2]
        _ = 0 := sub_self 0
    exact sub_eq_zero.mp (hcancel _ hsub)
  have hcard_le : (localSols W b p A).card ≤ p ^ 2 := by
    have hbound : ∀ (proj : (Fin 4 → ZMod p) → ZMod p × ZMod p),
        Set.InjOn proj (localSols W b p A : Set (Fin 4 → ZMod p)) →
        (localSols W b p A).card ≤ p ^ 2 := by
      intro proj hinj
      calc (localSols W b p A).card
          = ((localSols W b p A).image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (ZMod p × ZMod p) := Finset.card_le_univ _
        _ = p ^ 2 := by simp [sq]
    fin_cases j
    · refine hbound (fun v => (v 2, v 3)) fun v hv v' hv' heq => ?_
      have hv2 : v 2 = v' 2 := (Prod.mk.inj heq).1
      have hv3 : v 3 = v' 3 := (Prod.mk.inj heq).2
      have he1 := hlin_eq v (mem_coe.mp hv); have he2 := hlin_eq v' (mem_coe.mp hv')
      have hv1 : v 1 = v' 1 := by
        dsimp only [linFormZMod] at he1 he2
        cases h01 : ω₁ 0 <;> cases h02 : ω₂ 0
        · simp [h01, h02] at hjd
        · simp only [h01, h02, Bool.false_eq_true, ↓reduceIte, hv2, hv3] at he1 he2
          linear_combination he2 - he1
        · simp only [h01, h02, Bool.false_eq_true, ↓reduceIte, hv2, hv3] at he1 he2
          linear_combination he1 - he2
        · simp [h01, h02] at hjd
      have hv0 : v 0 = v' 0 := by
        have hvv := hlin_val v (mem_coe.mp hv) v' (mem_coe.mp hv')
        dsimp only [linFormZMod] at hvv; rw [hv1, hv2, hv3] at hvv; linear_combination hvv
      funext i; fin_cases i <;> assumption
    · refine hbound (fun v => (v 1, v 3)) fun v hv v' hv' heq => ?_
      have hv1 : v 1 = v' 1 := (Prod.mk.inj heq).1
      have hv3 : v 3 = v' 3 := (Prod.mk.inj heq).2
      have he1 := hlin_eq v (mem_coe.mp hv); have he2 := hlin_eq v' (mem_coe.mp hv')
      have hv2 : v 2 = v' 2 := by
        dsimp only [linFormZMod] at he1 he2
        cases h11 : ω₁ 1 <;> cases h12 : ω₂ 1
        · simp [h11, h12] at hjd
        · simp only [h11, h12, Bool.false_eq_true, ↓reduceIte, hv1, hv3] at he1 he2
          linear_combination he2 - he1
        · simp only [h11, h12, Bool.false_eq_true, ↓reduceIte, hv1, hv3] at he1 he2
          linear_combination he1 - he2
        · simp [h11, h12] at hjd
      have hv0 : v 0 = v' 0 := by
        have hvv := hlin_val v (mem_coe.mp hv) v' (mem_coe.mp hv')
        dsimp only [linFormZMod] at hvv; rw [hv1, hv2, hv3] at hvv; linear_combination hvv
      funext i; fin_cases i <;> assumption
    · refine hbound (fun v => (v 1, v 2)) fun v hv v' hv' heq => ?_
      have hv1 : v 1 = v' 1 := (Prod.mk.inj heq).1
      have hv2 : v 2 = v' 2 := (Prod.mk.inj heq).2
      have he1 := hlin_eq v (mem_coe.mp hv); have he2 := hlin_eq v' (mem_coe.mp hv')
      have hv3 : v 3 = v' 3 := by
        dsimp only [linFormZMod] at he1 he2
        cases h21 : ω₁ 2 <;> cases h22 : ω₂ 2
        · simp [h21, h22] at hjd
        · simp only [h21, h22, Bool.false_eq_true, ↓reduceIte, hv1, hv2] at he1 he2
          linear_combination he2 - he1
        · simp only [h21, h22, Bool.false_eq_true, ↓reduceIte, hv1, hv2] at he1 he2
          linear_combination he1 - he2
        · simp [h21, h22] at hjd
      have hv0 : v 0 = v' 0 := by
        have hvv := hlin_val v (mem_coe.mp hv) v' (mem_coe.mp hv')
        dsimp only [linFormZMod] at hvv; rw [hv1, hv2, hv3] at hvv; linear_combination hvv
      funext i; fin_cases i <;> assumption
  unfold localDensity
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p))
  have h1 : ((localSols W b p A).card : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hcard_le
  calc ((localSols W b p A).card : ℝ) / (p : ℝ) ^ 4
      ≤ (p : ℝ) ^ 2 / (p : ℝ) ^ 4 := div_le_div_of_nonneg_right h1 (by positivity)
    _ = ((p : ℝ) ^ 2)⁻¹ := by field_simp [hpR.ne']

/-! ## CRT Factorization Over Squarefree Moduli -/

/-- Global congruence solutions in `(ZMod (∏_{p ∈ T} p))^4`. -/
def globalSols (W b : ℕ) (T : Finset ℕ) [NeZero (∏ p ∈ T, p)] (A : ℕ → Finset (Fin 3 → Bool)) :
    Finset (Fin 4 → ZMod (∏ p ∈ T, p)) :=
  Finset.univ.filter (fun v =>
    ∀ p, (hp : p ∈ T) → ∀ ω ∈ A p,
      (W : ZMod p) * linFormZMod ω (fun i => ZMod.castHom (Finset.dvd_prod_of_mem _ hp) (ZMod p) (v i)) +
        (b : ZMod p) = 0)

lemma globalSols_card_eq_prod {W b : ℕ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    [inst : NeZero (∏ p ∈ T, p)] (A : ℕ → Finset (Fin 3 → Bool)) :
    (globalSols W b T A).card =
      ∏ p ∈ T, (if h : p ≠ 0 then @Finset.card _ (@localSols W b p ⟨h⟩ (A p)) else 0) := by
  classical
  revert inst
  induction T using Finset.induction_on with
  | empty =>
    intro inst
    unfold globalSols
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true]
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Finset.prod_empty, one_pow]
    simp
  | insert p s hps ih =>
    intro inst
    have hp : p.Prime := hT p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (∏ q ∈ s, q) := ⟨prod_primes_ne_zero hs⟩
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := coprime_prod_primes hs hp hps
    let M := ∏ q ∈ s, q
    have hprod_eq : ∏ q ∈ insert p s, q = p * M := Finset.prod_insert hps
    let cr : ZMod (p * M) ≃+* ZMod p × ZMod M := ZMod.chineseRemainder hcop
    let castEquiv : ZMod (∏ q ∈ insert p s, q) ≃+* ZMod (p * M) :=
      ZMod.ringEquivCongr hprod_eq
    let φ : (Fin 4 → ZMod (∏ q ∈ insert p s, q)) ≃ (Fin 4 → ZMod p) × (Fin 4 → ZMod M) :=
      { toFun := fun v => (fun i => (cr (castEquiv (v i))).1, fun i => (cr (castEquiv (v i))).2)
        invFun := fun xy i => castEquiv.symm (cr.symm (xy.1 i, xy.2 i))
        left_inv := fun v => by funext i; simp
        right_inv := fun ⟨x, y⟩ => by ext i <;> simp }
    have hcast1 : ∀ (x : ZMod (∏ q ∈ insert p s, q)),
        (cr (castEquiv x)).1 =
          ZMod.castHom (Finset.dvd_prod_of_mem _ (mem_insert_self p s)) (ZMod p) x := by
      intro x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      have h1 : cr (castEquiv (k : ZMod (∏ q ∈ insert p s, q))) = ((k : ZMod p), (k : ZMod M)) := by
        rw [map_intCast, map_intCast]; rfl
      rw [h1, map_intCast]
    have hcast2 : ∀ (q : ℕ) (hq : q ∈ s) (x : ZMod (∏ r ∈ insert p s, r)),
        ZMod.castHom (Finset.dvd_prod_of_mem _ hq) (ZMod q) (cr (castEquiv x)).2 =
          ZMod.castHom (Finset.dvd_prod_of_mem _ (mem_insert_of_mem hq)) (ZMod q) x := by
      intro q hq x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      have h1 : cr (castEquiv (k : ZMod (∏ r ∈ insert p s, r))) = ((k : ZMod p), (k : ZMod M)) := by
        rw [map_intCast, map_intCast]; rfl
      rw [h1, map_intCast, map_intCast]
    have hbij : (globalSols W b (insert p s) A).card =
        ((localSols W b p (A p)) ×ˢ (globalSols W b s A)).card := by
      refine Finset.card_bij (fun v _ => φ v) ?_ ?_ ?_
      · intro v hv
        have hv' := (mem_filter.mp hv).2
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun ω hω => ?_⟩,
          mem_filter.mpr ⟨mem_univ _, fun q hq ω hω => ?_⟩⟩
        · have := hv' p (mem_insert_self p s) ω hω
          simpa [φ, hcast1] using this
        · have := hv' q (mem_insert_of_mem hq) ω hω
          simpa [φ, hcast2 q hq] using this
      · intro v₁ _ v₂ _ heq; exact φ.injective heq
      · intro xy hxy
        rcases mem_product.mp hxy with ⟨hx, hy⟩
        refine ⟨φ.symm xy, mem_filter.mpr ⟨mem_univ _, fun q hq ω hω => ?_⟩, φ.apply_symm_apply xy⟩
        rcases mem_insert.mp hq with hqp | hqs
        · subst hqp
          have := (mem_filter.mp hx).2 ω hω
          have h1 : ∀ i, ZMod.castHom (Finset.dvd_prod_of_mem _ (mem_insert_self q s)) (ZMod q) (φ.symm xy i) = xy.1 i := by
            intro i; rw [← hcast1]; simp [φ]
          simpa [h1] using this
        · have := (mem_filter.mp hy).2 q hqs ω hω
          have h2 : ∀ i, ZMod.castHom (Finset.dvd_prod_of_mem _ (mem_insert_of_mem hqs)) (ZMod q) (φ.symm xy i) =
              ZMod.castHom (Finset.dvd_prod_of_mem _ hqs) (ZMod q) (xy.2 i) := by
            intro i; rw [← hcast2 q hqs]; simp [φ]
          simpa [h2] using this
    rw [hbij, Finset.card_product, ih hs, Finset.prod_insert hps, dif_pos hp.ne_zero]

lemma globalSols_density_eq_prod {W b : ℕ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    [NeZero (∏ p ∈ T, p)] (A : ℕ → Finset (Fin 3 → Bool)) :
    ((globalSols W b T A).card : ℝ) / (((∏ p ∈ T, p : ℕ) : ℝ) ^ 4) =
      ∏ p ∈ T, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (A p) else 0) := by
  rw [globalSols_card_eq_prod hT A]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : p ≠ 0 := (hT p hp).ne_zero
  rw [dif_pos hp0, dif_pos hp0]
  rfl

end

end MrtTt2018
