import Mathlib

open Finset

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-! ### Part 1: Additive character `eChar` on `ZMod p` -/

abbrev eChar {p : ℕ} [NeZero p] (a : ZMod p) : ℂ := ZMod.stdAddChar a

lemma eChar_zero {p : ℕ} [NeZero p] : eChar (0 : ZMod p) = 1 :=
  (ZMod.stdAddChar (N := p)).map_zero_eq_one

lemma eChar_add {p : ℕ} [NeZero p] (a b : ZMod p) : eChar (a + b) = eChar a * eChar b :=
  (ZMod.stdAddChar (N := p)).map_add_eq_mul a b

lemma eChar_neg {p : ℕ} [NeZero p] (a : ZMod p) : eChar (-a) = star (eChar a) := by
  change ((ZMod.toCircle (-a) : Circle) : ℂ) = star ((ZMod.toCircle a : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]

lemma eChar_sub {p : ℕ} [NeZero p] (a b : ZMod p) : eChar (a - b) = eChar a * star (eChar b) := by
  rw [sub_eq_add_neg, eChar_add, eChar_neg]

lemma norm_eChar {p : ℕ} [NeZero p] (a : ZMod p) : ‖eChar a‖ = 1 := by
  change ‖((ZMod.toCircle a : Circle) : ℂ)‖ = 1
  exact Circle.norm_coe _

lemma eChar_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    eChar (∑ i ∈ s, f i) = ∏ i ∈ s, eChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]

lemma eChar_ne_one_of_ne_zero {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) : eChar a ≠ 1 := by
  intro h
  change ZMod.stdAddChar a = 1 at h
  rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h
  exact ha (ZMod.injective_stdAddChar h)

lemma sum_eChar_zmod {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    ∑ x : ZMod p, eChar (c * x) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [ZMod.card]
  · simp only [hc, ↓reduceIte]
    have hshift : ∑ x : ZMod p, eChar (c * x) = ∑ x : ZMod p, eChar (c * (x + 1)) :=
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => eChar (c * x))).symm
    have hmul : ∑ x : ZMod p, eChar (c * (x + 1)) = eChar c * ∑ x : ZMod p, eChar (c * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_add, mul_one, eChar_add, mul_comm]
    rw [hmul] at hshift
    have hne : eChar c - 1 ≠ 0 := sub_ne_zero.mpr (eChar_ne_one_of_ne_zero hc)
    have h0 : (eChar c - 1) * ∑ x : ZMod p, eChar (c * x) = 0 := by
      rw [sub_mul, one_mul]; exact sub_eq_zero.mpr hshift.symm
    exact (mul_eq_zero.mp h0).resolve_left hne

lemma sum_eChar_linear {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (L : V →ₗ[ZMod p] ZMod p) :
    ∑ v : V, eChar (L v) = if L = 0 then (Fintype.card V : ℂ) else 0 := by
  by_cases hL : L = 0
  · subst hL; simp
  · simp only [hL, ↓reduceIte]
    obtain ⟨v0, hv0⟩ : ∃ v0 : V, L v0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hL (LinearMap.ext hall)
    have hshift : ∑ v : V, eChar (L v) = ∑ v : V, eChar (L (v + v0)) :=
      (Equiv.sum_comp (Equiv.addRight v0) (fun v => eChar (L v))).symm
    have hmul : ∑ v : V, eChar (L (v + v0)) = eChar (L v0) * ∑ v : V, eChar (L v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_add, eChar_add, mul_comm]
    rw [hmul] at hshift
    have hne : eChar (L v0) - 1 ≠ 0 := sub_ne_zero.mpr (eChar_ne_one_of_ne_zero hv0)
    have h0 : (eChar (L v0) - 1) * ∑ v : V, eChar (L v) = 0 := by
      rw [sub_mul, one_mul]; exact sub_eq_zero.mpr hshift.symm
    exact (mul_eq_zero.mp h0).resolve_left hne

lemma norm_eChar_sub_ge {p : ℕ} [Fact p.Prime] {a b : ZMod p} (hab : a ≠ b) :
    (4 : ℝ) / (p : ℝ) ≤ ‖eChar a - eChar b‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- `‖e(a) - e(b)‖ = ‖e(a - b) - 1‖ = 2 * |sin(π * d / p)|` where `1 ≤ d ≤ p - 1`.
  let d : ℕ := (a - b).val
  have hd_pos : 1 ≤ d := by
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hval : (a - b).val ≠ 0 := fun h => hne ((ZMod.val_eq_zero _).mp h)
    omega
  have hd_lt : d < p := ZMod.val_lt (a - b)
  have hnorm_eq : ‖eChar a - eChar b‖ = ‖eChar (a - b) - 1‖ := by
    have h1 : eChar a - eChar b = eChar b * (eChar (a - b) - 1) := by
      rw [mul_sub, mul_one, ← eChar_add, add_sub_cancel]
    rw [h1, norm_mul, norm_eChar, one_mul]
  rw [hnorm_eq]
  have hcoe : eChar (a - b) = Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (p : ℂ)) := by
    have h1 : ((d : ℤ) : ZMod p) = a - b := by
      simp [d]
    rw [← h1]
    simpa [eChar, Int.cast_natCast] using ZMod.stdAddChar_coe (N := p) (d : ℤ)
  rw [hcoe]
  -- `‖exp(2 i θ) - 1‖ = 2 * |sin θ|` where `θ = π * d / p ∈ (0, π)`.
  let θ : ℝ := Real.pi * (d : ℝ) / (p : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi := by
    simp only [θ]
    have hd_real : (d : ℝ) < (p : ℝ) := by exact_mod_cast hd_lt
    rw [div_lt_iff₀ hp_pos]; nlinarith [Real.pi_pos]
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (p : ℂ)) - 1‖ =
      2 * Real.sin θ := by
    have harg : 2 * Real.pi * Complex.I * (d : ℂ) / (p : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hre : (Complex.cos ((2 * θ : ℝ) : ℂ) + Complex.sin ((2 * θ : ℝ) : ℂ) * Complex.I - 1).re =
        Real.cos (2 * θ) - 1 := by
      rw [← Complex.ofReal_cos (2 * θ), ← Complex.ofReal_sin (2 * θ)]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re]
    have him : (Complex.cos ((2 * θ : ℝ) : ℂ) + Complex.sin ((2 * θ : ℝ) : ℂ) * Complex.I - 1).im =
        Real.sin (2 * θ) := by
      rw [← Complex.ofReal_cos (2 * θ), ← Complex.ofReal_sin (2 * θ)]
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.one_im, sub_zero]
    have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).le
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.sin θ), Complex.norm_def, Complex.normSq_apply,
      hre, him]
    congr 1
    have hcos := Real.cos_two_mul θ
    have hsin := Real.sin_two_mul θ
    have hpyth := Real.sin_sq_add_cos_sq θ
    rw [hcos, hsin]
    linear_combination (4 * Real.cos θ ^ 2 - 4) * hpyth
  rw [hexp_norm]
  -- Concavity of `sin` on `[0, π]`: `sin θ ≥ (2 / π) * min θ (π - θ) ≥ 2 / p`.
  have hsin_ge : 2 / (p : ℝ) ≤ Real.sin θ := by
    by_cases hhalf : θ ≤ Real.pi / 2
    · have h1 := Real.mul_le_sin hθ_pos.le hhalf
      have h2 : (2 / Real.pi) * θ = 2 * (d : ℝ) / (p : ℝ) := by
        simp only [θ]; field_simp [Real.pi_ne_zero]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have h3 : 2 / (p : ℝ) ≤ 2 * (d : ℝ) / (p : ℝ) := by
        exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
      linarith
    · push Not at hhalf
      have hsub_pos : 0 ≤ Real.pi - θ := by linarith
      have hsub_half : Real.pi - θ ≤ Real.pi / 2 := by linarith
      have h1 := Real.mul_le_sin hsub_pos hsub_half
      rw [Real.sin_pi_sub] at h1
      have h2 : (2 / Real.pi) * (Real.pi - θ) = 2 * ((p : ℝ) - (d : ℝ)) / (p : ℝ) := by
        simp only [θ]; field_simp [Real.pi_ne_zero, hp_pos.ne']
      have hpd1 : (1 : ℝ) ≤ (p : ℝ) - (d : ℝ) := by
        have : 1 ≤ p - d := by omega
        have hcast : ((p - d : ℕ) : ℝ) = (p : ℝ) - (d : ℝ) := Nat.cast_sub hd_lt.le
        rw [← hcast]; exact_mod_cast this
      have h3 : 2 / (p : ℝ) ≤ 2 * ((p : ℝ) - (d : ℝ)) / (p : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hp_pos.le
      linarith
  have h4p : (4 : ℝ) / (p : ℝ) = 2 * (2 / (p : ℝ)) := by ring
  linarith

/-! ### Part 2: Discrete finite differences and `IsPolyDeg` -/

/-- Single discrete directional derivative `(Δ_h f)(x) = f(x + h) - f(x)`. -/
def diff1 {V R : Type*} [AddCommGroup V] [AddCommGroup R] (h : V) (f : V → R) (x : V) : R :=
  f (x + h) - f x

/-- Iterated discrete derivative along `h : Fin k → V`. -/
def diffFin {V R : Type*} [AddCommGroup V] [AddCommGroup R] :
    ∀ k : ℕ, (Fin k → V) → (V → R) → (V → R)
  | 0, _, f => f
  | k + 1, h, f => diff1 (h 0) (diffFin k (fun i => h i.succ) f)

/-- A function `P : V → R` has discrete degree `≤ d` if all `(d + 1)`-fold derivatives vanish. -/
def IsPolyDeg {V R : Type*} [AddCommGroup V] [AddCommGroup R] (d : ℕ) (P : V → R) : Prop :=
  ∀ (h : Fin (d + 1) → V) (x : V), diffFin (d + 1) h P x = 0

lemma diff1_zero_fn {V R : Type*} [AddCommGroup V] [AddCommGroup R] (h : V) :
    diff1 h (fun _ : V => (0 : R)) = fun _ => 0 := by
  ext x; simp [diff1]

lemma diff1_add {V R : Type*} [AddCommGroup V] [AddCommGroup R] (h : V) (f g : V → R) :
    diff1 h (fun x => f x + g x) = fun x => diff1 h f x + diff1 h g x := by
  ext x; simp only [diff1]; abel

lemma diff1_sub {V R : Type*} [AddCommGroup V] [AddCommGroup R] (h : V) (f g : V → R) :
    diff1 h (fun x => f x - g x) = fun x => diff1 h f x - diff1 h g x := by
  ext x; simp only [diff1]; abel

lemma diff1_neg {V R : Type*} [AddCommGroup V] [AddCommGroup R] (h : V) (f : V → R) :
    diff1 h (fun x => -f x) = fun x => -diff1 h f x := by
  ext x; simp only [diff1]; abel

lemma diff1_smul {V R : Type*} [AddCommGroup V] [CommRing R] (c : R) (h : V) (f : V → R) :
    diff1 h (fun x => c * f x) = fun x => c * diff1 h f x := by
  ext x; simp only [diff1]; ring

lemma diff1_comm {V R : Type*} [AddCommGroup V] [AddCommGroup R] (u v : V) (f : V → R) :
    diff1 u (diff1 v f) = diff1 v (diff1 u f) := by
  ext x; simp only [diff1, add_assoc, add_comm u v]; abel

lemma diff1_shift {V R : Type*} [AddCommGroup V] [AddCommGroup R] (u v : V) (f : V → R) :
    diff1 u (fun x => f (x + v)) = fun x => diff1 u f (x + v) := by
  ext x; simp only [diff1, add_assoc, add_comm u v]

lemma diff1_mul {V R : Type*} [AddCommGroup V] [CommRing R] (h : V) (f g : V → R) (x : V) :
    diff1 h (fun y => f y * g y) x = diff1 h f x * g (x + h) + f x * diff1 h g x := by
  simp only [diff1]; ring

lemma diffFin_zero_fn {V R : Type*} [AddCommGroup V] [AddCommGroup R] (k : ℕ) (h : Fin k → V) :
    diffFin k h (fun _ : V => (0 : R)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [diffFin, ih, diff1_zero_fn]

lemma diffFin_add {V R : Type*} [AddCommGroup V] [AddCommGroup R] (k : ℕ) (h : Fin k → V)
    (f g : V → R) :
    diffFin k h (fun x => f x + g x) = fun x => diffFin k h f x + diffFin k h g x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [diffFin, ih, diff1_add]

lemma diffFin_sub {V R : Type*} [AddCommGroup V] [AddCommGroup R] (k : ℕ) (h : Fin k → V)
    (f g : V → R) :
    diffFin k h (fun x => f x - g x) = fun x => diffFin k h f x - diffFin k h g x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [diffFin, ih, diff1_sub]

lemma diffFin_neg {V R : Type*} [AddCommGroup V] [AddCommGroup R] (k : ℕ) (h : Fin k → V)
    (f : V → R) :
    diffFin k h (fun x => -f x) = fun x => -diffFin k h f x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [diffFin, ih, diff1_neg]

lemma diffFin_smul {V R : Type*} [AddCommGroup V] [CommRing R] (k : ℕ) (c : R) (h : Fin k → V)
    (f : V → R) :
    diffFin k h (fun x => c * f x) = fun x => c * diffFin k h f x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [diffFin, ih, diff1_smul]

lemma diffFin_sum {V R ι : Type*} [AddCommGroup V] [AddCommGroup R] (k : ℕ) (h : Fin k → V)
    (s : Finset ι) (f : ι → V → R) :
    diffFin k h (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, diffFin k h (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp [diffFin_zero_fn]
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1, diffFin_add, ih]
    ext x; rw [Finset.sum_insert ha]

lemma diffFin_shift {V R : Type*} [AddCommGroup V] [AddCommGroup R] (k : ℕ) (h : Fin k → V)
    (v : V) (f : V → R) :
    diffFin k h (fun x => f (x + v)) = fun x => diffFin k h f (x + v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [diffFin, ih, diff1_shift]

/-- Explicit subset-sum expansion of `diffFin`:
`diffFin k h f x = ∑ S : Finset (Fin k), (-1)^(k - |S|) * f (x + ∑ i ∈ S, h i)`. -/
lemma diffFin_eq_sum_subsets {V R : Type*} [AddCommGroup V] [CommRing R] :
    ∀ (k : ℕ) (h : Fin k → V) (f : V → R) (x : V),
      diffFin k h f x =
        ∑ S : Finset (Fin k), ((-1 : R) ^ (k - S.card)) * f (x + ∑ i ∈ S, h i)
  | 0, _, f, x => by
    have h0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [h0]; simp [diffFin]
  | k + 1, h, f, x => by
    simp only [diffFin, diff1]
    rw [diffFin_eq_sum_subsets k (fun i => h i.succ) f (x + h 0),
      diffFin_eq_sum_subsets k (fun i => h i.succ) f x]
    let emb : Finset (Fin k) → Finset (Fin (k + 1)) := fun T => T.map ⟨Fin.succ, Fin.succ_injective k⟩
    let emb0 : Finset (Fin k) → Finset (Fin (k + 1)) := fun T => insert 0 (emb T)
    have hpart : (Finset.univ : Finset (Finset (Fin (k + 1)))) =
        Finset.univ.image emb0 ∪ Finset.univ.image emb := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases h0 : (0 : Fin (k + 1)) ∈ S
      · left
        refine ⟨Finset.univ.filter (fun i : Fin k => i.succ ∈ S), ?_⟩
        ext a
        refine Fin.cases ?_ (fun i => ?_) a
        · simp [emb0, h0]
        · simp [emb0, emb, Fin.succ_ne_zero]
      · right
        refine ⟨Finset.univ.filter (fun i : Fin k => i.succ ∈ S), ?_⟩
        ext a
        refine Fin.cases ?_ (fun i => ?_) a
        · simp [emb, h0]
        · simp [emb]
    have hdisj : Disjoint (Finset.univ.image emb0) (Finset.univ.image emb) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨T1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨T2, _, h2'⟩ := Finset.mem_image.mp h2
      have h0in : (0 : Fin (k + 1)) ∈ emb0 T1 := Finset.mem_insert_self 0 _
      rw [← h2'] at h0in
      simp [emb, Fin.succ_ne_zero] at h0in
    have hemb_inj : Function.Injective emb := by
      intro T1 T2 heq; ext i
      have := Finset.ext_iff.mp heq i.succ
      simpa [emb] using this
    have hemb0_inj : Function.Injective emb0 := by
      intro T1 T2 heq; ext i
      have := Finset.ext_iff.mp heq i.succ
      simpa [emb0, emb, Fin.succ_ne_zero] using this
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hemb0_inj h),
      Finset.sum_image (fun _ _ _ _ h => hemb_inj h), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun T _ => ?_
      have hnot0 : (0 : Fin (k + 1)) ∉ emb T := by simp [emb, Fin.succ_ne_zero]
      have hcard : (emb0 T).card = T.card + 1 := by
        simp [emb0, emb, Finset.card_insert_of_notMem hnot0]
      have hsum : ∑ i ∈ emb0 T, h i = h 0 + ∑ i ∈ T, h i.succ := by
        simp [emb0, emb, Finset.sum_insert hnot0]
      rw [hcard, hsum, Nat.add_sub_add_right, add_assoc]
    · refine Finset.sum_congr rfl fun T _ => ?_
      have hcard : (emb T).card = T.card := by simp [emb]
      have hsum : ∑ i ∈ emb T, h i = ∑ i ∈ T, h i.succ := by simp [emb]
      have hle : T.card ≤ k := by simpa using Finset.card_le_univ T
      have hsub : k + 1 - T.card = (k - T.card) + 1 := by omega
      rw [hcard, hsum, hsub, pow_succ]
      ring

/-- Permuting the directions `h` does not change `diffFin k h f`. -/
lemma diffFin_comp_equiv {V R : Type*} [AddCommGroup V] [CommRing R] (k : ℕ)
    (σ : Equiv.Perm (Fin k)) (h : Fin k → V) (f : V → R) :
    diffFin k (h ∘ σ) f = diffFin k h f := by
  ext x
  rw [diffFin_eq_sum_subsets, diffFin_eq_sum_subsets]
  let e : Finset (Fin k) ≃ Finset (Fin k) := Equiv.finsetCongr σ
  rw [← Equiv.sum_comp e (fun S => (-1 : R) ^ (k - S.card) * f (x + ∑ i ∈ S, h i))]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcard : (e S).card = S.card := by simp [e, Equiv.finsetCongr]
  have hsum : ∑ i ∈ e S, h i = ∑ i ∈ S, h (σ i) := by
    simp [e, Equiv.finsetCongr]
  rw [hcard, hsum]; rfl

/-- If `h i = 0` for some `i`, then `diffFin k h f = 0`. -/
lemma diffFin_eq_zero_of_zero {V R : Type*} [AddCommGroup V] [CommRing R] (k : ℕ)
    (h : Fin k → V) (i : Fin k) (hi : h i = 0) (f : V → R) :
    diffFin k h f = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i
    have h0 : h (σ 0) = 0 := by simp [σ, hi]
    rw [← diffFin_comp_equiv (k + 1) σ h f]
    ext x
    simp [diffFin, diff1, h0]

lemma isPolyDeg_zero_iff {V R : Type*} [AddCommGroup V] [AddCommGroup R] (P : V → R) :
    IsPolyDeg 0 P ↔ ∃ c : R, ∀ x : V, P x = c := by
  constructor
  · intro hP
    refine ⟨P 0, fun x => ?_⟩
    have h := hP (fun _ => x) 0
    simp only [diffFin, diff1, zero_add] at h
    exact sub_eq_zero.mp h
  · rintro ⟨c, hc⟩ h x
    simp [diffFin, diff1, hc]

lemma isPolyDeg_const {V R : Type*} [AddCommGroup V] [AddCommGroup R] (d : ℕ) (c : R) :
    IsPolyDeg d (fun _ : V => c) := by
  induction d with
  | zero => exact (isPolyDeg_zero_iff _).mpr ⟨c, fun _ => rfl⟩
  | succ d ih =>
    intro h x
    change diff1 (h 0) (diffFin (d + 1) (fun i => h i.succ) (fun _ : V => c)) x = 0
    have h0 : diffFin (d + 1) (fun i => h i.succ) (fun _ : V => c) = fun _ => 0 :=
      funext (ih (fun i => h i.succ))
    rw [h0]; simp [diff1]

lemma isPolyDeg_mono {V R : Type*} [AddCommGroup V] [AddCommGroup R] {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {P : V → R} (hP : IsPolyDeg d₁ P) : IsPolyDeg d₂ P := by
  induction hle with
  | refl => exact hP
  | @step m _ ih =>
    intro h x
    change diff1 (h 0) (diffFin (m + 1) (fun i => h i.succ) P) x = 0
    have h0 : diffFin (m + 1) (fun i => h i.succ) P = fun _ => 0 := funext (ih (fun i => h i.succ))
    rw [h0]; simp [diff1]

lemma isPolyDeg_add {V R : Type*} [AddCommGroup V] [AddCommGroup R] {d : ℕ} {P Q : V → R}
    (hP : IsPolyDeg d P) (hQ : IsPolyDeg d Q) : IsPolyDeg d (fun x => P x + Q x) := by
  intro h x; rw [diffFin_add]; dsimp only; rw [hP h x, hQ h x, add_zero]

lemma isPolyDeg_sub {V R : Type*} [AddCommGroup V] [AddCommGroup R] {d : ℕ} {P Q : V → R}
    (hP : IsPolyDeg d P) (hQ : IsPolyDeg d Q) : IsPolyDeg d (fun x => P x - Q x) := by
  intro h x; rw [diffFin_sub]; dsimp only; rw [hP h x, hQ h x, sub_self]

lemma isPolyDeg_neg {V R : Type*} [AddCommGroup V] [AddCommGroup R] {d : ℕ} {P : V → R}
    (hP : IsPolyDeg d P) : IsPolyDeg d (fun x => -P x) := by
  intro h x; rw [diffFin_neg]; dsimp only; rw [hP h x, neg_zero]

lemma isPolyDeg_smul {V R : Type*} [AddCommGroup V] [CommRing R] {d : ℕ} (c : R) {P : V → R}
    (hP : IsPolyDeg d P) : IsPolyDeg d (fun x => c * P x) := by
  intro h x; rw [diffFin_smul]; dsimp only; rw [hP h x, mul_zero]

lemma isPolyDeg_sum {V R ι : Type*} [AddCommGroup V] [AddCommGroup R] {d : ℕ}
    (s : Finset ι) (P : ι → V → R) (hP : ∀ i ∈ s, IsPolyDeg d (P i)) :
    IsPolyDeg d (fun x => ∑ i ∈ s, P i x) := by
  intro h x
  rw [diffFin_sum]
  exact Finset.sum_eq_zero fun i hi => hP i hi h x

lemma isPolyDeg_shift {V R : Type*} [AddCommGroup V] [AddCommGroup R] {d : ℕ} (v : V) {P : V → R}
    (hP : IsPolyDeg d P) : IsPolyDeg d (fun x => P (x + v)) := by
  intro h x; rw [diffFin_shift]; exact hP h (x + v)

lemma isPolyDeg_diff1 {V R : Type*} [AddCommGroup V] [CommRing R] {d : ℕ} (u : V) {P : V → R}
    (hP : IsPolyDeg (d + 1) P) : IsPolyDeg d (diff1 u P) := by
  intro h x
  let h' : Fin (d + 2) → V := Fin.snoc h u
  -- Commute `diff1 u` to the outermost position via `diffFin_comp_equiv`.
  have h1 : diffFin (d + 1) h (diff1 u P) x =
      diffFin (d + 2) (Fin.cons u h) P x := by
    have hrec : ∀ (k : ℕ) (g : Fin k → V) (f : V → R),
        diffFin k g (diff1 u f) = diff1 u (diffFin k g f) := by
      intro k g f
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [diffFin, ih]
        exact diff1_comm _ _ _
    rw [hrec]
    simp [diffFin]
  rw [h1]
  exact hP (Fin.cons u h) x

/-- Product rule: `IsPolyDeg d₁ P → IsPolyDeg d₂ Q → IsPolyDeg (d₁ + d₂) (P * Q)`. -/
lemma isPolyDeg_mul {V R : Type*} [AddCommGroup V] [CommRing R] :
    ∀ (m : ℕ) {d₁ d₂ : ℕ}, d₁ + d₂ = m → ∀ {P Q : V → R},
      IsPolyDeg d₁ P → IsPolyDeg d₂ Q → IsPolyDeg (d₁ + d₂) (fun x => P x * Q x)
  | 0, d₁, d₂, hm, P, Q, hP, hQ => by
    have hd1 : d₁ = 0 := by omega
    have hd2 : d₂ = 0 := by omega
    subst hd1; subst hd2
    obtain ⟨c1, hc1⟩ := (isPolyDeg_zero_iff P).mp hP
    obtain ⟨c2, hc2⟩ := (isPolyDeg_zero_iff Q).mp hQ
    exact (isPolyDeg_zero_iff _).mpr ⟨c1 * c2, fun x => by rw [hc1 x, hc2 x]⟩
  | m + 1, d₁, d₂, hm, P, Q, hP, hQ => by
    -- Show `diff1 u (P * Q)` has `IsPolyDeg m` for every `u`, then lift to `IsPolyDeg (m + 1)`.
    have hstep : ∀ u : V, IsPolyDeg m (diff1 u (fun x => P x * Q x)) := by
      intro u
      have hleib : diff1 u (fun x => P x * Q x) =
          fun x => diff1 u P x * Q (x + u) + P x * diff1 u Q x :=
        funext (diff1_mul u P Q)
      rw [hleib]
      refine isPolyDeg_add ?_ ?_
      · cases d₁ with
        | zero =>
          obtain ⟨c, hc⟩ := (isPolyDeg_zero_iff P).mp hP
          have h0 : ∀ x, diff1 u P x * Q (x + u) = 0 := fun x => by simp [diff1, hc]
          simp_rw [h0]; exact isPolyDeg_const m 0
        | succ d₁' =>
          have h1 := isPolyDeg_diff1 u hP
          have h2 := isPolyDeg_shift u hQ
          have h3 := isPolyDeg_mul m (d₁ := d₁') (d₂ := d₂) (by omega) h1 h2
          exact (show d₁' + d₂ = m by omega) ▸ h3
      · cases d₂ with
        | zero =>
          obtain ⟨c, hc⟩ := (isPolyDeg_zero_iff Q).mp hQ
          have h0 : ∀ x, P x * diff1 u Q x = 0 := fun x => by simp [diff1, hc]
          simp_rw [h0]; exact isPolyDeg_const m 0
        | succ d₂' =>
          have h1 := isPolyDeg_diff1 u hQ
          have h3 := isPolyDeg_mul m (d₁ := d₁) (d₂ := d₂') (by omega) hP h1
          exact (show d₁ + d₂' = m by omega) ▸ h3
    rw [hm]
    intro h x
    -- Move `h 0` innermost using `diffFin_comp_equiv` or direct commutation.
    have hrec : ∀ (k : ℕ) (g : Fin k → V) (u : V) (f : V → R),
        diff1 u (diffFin k g f) = diffFin k g (diff1 u f) := by
      intro k g u f
      induction k with
      | zero => rfl
      | succ k ih => simp only [diffFin, ← ih]; exact diff1_comm _ _ _
    change diff1 (h 0) (diffFin (m + 1) (fun i => h i.succ) (fun x => P x * Q x)) x = 0
    rw [hrec]
    exact hstep (h 0) (fun i => h i.succ) x

lemma isPolyDeg_linear {V R : Type*} [AddCommGroup V] [CommRing R] [Module R V]
    (L : V →ₗ[R] R) : IsPolyDeg 1 L := by
  intro h x
  simp only [diffFin, diff1, map_add]
  ring

lemma isPolyDeg_comp_linear {V W R : Type*} [AddCommGroup V] [AddCommGroup W] [CommRing R]
    [Module R V] [Module R W] {d : ℕ} (φ : V →ₗ[R] W) {P : W → R} (hP : IsPolyDeg d P) :
    IsPolyDeg d (fun x => P (φ x)) := by
  have hdiff : ∀ (k : ℕ) (h : Fin k → V) (f : W → R) (x : V),
      diffFin k h (fun y => f (φ y)) x = diffFin k (fun i => φ (h i)) f (φ x) := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro h f x
      simp only [diffFin, diff1]
      rw [ih (fun i => h i.succ) f (x + h 0), ih (fun i => h i.succ) f x, map_add]
  intro h x
  rw [hdiff]
  exact hP (fun i => φ (h i)) (φ x)

/-- Evaluating an `MvPolynomial` of `totalDegree ≤ d` gives a function satisfying `IsPolyDeg d`. -/
lemma isPolyDeg_mvPolynomial_eval {R ι : Type*} [CommRing R]
    (ψ : MvPolynomial ι R) : IsPolyDeg ψ.totalDegree (fun x : ι → R => MvPolynomial.eval x ψ) := by
  have hmon : ∀ (s : ι →₀ ℕ) (c : R),
      IsPolyDeg (s.sum fun _ k => k) (fun x : ι → R => c * ∏ i ∈ s.support, (x i) ^ (s i)) := by
    intro s c
    refine isPolyDeg_smul c ?_
    induction s using Finsupp.induction with
    | zero => simpa using isPolyDeg_const 0 (1 : R)
    | single_add a k s ha hk ih =>
      have hsum : (Finsupp.single a k + s).sum (fun _ n => n) = k + s.sum (fun _ n => n) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      have hprod : ∀ x : ι → R,
          ∏ i ∈ (Finsupp.single a k + s).support, (x i) ^ ((Finsupp.single a k + s) i) =
          (x a) ^ k * ∏ i ∈ s.support, (x i) ^ (s i) := by
        intro x
        have hsupp : (Finsupp.single a k + s).support = insert a s.support := by
          ext i
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
          by_cases hia : i = a
          · subst hia
            have hs0 : s i = 0 := Finsupp.notMem_support_iff.mp ha
            simp [hs0, hk]
          · simp [hia]
        rw [hsupp, Finset.prod_insert ha]
        have hs0 : s a = 0 := Finsupp.notMem_support_iff.mp ha
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hs0, add_zero]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [Finsupp.single_eq_of_ne hia]
      rw [hsum]
      simp_rw [hprod]
      have hpow : ∀ m : ℕ, IsPolyDeg m (fun x : ι → R => (x a) ^ m) := by
        intro m
        induction m with
        | zero => simpa using isPolyDeg_const 0 (1 : R)
        | succ m ihm =>
          have hlin : IsPolyDeg 1 (fun x : ι → R => x a) :=
            isPolyDeg_linear (LinearMap.proj (R := R) (φ := fun _ : ι => R) a)
          have hmul := isPolyDeg_mul (m + 1) rfl ihm hlin
          simpa [pow_succ] using hmul
      exact isPolyDeg_mul (k + s.sum fun _ n => n) rfl (hpow k) ih
  have heval : (fun x : ι → R => MvPolynomial.eval x ψ) =
      fun x => ∑ s ∈ ψ.support, ψ.coeff s * ∏ i ∈ s.support, (x i) ^ (s i) := by
    ext x
    rw [MvPolynomial.eval_eq]
  rw [heval]
  refine isPolyDeg_sum ψ.support _ fun s hs => ?_
  have hle : (s.sum fun _ k => k) ≤ ψ.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : ι →₀ ℕ => s.sum fun _ e => e) hs
  exact isPolyDeg_mono hle (hmon s (ψ.coeff s))

/-! ### Part 3: Symmetric polarization `polyPolar` and `d`-linearity -/

/-- Polarization of a degree-`≤ d` function `P : V → R`: `polyPolar d P h = diffFin d h P 0`. -/
def polyPolar {V R : Type*} [AddCommGroup V] [AddCommGroup R] (d : ℕ) (P : V → R)
    (h : Fin d → V) : R :=
  diffFin d h P 0

lemma diffFin_eq_polyPolar {V R : Type*} [AddCommGroup V] [AddCommGroup R] {d : ℕ} {P : V → R}
    (hP : IsPolyDeg d P) (h : Fin d → V) (x : V) :
    diffFin d h P x = polyPolar d P h := by
  have h0 : diffFin (d + 1) (Fin.cons x h) P 0 = 0 := hP (Fin.cons x h) 0
  simp only [diffFin, diff1, zero_add, Fin.cons_zero, Fin.cons_succ] at h0
  exact sub_eq_zero.mp h0

lemma polyPolar_symm {V R : Type*} [AddCommGroup V] [CommRing R] (d : ℕ) (P : V → R)
    (σ : Equiv.Perm (Fin d)) (h : Fin d → V) :
    polyPolar d P (h ∘ σ) = polyPolar d P h := by
  simp only [polyPolar]
  exact congrFun (diffFin_comp_equiv d σ h P) 0

/-- `polyPolar d P` is additive in every coordinate `i : Fin d`. -/
lemma polyPolar_add_coord {V R : Type*} [AddCommGroup V] [CommRing R] {d : ℕ} {P : V → R}
    (hP : IsPolyDeg d P) (h : Fin d → V) (i : Fin d) (u v : V) :
    polyPolar d P (Function.update h i (u + v)) =
      polyPolar d P (Function.update h i u) + polyPolar d P (Function.update h i v) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    -- Move coordinate `i` to `0` using `Equiv.swap 0 i`.
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i
    have hmove : ∀ w : V,
        polyPolar (d + 1) P (Function.update h i w) =
          polyPolar (d + 1) P (Fin.cons w (fun j => (h ∘ σ) j.succ)) := by
      intro w
      rw [← polyPolar_symm (d + 1) P σ (Function.update h i w)]
      congr 1; ext a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [σ]
      · have hne : σ j.succ ≠ i := by
          intro heq
          have := σ.injective (heq.trans (Equiv.swap_apply_left 0 i).symm)
          exact Fin.succ_ne_zero j this
        simp [Function.update_of_ne hne]
    rw [hmove (u + v), hmove u, hmove v]
    let g := diffFin d (fun j => (h ∘ σ) j.succ) P
    have hg_deg : IsPolyDeg 0 (diff1 v g) := by
      -- `diff1 v g` is constant because `IsPolyDeg (d + 1) P`!
      intro h1 x
      have hcons : diffFin 1 h1 (diff1 v g) x =
          diffFin (d + 2) (Fin.cons (h1 0) (Fin.cons v (fun j => (h ∘ σ) j.succ))) P x := by
        simp [diffFin, g]
      rw [hcons]; exact hP _ x
    have hconst : diff1 v g u = diff1 v g 0 := by
      obtain ⟨c, hc⟩ := (isPolyDeg_zero_iff _).mp hg_deg
      rw [hc u, hc 0]
    simp only [polyPolar, diffFin, Fin.cons_zero, Fin.cons_succ]
    change diff1 (u + v) g 0 = diff1 u g 0 + diff1 v g 0
    have hsplit : diff1 (u + v) g 0 = diff1 v g u + diff1 u g 0 := by
      simp only [diff1, zero_add]; abel
    rw [hsplit, hconst, add_comm]

/-- `polyPolar d P` is `ZMod p`-multilinear in every coordinate `i : Fin d`. -/
lemma polyPolar_smul_coord {p d : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] {P : V → ZMod p} (hP : IsPolyDeg d P)
    (h : Fin d → V) (i : Fin d) (c : ZMod p) (u : V) :
    polyPolar d P (Function.update h i (c • u)) =
      c * polyPolar d P (Function.update h i u) := by
  have hnat : ∀ n : ℕ,
      polyPolar d P (Function.update h i (n • u)) =
        (n : ZMod p) * polyPolar d P (Function.update h i u) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_smul, Nat.cast_zero, zero_mul, polyPolar]
      have := congrFun (diffFin_eq_zero_of_zero d (Function.update h i 0) i (by simp) P) 0
      simpa using this
    | succ n ih =>
      rw [succ_nsmul, polyPolar_add_coord hP h i (n • u) u, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
  rw [hc, Nat.cast_smul_eq_nsmul]
  exact hnat c.val

/-- Multilinear expansion of `polyPolar d P (fun _ => x + h)`. -/
lemma polyPolar_diag_diffFin {V R : Type*} [AddCommGroup V] [CommRing R] {d : ℕ}
    (T : (Fin d → V) → R)
    (hadd : ∀ (h : Fin d → V) (i : Fin d) (u v : V),
      T (Function.update h i (u + v)) =
        T (Function.update h i u) + T (Function.update h i v))
    (hzero : ∀ (h : Fin d → V) (i : Fin d), h i = 0 → T h = 0)
    (hsymm : ∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h)
    (h : Fin d → V) (x : V) :
    diffFin d h (fun y => T (fun _ => y)) x = (d.factorial : R) * T h := by
  -- Expand `T (fun _ => x + ∑ j ∈ S, h j)` into sum over `f : Fin d → Option (Fin d)`.
  -- Better: expand `T (fun a => ∑ j ∈ S, h j)` using multilinearity over `Fin (d + 1)` with `h_ext = Fin.cons x h`!
  let hExt : Fin (d + 1) → V := Fin.cons x h
  have hexpand_sum : ∀ (s : Finset (Fin (d + 1))),
      T (fun _ => ∑ a ∈ s, hExt a) =
        ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => s), T (fun i => hExt (φ i)) := by
    intro s
    -- Prove generally for `k` coordinates fixed to sums over `s` and the rest arbitrary.
    have hgen : ∀ (k : ℕ) (hk : k ≤ d) (g : Fin d → V),
        T (fun i => if i.1 < k then ∑ a ∈ s, hExt a else g i) =
          ∑ φ ∈ Fintype.piFinset (fun i : Fin k => s),
            T (fun i => if hi : i.1 < k then hExt (φ ⟨i.1, hi⟩) else g i) := by
      intro k
      induction k with
      | zero =>
        intro _ g
        have h1 : (Fintype.piFinset (fun _ : Fin 0 => s)) = {Fin.elim0} := by
          ext φ; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
          constructor
          · intro _; ext i; exact Fin.elim0 i
          · intro _ i; exact Fin.elim0 i
        rw [h1, Finset.sum_singleton]
        congr 1
      | succ k ih =>
        intro hk g
        let idx : Fin d := ⟨k, hk⟩
        have hpeel : ∀ (t : Finset (Fin (d + 1))) (g0 : Fin d → V),
            T (Function.update g0 idx (∑ a ∈ t, hExt a)) =
              ∑ a ∈ t, T (Function.update g0 idx (hExt a)) := by
          intro t g0
          induction t using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            exact hzero _ idx (by simp)
          | insert a t ha iht =>
            rw [Finset.sum_insert ha, hadd g0 idx (hExt a) (∑ b ∈ t, hExt b), iht,
              Finset.sum_insert ha]
        have hrewrite : (fun i : Fin d => if i.1 < k + 1 then ∑ a ∈ s, hExt a else g i) =
            Function.update (fun i : Fin d => if i.1 < k then ∑ a ∈ s, hExt a else g i)
              idx (∑ a ∈ s, hExt a) := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [idx]
          · rw [Function.update_of_ne hi]
            have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
            by_cases hlt : i.1 < k
            · have hlt1 : i.1 < k + 1 := by omega
              simp [hlt, hlt1]
            · have hlt1 : ¬ i.1 < k + 1 := by omega
              simp [hlt, hlt1]
        rw [hrewrite, hpeel s _]
        -- Apply `ih` to each term `a ∈ s`.
        have hterm : ∀ a ∈ s,
            T (Function.update (fun i : Fin d => if i.1 < k then ∑ b ∈ s, hExt b else g i)
                idx (hExt a)) =
            ∑ φ ∈ Fintype.piFinset (fun _ : Fin k => s),
              T (fun i => if hi : i.1 < k + 1 then
                hExt (if hi' : i.1 < k then φ ⟨i.1, hi'⟩ else a) else g i) := by
          intro a _
          let g' : Fin d → V := Function.update g idx (hExt a)
          have h1 : Function.update (fun i : Fin d => if i.1 < k then ∑ b ∈ s, hExt b else g i)
              idx (hExt a) = fun i => if i.1 < k then ∑ b ∈ s, hExt b else g' i := by
            ext i
            by_cases hi : i = idx
            · subst hi; simp [idx, g']
            · simp [g', Function.update_of_ne hi]
          rw [h1, ih (by omega) g']
          refine Finset.sum_congr rfl fun φ _ => ?_
          congr 1; ext i
          by_cases hlt : i.1 < k
          · have hlt1 : i.1 < k + 1 := by omega
            simp [hlt, hlt1]
          · by_cases hi : i = idx
            · subst hi; simp [idx, g']
            · have hlt1 : ¬ i.1 < k + 1 := by
                have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
                omega
              simp [hlt, hlt1, g', Function.update_of_ne hi]
        rw [Finset.sum_congr rfl hterm]
        -- Recombine `a ∈ s` and `φ : Fin k → s` into `Fin (k + 1) → s`.
        rw [← Finset.sum_product']
        refine Finset.sum_nbij (fun p : Fin (d + 1) × (Fin k → Fin (d + 1)) =>
            fun j : Fin (k + 1) => if hj : j.1 < k then p.2 ⟨j.1, hj⟩ else p.1) ?_ ?_ ?_ ?_
        · rintro ⟨a, φ⟩ hp
          rw [Finset.mem_product] at hp
          rw [Fintype.mem_piFinset]
          intro j; split_ifs
          · exact Fintype.mem_piFinset.mp hp.2 _
          · exact hp.1
        · rintro ⟨a1, φ1⟩ _ ⟨a2, φ2⟩ _ heq
          have ha : a1 = a2 := by
            have := congrFun heq ⟨k, Nat.lt_succ_self k⟩
            simpa using this
          have hφ : φ1 = φ2 := by
            funext j
            have := congrFun heq ⟨j.1, by omega⟩
            simpa [j.2] using this
          exact Prod.ext ha hφ
        · intro ψ hψ
          have hψ' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hψ)
          refine ⟨(ψ ⟨k, Nat.lt_succ_self k⟩, fun j => ψ ⟨j.1, by omega⟩),
            Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hψ' _, Fintype.mem_piFinset.mpr fun j => hψ' _⟩), ?_⟩
          ext j
          by_cases hj : j.1 < k
          · simp [hj]
          · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by
              have hjlt : j.1 < k + 1 := j.2
              show j.1 = k; omega)
            subst hjk; simp
        · rintro ⟨a, φ⟩ _; rfl
    have h0 := hgen d le_rfl (fun _ => 0)
    have hlhs : (fun i : Fin d => if i.1 < d then ∑ a ∈ s, hExt a else (0 : V)) =
        fun _ => ∑ a ∈ s, hExt a := by ext i; simp [i.2]
    have hrhs : ∀ φ : Fin d → Fin (d + 1),
        (fun i : Fin d => if hi : i.1 < d then hExt (φ ⟨i.1, hi⟩) else (0 : V)) =
        fun i => hExt (φ i) := by intro φ; ext i; simp [i.2]
    rw [hlhs] at h0
    simpa [hrhs] using h0
  rw [diffFin_eq_sum_subsets]
  -- Rewrite `x + ∑ i ∈ S, h i = ∑ a ∈ insert 0 (S.map Fin.succ), hExt a`.
  have hpt : ∀ S : Finset (Fin d),
      T (fun _ => x + ∑ i ∈ S, h i) =
        ∑ φ : Fin d → Fin (d + 1),
          (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
           then T (fun i => hExt (φ i)) else 0) := by
    intro S
    let s : Finset (Fin (d + 1)) := insert 0 (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
    have hnot0 : (0 : Fin (d + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective d⟩ := by
      simp [Fin.succ_ne_zero]
    have hsum_eq : ∑ a ∈ s, hExt a = x + ∑ i ∈ S, h i := by
      simp [s, hExt, Finset.sum_insert hnot0]
    rw [← hsum_eq, hexpand_sum s]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext φ; simp [Fintype.mem_piFinset, s]
  simp_rw [hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- For each `φ : Fin d → Fin (d + 1)`:
  -- `∑_S (-1)^(d - |S|) * (if ∀ i, φ i ∈ insert 0 (S.map succ) then T(...) else 0)`:
  -- If `φ` hits `0` OR is not surjective onto `Fin.succ '' Fin d`, there is some `j : Fin d` never hit by `φ`,
  -- so toggling `j ∈ S` cancels the sum to `0`!
  -- Only bijections `φ = Fin.succ ∘ σ` (`σ ∈ Perm (Fin d)`) survive (with `S = univ`, sign `+1`), giving `d! * T h`!
  have hphi : ∀ φ : Fin d → Fin (d + 1),
      ∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) *
        (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
         then T (fun i => hExt (φ i)) else 0) =
      if ∃ σ : Equiv.Perm (Fin d), ∀ i, φ i = (σ i).succ then T h else 0 := by
    intro φ
    by_cases hbij : ∃ σ : Equiv.Perm (Fin d), ∀ i, φ i = (σ i).succ
    · simp only [hbij, ↓reduceIte]
      obtain ⟨σ, hσ⟩ := hbij
      have hcond : ∀ S : Finset (Fin d),
          (∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)) ↔
          S = Finset.univ := by
        intro S
        constructor
        · intro hall
          ext j
          simp only [Finset.mem_univ, iff_true]
          have hmem := hall (σ.symm j)
          rw [hσ (σ.symm j), Equiv.apply_symm_apply] at hmem
          simp [Fin.succ_ne_zero] at hmem
          exact hmem
        · rintro rfl i
          rw [hσ i]; simp
      have hsum_single : ∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) *
          (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
           then T (fun i => hExt (φ i)) else 0) =
          T (fun i => hExt (φ i)) := by
        have h1 : ∀ S : Finset (Fin d),
            (-1 : R) ^ (d - S.card) *
              (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
               then T (fun i => hExt (φ i)) else 0) =
            if S = Finset.univ then T (fun i => hExt (φ i)) else 0 := by
          intro S
          by_cases hS : S = Finset.univ
          · have hall := (hcond S).mpr hS
            subst hS
            simp [hall]
          · have hnot := mt (hcond S).mp hS
            simp only [hnot, hS, ↓reduceIte, mul_zero]
        simp_rw [h1]; simp
      rw [hsum_single]
      have harg : (fun i => hExt (φ i)) = h ∘ σ := by ext i; simp [hσ i, hExt]
      rw [harg, hsymm σ h]
    · simp only [hbij, ↓reduceIte]
      obtain ⟨j0, hj0⟩ : ∃ j0 : Fin d, ∀ i : Fin d, φ i ≠ j0.succ := by
        by_contra hall; push Not at hall
        choose pre hpre using hall
        have hpre_inj : Function.Injective pre := by
          intro j1 j2 heq
          have h1 := hpre j1
          rw [heq, hpre j2] at h1
          exact Fin.succ_injective d h1.symm
        let e : Equiv.Perm (Fin d) := (Equiv.ofBijective pre (Finite.injective_iff_bijective.mp hpre_inj)).symm
        apply hbij
        refine ⟨e, fun i => ?_⟩
        have h1 := hpre (e i)
        have h2 : pre (e i) = i := by
          change (Equiv.ofBijective pre (Finite.injective_iff_bijective.mp hpre_inj)) (e i) = i
          exact Equiv.apply_symm_apply _ i
        rw [h2] at h1
        exact h1
      let toggle : Finset (Fin d) → Finset (Fin d) := fun S =>
        if j0 ∈ S then S.erase j0 else insert j0 S
      have htoggle_inv : Function.Involutive toggle := by
        intro S
        by_cases h : j0 ∈ S
        · simp [toggle, h, Finset.insert_erase h]
        · simp [toggle, h, Finset.erase_insert h]
      have hcond_inv : ∀ S : Finset (Fin d),
          (∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) ((toggle S).map ⟨Fin.succ, Fin.succ_injective d⟩)) ↔
          (∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)) := by
        intro S
        refine forall_congr' fun i => ?_
        have hne : φ i ≠ j0.succ := hj0 i
        by_cases h : j0 ∈ S
        · simp only [toggle, h, ↓reduceIte, Finset.mem_insert, Finset.mem_map, Finset.mem_erase,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro (h0 | ⟨k, ⟨_, hkS⟩, hk⟩)
            · left; exact h0
            · right; exact ⟨k, hkS, hk⟩
          · rintro (h0 | ⟨k, hkS, hk⟩)
            · left; exact h0
            · right; exact ⟨k, ⟨fun hkj => hne (by rw [← hk, hkj]), hkS⟩, hk⟩
        · simp only [toggle, h, ↓reduceIte, Finset.mem_insert, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro (h0 | ⟨k, (rfl | hkS), hk⟩)
            · left; exact h0
            · exact absurd hk.symm hne
            · right; exact ⟨k, hkS, hk⟩
          · rintro (h0 | ⟨k, hkS, hk⟩)
            · left; exact h0
            · right; exact ⟨k, Or.inr hkS, hk⟩
      have hsign_flip : ∀ S : Finset (Fin d),
          (-1 : R) ^ (d - (toggle S).card) = -((-1 : R) ^ (d - S.card)) := by
        intro S
        have hle : S.card ≤ d := by simpa using Finset.card_le_univ S
        by_cases h : j0 ∈ S
        · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j0, h⟩
          have hc : (toggle S).card = S.card - 1 := by simp [toggle, h, Finset.card_erase_of_mem h]
          have hsub : d - (S.card - 1) = (d - S.card) + 1 := by omega
          rw [hc, hsub, pow_succ]; ring
        · have hlt : S.card < d := by
            have hne_u : S ≠ Finset.univ := fun heq => h (by rw [heq]; exact Finset.mem_univ j0)
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
            simpa using this
          have hc : (toggle S).card = S.card + 1 := by simp [toggle, h, Finset.card_insert_of_notMem h]
          have hsub : d - S.card = (d - (S.card + 1)) + 1 := by omega
          rw [hc, hsub, pow_succ]; ring
      -- Split `univ` into `j0 ∈ S` and `j0 ∉ S` to avoid dividing by 2 (works in ANY `CommRing R`!).
      let S_in := (Finset.univ : Finset (Finset (Fin d))).filter (fun S => j0 ∈ S)
      let S_out := (Finset.univ : Finset (Finset (Fin d))).filter (fun S => j0 ∉ S)
      have hsplit : ∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) *
          (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
           then T (fun i => hExt (φ i)) else 0) =
          (∑ S ∈ S_in, (-1 : R) ^ (d - S.card) *
            (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
             then T (fun i => hExt (φ i)) else 0)) +
          (∑ S ∈ S_out, (-1 : R) ^ (d - S.card) *
            (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
             then T (fun i => hExt (φ i)) else 0)) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => j0 ∈ S) _).symm
      rw [hsplit]
      have hpair : ∑ S ∈ S_in, (-1 : R) ^ (d - S.card) *
          (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
           then T (fun i => hExt (φ i)) else 0) =
          -∑ S ∈ S_out, (-1 : R) ^ (d - S.card) *
          (if ∀ i : Fin d, φ i ∈ insert (0 : Fin (d + 1)) (S.map ⟨Fin.succ, Fin.succ_injective d⟩)
           then T (fun i => hExt (φ i)) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij toggle ?_ ?_ ?_ ?_
        · intro S hS
          have hj : j0 ∈ S := (Finset.mem_filter.mp hS).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [toggle, hj]⟩
        · intro S1 _ S2 _ heq; exact htoggle_inv.injective heq
        · intro S hS
          have hj : j0 ∉ S := (Finset.mem_filter.mp hS).2
          refine ⟨toggle S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [toggle, hj]⟩,
            htoggle_inv S⟩
        · intro S _
          rw [hsign_flip S, if_congr (hcond_inv S) rfl rfl]
          ring
      rw [hpair, neg_add_cancel]
  simp_rw [hphi]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Count `{φ : Fin d → Fin (d + 1) | ∃ σ : Perm (Fin d), ∀ i, φ i = (σ i).succ} = d!`.
  have hcard : (Finset.univ.filter fun φ : Fin d → Fin (d + 1) =>
      ∃ σ : Equiv.Perm (Fin d), ∀ i, φ i = (σ i).succ).card = d.factorial := by
    have heq : Finset.univ.filter (fun φ : Fin d → Fin (d + 1) =>
        ∃ σ : Equiv.Perm (Fin d), ∀ i, φ i = (σ i).succ) =
        Finset.univ.image (fun σ : Equiv.Perm (Fin d) => fun i => (σ i).succ) := by
      ext φ; simp [funext_iff, eq_comm]
    rw [heq, Finset.card_image_of_injective]
    · simp [Fintype.card_perm]
    · intro σ1 σ2 h
      ext i
      exact congrArg Fin.val (Fin.succ_injective d (congrFun h i))
  rw [hcard]

/-- For `d < p` and `IsPolyDeg d P`, `P - (d!)⁻¹ • (fun x => polyPolar d P (fun _ => x))` has
`IsPolyDeg (d - 1)` (i.e. `d! * P(x)` and `polyPolar d P (fun _ => x)` have the same degree-`d` part). -/
lemma isPolyDeg_sub_polar_diag {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (_hdp : d < p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {P : V → ZMod p} (hP : IsPolyDeg d P) :
    IsPolyDeg (d - 1) (fun x => (d.factorial : ZMod p) * P x - polyPolar d P (fun _ => x)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  intro h x
  change diffFin (d' + 1) h (fun x => ((d' + 1).factorial : ZMod p) * P x - polyPolar (d' + 1) P (fun _ => x)) x = 0
  rw [diffFin_sub, diffFin_smul]
  dsimp only
  rw [diffFin_eq_polyPolar hP]
  have hdiag := polyPolar_diag_diffFin (polyPolar (d' + 1) P)
    (polyPolar_add_coord hP)
    (fun g i hi => by
      simp only [polyPolar]
      exact congrFun (diffFin_eq_zero_of_zero (d' + 1) g i hi P) 0)
    (polyPolar_symm (d' + 1) P) h x
  rw [hdiag, sub_self]

/-! ### Part 4: Bias, Weyl differencing, and Lovett's `mbias ≥ p^{-prank}` bound -/

/-- Bias of a `d`-linear form `T : (Fin d → V) → ZMod p`. -/
def formBias {p d : ℕ} [NeZero p] {V : Type*} [Fintype V] (T : (Fin d → V) → ZMod p) : ℝ :=
  (((Fintype.card V : ℂ) ^ d)⁻¹ * ∑ h : Fin d → V, eChar (T h)).re

/-- Bias of the degree-`d` polarization of `P`. -/
def polyBias {p : ℕ} [NeZero p] (d : ℕ) {V : Type*} [AddCommGroup V] [Fintype V] (P : V → ZMod p) : ℝ :=
  formBias (polyPolar d P)

/-- Multilinear bias of a `d`-linear form on a product `∀ j : Fin d, U j`. -/
def mbias {p d : ℕ} [NeZero p] {U : Fin d → Type*} [∀ j, Fintype (U j)]
    (M : (∀ j : Fin d, U j) → ZMod p) : ℝ :=
  ((Fintype.card (∀ j : Fin d, U j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin d, U j, eChar (M u)).re

lemma mbias_eq_ofReal {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {U : Fin d → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module (ZMod p) (U j)] [∀ j, Fintype (U j)]
    (M : (∀ j : Fin d, U j) → ZMod p)
    (hlin : ∀ (u : ∀ j : Fin d, U j) (j : Fin d),
      IsLinearMap (ZMod p) (fun v : U j => M (Function.update u j v))) :
    ((Fintype.card (∀ j : Fin d, U j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin d, U j, eChar (M u)) =
      (mbias M : ℂ) ∧ 0 ≤ mbias M ∧ mbias M ≤ 1 := by
  let j0 : Fin d := ⟨0, hd⟩
  let Rest := ∀ j : {j : Fin d // j ≠ j0}, U j.1
  let e : (∀ j : Fin d, U j) ≃ U j0 × Rest :=
    { toFun := fun u => (u j0, fun j => u j.1)
      invFun := fun p j => if h : j = j0 then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun u => by
        ext j; by_cases h : j = j0
        · subst h; rfl
        · simp [h]
      right_inv := fun ⟨v, r⟩ => by
        ext
        · simp
        · rename_i j; simp [j.2] }
  have hsum : ∑ u : ∀ j : Fin d, U j, eChar (M u) =
      ∑ r : Rest, ∑ v : U j0, eChar (M (e.symm (v, r))) := by
    rw [← Equiv.sum_comp e.symm (fun u => eChar (M u)), Fintype.sum_prod_type_right]
  have hinner : ∀ r : Rest, ∃ c : ℕ, (c = Fintype.card (U j0) ∨ c = 0) ∧
      ∑ v : U j0, eChar (M (e.symm (v, r))) = (c : ℂ) := by
    intro r
    let u0 : ∀ j : Fin d, U j := e.symm (0, r)
    have hupd : ∀ v : U j0, e.symm (v, r) = Function.update u0 j0 v := by
      intro v; ext j
      by_cases hj : j = j0
      · subst hj; simp [e, u0]
      · simp [e, u0, hj]
    let L : U j0 →ₗ[ZMod p] ZMod p := (hlin u0 j0).mk'
    have hL : ∀ v : U j0, M (e.symm (v, r)) = L v := fun v => by rw [hupd v]; rfl
    simp_rw [hL]
    rw [sum_eChar_linear L]
    by_cases h0 : L = 0
    · exact ⟨Fintype.card (U j0), Or.inl rfl, by simp [h0]⟩
    · exact ⟨0, Or.inr rfl, by simp [h0]⟩
  choose c hc_or hc_eq using hinner
  have hsum_nat : ∑ u : ∀ j : Fin d, U j, eChar (M u) = ((∑ r : Rest, c r : ℕ) : ℂ) := by
    rw [hsum]; simp_rw [hc_eq]; push_cast; rfl
  have hcard_pos : (0 : ℝ) < (Fintype.card (∀ j : Fin d, U j) : ℝ) := by
    have : Nonempty (∀ j : Fin d, U j) := ⟨fun _ => 0⟩
    exact_mod_cast Fintype.card_pos
  have hreal : ((Fintype.card (∀ j : Fin d, U j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin d, U j, eChar (M u)) =
      (((Fintype.card (∀ j : Fin d, U j) : ℝ)⁻¹ * (∑ r : Rest, c r : ℕ) : ℝ) : ℂ) := by
    rw [hsum_nat]; push_cast; rfl
  have hre : mbias M = (Fintype.card (∀ j : Fin d, U j) : ℝ)⁻¹ * (∑ r : Rest, c r : ℕ) := by
    simp only [mbias, hreal, Complex.ofReal_re]
  have hle_card : ∑ r : Rest, c r ≤ Fintype.card (∀ j : Fin d, U j) := by
    have h1 : ∑ r : Rest, c r ≤ ∑ _r : Rest, Fintype.card (U j0) :=
      Finset.sum_le_sum fun r _ => by rcases hc_or r with h | h <;> omega
    have h2 : Fintype.card (∀ j : Fin d, U j) = Fintype.card (U j0) * Fintype.card Rest := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    rw [h2, mul_comm]; exact h1
  refine ⟨by rw [hreal, hre], by rw [hre]; positivity, ?_⟩
  rw [hre, inv_mul_le_iff₀ hcard_pos, mul_one]
  exact_mod_cast hle_card

lemma formBias_eq_ofReal {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {P : V → ZMod p} (hP : IsPolyDeg d P) :
    (((Fintype.card V : ℂ) ^ d)⁻¹ * ∑ h : Fin d → V, eChar (polyPolar d P h)) =
      (polyBias d P : ℂ) ∧ 0 ≤ polyBias d P ∧ polyBias d P ≤ 1 := by
  have hcard : Fintype.card (∀ _ : Fin d, V) = Fintype.card V ^ d := by simp
  have hlin : ∀ (u : Fin d → V) (j : Fin d),
      IsLinearMap (ZMod p) (fun v : V => polyPolar d P (Function.update u j v)) := fun u j =>
    { map_add := fun x y => polyPolar_add_coord hP u j x y
      map_smul := fun c x => polyPolar_smul_coord hP u j c x }
  have h := mbias_eq_ofReal hd (U := fun _ : Fin d => V) (polyPolar d P) hlin
  have hmb : mbias (U := fun _ : Fin d => V) (polyPolar d P) = polyBias d P := by
    simp only [mbias, polyBias, formBias, hcard, Nat.cast_pow]
  rw [hcard, Nat.cast_pow, hmb] at h
  exact h

/-- One-step Cauchy–Schwarz Weyl differencing along a subgroup / subspace `W` via a linear map
`ι : W →+ G`. -/
lemma weyl_step {p : ℕ} [NeZero p] {G W : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup W] [Fintype W]
    (ι : W →+ G) (f : G → ZMod p) :
    ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (f x)‖ ^ 2 ≤
      ((Fintype.card W : ℂ)⁻¹ * ∑ u : W, (Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, eChar (diff1 (ι u) f x)).re := by
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩; exact_mod_cast Fintype.card_pos
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by
    have : Nonempty W := ⟨0⟩; exact_mod_cast Fintype.card_pos
  have havg : (Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (f x) =
      (Fintype.card G : ℂ)⁻¹ * ∑ x : G, ((Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))) := by
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hshift : ∀ u : W, ∑ x : G, eChar (f (x + ι u)) = ∑ x : G, eChar (f x) :=
      fun u => Equiv.sum_comp (Equiv.addRight (ι u)) (fun x => eChar (f x))
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hW.ne'), one_mul]
  rw [havg]
  have htri : ‖(Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, ((Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u)))‖ ≤
      (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hcs : ((Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖) ^ 2 ≤
      (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
      (fun _ => (1 : ℝ)) (fun x => ‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    rw [mul_pow, inv_pow]
    have h2 : ((Fintype.card G : ℝ) ^ 2)⁻¹ * (∑ x : G, ‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖) ^ 2 ≤
        ((Fintype.card G : ℝ) ^ 2)⁻¹ * ((Fintype.card G : ℝ) *
          ∑ x : G, ‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ((Fintype.card G : ℝ) ^ 2)⁻¹ * (Fintype.card G : ℝ) = (Fintype.card G : ℝ)⁻¹ := by
      field_simp [hG.ne']
    rw [← mul_assoc, h3] at h2
    exact h2
  have hsq : ‖(Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, ((Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u)))‖ ^ 2 ≤
      (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖ ^ 2 :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
  have hexpand : (((Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card W : ℂ)⁻¹ * ∑ u : W, (Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, eChar (diff1 (ι u) f x) := by
    have hterm : ∀ x : G,
        ((‖(Fintype.card W : ℂ)⁻¹ * ∑ u : W, eChar (f (x + ι u))‖ ^ 2 : ℝ) : ℂ) =
        (Fintype.card W : ℂ)⁻¹ * (Fintype.card W : ℂ)⁻¹ *
          ∑ u1 : W, ∑ u2 : W, eChar (f (x + ι u2) - f (x + ι u1)) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      have h1 : ∀ u1 u2 : W, eChar (f (x + ι u2)) * (starRingEnd ℂ) (eChar (f (x + ι u1))) =
          eChar (f (x + ι u2) - f (x + ι u1)) := by
        intro u1 u2; rw [eChar_sub, Complex.star_def]
      calc ((Fintype.card W : ℂ)⁻¹ * ∑ u2 : W, eChar (f (x + ι u2))) *
            ((Fintype.card W : ℂ)⁻¹ * ∑ u1 : W, (starRingEnd ℂ) (eChar (f (x + ι u1))))
          = (Fintype.card W : ℂ)⁻¹ * (Fintype.card W : ℂ)⁻¹ *
            ((∑ u2 : W, eChar (f (x + ι u2))) * ∑ u1 : W, (starRingEnd ℂ) (eChar (f (x + ι u1)))) := by ring
        _ = (Fintype.card W : ℂ)⁻¹ * (Fintype.card W : ℂ)⁻¹ *
            ∑ u2 : W, ∑ u1 : W, eChar (f (x + ι u2) - f (x + ι u1)) := by
            congr 1; rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u1 _ => h1 u1 u2
        _ = _ := by rw [Finset.sum_comm]
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hchange : ∑ x : G, ∑ u1 : W, ∑ u2 : W, eChar (f (x + ι u2) - f (x + ι u1)) =
        (Fintype.card W : ℂ) * ∑ u : W, ∑ x : G, eChar (diff1 (ι u) f x) := by
      have h1 : ∀ (x : G) (u1 : W),
          ∑ u2 : W, eChar (f (x + ι u2) - f (x + ι u1)) =
          ∑ u : W, eChar (diff1 (ι u) f (x + ι u1)) := by
        intro x u1
        refine (Equiv.sum_comp (Equiv.addLeft u1) (fun u2 => eChar (f (x + ι u2) - f (x + ι u1)))).symm.trans ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        change eChar (f (x + ι (u1 + u)) - f (x + ι u1)) = eChar (f (x + ι u1 + ι u) - f (x + ι u1))
        rw [map_add, add_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ u1 : W, ∑ x : G, ∑ u : W, eChar (diff1 (ι u) f (x + ι u1)) =
          ∑ u : W, ∑ x : G, eChar (diff1 (ι u) f x) := by
        intro u1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ =>
          Equiv.sum_comp (Equiv.addRight (ι u1)) (fun x => eChar (diff1 (ι u) f x))
      simp_rw [h2]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hchange]
    simp_rw [← Finset.mul_sum]
    have hWne : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    field_simp [hWne]
  have hre := congrArg Complex.re hexpand
  simp only [Complex.ofReal_re] at hre
  linarith

/-- Iterated Weyl differencing along a sequence of additive maps `ι : ∀ j : Fin D, W j →+ G`
(stated for `D ≥ 1`, i.e., `D + 1`). -/
lemma weyl_iterated {p : ℕ} [NeZero p] {G : Type*} [AddCommGroup G] [Fintype G] :
    ∀ (D : ℕ) {W : Fin (D + 1) → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Fintype (W j)]
      (ι : ∀ j : Fin (D + 1), W j →+ G) (f : G → ZMod p),
      ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (f x)‖ ^ (2 ^ (D + 1)) ≤
        ((Fintype.card (∀ j : Fin (D + 1), W j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W j,
          (Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι j (u j)) f x)).re
  | 0, W, _, _, ι, f => by
    have hstep := weyl_step (ι 0) f
    let e : (∀ j : Fin 1, W j) ≃ W 0 :=
      { toFun := fun u => u 0
        invFun := fun v j => (Fin.eq_zero j).symm ▸ v
        left_inv := fun u => by ext j; cases Fin.eq_zero j; rfl
        right_inv := fun v => rfl }
    have hcard : Fintype.card (∀ j : Fin 1, W j) = Fintype.card (W 0) := Fintype.card_congr e
    have hsum : ∑ u : ∀ j : Fin 1, W j, (Fintype.card G : ℂ)⁻¹ *
          ∑ x : G, eChar (diffFin 1 (fun j => ι j (u j)) f x) =
        ∑ v : W 0, (Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diff1 (ι 0 v) f x) := by
      refine (Equiv.sum_comp e.symm _).symm.trans ?_
      refine Finset.sum_congr rfl fun v _ => rfl
    rw [hcard, hsum]
    simpa [pow_one] using hstep
  | D + 1, W, _, _, ι, f => by
    let W' : Fin (D + 1) → Type _ := fun j => W j.succ
    let ι' : ∀ j : Fin (D + 1), W' j →+ G := fun j => ι j.succ
    have hih := weyl_iterated D ι' f
    have hU_pos : (0 : ℝ) < (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ) := by
      have : Nonempty (∀ j : Fin (D + 1), W' j) := ⟨fun _ => 0⟩
      exact_mod_cast Fintype.card_pos
    have hre_le_norm :
        ((Fintype.card (∀ j : Fin (D + 1), W' j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          (Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι' j (u j)) f x)).re ≤
        (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι' j (u j)) f x)‖ := by
      calc _ ≤ ‖(Fintype.card (∀ j : Fin (D + 1), W' j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
            (Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι' j (u j)) f x)‖ :=
          Complex.re_le_norm _
        _ ≤ _ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have hcs : ((Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι' j (u j)) f x)‖) ^ 2 ≤
        (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι' j (u j)) f x)‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (∀ j : Fin (D + 1), W' j))
        (fun _ => (1 : ℝ)) (fun u => ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι' j (u j)) f x)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      rw [mul_pow, inv_pow]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ) ^ 2)⁻¹)
      have h3 : ((Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ) ^ 2)⁻¹ *
          (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ) =
          (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ := by
        field_simp [hU_pos.ne']
      rw [← mul_assoc, h3] at h2
      exact h2
    have hpow : ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (f x)‖ ^ (2 ^ (D + 2)) ≤
        (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι' j (u j)) f x)‖ ^ 2 := by
      have h2pow : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := by ring
      rw [h2pow, pow_mul]
      exact le_trans (pow_le_pow_left₀ (by positivity) (le_trans hih hre_le_norm) 2) hcs
    have hstep0 : (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 1) (fun j => ι' j (u j)) f x)‖ ^ 2 ≤
        (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          ((Fintype.card (W 0) : ℂ)⁻¹ * ∑ v : W 0, (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, eChar (diff1 (ι 0 v) (diffFin (D + 1) (fun j => ι' j (u j)) f) x)).re :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => weyl_step (ι 0) _) (by positivity)
    let e : (∀ j : Fin (D + 2), W j) ≃ W 0 × (∀ j : Fin (D + 1), W' j) :=
      { toFun := fun u => (u 0, fun j => u j.succ)
        invFun := fun p j => Fin.cases p.1 p.2 j
        left_inv := fun u => by ext j; refine Fin.cases rfl (fun _ => rfl) j
        right_inv := fun ⟨v, u⟩ => Prod.ext rfl (by ext j; rfl) }
    have hcard_e : Fintype.card (∀ j : Fin (D + 2), W j) =
        Fintype.card (W 0) * Fintype.card (∀ j : Fin (D + 1), W' j) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    have hre_eq :
        (Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          ((Fintype.card (W 0) : ℂ)⁻¹ * ∑ v : W 0, (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, eChar (diff1 (ι 0 v) (diffFin (D + 1) (fun j => ι' j (u j)) f) x)).re =
        ((Fintype.card (∀ j : Fin (D + 2), W j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin (D + 2), W j,
          (Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 2) (fun j => ι j (u j)) f x)).re := by
      have hc : (((Fintype.card (∀ j : Fin (D + 1), W' j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin (D + 1), W' j,
          (Fintype.card (W 0) : ℂ)⁻¹ * ∑ v : W 0, (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, eChar (diff1 (ι 0 v) (diffFin (D + 1) (fun j => ι' j (u j)) f) x))) =
          ((Fintype.card (∀ j : Fin (D + 2), W j) : ℂ)⁻¹ * ∑ u : ∀ j : Fin (D + 2), W j,
          (Fintype.card G : ℂ)⁻¹ * ∑ x : G, eChar (diffFin (D + 2) (fun j => ι j (u j)) f x)) := by
        rw [hcard_e, Nat.cast_mul, mul_inv,
          ← Equiv.sum_comp e.symm (fun u => (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, eChar (diffFin (D + 2) (fun j => ι j (u j)) f x)),
          Fintype.sum_prod_type_right]
        rw [mul_comm ((Fintype.card (W 0) : ℂ)⁻¹), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => rfl
      have hre := congrArg Complex.re hc
      have hcast : (Fintype.card (∀ j : Fin (D + 1), W' j) : ℂ)⁻¹ =
          (((Fintype.card (∀ j : Fin (D + 1), W' j) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum] at hre
      exact hre
    exact le_trans hpow (hre_eq ▸ hstep0)

/-! ### Part 5: 6-line Lovett lower bound `mbias M ≥ p^{-r}` for partition rank `≤ r` -/

/-- A `d`-linear form `M : (∀ j : Fin d, U j) → ZMod p` is multilinear if it is linear in every slot. -/
def IsMultilinear {p d : ℕ} {U : Fin d → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module (ZMod p) (U j)] (M : (∀ j : Fin d, U j) → ZMod p) : Prop :=
  ∀ (u : ∀ j : Fin d, U j) (j : Fin d),
    IsLinearMap (ZMod p) (fun v : U j => M (Function.update u j v))

/-- A `d`-linear form has partition rank `1` if it splits across a proper non-empty subset `I ⊂ Fin d`. -/
def IsPRankOne {p d : ℕ} {U : Fin d → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module (ZMod p) (U j)] (M : (∀ j : Fin d, U j) → ZMod p) : Prop :=
  ∃ (I : Finset (Fin d)), I.Nonempty ∧ I ≠ Finset.univ ∧
    ∃ (A : (∀ j : {j : Fin d // j ∈ I}, U j.1) → ZMod p)
      (B : (∀ j : {j : Fin d // j ∉ I}, U j.1) → ZMod p),
      (∀ u j, IsLinearMap (ZMod p) (fun v : U j.1 => A (Function.update u j v))) ∧
      (∀ u j, IsLinearMap (ZMod p) (fun v : U j.1 => B (Function.update u j v))) ∧
      ∀ u : ∀ j : Fin d, U j, M u = A (fun j => u j.1) * B (fun j => u j.1)

/-- `HasPRank r M`: `M` is a sum of at most `r` partition-rank-1 `d`-linear forms. -/
def HasPRank {p d : ℕ} {U : Fin d → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module (ZMod p) (U j)] (r : ℕ) (M : (∀ j : Fin d, U j) → ZMod p) : Prop :=
  ∃ (R : Fin r → (∀ j : Fin d, U j) → ZMod p),
    (∀ k, IsPRankOne (R k) ∨ R k = 0) ∧
    ∀ u, M u = ∑ k : Fin r, R k u

/-- Helper: any nonempty multilinear exponential sum over a finite product of `ZMod p`-modules
has non-negative real part. -/
private lemma multilinear_sum_re_nonneg {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module (ZMod p) (W j)] [∀ j, Fintype (W j)]
    (F : (∀ j : ι, W j) → ZMod p)
    (hF : ∀ u j, IsLinearMap (ZMod p) (fun v : W j => F (Function.update u j v))) :
    0 ≤ (∑ u : ∀ j : ι, W j, eChar (F u)).re := by
  obtain ⟨j0⟩ := ‹Nonempty ι›
  let Rest := ∀ j : {j : ι // j ≠ j0}, W j.1
  let e' : (∀ j : ι, W j) ≃ W j0 × Rest :=
    { toFun := fun u => (u j0, fun j => u j.1)
      invFun := fun p j => if h : j = j0 then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun u => by
        ext j; by_cases h : j = j0
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨v, r⟩ => by
        ext
        · simp
        · rename_i j; simp [j.2] }
  rw [← Equiv.sum_comp e'.symm (fun u => eChar (F u)), Fintype.sum_prod_type_right, Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  let u0 := e'.symm (0, r)
  have hupd : ∀ v : W j0, e'.symm (v, r) = Function.update u0 j0 v := by
    intro v; ext j; by_cases hj : j = j0
    · subst hj; simp [e', u0]
    · simp [e', u0, hj]
  let L : W j0 →ₗ[ZMod p] ZMod p := (hF u0 j0).mk'
  have hL : ∀ v : W j0, F (e'.symm (v, r)) = L v := fun v => by rw [hupd v]; rfl
  simp_rw [hL, sum_eChar_linear L]
  split_ifs <;> simp

/-- Lovett's 6-line step: adding a partition-rank-1 tensor drops `mbias` by at most a factor `1 / p`. -/
lemma mbias_add_prank_one_ge {p d : ℕ} [Fact p.Prime] (_hd : 1 ≤ d)
    {U : Fin d → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module (ZMod p) (U j)] [∀ j, Fintype (U j)]
    (T R : (∀ j : Fin d, U j) → ZMod p)
    (hT : IsMultilinear T) (hR : IsPRankOne R) :
    (p : ℝ)⁻¹ * mbias T ≤ mbias (fun u => T u + R u) := by
  obtain ⟨I, hI_ne, hI_nfull, A, B, hA_lin, hB_lin, hR_eq⟩ := hR
  have hIc_ne : ∃ j : Fin d, j ∉ I := by
    by_contra hall; push Not at hall
    exact hI_nfull (Finset.eq_univ_iff_forall.mpr hall)
  let UI := ∀ j : {j : Fin d // j ∈ I}, U j.1
  let UIc := ∀ j : {j : Fin d // j ∉ I}, U j.1
  let e : (∀ j : Fin d, U j) ≃ UI × UIc :=
    { toFun := fun u => (fun j => u j.1, fun j => u j.1)
      invFun := fun p j => if h : j ∈ I then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
      left_inv := fun u => by ext j; by_cases h : j ∈ I <;> simp [h]
      right_inv := fun ⟨a, b⟩ => by
        ext j
        · simp [j.2]
        · simp [j.2] }
  have hcard : Fintype.card (∀ j : Fin d, U j) = Fintype.card UI * Fintype.card UIc := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcardI_pos : (0 : ℝ) < (Fintype.card UI : ℝ) := by
    have : Nonempty UI := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_pos
  have hcardIc_pos : (0 : ℝ) < (Fintype.card UIc : ℝ) := by
    have : Nonempty UIc := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_pos
  have hstep1 : (∑ xI : UI, if A xI = 0 then (∑ xIc : UIc, eChar (T (e.symm (xI, xIc)))).re else 0) ≤
      (∑ u : ∀ j : Fin d, U j, eChar (T u + R u)).re := by
    rw [← Equiv.sum_comp e.symm (fun u => eChar (T u + R u)), Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_le_sum fun xI _ => ?_
    have hRe : ∀ xIc : UIc, R (e.symm (xI, xIc)) = A xI * B xIc := fun xIc => by
      rw [hR_eq]
      congr 1
      · congr 1; ext j; simp [e, j.2]
      · congr 1; ext j; simp [e, j.2]
    by_cases hA0 : A xI = 0
    · simp only [hA0, ↓reduceIte]
      refine le_of_eq (congrArg Complex.re (Finset.sum_congr rfl fun xIc _ => ?_))
      rw [hRe xIc, hA0, zero_mul, add_zero]
    · simp only [hA0, ↓reduceIte]
      have : Nonempty {j : Fin d // j ∉ I} := let ⟨j, hj⟩ := hIc_ne; ⟨⟨j, hj⟩⟩
      convert multilinear_sum_re_nonneg (fun xIc : UIc => T (e.symm (xI, xIc)) + R (e.symm (xI, xIc))) ?_
      intro xIc j
      have hT_j : IsLinearMap (ZMod p) (fun v : U j.1 => T (e.symm (xI, Function.update xIc j v))) := by
        have hupd : ∀ v : U j.1, e.symm (xI, Function.update xIc j v) =
            Function.update (e.symm (xI, xIc)) j.1 v := by
          intro v; ext k
          by_cases hk : k = j.1
          · subst hk; simp [e, j.2]
          · by_cases hkI : k ∈ I
            · simp [e, hkI, Function.update_of_ne hk]
            · have hne : (⟨k, hkI⟩ : {k : Fin d // k ∉ I}) ≠ j := fun h => hk (congrArg Subtype.val h)
              simp [e, hkI, Function.update_of_ne hk, Function.update_of_ne hne]
        simp_rw [hupd]
        exact hT (e.symm (xI, xIc)) j.1
      have hR_j : IsLinearMap (ZMod p) (fun v : U j.1 => R (e.symm (xI, Function.update xIc j v))) := by
        simp_rw [hRe]
        exact {
          map_add := fun x y => by rw [(hB_lin xIc j).map_add x y]; ring
          map_smul := fun c x => by rw [(hB_lin xIc j).map_smul c x]; simp only [smul_eq_mul]; ring }
      convert (show IsLinearMap (ZMod p) (fun v : U j.1 =>
          T (e.symm (xI, Function.update xIc j v)) + R (e.symm (xI, Function.update xIc j v))) from
        { map_add := fun x y => by
            have h1 := hT_j.map_add x y; have h2 := hR_j.map_add x y
            change T (e.symm (xI, Function.update xIc j (x + y))) = _ at h1
            change R (e.symm (xI, Function.update xIc j (x + y))) = _ at h2
            rw [h1, h2]; ring
          map_smul := fun c x => by
            have h1 := hT_j.map_smul c x; have h2 := hR_j.map_smul c x
            change T (e.symm (xI, Function.update xIc j (c • x))) = _ at h1
            change R (e.symm (xI, Function.update xIc j (c • x))) = _ at h2
            rw [h1, h2]; simp only [smul_eq_mul]; ring })
  have hstep2 : (p : ℝ)⁻¹ * (∑ u : ∀ j : Fin d, U j, eChar (T u)).re ≤
      ∑ xI : UI, if A xI = 0 then (∑ xIc : UIc, eChar (T (e.symm (xI, xIc)))).re else 0 := by
    have hind : ∀ xI : UI,
        (if A xI = 0 then (∑ xIc : UIc, eChar (T (e.symm (xI, xIc)))).re else 0) =
        (p : ℝ)⁻¹ * ∑ c : ZMod p,
          (∑ xIc : UIc, eChar (c * A xI + T (e.symm (xI, xIc)))).re := by
      intro xI
      have h1 : (p : ℂ)⁻¹ * ∑ c : ZMod p, ∑ xIc : UIc, eChar (c * A xI + T (e.symm (xI, xIc))) =
          if A xI = 0 then ∑ xIc : UIc, eChar (T (e.symm (xI, xIc))) else 0 := by
        have hswap : ∑ c : ZMod p, ∑ xIc : UIc, eChar (c * A xI + T (e.symm (xI, xIc))) =
            (∑ c : ZMod p, eChar (A xI * c)) * ∑ xIc : UIc, eChar (T (e.symm (xI, xIc))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun xIc _ => ?_
          rw [mul_comm (A xI) c, eChar_add]
        rw [hswap, sum_eChar_zmod (A xI)]
        have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
        split_ifs
        · rw [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
        · simp
      have hre := congrArg Complex.re h1
      have hpcast : (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hpcast, Complex.re_ofReal_mul, Complex.re_sum] at hre
      by_cases hA0 : A xI = 0
      · simp only [hA0, ↓reduceIte] at hre ⊢; exact hre.symm
      · simp only [hA0, ↓reduceIte, Complex.zero_re] at hre ⊢; exact hre.symm
    simp_rw [hind, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h0_eq : (∑ u : ∀ j : Fin d, U j, eChar (T u)).re =
        ∑ xI : UI, (∑ xIc : UIc, eChar (T (e.symm (xI, xIc)))).re := by
      rw [← Equiv.sum_comp e.symm (fun u => eChar (T u)), Fintype.sum_prod_type, Complex.re_sum]
    have hterm0 : (∑ xI : UI, (∑ xIc : UIc, eChar ((0 : ZMod p) * A xI + T (e.symm (xI, xIc)))).re) =
        (∑ u : ∀ j : Fin d, U j, eChar (T u)).re := by
      rw [h0_eq]; simp
    rw [← hterm0]
    refine Finset.single_le_sum (f := fun c : ZMod p =>
        ∑ xI : UI, (∑ xIc : UIc, eChar (c * A xI + T (e.symm (xI, xIc)))).re)
      (fun c _ => ?_) (Finset.mem_univ (0 : ZMod p))
    have hswap : ∑ xI : UI, (∑ xIc : UIc, eChar (c * A xI + T (e.symm (xI, xIc)))).re =
        ∑ xIc : UIc, (∑ xI : UI, eChar (c * A xI + T (e.symm (xI, xIc)))).re := by
      simp_rw [Complex.re_sum]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_nonneg fun xIc _ => ?_
    have : Nonempty {j : Fin d // j ∈ I} := let ⟨j, hj⟩ := hI_ne; ⟨⟨j, hj⟩⟩
    convert multilinear_sum_re_nonneg (fun xI : UI => c * A xI + T (e.symm (xI, xIc))) ?_
    intro xI j
    have hT_j : IsLinearMap (ZMod p) (fun v : U j.1 => T (e.symm (Function.update xI j v, xIc))) := by
      have hupd : ∀ v : U j.1, e.symm (Function.update xI j v, xIc) =
          Function.update (e.symm (xI, xIc)) j.1 v := by
        intro v; ext k
        by_cases hk : k = j.1
        · subst hk; simp [e, j.2]
        · by_cases hkI : k ∈ I
          · have hne : (⟨k, hkI⟩ : {k : Fin d // k ∈ I}) ≠ j := fun h => hk (congrArg Subtype.val h)
            simp [e, hkI, Function.update_of_ne hk, Function.update_of_ne hne]
          · simp [e, hkI, Function.update_of_ne hk]
      simp_rw [hupd]
      exact hT (e.symm (xI, xIc)) j.1
    have hcA : IsLinearMap (ZMod p) (fun v : U j.1 => c * A (Function.update xI j v)) :=
      { map_add := fun x y => by rw [(hA_lin xI j).map_add x y]; ring
        map_smul := fun a x => by rw [(hA_lin xI j).map_smul a x]; simp only [smul_eq_mul]; ring }
    convert (show IsLinearMap (ZMod p) (fun v : U j.1 =>
        c * A (Function.update xI j v) + T (e.symm (Function.update xI j v, xIc))) from
      { map_add := fun x y => by
          have h1 := hcA.map_add x y; have h2 := hT_j.map_add x y
          change c * A (Function.update xI j (x + y)) = _ at h1
          change T (e.symm (Function.update xI j (x + y), xIc)) = _ at h2
          rw [h1, h2]; ring
        map_smul := fun a x => by
          have h1 := hcA.map_smul a x; have h2 := hT_j.map_smul a x
          change c * A (Function.update xI j (a • x)) = _ at h1
          change T (e.symm (Function.update xI j (a • x), xIc)) = _ at h2
          rw [h1, h2]; simp only [smul_eq_mul]; ring })
  have hcard_pos : (0 : ℝ) < (Fintype.card (∀ j : Fin d, U j) : ℝ) := by
    rw [hcard, Nat.cast_mul]; positivity
  simp only [mbias]
  have hre_mul : ∀ z : ℂ, ((Fintype.card (∀ j : Fin d, U j) : ℂ)⁻¹ * z).re =
      (Fintype.card (∀ j : Fin d, U j) : ℝ)⁻¹ * z.re := fun z => by
    have hcast : (Fintype.card (∀ j : Fin d, U j) : ℂ)⁻¹ =
        (((Fintype.card (∀ j : Fin d, U j) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  rw [hre_mul, hre_mul]
  have hcomb := le_trans hstep2 hstep1
  have := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hcard_pos.le)
  linarith

/-- Lovett's theorem: `HasPRank r M → p^(-r) ≤ mbias M` for any `d`-linear form `M` (`d ≥ 1`). -/
lemma mbias_ge_of_hasPRank {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {U : Fin d → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module (ZMod p) (U j)] [∀ j, Fintype (U j)]
    {r : ℕ} {M : (∀ j : Fin d, U j) → ZMod p}
    (hpr : HasPRank r M) :
    ((p : ℝ)⁻¹) ^ r ≤ mbias M := by
  obtain ⟨R, hR, hMeq⟩ := hpr
  have hR_multi : ∀ k : Fin r, IsMultilinear (R k) := by
    intro k
    rcases hR k with ⟨I, _, _, A, B, hA, hB, hEq⟩ | h0
    · intro u j
      by_cases hj : j ∈ I
      · have hfun : (fun v : U j => R k (Function.update u j v)) =
            fun v => A (Function.update (fun i : {i // i ∈ I} => u i.1) ⟨j, hj⟩ v) *
              B (fun i : {i // i ∉ I} => u i.1) := by
          ext v; rw [hEq]
          congr 1
          · congr 1; ext ⟨i, hi⟩
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i, hi⟩ : {i // i ∈ I}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
              simp [Function.update_of_ne hij, Function.update_of_ne hne]
          · congr 1; ext ⟨i, hi⟩
            have hij : i ≠ j := fun h => hi (h ▸ hj)
            simp [Function.update_of_ne hij]
        rw [hfun]
        exact {
          map_add := fun x y => by rw [(hA (fun i => u i.1) ⟨j, hj⟩).map_add x y]; ring
          map_smul := fun c x => by rw [(hA (fun i => u i.1) ⟨j, hj⟩).map_smul c x]; simp only [smul_eq_mul]; ring }
      · have hfun : (fun v : U j => R k (Function.update u j v)) =
            fun v => A (fun i : {i // i ∈ I} => u i.1) *
              B (Function.update (fun i : {i // i ∉ I} => u i.1) ⟨j, hj⟩ v) := by
          ext v; rw [hEq]
          congr 1
          · congr 1; ext ⟨i, hi⟩
            have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp [Function.update_of_ne hij]
          · congr 1; ext ⟨i, hi⟩
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i, hi⟩ : {i // i ∉ I}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
              simp [Function.update_of_ne hij, Function.update_of_ne hne]
        rw [hfun]
        exact {
          map_add := fun x y => by rw [(hB (fun i => u i.1) ⟨j, hj⟩).map_add x y]; ring
          map_smul := fun c x => by rw [(hB (fun i => u i.1) ⟨j, hj⟩).map_smul c x]; simp only [smul_eq_mul]; ring }
    · rw [h0]; intro _ _
      exact { map_add := fun _ _ => by simp, map_smul := fun _ _ => by simp }
  -- Induction on `m ≤ r` for sums `∑_{k < m} R k`.
  have hind : ∀ m : ℕ, ∀ (F : Fin m → (∀ j : Fin d, U j) → ZMod p),
      (∀ k, IsPRankOne (F k) ∨ F k = 0) →
      (∀ k, IsMultilinear (F k)) →
      ((p : ℝ)⁻¹) ^ m ≤ mbias (fun u => ∑ k : Fin m, F k u) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _
      have hcard_pos : (0 : ℝ) < (Fintype.card (∀ j : Fin d, U j) : ℝ) := by
        have : Nonempty (∀ j : Fin d, U j) := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_pos
      have hcard_ne : (Fintype.card (∀ j : Fin d, U j) : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      simp only [pow_zero, mbias, Finset.univ_eq_empty, Finset.sum_empty, eChar_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [inv_mul_cancel₀ hcard_ne, Complex.one_re]
    | succ m ih =>
      intro F hF hFm
      let T : (∀ j : Fin d, U j) → ZMod p := fun u => ∑ k : Fin m, F k.castSucc u
      have hT_multi : IsMultilinear T := by
        intro u j
        have h1 : (fun v : U j => T (Function.update u j v)) =
            fun v => ∑ k : Fin m, F k.castSucc (Function.update u j v) := rfl
        rw [h1]
        exact {
          map_add := fun x y => by
            simp_rw [fun k : Fin m => (hFm k.castSucc u j).map_add x y, Finset.sum_add_distrib]
          map_smul := fun c x => by
            simp_rw [fun k : Fin m => (hFm k.castSucc u j).map_smul c x, smul_eq_mul, ← Finset.mul_sum] }
      have hsplit : (fun u => ∑ k : Fin (m + 1), F k u) = fun u => T u + F (Fin.last m) u := by
        ext u; exact Fin.sum_univ_castSucc (fun k => F k u)
      rw [hsplit]
      have hih := ih (fun k => F k.castSucc) (fun k => hF k.castSucc) (fun k => hFm k.castSucc)
      have hp_inv_le : (p : ℝ)⁻¹ ≤ 1 := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
        exact inv_le_one_of_one_le₀ hp1
      rcases hF (Fin.last m) with h1 | h0
      · have hstep := mbias_add_prank_one_ge hd T (F (Fin.last m)) hT_multi h1
        rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left hih (by positivity)) hstep
      · have hadd0 : (fun u => T u + F (Fin.last m) u) = T := by ext u; simp [h0]
        rw [hadd0, pow_succ']
        have hnn : 0 ≤ ((p : ℝ)⁻¹) ^ m := by positivity
        nlinarith
  have heq : M = fun u => ∑ k : Fin r, R k u := funext hMeq
  rw [heq]
  exact hind r R hR hR_multi

end
end Conjectures.BenGreen.U4Lower
