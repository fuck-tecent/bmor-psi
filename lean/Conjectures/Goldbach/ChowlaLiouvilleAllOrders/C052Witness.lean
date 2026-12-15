import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C022Combine
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C051Sieve

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.LinearForms.Comparison
/-! # Two estimates for the sampled progression

The first estimate controls a change in the distinguished weight on p,
with the p and v windows normalized explicitly. The second controls a
field character of p by the norm of the starting function on v. A separate
estimate includes the case with no other shift.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

section Normalization

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Take the cutoff out of an expectation and retain its exact density. -/
theorem expect_restrict_mul (Q : Finset X) (f g : X → ℂ) :
    (𝔼 x, restrictTo Q f x * g x) =
      (Q.card : ℂ) / Fintype.card X * 𝔼 x ∈ Q, f x * g x := by
  have he (x : X) : restrictTo Q f x * g x = restrictTo Q (fun y => f y * g y) x := by
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  simp_rw [he]
  rw [expect_restrictTo, ← Finset.card_mul_expect, div_mul_eq_mul_div]

/-- Exact translation from two zero extensions to the normalized averages
    on their respective windows. Also holds when either window is empty. -/
theorem norm_restrict_two (S T : Finset X) (f b : X → ℂ) (F : X → X → ℂ) :
    ‖𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)‖ =
      (S.card : ℝ) / Fintype.card X * ((T.card : ℝ) / Fintype.card X) *
        ‖𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)‖ := by
  have he : (𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)) =
      (S.card : ℂ) / Fintype.card X * ((T.card : ℂ) / Fintype.card X) *
        (𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)) := by
    simp_rw [← Finset.mul_expect]
    rw [expect_restrict_mul, mul_assoc]
    congr 1
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro p _
    rw [expect_restrict_mul, mul_left_comm]
  rw [he, norm_mul, norm_mul, norm_div, norm_div]
  simp only [Complex.norm_natCast]

end Normalization

section One

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The case of just the starting word, with any admissible linear twist. -/
theorem start_only_bound {s : ℕ} (hs : 2 ≤ s) {T : Finset G} {θ : G → ℂ}
    (hθ : IsFreimanPhase T θ) (f : G → ℂ) :
    (T.card : ℝ) / Fintype.card G * ‖𝔼 v ∈ T, θ v * f v‖ ≤
      restrictedGowersNorm s T f := by
  have h := norm_expect_le_gowersNorm (s - 1) (restrictTo T (fun v => θ v * f v))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s), expect_restrictTo, ← Finset.card_mul_expect,
    norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← div_mul_eq_mul_div] at h
  exact h.trans ((gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f))

end One

section Prime

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- Prime-weight comparison. There are k + 1 shifted functions, including b
    at the starting coordinate. The prime weight f may be unbounded. -/
theorem prime_window_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    {S : Finset R} (T : Finset R) {χ : R → ℂ} (hχ : IsFreimanPhase S χ)
    (f b : R → ℂ) (g : Fin k → R → ℂ)
    (hb : ∀ x ∈ T, ‖b x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (S.card : ℝ) / Fintype.card R * ((T.card : ℝ) / Fintype.card R) *
      ‖𝔼 p ∈ S, 𝔼 v ∈ T, (χ p * f p) * (b v * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm (k + 1) S f := by
  let H : Fin (k + 1) → R := Fin.cons 0 h
  let B : Fin (k + 1) → R → ℂ := Fin.cons (restrictTo T b) g
  have hB (i : Fin (k + 1)) (x : R) : ‖B i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero =>
      change ‖restrictTo T b x‖ ≤ 1
      by_cases hx : x ∈ T
      · simpa only [restrictTo, ite_eq_left hx] using hb x hx
      · simp [restrictTo, hx]
    | succ i => exact hg i x
  have hprod (p v : R) : (∏ i, B i (v + H i * p)) =
      restrictTo T b v * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [B, H, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
  have hmain := progression_bound (Nat.succ_pos k) H
    (restrictTo S (fun p => χ p * f p)) B hB
  simp only [hprod] at hmain
  rw [norm_restrict_two S T _ _ (fun p v => ∏ i, g i (v + h i * p))] at hmain
  exact hmain.trans ((gowersNorm_le_restricted (Nat.succ_pos k) _ _).trans_eq
    (restrictedGowersNorm_mul_phase (by omega : 2 ≤ k + 1) hχ f))

end Prime

section Start

variable {K : Type*} [Field K] [Fintype K]

/-- Absorb the field character of p into the starting coordinate v and a
    single shifted coordinate v + hⱼ p. The distinguished starting function
    need not itself be bounded. -/
theorem character_start_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    (b : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, χ p * (b v * ∏ i, g i (v + h i * p))‖ ≤ gowersNorm s b := by
  let j : Fin k := ⟨0, hk⟩
  let C : K → ℂ := fun v => χ (-v / h j)
  let G : Fin k → K → ℂ := fun i x =>
    (if i = j then χ (x / h j) else 1) * g i x
  have hC (x y : K) : C (x + y) = C x * C y := by
    unfold C
    rw [neg_add, add_div, hχ]
  have hG (i : Fin k) (x : K) : ‖G i x‖ ≤ 1 := by
    unfold G
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hg i x)
    split <;> simp [hu]
  have hprod (p v : K) : (∏ i, G i (v + h i * p)) =
      χ ((v + h j * p) / h j) * ∏ i, g i (v + h i * p) := by
    unfold G
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  have hfactor (p v : K) : C v * χ ((v + h j * p) / h j) = χ p := by
    unfold C
    rw [← hχ, ← add_div, neg_add_cancel_left, mul_comm, mul_div_cancel_right₀ _ (hn j)]
  have hpoint (p v : K) : C v * b v * (∏ i, G i (v + h i * p)) =
      χ p * (b v * ∏ i, g i (v + h i * p)) := by
    rw [hprod, ← hfactor p v]
    ring
  have H := (progression_start_bound hk 0 h (fun i => (hn i).symm)
    (fun v => C v * b v) G hG).trans (gowersNorm_mono hk hks _)
  simp only [zero_mul, add_zero, hpoint] at H
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact H.trans_eq (gowersNorm_mul_character n C b hC (fun _ => hu _))

variable [DecidableEq K]

/-- Normalized starting-window estimate including a Freiman twist of the
    starting word and an arbitrary field character of p. -/
theorem character_window_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    {T : Finset K} {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (T.card : ℝ) / Fintype.card K *
      ‖𝔼 p, 𝔼 v ∈ T, χ p * ((θ v * f v) * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm s T f := by
  have he := norm_restrict_two Finset.univ T χ (fun v => θ v * f v)
    (fun p v => ∏ i, g i (v + h i * p))
  have hc : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hχ' : restrictTo Finset.univ χ = χ := by
    funext x
    simp [restrictTo]
  rw [hχ', Finset.card_univ, div_self hc, one_mul] at he
  rw [← he]
  refine (character_start_bound hk hs hks h hn χ hχ hu _ g hg).trans ?_
  exact (gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f)

end Start

end Chowla.LinearForms
end

-- Chowla.LinearForms.Approximation
/-! # A finite comparison with two Fourier approximations

The model for the prime weight and both finite Fourier sums are parameters.
The first approximation is uniform on the prime window, with arbitrary
real frequencies allowed there. The second uses field characters with a
mean absolute error over the field. All normalization factors are explicit.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

/-- Sum a finite set of test estimates, charging the mean absolute error
    of the approximation against a bounded observable. -/
theorem finite_test_bound {X I : Type*} [Fintype I] (Q : Finset X)
    (z : X → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (w : X → ℂ) (a : I → ℂ) (E : I → X → ℂ)
    {t B : ℝ} (ht : 0 ≤ t) (hE : ∀ i, t * ‖𝔼 x ∈ Q, E i x * z x‖ ≤ B)
    (err : X → ℝ) (he : ∀ x ∈ Q, ‖w x - ∑ i, a i * E i x‖ ≤ err x) :
    t * ‖𝔼 x ∈ Q, w x * z x‖ ≤ (∑ i, ‖a i‖) * B + t * 𝔼 x ∈ Q, err x := by
  let v := fun x => ∑ i, a i * E i x
  have hlin : (𝔼 x ∈ Q, v x * z x) = ∑ i, a i * (𝔼 x ∈ Q, E i x * z x) := by
    simp only [v, Finset.sum_mul, mul_assoc, Finset.expect_sum_comm, Finset.mul_expect]
  have hmain : t * ‖𝔼 x ∈ Q, v x * z x‖ ≤ (∑ i, ‖a i‖) * B := by
    rw [hlin, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)
  have herr : ‖𝔼 x ∈ Q, (w x - v x) * z x‖ ≤ 𝔼 x ∈ Q, err x := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz x)).trans (he x hx)
  have hsplit : (𝔼 x ∈ Q, w x * z x) =
      (𝔼 x ∈ Q, v x * z x) + (𝔼 x ∈ Q, (w x - v x) * z x) := by
    simp_rw [sub_mul, Finset.expect_sub_distrib, add_sub_cancel]
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans ?_
  rw [mul_add]
  exact add_le_add hmain (mul_le_mul_of_nonneg_left herr ht)

section Sample

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The starting word and its shifted copies, averaged on T. -/
noncomputable def sample {k : ℕ} (h : Fin k → K) (T : Finset K)
    (θ f : K → ℂ) (g : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v ∈ T, (θ v * f v) * ∏ i, g i (v + h i * p)

omit [Fintype K] [DecidableEq K] in
theorem norm_sample_le {k : ℕ} (h : Fin k → K) {T : Finset K} {θ : K → ℂ}
    (hθ : IsFreimanPhase T θ) (f : K → ℂ) (g : Fin k → K → ℂ)
    (hf : ∀ x ∈ T, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) (p : K) :
    ‖sample h T θ f g p‖ ≤ 1 := by
  by_cases hT : T.Nonempty
  · apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le hT
    intro v hv
    rw [norm_mul, norm_mul, hθ.unit v hv, one_mul, norm_prod]
    apply (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hf v hv)).trans
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hg i _)
  · simp [sample, Finset.not_nonempty_iff_eq_empty.mp hT]

/-- Compare a weight W to a model M on S in the sampled progression.
    The coefficients a approximate the outer factor A on S. The
    coefficients b approximate the entire zero-extended model A M.
    The difference W − M may take arbitrarily large values. -/
theorem sampled_comparison {I J : Type*} [Fintype I] [Fintype J]
    {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0) (S T : Finset K)
    {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hf : ∀ x ∈ T, ‖f x‖ ≤ 1)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (W M A : K → ℂ)
    (a : I → ℂ) (χ : I → K → ℂ) (hχ : ∀ i, IsFreimanPhase S (χ i))
    (b : J → ℂ) (ψ : J → K → ℂ) (hψ : ∀ j x y, ψ j (x + y) = ψ j x * ψ j y)
    (hu : ∀ j x, ‖ψ j x‖ = 1)
    {ε : ℝ} (hA : ∀ p ∈ S, ‖A p - ∑ i, a i * χ i p‖ ≤ ε) :
    (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
      ‖𝔼 p ∈ S, A p * W p * sample h T θ f g p‖ ≤
      ((∑ i, ‖a i‖) * restrictedGowersNorm (k + 1) S (fun p => W p - M p) +
        (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
          (ε * 𝔼 p ∈ S, ‖W p - M p‖)) +
      ((∑ j, ‖b j‖) * restrictedGowersNorm s T f +
        (T.card : ℝ) / Fintype.card K *
          𝔼 p, ‖restrictTo S (fun x => A x * M x) p - ∑ j, b j * ψ j p‖) := by
  let z := sample h T θ f g
  have hz : ∀ p, ‖z p‖ ≤ 1 := norm_sample_le h hθ f g hf hg
  let d := (S.card : ℝ) / Fintype.card K
  let e := (T.card : ℝ) / Fintype.card K
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have he : 0 ≤ e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let D := fun p => W p - M p
  let R := fun p => A p * M p
  have h₁ (i : I) : d * e * ‖𝔼 p ∈ S, χ i p * D p * z p‖ ≤
      restrictedGowersNorm (k + 1) S D := by
    have hθf (x : K) (hx : x ∈ T) : ‖θ x * f x‖ ≤ 1 := by
      rw [norm_mul, hθ.unit x hx, one_mul]
      exact hf x hx
    simpa only [z, sample, d, e, Finset.mul_expect] using
      prime_window_bound hk h T (hχ i) D (fun x => θ x * f x) g hθf hg
  have h₂ (j : J) : e * ‖𝔼 p, ψ j p * z p‖ ≤ restrictedGowersNorm s T f := by
    simpa only [z, sample, e, Finset.mul_expect] using
      character_window_bound hk hs hks h hn (ψ j) (hψ j) (hu j) hθ f g hg
  have herr (p : K) (hp : p ∈ S) :
      ‖A p * D p - ∑ i, a i * (χ i p * D p)‖ ≤ ε * ‖D p‖ := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA p hp) (norm_nonneg _)
  have hfirst := finite_test_bound S z hz (fun p => A p * D p) a
    (fun i p => χ i p * D p) (mul_nonneg hd he) h₁ (fun p => ε * ‖D p‖) herr
  rw [← Finset.mul_expect] at hfirst
  have hsecond := finite_test_bound Finset.univ z hz (restrictTo S R) b ψ he h₂
    (fun p => ‖restrictTo S R p - ∑ j, b j * ψ j p‖) (fun _ _ => le_rfl)
  rw [expect_restrict_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    ← mul_assoc, mul_comm e] at hsecond
  have hsplit : (𝔼 p ∈ S, A p * W p * z p) =
      (𝔼 p ∈ S, A p * D p * z p) + (𝔼 p ∈ S, R p * z p) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro p _
    unfold D R
    ring
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hd he)).trans ?_
  rw [mul_add]
  exact add_le_add hfirst hsecond

end Sample

end Chowla.LinearForms
end

-- Chowla.LinearForms.Integer
/-! # Transport from integral windows to prime fields

The centered representatives agree with every specified integer argument.
Pair sums lift on the two windows, so both interval norms retain their
intrinsic integer normalization.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

/-- The centered integer representative of a residue class. -/
def Centered (q : ℕ) (x : ℤ) : Prop := x * 2 ∈ Set.Ioc (-(q : ℤ)) q

/-- Conditions ensuring the centered representatives and the Gowers cubes
    on the window are the same before and after reduction modulo q. -/
structure Fits (q : ℕ) (Q : Finset ℤ) : Prop where
  centered : ∀ x ∈ Q, Centered q x
  reflects : ReflectsPairSums (Int.castAddHom (ZMod q)) (Q : Set ℤ)

variable {q : ℕ} {Q : Finset ℤ}

theorem centered_of_small {x : ℤ} (hx : 2 * |x| < (q : ℤ)) : Centered q x := by
  have h₁ := le_abs_self x
  have h₂ := neg_le_abs x
  exact ⟨by omega, by omega⟩

theorem fits_of_small (h : ∀ x ∈ Q, 4 * |x| < (q : ℤ)) : Fits q Q := by
  constructor
  · intro x hx
    apply centered_of_small
    have := h x hx
    omega
  · intro a ha b hb c hc d hd he
    have heq : ((a + b : ℤ) : ZMod q) = ((c + d : ℤ) : ZMod q) := by
      rw [Int.cast_add, Int.cast_add]
      exact he
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
    have hbnd (x : ℤ) (hx : x ∈ Q) : - (q : ℤ) < 4 * x ∧ 4 * x < (q : ℤ) := by
      have := h x hx
      have := le_abs_self x
      have := neg_le_abs x
      omega
    have := hbnd a ha
    have := hbnd b hb
    have := hbnd c hc
    have := hbnd d hd
    have he₀ := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega

variable [NeZero q]

theorem Centered.val {x : ℤ} (h : Centered q x) : (x : ZMod q).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, h⟩

namespace Fits

theorem lift_value (h : Fits q Q) {x : ℤ} (hx : x ∈ Q) :
    (Int.castAddHom (ZMod q) x).valMinAbs = x :=
  (h.centered x hx).val

theorem mem_lift (h : Fits q Q) {u : ZMod q} (hu : u ∈ Q.image (Int.castAddHom (ZMod q))) :
    u.valMinAbs ∈ Q := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  rw [h.lift_value hx]
  exact hx

theorem restrict_lift (h : Fits q Q) (f : ℤ → ℂ) :
    restrictTo (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      imageExtension (Int.castAddHom (ZMod q)) Q f := by
  funext u
  by_cases hu : u ∈ Q.image (Int.castAddHom (ZMod q))
  · rw [restrictTo, ite_eq_left hu]
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [h.lift_value hx, imageExtension_apply h.reflects.injOn f hx]
  · rw [restrictTo, ite_eq_right hu]
    exact (imageExtension_eq_zero f (by
      rintro ⟨x, hx, rfl⟩
      exact hu (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).symm

theorem norm_lift (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    restrictedGowersNorm s (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      finiteSupportGowersNorm s Q f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  unfold restrictedGowersNorm
  rw [h.restrict_lift f, restrictTo_imageExtension]

theorem gowersNorm_le (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    gowersNorm s (imageExtension (Int.castAddHom (ZMod q)) Q f) ≤
      finiteSupportGowersNorm s Q f := by
  rw [← h.restrict_lift, ← h.norm_lift hs]
  exact gowersNorm_le_restricted hs _ _

theorem phase_lift (h : Fits q Q) {θ : ℤ → ℂ} (hθ : IsFreimanPhase Q θ) :
    IsFreimanPhase (Q.image (Int.castAddHom (ZMod q))) (fun u => θ u.valMinAbs) := by
  refine ⟨fun _ hu => hθ.unit _ (h.mem_lift hu), ?_⟩
  intro t x y hx hxt hy hyt
  have he : x.valMinAbs + (y + t).valMinAbs = y.valMinAbs + (x + t).valMinAbs := by
    apply h.reflects _ (h.mem_lift hx) _ (h.mem_lift hyt) _ (h.mem_lift hy) _ (h.mem_lift hxt)
    simp only [Int.coe_castAddHom, ZMod.coe_valMinAbs]
    abel
  let d := (x + t).valMinAbs - x.valMinAbs
  have hdx : x.valMinAbs + d = (x + t).valMinAbs := by unfold d; omega
  have hdy : y.valMinAbs + d = (y + t).valMinAbs := by unfold d; omega
  have hi := hθ.parallel d x.valMinAbs y.valMinAbs (h.mem_lift hx)
    (hdx.symm ▸ h.mem_lift hxt) (h.mem_lift hy) (hdy.symm ▸ h.mem_lift hyt)
  simpa only [hdx, hdy] using hi

end Fits

end Chowla.LinearForms
end

-- Chowla.Witness.Directions
/-! # Independent directions and one Cauchy–Schwarz step

Each direction is the difference of two independent uniform samples
from a nonempty finite set. Keeping the pairs, even when differences
coincide, retains the exact multiplicities.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

section Means

variable {X Y Z : Type*}

theorem re_avg (A : Finset X) (F : X → ℂ) :
    (𝔼 x ∈ A, F x).re = 𝔼 x ∈ A, (F x).re := by
  simp [Finset.expect_eq_sum_div_card]

theorem star_avg (A : Finset X) (F : X → ℂ) :
    star (𝔼 x ∈ A, F x) = 𝔼 x ∈ A, star (F x) := by
  simp [Finset.expect_eq_sum_div_card]

theorem avg_norm_sq (A : Finset X) (F : X → ℂ) :
    ‖𝔼 x ∈ A, F x‖ ^ 2 = 𝔼 x ∈ A, 𝔼 y ∈ A, (F x * star (F y)).re := by
  rw [← mul_star_re_eq_norm_sq, star_avg, Finset.expect_mul_expect]
  simp only [re_avg]

theorem avg_sq (A : Finset X) (ha : A.Nonempty) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ 2 ≤ 𝔼 x ∈ A, f x ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq A f (fun _ => (1 : ℝ))
  simpa [Finset.expect_const ha] using h

/-- Signed Jensen for exponents 1, 2, 4, ... -/
theorem avg_pow (A : Finset X) (ha : A.Nonempty) (n : ℕ) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ (2 ^ n) ≤ 𝔼 x ∈ A, f x ^ (2 ^ n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (avg_sq A ha f) _).trans (ih fun x => f x ^ 2)

theorem avg_cycle {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (A : Finset X) (B : Finset Y) (C : Finset Z) (F : X → Y → Z → M) :
    (𝔼 x ∈ A, 𝔼 y ∈ B, 𝔼 z ∈ C, F x y z) =
      𝔼 y ∈ B, 𝔼 z ∈ C, 𝔼 x ∈ A, F x y z := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  exact Finset.expect_comm _ _ _

theorem sq_re_le_sq_norm (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end Means

/-- Sample a direction from a nonempty finite set. -/
abbrev Dir (G : Type*) := {Q : Finset G // Q.Nonempty}

variable {G : Type*}

def pairs (Q : Dir G) : Finset (G × G) := Q.val ×ˢ Q.val

theorem pairs_ne (Q : Dir G) : (pairs Q).Nonempty :=
  Q.property.product Q.property

def draws : List (Dir G) → Finset (List (G × G))
  | [] => {[]}
  | Q :: A => (pairs Q ×ˢ draws A).image (fun p => p.1 :: p.2)

theorem draws_ne (A : List (Dir G)) : (draws A).Nonempty := by
  induction A with
  | nil => exact ⟨[], by simp [draws]⟩
  | cons Q A ih =>
    rw [draws]
    exact ((pairs_ne Q).product ih).image _

variable [AddCommGroup G]

def step (p : G × G) : G := p.2 - p.1

def steps (ps : List (G × G)) : List G := ps.map step

theorem avg_draws_cons {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (Q : Dir G) (A : List (Dir G)) (F : List G → M) :
    (𝔼 d ∈ draws (Q :: A), F (steps d)) =
      𝔼 p ∈ pairs Q, 𝔼 d ∈ draws A, F (step p :: steps d) := by
  have hin : Function.Injective (fun p : (G × G) × List (G × G) => p.1 :: p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  rw [draws, Finset.expect_image hin.injOn, Finset.expect_product]
  rfl

variable [Fintype G]

/-- The law of a sampled difference can be represented by two independent
    translates of a common uniform origin. -/
theorem re_shift (Q : Dir G) (A B : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) =
      (𝔼 x, (𝔼 a ∈ Q.val, A (x + a)) * star (𝔼 b ∈ Q.val, B (x + b))).re := by
  simp only [star_avg, Finset.expect_mul_expect, re_avg]
  rw [pairs, Finset.expect_product, avg_cycle Finset.univ Q.val Q.val]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro b _
  symm
  apply Fintype.expect_equiv (Equiv.addRight a)
  intro x
  simp only [Equiv.coe_addRight, step]
  rw [show x + a + (b - a) = x + b by abel]

theorem re_square (Q : Dir G) (A : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re) =
      𝔼 x, ‖𝔼 a ∈ Q.val, A (x + a)‖ ^ 2 := by
  unfold multiplicativeDerivative
  rw [re_shift Q A A]
  simp only [re_avg, mul_star_re_eq_norm_sq]

/-- Remove the bounded side of one direction. -/
theorem drop_side (Q : Dir G) (A B : G → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) ^ 2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re := by
  rw [re_shift, re_square]
  refine (sq_re_le_sq_norm _).trans ?_
  refine (norm_expect_mul_star_sq_le _ _).trans ?_
  apply mul_le_of_le_one_right (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  apply pow_le_one₀ (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Q.property fun _ _ => hB _)

end Chowla.Witness
end
end

-- Chowla.Witness.Box
/-! # Alternating box averages and uniform directions -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating cube average with independent difference directions.
    The empty cube has value the real part of the ordinary mean. -/
def box (A : List (Dir G)) (f : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 x, (cubeProduct f (steps r) x).re

@[simp] theorem box_nil (f : G → ℂ) : box [] f = 𝔼 x, (f x).re := by
  simp [box, draws, steps]

theorem box_cons (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f = 𝔼 p ∈ pairs Q, box A (multiplicativeDerivative f (step p)) := by
  unfold box
  rw [avg_draws_cons Q A (fun hs => 𝔼 x, (cubeProduct f hs x).re)]
  simp only [cubeProduct_cons_eq_derivative]

theorem box_append (A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ B) f = 𝔼 r ∈ draws A, box B (cubeProduct f (steps r)) := by
  induction A generalizing f with
  | nil =>
    have he : cubeProduct f [] = f := funext (cubeProduct_nil f)
    simp [draws, steps, he]
  | cons Q A ih =>
    rw [List.cons_append, box_cons,
      avg_draws_cons Q A (fun hs => box B (cubeProduct f hs))]
    apply Finset.expect_congr rfl
    intro p _
    rw [ih]
    apply Finset.expect_congr rfl
    intro r _
    exact congrArg (box B) (funext (cubeProduct_cons_eq_derivative f _ _)).symm

theorem box_perm {A B : List (Dir G)} (h : A.Perm B) (f : G → ℂ) :
    box A f = box B f := by
  induction h generalizing f with
  | nil => rfl
  | cons Q _ ih => simp only [box_cons, ih]
  | swap Q R A =>
    simp only [box_cons]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro a _
    apply Finset.expect_congr rfl
    intro b _
    rw [multiplicativeDerivative_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem box_singleton (Q : Dir G) (f : G → ℂ) :
    box [Q] f = 𝔼 x, ‖𝔼 a ∈ Q.val, f (x + a)‖ ^ 2 := by
  simp only [box_cons, box_nil]
  exact re_square Q f

theorem box_nonneg {A : List (Dir G)} (hA : A ≠ []) (f : G → ℂ) :
    0 ≤ box A f := by
  cases A with
  | nil => exact absurd rfl hA
  | cons Q A =>
    have he : (Q :: A).Perm (A ++ [Q]) := List.perm_append_comm (l₁ := [Q])
    rw [box_perm he, box_append]
    apply Finset.expect_nonneg
    intro r _
    rw [box_singleton]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem box_le_one (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    box A f ≤ 1 := by
  apply Finset.expect_le (draws_ne A)
  intro r _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Complex.re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

theorem box_star (A : List (Dir G)) (f : G → ℂ) :
    box A (fun x => star (f x)) = box A f := by
  simp only [box, cubeProduct_star]
  simp only [Complex.star_def, Complex.conj_re]

omit [Fintype G] in
theorem cube_translate (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    cubeProduct (fun y => f (y + t)) hs x = cubeProduct f hs (x + t) := by
  induction hs generalizing x with
  | nil => simp
  | cons h hs ih =>
    simp only [cubeProduct_cons, ih]
    rw [add_right_comm x h t]

theorem box_translate (A : List (Dir G)) (f : G → ℂ) (t : G) :
    box A (fun x => f (x + t)) = box A f := by
  simp only [box, cube_translate]
  apply Finset.expect_congr rfl
  intro r _
  exact Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem box_cross (A : List (Dir G)) (f : G → ℂ) (h k : G) :
    box A (fun x => star (f (x + h)) * f (x + k)) =
      box A (multiplicativeDerivative f (k - h)) := by
  have he : (fun x => star (f (x + h)) * f (x + k)) =
      (fun x => star (multiplicativeDerivative f (k - h) (x + h))) := by
    funext x
    simp only [multiplicativeDerivative, star_mul, star_star]
    rw [show x + h + (k - h) = x + k by abel, mul_comm]
  rw [he, box_star, box_translate]

/-- A uniform direction. -/
def full (G : Type*) [Fintype G] [Nonempty G] : Dir G := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem box_full (A : List (Dir G)) (f : G → ℂ) :
    box (full G :: A) f = 𝔼 t, box A (multiplicativeDerivative f t) := by
  rw [box_cons, pairs, Finset.expect_product, Finset.expect_comm]
  change (𝔼 a, 𝔼 b, box A (multiplicativeDerivative f (a - b))) = _
  exact expect_pair_sub_real (fun t => box A (multiplicativeDerivative f t))

theorem box_uniform (n : ℕ) (f : G → ℂ) :
    box (List.replicate n (full G)) f = (gowersMoment n f).re := by
  induction n generalizing f with
  | zero => simp [gowersMoment]
  | succ n ih =>
    rw [List.replicate_succ, box_full, gowersMoment, expect_re]
    simp only [ih]

theorem box_uniform_pow (n : ℕ) (hn : 0 < n) (f : G → ℂ) :
    box (List.replicate n (full G)) f = gowersNorm n f ^ (2 ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [box_uniform, gowersNorm_pow]

end Chowla.Witness
end
end

-- Chowla.Witness.Mixed
/-! # One distinguished vertex in a pair of boxes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating product over all vertices except the origin. -/
def puncture (f : G → ℂ) : List G → G → ℂ
  | [], _ => 1
  | h :: hs, x => puncture f hs x * star (cubeProduct f hs (x + h))

omit [Fintype G] in
theorem cube_puncture (f : G → ℂ) (hs : List G) (x : G) :
    cubeProduct f hs x = f x * puncture f hs x := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih => rw [cubeProduct_cons, ih, puncture, mul_assoc]

omit [Fintype G] in
theorem puncture_derivative (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture (multiplicativeDerivative f t) hs x =
      puncture f hs x * star (puncture f hs (x + t)) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_derivative, puncture, puncture, add_right_comm x t h]
    simp only [star_mul, star_star]
    ring

omit [Fintype G] in
theorem puncture_star (f : G → ℂ) (hs : List G) (x : G) :
    puncture (fun y => star (f y)) hs x = star (puncture f hs x) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_star, puncture, star_mul, mul_comm]

omit [Fintype G] in
theorem puncture_cons (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture f (t :: hs) x =
      star (f (x + t)) * puncture (multiplicativeDerivative f t) hs x := by
  rw [puncture, puncture_derivative, cube_puncture, star_mul]
  ring

/-- The two independent families of directions share exactly one vertex.
    Its function is z, and off that vertex the families carry f and g. -/
def mixed (A B : List (Dir G)) (z f g : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 s ∈ draws B,
    𝔼 x, (z x * puncture f (steps r) x * puncture g (steps s) x).re

theorem mixed_swap (A B : List (Dir G)) (z f g : G → ℂ) :
    mixed A B z f g = mixed B A z g f := by
  unfold mixed
  rw [Finset.expect_comm]
  simp only [mul_right_comm (z _) (puncture f _ _) (puncture g _ _)]

theorem mixed_step_fixed (Q : Dir G) (u v : List G) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (z x * puncture f (step p :: u) x * puncture g v x).re)^2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x,
        (multiplicativeDerivative z (step p) x *
          puncture (multiplicativeDerivative f (step p)) u x *
          puncture (multiplicativeDerivative g (step p)) v x).re := by
  let A := fun x => z x * puncture f u x * puncture g v x
  have he (p : G × G) (x : G) : z x * puncture f (step p :: u) x * puncture g v x =
      A x * star (cubeProduct f u (x + step p)) := by
    rw [puncture]
    unfold A
    ring
  simp only [he]
  refine (drop_side Q A (cubeProduct f u) (cubeProduct_norm_le_one f hf u)).trans_eq ?_
  apply Finset.expect_congr rfl
  intro p _
  apply Finset.expect_congr rfl
  intro x _
  rw [puncture_derivative, puncture_derivative]
  congr 1
  simp only [multiplicativeDerivative, A, star_mul]
  ring

/-- Remove one bounded face, with all other directions held fixed. -/
theorem mixed_step (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    mixed (Q :: A) B z f g ^ 2 ≤
      𝔼 p ∈ pairs Q, mixed A B (multiplicativeDerivative z (step p))
        (multiplicativeDerivative f (step p)) (multiplicativeDerivative g (step p)) := by
  unfold mixed
  rw [avg_draws_cons Q A (fun hs =>
    𝔼 s ∈ draws B, 𝔼 x, (z x * puncture f hs x * puncture g (steps s) x).re)]
  rw [avg_cycle (pairs Q) (draws A) (draws B), avg_cycle (pairs Q) (draws A) (draws B)]
  refine (avg_sq _ (draws_ne A) _).trans ?_
  apply Finset.expect_le_expect
  intro r _
  refine (avg_sq _ (draws_ne B) _).trans ?_
  exact Finset.expect_le_expect fun s _ => mixed_step_fixed Q (steps r) (steps s) z f g hf

theorem mixed_cons (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (ih : ∀ t : G, (mixed A B (multiplicativeDerivative z t)
        (multiplicativeDerivative f t) (multiplicativeDerivative g t)) ^
          (2 ^ (A.length + B.length)) ≤ box (A ++ B) (multiplicativeDerivative z t)) :
    mixed (Q :: A) B z f g ^ (2 ^ ((Q :: A).length + B.length)) ≤ box ((Q :: A) ++ B) z := by
  rw [List.length_cons, Nat.add_right_comm A.length 1 B.length,
    pow_succ', pow_mul, List.cons_append, box_cons]
  refine (pow_le_pow_left₀ (sq_nonneg _) (mixed_step Q A B z f g hf) _).trans ?_
  refine (avg_pow _ (pairs_ne Q) _ _).trans ?_
  exact Finset.expect_le_expect fun p _ => ih (step p)

/-- One-vertex Gowers–Cauchy–Schwarz for the two independent families.
    The result includes the empty family case, where both sides are signed. -/
theorem mixed_bound (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    mixed A B z f g ^ (2 ^ (A.length + B.length)) ≤ box (A ++ B) z := by
  induction A generalizing z f g with
  | nil =>
    induction B generalizing z f g with
    | nil => simp [mixed, draws, steps, puncture]
    | cons Q B ih =>
      rw [mixed_swap, Nat.add_comm ([] : List (Dir G)).length, List.nil_append]
      have hstep (t : G) := ih (multiplicativeDerivative z t) (multiplicativeDerivative f t)
        (multiplicativeDerivative g t) (multiplicativeDerivative_norm_le_one f hf t)
        (multiplicativeDerivative_norm_le_one g hg t)
      have hswap (t : G) : mixed B [] (multiplicativeDerivative z t)
          (multiplicativeDerivative g t) (multiplicativeDerivative f t) ^
          (2 ^ (B.length + ([] : List (Dir G)).length)) ≤
          box (B ++ []) (multiplicativeDerivative z t) := by
        rw [mixed_swap]
        simpa only [List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
          using hstep t
      simpa only [List.append_nil] using mixed_cons Q B [] z g f hg hswap
  | cons Q A ih =>
    apply mixed_cons Q A B z f g hf
    intro t
    exact ih _ _ _ (multiplicativeDerivative_norm_le_one f hf t)
      (multiplicativeDerivative_norm_le_one g hg t)

end Chowla.Witness
end
end

-- Chowla.Witness.Origin
/-! # Duplicating the label and removing the common origin -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A punctured face after the first step has been fixed. -/
def leaf (A : List (Dir G)) (f : G → ℂ) (h x : G) : ℂ :=
  𝔼 r ∈ draws A, star (f (x + h)) * puncture (multiplicativeDerivative f h) (steps r) x

theorem box_origin (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f =
      (𝔼 x, f x * (𝔼 a ∈ pairs Q, leaf A f (step a) x)).re := by
  rw [box_cons]
  simp only [leaf, Finset.mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs Q) (draws A)]
  apply Finset.expect_congr rfl
  intro a _
  unfold box
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro x _
  rw [cube_puncture, multiplicativeDerivative, mul_assoc]

/-- The two families after the original common vertex is removed. -/
def corner (A B : List (Dir G)) (f : G → ℂ) (h k : G) : ℝ :=
  mixed A B (fun x => star (f (x + h)) * f (x + k))
    (multiplicativeDerivative f h) (fun x => star (multiplicativeDerivative f k x))

theorem leaf_cross (A B : List (Dir G)) (f : G → ℂ) (h k : G) :
    (𝔼 x, (leaf A f h x * star (leaf B f k x)).re) = corner A B f h k := by
  simp only [leaf, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (draws A) (draws B)]
  unfold corner mixed
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  simp only [puncture_star, star_mul, star_star]
  congr 1
  ring

theorem corner_bound (A B : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h k : G) :
    corner A B f h k ^ (2 ^ (A.length + B.length)) ≤
      box (A ++ B) (multiplicativeDerivative f (k - h)) := by
  rw [← box_cross]
  exact mixed_bound A B _ _ _ (multiplicativeDerivative_norm_le_one f hf h)
    (fun x => by rw [norm_star]; exact multiplicativeDerivative_norm_le_one f hf k x)

variable {I : Type*}

/-- Cauchy–Schwarz at the original common vertex. The label and all
    its sampled directions are independently duplicated. -/
theorem drop_origin (S : Finset I) (Q : I → Dir G) (A : I → List (Dir G))
    {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (Q i :: A i) f) ^ 2 ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        corner (A i) (A j) f (step a) (step b) := by
  let V := fun (i : I) (x : G) => 𝔼 a ∈ pairs (Q i), leaf (A i) f (step a) x
  have he : (𝔼 i ∈ S, box (Q i :: A i) f) =
      (𝔼 x, f x * (𝔼 i ∈ S, V i x)).re := by
    rw [re_avg]
    simp_rw [Finset.mul_expect S, re_avg S]
    rw [Finset.expect_comm Finset.univ S]
    apply Finset.expect_congr rfl
    intro i _
    rw [box_origin, re_avg]
  have hcs := norm_expect_mul_star_sq_le f (fun x => star (𝔼 i ∈ S, V i x))
  simp only [star_star, norm_star] at hcs
  have hmax : (𝔼 x, ‖f x‖ ^ 2) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
  rw [he]
  refine (sq_re_le_sq_norm _).trans (hcs.trans ?_)
  refine (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) hmax).trans_eq ?_
  simp only [avg_norm_sq]
  rw [avg_cycle Finset.univ S S]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  simp only [V, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs (Q i)) (pairs (Q j))]
  simp only [leaf_cross]

/-- Before invoking coprimality, the new direction is the difference
    of an independent step from each of the two labels. -/
theorem merge_difference (S : Finset I) (hS : S.Nonempty) (Q : I → Dir G)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 * 2 ^ (t + t)) ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a)) := by
  let A : I → List (Dir G) := fun i => List.replicate t (Q i)
  simp only [List.replicate_succ (n := t)]
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (drop_origin S Q A hf) _).trans ?_
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro i _
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro j _
  refine (avg_pow _ (pairs_ne (Q i)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro a _
  refine (avg_pow _ (pairs_ne (Q j)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro b _
  simpa only [A, List.length_replicate] using
    corner_bound (A i) (A j) hf (step a) (step b)

end Chowla.Witness
end
end

-- Chowla.Witness.Merge
/-! # One replacement with a uniform direction -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

variable {I : Type*}

/-- The only mixing property needed of a family of directions. -/
def Mixing (S : Finset I) (Q : I → Dir G) (ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ F : G → ℝ, (∀ x, |F x| ≤ 1) →
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j), F (step b - step a)) ≤
      (𝔼 t, F t) + ε

theorem abs_box_le (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    |box A f| ≤ 1 := by
  unfold box
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le (draws_ne A) ?_)
  intro r _
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  exact (Complex.abs_re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

variable {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replace the difference of two sampled directions at distinct labels
    by a uniform direction. On the diagonal the whole cost is at most one. -/
theorem Mixing.one (hm : Mixing S Q ε) (hε : 0 ≤ ε)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (A : List (Dir G)) {f : G → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
      box A (multiplicativeDerivative f (step b - step a))) ≤
      box (full G :: A) f + (ε + if j = i then 1 else 0) := by
  by_cases he : j = i
  · rw [ite_eq_left he]
    have h0 := box_nonneg (A := full G :: A) (by simp) f
    refine le_trans (b := 1) ?_ (by linarith)
    apply Finset.expect_le (pairs_ne _)
    intro a _
    apply Finset.expect_le (pairs_ne _)
    intro b _
    exact box_le_one A (multiplicativeDerivative_norm_le_one f hf _)
  · rw [ite_eq_right he, add_zero, box_full]
    exact hm i hi j hj (Ne.symm he) (fun t => box A (multiplicativeDerivative f t))
      (fun t => abs_box_le A (multiplicativeDerivative_norm_le_one f hf t))

/-- One replacement, with the powers and diagonal cost explicit. -/
theorem Mixing.merge (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
  rw [pow_succ' (2 : ℕ)]
  refine (merge_difference S hS Q t hf).trans ?_
  have hdiag (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, (ε + if j = i then (1 : ℝ) else 0)) = ε + 1 / S.card := by
    rw [Finset.expect_add_distrib, Finset.expect_const hS]
    simp [Finset.expect_eq_sum_div_card, hi]
  have hstep (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a))) ≤
      (𝔼 j ∈ S, box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
    rw [← hdiag i hi, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun j hj => hm.one hε hi hj _ hf
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const hS]

theorem box_suffix (R A : List (Dir G)) (f : G → ℂ) :
    box (A ++ R) f = 𝔼 r ∈ draws R, box A (cubeProduct f (steps r)) := by
  rw [box_perm (List.perm_append_comm (l₁ := A) (l₂ := R)), box_append]

theorem box_splice (R A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ (B ++ (full G :: R))) f =
      𝔼 r ∈ draws R, box (full G :: (A ++ B)) (cubeProduct f (steps r)) := by
  rw [← List.append_assoc, box_perm List.perm_middle]
  rw [← List.cons_append, box_suffix R]

/-- Retain all additional directions and average them back after Jensen. -/
theorem Mixing.merge_suffix (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i) ++ R) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (List.replicate t (Q i) ++ (List.replicate t (Q j) ++ (full G :: R))) f) +
      (ε + 1 / S.card) := by
  simp only [box_splice R, box_suffix R]
  rw [Finset.expect_comm S (draws R), ← avg_cycle (draws R) S S]
  refine (avg_pow _ (draws_ne R) _ _).trans ?_
  have hstep (r : List (G × G)) (_ : r ∈ draws R) :=
    hm.merge hε hS t (cubeProduct_norm_le_one f hf (steps r))
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const (draws_ne R)]

end Chowla.Witness
end
end

-- Chowla.Witness.Iterate
/-! # Iteration of the coprime-direction replacement -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

section Powers

/-- Powers on the unit interval amplify an additive comparison error
    by at most the exponent. -/
theorem pow_le_error {x y δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hδ : 0 ≤ δ) (h : x ≤ y + δ) (n : ℕ) :
    x ^ n ≤ y ^ n + n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    calc
      _ ≤ (y ^ n + n * δ) * x := mul_le_mul_of_nonneg_right ih hx
      _ = y ^ n * x + n * δ * x := add_mul _ _ _
      _ ≤ y ^ n * (y + δ) + n * δ :=
        (add_le_add) (mul_le_mul_of_nonneg_left h (pow_nonneg hy _))
          (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hδ) hx')
      _ ≤ _ := by
        have hh := mul_le_of_le_one_left hδ (show y ^ n ≤ 1 from pow_le_one₀ hy hy')
        linarith only [hh]

/-- Number of squarings needed to replace one block of t steps. -/
def depth : ℕ → ℕ
  | 0 => 0
  | t + 1 => t + t + 1 + depth t + depth t

def cost : ℕ → ℝ
  | 0 => 0
  | t + 1 => cost t + (2 : ℝ) ^ depth t * (cost t + 2 ^ depth t)

theorem cost_nonneg (t : ℕ) : 0 ≤ cost t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    rw [cost]
    positivity

theorem three_powers (t : ℕ) {x y z w δ : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hδ : 0 ≤ δ) (h₁ : x ^ (2 ^ (t + t + 1)) ≤ y + δ)
    (h₂ : y ^ (2 ^ depth t) ≤ z + cost t * δ)
    (h₃ : z ^ (2 ^ depth t) ≤ w + cost t * δ) :
    x ^ (2 ^ depth (t + 1)) ≤ w + cost (t + 1) * δ := by
  have he := pow_le_error (pow_nonneg hx _) (pow_le_one₀ hx hx') hy hy' hδ h₁ (2 ^ depth t)
  have h₄ : (x ^ (2 ^ (t + t + 1))) ^ (2 ^ depth t) ≤
      z + (cost t + 2 ^ depth t) * δ := by
    push_cast at he
    linarith only [he, h₂]
  have hh := cost_nonneg t
  have h₅ := pow_le_error (pow_nonneg (pow_nonneg hx _) _)
    (pow_le_one₀ (pow_nonneg hx _) (pow_le_one₀ hx hx'))
    hz hz' (by positivity) h₄ (2 ^ depth t)
  push_cast at h₅
  rw [depth, pow_add (2 : ℕ) (_ + _) (depth t), pow_add (2 : ℕ) _ (depth t),
    pow_mul, pow_mul, cost]
  linarith only [h₅, h₃]

end Powers

/-- A block of uniform directions, of the final order for t steps. -/
def block (G : Type*) [Fintype G] [Nonempty G] (t : ℕ) : List (Dir G) :=
  List.replicate (2 ^ t - 1) (full G)

theorem block_succ (t : ℕ) (R : List (Dir G)) :
    block G (t + 1) ++ R = block G t ++ (block G t ++ (full G :: R)) := by
  have h : 2 ^ (t + 1) - 1 = (2 ^ t - 1) + ((2 ^ t - 1) + 1) := by
    have hp : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
    rw [pow_succ]
    omega
  unfold block
  rw [h, List.replicate_add, List.replicate_add]
  simp only [List.replicate_one, List.append_assoc, List.cons_append, List.nil_append]

variable {I : Type*} {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replacing a family of t repeated directions by 2^t − 1 independent
    uniform directions. R records all outer directions held in reserve. -/
theorem Mixing.iterate (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i) ++ R) f) ^ (2 ^ depth t) ≤
      box (block G t ++ R) f + cost t * (ε + 1 / S.card) := by
  induction t generalizing R with
  | zero => simp [block, depth, cost, Finset.expect_const hS]
  | succ t ih =>
    let A := fun i => List.replicate t (Q i)
    let U := block G t
    let T := full G :: R
    let δ := ε + 1 / S.card
    let Y := 𝔼 i ∈ S, 𝔼 j ∈ S, box (A i ++ (A j ++ T)) f
    let Z := 𝔼 j ∈ S, box (A j ++ (U ++ T)) f
    have hsecond : Y ^ (2 ^ depth t) ≤ Z + cost t * δ := by
      unfold Y Z
      rw [Finset.expect_comm]
      refine (avg_pow S hS (depth t) _).trans ?_
      have hpt (j : I) (_ : j ∈ S) :
          (𝔼 i ∈ S, box (A i ++ (A j ++ T)) f) ^ (2 ^ depth t) ≤
          box (A j ++ (U ++ T)) f + cost t * δ := by
        rw [box_perm (List.perm_append_comm_assoc (A j) U T)]
        exact ih (A j ++ T)
      refine (Finset.expect_le_expect hpt).trans_eq ?_
      rw [Finset.expect_add_distrib, Finset.expect_const hS]
    rw [block_succ]
    refine three_powers t ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hm.merge_suffix hε hS t R hf)
      hsecond (ih (U ++ T))
    · apply Finset.expect_nonneg
      intro i _
      exact box_nonneg (by simp [List.replicate_succ]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro i _
      apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp) f
    · exact Finset.expect_le hS fun _ _ => Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp [T]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · exact add_nonneg hε (by positivity)

/-- The final uniform box is exactly the ambient Gowers power. -/
theorem Mixing.concat (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    {t : ℕ} (ht : 0 < t) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i)) f) ^ (2 ^ depth t) ≤
      gowersNorm (2 ^ t - 1) f ^ (2 ^ (2 ^ t - 1)) + cost t * (ε + 1 / S.card) := by
  have hpow : 1 < (2 : ℕ) ^ t := one_lt_pow₀ (by decide) ht.ne'
  have he := hm.iterate hε hS t [] hf
  simpa only [List.append_nil, block, box_uniform_pow _ (Nat.sub_pos_of_lt hpow)] using he

end Chowla.Witness
end
end

-- Chowla.Witness.Cyclic
/-! # The coprime step estimate on a cyclic group -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

open Chowla.Join

variable {L P p q : ℕ} [NeZero L] {S : Finset ℕ}

/-- A cyclic direction sampled using multiples in canonical representatives. -/
def grid (L : ℕ) [NeZero L] (p : ℕ) : Dir (ZMod L) :=
  ⟨multiples L p, multiples_nonempty L p⟩

theorem shifted_crt (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (F : ZMod L → ℝ) (hF : ∀ x, |F x| ≤ 1) (b d : ZMod L) :
    (𝔼 a ∈ multiples L p, 𝔼 c ∈ multiples L q, F (d - c - (b - a))) ≤
      (𝔼 t, F t) + 32 * (P : ℝ)^2 / L := by
  have h := crt_mean_sub hP hL hp hp' hq hq' hpq (fun t => (F (t + (d - b)) : ℂ))
    (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hF _)
  have hr := (Complex.re_le_norm _).trans h
  simp only [Complex.sub_re, re_avg, Complex.ofReal_re] at hr
  have hshift : (𝔼 t, F (t + (d - b))) = 𝔼 t, F t :=
    Fintype.expect_equiv (Equiv.addRight (d - b)) _ _ (fun _ => rfl)
  rw [hshift] at hr
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp hr))
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro c _
  congr 1
  abel

theorem coprime_mixing (hP : 0 < P) (hL : 4 * P ≤ L)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j) :
    Mixing S (grid L) (32 * (P : ℝ)^2 / L) := by
  intro i hi j hj hne F hF
  obtain ⟨hi₁, hi₂⟩ := hband i hi
  obtain ⟨hj₁, hj₂⟩ := hband j hj
  simp only [pairs, grid, Finset.expect_product, step]
  rw [Finset.expect_comm]
  apply Finset.expect_le (multiples_nonempty L i)
  intro b _
  rw [← avg_cycle (multiples L j) (multiples L i) (multiples L j)]
  exact Finset.expect_le (multiples_nonempty L j) fun d _ =>
    shifted_crt hP hL hi₁ hi₂ hj₁ hj₂ (hc i hi j hj hne) F hF b d

/-- Concatenate all the local cyclic directions. The resulting Gowers
    order is exactly 2^s − 1. -/
theorem cyclic_join (hP : 0 < P) (hL : 4 * P ≤ L) (hS : S.Nonempty)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j)
    {s : ℕ} (hs : 0 < s) {f : ZMod L → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, box (List.replicate s (grid L p)) f) ^ (2 ^ depth s) ≤
      gowersNorm (2 ^ s - 1) f ^ (2 ^ (2 ^ s - 1)) +
        cost s * (32 * (P : ℝ)^2 / L + 1 / S.card) :=
  (coprime_mixing hP hL hband hc).concat (by positivity) hS hs hf

end Chowla.Witness
end
end
