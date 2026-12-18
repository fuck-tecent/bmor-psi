import Mathlib
import Conjectures.Erdos.P1101.PlanePivots

open scoped Classical BigOperators RealInnerProductSpace Topology
open Module Filter

namespace Conjectures.Erdos.P1101
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {I : Type*} {ℓ n p N m D₀ : ℕ} {α₀ C b₀ K₁ M₁ c₀ ε₀ η A₁ : ℝ}
variable {w : I → ℝ} {J L : Finset I} {Y : I → Submodule ℝ V}
variable {S : Submodule ℝ (V →ₗ[ℝ] V)} {basis : HSBasis S} {Q : I → V →ₗ[ℝ] V}

def HasCluster (w : I → ℝ) (J : Finset I) (Y : I → Submodule ℝ V)
    (D₀ : ℕ) (α₀ : ℝ) (m : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 1 ≤ (m : ℝ) * t ^ (2 * D₀) ∧
    ∃ W : Submodule ℝ V, (finrank ℝ W : ℝ) ≤ α₀ * (m : ℝ) ∧
      8 * t ≤ ∑ i ∈ J.filter (fun i =>
        ∃ u ∈ Y i, ‖u‖ = 1 ∧ ‖Wᗮ.starProjection u‖ ≤ t ^ (2 * D₀)), w i

namespace PlaneApprox

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (F : E →ₗ[ℝ] E →ₗ[ℝ] E) (seed : E) {s : ℝ}

def term : ℕ → E
  | 0 => seed
  | r + 1 => ∑ a : Fin (r + 1), F (term a.val) (term (r - a.val))

def series (N : ℕ) := ∑ a ∈ Finset.range (N + 1), term F seed a

theorem term_succ (r : ℕ) : term F seed (r + 1) =
    ∑ a ∈ Finset.range (r + 1), F (term F seed a) (term F seed (r - a)) := by
  rw [term]
  exact Fin.sum_univ_eq_sum_range (fun a => F (term F seed a) (term F seed (r - a))) _

theorem series_succ (r : ℕ) : series F seed (r + 1) = series F seed r + term F seed (r + 1) :=
  Finset.sum_range_succ _ _

theorem series_conv (r : ℕ) : series F seed (r + 1) = seed +
    ∑ a ∈ Finset.range (r + 1), F (term F seed a) (series F seed (r - a)) := by
  induction r with
  | zero => simp [series, term_succ, Finset.sum_range_succ, term]
  | succ r ih =>
    rw [series_succ, ih, term_succ, Finset.sum_range_succ _ (r + 1),
      Finset.sum_range_succ (fun a => F (term F seed a) (series F seed (r + 1 - a))) (r + 1)]
    have he : series F seed 0 = term F seed 0 := by simp [series]
    rw [Nat.sub_self, he, ← add_assoc, ← add_assoc, add_assoc seed, ← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro a ha
    have hle := Finset.mem_range.mp ha
    rw [show r + 1 - a = r - a + 1 by omega, series_succ, map_add]

theorem catalan_le (r : ℕ) : (catalan r : ℝ) ≤ 4 ^ r := by
  exact_mod_cast (show catalan r ≤ 4 ^ r by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _))

theorem tail_factor (r : ℕ) : ((r : ℝ) + 1) * (4 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  have hr : (r : ℝ) + 1 ≤ 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r))
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

variable {F seed}

theorem term_catalan (hs : 0 < s) (hseed : ‖seed‖ ≤ s)
    (hF : ∀ x y, ‖F x y‖ ≤ ‖x‖ * ‖y‖ / (16 * s)) (r : ℕ) :
    ‖term F seed r‖ ≤ s * (catalan r : ℝ) / 16 ^ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simpa [term] using hseed
    | succ r =>
      rw [term, catalan_succ, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a _
      rw [Nat.cast_mul]
      apply (hF _ _).trans
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (ih a.val a.isLt)
        (ih (r - a.val) (by omega)) (norm_nonneg _) (by positivity)) (by positivity)) ?_
      have he : (16 : ℝ) ^ (r + 1) = 16 ^ a.val * 16 ^ (r - a.val) * 16 := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt), pow_succ]
      rw [he]
      field_simp
      exact le_of_eq (by ring)

theorem term_bound (hs : 0 < s) (hseed : ‖seed‖ ≤ s)
    (hF : ∀ x y, ‖F x y‖ ≤ ‖x‖ * ‖y‖ / (16 * s)) (r : ℕ) :
    ‖term F seed r‖ ≤ s * (4 : ℝ) ^ (-(r : ℤ)) := by
  apply (term_catalan hs hseed hF r).trans
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (catalan_le r) hs.le)
    (by positivity)).trans ?_
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc, ← mul_pow]
  norm_num

def err (s η : ℝ) (r : ℕ) := 2 * s * η + 2 * s * (1 / 2 : ℝ) ^ r

theorem err_weight (hs : 0 < s) (hη : 0 ≤ η) {a r : ℕ} (ha : a ≤ r) :
    (4 : ℝ) ^ (-(a : ℤ)) * err s η (r - a) ≤ (1 / 2 : ℝ) ^ a * err s η r := by
  have he : (4 : ℝ) ^ (-(a : ℤ)) = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a := by
    rw [zpow_neg, zpow_natCast, ← mul_pow, ← inv_pow]; norm_num
  have hpow : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (r - a) = (1 / 2 : ℝ) ^ r := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold err
  rw [mul_add, mul_left_comm _ (2 * s) ((1 / 2 : ℝ) ^ (r - a)), hpow]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) le_rfl

theorem geometric_half (r : ℕ) : ∑ a ∈ Finset.range r, (1 / 2 : ℝ) ^ a ≤ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ, ← Finset.sum_mul, pow_zero]
    linarith

set_option maxHeartbeats 800000 in
theorem series_error (hs : 0 < s) (hη : 0 ≤ η) (hseed : ‖seed‖ ≤ s)
    (hF : ∀ x y, ‖F x y‖ ≤ ‖x‖ * ‖y‖ / (16 * s)) {z e : E} (hz : ‖z‖ ≤ s)
    (he : ‖e‖ ≤ s * η) (hid : z = seed + F z z + e) (N : ℕ) :
    ‖z - series F seed N‖ ≤ err s η N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero =>
      have heq : series F seed 0 = seed := by simp [series, term]
      rw [heq, err, pow_zero]
      exact (norm_sub_le _ _).trans (by nlinarith)
    | succ r =>
      have hpos : 0 ≤ err s η r := by unfold err; positivity
      have hfirst : ‖F (z - series F seed r) z‖ ≤ err s η r / 16 := by
        apply (hF _ _).trans
        refine (div_le_div_of_nonneg_right (mul_le_mul (ih r (by omega)) hz
          (norm_nonneg _) hpos) (by positivity)).trans ?_
        field_simp
        exact le_rfl
      have hsum : ‖∑ a ∈ Finset.range (r + 1),
          F (term F seed a) (z - series F seed (r - a))‖ ≤ 2 * (err s η r / 16) := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ a ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ a * (err s η r / 16) := by
            apply Finset.sum_le_sum
            intro a ha
            have ha' := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
            apply (hF _ _).trans
            refine (div_le_div_of_nonneg_right (mul_le_mul (term_bound hs hseed hF a)
              (ih (r - a) (by omega)) (norm_nonneg _) (by positivity)) (by positivity)).trans ?_
            have hb := err_weight hs hη ha'
            rw [mul_assoc, mul_comm 16 s, mul_div_mul_left _ _ hs.ne', ← mul_div_assoc]
            exact div_le_div_of_nonneg_right hb (by norm_num)
          _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact geometric_half _
      have heq : z - series F seed (r + 1) = e + F (z - series F seed r) z +
          ∑ a ∈ Finset.range (r + 1), F (term F seed a) (z - series F seed (r - a)) := by
        rw [series_conv, map_sub, LinearMap.sub_apply]
        simp_rw [map_sub, Finset.sum_sub_distrib]
        have hex : F (series F seed r) z = ∑ a ∈ Finset.range (r + 1), F (term F seed a) z := by
          rw [series, map_sum, LinearMap.sum_apply]
        rw [hex]
        conv => lhs; lhs; rw [hid]
        abel
      rw [heq]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add he hfirst)) hsum).trans ?_)
      unfold err
      rw [pow_succ]
      nlinarith [mul_nonneg hs.le (show 0 ≤ (1 / 2 : ℝ) ^ r by positivity)]

end Series

section Spectrum

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

set_option maxHeartbeats 700000 in
theorem spectral_cut (T : E →ₗ[ℝ] H) {d budget : ℝ} (hd : 0 < d)
    (htrace : LinearMap.trace ℝ E (T.adjoint ∘ₗ T) ≤ budget) :
    ∃ P : Submodule ℝ H, finrank ℝ P ≤ ⌈budget / d ^ 2⌉₊ ∧
      ∀ x, ‖Pᗮ.starProjection (T x)‖ ≤ d * ‖x‖ := by
  let A := T ∘ₗ T.adjoint
  have hsym : A.IsSymmetric := by
    intro x y
    change ⟪T (T.adjoint x), y⟫ = ⟪x, T (T.adjoint y)⟫
    rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  let onb := hsym.eigenvectorBasis rfl
  let μ := hsym.eigenvalues rfl
  have he : ∀ a, A (onb a) = μ a • onb a := hsym.apply_eigenvectorBasis rfl
  have hμ : ∀ a, μ a = ‖T.adjoint (onb a)‖ ^ 2 := by
    intro a
    rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left]
    change μ a = ⟪onb a, A (onb a)⟫
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, onb.orthonormal.1]
    ring
  have ht : ∑ a, μ a ≤ budget := by
    rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ onb] at htrace
    simpa only [← show A = T ∘ₗ T.adjoint from rfl, he, real_inner_smul_right,
      real_inner_self_eq_norm_sq, onb.orthonormal.1, one_pow, mul_one] using htrace
  let high := Finset.univ.filter fun a => d ^ 2 < μ a
  let P := Submodule.span ℝ (Set.range fun a : high => onb a)
  refine ⟨P, ?_, ?_⟩
  · have hc : (high.card : ℝ) * d ^ 2 ≤ budget := by
      calc
        _ = ∑ _a ∈ high, d ^ 2 := by simp
        _ ≤ ∑ a ∈ high, μ a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2.le
        _ ≤ ∑ a, μ a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun a _ _ => by rw [hμ]; positivity
        _ ≤ _ := ht
    refine (finrank_range_le_card (R := ℝ) (fun a : high => onb a)).trans ?_
    rw [Fintype.card_coe]
    exact_mod_cast ((le_div_iff₀ (by positivity : 0 < d ^ 2)).mpr hc).trans (Nat.le_ceil _)
  have hlow : ∀ y ∈ Pᗮ, ‖T.adjoint y‖ ≤ d * ‖y‖ := by
    intro y hy
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left, mul_pow,
      ← onb.sum_sq_inner_left, Finset.mul_sum]
    change ⟪y, A y⟫ ≤ _
    rw [← onb.sum_inner_mul_inner y (A y)]
    apply Finset.sum_le_sum
    intro a _
    rw [← hsym, he, real_inner_smul_left, real_inner_comm y (onb a)]
    by_cases ha : d ^ 2 < μ a
    · have hm : onb a ∈ P := Submodule.subset_span ⟨⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ha⟩⟩, rfl⟩
      have hz := (Submodule.mem_orthogonal P y).mp hy _ hm
      rw [real_inner_comm y (onb a)] at hz
      simp [hz]
    · rw [← mul_left_comm, ← pow_two]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt ha) (sq_nonneg _)
  intro x
  let y := Pᗮ.starProjection (T x)
  have hy : y ∈ Pᗮ := Pᗮ.starProjection_apply_mem _
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with hz | hp
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    ‖y‖ * ‖y‖ = ⟪y, T x⟫ := by
      have hpj := Pᗮ.inner_starProjection_left_eq_right y (T x)
      rw [Submodule.starProjection_eq_self_iff.mpr hy] at hpj
      rw [hpj, ← pow_two, ← real_inner_self_eq_norm_sq]
    _ ≤ d * ‖y‖ * ‖x‖ := by
      rw [← LinearMap.adjoint_inner_left]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hlow y hy) (norm_nonneg _)))
    _ = _ := by ring

end Spectrum

abbrev Stack (V : Type*) (ℓ : ℕ) := PiLp 2 (fun _ : Fin ℓ => V)

def stackEval (basis : HSBasis S) (xs : Fin ℓ → V) : (V →ₗ[ℝ] V) →ₗ[ℝ] Stack V ℓ where
  toFun R := WithLp.toLp 2 fun a => evalOpLinear basis (xs a) R
  map_add' R D := by ext a; exact map_add (evalOpLinear basis (xs a)) R D
  map_smul' c R := by ext a; exact map_smul (evalOpLinear basis (xs a)) c R

theorem stackEval_apply (basis : HSBasis S) (xs : Fin ℓ → V) (R : V →ₗ[ℝ] V) (a : Fin ℓ) :
    stackEval basis xs R a = evalOp basis (xs a) R := rfl

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem stack_bound (z : Stack V ℓ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ a, ‖z a‖ ≤ b) :
    ‖z‖ ≤ Real.sqrt ℓ * b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun a _ => pow_le_pow_left₀
    (norm_nonneg _) (hz a) 2)).trans_eq (by simp)

section StackSpectrum

local instance hsHilbertCore : InnerProductSpace.Core ℝ (V →ₗ[ℝ] V) := hsCore V
local instance hsHilbertNorm : NormedAddCommGroup (V →ₗ[ℝ] V) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
local instance hsHilbertSpace : InnerProductSpace ℝ (V →ₗ[ℝ] V) := InnerProductSpace.ofCore (hsCore V).toCore

theorem stack_cut (basis : HSBasis S) (xs : Fin ℓ → V) (ht : ∀ a, isTest basis C (xs a))
    {d : ℝ} (hd : 0 < d) : ∃ P : Submodule ℝ (Stack V ℓ), finrank ℝ P ≤ ⌈ℓ * C / d ^ 2⌉₊ ∧
      ∀ R, ‖Pᗮ.starProjection (stackEval basis xs R)‖ ≤ d * hsNorm R := by
  let onb := stdOrthonormalBasis ℝ (V →ₗ[ℝ] V)
  have hparse : ∀ D, ∑ a, hsInner (onb a) D ^ 2 = hsNormSq D := by
    intro D
    rw [← hsNorm_sq]
    exact onb.sum_sq_inner_right D
  apply spectral_cut (stackEval basis xs) hd
  rw [LinearMap.trace_eq_sum_inner _ onb]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    PiLp.norm_sq_eq_of_L2, stackEval_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a : Fin ℓ, C := by
      apply Finset.sum_le_sum
      intro a _
      rw [evalOpHsNormSq_basis basis (xs a) onb hparse]
      exact (ht a).2
    _ = _ := by simp

end StackSpectrum

section Polynomials

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {σ τ : Type} [Fintype σ]
variable {param : σ → I → ℝ} {d f : ℕ} {X Z : I → E}

def monomialAt (param : σ → I → ℝ) (a : σ → ℕ) (i : I) := ∏ j, param j i ^ a j

def Box (param : σ → I → ℝ) (d : ℕ) (X : I → E) : Prop :=
  ∃ coeff : (σ → Fin (d + 1)) → E, ∀ i,
    X i = ∑ a, monomialAt param (fun j => (a j).val) i • coeff a

theorem box_monomial (param : σ → I → ℝ) (a : σ → ℕ) (ha : ∀ j, a j ≤ d) (x : E) :
    Box param d (fun i => monomialAt param a i • x) := by
  let idx : σ → Fin (d + 1) := fun j => ⟨a j, Nat.lt_succ_of_le (ha j)⟩
  refine ⟨fun b => if b = idx then x else 0, fun i => ?_⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx]
  · intro b _ hne
    simp [hne]
  · simp

theorem box_sum [Fintype τ] {X : τ → I → E} (hX : ∀ j, Box param d (X j)) :
    Box param d (fun i => ∑ j, X j i) := by
  unfold Box at hX
  choose coeff he using hX
  refine ⟨fun a => ∑ j, coeff j a, fun i => ?_⟩
  simp_rw [he, Finset.smul_sum]
  exact Finset.sum_comm

theorem Box.mono (hX : Box param d X) (hle : d ≤ f) : Box param f X := by
  obtain ⟨coeff, he⟩ := hX
  rw [funext he]
  apply box_sum (X := fun a i => monomialAt param (fun j => (a j).val) i • coeff a)
  intro a
  exact box_monomial _ _ (fun j => (Nat.le_of_lt_succ (a j).isLt).trans hle) _

theorem box_variable (param : σ → I → ℝ) (idx : σ) (x : E) :
    Box param 1 (fun i => param idx i • x) := by
  let a := fun j => if j = idx then 1 else 0
  have he : monomialAt param a = param idx := by
    funext i
    simp [monomialAt, a]
  rw [← show (fun i => monomialAt param a i • x) = (fun i => param idx i • x) by rw [he]]
  exact box_monomial _ _ (by intro j; unfold a; split <;> decide) x

theorem box_weighted (hX : Box param d X) (hZ : Box param f Z) (idx : σ)
    (A : E →ₗ[ℝ] E →ₗ[ℝ] E) : Box param (d + f + 1) (fun i => param idx i • A (X i) (Z i)) := by
  obtain ⟨cx, hx⟩ := hX
  obtain ⟨cz, hz⟩ := hZ
  simp_rw [hx, hz, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  apply box_sum
  intro a
  apply box_sum
  intro b
  let e := fun j => (a j).val + (b j).val + if j = idx then 1 else 0
  have hb : ∀ j, e j ≤ d + f + 1 := by
    intro j
    have ha := (a j).isLt
    have hc := (b j).isLt
    unfold e
    split <;> omega
  convert box_monomial param e hb (A (cx b) (cz a)) using 1
  funext i
  have hi : ∏ j, param j i ^ (if j = idx then 1 else 0 : ℕ) = param idx i := by
    simp
  simp only [smul_smul, monomialAt, e, pow_add, Finset.prod_mul_distrib, hi]
  congr 1
  ring

omit [FiniteDimensional ℝ V] in
theorem box_plane (hX : Box param d X) (out : E →ₗ[ℝ] V) :
    ∃ W : Submodule ℝ V, finrank ℝ W ≤ (d + 1) ^ Fintype.card σ ∧ ∀ i, out (X i) ∈ W := by
  obtain ⟨coeff, he⟩ := hX
  let vec := fun a => out (coeff a)
  refine ⟨Submodule.span ℝ (Set.range vec), (finrank_range_le_card vec).trans ?_, ?_⟩
  · simp
  · intro i
    rw [he, map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (f := vec) a))

end Polynomials

section SeriesPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 800000 in
theorem series_plane (P : Submodule ℝ E) (seed : I → E) (hseed : ∀ i, seed i ∈ P)
    (B : I → Fin ℓ → Fin ℓ → ℝ) (A : Fin ℓ → Fin ℓ → E →ₗ[ℝ] E →ₗ[ℝ] E)
    (F : I → E →ₗ[ℝ] E →ₗ[ℝ] E) (hF : ∀ i x y, F i x y = ∑ j, ∑ k, B i j k • A j k x y)
    (out : E →ₗ[ℝ] V) (N : ℕ) :
    ∃ W : Submodule ℝ V, finrank ℝ W ≤ (2 * N + 2) ^ (finrank ℝ P + ℓ ^ 2) ∧
      ∀ i, out (series (F i) (seed i) N) ∈ W := by
  let onb := stdOrthonormalBasis ℝ P
  let key := Fin (finrank ℝ P) ⊕ (Fin ℓ × Fin ℓ)
  let param : key → I → ℝ := Sum.elim (fun a i => onb.repr ⟨seed i, hseed i⟩ a)
    (fun jk i => B i jk.1 jk.2)
  have hbase : Box param 1 seed := by
    have he : seed = fun i => ∑ a, param (.inl a) i • (onb a : E) := by
      funext i
      have hex := congrArg P.subtype (onb.sum_repr ⟨seed i, hseed i⟩)
      rw [map_sum] at hex
      simp only [map_smul] at hex
      exact hex.symm
    rw [he]
    exact box_sum (X := fun a i => param (.inl a) i • (onb a : E))
      fun a => box_variable param (.inl a) _
  have hterm : ∀ r, Box param (2 * r + 1) (fun i => term (F i) (seed i) r) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      cases r with
      | zero => simpa only [term, mul_zero, zero_add] using hbase
      | succ r =>
        have he : ∀ i, term (F i) (seed i) (r + 1) = ∑ a : Fin (r + 1),
            F i (term (F i) (seed i) a.val) (term (F i) (seed i) (r - a.val)) := by
          intro i
          rw [term]
        simp_rw [he, hF]
        apply box_sum
        intro a
        apply box_sum
        intro j
        apply box_sum
        intro k
        exact (box_weighted (ih a.val a.isLt) (ih (r - a.val) (by omega))
          (Sum.inr (j, k)) (A j k)).mono (by omega)
  have hseries : Box param (2 * N + 1) (fun i => series (F i) (seed i) N) := by
    simp_rw [series, ← Fin.sum_univ_eq_sum_range]
    exact box_sum (X := fun a : Fin (N + 1) => fun i => term (F i) (seed i) a.val)
      fun a => (hterm a.val).mono (by omega)
  simpa only [key, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, pow_two,
    Nat.add_assoc, one_add_one_eq_two] using box_plane hseries out

end SeriesPlane

def cutSize (ℓ : ℕ) (K : ℝ) := 1 / (16 * (ℓ : ℝ) * K * Real.sqrt ℓ)

def varCount (ℓ : ℕ) (C K : ℝ) := ⌈(ℓ : ℝ) * C / cutSize ℓ K ^ 2⌉₊ + ℓ ^ 2

def planeDim (v N : ℕ) := (2 * N + 2) ^ v

theorem cut_pos (hℓ : 0 < ℓ) (hK : 1 ≤ K₁) : 0 < cutSize ℓ K₁ := by
  have hk : 0 < K₁ := by linarith
  unfold cutSize
  positivity

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem stack_l1 (x : Stack V ℓ) : ∑ j, ‖x j‖ ≤ Real.sqrt ℓ * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin ℓ => (1 : ℝ))
    (fun j => ‖x j‖)

variable (G : (V →ₗ[ℝ] V) →ₗ[ℝ] Stack V ℓ) (B : Fin ℓ → Fin ℓ → ℝ)

def component (j k : Fin ℓ) : Stack V ℓ →ₗ[ℝ] Stack V ℓ →ₗ[ℝ] Stack V ℓ :=
  LinearMap.mk₂ ℝ (fun x y => G (rankOne (x j) (y k)))
    (by intro x z y; rw [← map_add]; congr 1; ext v; simp [rankOne_apply, smul_add])
    (by intro c x y; rw [← map_smul]; congr 1; ext v; simp [rankOne_apply, smul_comm _ c])
    (by intro x y z; rw [← map_add]; congr 1; ext v; simp [rankOne_apply, inner_add_left, add_smul])
    (by intro c x y; rw [← map_smul]; congr 1; ext v; simp [rankOne_apply, real_inner_smul_left, mul_smul])

def bilinear : Stack V ℓ →ₗ[ℝ] Stack V ℓ →ₗ[ℝ] Stack V ℓ :=
  ∑ j, ∑ k, B j k • component G j k

omit [FiniteDimensional ℝ V] in
theorem bilinear_apply (x y : Stack V ℓ) :
    bilinear G B x y = ∑ j, ∑ k, B j k • component G j k x y := by
  simp only [bilinear, LinearMap.sum_apply, LinearMap.smul_apply]

omit [FiniteDimensional ℝ V] in
theorem bilinear_self (x : Stack V ℓ) : bilinear G B x x = G (PivotTable.synth x.ofLp B) := by
  rw [bilinear_apply]
  simp only [PivotTable.synth, map_sum, map_smul]
  rfl

theorem bilinear_bound (hℓ : 0 < ℓ) (hK : 1 ≤ K₁) (hB : ∀ j k, |B j k| ≤ K₁)
    (hG : ∀ R, ‖G R‖ ≤ cutSize ℓ K₁ * hsNorm R) (x y : Stack V ℓ) :
    ‖bilinear G B x y‖ ≤ ‖x‖ * ‖y‖ / (16 * Real.sqrt ℓ) := by
  have hk : 0 < K₁ := by linarith
  have hd := cut_pos hℓ hK
  rw [bilinear_apply]
  calc
    _ ≤ ∑ j, ∑ k, K₁ * cutSize ℓ K₁ * (‖x j‖ * ‖y k‖) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      apply mul_le_mul (hB j k) _ (norm_nonneg _) hk.le
      rw [← hsNorm_rankOne]
      exact hG _
    _ = K₁ * cutSize ℓ K₁ * ((∑ j, ‖x j‖) * ∑ k, ‖y k‖) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ K₁ * cutSize ℓ K₁ * ((Real.sqrt ℓ * ‖x‖) * (Real.sqrt ℓ * ‖y‖)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (stack_l1 x) (stack_l1 y)
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm (Real.sqrt ℓ), ← pow_two, Real.sq_sqrt (by positivity), cutSize]
      field_simp

theorem perp_le_dist {W : Submodule ℝ V} (x : V) {y : V} (hy : y ∈ W) :
    ‖Wᗮ.starProjection x‖ ≤ ‖x - y‖ := by
  have hz : Wᗮ.starProjection y = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hy, sub_self]
  simpa only [map_sub, hz, sub_zero] using Wᗮ.norm_starProjection_apply_le (x - y)

theorem normalized_direction {W Y : Submodule ℝ V} {x : V} {δ : ℝ} (hb : 0 < b₀)
    (hx : x ∈ Y) (hfirst : b₀ ≤ ‖x‖) (hnear : ‖Wᗮ.starProjection x‖ ≤ δ) :
    ∃ u ∈ Y, ‖u‖ = 1 ∧ ‖Wᗮ.starProjection u‖ ≤ δ / b₀ := by
  have hp := hb.trans_le hfirst
  refine ⟨‖x‖⁻¹ • x, Y.smul_mem _ hx, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div]
    exact div_le_div₀ ((norm_nonneg _).trans hnear) hnear hb hfirst

theorem stack_columns (state : PivotResidual basis Y Q J C b₀ K₁ M₁ ℓ n) {i : I}
    (hmem : Q i ∈ S) : (stackEval basis state.xs (Q i)).ofLp = state.Z i := by
  funext j
  rw [stackEval_apply, state.columns, evalOp_of_mem basis hmem]

theorem stack_equation (state : PivotResidual basis Y Q J C b₀ K₁ M₁ ℓ n) {i : I}
    (hi : i ∈ J) (hmem : Q i ∈ S) (P : Submodule ℝ (Stack V ℓ)) :
    let z := stackEval basis state.xs (Q i)
    let low := Pᗮ.starProjection.toLinearMap.comp (stackEval basis state.xs)
    z = P.starProjection z + bilinear low (state.B i) z z + low (state.R i) := by
  intro z low
  rw [bilinear_self, show z.ofLp = state.Z i from stack_columns state hmem, state.residual i hi,
    map_sub, add_assoc, add_sub_cancel]
  change z = P.starProjection z + Pᗮ.starProjection z
  rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]

end PlaneApprox

open PlaneApprox

set_option maxHeartbeats 1200000 in
theorem plane_approx (state : PivotResidual basis Y Q J C b₀ K₁ M₁ ℓ n)
    (hmem : ∀ i ∈ J, Q i ∈ S) (hcol : ∀ i ∈ J, state.Z i ⟨0, state.len_pos⟩ ∈ Y i)
    (hb : 0 < b₀) (hη : 0 ≤ η)
    (hsmall : ∀ i ∈ J, ∀ j, ‖evalOp basis (state.xs j) (state.R i)‖ ≤ η) (N : ℕ) :
    ∃ W : Submodule ℝ V, finrank ℝ W ≤ planeDim (varCount ℓ C K₁) N ∧
      ∀ i ∈ J, ∃ u ∈ Y i, ‖u‖ = 1 ∧ ‖Wᗮ.starProjection u‖ ≤
        (2 * Real.sqrt ℓ * η + 2 * Real.sqrt ℓ * (2 : ℝ) ^ (-(N : ℤ))) / b₀ := by
  have hℓ := state.len_pos
  obtain ⟨P, hdim, hlow⟩ := stack_cut basis state.xs state.tests (cut_pos hℓ state.K_ge)
  let G := Pᗮ.starProjection.toLinearMap.comp (stackEval basis state.xs)
  let z := fun i => stackEval basis state.xs (Q i)
  let seed := fun i => P.starProjection (z i)
  let F := fun i => bilinear G (state.B i)
  let idx : Fin ℓ := ⟨0, hℓ⟩
  let out : Stack V ℓ →ₗ[ℝ] V := PiLp.projₗ 2 (fun _ : Fin ℓ => V) idx
  obtain ⟨W, hw, hW⟩ := series_plane P seed (fun i => P.starProjection_apply_mem _) state.B
    (component G) F (fun i => bilinear_apply G (state.B i)) out N
  refine ⟨W, hw.trans (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hdim _)), ?_⟩
  intro i hi
  have hz : (z i).ofLp = state.Z i := stack_columns state (hmem i hi)
  have hnorm : ‖z i‖ ≤ Real.sqrt ℓ := by
    simpa only [mul_one] using stack_bound (z i) zero_le_one (by rw [hz]; exact state.column_norm hi)
  have he : ‖G (state.R i)‖ ≤ Real.sqrt ℓ * η :=
    (Pᗮ.norm_starProjection_apply_le _).trans (stack_bound _ hη (hsmall i hi))
  have herr := series_error (by positivity : 0 < Real.sqrt ℓ) hη
    ((P.norm_starProjection_apply_le (z i)).trans hnorm)
    (bilinear_bound G (state.B i) hℓ state.K_ge (state.bounded i hi) hlow)
    hnorm he (stack_equation state hi (hmem i hi) P) N
  apply normalized_direction hb (hcol i hi) (state.first i hi)
  apply (perp_le_dist _ (hW i)).trans
  rw [← hz]
  change ‖out (z i) - out (series (F i) (seed i) N)‖ ≤ _
  rw [← map_sub, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
  exact (PiLp.norm_apply_le _ idx).trans herr

namespace PlaneApprox

def scaleT (D₀ N : ℕ) : ℝ := (2 : ℝ) ^ (-(N : ℝ) / (4 * (D₀ : ℝ)))

theorem scaleT_pow (D₀ N : ℕ) : scaleT D₀ N = ((2 : ℝ) ^ (-1 / (4 * (D₀ : ℝ)) : ℝ)) ^ N := by
  rw [scaleT, ← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  ring

theorem scaleT_sq (hD : 0 < D₀) (N : ℕ) :
    (scaleT D₀ N ^ (2 * D₀)) ^ 2 = (2 : ℝ) ^ (-(N : ℤ)) := by
  rw [scaleT, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_intCast]
  push_cast
  congr 1
  field_simp
  ring

theorem choose_degree (v : ℕ) {s : ℝ} (hs : 0 < s) (hD : 0 < D₀) (hα : 0 < α₀)
    (hc : 0 < c₀) (hb : 0 < b₀) (hε : 0 < ε₀) :
    ∃ N : ℕ, 1 ≤ N ∧ 0 < scaleT D₀ N ∧ scaleT D₀ N ≤ 1 ∧
      8 * scaleT D₀ N ≤ ε₀ / 2 ∧ 16 * scaleT D₀ N * (planeDim v N : ℝ) / c₀ ≤ α₀ / 2 ∧
      2 * s * (2 : ℝ) ^ (-(N : ℤ)) ≤ b₀ * scaleT D₀ N ^ (2 * D₀) / 2 := by
  let q := (2 : ℝ) ^ (-1 / (4 * (D₀ : ℝ)) : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hpoly := tendsto_pow_const_mul_const_pow_of_lt_one v hq.le hq1
  obtain ⟨N, hN, hsize, hcost, htail⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((hlim.eventually (gt_mem_nhds (by positivity : 0 < ε₀ / 16))).and
      ((hpoly.eventually (gt_mem_nhds (by positivity : 0 < α₀ * c₀ / (32 * (4 : ℝ) ^ v)))).and
        (hlim.eventually (gt_mem_nhds (by positivity : 0 < b₀ / (4 * s))))))).exists
  have ht : scaleT D₀ N = q ^ N := scaleT_pow _ _
  have ht0 : 0 < scaleT D₀ N := ht.symm ▸ pow_pos hq N
  have ht1 : scaleT D₀ N ≤ 1 := by rw [ht]; exact pow_le_one₀ hq.le hq1.le
  refine ⟨N, hN, ht0, ht1, ?_, ?_, ?_⟩
  · change q ^ N < ε₀ / 16 at hsize
    rw [ht]; linarith
  · change (N : ℝ) ^ v * q ^ N < α₀ * c₀ / (32 * 4 ^ v) at hcost
    have hd : (planeDim v N : ℝ) ≤ (4 * (N : ℝ)) ^ v := by
      unfold planeDim
      push_cast
      gcongr
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [div_le_iff₀ hc]
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 16 * scaleT D₀ N)).trans ?_
    rw [ht, mul_pow]
    linarith only [(lt_div_iff₀ (by positivity)).mp hcost]
  · change q ^ N < b₀ / (4 * s) at htail
    have hpow := (pow_le_of_le_one ht0.le ht1 (by omega : 2 * D₀ ≠ 0)).trans
      (ht.le.trans htail.le)
    rw [← scaleT_sq hD]
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hpow)
      (pow_nonneg ht0.le (2 * D₀))]

theorem large_dimension (D : ℕ) {t : ℝ} (ht : 0 < t) (hα : 0 < α₀) (D₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, 0 < (m : ℝ) ∧ (D : ℝ) ≤ α₀ * m / 2 ∧ 1 ≤ (m : ℝ) * t ^ (2 * D₀) := by
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_gt_atTop 0),
    hnat.eventually (eventually_ge_atTop (2 * (D : ℝ) / α₀)),
    hnat.eventually (eventually_ge_atTop (1 / t ^ (2 * D₀)))] with m hm hd ht'
  exact ⟨hm, by linarith only [(div_le_iff₀ hα).mp hd], (div_le_iff₀ (by positivity)).mp ht'⟩

def Near (Y W : Submodule ℝ V) (δ : ℝ) : Prop :=
  ∃ u ∈ Y, ‖u‖ = 1 ∧ ‖Wᗮ.starProjection u‖ ≤ δ

theorem Near.mono {Y W W' : Submodule ℝ V} {δ : ℝ} (h : Near Y W δ) (hle : W ≤ W') : Near Y W' δ := by
  obtain ⟨u, hu, hn, he⟩ := h
  refine ⟨u, hu, hn, (perp_le_dist _ (hle (W.starProjection_apply_mem u))).trans ?_⟩
  rwa [Submodule.starProjection_orthogonal_val] at he

theorem cluster_of_near (hw : ∀ i ∈ L, 0 ≤ w i) (hsub : J ⊆ L) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hm : 1 ≤ (m : ℝ) * t ^ (2 * D₀)) {W : Submodule ℝ V} (hd : (finrank ℝ W : ℝ) ≤ α₀ * m)
    (hnear : ∀ i ∈ J, Near (Y i) W (t ^ (2 * D₀))) (hmass : 8 * t ≤ ∑ i ∈ J, w i) :
    HasCluster w L Y D₀ α₀ m := by
  refine ⟨t, ht, ht1, hm, W, hd, hmass.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)⟩
  · exact fun i hi => Finset.mem_filter.mpr ⟨hsub hi, hnear i hi⟩
  · exact fun i hi _ => hw i (Finset.mem_filter.mp hi).1

theorem no_cluster_subset (hw : ∀ i ∈ L, 0 ≤ w i) (hsub : J ⊆ L)
    (hno : ¬ HasCluster w L Y D₀ α₀ m) : ¬ HasCluster w J Y D₀ α₀ m := by
  rintro ⟨t, ht, ht1, hm, W, hd, hmass⟩
  apply hno
  exact cluster_of_near hw ((Finset.filter_subset _ _).trans hsub) ht ht1 hm hd
    (fun i hi => (Finset.mem_filter.mp hi).2) hmass

set_option maxHeartbeats 900000 in
theorem greedy_trim {t cost : ℝ} {D : ℕ} (hw : ∀ i ∈ L, 0 ≤ w i)
    (hno : ¬ HasCluster w L Y D₀ α₀ m) (ht : 0 < t) (ht1 : t ≤ 1)
    (hm : 1 ≤ (m : ℝ) * t ^ (2 * D₀)) (hc : 0 < cost)
    (hcap : 8 * t / cost * D + D ≤ α₀ * (m : ℝ)) (good : Finset I → Prop)
    (hcover : ∀ J ⊆ L, good J → ∃ W : Submodule ℝ V, finrank ℝ W ≤ D ∧
      ∀ i ∈ J, Near (Y i) W (t ^ (2 * D₀))) :
    ∃ drop ⊆ L, (∑ i ∈ drop, w i) < 8 * t ∧
      ∀ J ⊆ L \ drop, cost ≤ ∑ i ∈ J, w i → ¬ good J := by
  let mass := fun J : Finset I => ∑ i ∈ J, w i
  let candidates := L.powerset.filter fun J => mass J < 8 * t ∧ ∃ W : Submodule ℝ V,
    (finrank ℝ W : ℝ) ≤ mass J / cost * D ∧ ∀ i ∈ J, Near (Y i) W (t ^ (2 * D₀))
  have hempty : ∅ ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_, ⊥, ?_, ?_⟩
    · simpa [mass] using (show 0 < 8 * t by positivity)
    · simp [mass]
    · simp
  obtain ⟨drop, hdrop, hmax⟩ := Finset.exists_max_image candidates mass ⟨∅, hempty⟩
  obtain ⟨hsub, hlt, W, hW, hwnear⟩ := Finset.mem_filter.mp hdrop
  have hd := Finset.mem_powerset.mp hsub
  refine ⟨drop, hd, hlt, ?_⟩
  intro J hJ hcost hgood
  have hj := hJ.trans Finset.sdiff_subset
  obtain ⟨U, hU, hunear⟩ := hcover J hj hgood
  have hdis : Disjoint drop J := Finset.disjoint_left.mpr fun _ hi hmem => (Finset.mem_sdiff.mp (hJ hmem)).2 hi
  have hadd : mass (drop ∪ J) = mass drop + mass J := Finset.sum_union hdis
  have hle : (finrank ℝ (W ⊔ U : Submodule ℝ V) : ℝ) ≤ mass drop / cost * D + D := by
    have hsu := Submodule.finrank_sup_add_finrank_inf_eq W U
    have hn : finrank ℝ (W ⊔ U : Submodule ℝ V) ≤ finrank ℝ W + D := by omega
    exact (show (finrank ℝ (W ⊔ U : Submodule ℝ V) : ℝ) ≤ (finrank ℝ W : ℝ) + D by
      exact_mod_cast hn).trans (add_le_add hW le_rfl)
  have hnear : ∀ i ∈ drop ∪ J, Near (Y i) (W ⊔ U) (t ^ (2 * D₀)) := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (hwnear i h).mono le_sup_left
    · exact (hunear i h).mono le_sup_right
  have hsub' := Finset.union_subset hd hj
  have hsmall : mass (drop ∪ J) < 8 * t := by
    by_contra! hbig
    apply hno
    refine cluster_of_near hw hsub' ht ht1 hm (hle.trans (le_trans ?_ hcap)) hnear hbig
    gcongr
  have hnew : drop ∪ J ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', hsmall, W ⊔ U, hle.trans ?_, hnear⟩
    have hr : 1 ≤ mass J / cost := (one_le_div hc).mpr hcost
    rw [hadd, add_div, add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hr)
  have hmax' := hmax _ hnew
  change cost ≤ mass J at hcost
  linarith

structure TrimFamily (w : I → ℝ) (L : Finset I) (Y : I → Submodule ℝ V) (basis : HSBasis S)
    (Q : I → V →ₗ[ℝ] V) (p D₀ m : ℕ) (α₀ C : ℝ) : Prop where
  nonneg : ∀ i ∈ L, 0 ≤ w i
  no_cluster : ¬ HasCluster w L Y D₀ α₀ m
  mem : ∀ i ∈ L, Q i ∈ S
  supported : ∀ i ∈ L, isSupportedOn (Y i) (Q i)
  rank : ∀ i ∈ L, finrank ℝ (Y i) ≤ p
  tests : ∀ i ∈ L, ∀ x ∈ Y i, ‖x‖ ≤ 1 → isTest basis C x

theorem TrimFamily.subset (data : TrimFamily w L Y basis Q p D₀ m α₀ C) (hsub : J ⊆ L) :
    TrimFamily w J Y basis Q p D₀ m α₀ C where
  nonneg := fun i hi => data.nonneg i (hsub hi)
  no_cluster := no_cluster_subset data.nonneg hsub data.no_cluster
  mem := fun i hi => data.mem i (hsub hi)
  supported := fun i hi => data.supported i (hsub hi)
  rank := fun i hi => data.rank i (hsub hi)
  tests := fun i hi => data.tests i (hsub hi)

def MissesSmall (w : I → ℝ) (L : Finset I) (Y : I → Submodule ℝ V) (basis : HSBasis S)
    (Q : I → V →ₗ[ℝ] V) (C b₀ K₁ M₁ c₀ η : ℝ) (ℓ n m : ℕ) : Prop :=
  ∀ J ⊆ L, c₀ / (2 * (m : ℝ)) ≤ ∑ i ∈ J, w i →
    ∀ state : PivotResidual basis Y Q J C b₀ K₁ M₁ ℓ n,
      ¬ (∀ i ∈ J, ∀ j, ‖evalOp basis (state.xs j) (state.R i)‖ ≤ η)

theorem small_trim_at (data : TrimFamily w L Y basis Q p D₀ m α₀ C) (hb : 0 < b₀) (hc : 0 < c₀)
    (hm : 0 < (m : ℝ)) (hη : 0 ≤ η) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hscale : 1 ≤ (m : ℝ) * t ^ (2 * D₀))
    (hsize : (planeDim (varCount ℓ C K₁) N : ℝ) ≤ α₀ * m / 2)
    (hcost : 16 * t * (planeDim (varCount ℓ C K₁) N : ℝ) / c₀ ≤ α₀ / 2)
    (herr : (2 * Real.sqrt ℓ * η + 2 * Real.sqrt ℓ * (2 : ℝ) ^ (-(N : ℤ))) / b₀ ≤ t ^ (2 * D₀))
    (M₁ : ℝ) (n : ℕ) :
    ∃ drop ⊆ L, (∑ i ∈ drop, w i) < 8 * t ∧ MissesSmall w (L \ drop) Y basis Q C b₀ K₁ M₁ c₀ η ℓ n m := by
  let D := planeDim (varCount ℓ C K₁) N
  let good := fun J => ∃ state : PivotResidual basis Y Q J C b₀ K₁ M₁ ℓ n,
    ∀ i ∈ J, ∀ j, ‖evalOp basis (state.xs j) (state.R i)‖ ≤ η
  have hcover : ∀ J ⊆ L, good J → ∃ W : Submodule ℝ V, finrank ℝ W ≤ D ∧
      ∀ i ∈ J, Near (Y i) W (t ^ (2 * D₀)) := by
    rintro J hsub ⟨state, hsmall⟩
    have hcol : ∀ i ∈ J, state.Z i ⟨0, state.len_pos⟩ ∈ Y i := by
      intro i hi
      rw [state.columns]
      exact (data.supported _ (hsub hi)).2 _
    obtain ⟨W, hd, hn⟩ := plane_approx state (data.subset hsub).mem hcol hb hη hsmall N
    refine ⟨W, hd, ?_⟩
    intro i hi
    obtain ⟨u, hu, hunit, hdist⟩ := hn i hi
    exact ⟨u, hu, hunit, hdist.trans herr⟩
  have hcap : 8 * t / (c₀ / (2 * (m : ℝ))) * D + D ≤ α₀ * m := by
    rw [show 8 * t / (c₀ / (2 * (m : ℝ))) * D = 16 * t * D / c₀ * m by field_simp; ring]
    change 16 * t * D / c₀ ≤ α₀ / 2 at hcost
    change (D : ℝ) ≤ α₀ * m / 2 at hsize
    linarith only [mul_le_mul_of_nonneg_right hcost hm.le, hsize]
  obtain ⟨drop, hd, hwt, hmiss⟩ := greedy_trim data.nonneg data.no_cluster ht ht1 hscale
    (by positivity) hcap good hcover
  exact ⟨drop, hd, hwt, fun J hsub hw state he => hmiss J hsub hw ⟨state, he⟩⟩

end PlaneApprox

universe u v

theorem small_residual_trimming (p n : ℕ) (C K₁ M₁ : ℝ) (hℓ : 0 < ℓ) (hD : 0 < D₀)
    (hα : 0 < α₀) (hc : 0 < c₀) (hb : 0 < b₀) (hε : 0 < ε₀) :
    ∃ N : ℕ, 1 ≤ N ∧ 8 * scaleT D₀ N ≤ ε₀ / 2 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] {I : Type v} {w : I → ℝ} {L : Finset I} {Y : I → Submodule ℝ V}
      {S : Submodule ℝ (V →ₗ[ℝ] V)} {basis : HSBasis S} {Q : I → V →ₗ[ℝ] V},
      TrimFamily w L Y basis Q p D₀ m α₀ C →
      ∃ drop ⊆ L, (∑ i ∈ drop, w i) < 8 * scaleT D₀ N ∧
        MissesSmall w (L \ drop) Y basis Q C b₀ K₁ M₁ c₀ η ℓ n m := by
  let s := Real.sqrt ℓ
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨N, hN, ht, ht1, hεt, hcost, htail⟩ := choose_degree (varCount ℓ C K₁) hs hD hα hc hb hε
  let t := scaleT D₀ N
  let η := b₀ * t ^ (2 * D₀) / (4 * s)
  have hη : 0 < η := by unfold η t; positivity
  have herr : (2 * s * η + 2 * s * (2 : ℝ) ^ (-(N : ℤ))) / b₀ ≤ t ^ (2 * D₀) := by
    have he : 2 * s * η = b₀ * t ^ (2 * D₀) / 2 := by unfold η; field_simp; ring
    rw [div_le_iff₀ hb, he]
    unfold t
    linarith
  refine ⟨N, hN, hεt, η, hη, ?_⟩
  filter_upwards [large_dimension (planeDim (varCount ℓ C K₁) N) ht hα D₀] with m hm
  intro V instNorm instInner instFin I w L Y S basis Q data
  exact small_trim_at data hb hc hm.1 hη.le ht ht1 hm.2.2 hm.2.1 hcost herr M₁ n

namespace PlaneApprox

theorem error_mass (state : PivotResidual basis Y Q J C b₀ K₁ M₁ ℓ n)
    (hsub : J ⊆ L) (hw : ∀ i ∈ J, 0 ≤ w i) (hη : 0 < η)
    (hmiss : MissesSmall w L Y basis Q C b₀ K₁ M₁ c₀ η ℓ n m)
    (hmass : c₀ / (m : ℝ) ≤ ∑ i ∈ J, w i) :
    (∑ i ∈ J, w i) * η ^ 2 / 2 ≤
      ∑ i ∈ J, w i * ∑ j, ‖evalOp basis (state.xs j) (state.R i)‖ ^ 2 := by
  let small := fun i => ∀ j, ‖evalOp basis (state.xs j) (state.R i)‖ ≤ η
  have hlt : ∑ i ∈ J.filter small, w i < c₀ / (2 * (m : ℝ)) := by
    apply lt_of_not_ge
    intro hlarge
    have hJ := Finset.filter_subset small J
    exact hmiss _ (hJ.trans hsub) hlarge (state.restrictTo hJ) (fun i hi => (Finset.mem_filter.mp hi).2)
  have hhalf : (∑ i ∈ J, w i) / 2 ≤ ∑ i ∈ J.filter (fun i => ¬ small i), w i := by
    rw [show c₀ / (2 * (m : ℝ)) = c₀ / m / 2 by ring] at hlt
    linarith only [hmass, hlt, Finset.sum_filter_add_sum_filter_not J small w]
  rw [show (∑ i ∈ J, w i) * η ^ 2 / 2 = (∑ i ∈ J, w i) / 2 * η ^ 2 by ring]
  apply (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)).trans
  rw [Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i hi
  split
  · rename_i hbad
    obtain ⟨j, hj⟩ := not_forall.mp hbad
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hη.le (le_of_not_ge hj) 2).trans
      (Finset.single_le_sum (f := fun k => ‖evalOp basis (state.xs k) (state.R i)‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j))) (hw i hi)
  · exact mul_nonneg (hw i hi) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def gain (ℓ p : ℕ) (C M η : ℝ) := η ^ 4 / (8 * (ℓ : ℝ) ^ 2 * C ^ 2 * (p : ℝ) * M ^ 2)

theorem gain_pos (hℓ : 0 < ℓ) (hp : 0 < p) (hC : 0 < C) (hM : 1 ≤ M₁) (hη : 0 < η) :
    0 < gain ℓ p C M₁ η := by
  have hM' : 0 < M₁ := by linarith
  unfold gain
  positivity

theorem pairs_gain {W pairs : ℝ} (hℓ : 0 < ℓ) (hp : 0 < p) (hC : 0 < C)
    (hM : 1 ≤ M₁) (hη : 0 < η) (hW : 0 < W) (hpairs : 0 ≤ pairs)
    (htr : W * η ^ 2 / 2 ≤ (ℓ : ℝ) * C * Real.sqrt pairs) :
    W * p * M₁ ^ 2 * (gain ℓ p C M₁ η * W) < pairs := by
  have hM' : 0 < M₁ := by linarith
  have hh := pow_le_pow_left₀ (by positivity) htr 2
  rw [mul_pow, Real.sq_sqrt hpairs] at hh
  unfold gain
  field_simp
  linarith only [hh, show 0 < W ^ 2 * η ^ 4 by positivity]

theorem selected_weight (z : I → ℝ) {u₁ : ℝ} (hu : 0 < u₁) (hM : 1 ≤ M₁)
    (hw : ∀ i ∈ J, 0 ≤ w i) (hz : ∀ i ∈ J, |z i| ≤ M₁)
    (hmass : c₀ / (m : ℝ) ≤ ∑ i ∈ J, w i)
    (hbig : u₁ * (∑ i ∈ J, w i) < ∑ i ∈ J, w i * z i ^ 2) :
    c₀ * u₁ / (2 * M₁ ^ 2) / m ≤ ∑ i ∈ J.filter (fun i => Real.sqrt (u₁ / 2) ≤ |z i|), w i := by
  let chosen := J.filter (fun i => Real.sqrt (u₁ / 2) ≤ |z i|)
  have hbound : ∑ i ∈ J, w i * z i ^ 2 ≤
      (∑ i ∈ chosen, w i) * M₁ ^ 2 + (∑ i ∈ J, w i) * (u₁ / 2) := by
    unfold chosen
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← sq_abs]
    split
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (hw i hi) (by positivity))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hz i hi) 2) (hw i hi)
    · rename_i hlo
      rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      exact (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hlo) 2).trans_eq
        (Real.sq_sqrt (by positivity))
  have hm' : 0 < M₁ := by linarith
  change _ ≤ ∑ i ∈ chosen, w i
  rw [show c₀ * u₁ / (2 * M₁ ^ 2) / m = c₀ / m * u₁ / (2 * M₁ ^ 2) by ring,
    div_le_iff₀ (by positivity)]
  linarith only [hbig, hbound, mul_le_mul_of_nonneg_right hmass hu.le]

set_option maxHeartbeats 600000 in
theorem rank_descent (data : TrimFamily w L Y basis Q p D₀ m α₀ C)
    (hp : 0 < p) (hC : 0 < C) (hm : 0 < (m : ℝ)) (hc : 0 < c₀) (hη : 0 < η)
    (hmiss : MissesSmall w L Y basis Q C b₀ K₁ M₁ c₀ η ℓ (n + 1) m)
    (hsub : J ⊆ L) (hmass : c₀ / (m : ℝ) ≤ ∑ i ∈ J, w i)
    (state : PivotResidual basis Y Q J C b₀ K₁ M₁ ℓ (n + 1)) :
    let u₁ := gain ℓ p C M₁ η
    let b₁ := Real.sqrt (u₁ / 2)
    ∃ J' ⊆ J, c₀ * u₁ / (2 * M₁ ^ 2) / m ≤ ∑ i ∈ J', w i ∧
      Nonempty (PivotResidual basis Y Q J' C b₀ (K₁ + (1 + (ℓ : ℝ) * K₁) ^ 2 / b₁)
        (M₁ + M₁ ^ 2 / b₁) (ℓ + 1) n) := by
  intro u₁ b₁
  have hu := gain_pos state.len_pos hp hC state.M_ge hη
  have hb : 0 < b₁ := Real.sqrt_pos.mpr (half_pos hu)
  have hJ := data.subset hsub
  have htr := (error_mass state hsub hJ.nonneg hη hmiss hmass).trans (state.eval_bound w)
  have hcov := pairs_gain state.len_pos hp hC state.M_ge hη ((div_pos hc hm).trans_le hmass)
    (hsPairs_nonneg w J state.R) htr
  obtain ⟨x, ht, hbig⟩ := exists_pivot basis state.R hJ.nonneg state.supported hJ.rank
    state.norm_le hJ.tests hcov
  let J' := J.filter (fun i => b₁ ≤ |⟪state.R i x, x⟫|)
  have hsel : J' ⊆ J := Finset.filter_subset _ _
  have hpiv : ∀ i ∈ J', b₁ ≤ |⟪state.R i x, x⟫| := fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨next, _⟩ := pivotResidual_step state ht hb hsel hpiv
  refine ⟨J', hsel, ?_, ⟨next⟩⟩
  exact selected_weight (fun i => ⟪state.R i x, x⟫) hu state.M_ge hJ.nonneg
    (fun i hi => (quadratic_le_hsNorm _ ht.1).trans (state.norm_le i hi)) hmass hbig

def Excluded (w : I → ℝ) (L : Finset I) (Y : I → Submodule ℝ V) (basis : HSBasis S)
    (Q : I → V →ₗ[ℝ] V) (C b₀ K₁ M₁ c₀ : ℝ) (ℓ n m : ℕ) : Prop :=
  ∀ J ⊆ L, c₀ / (m : ℝ) ≤ ∑ i ∈ J, w i → ¬ Nonempty (PivotResidual basis Y Q J C b₀ K₁ M₁ ℓ n)

theorem exclude_zero (hη : 0 < η) (hc : 0 < c₀)
    (hmiss : MissesSmall w L Y basis Q C b₀ K₁ M₁ c₀ η ℓ 0 m) :
    Excluded w L Y basis Q C b₀ K₁ M₁ c₀ ℓ 0 m := by
  rintro J hsub hmass ⟨state⟩
  have hle : c₀ / (2 * (m : ℝ)) ≤ c₀ / m := by
    rw [show c₀ / (2 * (m : ℝ)) = c₀ / m / 2 by ring]
    exact half_le_self (by positivity)
  apply hmiss J hsub (hle.trans hmass) state
  intro i hi j
  rw [state.zero_of_rank rfl hi, ← evalOpLinear_apply, map_zero, norm_zero]
  exact hη.le

theorem combine_drop {drop₀ drop₁ : Finset I} (h₀ : drop₀ ⊆ L) (h₁ : drop₁ ⊆ L \ drop₀)
    (hw₀ : ∑ i ∈ drop₀, w i ≤ ε₀ / 2) (hw₁ : ∑ i ∈ drop₁, w i ≤ ε₀ / 2)
    (hex : Excluded w ((L \ drop₀) \ drop₁) Y basis Q C b₀ K₁ M₁ c₀ ℓ n m) :
    ∃ drop ⊆ L, (∑ i ∈ drop, w i) ≤ ε₀ ∧ Excluded w (L \ drop) Y basis Q C b₀ K₁ M₁ c₀ ℓ n m := by
  refine ⟨drop₀ ∪ drop₁, Finset.union_subset h₀ (h₁.trans Finset.sdiff_subset), ?_, ?_⟩
  · have hdis : Disjoint drop₀ drop₁ := Finset.disjoint_left.mpr
      fun _ hi hj => (Finset.mem_sdiff.mp (h₁ hj)).2 hi
    rw [Finset.sum_union hdis]
    linarith
  · have he : L \ (drop₀ ∪ drop₁) = (L \ drop₀) \ drop₁ := by ext; simp; tauto
    rwa [he]

end PlaneApprox

set_option maxHeartbeats 900000 in
theorem uniform_trimming (hp : 0 < p) (hD : 0 < D₀) (hα : 0 < α₀) (hC : 0 < C)
    (hb : 0 < b₀) (n : ℕ) : ∀ {ℓ : ℕ} {K₁ M₁ c₀ ε₀ : ℝ},
      0 < ℓ → 1 ≤ K₁ → 1 ≤ M₁ → 0 < c₀ → 0 < ε₀ →
      ∀ᶠ m : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V] {I : Type v} {w : I → ℝ} {L : Finset I} {Y : I → Submodule ℝ V}
        {S : Submodule ℝ (V →ₗ[ℝ] V)} {basis : HSBasis S} {Q : I → V →ₗ[ℝ] V},
        TrimFamily w L Y basis Q p D₀ m α₀ C →
        ∃ drop ⊆ L, (∑ i ∈ drop, w i) ≤ ε₀ ∧
          Excluded w (L \ drop) Y basis Q C b₀ K₁ M₁ c₀ ℓ n m := by
  induction n with
  | zero =>
    intro ℓ K₁ M₁ c₀ ε₀ hℓ hK hM hc hε
    obtain ⟨N, _, ht, η, hη, hsmall⟩ := small_residual_trimming.{u,v} p 0 C K₁ M₁ hℓ hD hα hc hb hε
    filter_upwards [hsmall] with m hsmall'
    intro V instNorm instInner instFin I w L Y S basis Q data
    obtain ⟨drop, hdrop, hmass, hmiss⟩ := hsmall' data
    exact ⟨drop, hdrop, hmass.le.trans (ht.trans (half_le_self hε.le)), exclude_zero hη hc hmiss⟩
  | succ n ih =>
    intro ℓ K₁ M₁ c₀ ε₀ hℓ hK hM hc hε
    obtain ⟨N, _, ht, η, hη, hsmall⟩ := small_residual_trimming.{u,v} p (n + 1) C K₁ M₁ hℓ hD hα hc hb hε
    let u₁ := gain ℓ p C M₁ η
    let b₁ := Real.sqrt (u₁ / 2)
    have hu : 0 < u₁ := gain_pos hℓ hp hC hM hη
    have hb₁ : 0 < b₁ := Real.sqrt_pos.mpr (half_pos hu)
    have hM' : 0 < M₁ := by linarith
    have hnext := ih (ℓ := ℓ + 1) (K₁ := K₁ + (1 + (ℓ : ℝ) * K₁) ^ 2 / b₁)
      (M₁ := M₁ + M₁ ^ 2 / b₁) (c₀ := c₀ * u₁ / (2 * M₁ ^ 2)) (ε₀ := ε₀ / 2)
      (Nat.succ_pos _) (hK.trans (le_add_of_nonneg_right (by positivity)))
      (hM.trans (le_add_of_nonneg_right (by positivity))) (by positivity) (half_pos hε)
    filter_upwards [hsmall, hnext, eventually_gt_atTop (0 : ℕ)] with m hsmall' hnext' hm
    intro V instNorm instInner instFin I w L Y S basis Q data
    obtain ⟨drop₀, h₀, hw₀, hmiss⟩ := hsmall' data
    have rest := data.subset (show L \ drop₀ ⊆ L from Finset.sdiff_subset)
    obtain ⟨drop₁, h₁, hw₁, hex⟩ := hnext' rest
    apply combine_drop h₀ h₁ (hw₀.le.trans ht) hw₁
    rintro J hsub hmass ⟨state⟩
    obtain ⟨J', hsel, hmass', hstate⟩ := rank_descent rest hp hC (by positivity) hc hη hmiss
      (hsub.trans Finset.sdiff_subset) hmass state
    exact hex J' (hsel.trans hsub) hmass' hstate

theorem PlaneApprox.initial_contradiction (data : TrimFamily w L Y basis Q p D₀ m α₀ C)
    (ha : 0 < A₁) (hp : 1 ≤ p) (hm : 0 < (m : ℝ)) (hd : (finrank ℝ S : ℝ) ≤ A₁ * m)
    (hf : FrameBound w L Y (A₁ / m)) (hunit : ∀ i ∈ L, hsNorm (Q i) = 1)
    (hmass : 3 / 4 ≤ ∑ i ∈ L, w i) {drop : Finset I} (hdrop : drop ⊆ L)
    (hwt : ∑ i ∈ drop, w i ≤ 1 / 8)
    (hex : Excluded w (L \ drop) Y basis Q C (firstB A₁ p) 1 1 (firstU A₁ p / 2) 1 p m) : False := by
  have hsub : L \ drop ⊆ L := Finset.sdiff_subset
  have hrest : 5 / 8 ≤ ∑ i ∈ L \ drop, w i := by
    linarith only [hmass, hwt, Finset.sum_sdiff (f := w) hdrop]
  have keep := data.subset hsub
  obtain ⟨x, ht, hwgt, hfirst⟩ := exists_first_pivot basis Q keep.nonneg (by linarith only [hrest])
    ha hm hp hd (hf.mono data.nonneg hsub) keep.mem (fun i hi => hunit i (hsub hi))
    keep.supported keep.rank keep.tests
  let pivots := (L \ drop).filter fun i => firstB A₁ p ≤ |⟪Q i x, x⟫|
  have hsel : pivots ⊆ L \ drop := Finset.filter_subset _ _
  have selected := keep.subset hsel
  obtain ⟨state, _⟩ := pivotResidual_init ht selected.supported selected.rank
    (fun i hi => (hunit i (hsub (hsel hi))).le) hfirst
  exact hex pivots hsel (by rw [show firstU A₁ p / 2 / m = firstU A₁ p / (2 * m) by ring]; exact hwgt)
    ⟨state⟩

set_option maxHeartbeats 800000 in
theorem exists_cluster_of_frame_bound (hp : 1 ≤ p) (ha : 1 ≤ A₁) (hD : 1 ≤ D₀) (hα : 0 < α₀) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] {I : Type v} (w : I → ℝ) (J : Finset I) (Y : I → Submodule ℝ V)
      (S : Submodule ℝ (V →ₗ[ℝ] V)),
      (∀ i ∈ J, 0 ≤ w i) → 7 / 8 ≤ ∑ i ∈ J, w i → (∀ i ∈ J, finrank ℝ (Y i) ≤ p) →
      (finrank ℝ S : ℝ) ≤ A₁ * (m : ℝ) → FrameBound w J Y (A₁ / m) →
      (∀ i ∈ J, ∃ R ∈ S, R ≠ 0 ∧ isSupportedOn (Y i) R) → HasCluster w J Y D₀ α₀ m := by
  have ha' : 0 < A₁ := by linarith
  have hu : 0 < firstU A₁ p := by unfold firstU; positivity
  have hb : 0 < firstB A₁ p := div_pos hu (by positivity)
  have htrim := uniform_trimming.{u,v} hp hD hα (by positivity : 0 < 8 * A₁ ^ 2) hb p
    Nat.one_pos (le_refl 1) (le_refl 1) (half_pos hu) (by norm_num : (0 : ℝ) < 1 / 8)
  apply eventually_atTop.mp
  filter_upwards [htrim, eventually_gt_atTop (0 : ℕ)] with m htrim' hpos
  intro V instNorm instInner instFin I w J Y S hw hmass hr hd hf hsupply
  have hm : 0 < (m : ℝ) := by positivity
  let basis := hsBasis S
  obtain ⟨L, hsub, hweight, ht⟩ := trim_tests basis hw ha' hm hd hf hmass
  have hnorm : ∀ i ∈ L, ∃ R ∈ S, isSupportedOn (Y i) R ∧ hsNorm R = 1 := by
    intro i hi
    obtain ⟨R, hR, hne, hsup⟩ := hsupply i (hsub hi)
    exact normalize_supported hR hsup hne
  choose! Q hmem hsup hunit using hnorm
  by_contra hno
  have data : TrimFamily w L Y basis Q p D₀ m α₀ (8 * A₁ ^ 2) :=
    ⟨fun i hi => hw i (hsub hi), no_cluster_subset hw hsub hno, hmem, hsup,
      fun i hi => hr i (hsub hi), ht⟩
  obtain ⟨drop, hdrop, hwt, hex⟩ := htrim' data
  exact initial_contradiction data ha' hp hm hd (hf.mono hw hsub) hunit hweight hdrop hwt hex

end
end Conjectures.Erdos.P1101
