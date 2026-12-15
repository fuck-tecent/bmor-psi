import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0004
import Conjectures.Erdos.ProgressionsPort.G0012
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C006Sieve
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C019Sample

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Sieve.Cubes
/-! # Mixed moments of the block sieve on cyclic cubes -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

abbrev Vertex (s : ℕ) := Fin s → Bool

abbrev Cube (N s : ℕ) := (Fin s → ZMod N) × ZMod N

variable {N Q s : ℕ}

/-- Evaluation at a cube vertex, as an additive homomorphism. -/
def vertex (N : ℕ) (ω : Vertex s) : Cube N s →+ ZMod N where
  toFun x := x.2 + cubeShift x.1 ω
  map_zero' := by simp [cubeShift]
  map_add' x y := by
    have h (i : Fin s) : (if ω i then x.1 i + y.1 i else 0) =
        (if ω i then x.1 i else 0) + (if ω i then y.1 i else 0) := by split <;> simp
    simp only [cubeShift, Prod.fst_add, Prod.snd_add, Pi.add_apply, h, sum_add_distrib]
    abel

lemma vertex_apply (ω : Vertex s) (x : Cube N s) :
    vertex N ω x = x.2 + cubeShift x.1 ω := rfl

lemma vertex_surj (ω : Vertex s) : Function.Surjective (vertex N ω) := by
  intro x
  exact ⟨(0, x), by simp [vertex_apply, cubeShift]⟩

private lemma step_one (i : Fin s) (a : ZMod N) (ω : Vertex s) :
    cubeShift (fun j => if j = i then a else 0) ω = if ω i then a else 0 := by
  unfold cubeShift
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma vertex_pair_surj (ω τ : Vertex s) (h : ω ≠ τ) :
    Function.Surjective ((vertex N ω).prod (vertex N τ)) := by
  intro z
  obtain ⟨i, hi⟩ : ∃ i, ω i ≠ τ i := not_forall.mp (fun h' => h (funext h'))
  cases ha : ω i <;> cases hb : τ i
  · exact (hi (ha.trans hb.symm)).elim
  · exact ⟨((fun j => if j = i then z.2 - z.1 else 0), z.1), by
      simp [AddMonoidHom.prod_apply, vertex_apply, step_one, ha, hb]⟩
  · exact ⟨((fun j => if j = i then z.1 - z.2 else 0), z.2), by
      simp [AddMonoidHom.prod_apply, vertex_apply, step_one, ha, hb]⟩
  · exact (hi (ha.trans hb.symm)).elim

variable {κ J : Type*} {q : κ → ℕ}

/-- The cylinder modulus only needs to bound each *step*. The loss
in shifting a vertex is at most the number of coordinates. -/
theorem cube_small_lifts [NeZero Q] (hq : ∀ p, 2 ≤ q p) (hd : ∀ p, q p ∣ Q)
    (N s : ℕ) : SmallLifts q univ (vertex (s := s) N) (vertex Q) (s+1) := by
  intro T y
  let D := ∏ p ∈ T, q p
  have hD : 0 < D := prod_pos fun p _ => by have := hq p; omega
  let u (a : ZMod Q) := a.val % D
  have hu (a : ZMod Q) : u a ≤ D := (Nat.mod_lt _ hD).le
  let t : Cube N s := (fun i => (u (y.1 i) : ZMod N), (u y.2 : ZMod N))
  refine ⟨t, fun ω _ => ?_⟩
  let a := u y.2 + ∑ i, if ω i then u (y.1 i) else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · have hb : (∑ i, if ω i then u (y.1 i) else 0) ≤ s * D := by
      calc
        _ ≤ ∑ _ : Fin s, D := sum_le_sum fun i _ => by split; exact hu _; exact Nat.zero_le _
        _ = _ := by simp
    change u y.2 + _ ≤ (s + 1) * D
    rw [add_mul, one_mul]
    have := hu y.2
    omega
  · simp [a, vertex_apply, cubeShift, t]
  · intro p hp
    let C := ZMod.castHom (hd p) (ZMod (q p))
    have hres (z : ZMod Q) : (u z : ZMod (q p)) = C z := by
      simp only [u, C, ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [ZMod.natCast_eq_natCast_iff]
      exact Nat.mod_mod_of_dvd z.val (dvd_prod_of_mem q hp)
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hd p)]
    change _ = C (vertex Q ω y)
    simp [a, vertex_apply, cubeShift, hres]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp

/-- Error at a subset of t vertices of an s-cube. -/
def cubeError [Fintype J] (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (N s t : ℕ) : ℝ :=
  6 * (2 : ℝ)^s * (s+1) / N * expansionCost q B r t + modelError q B r t

variable [Fintype κ] [Fintype J] [NeZero N]

theorem cube_mixed (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (S : Finset (Vertex s)) (lo hi : ℕ) :
    |(𝔼 x : Cube N s, window univ lo hi (vertex N) x *
        ∏ ω ∈ S, majorant q B r (vertex N ω x).val) -
      (𝔼 x : Cube N s, window univ lo hi (vertex N) x)| ≤ cubeError q B r N s S.card := by
  let Q := ∏ p, q p
  have : NeZero Q := ⟨(show 0 < Q from prod_pos fun p _ => by have := hq p; omega).ne'⟩
  have hd (p : κ) : q p ∣ Q := dvd_prod_of_mem q (mem_univ p)
  have h := (cube_small_lifts hq hd N s).mixed
    (fun i _ => vertex_surj i) (fun i _ => vertex_surj i)
    (fun i _ j _ => vertex_pair_surj i j) hq hc hd (subset_univ S) lo hi B r hdis
  simpa [cubeError, Vertex, Fintype.card_fun] using h

end Chowla.Sieve
end
end

-- Chowla.Sieve.Gowers
/-! # Gowers bounds for the centered sieve on an interval -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

/-- Inclusion-exclusion on the set of tested forms. -/
theorem centered_moment {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]
    (U : Finset ι) (hu : U.Nonempty) (w : Ω → ℝ) (f : Ω → ι → ℝ)
    {ε : ℝ} (h : ∀ S ⊆ U, |(𝔼 x, w x * ∏ i ∈ S, f x i) - 𝔼 x, w x| ≤ ε) :
    |𝔼 x, w x * ∏ i ∈ U, (f x i - 1)| ≤ (2 : ℝ)^U.card * ε := by
  have hz : (∑ T ∈ U.powerset, (-1 : ℝ)^T.card) = 0 := by
    have he := congrArg (fun z : ℤ => (z : ℝ))
      (sum_powerset_neg_one_pow_card_of_nonempty hu)
    push_cast at he
    exact he
  have he (x : Ω) :
      w x * ∏ i ∈ U, (f x i - 1) =
      ∑ T ∈ U.powerset, (-1 : ℝ)^T.card * (w x * ∏ i ∈ U \ T, f x i - w x) := by
    rw [prod_sub (f x) (fun _ => 1) U]
    simp only [prod_const_one, mul_one, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hz, zero_mul, sub_zero, mul_sum]
    exact sum_congr rfl fun T _ => by ring
  simp only [he]
  rw [expect_sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ U.powerset, ε := by
      refine sum_le_sum fun T _ => ?_
      rw [← mul_expect, expect_sub_distrib, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      exact h _ sdiff_subset
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset]; push_cast; rfl

variable {κ J : Type*} [Fintype J]

/-- The discrepancy is supported on the half-open interval in canonical
representatives. No comparison between its endpoints and N is required. -/
def centered (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then ((majorant q B r z.val - 1 : ℝ) : ℂ) else 0

private lemma conjugation_real (j : ℕ) (a : ℝ) :
    conjugationPower j (a : ℂ) = (a : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [conjugationPower, ih]

variable {N s : ℕ}

lemma centered_product (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) (x : Cube N s) :
    mixedCubeProduct (fun _ : Vertex s => centered q B r lo hi) x.1 x.2 =
      ((window univ lo hi (vertex N) x *
        ∏ ω, (majorant q B r (vertex N ω x).val - 1) : ℝ) : ℂ) := by
  unfold mixedCubeProduct window
  split
  next h =>
    rw [one_mul, Complex.ofReal_prod]
    refine prod_congr rfl fun ω hω => ?_
    change conjugationPower _ (centered q B r lo hi (vertex N ω x)) = _
    rw [centered, ite_eq_left (h ω hω), conjugation_real]
  next h =>
    rw [zero_mul, Complex.ofReal_zero]
    push Not at h
    obtain ⟨ω, hω, hn⟩ := h
    refine prod_eq_zero hω ?_
    change conjugationPower _ (centered q B r lo hi (vertex N ω x)) = _
    rw [centered, ite_eq_right hn, map_zero]

variable [NeZero N]

lemma centered_gowersMoment (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) (s N : ℕ) [NeZero N] :
    (gowersMoment s (centered q B r lo hi (N := N))).re =
      𝔼 x : Cube N s, window univ lo hi (vertex N) x *
        ∏ ω, (majorant q B r (vertex N ω x).val - 1) := by
  let f (x : Cube N s) := mixedCubeProduct
    (fun _ : Vertex s => centered q B r lo hi) x.1 x.2
  have he : gowersMoment s (centered q B r lo hi (N := N)) = 𝔼 x, f x := by
    rw [← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
    symm
    simpa using (Finset.expect_product' (univ : Finset (Fin s → ZMod N))
      (univ : Finset (ZMod N)) (fun h z => f (h,z)))
  rw [he, expect_re]
  exact expect_congr rfl fun x _ => by rw [show f x = _ from centered_product q B r lo hi x,
    Complex.ofReal_re]

variable [Fintype κ] {q : κ → ℕ}

/-- The only analytic parameter is an explicit upper bound for the
mixed-moment errors at the finitely many sizes t ≤ 2^s. -/
theorem gowers_bound (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (lo hi : ℕ) (hs : 0 < s)
    {ε : ℝ} (he : ∀ t ≤ 2^s, cubeError q B r N s t ≤ ε) :
    gowersNorm s (centered q B r lo hi (N := N)) ^ (2^s) ≤ (2 : ℝ)^(2^s : ℕ) * ε := by
  cases s with
  | zero => omega
  | succ s =>
    rw [gowersNorm_pow, centered_gowersMoment]
    have hcV : (univ : Finset (Vertex (s+1))).card = 2^(s+1) := by
      simp [Vertex]
    refine (le_abs_self _).trans ?_
    conv_rhs => rw [← hcV]
    refine centered_moment univ univ_nonempty _
      (fun (x : Cube N (s+1)) ω => majorant q B r (vertex N ω x).val) ?_
    intro S hS
    exact (cube_mixed (N := N) hq hc B r hdis S lo hi).trans
      (he S.card ((card_le_card hS).trans hcV.le))

end Chowla.Sieve
end
end

-- Chowla.Sieve
/-! # An elementary prime majorant uniform in Gowers norms

For s,R > 0 take P ≥ 2^(R (26(R+1)2^s + 1)). The nonnegative
weight dominates log P at every prime above P after a polynomial
loss in R. Its centered restriction to any interval of canonical
representatives has s-th Gowers moment at most C(s) 2^(-R)
on every cyclic group of order N ≥ P.

All constants and thresholds are explicit. In applications one
squares a progression average before applying the majorant.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

def uniformityConstant (s : ℕ) : ℝ :=
  (2 : ℝ)^(2^s : ℕ) *
    (6 * (2 : ℝ)^s * (s+1) + modelConstant (2^s))

def fluctuation (s R P lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then (weight s R P z.val : ℂ) - 1 else 0

variable {s R P N t : ℕ}

lemma fluctuation_eq (s R P lo hi : ℕ) {N : ℕ} :
    fluctuation s R P lo hi (N := N) =
    centered Subtype.val (bands R (height s R P)) (depth R (height s R P)) lo hi := by
  funext z
  simp [fluctuation, centered, weight, sieve]

lemma cubeError_le (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) (ht : t ≤ 2^s) :
    cubeError Subtype.val (bands R (height s R P)) (depth R (height s R P)) N s t ≤
    (6 * (2 : ℝ)^s * (s+1) + modelConstant (2^s)) * (2⁻¹ : ℝ)^R := by
  have hN' : 0 < N := lt_of_lt_of_le ((Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le
    hP) hN
  unfold cubeError
  rw [add_mul]
  refine add_le_add ?_ (model_bound hR ht _)
  refine (mul_le_mul_of_nonneg_left (cost_at_scale hR hP hN ht) (by positivity)).trans ?_
  field_simp
  exact le_rfl

variable [NeZero N]

/-- Gowers uniformity with all parameters displayed. -/
theorem uniformity (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2^s) ≤
      uniformityConstant s * (2⁻¹ : ℝ)^R := by
  rw [fluctuation_eq, uniformityConstant, mul_assoc]
  exact gowers_bound (fun p => (index_prime p).two_le) index_coprime _ _
    (bands_disjoint R (height s R P)) lo hi hs (fun _ ht => cubeError_le hR hP hN ht)

/-- A convenient threshold form without taking real roots. -/
theorem uniformity_le (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : uniformityConstant s ≤ (2 : ℝ)^R * ε^(2^s : ℕ)) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  refine le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) hε
    ((uniformity hs hR hP hN lo hi).trans ?_)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact herr

/-- The full comparison certificate. The degree and constants are independent
of P, the ambient finite group, and the interval endpoints. -/
theorem prime_majorant (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) :
    (∀ n, 0 ≤ weight s R P n) ∧
    (∀ n, n.Prime → P ≤ n → Real.log P ≤ loss s R * weight s R P n) ∧
    (∀ lo hi, gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2^s) ≤
      uniformityConstant s * (2⁻¹ : ℝ)^R) :=
  ⟨weight_nonneg s R P, fun _ hp hn => prime_le_weight hR hP hp hn,
    uniformity hs hR hP hN⟩

end Chowla.Sieve
end
end

-- Chowla.Sieve.Limit
/-! # Absorbing fixed powers of the prime majorization loss

The truncation parameter can be chosen before P, uniformly for all
larger scales, cyclic groups, and interval endpoints. -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

def lossConstant (s : ℕ) : ℝ :=
  2 * (52 * (2 : ℝ)^s + 1) * Real.exp 10

lemma lossConstant_pos (s : ℕ) : 0 < lossConstant s := by unfold lossConstant; positivity

lemma uniformityConstant_nonneg (s : ℕ) : 0 ≤ uniformityConstant s := by
  have := localConstant_nonneg (2^s)
  unfold uniformityConstant modelConstant
  positivity

lemma loss_le (s : ℕ) {R : ℕ} (hR : 0 < R) :
    loss s R ≤ lossConstant s * (R : ℝ)^9 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl : (level s R : ℝ) ≤ (52 * (2 : ℝ)^s + 1) * R := by
    unfold level
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hR' (by positivity : 0 ≤ (2 : ℝ)^s)]
  unfold loss lossConstant
  calc
    _ ≤ 2 * ((52 * (2 : ℝ)^s + 1) * R) * (Real.exp 10 * (R : ℝ)^8) := by gcongr
    _ = _ := by ring

variable {s R P N : ℕ}

/-- An explicit estimate after multiplying by any prescribed power of the loss. -/
theorem power_uniformity [NeZero N] (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hN : P ≤ N) (a lo hi : ℕ) :
    (loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N))) ^ (2^s) ≤
      (lossConstant s ^ (a * 2^s) * uniformityConstant s) *
        ((R : ℝ) ^ (9 * (a * 2^s)) * (2⁻¹ : ℝ)^R) := by
  rw [mul_pow, ← pow_mul]
  have hn : 0 ≤ gowersNorm s (fluctuation s R P lo hi (N := N)) := by
    cases s with
    | zero => omega
    | succ s => exact gowersNorm_nonneg _ _
  have hc := lossConstant_pos s
  refine (mul_le_mul (pow_le_pow_left₀ (loss_pos s hR).le (loss_le s hR) (a * 2^s))
    (uniformity hs hR hP hN lo hi) (pow_nonneg hn _) (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul]
  exact le_of_eq (by ring)

/-- Fixed-order asymptotic form, with a uniform quantifier over all scales. -/
theorem eventually_power_uniformity (hs : 0 < s) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  let C := lossConstant s ^ (a * 2^s) * uniformityConstant s
  have hl : Tendsto (fun R : ℕ => C *
      ((R : ℝ) ^ (9 * (a * 2^s)) * (2⁻¹ : ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (9 * (a * 2^s))
        (by positivity : 0 ≤ (2⁻¹ : ℝ)) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds
    (pow_pos hε (2^s : ℕ)))] with R hR he
  intro P N _ hP hN lo hi
  exact le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) hε.le
    ((power_uniformity hs hR hP hN a lo hi).trans he.le)

theorem eventually_loss_uniformity (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  simpa only [pow_one] using eventually_power_uniformity hs 1 hε

end Chowla.Sieve
end
end

-- Chowla.Sieve.Quantitative
/-! # Choosing the sieve depth for exponential accuracy

A depth linear in r suffices for error at most 2⁻ʳ even after an
arbitrary fixed power of the majorization loss. The depth and the
threshold do not depend on the cyclic group or the window. -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

private lemma split_error {R t : ℕ} (h : 2*t ≤ R) :
    (2⁻¹ : ℝ)^R ≤ (3/4:ℝ)^R * (2⁻¹:ℝ)^t := by
  calc
    _ = (3/4:ℝ)^R * (2/3:ℝ)^R := by rw [← mul_pow]; norm_num
    _ ≤ (3/4:ℝ)^R * (2/3:ℝ)^(2*t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
        (by positivity)
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity)

variable {s : ℕ}

theorem calibrate_uniformity (hs : 0 < s) (a : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ r R : ℕ, C*(r+1) ≤ R →
      ∀ {P N : ℕ} [NeZero N], threshold s R ≤ P → P ≤ N → ∀ lo hi,
        loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ (2⁻¹:ℝ)^r := by
  let A := lossConstant s ^ (a * 2^s) * uniformityConstant s
  let d := 9 * (a * 2^s)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (lossConstant_pos s).le _)
    (uniformityConstant_nonneg s)
  have hl : Tendsto (fun R : ℕ => A * ((R:ℝ)^d * (3/4:ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one d (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num)).const_mul A
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds zero_lt_one))
  let C := B + 2 * 2^s
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro r R hR P N _ hP hN lo hi
  have hCR : C ≤ R := (Nat.le_mul_of_pos_right C (Nat.succ_pos r)).trans hR
  have hR' := hC.trans_le hCR
  have hb := hB R ((Nat.le_add_right B _).trans hCR)
  have hr : 2 * (r * 2^s) ≤ R := by
    refine le_trans ?_ hR
    rw [show 2 * (r * 2^s) = (2 * 2^s) * r by ring]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ _)
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) (by positivity)
  refine (power_uniformity hs hR' hP hN a lo hi).trans ?_
  calc
    _ ≤ A * ((R:ℝ)^d * ((3/4:ℝ)^R * (2⁻¹:ℝ)^(r * 2^s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (split_error hr)
        (by positivity)) hA
    _ = (A * ((R:ℝ)^d * (3/4:ℝ)^R)) * (2⁻¹:ℝ)^(r * 2^s) := by ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_of_le_one_left (by positivity) hb.le

theorem calibrate_loss (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ r R : ℕ, C*(r+1) ≤ R →
      ∀ {P N : ℕ} [NeZero N], threshold s R ≤ P → P ≤ N → ∀ lo hi,
        loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ (2⁻¹:ℝ)^r := by
  simpa only [pow_one] using calibrate_uniformity hs 1

end Chowla.Sieve
end
end

-- Chowla.LinearForms.Phase
/-! # Local phases and the normalization of interval Gowers norms

A unit phase on a subset suffices if its derivative is constant on each
family of parallel pairs in the subset. The phase need not extend to
a character of the ambient group.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

variable {G : Type*} [AddCommGroup G]

/-- Unit phases with constant increments along parallel pairs in Q. -/
structure IsFreimanPhase (Q : Finset G) (χ : G → ℂ) : Prop where
  unit : ∀ x ∈ Q, ‖χ x‖ = 1
  parallel : ∀ h x y, x ∈ Q → x + h ∈ Q → y ∈ Q → y + h ∈ Q →
    χ x * star (χ (x + h)) = χ y * star (χ (y + h))

private theorem unit_mul_star {c : ℂ} (hc : ‖c‖ = 1) : c * star c = 1 := by
  change c * starRingEnd ℂ c = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  norm_num

/-- Pull back any character by a map preserving equal pair sums on Q. -/
theorem phase_of_pair_sums {A : Type*} [AddCommMonoid A]
    (Q : Finset G) (L : G → A)
    (hL : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q,
      x + y = z + w → L x + L y = L z + L w)
    (e : A → ℂ) (he : ∀ u v, e (u + v) = e u * e v) (hu : ∀ u, ‖e u‖ = 1) :
    IsFreimanPhase Q (fun x => e (L x)) := by
  refine ⟨fun x _ => hu _, ?_⟩
  intro h x y hx hxh hy hyh
  have heq : e (L x) * e (L (y + h)) = e (L y) * e (L (x + h)) := by
    rw [← he, ← he, hL x hx (y + h) hyh y hy (x + h) hxh (by abel)]
  calc
    _ = e (L x) * star (e (L (x + h))) * (e (L (y + h)) * star (e (L (y + h)))) := by
      rw [unit_mul_star (hu _), mul_one]
    _ = (e (L x) * e (L (y + h))) * (star (e (L (x + h))) * star (e (L (y + h)))) :=
      mul_mul_mul_comm _ _ _ _
    _ = e (L y) * star (e (L (y + h))) * (e (L (x + h)) * star (e (L (x + h)))) := by
      rw [heq]
      ring
    _ = _ := by rw [unit_mul_star (hu _), mul_one]

theorem IsFreimanPhase.derivative {Q : Finset G} {χ : G → ℂ}
    (hp : IsFreimanPhase Q χ) (h : G) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ Q, x + h ∈ Q → χ x * star (χ (x + h)) = c := by
  by_cases he : ∃ x ∈ Q, x + h ∈ Q
  · obtain ⟨y, hy, hyh⟩ := he
    refine ⟨χ y * star (χ (y + h)), ?_, fun x hx hxh => hp.parallel h x y hx hxh hy hyh⟩
    rw [norm_mul, norm_star, hp.unit _ hy, hp.unit _ hyh, mul_one]
  · exact ⟨1, by simp, fun x hx hxh => False.elim (he ⟨x, hx, hxh⟩)⟩

variable [Fintype G]

/-- A supported function may be multiplied by a Freiman phase without
    changing its Gowers norm at any order at least two. -/
theorem gowersNorm_mul_phase {s : ℕ} (hs : 2 ≤ s) {Q : Finset G}
    {χ : G → ℂ} (hp : IsFreimanPhase Q χ) (f : G → ℂ) (hf : ∀ x ∉ Q, f x = 0) :
    gowersNorm s (fun x => χ x * f x) = gowersNorm s f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hs
  apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _) (gowersNorm_nonneg (j + 1) _)
    (pow_ne_zero (j + 2) (by decide : (2 : ℕ) ≠ 0))).mp
  rw [gowersNorm_derivative, gowersNorm_derivative]
  apply Finset.expect_congr rfl
  intro h _
  obtain ⟨c, hc, hd⟩ := hp.derivative h
  have hder : multiplicativeDerivative (fun x => χ x * f x) h =
      fun x => c * multiplicativeDerivative f h x := by
    funext x
    simp only [multiplicativeDerivative, star_mul]
    by_cases hx : x ∈ Q
    · by_cases hxh : x + h ∈ Q
      · rw [← hd x hx hxh]
        ring
      · simp [hf _ hxh]
    · simp [hf _ hx]
  rw [hder, gowersNorm_const_mul, hc, one_mul]

variable [DecidableEq G]

theorem restrictedGowersNorm_mul_phase {s : ℕ} (hs : 2 ≤ s) {Q : Finset G}
    {χ : G → ℂ} (hp : IsFreimanPhase Q χ) (f : G → ℂ) :
    restrictedGowersNorm s Q (fun x => χ x * f x) = restrictedGowersNorm s Q f := by
  have he : restrictTo Q (fun x => χ x * f x) = fun x => χ x * restrictTo Q f x := by
    funext x
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  unfold restrictedGowersNorm
  rw [he, gowersNorm_mul_phase hs hp _ (by intro x hx; simp [restrictTo, hx])]

/-- The ambient norm of the zero extension is at most the relative norm. -/
theorem gowersNorm_le_restricted {s : ℕ} (hs : 0 < s) (Q : Finset G) (f : G → ℂ) :
    gowersNorm s (restrictTo Q f) ≤ restrictedGowersNorm s Q f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hQ : Q.Nonempty
  · unfold restrictedGowersNorm
    apply (le_div_iff₀ (gowersNorm_restrict_one_pos j hQ)).mpr
    apply mul_le_of_le_one_right (gowersNorm_nonneg _ _)
    apply gowersNorm_le_one
    intro x
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he, restrictedGowersNorm]

/-- The reverse comparison costs at most the reciprocal density of Q. -/
theorem density_mul_restricted_le {s : ℕ} (hs : 0 < s) (Q : Finset G) (f : G → ℂ) :
    (Q.card : ℝ) / Fintype.card G * restrictedGowersNorm s Q f ≤
      gowersNorm s (restrictTo Q f) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hQ : Q.Nonempty
  · have hden := norm_expect_le_gowersNorm j (restrictTo Q (fun _ => 1))
    rw [norm_expect_restrict_one] at hden
    refine (mul_le_mul_of_nonneg_right hden (restrictedGowersNorm_nonneg j Q f)).trans_eq ?_
    rw [restrictedGowersNorm, mul_div_cancel₀ _ (gowersNorm_restrict_one_pos j hQ).ne']
  · have he := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he]

/-- A real-frequency wave, with frequency in radians. -/
noncomputable def wave (β : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((↑(β * n) : ℂ) * Complex.I)

theorem wave_add (β : ℝ) (m n : ℕ) : wave β (m + n) = wave β m * wave β n := by
  rw [wave, Nat.cast_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem norm_wave (β : ℝ) (n : ℕ) : ‖wave β n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

section Window

variable {q a N : ℕ} [NeZero q]

/-- Pair sums on a window of length at most half the period lift to ℕ.
    The individual sums may lie beyond the first period. -/
theorem window_pair_sums {Q : Finset (ZMod q)} (hq : 2 * N ≤ q)
    (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N) :
    ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, x + y = z + w →
      x.val + y.val = z.val + w.val := by
  have lift (u v : ZMod q) :
      u.val + v.val = (u + v).val ∨ u.val + v.val = (u + v).val + q := by
    rcases lt_or_ge (u.val + v.val) q with h | h
    · exact Or.inl (ZMod.val_add_of_lt h).symm
    · exact Or.inr (ZMod.val_add_val_of_le h)
  intro x hx y hy z hz w hw he
  have hxy := lift x y
  rw [he] at hxy
  have hzw := lift z w
  have hx' := hQ x hx
  have hy' := hQ y hy
  have hz' := hQ z hz
  have hw' := hQ w hw
  omega

/-- Arbitrary real frequencies give Freiman phases on short windows.
    The frequency may be unrelated to q. -/
theorem phase_of_window {Q : Finset (ZMod q)} (hq : 2 * N ≤ q)
    (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N) (β : ℝ) :
    IsFreimanPhase Q (fun x => wave β x.val) :=
  phase_of_pair_sums Q ZMod.val (window_pair_sums hq hQ) (wave β) (wave_add β) (norm_wave β)

theorem restrictedGowersNorm_wave {s : ℕ} (hs : 2 ≤ s) {Q : Finset (ZMod q)}
    (hq : 2 * N ≤ q) (hQ : ∀ x ∈ Q, a ≤ x.val ∧ x.val < a + N)
    (β : ℝ) (f : ZMod q → ℂ) :
    restrictedGowersNorm s Q (fun x => wave β x.val * f x) = restrictedGowersNorm s Q f :=
  restrictedGowersNorm_mul_phase hs (phase_of_window hq hQ β) f

end Window

end Chowla.LinearForms
end

-- Chowla.Sieve.Polynomial
/-! # Testing the sieve discrepancy against a real polynomial phase

Every pair in a half-period window with a prescribed cyclic difference
has the same lifted difference. Taking a multiplicative derivative
therefore lowers the polynomial degree on the actual support. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

/-- The standard period-one character of a real argument. -/
def ePhase (x : ℝ) : ℂ := CircleFourier.character x

@[simp] lemma ePhase_zero : ePhase 0 = 1 := by simp [ePhase]
@[simp] lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := CircleFourier.norm_character _

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * star (ePhase y) := by
  rw [ePhase, AddCircle.coe_sub, sub_eq_add_neg, CircleFourier.character_add,
    CircleFourier.character_neg]
  rfl

private lemma lower_degree {j : ℕ} {F : Polynomial ℝ} (hf : F.natDegree ≤ j+1)
    (h : ℝ) : (F - taylor h F).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  rcases (show F.natDegree ≤ k by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, leadingCoeff, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt he,
      coeff_eq_zero_of_natDegree_lt ((natDegree_taylor F h).trans_lt he), sub_self]

variable {N M j P R : ℕ} [NeZero N]

private lemma supported_delta (hM : 2*M ≤ N) (h : ZMod N) :
    ∃ d : ℝ, ∀ x : ZMod N, x.val < M → (x+h).val < M →
      ((x+h).val:ℝ) = (x.val:ℝ) + d := by
  by_cases he : ∃ y : ZMod N, y.val < M ∧ (y+h).val < M
  · obtain ⟨y, hy, hyh⟩ := he
    refine ⟨((y+h).val:ℝ) - y.val, ?_⟩
    intro x hx hxh
    have heq := LinearForms.window_pair_sums (a := 0) (Q := univ.filter
      (fun z : ZMod N => z.val < M)) hM
      (fun z hz => ⟨Nat.zero_le _, by simpa only [zero_add] using (mem_filter.mp hz).2⟩)
      (x+h) (mem_filter.mpr ⟨mem_univ _, hxh⟩) y (mem_filter.mpr ⟨mem_univ _, hy⟩)
      x (mem_filter.mpr ⟨mem_univ _, hx⟩) (y+h) (mem_filter.mpr ⟨mem_univ _, hyh⟩)
      (by abel)
    have hreal : ((x+h).val:ℝ) + y.val = x.val + ((y+h).val:ℝ) := by exact_mod_cast heq
    linarith only [hreal]
  · exact ⟨0, fun x hx hxh => False.elim (he ⟨x, hx, hxh⟩)⟩

theorem gowersNorm_polynomial (hM : 2*M ≤ N) (F : Polynomial ℝ)
    (hf : F.natDegree ≤ j) (f : ZMod N → ℂ) (hs : ∀ x, M ≤ x.val → f x = 0) :
    gowersNorm (j+1) (fun x => ePhase (F.eval x.val) * f x) =
      gowersNorm (j+1) f := by
  induction j generalizing F f with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)]
    simp only [eval_C, gowersNorm_const_mul, norm_ePhase, one_mul]
  | succ j ih =>
    apply (pow_left_inj₀ (gowersNorm_nonneg (j+1) _) (gowersNorm_nonneg (j+1) _)
      (pow_ne_zero (j+2) (by decide : (2:ℕ) ≠ 0))).mp
    rw [gowersNorm_derivative, gowersNorm_derivative]
    refine expect_congr rfl fun h _ => ?_
    obtain ⟨d, hd⟩ := supported_delta hM h
    have he : multiplicativeDerivative (fun x => ePhase (F.eval x.val) * f x) h =
        fun x => ePhase ((F - taylor d F).eval x.val) * multiplicativeDerivative f h x := by
      funext x
      simp only [multiplicativeDerivative, star_mul]
      rcases lt_or_ge x.val M with hx | hx
      · rcases lt_or_ge (x+h).val M with hxh | hxh
        · rw [eval_sub, taylor_eval, ← hd x hx hxh, ePhase_sub]
          ring
        · simp [hs _ hxh]
      · simp [hs _ hx]
    rw [he, ih _ (lower_degree hf d) _ (by
      intro x hx
      simp only [multiplicativeDerivative, hs x hx, zero_mul])]

/-- Exact density factor for any summand supported on an initial interval. -/
theorem prefix_sum {a b : ℕ} (hb : b ≤ N) (f : ℕ → ℂ) :
    (∑ x : ZMod N, if x.val ∈ Ico a b then f x.val else 0) = ∑ n ∈ Ico a b, f n := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.val) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ he => ZMod.val_injective N he) ?_ (fun _ _ => rfl)
  intro n hn
  have he : (n : ZMod N).val = n := ZMod.val_natCast_of_lt ((mem_Ico.mp hn).2.trans_le hb)
  exact ⟨(n : ZMod N), mem_filter.mpr ⟨mem_univ _, he.symm ▸ hn⟩, he⟩

theorem polynomial_discrepancy {a b : ℕ} (hb : 2*b ≤ N) (F : Polynomial ℝ)
    (hf : F.natDegree ≤ j) :
    ‖∑ n ∈ Ico a b, ePhase (F.eval n) * ((weight (j+1) R P n : ℂ) - 1)‖ ≤
      (N:ℝ) * gowersNorm (j+1) (fluctuation (j+1) R P a b (N := N)) := by
  let f := fluctuation (j+1) R P a b (N := N)
  have hs (x : ZMod N) (hx : b ≤ x.val) : f x = 0 := by
    simp [f, fluctuation, Nat.not_lt.mpr hx]
  have ht := norm_expect_le_gowersNorm j (fun x => ePhase (F.eval x.val) * f x)
  rw [gowersNorm_polynomial hb F hf f hs, Fintype.expect_eq_sum_div_card,
    ZMod.card, norm_div, Complex.norm_natCast, div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos N))] at ht
  rw [← prefix_sum (N := N) (by omega : b ≤ N)]
  refine le_of_eq_of_le (congrArg norm (sum_congr rfl fun x _ => ?_)) ht
  simp [f, fluctuation, mul_ite]

end Chowla.Sieve
end
end

-- Chowla.Sieve.Fejer
/-! # Detecting a cluster of polynomial values by one positive frequency

The square of the finite character sum pays only a single diagonal.
All constants are explicit and no trigonometric approximation is
needed. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

variable {j P D K : ℕ} {α η : ℝ}

/-- Real number within η of an integer. -/
def Near (η x : ℝ) : Prop := ∃ a : ℤ, |x - a| ≤ η

lemma near_iff (η x : ℝ) : Near η x ↔ ‖(x : UnitAddCircle)‖ ≤ η := by
  rw [UnitAddCircle.norm_eq]
  exact ⟨fun ⟨a, ha⟩ => (round_le x a).trans ha, fun h => ⟨round x, h⟩⟩

private lemma large_real {x : ℝ} (hx : Near η x) (h : 16 * K * η ≤ 1)
    {k : ℕ} (hk : k < K) : 1/2 ≤ (ePhase (k*x)).re := by
  have hx' := (near_iff _ _).mp hx
  have hη : 0 ≤ η := (norm_nonneg _).trans hx'
  have hchar : ‖ePhase (k*x)-1‖ ≤ 1/2 := by
    have he : (((k:ℝ)*x:ℝ) : UnitAddCircle) = k • (x : UnitAddCircle) := by
      simpa only [nsmul_eq_mul] using
        (AddCircle.coe_nsmul (p := (1:ℝ)) (n := k) (x := x))
    apply (CircleFourier.norm_character_sub_one_le _).trans
    rw [he]
    have hpi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
    have hu : ‖k • (x : UnitAddCircle)‖ ≤ K * η :=
      norm_nsmul_le.trans (mul_le_mul (Nat.cast_le.mpr hk.le) hx' (norm_nonneg _)
        (Nat.cast_nonneg _))
    exact (mul_le_mul hpi hu (norm_nonneg _) (by norm_num)).trans (by linarith only [h])
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans hchar)).1
  simp only [Complex.sub_re, Complex.one_re] at hl
  linarith

def harmonicSum (W : ℕ → ℝ) (N j : ℕ) (a : ℝ) : ℂ :=
  ∑ n ∈ range N, (W n : ℂ) * ePhase (a * (n:ℝ)^j)

private lemma harmonicSum_neg (W : ℕ → ℝ) (N j : ℕ) (a : ℝ) :
    harmonicSum W N j (-a) = star (harmonicSum W N j a) := by
  unfold harmonicSum
  rw [star_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [neg_mul, ← zero_sub, ePhase_sub, ePhase_zero, one_mul, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

def shortKernel (K : ℕ) (x : ℝ) : ℂ := ∑ k ∈ range K, ePhase (k*x)

lemma shortKernel_large {x : ℝ} (hx : Near η x) (h : 16 * K * η ≤ 1) :
    (K:ℝ)^2/4 ≤ ‖shortKernel K x‖^2 := by
  have hr : (K:ℝ)/2 ≤ ‖shortKernel K x‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [shortKernel, Complex.re_sum]
    calc
      _ = ∑ _k ∈ range K, (1:ℝ)/2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun k hk => large_real hx h (mem_range.mp hk)
  nlinarith only [pow_le_pow_left₀ (by positivity) hr 2]

/-- Expansion of the nonnegative weighted kernel into pair correlations. -/
theorem shortKernel_energy (W : ℕ → ℝ) (N j K : ℕ) (α : ℝ) :
    ∑ n ∈ range N, W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 =
      ∑ k ∈ range K, ∑ l ∈ range K, (harmonicSum W N j (((k:ℝ)-l)*α)).re := by
  have h (n : ℕ) :
      W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 =
        ∑ k ∈ range K, ∑ l ∈ range K, ((W n : ℂ) *
          ePhase ((((k:ℝ)-l)*α)*(n:ℝ)^j)).re := by
    have hsq (z : ℂ) : (‖z‖^2:ℝ) = (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, ← Complex.re_ofReal_mul, shortKernel, star_sum, sum_mul]
    simp only [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [show (((k:ℝ)-l)*α)*(n:ℝ)^j =
      (k:ℝ)*(α*(n:ℝ)^j) - (l:ℝ)*(α*(n:ℝ)^j) by ring, ePhase_sub]
  simp only [h, harmonicSum, Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma pair_bound {N : ℕ} {W : ℕ → ℝ}
    (hW : ∑ n ∈ range N, W n ≤ 3*P)
    (hpair : ∀ m : ℕ, 0 < m → m < K →
      8 * D * ‖harmonicSum W N j (m * α)‖ ≤ (P:ℝ))
    (k : ℕ) (hk : k < K) (l : ℕ) (hl : l < K) :
    8 * D * (harmonicSum W N j (((k:ℝ)-l)*α)).re ≤
      (if k=l then 24*D*(P:ℝ) else 0) + P := by
  by_cases he : k = l
  · subst l
    simp only [sub_self, zero_mul, harmonicSum, ePhase_zero, mul_one, Complex.re_sum,
      Complex.ofReal_re, ite_true]
    linarith only [mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg D : (0:ℝ) ≤ D),
      Nat.cast_nonneg (α := ℝ) P]
  rw [ite_eq_right he, zero_add]
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity : (0:ℝ) ≤ 8*D)).trans
  rcases lt_or_gt_of_ne he with h | h
  · rw [show ((k:ℝ)-l)*α = -(((l-k:ℕ):ℝ)*α) by rw [Nat.cast_sub h.le]; ring,
      harmonicSum_neg, norm_star]
    exact hpair (l-k) (by omega) (by omega)
  · rw [← Nat.cast_sub h.le]
    exact hpair (k-l) (by omega) (by omega)

/-- A positive frequency with large weighted sum. -/
theorem harmonic_witness {N : ℕ} (hP : 0 < P) (hD : 0 < D)
    {W : ℕ → ℝ} (hw : ∀ n, 0 ≤ W n) (hW : ∑ n ∈ range N, W n ≤ 3*P)
    (S : Finset ℕ) (hS : S ⊆ range N) (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hj : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k < 32*D ∧ (P:ℝ) ≤ 8 * D * ‖harmonicSum W N j (k * α)‖ := by
  let K := 32 * D
  have hk : 16 * (K:ℝ) * η ≤ 1 := by unfold K; push_cast; linarith only [hη]
  have hlarge : 2 * (K:ℝ)^2 * P ≤ 8 * D *
      ∑ n ∈ range N, W n * ‖shortKernel K (α*(n:ℝ)^j)‖^2 := by
    calc
      _ ≤ 2 * (K:ℝ)^2 * (D * ∑ n ∈ S, W n) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 8 * D * ∑ n ∈ S, W n * ((K:ℝ)^2/4) := by rw [← sum_mul]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left (shortKernel_large (hj n hn) hk) (hw n)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
  by_contra! h
  rw [shortKernel_energy] at hlarge
  simp only [mul_sum] at hlarge
  have hsmall (k : ℕ) (hk : k ∈ range K) :
      (∑ l ∈ range K, 8 * D * (harmonicSum W N j (((k:ℝ)-l)*α)).re) ≤
      24 * D * (P:ℝ) + K * P := by
    refine (sum_le_sum fun l hl => pair_bound hW (fun m hm hm' => (h m hm hm').le)
      k (mem_range.mp hk) l (mem_range.mp hl)).trans ?_
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hk, sum_const, card_range, nsmul_eq_mul]
  have hh := hlarge.trans (sum_le_sum hsmall)
  rw [sum_const, card_range, nsmul_eq_mul] at hh
  unfold K at hh
  push_cast at hh
  linarith only [hh, show 0 < (D:ℝ)^2 * P by positivity]

end Chowla.Sieve
end
end

-- Chowla.Sieve.Distribution
/-! # Interval distribution of the polynomial majorant

Each interval can lose an additive P/U. In particular, any subset
carrying at least P/D mass has diameter at least P/(4D) provided
P and U both exceed 4D. -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

structure Accurate (j P U : ℕ) (W : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ W n
  estimate : ∀ a b : ℕ, b ≤ 2*P → ∀ F : Polynomial ℝ, F.natDegree ≤ j →
    U * ‖∑ n ∈ Ico a b, ePhase (F.eval n) * ((W n : ℂ) - 1)‖ ≤ (P:ℝ)

variable {j P U R D T : ℕ} {W : ℕ → ℝ}

theorem accurate_sieve [NeZero (4*P)] (he : ∀ a b, 4 * U *
      gowersNorm (j+1) (fluctuation (j+1) R P a b (N := 4*P)) ≤ 1) :
    Accurate j P U (weight (j+1) R P) := by
  refine ⟨weight_nonneg _ _ _, fun a b hb F hf => ?_⟩
  apply (mul_le_mul_of_nonneg_left
    (polynomial_discrepancy (a := a) (N := 4*P) (R := R) (P := P) (by omega : 2*b ≤ 4*P) F hf)
      (Nat.cast_nonneg U)).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (he a b) (Nat.cast_nonneg (α := ℝ) P)]

theorem Accurate.interval (h : Accurate j P U W) (a b : ℕ) (hb : b ≤ 2*P) :
    U * (∑ n ∈ Ico a b, W n) ≤ U * ((b-a:ℕ):ℝ) + P := by
  have h0 := h.estimate a b hb 0 (by simp)
  simp only [eval_zero, ePhase_zero, one_mul, sum_sub_distrib, ← Complex.ofReal_sum,
    sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h0
  have hh := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg U)).trans h0
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re] at hh
  linarith only [hh]

theorem Accurate.initialSegment (h : Accurate j P U W) (hU : 0 < U) :
    ∑ n ∈ range (2*P), W n ≤ 3*P := by
  have ht := h.interval 0 (2*P) le_rfl
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at ht
  push_cast at ht
  have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hU : (0:ℝ) < U)).mp
  linarith only [ht, mul_le_mul_of_nonneg_right hU' (Nat.cast_nonneg (α := ℝ) P)]

theorem sieve_mass (hR : 0 < R) (hp : threshold j R ≤ P)
    (hcount : (P:ℝ) ≤ 8 * Real.log P * (primes P).card)
    (hcost : 8 * T * loss j R ≤ (D:ℝ))
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (primes P).card ≤ T*S.card) :
    (P:ℝ) ≤ D * ∑ n ∈ S, weight j R P n := by
  have hp' := (threshold_gt j hR).le.trans hp
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast hp')
  have hmass : ∑ _n ∈ S, Real.log P ≤ loss j R * ∑ n ∈ S, weight j R P n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨⟨hl, _⟩, hn'⟩ := mem_primes.mp (hs hn)
    exact prime_le_weight hR hp hn' hl
  calc
    _ ≤ 8 * Real.log P * (primes P).card := hcount
    _ ≤ 8 * Real.log P * ((T:ℝ) * S.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
    _ = (8 * T:ℝ) * ∑ _n ∈ S, Real.log P := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (8 * T:ℝ) * (loss j R * ∑ n ∈ S, weight j R P n) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcost (sum_nonneg fun _ _ => weight_nonneg _ _ _ _)

theorem Accurate.separated (h : Accurate j P U W) (hp : 0 < P) (hU : 4*D ≤ U)
    (hP : 4*D ≤ P) (S : Finset ℕ) (hs : S ⊆ range (2*P))
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n) :
    ∃ p ∈ S, ∃ q ∈ S, p ≤ q ∧ P ≤ 4*D*(q-p) := by
  have hp' := (Nat.cast_pos.mpr hp : (0:ℝ) < P)
  have hd : 0 < D := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, zero_mul] at hm
    exact hp'.not_ge hm
  have hne : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, mul_zero] at hm
    exact hp'.not_ge hm
  let p := S.min' hne
  let q := S.max' hne
  have hq : q ∈ S := max'_mem _ _
  have hpS : p ∈ S := min'_mem _ _
  have hpq : p ≤ q := min'_le S _ hq
  refine ⟨p, hpS, q, hq, hpq, ?_⟩
  have htop : q+1 ≤ 2*P := mem_range.mp (hs hq)
  have hsub : S ⊆ Ico p (q+1) :=
    fun n hn => mem_Ico.mpr ⟨min'_le _ _ hn, Nat.lt_succ_of_le (le_max' _ _ hn)⟩
  have hl := hm.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => h.nonneg n)) (Nat.cast_nonneg _))
  have hu := h.interval p (q+1) htop
  rw [show q+1-p = (q-p)+1 by omega, Nat.cast_add, Nat.cast_one] at hu
  have hU' : 4*(D:ℝ) ≤ U := by exact_mod_cast hU
  have hP' : 4*(D:ℝ) ≤ P := by exact_mod_cast hP
  have hpos : (0:ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hh : (P:ℝ) ≤ 4*D*((q-p:ℕ):ℝ) := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [mul_le_mul_of_nonneg_left hl hpos.le,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) D),
      mul_le_mul_of_nonneg_right hU' hp'.le,
      mul_le_mul_of_nonneg_right hP' hpos.le,
      show 0 ≤ (P:ℝ) * U by positivity]
  exact_mod_cast hh

end Chowla.Sieve
end
end

-- Chowla.Sieve.Sharpen
/-! # Sharpening a coarse denominator to the original tolerance

Sort the visits according to their nearest lifted integer. One fiber
has a large diameter by interval distribution. On that fiber the
difference between two lifted phase values is at most twice the
tolerance, without an integer error. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {P U D B j : ℕ} {η α : ℝ} {W : ℕ → ℝ}

lemma Near.round_bound {x : ℝ} (h : Near η x) : |x - round x| ≤ η := by
  obtain ⟨a, ha⟩ := h
  exact (round_le x a).trans ha

lemma Near.rescale (h : Near η (α*(P:ℝ)^j))
    {b : ℕ} (hb : b ≤ B) (a : ℤ) :
    Near (B*η) (((b:ℝ)*α-a)*(P:ℝ)^j) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨b*m-a*(P:ℤ)^j, ?_⟩
  push_cast
  rw [show ((b:ℝ)*α-a)*(P:ℝ)^j - (b*(m:ℝ)-a*(P:ℝ)^j) =
      b * (α*(P:ℝ)^j-m) by ring, abs_mul, Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr hb) hm (abs_nonneg _) (Nat.cast_nonneg _)

private lemma heavy_fiber {S : Finset ℕ} (T : Finset ℤ) (ht : T.Nonempty)
    (f : ℕ → ℤ) (hf : ∀ n ∈ S, f n ∈ T) (W : ℕ → ℝ) :
    ∃ r ∈ T, (∑ n ∈ S, W n) ≤ T.card * ∑ n ∈ S with f n = r, W n := by
  let g (r : ℤ) := ∑ n ∈ S with f n = r, W n
  obtain ⟨r, hr, hmax⟩ := exists_max_image T g ht
  refine ⟨r, hr, ?_⟩
  rw [← sum_fiberwise_of_maps_to hf]
  exact (sum_le_sum hmax).trans_eq (by rw [sum_const, nsmul_eq_mul])

private lemma power_gap {p q L : ℕ} (hj : 0 < j) (hp : P ≤ p) (hq : p ≤ q)
    (hgap : P ≤ L*(q-p)) : (P:ℝ)^j ≤ (L:ℝ)*((q:ℝ)^j - (p:ℝ)^j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hq' : (p:ℝ) ≤ q := Nat.cast_le.mpr hq
  have hp' : (P:ℝ) ≤ p := Nat.cast_le.mpr hp
  have hh := (Nat.cast_le.mpr hgap : (P:ℝ) ≤ (↑(L*(q-p)) : ℝ))
  rw [Nat.cast_mul, Nat.cast_sub hq] at hh
  calc
    _ = (P:ℝ)^k * P := pow_succ _ _
    _ ≤ (P:ℝ)^k * (L*(q-(p:ℝ))) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = L * ((P:ℝ)^k * (q-(p:ℝ))) := by ring
    _ ≤ L * ((p:ℝ)^k * (q-(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hp' _) (sub_nonneg.mpr hq')) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [pow_succ, pow_succ]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sub]
      exact sub_le_sub (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _) (Nat.cast_nonneg _)) le_rfl

/-- Number of possible nearest integers when the scaled leading
coefficient has magnitude at most B. -/
def slots (j B : ℕ) := 2 * (2^j*B + 1) + 1

theorem Accurate.sharpen (h : Accurate j P U W) (hp : 0 < P) (hj : 0 < j)
    (hU : 4*(D * slots j B) ≤ U) (hP : 4*(D * slots j B) ≤ P)
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hη : η ≤ 1) (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j))
    (hcoarse : |α| * (P:ℝ)^j ≤ B) :
    |α| * (P:ℝ)^j ≤ 8 * (D * (slots j B : ℝ)) * η := by
  let r := 2^j * B + 1
  let T := Icc (-(r:ℤ)) (r:ℤ)
  let f (n : ℕ) := round (α*(n:ℝ)^j)
  have ht : T.Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hc : T.card = slots j B := by
    unfold T slots r
    rw [Int.card_Icc]
    omega
  have hf (n : ℕ) (hn : n ∈ S) : f n ∈ T := by
    have hn' : (n:ℝ) ≤ 2*P := by exact_mod_cast (mem_primes.mp (hs hn)).1.2.le
    have hb : |α*(n:ℝ)^j| ≤ (2:ℝ)^j * B := by
      rw [abs_mul, abs_pow, Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' j) (abs_nonneg α)).trans
      rw [mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hcoarse (by positivity)
    have hn0 : |α*(n:ℝ)^j - f n| ≤ 1 := (hnear n hn).round_bound.trans hη
    have hreal : |(f n:ℝ)| ≤ (r:ℝ) := by
      unfold r
      push_cast
      rw [abs_le] at hn0 hb ⊢
      constructor <;> linarith
    have hint : |f n| ≤ (r:ℤ) := by exact_mod_cast hreal
    exact mem_Icc.mpr (abs_le.mp hint)
  obtain ⟨a, _, ha⟩ := heavy_fiber T ht f hf W
  rw [hc] at ha
  let V := S.filter fun n => f n = a
  have hvm : (P:ℝ) ≤ (↑(D * slots j B):ℝ) * ∑ n ∈ V, W n := by
    rw [Nat.cast_mul, mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D))
  have hvs : V ⊆ range (2*P) := fun n hn => mem_range.mpr
    (mem_primes.mp (hs (mem_filter.mp hn).1)).1.2
  obtain ⟨p, hpv, q, hqv, hpq, hgap⟩ := h.separated hp hU hP V hvs hvm
  have hclose (n : ℕ) (hn : n ∈ V) : |α*(n:ℝ)^j - a| ≤ η := by
    rw [← (mem_filter.mp hn).2]
    exact (hnear n (mem_filter.mp hn).1).round_bound
  have hd : |α| * ((q:ℝ)^j - (p:ℝ)^j) ≤ 2*η := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_le.mpr hpq) j
    rw [← abs_of_nonneg (sub_nonneg.mpr hpow), ← abs_mul, mul_sub, abs_le]
    have h1 := abs_le.mp (hclose p hpv)
    have h2 := abs_le.mp (hclose q hqv)
    constructor <;> linarith
  have hpow := power_gap hj (mem_primes.mp (hs (mem_filter.mp hpv).1)).1.1 hpq hgap
  refine (mul_le_mul_of_nonneg_left hpow (abs_nonneg α)).trans ?_
  rw [mul_left_comm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

end Chowla.Sieve
end
end

-- Chowla.Sieve.Harmonic
/-! # From near visits of the monomial to an integer Weyl sum -/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {j P U D A : ℕ} {W : ℕ → ℝ} {α η : ℝ}

theorem Accurate.harmonic (h : Accurate j P U W) (x : ℝ) :
    U * ‖harmonicSum W (2*P) j x - harmonicSum (fun _ => 1) (2*P) j x‖ ≤ (P:ℝ) := by
  have he := h.estimate 0 (2*P) le_rfl (C x * X^j) (natDegree_C_mul_X_pow_le _ _)
  rw [Nat.Ico_zero_eq_range] at he
  refine le_of_eq_of_le ?_ he
  unfold harmonicSum
  rw [← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_one]
  ring

/-- Extract the harmonic with a bias in reciprocal-integer form. -/
theorem Accurate.integer_harmonic (h : Accurate j P U W) (hp : 0 < P) (hd : 0 < D)
    (hU : 16*D ≤ U) (S : Finset ℕ) (hs : S ⊆ primes P)
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k < 32*D ∧
      ((↑(2*P:ℕ):ℝ) / (↑(32*D:ℕ):ℝ)) ≤
        ‖harmonicSum (fun _ => 1) (2*P) j (k*α)‖ := by
  have hs' : S ⊆ range (2*P) := fun n hn => mem_range.mpr (mem_primes.mp (hs hn)).1.2
  obtain ⟨k,hk,hk',hh⟩ := harmonic_witness hp hd h.nonneg (h.initialSegment (by omega)) S hs'
    hm hnear hη
  refine ⟨k, hk, hk', ?_⟩
  have hu : 16*(D:ℝ) ≤ U := by exact_mod_cast hU
  have he := (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (h.harmonic (k*α))
  have ht := norm_le_norm_sub_add (harmonicSum W (2*P) j (k*α))
    (harmonicSum (fun _ => 1) (2*P) j (k*α))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (↑(32*D:ℕ):ℝ))]
  push_cast
  linarith only [hh, he, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) D)]

/-- A finite leading-coefficient bound in exactly the form needed from
Weyl's inequality. The input coefficient is arbitrary. -/
def MonomialBound (j P D A : ℕ) : Prop :=
  ∀ x : ℝ, ((↑(2*P:ℕ):ℝ) / (↑(32*D:ℕ):ℝ)) ≤
    ‖harmonicSum (fun _ => 1) (2*P) j x‖ →
      ∃ q : ℕ, 0 < q ∧ q ≤ A ∧ ∃ a : ℤ,
        |q*x-a| * (P:ℝ)^j ≤ A

theorem Accurate.coarse (h : Accurate j P U W) (hp : 0 < P) (hd : 0 < D)
    (hU : 16*D ≤ U) (S : Finset ℕ) (hs : S ⊆ primes P)
    (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j)) (hη : 512*D*η ≤ 1)
    (hw : MonomialBound j P D A) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 32*D*A ∧ ∃ a : ℤ, |b*α-a| * (P:ℝ)^j ≤ (↑(32*D*A:ℕ):ℝ) := by
  obtain ⟨k, hk, hk', hc⟩ := h.integer_harmonic hp hd hU S hs hm hnear hη
  obtain ⟨q, hq, hq', a, ha⟩ := hw (k*α) hc
  refine ⟨k*q, Nat.mul_pos hk hq, Nat.mul_le_mul hk'.le hq', a, ?_⟩
  rw [Nat.cast_mul, mul_comm (k:ℝ), mul_assoc]
  exact ha.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))

end Chowla.Sieve
end
end

-- Chowla.Sieve.Accuracy
/-! # Polynomial accuracy in the depth parameter -/

noncomputable section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

theorem eventual_accuracy (j d : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ {P : ℕ}, threshold (j+1) R ≤ P →
      Accurate j P (R^d) (weight (j+1) R P) := by
  let C := 4^(2^(j+1)) * uniformityConstant (j+1)
  have hl : Tendsto (fun R : ℕ => C *
      ((R:ℝ)^(d * 2^(j+1)) * (2⁻¹:ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (d * 2^(j+1))
        (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds zero_lt_one)] with R hr herr
  intro P hp
  have hP : 0 < P := (Nat.zero_lt_one.trans (threshold_gt (j+1) hr)).trans_le hp
  have : NeZero (4*P) := ⟨(show 0 < 4*P by positivity).ne'⟩
  refine accurate_sieve fun a b => ?_
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^(j+1) ≠ 0) zero_le_one
  rw [one_pow, Nat.cast_pow, mul_pow, mul_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (uniformity (Nat.succ_pos j) hr hp (show P ≤ 4*P by omega) a b) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by unfold C; ring)) herr.le

/-- The price of extracting density 1/T is at most T¹² at depth T. -/
theorem eventual_mass_cost (s : ℕ) :
    ∀ᶠ T : ℕ in atTop, 8 * T * loss s T ≤ ((↑(T^12:ℕ)):ℝ) := by
  have hl : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hl.eventually (eventually_ge_atTop (8 * lossConstant s))] with T ht hc
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hc' : 8 * lossConstant s ≤ (T:ℝ)^2 :=
    hc.trans (by nlinarith only [ht'])
  rw [Nat.cast_pow]
  calc
    _ ≤ 8 * T * (lossConstant s * (T:ℝ)^9) :=
      mul_le_mul_of_nonneg_left (loss_le s ht) (by positivity)
    _ = (8 * lossConstant s) * (T:ℝ)^10 := by ring
    _ ≤ (T:ℝ)^2 * (T:ℝ)^10 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by ring

end Chowla.Sieve
end
end

-- Chowla.Sieve.FiniteRecurrence
/-! # Finite polynomial recurrence with a single cost bound -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- Cost of the harmonic selection and the subsequent sharpening. Here
A is the denominator budget in an ordinary integer Weyl estimate. -/
def recurrenceCost (j D A : ℕ) : ℕ :=
  let B := 32*D*A
  let F := D * slots j B
  A + 512*D + B + 4*F + 8*F*B

/-- Visits at relative density 1/T in the dyadic prime band force
a rational approximation at the scale η/P^j. -/
def Recurs (j P T U : ℕ) : Prop :=
  ∀ α η : ℝ, 0 ≤ η → (U:ℝ)*η ≤ 1 → ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
    (∀ n ∈ S, Near η (α*(n:ℝ)^j)) →
      ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*η/(P:ℝ)^j) (b*α)

variable {j P T U D A : ℕ} {W : ℕ → ℝ}

theorem Accurate.recurs (h : Accurate j P U W) (hp : 0 < P)
    (hj : 0 < j) (hd : 0 < D) (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hw : MonomialBound j P D A)
    (hm : ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
      (P:ℝ) ≤ D * ∑ n ∈ S, W n) : Recurs j P T U := by
  intro α η hη hu S hs hcount hnear
  let B := 32*D*A
  have hc' : A + 512*D + B + 4*(D*slots j B) + 8*(D*slots j B)*B ≤ U := hc
  have hb : B ≤ U := by omega
  have hf : 4*(D*slots j B) ≤ U := by omega
  have hbη := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hη).trans hu
  have hdη : 512*(D:ℝ)*η ≤ 1 := (mul_le_mul_of_nonneg_right
    (show 512*(D:ℝ) ≤ U by exact_mod_cast (show 512*D ≤ U by omega)) hη).trans hu
  obtain ⟨b, hpos, hbound, a, hcoarse⟩ :=
    h.coarse hp hd (by omega) S hs (hm S hs hcount) hnear hdη hw
  have hclose (n : ℕ) (hn : n ∈ S) : Near (B*η) ((b*α-a)*(n:ℝ)^j) :=
    (hnear n hn).rescale hbound a
  have hsharp := h.sharpen hp hj hf (hf.trans hU) S hs (hm S hs hcount)
    hbη hclose hcoarse
  refine ⟨b, hpos, hbound.trans hb, a, (le_div_iff₀ (by positivity)).mpr ?_⟩
  refine hsharp.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 8*(D*slots j B)*B ≤ U by omega)) hη

theorem sieve_recurs {R : ℕ} (hj : 0 < j) (hr : 0 < R) (hd : 0 < D)
    (hp : threshold (j+1) R ≤ P) (hP : 200^4 ≤ P)
    (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hm : 8*T*loss (j+1) R ≤ (D:ℝ))
    (h : Accurate j P U (weight (j+1) R P))
    (hw : MonomialBound j P D A) : Recurs j P T U :=
  h.recurs (by omega) hj hd hU hc hw (sieve_mass hr hp (prime_count hP) hm)

end Chowla.Sieve
end
end

-- Chowla.Sieve.RecurrenceCost
/-! # One polynomial bounding all recurrence costs -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

def recurrencePolynomial (j : ℕ) : Polynomial ℕ :=
  let D : Polynomial ℕ := X^12
  let A := (weylBudgetPolynomial (j-1)).comp (C 32 * D)
  let B := C 32 * D * A
  let F := D * (C 2 * (C (2^j) * B + 1) + 1)
  let L := C 26 * (X + 1) * C (2^(j+1)) + 1
  C (200^4) + X * L + (A + C 512 * D + B + C 4 * F + C 8 * F * B)

theorem recurrencePolynomial_eval (j T : ℕ) :
    (recurrencePolynomial j).eval T =
      200^4 + T * level (j+1) T +
      recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) := by
  simp only [recurrencePolynomial, recurrenceCost, level, slots, eval_add, eval_mul, eval_pow,
    eval_C, eval_X, eval_one, eval_comp, weylBudgetPolynomial_eval]

theorem eventual_recurrence_cost (j : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop,
      200^4 + T * level (j+1) T +
        recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) ≤ T^d := by
  let B := recurrencePolynomial j
  refine ⟨B.natDegree+1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B.eval 1)] with T ht hb
  rw [← recurrencePolynomial_eval, pow_succ, mul_comm _ T]
  exact (natPolynomial_eval_le_one_mul_pow B ht).trans (Nat.mul_le_mul_right _ hb)

/-- Arbitrary inverse Weyl bounds with this cost suffice. -/
theorem recurrence_of_monomial (j : ℕ) (hj : 0 < j)
    (hweyl : ∀ {P D : ℕ}, 0 < D → 0 < P → weylBudget (j-1) (32*D) ≤ P →
      MonomialBound j P D (weylBudget (j-1) (32*D))) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ,
      2^(T^d) ≤ P → Recurs j P T (T^d) := by
  obtain ⟨d, hd, hcost⟩ := eventual_recurrence_cost j
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hcost, eventual_accuracy j d,
    eventual_mass_cost (j+1)] with T ht hc ha hm
  intro P hp
  have hu : T^d ≤ P := Nat.lt_two_pow_self.le.trans hp
  have hc' : recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) ≤ T^d := by omega
  have hbudget : weylBudget (j-1) (32*T^12) ≤ P := by
    unfold recurrenceCost at hc'
    dsimp only at hc'
    omega
  have hthr : threshold (j+1) T ≤ P :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show T * level (j+1) T ≤ T^d by omega)).trans hp
  exact sieve_recurs hj ht (by positivity : 0 < T^12) hthr (by omega) hu hc' hm
    (ha hthr) (hweyl (by positivity) (by omega) hbudget)

end Chowla.Sieve
end
end

-- Chowla.LinearForms.VonNeumann
/-! # Generalized von Neumann inequality by invariant directions

An unbounded distinguished function is tested against a product of bounded
functions on a finite abelian group. Each test function is invariant under
a family of translations giving arbitrary increments of the distinguished
argument. The other test functions need not be independent of one another.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

variable {V G : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup G] [Fintype G]

/-- Jensen's inequality for powers of two, by repeated Cauchy–Schwarz. -/
private theorem mean_pow_two {X : Type*} [Fintype X] [Nonempty X]
    (n : ℕ) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (𝔼 x, F x) ^ (2 ^ n) ≤ 𝔼 x, F x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg fun x _ => hF x) _) ih 2).trans
      (expect_square_le _)

/-- Bound the average of the lower Gowers norms of the derivatives. -/
theorem mean_derivative (n : ℕ) (f : G → ℂ) :
    (𝔼 h, gowersNorm (n + 1) (multiplicativeDerivative f h)) ≤
      gowersNorm (n + 2) f ^ 2 := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero (n + 1) (by decide : (2 : ℕ) ≠ 0))
    (sq_nonneg _)
  rw [← pow_mul, ← pow_succ', gowersNorm_derivative]
  exact mean_pow_two _ _ (fun _ => gowersNorm_nonneg _ _)

/-- Insert the translation average while keeping an invariant factor fixed. -/
theorem average_invariant (T : G →+ V) (B F : V → ℂ)
    (hi : ∀ x h, B (x + T h) = B x) :
    (𝔼 x, B x * F x) = 𝔼 x, B x * (𝔼 h, F (x + T h)) := by
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  conv_lhs => rw [← Fintype.expect_const (ι := G) (𝔼 x, B x * F x)]
  apply Finset.expect_congr rfl
  intro h _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (T h))
  intro x
  simp only [Equiv.coe_addRight, hi]

/-- Eliminate one invariant factor and leave a uniform difference step. -/
theorem cauchy_invariant (T : G →+ V) (B F : V → ℂ)
    (hB : ∀ x, ‖B x‖ ≤ 1) (hi : ∀ x h, B (x + T h) = B x) :
    ‖𝔼 x, B x * F x‖ ^ 2 ≤ 𝔼 h, ‖𝔼 x, multiplicativeDerivative F (T h) x‖ := by
  rw [average_invariant T B F hi]
  have hcs := finite_family_cauchy_schwarz B (fun h x => F (x + T h)) hB
  rw [one_pow, one_mul] at hcs
  refine hcs.trans_eq ?_
  conv_rhs => rw [← Fintype.expect_const (ι := G) (𝔼 h, ‖𝔼 x, multiplicativeDerivative F (T h) x‖)]
  apply Finset.expect_congr rfl
  intro h _
  apply Fintype.expect_equiv (Equiv.subRight h)
  intro k
  congr 1
  apply Fintype.expect_equiv (Equiv.addRight (T h))
  intro x
  simp only [Equiv.coe_addRight, Equiv.subRight_apply, multiplicativeDerivative, map_sub]
  rw [show x + T h + (T k - T h) = x + T k by abel]

/-- A product tested against one invariant factor is bounded by the
    absolute mean of the distinguished function. -/
theorem norm_one (T : G →+ V) (L : V → G) (f : G → ℂ) (B : V → ℂ)
    (hL : ∀ x h, L (x + T h) = L x + h)
    (hB : ∀ x, ‖B x‖ ≤ 1) (hi : ∀ x h, B (x + T h) = B x) :
    ‖𝔼 x, B x * f (L x)‖ ≤ gowersNorm 1 f := by
  rw [average_invariant T B (fun x => f (L x)) hi, gowersNorm_one]
  simp_rw [hL, expect_translate]
  rw [← Finset.expect_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty (fun x _ => hB x))

omit [Fintype V] [Fintype G] in
/-- Differencing keeps the product structure and preserves all invariances
    of the remaining bounded factors. -/
theorem derivative_product {k : ℕ} (T : G →+ V) (L : V → G) (f : G → ℂ)
    (B : Fin k → V → ℂ) (hL : ∀ x h, L (x + T h) = L x + h) (h : G) (x : V) :
    multiplicativeDerivative (fun y => f (L y) * ∏ i, B i y) (T h) x =
      multiplicativeDerivative f h (L x) * ∏ i, multiplicativeDerivative (B i) (T h) x := by
  simp only [multiplicativeDerivative, hL, star_mul, Finset.prod_mul_distrib]
  rw [← starRingEnd_apply, map_prod]
  simp only [starRingEnd_apply]
  ring

/-- Generalized von Neumann bound over finite abelian groups.
    The factor indexed by i is invariant under its own translations.
    Each translation adds its parameter to the distinguished argument.
    The function f has no pointwise bound hypothesis. -/
theorem invariant_bound {k : ℕ} (hk : 0 < k) (L : V → G) (f : G → ℂ)
    (T : Fin k → G →+ V) (B : Fin k → V → ℂ)
    (hL : ∀ i x h, L (x + T i h) = L x + h)
    (hB : ∀ i x, ‖B i x‖ ≤ 1)
    (hi : ∀ i x h, B i (x + T i h) = B i x) :
    ‖𝔼 x, f (L x) * ∏ i, B i x‖ ≤ gowersNorm k f := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ n =>
    clear hk
    induction n generalizing f with
    | zero =>
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_comm (f _)]
      exact norm_one (T 0) L f (B 0) (hL 0) (hB 0) (hi 0)
    | succ n ih =>
      let C : Fin (n + 1) → V → ℂ := fun i => B i.succ
      let F : V → ℂ := fun x => f (L x) * ∏ i, C i x
      have he (x : V) : f (L x) * (∏ i, B i x) = B 0 x * F x := by
        rw [Fin.prod_univ_succ]
        exact mul_left_comm _ _ _
      simp only [he]
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (gowersNorm_nonneg _ _)
      refine (cauchy_invariant (T 0) (B 0) F (hB 0) (hi 0)).trans ?_
      refine le_trans ?_ (mean_derivative n f)
      apply Finset.expect_le_expect
      intro h _
      have hder := derivative_product (T 0) L f C (hL 0) h
      simp only [F, hder]
      apply ih (multiplicativeDerivative f h) (fun i => T i.succ)
        (fun i => multiplicativeDerivative (C i) (T 0 h)) (fun i => hL i.succ)
      · exact fun i => multiplicativeDerivative_norm_le_one (C i) (hB i.succ) (T 0 h)
      · intro i x t
        simp only [multiplicativeDerivative, C, hi,
          (add_right_comm) x (T i.succ t)]

/-- The special case of additive forms. It suffices that the distinguished
    map split along a subgroup of the kernel of each other form. -/
theorem additive_bound {k : ℕ} (hk : 0 < k) (L : V →+ G) (M : Fin k → V →+ G)
    (T : Fin k → G →+ V) (hL : ∀ i h, L (T i h) = h)
    (hM : ∀ i h, M i (T i h) = 0)
    (f : G → ℂ) (g : Fin k → G → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, f (L x) * ∏ i, g i (M i x)‖ ≤ gowersNorm k f := by
  apply invariant_bound hk L f T (fun i x => g i (M i x))
  · intro i x h
    rw [map_add, hL]
  · exact fun i x => hg i _
  · intro i x h
    rw [map_add, hM, add_zero]

/-- The Gowers bounds may be weakened to any higher order. -/
theorem gowersNorm_mono {k s : ℕ} (hk : 0 < k) (hks : k ≤ s) (f : G → ℂ) :
    gowersNorm k f ≤ gowersNorm s f := by
  induction s, hks using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    cases s with
    | zero => exact absurd hs (Nat.not_le_of_gt hk)
    | succ s => exact ih.trans (gowersNorm_le_succ s f)

end Chowla.LinearForms
end

-- Chowla.LinearForms.Field
/-! # The two-variable generalized von Neumann inequality

The direction version works already over finite commutative rings. Over a
field the directions are supplied by the nonzero cross determinants.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

section Ring

variable {R : Type*} [CommRing R] [Fintype R]

/-- Each direction has value one under the distinguished form and zero
    under the corresponding test form. -/
theorem of_directions {k : ℕ} (hk : 0 < k) (A B : R) (a b u v : Fin k → R)
    (hL : ∀ i, A * u i + B * v i = 1) (hM : ∀ i, a i * u i + b i * v i = 0)
    (f : R → ℂ) (g : Fin k → R → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f (A * x + B * y) * ∏ i, g i (a i * x + b i * y)‖ ≤
      gowersNorm k f := by
  let T : Fin k → R →+ R × R := fun i =>
    { toFun := fun h => (u i * h, v i * h)
      map_zero' := by simp
      map_add' := by intro h t; exact Prod.ext (mul_add _ _ _) (mul_add _ _ _) }
  let L : R × R → R := fun z => A * z.1 + B * z.2
  let C : Fin k → R × R → ℂ := fun i z => g i (a i * z.1 + b i * z.2)
  have h₁ (i : Fin k) (z : R × R) (h : R) : L (z + T i h) = L z + h := by
    change A * (z.1 + u i * h) + B * (z.2 + v i * h) = A * z.1 + B * z.2 + h
    rw [mul_add, mul_add, add_add_add_comm, ← mul_assoc, ← mul_assoc,
      ← add_mul, hL, one_mul]
  have h₂ (i : Fin k) (z : R × R) (h : R) : C i (z + T i h) = C i z := by
    change g i (a i * (z.1 + u i * h) + b i * (z.2 + v i * h)) =
      g i (a i * z.1 + b i * z.2)
    rw [mul_add, mul_add, add_add_add_comm, ← mul_assoc, ← mul_assoc,
      ← add_mul, hM, zero_mul, add_zero]
  have h := invariant_bound hk L f T C h₁ (fun i z => hg i _) h₂
  simpa only [← Finset.univ_product_univ, Finset.expect_product, L, C] using h

/-- Distinguished variable p in the forms p and v + hᵢ p.
    The slopes may coincide. No field inverses or bound on f are needed. -/
theorem progression_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    (f : R → ℂ) (g : Fin k → R → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f p * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f := by
  have he := of_directions hk 1 0 h (fun _ => 1) (fun _ => 1) (fun i => -h i)
    (by simp) (by simp) f g hg
  simpa only [one_mul, zero_mul, add_zero, add_comm (_ * _)] using he

end Ring

section Field

variable {K : Type*} [Field K] [Fintype K]

/-- Generalized von Neumann inequality for nonproportional forms over a
    finite field. Only the determinants with the distinguished form occur. -/
theorem of_determinants {k : ℕ} (hk : 0 < k) (A B : K) (a b : Fin k → K)
    (hd : ∀ i, A * b i - B * a i ≠ 0)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f (A * x + B * y) * ∏ i, g i (a i * x + b i * y)‖ ≤
      gowersNorm k f := by
  let D := fun i => A * b i - B * a i
  apply of_directions hk A B a b (fun i => b i / D i) (fun i => -a i / D i) _ _ f g hg
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, ← sub_eq_add_neg]
    exact div_self (hd i)
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_comm (b i), add_neg_cancel,
      zero_div]

/-- Choose any distinguished index in a family of at least two forms.
    Nonproportionality and boundedness are required only relative to d. -/
theorem generalized_von_neumann {k : ℕ} (hk : 0 < k)
    (a b : Fin (k + 1) → K) (d : Fin (k + 1))
    (hd : ∀ i, i ≠ d → a d * b i - b d * a i ≠ 0)
    (g : Fin (k + 1) → K → ℂ) (hg : ∀ i, i ≠ d → ∀ x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, ∏ i, g i (a i * x + b i * y)‖ ≤ gowersNorm k (g d) := by
  have he (x y : K) := Fin.prod_univ_succAbove (fun i => g i (a i * x + b i * y)) d
  simp only [he]
  exact of_determinants hk (a d) (b d) (fun i => a (d.succAbove i))
    (fun i => b (d.succAbove i)) (fun i => hd _ (d.succAbove_ne i))
    (g d) (fun i => g (d.succAbove i)) (fun i => hg _ (d.succAbove_ne i))

/-- Distinguish v + r p after removing the separate function of p.
    The special case r = 0 distinguishes the starting value v. -/
theorem progression_start_bound {k : ℕ} (hk : 0 < k) (r : K) (h : Fin k → K)
    (hr : ∀ i, r ≠ h i)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f (v + r * p) * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f := by
  have he := of_determinants hk r 1 h (fun _ => 1)
    (fun i => by simpa only [mul_one, one_mul] using sub_ne_zero.mpr (hr i)) f g hg
  simpa only [one_mul, add_comm (_ * _)] using he

/-- Distinguish v + r p when the factor depending on p is still present.
    Here k may be zero, corresponding to the two forms p and v + r p. -/
theorem progression_weighted_bound {k : ℕ} (r : K) (h : Fin k → K)
    (hr : ∀ i, r ≠ h i) (f w : K → ℂ) (g : Fin k → K → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, w p * (f (v + r * p) * ∏ i, g i (v + h i * p))‖ ≤
      gowersNorm (k + 1) f := by
  let a : Fin (k + 1) → K := Fin.cons 1 h
  let b : Fin (k + 1) → K := Fin.cons 0 (fun _ => 1)
  let G : Fin (k + 1) → K → ℂ := Fin.cons w g
  have hd (i : Fin (k + 1)) : r * b i - 1 * a i ≠ 0 := by
    cases i using Fin.cases with
    | zero => simp [a, b]
    | succ i => simpa [a, b] using sub_ne_zero.mpr (hr i)
  have hG (i : Fin (k + 1)) (x : K) : ‖G i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact hw x
    | succ i => exact hg i x
  have he := of_determinants (Nat.succ_pos k) r 1 a b hd f G hG
  have hprod (p v : K) :
      (∏ i, G i (a i * p + b i * v)) = w p * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [a, b, G, Fin.cons_zero, Fin.cons_succ, one_mul, zero_mul, add_zero,
      (add_comm) (_ * _)]
  have hpoint (p v : K) :
      w p * (f (v + r * p) * ∏ i, g i (v + h i * p)) =
        f (r * p + 1 * v) * ∏ i, G i (a i * p + b i * v) := by
    rw [hprod, one_mul, add_comm (r * p), mul_left_comm]
  simp only [hpoint]
  exact he

end Field

/-- Prime-field instance for the prime variable in the ordinary Chowla argument. -/
theorem zmod_progression_bound {q k : ℕ} [Fact q.Prime] (hk : 0 < k)
    (h : Fin k → ZMod q) (f : ZMod q → ℂ) (g : Fin k → ZMod q → ℂ)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f p * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f :=
  progression_bound hk h f g hg

end Chowla.LinearForms
end

-- Chowla.Sieve.Square
/-! # Squaring before prime majorization

In the square, the two starting points differ by a new parameter d.
At fixed d both occurrences of a slope combine into a single bounded
function. Thus a k-term sample needs only the k-th Gowers norm of
the unbounded sieve discrepancy. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

section Ring
variable {K : Type*} [CommRing K] [Fintype K] {k : ℕ}

def progression (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v, ∏ i, F i (v + h i * p)

lemma progression_bound_one (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : K) :
    ‖progression h F p‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro v _
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hF i _

private lemma sq_complex (a : ℂ) : ((‖a‖^2 : ℝ) : ℂ) = a * star a := by
  change _ = a * starRingEnd ℂ a
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem progression_square (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) :
    ((‖progression h F p‖^2 : ℝ) : ℂ) =
    𝔼 d, progression h (fun i => multiplicativeDerivative (F i) d) p := by
  let v (x : K) := ∏ i, F i (x + h i * p)
  rw [sq_complex]
  change (𝔼 x, v x) * star (𝔼 x, v x) = _
  rw [← gowersMoment_one]
  change (𝔼 d, 𝔼 x, v x * star (v (x+d))) = _
  refine expect_congr rfl fun d _ => expect_congr rfl fun x _ => ?_
  change v x * (starRingEnd ℂ) (v (x+d)) = _
  unfold v
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [multiplicativeDerivative, starRingEnd_apply, add_right_comm x d]

theorem progression_square_test (hk : 0 < k) (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (b : K → ℂ) :
    ‖𝔼 p, b p * ((‖progression h F p‖^2 : ℝ) : ℂ)‖ ≤ gowersNorm k b := by
  simp only [progression_square, mul_expect]
  rw [expect_comm]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro d _
  simp only [progression, mul_expect]
  apply progression_bound hk
  intro i x
  rw [multiplicativeDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF i x)).trans (hF i _)

end Ring

section Field
variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

theorem unweighted_square (h : Fin (k+1) → K) (F : Fin (k+1) → K → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    (𝔼 p, ‖progression h F p‖^2) ≤ gowersNorm (k+1) (F 0) := by
  have hb := progression_weighted_bound (h 0) (fun i : Fin k => h i.succ)
    hne (F 0) (fun p => star (progression h F p)) (fun i => F i.succ)
    (fun x => by rw [norm_star]; exact progression_bound_one h F hF x)
    (fun i => hF i.succ)
  have he (p : K) : (𝔼 v, star (progression h F p) *
      (F 0 (v + h 0 * p) * ∏ i : Fin k, F i.succ (v + h i.succ * p))) =
      ((‖progression h F p‖^2 : ℝ) : ℂ) := by
    rw [← mul_expect, sq_complex, mul_comm]
    congr 1
    unfold progression
    exact expect_congr rfl fun v _ => (Fin.prod_univ_succ (fun i => F i (v + h i * p))).symm
  simp only [he, ← complex_ofReal_expect, Complex.norm_real, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

end Field

variable {s R P N : ℕ} [Fact N.Prime]

lemma weight_square (hs : 0 < s) (h : Fin s → ZMod N) (F : Fin s → ZMod N → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (s₀ P R : ℕ) :
    (𝔼 p, weight s₀ R P p.val * ‖progression h F p‖^2) ≤
      (𝔼 p, ‖progression h F p‖^2) + gowersNorm s (fluctuation s₀ R P 0 N (N := N)) := by
  have hb := progression_square_test hs h F hF (fluctuation s₀ R P 0 N)
  have he (p : ZMod N) :
      fluctuation s₀ R P 0 N p * ((‖progression h F p‖^2 : ℝ) : ℂ) =
      ((weight s₀ R P p.val * ‖progression h F p‖^2 - ‖progression h F p‖^2 : ℝ) : ℂ) := by
    have hp : p.val ∈ Ico 0 N := mem_Ico.mpr ⟨Nat.zero_le _, p.val_lt⟩
    rw [fluctuation, ite_eq_left hp]
    push_cast
    ring
  simp only [he, ← complex_ofReal_expect, expect_sub_distrib, Complex.norm_real,
    Real.norm_eq_abs] at hb
  linarith [(le_abs_self _).trans hb]

end Chowla.Sieve
end
end
