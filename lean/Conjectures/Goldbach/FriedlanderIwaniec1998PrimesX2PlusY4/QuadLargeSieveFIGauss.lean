import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIBase

/-!
# Gauss's Quadratic Sum Sign Theorem

Proves Gauss's sign theorem for quadratic Gauss sums over odd squarefree moduli and the
even primitive character `ψ_u = χ₄ · χ_u` modulo `4u` (`u ≡ 3 mod 4`), using Mathlib's
Jacobi theta transformation `Complex.tsum_exp_neg_mul_int_sq` and CRT factorization:
1. `quadGaussSum_eval_odd`: for every odd `q ≥ 1`, `∑_{r < q} e(r^2 / q) = eps4 q * √q`.
2. `gaussSum_jacobiDirichletChar_oddSqf`: for every odd squarefree `u ≥ 1`,
   `gaussSum (jacobiDirichletChar u) ZMod.stdAddChar = eps4 u * √u`.
3. `gaussSum_psiMod4Char`: for odd squarefree `u ≡ 3 (mod 4)`, `psiMod4Char u` is primitive
   of modulus `4u`, even (`ψ(-1) = 1`), with positive real Gauss sum `√(4u)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Filter Topology

/-- Sign factor `ε_q`: `1` if `q ≡ 1 (mod 4)`, `I` if `q ≡ 3 (mod 4)`. -/
def eps4 (q : ℕ) : ℂ :=
  if q % 4 = 1 then 1 else Complex.I

/-- Classical quadratic Gauss sum `∑_{r=0}^{q-1} e(r^2 / q)`. -/
noncomputable def quadGaussSum (q : ℕ) : ℂ :=
  ∑ r ∈ Finset.range q, eExp (((r : ℝ) ^ 2) / (q : ℝ))

private lemma tendsto_finset_sum_C {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℂ) (L : ι → ℂ) (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Complex-parameter shifted theta sum converges to `1` whenever `Re(g δ) → +∞` as `δ → 0+`. -/
private lemma tendsto_complex_theta_one {g : ℝ → ℂ} (θ : ℝ)
    (hg : Tendsto (fun δ => (g δ).re) (𝓝[>] 0) atTop) :
    Tendsto (fun δ => ∑' m : ℤ, eExp ((m : ℝ) * θ) *
      Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * g δ)) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hg.eventually (eventually_gt_atTop (1 : ℝ)),
    hg.eventually (eventually_ge_atTop ((1 / Real.pi) * Real.log (4 / ε + 2)))] with δ hre1 hre_log
  set t : ℝ := (g δ).re
  have ht_pos : 0 < t := by linarith
  set f : ℤ → ℂ := fun m => eExp ((m : ℝ) * θ) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * g δ)
  have hfnorm : ∀ m : ℤ, ‖f m‖ = Real.exp (-Real.pi * (m : ℝ) ^ 2 * t) := by
    intro m
    rw [norm_mul, eExp_norm, one_mul, Complex.norm_exp]
    congr 1
    have hc : -(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * g δ =
        (((-Real.pi * (m : ℝ) ^ 2 : ℝ) : ℂ)) * g δ := by push_cast; ring
    rw [hc, Complex.re_ofReal_mul]
  set r : ℝ := Real.exp (-Real.pi * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 2 := by
    have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hle : 1 + Real.pi * t ≤ Real.exp (Real.pi * t) := by
      linarith [Real.add_one_le_exp (Real.pi * t)]
    have hr_eq : r = (Real.exp (Real.pi * t))⁻¹ := by
      dsimp only [r]; rw [← Real.exp_neg]; congr 1; ring
    rw [hr_eq, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    nlinarith
  have hgeom : Summable (fun n : ℕ => 2 * r * r ^ n) :=
    (summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left (2 * r)
  have hterm_le : ∀ n : ℕ, ‖f ((n + 1 : ℕ) : ℤ)‖ ≤ r * r ^ n ∧ ‖f (-((n + 1 : ℕ) : ℤ))‖ ≤ r * r ^ n := by
    intro n
    have hpow : r * r ^ n = Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) * t) := by
      dsimp only [r]; rw [← pow_succ', ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hpit : Real.pi * ((n + 1 : ℕ) : ℝ) * t ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t := by
      have : 0 < Real.pi * t := mul_pos Real.pi_pos ht_pos
      nlinarith
    constructor
    · rw [hfnorm, hpow]; apply Real.exp_le_exp.mpr
      have hc : ((((n + 1 : ℕ) : ℤ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hc]; linarith
    · rw [hfnorm, hpow]; apply Real.exp_le_exp.mpr
      have hc : (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hc, neg_sq]; linarith
  have hf_sum : Summable f := by
    apply Summable.of_norm
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · rw [← summable_nat_add_iff 1]
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hterm_le n).1)
        ((summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left r)
    · rw [← summable_nat_add_iff 1]
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        simpa [Nat.cast_add] using (hterm_le n).2)
        ((summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left r)
  have hf0 : f 0 = 1 := by simp [f, eExp_zero]
  have hsplit : (∑' m : ℤ, f m) - 1 = ∑' m : ℕ, (f ((m + 1 : ℕ) : ℤ) + f (-((m + 1 : ℕ) : ℤ))) := by
    have hpos : Summable (fun n : ℕ => f (n : ℤ)) := hf_sum.comp_injective Int.ofNat_injective
    have hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
      hf_sum.comp_injective (fun a b h => by omega)
    have hpos_succ : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
      hf_sum.comp_injective (fun a b h => by omega)
    have hneg_eq : (fun n : ℕ => f (-((n : ℤ) + 1))) = (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) := by
      ext n; push_cast; rfl
    have h1 := tsum_of_nat_of_neg_add_one hpos (hneg_eq.symm ▸ hneg)
    rw [hneg_eq] at h1
    have hpos_shift : (∑' n : ℕ, f (n : ℤ)) = f 0 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) :=
      hpos.tsum_eq_zero_add
    have hadd := (hpos_succ.tsum_add hneg).symm
    rw [h1, hpos_shift, hf0, add_assoc, hadd]; ring
  rw [dist_eq_norm, hsplit]
  have hsum_n : Summable (fun n : ℕ => ‖f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (norm_add_le _ _).trans (by linarith [(hterm_le n).1, (hterm_le n).2])) hgeom
  have hle_geom : ‖∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ)))‖ ≤ 4 * r := by
    calc ‖∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ)))‖
        ≤ ∑' n : ℕ, ‖f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))‖ := norm_tsum_le_tsum_norm hsum_n
      _ ≤ ∑' n : ℕ, 2 * r * r ^ n := hsum_n.tsum_le_tsum
          (fun n => (norm_add_le _ _).trans (by linarith [(hterm_le n).1, (hterm_le n).2])) hgeom
      _ = 2 * r / (1 - r) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith), div_eq_mul_inv]
      _ ≤ 4 * r := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hr_eps : 4 * r < ε := by
    have hpit : Real.log (4 / ε + 2) ≤ Real.pi * t := by
      have := mul_le_mul_of_nonneg_left hre_log Real.pi_pos.le
      rwa [← mul_assoc, mul_one_div_cancel Real.pi_pos.ne', one_mul] at this
    have hexp : 4 / ε + 2 ≤ Real.exp (Real.pi * t) := by
      have hpos : 0 < 4 / ε + 2 := by positivity
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hpit
    have hr_eq : r = (Real.exp (Real.pi * t))⁻¹ := by
      dsimp only [r]; rw [← Real.exp_neg]; congr 1; ring
    rw [hr_eq]
    have hlt1 : 4 / ε < Real.exp (Real.pi * t) := by linarith
    have hmul : 4 < Real.exp (Real.pi * t) * ε := (div_lt_iff₀ hε).mp hlt1
    have h2 := mul_lt_mul_of_pos_right hmul (inv_pos.mpr (Real.exp_pos (Real.pi * t)))
    rw [mul_right_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul] at h2
    exact h2
  linarith

/-- Shifted Gaussian Poisson summation for `a.re > 0` and real shift `α`. -/
private lemma complex_tsum_exp_neg_mul_add_sq {a : ℂ} (ha : 0 < a.re) (α : ℝ) :
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * ((k : ℂ) + (α : ℂ)) ^ 2)) =
      1 / a ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, eExp ((m : ℝ) * α) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * a⁻¹) := by
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have hq := Complex.tsum_exp_neg_quadratic ha (-a * (α : ℂ))
  have hlhs : (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * ((k : ℂ) + (α : ℂ)) ^ 2)) =
      Complex.exp (-(Real.pi : ℂ) * a * (α : ℂ) ^ 2) *
        ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * (k : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (-a * (α : ℂ)) * (k : ℂ)) := by
    rw [← tsum_mul_left]
    congr 1; ext k; rw [← Complex.exp_add]; congr 1; ring
  have hrhs : Complex.exp (-(Real.pi : ℂ) * a * (α : ℂ) ^ 2) *
        (1 / a ^ (1 / 2 : ℂ) * ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((m : ℂ) + Complex.I * (-a * (α : ℂ))) ^ 2)) =
      1 / a ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, eExp ((m : ℝ) * α) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * a⁻¹) := by
    rw [mul_left_comm]
    refine congrArg (1 / a ^ (1 / 2 : ℂ) * ·) ?_
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    unfold eExp
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hcast : (((m : ℝ) * α : ℝ) : ℂ) = (m : ℂ) * (α : ℂ) := by push_cast; rfl
    have hcast2 : ((m : ℝ) : ℂ) = (m : ℂ) := by push_cast; rfl
    rw [hcast, hcast2, div_eq_mul_inv]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_ne
    have h1 : -(Real.pi : ℂ) * a⁻¹ * ((m : ℂ) + Complex.I * (-a * (α : ℂ))) ^ 2 =
        -(Real.pi : ℂ) * (m : ℂ) ^ 2 * a⁻¹ +
          2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (α : ℂ)) * (a * a⁻¹) +
          (Real.pi : ℂ) * a * (α : ℂ) ^ 2 * (a * a⁻¹) := by
      linear_combination -(Real.pi : ℂ) * a⁻¹ * a ^ 2 * (α : ℂ) ^ 2 * hI2
    rw [h1, haa]; ring
  rw [hlhs, hq, hrhs]

/-- Exact evaluation of `(-2 * I / q) ^ (1 / 2 : ℂ) = (1 - I) / √q` for `q > 0`. -/
private lemma cpow_neg_two_I_div_half {q : ℕ} (hq : 0 < q) :
    ((-(2 : ℂ) * Complex.I / (q : ℂ)) ^ (1 / 2 : ℂ)) =
      (1 - Complex.I) / (Real.sqrt (q : ℝ) : ℂ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  set z : ℂ := -(2 : ℂ) * Complex.I / (q : ℂ)
  set w : ℂ := (1 - Complex.I) / (Real.sqrt (q : ℝ) : ℂ)
  have hz_eq : z = ((2 / (q : ℝ) : ℝ) : ℂ) * (-Complex.I) := by
    dsimp only [z]; push_cast; ring
  have hw_sq : w ^ 2 = z := by
    dsimp only [w, z]
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hq_pos.le, Complex.ofReal_natCast]
    have h1 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
      linear_combination Complex.I_sq
    rw [h1]
  have hz_re : z.re = 0 := by rw [hz_eq]; simp [Complex.mul_re]
  have hz_im : z.im < 0 := by rw [hz_eq]; simp [Complex.mul_im]; positivity
  have harg_z : Complex.arg z = -(Real.pi / 2) := Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hz_re, hz_im⟩
  have hlog_im : (Complex.log z * (1 / 2 : ℂ)).im = -(Real.pi / 4) := by
    rw [Complex.mul_im, Complex.log_re, Complex.log_im, harg_z]; simp; ring
  have hpow_sq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
    · norm_num
    · rw [hlog_im]; linarith [Real.pi_pos]
    · rw [hlog_im]; linarith [Real.pi_pos]
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hz_im; exact lt_irrefl 0 hz_im
  have hpow_re : 0 < (z ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re]
    have hmul : (Complex.log z * (1 / 2 : ℂ)).im = -(Real.pi / 4) := by
      rw [Complex.mul_im, Complex.log_re, Complex.log_im, harg_z]; simp; ring
    rw [hmul, Real.cos_neg]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hw_re : 0 < w.re := by
    dsimp only [w]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    simp [inv_pos.mpr hsqrt_pos]
  rcases mul_eq_zero.mp (show (z ^ (1 / 2 : ℂ) - w) * (z ^ (1 / 2 : ℂ) + w) = 0 by linear_combination hpow_sq - hw_sq) with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hsum_re : (z ^ (1 / 2 : ℂ) + w).re = 0 := by rw [h2, Complex.zero_re]
    rw [Complex.add_re] at hsum_re; linarith

/-- Helper: summability of `exp(-π * c * n^2)` over `n : ℤ` whenever `0 < c.re`. -/
private lemma summable_cexp_neg_pi_mul_int_sq {c : ℂ} (hc : 0 < c.re) :
    Summable (fun n : ℤ => Complex.exp (-(Real.pi : ℂ) * c * (n : ℂ) ^ 2)) := by
  apply Summable.of_norm
  have hnorm : ∀ n : ℤ, ‖Complex.exp (-(Real.pi : ℂ) * c * (n : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi * c.re * (n : ℝ) ^ 2) := by
    intro n; rw [Complex.norm_exp]; congr 1
    have h1 : -(Real.pi : ℂ) * c * (n : ℂ) ^ 2 = (((-Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ)) * c := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]; ring
  simp_rw [hnorm]
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => Real.exp (-Real.pi * c.re * (n : ℝ) ^ 2)) := by
    set r : ℝ := Real.exp (-Real.pi * c.re)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one hr_pos.le hr_lt)
    have hpow : r ^ n = Real.exp (-Real.pi * c.re * (n : ℝ)) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]; apply Real.exp_le_exp.mpr
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | k
      · simp
      · have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    have hpic : 0 < Real.pi * c.re := mul_pos Real.pi_pos hc
    nlinarith
  refine ⟨hnat, hnat.congr (fun n => by simp)⟩

/-- **Gauss's Quadratic Sum Sign Theorem**: for every odd positive integer `q`,
`∑_{r=0}^{q-1} e(r^2 / q) = ε_q * √q`, where `ε_q = 1` if `q ≡ 1 (mod 4)` and `I` if `q ≡ 3 (mod 4)`. -/
theorem quadGaussSum_eval_odd {q : ℕ} (hq : 0 < q) (hodd : Odd q) :
    quadGaussSum q = eps4 q * (Real.sqrt (q : ℝ) : ℂ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_neC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let a : ℝ → ℂ := fun δ => (δ : ℂ) - 2 * Complex.I / (q : ℂ)
  let L : ℝ → ℂ := fun δ => ((q : ℝ) * Real.sqrt δ : ℂ) * ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * a δ * (n : ℂ) ^ 2)
  let R : ℝ → ℂ := fun δ => ((q : ℝ) * Real.sqrt δ : ℂ) *
    (1 / (a δ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a δ * (n : ℂ) ^ 2))
  have ha_re : ∀ δ : ℝ, 0 < δ → 0 < (a δ).re := by
    intro δ hδ; dsimp only [a]
    have hc : 2 * Complex.I / (q : ℂ) = (((2 / (q : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [Complex.sub_re, hc]; simp [hδ]
  have hLR : ∀ δ : ℝ, 0 < δ → L δ = R δ := by
    intro δ hδ; dsimp only [L, R]; rw [Complex.tsum_exp_neg_mul_int_sq (ha_re δ hδ)]
  -- Limit of `L δ` as `δ → 0+` is `quadGaussSum q`.
  have hL_tendsto : Tendsto L (𝓝[>] 0) (𝓝 (quadGaussSum q)) := by
    have hL_eq : ∀ δ : ℝ, 0 < δ →
        L δ = ∑ r ∈ Finset.range q, eExp (((r : ℝ) ^ 2) / (q : ℝ)) *
          ∑' m : ℤ, eExp ((m : ℝ) * ((r : ℝ) / (q : ℝ))) *
            Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (((δ * (q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
      intro δ hδ
      have hδq2 : 0 < δ * (q : ℝ) ^ 2 := by positivity
      have hsum_all := summable_cexp_neg_pi_mul_int_sq (ha_re δ hδ)
      let eEquiv : Fin q × ℤ ≃ ℤ :=
        { toFun := fun p => (q : ℤ) * p.2 + (p.1.1 : ℤ)
          invFun := fun n => (⟨(n % (q : ℤ)).toNat, by
            have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
            have h1 := Int.emod_nonneg n hqZ.ne'; have h2 := Int.emod_lt_of_pos n hqZ; omega⟩, n / (q : ℤ))
          left_inv := by
            intro ⟨⟨r, hr⟩, k⟩
            have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
            ext
            · simp only
              have hmod : ((q : ℤ) * k + (r : ℤ)) % (q : ℤ) = (r : ℤ) := by
                rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod,
                  Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
              rw [hmod]; omega
            · simp only
              rw [Int.mul_add_ediv_left k (r : ℤ) hqZ.ne',
                Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr), add_zero]
          right_inv := by
            intro n
            have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
            have h1 := Int.emod_nonneg n hqZ.ne'
            have h2 := Int.mul_ediv_add_emod n (q : ℤ)
            have h3 : ((n % (q : ℤ)).toNat : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg h1
            simp only; linarith }
      have hpart : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * a δ * (n : ℂ) ^ 2)) =
          ∑ r ∈ Finset.range q, eExp (((r : ℝ) ^ 2) / (q : ℝ)) *
            ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((δ * (q : ℝ) ^ 2 : ℝ) : ℂ) * ((k : ℂ) + (((r : ℝ) / (q : ℝ) : ℝ) : ℂ)) ^ 2) := by
        rw [← Equiv.tsum_eq eEquiv]
        have hsum_prod : Summable (fun p : Fin q × ℤ =>
            Complex.exp (-(Real.pi : ℂ) * a δ * (eEquiv p : ℂ) ^ 2)) :=
          hsum_all.comp_injective eEquiv.injective
        rw [Summable.tsum_prod' hsum_prod (fun r => hsum_prod.comp_injective (fun _ _ h => by simpa using h))]
        rw [tsum_fintype]
        simp only [eEquiv, Equiv.coe_fn_mk]
        rw [Fin.sum_univ_eq_sum_range (f := fun r : ℕ => ∑' k : ℤ,
          Complex.exp (-(Real.pi : ℂ) * a δ * (((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2))]
        apply Finset.sum_congr rfl; intro r _
        rw [← tsum_mul_left]
        refine tsum_congr (fun k => ?_)
        dsimp only [a]; unfold eExp
        have hphase : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 / (q : ℂ))) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) ^ 2 / (q : ℝ) : ℝ) : ℂ)) := by
          have hdiff : 2 * (Real.pi : ℂ) * Complex.I * ((((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 / (q : ℂ)) =
              2 * (Real.pi : ℂ) * Complex.I * (((r : ℝ) ^ 2 / (q : ℝ) : ℝ) : ℂ) +
                (((q : ℤ) * k ^ 2 + 2 * (r : ℤ) * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            push_cast; field_simp [hq_neC]; ring
          rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hsplit_exp : Complex.exp (-(Real.pi : ℂ) * ((δ : ℂ) - 2 * Complex.I / (q : ℂ)) * (((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2) =
            Complex.exp (-(Real.pi : ℂ) * (δ : ℂ) * (((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 / (q : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hsplit_exp, hphase, mul_comm]
        refine congrArg (_ * ·) (congrArg Complex.exp ?_)
        push_cast; field_simp [hq_neC]
      dsimp only [L]
      rw [hpart, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      have hsh := complex_tsum_exp_neg_mul_add_sq (a := ((δ * (q : ℝ) ^ 2 : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; exact hδq2) ((r : ℝ) / (q : ℝ))
      rw [hsh]
      have hcpow : ((δ * (q : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((q : ℝ) * Real.sqrt δ : ℂ) := by
        have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, ← Complex.ofReal_cpow hδq2.le]
        have hreal : (δ * (q : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (q : ℝ) * Real.sqrt δ := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hδ.le, Real.sqrt_sq hq_pos.le, mul_comm]
        rw [hreal]; push_cast; rfl
      have hne : ((q : ℝ) * Real.sqrt δ : ℂ) ≠ 0 := by
        have hposR : 0 < (q : ℝ) * Real.sqrt δ := mul_pos hq_pos (Real.sqrt_pos.mpr hδ)
        have hcast : ((q : ℝ) * Real.sqrt δ : ℂ) = (((q : ℝ) * Real.sqrt δ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]; exact_mod_cast hposR.ne'
      have hinv : (((δ * (q : ℝ) ^ 2 : ℝ) : ℂ))⁻¹ = (((δ * (q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv]
      rw [hcpow, hinv]
      set S := ∑' m : ℤ, eExp ((m : ℝ) * ((r : ℝ) / (q : ℝ))) *
        Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (((δ * (q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ))
      calc ((q : ℝ) * Real.sqrt δ : ℂ) * (eExp (((r : ℝ) ^ 2) / (q : ℝ)) * (1 / ((q : ℝ) * Real.sqrt δ : ℂ) * S))
          = (((q : ℝ) * Real.sqrt δ : ℂ) / ((q : ℝ) * Real.sqrt δ : ℂ)) * (eExp (((r : ℝ) ^ 2) / (q : ℝ)) * S) := by ring
        _ = eExp (((r : ℝ) ^ 2) / (q : ℝ)) * S := by rw [div_self hne, one_mul]
    have hlim_sum : Tendsto (fun δ : ℝ => ∑ r ∈ Finset.range q, eExp (((r : ℝ) ^ 2) / (q : ℝ)) *
        ∑' m : ℤ, eExp ((m : ℝ) * ((r : ℝ) / (q : ℝ))) *
          Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (((δ * (q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 (quadGaussSum q)) := by
      unfold quadGaussSum
      have heq : (∑ r ∈ Finset.range q, eExp (((r : ℝ) ^ 2) / (q : ℝ))) =
          ∑ r ∈ Finset.range q, eExp (((r : ℝ) ^ 2) / (q : ℝ)) * 1 := by simp
      rw [heq]
      refine tendsto_finset_sum_C (Finset.range q) _ _ (fun r _ => Tendsto.const_mul _ ?_)
      refine tendsto_complex_theta_one (g := fun δ : ℝ => (((δ * (q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) ((r : ℝ) / (q : ℝ)) ?_
      simp only [Complex.ofReal_re]
      have hmul : Tendsto (fun δ : ℝ => δ * (q : ℝ) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
          mul_pos (Set.mem_Ioi.mp hδ) (pow_pos hq_pos 2))⟩
        have h0 : (0 : ℝ) = 0 * (q : ℝ) ^ 2 := by ring
        conv_rhs => rw [h0]
        exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const).continuousAt
      exact tendsto_inv_nhdsGT_zero.comp hmul
    exact hlim_sum.congr' (eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
      (hL_eq δ (Set.mem_Ioi.mp hδ)).symm))
  -- Limit of `R δ` as `δ → 0+` is `eps4 q * √q`.
  have hR_tendsto : Tendsto R (𝓝[>] 0) (𝓝 (eps4 q * (Real.sqrt (q : ℝ) : ℂ))) := by
    let z : ℝ → ℂ := fun δ => 4 / a δ - 2 * (q : ℂ) * Complex.I
    have hz_formula : ∀ δ : ℝ, 0 < δ →
        z δ = (δ : ℂ) * ((4 - 2 * (q : ℂ) * Complex.I * (δ : ℂ)) / ((δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2)) := by
      intro δ hδ
      have ha_ne : a δ ≠ 0 := by intro h0; have := ha_re δ hδ; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
      have hden_pos : 0 < δ ^ 2 + 4 / (q : ℝ) ^ 2 := by positivity
      have hden_ne : (δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2 ≠ 0 := by
        have hc : (δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2 = (((δ ^ 2 + 4 / (q : ℝ) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
        rw [hc]; exact_mod_cast hden_pos.ne'
      have hnum : 4 - 2 * (q : ℂ) * Complex.I * a δ = -2 * (q : ℂ) * Complex.I * (δ : ℂ) := by
        dsimp only [a]
        have h1 : 2 * (q : ℂ) * Complex.I * (2 * Complex.I / (q : ℂ)) = -4 := by
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          field_simp [hq_neC]
          linear_combination 4 * hI2
        linear_combination h1
      have hconj : a δ * ((δ : ℂ) + 2 * Complex.I / (q : ℂ)) = (δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2 := by
        dsimp only [a]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        field_simp [hq_neC]
        linear_combination -4 * hI2
      have hprod : (-2 * (q : ℂ) * Complex.I * (δ : ℂ)) * ((δ : ℂ) + 2 * Complex.I / (q : ℂ)) =
          (δ : ℂ) * (4 - 2 * (q : ℂ) * Complex.I * (δ : ℂ)) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        field_simp [hq_neC]
        linear_combination -4 * (δ : ℂ) * hI2
      have hza : z δ * a δ = -2 * (q : ℂ) * Complex.I * (δ : ℂ) := by
        dsimp only [z]; rw [sub_mul, div_mul_cancel₀ _ ha_ne, hnum]
      have hmul_den : z δ * ((δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2) =
          (δ : ℂ) * (4 - 2 * (q : ℂ) * Complex.I * (δ : ℂ)) := by
        rw [← hconj, ← mul_assoc, hza, hprod]
      have hz_eq_div : z δ = (δ : ℂ) * (4 - 2 * (q : ℂ) * Complex.I * (δ : ℂ)) / ((δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2) :=
        (eq_div_iff hden_ne).mpr hmul_den
      rw [hz_eq_div, mul_div_assoc]
    have hz_re_pos : ∀ δ : ℝ, 0 < δ → 0 < (z δ).re := by
      intro δ hδ
      rw [hz_formula δ hδ]
      have hden : (δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2 = (((δ ^ 2 + 4 / (q : ℝ) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [hden]
      have h1 : (δ : ℂ) * ((4 - 2 * (q : ℂ) * Complex.I * (δ : ℂ)) / (((δ ^ 2 + 4 / (q : ℝ) ^ 2 : ℝ) : ℂ))) =
          (((4 * δ / (δ ^ 2 + 4 / (q : ℝ) ^ 2) : ℝ) : ℂ)) +
            (((-2 * (q : ℝ) * δ ^ 2 / (δ ^ 2 + 4 / (q : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      simp only [mul_zero, sub_zero, add_zero]
      positivity
    have hR_eq : ∀ δ : ℝ, 0 < δ →
        R δ = (((q : ℝ) * Real.sqrt δ : ℂ) / ((a δ) ^ (1 / 2 : ℂ) * (z δ) ^ (1 / 2 : ℂ))) *
          ((∑' m : ℤ, eExp ((m : ℝ) * 0) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (z δ)⁻¹)) +
           ((-Complex.I) ^ q) *
            ∑' m : ℤ, eExp ((m : ℝ) * (1 / 2 : ℝ)) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (z δ)⁻¹)) := by
      intro δ hδ
      have hc_re : 0 < (1 / a δ).re := by
        rw [one_div, Complex.inv_re]
        exact div_pos (ha_re δ hδ) (Complex.normSq_pos.mpr (by
          intro h0; have := ha_re δ hδ; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this))
      have hsum_all : Summable (fun n : ℤ => Complex.exp (-(Real.pi : ℂ) / a δ * (n : ℂ) ^ 2)) := by
        refine (summable_cexp_neg_pi_mul_int_sq hc_re).congr (fun n => by congr 1; ring)
      let e2 : Fin 2 × ℤ ≃ ℤ :=
        { toFun := fun p => 2 * p.2 + (p.1.1 : ℤ)
          invFun := fun n => (⟨(n % 2).toNat, by omega⟩, n / 2)
          left_inv := by intro ⟨⟨r, hr⟩, k⟩; ext <;> simp <;> omega
          right_inv := by intro n; simp; omega }
      have hsplit2 : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a δ * (n : ℂ) ^ 2)) =
          (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * z δ * ((k : ℂ) + (0 : ℝ)) ^ 2)) +
          ((-Complex.I) ^ q) *
            ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * z δ * ((k : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ 2) := by
        rw [← Equiv.tsum_eq e2]
        have hsp : Summable (fun p : Fin 2 × ℤ => Complex.exp (-(Real.pi : ℂ) / a δ * (e2 p : ℂ) ^ 2)) :=
          hsum_all.comp_injective e2.injective
        rw [Summable.tsum_prod' hsp (fun r => hsp.comp_injective (fun _ _ h => by simpa using h))]
        rw [tsum_fintype, Fin.sum_univ_two]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine tsum_congr (fun k => ?_)
          simp only [e2, Equiv.coe_fn_mk, Fin.val_zero, Nat.cast_zero]
          dsimp only [z]
          set c : ℂ := 1 / a δ
          have hc4 : 4 / a δ = 4 * c := by dsimp only [c]; ring
          have harg : -(Real.pi : ℂ) / a δ * ((2 * k + 0 : ℤ) : ℂ) ^ 2 =
              -(Real.pi : ℂ) * (4 / a δ - 2 * (q : ℂ) * Complex.I) * ((k : ℂ) + (0 : ℝ)) ^ 2 +
                ((-(q : ℤ) * k ^ 2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            rw [show -(Real.pi : ℂ) / a δ = -(Real.pi : ℂ) * c by dsimp only [c]; ring, hc4]
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · rw [← tsum_mul_left]
          refine tsum_congr (fun k => ?_)
          simp only [e2, Equiv.coe_fn_mk, Fin.val_one, Nat.cast_one]
          dsimp only [z]
          have hnegI : (-Complex.I) ^ q = Complex.exp (-(Real.pi : ℂ) * (q : ℂ) * Complex.I / 2) := by
            have h1 : (-Complex.I) = Complex.exp (-(Real.pi : ℂ) * Complex.I / 2) := by
              rw [show -(Real.pi : ℂ) * Complex.I / 2 = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
                Complex.exp_mul_I]
              simp [Complex.cos_neg, Complex.sin_neg]
            rw [h1, ← Complex.exp_nat_mul]; congr 1; ring
          rw [hnegI, ← Complex.exp_add]
          set c : ℂ := 1 / a δ
          have hc4 : 4 / a δ = 4 * c := by dsimp only [c]; ring
          have harg : -(Real.pi : ℂ) / a δ * ((2 * k + 1 : ℤ) : ℂ) ^ 2 =
              (-(Real.pi : ℂ) * (q : ℂ) * Complex.I / 2 +
                -(Real.pi : ℂ) * (4 / a δ - 2 * (q : ℂ) * Complex.I) * ((k : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ 2) +
              ((-(q : ℤ) * (k ^ 2 + k) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            rw [show -(Real.pi : ℂ) / a δ = -(Real.pi : ℂ) * c by dsimp only [c]; ring, hc4]
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only [R]
      rw [hsplit2, complex_tsum_exp_neg_mul_add_sq (hz_re_pos δ hδ) 0,
        complex_tsum_exp_neg_mul_add_sq (hz_re_pos δ hδ) (1 / 2 : ℝ)]
      set S0 : ℂ := ∑' m : ℤ, eExp ((m : ℝ) * 0) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (z δ)⁻¹)
      set S1 : ℂ := ∑' m : ℤ, eExp ((m : ℝ) * (1 / 2 : ℝ)) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (z δ)⁻¹)
      set A : ℂ := (a δ) ^ (1 / 2 : ℂ)
      set Z : ℂ := (z δ) ^ (1 / 2 : ℂ)
      ring
    have hzinv_re : Tendsto (fun δ : ℝ => ((z δ)⁻¹).re) (𝓝[>] 0) atTop := by
      have heq : ∀ δ : ℝ, 0 < δ →
          ((z δ)⁻¹).re = (δ ^ 2 + 4 / (q : ℝ) ^ 2) / (δ * (4 + (q : ℝ) ^ 2 * δ ^ 2)) := by
        intro δ hδ
        have hden : (δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2 = (((δ ^ 2 + 4 / (q : ℝ) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
        rw [hz_formula δ hδ, hden, Complex.inv_re]
        set D : ℝ := δ ^ 2 + 4 / (q : ℝ) ^ 2
        have hDpos : 0 < D := by positivity
        have hsplit : (δ : ℂ) * ((4 - 2 * (q : ℂ) * Complex.I * (δ : ℂ)) / (D : ℂ)) =
            (((4 * δ / D : ℝ) : ℂ)) + (((-2 * (q : ℝ) * δ ^ 2 / D : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [Complex.normSq_apply, hsplit]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        have h4 : 0 < 4 + (q : ℝ) ^ 2 * δ ^ 2 := by positivity
        field_simp [hDpos.ne', hδ.ne', h4.ne']; ring
      have hlim : Tendsto (fun δ : ℝ => (δ ^ 2 + 4 / (q : ℝ) ^ 2) / (δ * (4 + (q : ℝ) ^ 2 * δ ^ 2)))
          (𝓝[>] 0) atTop := by
        have hnum : Tendsto (fun δ : ℝ => δ ^ 2 + 4 / (q : ℝ) ^ 2) (𝓝[>] 0) (𝓝 (4 / (q : ℝ) ^ 2)) := by
          have : (4 / (q : ℝ) ^ 2 : ℝ) = 0 ^ 2 + 4 / (q : ℝ) ^ 2 := by ring
          conv_rhs => rw [this]
          exact tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow 2).add continuous_const).continuousAt
        have hden : Tendsto (fun δ : ℝ => δ * (4 + (q : ℝ) ^ 2 * δ ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
            mul_pos (Set.mem_Ioi.mp hδ)
              (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 4)
                (mul_nonneg (sq_nonneg _) (sq_nonneg _))))⟩
          have h0 : (0 : ℝ) = 0 * (4 + (q : ℝ) ^ 2 * 0 ^ 2) := by ring
          conv_rhs => rw [h0]
          exact tendsto_nhdsWithin_of_tendsto_nhds
            (continuous_id.mul (continuous_const.add (continuous_const.mul (continuous_pow 2)))).continuousAt
        have hinv := tendsto_inv_nhdsGT_zero.comp hden
        simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop (by positivity : (0 : ℝ) < 4 / (q : ℝ) ^ 2) hnum hinv
      exact hlim.congr' (eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
        (heq δ (Set.mem_Ioi.mp hδ)).symm))
    have ha_tendsto : Tendsto (fun δ : ℝ => (a δ) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 ((1 - Complex.I) / (Real.sqrt (q : ℝ) : ℂ))) := by
      rw [← cpow_neg_two_I_div_half hq]
      have ha_lim : Tendsto a (𝓝[>] 0) (𝓝 (-(2 : ℂ) * Complex.I / (q : ℂ))) := by
        have h0 : -(2 : ℂ) * Complex.I / (q : ℂ) = ((0 : ℝ) : ℂ) - 2 * Complex.I / (q : ℂ) := by simp; ring
        rw [h0]
        exact tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.sub continuous_const).continuousAt
      have hslit : -(2 : ℂ) * Complex.I / (q : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; right
        have hc : -(2 : ℂ) * Complex.I / (q : ℂ) = (((-2 / (q : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [hc, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
        simp only [mul_one, mul_zero, add_zero]
        exact (div_neg_of_neg_of_pos (by norm_num) hq_pos).ne
      exact (continuousAt_cpow_const hslit).tendsto.comp ha_lim
    have hz_sqrt_tendsto : Tendsto (fun δ : ℝ => (z δ) ^ (1 / 2 : ℂ) / (Real.sqrt δ : ℂ))
        (𝓝[>] 0) (𝓝 (q : ℂ)) := by
      let u : ℝ → ℂ := fun δ => (4 - 2 * (q : ℂ) * Complex.I * (δ : ℂ)) / ((δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2)
      have heq : ∀ δ : ℝ, 0 < δ → (z δ) ^ (1 / 2 : ℂ) / (Real.sqrt δ : ℂ) = (u δ) ^ (1 / 2 : ℂ) := by
        intro δ hδ
        rw [hz_formula δ hδ]
        have hsqrt_ne : (Real.sqrt δ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hδ).ne'
        have hδ_ne : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
        have hu_ne : u δ ≠ 0 := by
          intro hu0
          have hz0 : z δ = 0 := by rw [hz_formula δ hδ]; change (δ : ℂ) * u δ = 0; rw [hu0, mul_zero]
          have := hz_re_pos δ hδ
          rw [hz0, Complex.zero_re] at this
          exact lt_irrefl 0 this
        have hδ_cpow : (δ : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt δ : ℂ) := by
          have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, ← Complex.ofReal_cpow hδ.le, ← Real.sqrt_eq_rpow]
        have hmul_cp : ((δ : ℂ) * u δ) ^ (1 / 2 : ℂ) = (δ : ℂ) ^ (1 / 2 : ℂ) * (u δ) ^ (1 / 2 : ℂ) := by
          rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hδ_ne hu_ne),
            Complex.cpow_def_of_ne_zero hδ_ne, Complex.cpow_def_of_ne_zero hu_ne,
            Complex.log_ofReal_mul hδ hu_ne, add_mul, Complex.exp_add, Complex.ofReal_log hδ.le]
        change ((δ : ℂ) * u δ) ^ (1 / 2 : ℂ) / (Real.sqrt δ : ℂ) = (u δ) ^ (1 / 2 : ℂ)
        rw [hmul_cp, hδ_cpow, mul_div_cancel_left₀ _ hsqrt_ne]
      have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 ((q : ℂ) ^ 2)) := by
        have h1 : Tendsto (fun δ : ℝ => 4 - 2 * (q : ℂ) * Complex.I * (δ : ℂ)) (𝓝[>] 0) (𝓝 (4 : ℂ)) := by
          have : (4 : ℂ) = 4 - 2 * (q : ℂ) * Complex.I * ((0 : ℝ) : ℂ) := by simp
          conv_rhs => rw [this]
          exact tendsto_nhdsWithin_of_tendsto_nhds
            (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        have h2 : Tendsto (fun δ : ℝ => (δ : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2) (𝓝[>] 0) (𝓝 (4 / (q : ℂ) ^ 2)) := by
          have : (4 / (q : ℂ) ^ 2 : ℂ) = ((0 : ℝ) : ℂ) ^ 2 + 4 / (q : ℂ) ^ 2 := by simp
          conv_rhs => rw [this]
          exact tendsto_nhdsWithin_of_tendsto_nhds ((Complex.continuous_ofReal.pow 2).add continuous_const).continuousAt
        have hne : (4 / (q : ℂ) ^ 2 : ℂ) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hq_neC)
        have hdiv := h1.div h2 hne
        have hval : (4 : ℂ) / (4 / (q : ℂ) ^ 2) = (q : ℂ) ^ 2 := by field_simp [hq_neC]
        rwa [hval] at hdiv
      have hslit : ((q : ℂ) ^ 2) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        have hc : (q : ℂ) ^ 2 = (((q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.ofReal_re]; positivity
      have hq_cpow : ((q : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (q : ℂ) := by
        have hc : (q : ℂ) ^ 2 = (((q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, h1, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hq_pos.le]
        rfl
      have hlim := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).tendsto.comp hu_lim
      rw [hq_cpow] at hlim
      exact hlim.congr' (eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
        (heq δ (Set.mem_Ioi.mp hδ)).symm))
    have hpref : Tendsto (fun δ : ℝ =>
        ((q : ℝ) * Real.sqrt δ : ℂ) / ((a δ) ^ (1 / 2 : ℂ) * (z δ) ^ (1 / 2 : ℂ)))
        (𝓝[>] 0) (𝓝 ((Real.sqrt (q : ℝ) : ℂ) / (1 - Complex.I))) := by
      have heq : ∀ δ : ℝ, 0 < δ →
          ((q : ℝ) * Real.sqrt δ : ℂ) / ((a δ) ^ (1 / 2 : ℂ) * (z δ) ^ (1 / 2 : ℂ)) =
            (q : ℂ) / ((a δ) ^ (1 / 2 : ℂ) * ((z δ) ^ (1 / 2 : ℂ) / (Real.sqrt δ : ℂ))) := by
        intro δ hδ
        have hsqrt_ne : (Real.sqrt δ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hδ).ne'
        push_cast; field_simp [hsqrt_ne]
      have hden_lim := ha_tendsto.mul hz_sqrt_tendsto
      have hden_ne : ((1 - Complex.I) / (Real.sqrt (q : ℝ) : ℂ)) * (q : ℂ) ≠ 0 :=
        mul_ne_zero (div_ne_zero (by intro h0; have := congr_arg Complex.re h0; simp at this)
          (by exact_mod_cast (Real.sqrt_pos.mpr hq_pos).ne')) hq_neC
      have hlim := (tendsto_const_nhds (x := (q : ℂ))).div hden_lim hden_ne
      have hval : (q : ℂ) / (((1 - Complex.I) / (Real.sqrt (q : ℝ) : ℂ)) * (q : ℂ)) =
          (Real.sqrt (q : ℝ) : ℂ) / (1 - Complex.I) := by
        have hne1 : (1 - Complex.I) ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this
        have hsqrt_ne : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hq_pos).ne'
        field_simp [hq_neC, hne1, hsqrt_ne]
      rw [hval] at hlim
      exact hlim.congr' (eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
        (heq δ (Set.mem_Ioi.mp hδ)).symm))
    have hsum_lim : Tendsto (fun δ : ℝ =>
        (∑' m : ℤ, eExp ((m : ℝ) * 0) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (z δ)⁻¹)) +
        ((-Complex.I) ^ q) *
          ∑' m : ℤ, eExp ((m : ℝ) * (1 / 2 : ℝ)) * Complex.exp (-(Real.pi : ℂ) * ((m : ℝ) ^ 2 : ℂ) * (z δ)⁻¹))
        (𝓝[>] 0) (𝓝 (1 + (-Complex.I) ^ q)) := by
      simpa using (tendsto_complex_theta_one 0 hzinv_re).add
        (Tendsto.const_mul ((-Complex.I) ^ q) (tendsto_complex_theta_one (1 / 2 : ℝ) hzinv_re))
    have hfinal := hpref.mul hsum_lim
    have hval_final : ((Real.sqrt (q : ℝ) : ℂ) / (1 - Complex.I)) * (1 + (-Complex.I) ^ q) =
        eps4 q * (Real.sqrt (q : ℝ) : ℂ) := by
      have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by rcases hodd with ⟨k, rfl⟩; omega
      have hne1 : (1 - Complex.I) ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this
      have hpow4 : (-Complex.I) ^ 4 = 1 := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (Complex.I ^ 2 - 1) * hI2
      have hpow_mod : (-Complex.I) ^ q = (-Complex.I) ^ (q % 4) := by
        have hq_div : q = 4 * (q / 4) + q % 4 := (Nat.div_add_mod q 4).symm
        conv_lhs => rw [hq_div]
        rw [pow_add, pow_mul, hpow4, one_pow, one_mul]
      rw [hpow_mod]
      rcases hq4 with h1 | h3
      · unfold eps4; rw [h1]; simp only [↓reduceIte, pow_one]
        field_simp [hne1]; ring
      · unfold eps4; rw [h3]; simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have h3val : (-Complex.I) ^ 3 = Complex.I := by
          linear_combination (-Complex.I) * Complex.I_sq
        rw [h3val]; field_simp [hne1]
        linear_combination (Real.sqrt (q : ℝ) : ℂ) * Complex.I_sq
    rw [hval_final] at hfinal
    exact hfinal.congr' (eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
      (hR_eq δ (Set.mem_Ioi.mp hδ)).symm))
  have hL_eq_R : Tendsto L (𝓝[>] 0) (𝓝 (eps4 q * (Real.sqrt (q : ℝ) : ℂ))) :=
    hR_tendsto.congr' (eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
      (hLR δ (Set.mem_Ioi.mp hδ)).symm))
  exact tendsto_nhds_unique hL_tendsto hL_eq_R

/-- For any odd prime `p`, `gaussSum (jacobiDirichletChar p) ZMod.stdAddChar = eps4 p * √p`. -/
lemma gaussSum_jacobiDirichletChar_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    gaussSum (jacobiDirichletChar p) ZMod.stdAddChar = eps4 p * (Real.sqrt (p : ℝ) : ℂ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [← quadGaussSum_eval_odd hp.pos hodd]
  have hquad_eq : quadGaussSum p = ∑ r : ZMod p, ZMod.stdAddChar (r ^ 2) := by
    unfold quadGaussSum; symm
    refine Finset.sum_bij (fun (r : ZMod p) _ => r.val) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
    · intro r₁ _ r₂ _ h; exact ZMod.val_injective p h
    · intro b hb; exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
    · intro r _
      have hr : r ^ 2 = (((r.val ^ 2 : ℕ) : ZMod p)) := by simp [ZMod.natCast_zmod_val]
      rw [hr, ZMod.stdAddChar_apply]
      have htc := ZMod.toCircle_intCast (N := p) ((r.val ^ 2 : ℕ) : ℤ)
      rw [Int.cast_natCast] at htc; rw [htc]; unfold eExp; congr 1; push_cast; ring
  rw [hquad_eq]
  have hfiber : ∑ r : ZMod p, ZMod.stdAddChar (r ^ 2) =
      ∑ a : ZMod p, ((((Finset.univ : Finset (ZMod p)).filter (fun r => r ^ 2 = a)).card : ℕ) : ℂ) *
        ZMod.stdAddChar a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : ZMod p => r ^ 2) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro a _
    have hconst : ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (fun r => r ^ 2 = a), ZMod.stdAddChar (r ^ 2) =
        ∑ _r ∈ (Finset.univ : Finset (ZMod p)).filter (fun r => r ^ 2 = a), ZMod.stdAddChar a := by
      apply Finset.sum_congr rfl; intro r hr; rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_sq : ∀ a : ZMod p,
      ((((Finset.univ : Finset (ZMod p)).filter (fun r => r ^ 2 = a)).card : ℕ) : ℂ) =
        1 + jacobiDirichletChar p a := by
    intro a
    have hjac : jacobiDirichletChar p a = (quadraticChar (ZMod p) a : ℂ) := by
      change (jacobiSym (a.val : ℤ) p : ℂ) = (quadraticChar (ZMod p) a : ℂ)
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      change (quadraticChar (ZMod p) ((a.val : ℤ) : ZMod p) : ℂ) = _
      simp [ZMod.natCast_zmod_val]
    rw [hjac]
    by_cases ha0 : a = 0
    · subst ha0
      have hf : (Finset.univ : Finset (ZMod p)).filter (fun r => r ^ 2 = 0) = {0} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, sq_eq_zero_iff]
      rw [hf, Finset.card_singleton]; simp
    · by_cases hsq : IsSquare a
      · rcases hsq with ⟨u, rfl⟩
        have hu0 : u ≠ 0 := by intro h0; subst h0; simp at ha0
        have hne : u ≠ -u := by
          intro h
          have h2u : (2 : ZMod p) * u = 0 := by linear_combination h
          have h2ne : (2 : ZMod p) ≠ 0 := by
            rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
            exact fun hd => hp2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) hd) hp.two_le)
          exact hu0 ((mul_eq_zero.mp h2u).resolve_left h2ne)
        have hf : (Finset.univ : Finset (ZMod p)).filter (fun r => r ^ 2 = u * u) = {u, -u} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rw [show u * u = u ^ 2 from (sq u).symm, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hf, Finset.card_pair hne]
        have hq1 : quadraticChar (ZMod p) (u * u) = 1 := by
          rw [show u * u = u ^ 2 from (sq u).symm, map_pow]
          exact quadraticChar_sq_one hu0
        rw [hq1]; norm_num
      · have hf : (Finset.univ : Finset (ZMod p)).filter (fun r => r ^ 2 = a) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact hsq ⟨r, by rw [← sq, h]⟩
        rw [hf, Finset.card_empty]
        have hqneg : quadraticChar (ZMod p) a = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hsq
        rw [hqneg]; norm_num
  have hsum_add : ∑ a : ZMod p, ZMod.stdAddChar a = 0 := by
    have hnt : ZMod.stdAddChar ≠ (1 : AddChar (ZMod p) ℂ) := by
      intro h1
      have hval := congr_fun (congr_arg DFunLike.coe h1) (1 : ZMod p)
      simp only [one_apply] at hval
      have hnorm : ‖ZMod.stdAddChar (1 : ZMod p) - 1‖ = 0 := by rw [hval, sub_self, norm_zero]
      have hge := norm_stdAddChar_sub_one_ge (q := p) (a := 1) le_rfl hp.one_lt
      have hpos : (0 : ℝ) < 4 * ((min 1 (p - 1) : ℕ) : ℝ) / (p : ℝ) := by
        have : 1 ≤ min 1 (p - 1) := by have := hp.two_le; omega
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        positivity
      simp only [Nat.cast_one] at hge
      linarith
    exact AddChar.sum_eq_zero_of_ne_one hnt
  rw [hfiber]
  simp_rw [hcard_sq, add_mul, one_mul]
  rw [Finset.sum_add_distrib, hsum_add, zero_add]
  rfl

/-- CRT factorization of Gauss sums for coprime moduli `q₁, q₂ ≥ 1`. -/
lemma gaussSum_mul_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂)
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (χ : DirichletCharacter ℂ (q₁ * q₂))
    (hχ : ∀ a : ZMod (q₁ * q₂), χ a = χ₁ (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) a) *
      χ₂ (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) a)) :
    gaussSum χ ZMod.stdAddChar =
      χ₁ (q₂ : ZMod q₁) * χ₂ (q₁ : ZMod q₂) *
        gaussSum χ₁ ZMod.stdAddChar * gaussSum χ₂ ZMod.stdAddChar := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let e : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) :=
    { toFun := fun p => (q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂)) +
        (q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂))
      invFun := fun a =>
        ((q₂ : ZMod q₁)⁻¹ * ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) a,
         (q₁ : ZMod q₂)⁻¹ * ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) a)
      left_inv := by
        intro ⟨x, y⟩
        have hu1 : IsUnit (q₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm
        have hu2 : IsUnit (q₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop
        ext
        · simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu1, one_mul]
        · simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add]
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul]
      right_inv := by
        intro a
        dsimp only
        set x : ZMod q₁ := (q₂ : ZMod q₁)⁻¹ * ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) a
        set y : ZMod q₂ := (q₁ : ZMod q₂)⁻¹ * ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) a
        have hu1 : IsUnit (q₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm
        have hu2 : IsUnit (q₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop
        set lhs : ℕ := q₂ * x.val + q₁ * y.val
        have hlhs_cast : (q₂ : ZMod (q₁ * q₂)) * (x.val : ZMod (q₁ * q₂)) +
            (q₁ : ZMod (q₁ * q₂)) * (y.val : ZMod (q₁ * q₂)) = (lhs : ZMod (q₁ * q₂)) := by
          push_cast [lhs]; rfl
        rw [hlhs_cast, ← ZMod.natCast_zmod_val a, ZMod.natCast_eq_natCast_iff,
          ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
        constructor
        · rw [← ZMod.natCast_eq_natCast_iff]
          simp only [lhs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
          have hca : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) a = (a.val : ZMod q₁) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val a]
            rw [map_natCast]
          rw [show x = (q₂ : ZMod q₁)⁻¹ * (a.val : ZMod q₁) by dsimp only [x]; rw [hca]]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu1, one_mul]
        · rw [← ZMod.natCast_eq_natCast_iff]
          simp only [lhs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add]
          have hca : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) a = (a.val : ZMod q₂) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val a]
            rw [map_natCast]
          rw [show y = (q₁ : ZMod q₂)⁻¹ * (a.val : ZMod q₂) by dsimp only [y]; rw [hca]]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu2, one_mul] }
  unfold gaussSum
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ x : ZMod q₁, ∀ y : ZMod q₂,
      χ (e (x, y)) * ZMod.stdAddChar (e (x, y)) =
        (χ₁ (q₂ : ZMod q₁) * χ₂ (q₁ : ZMod q₂)) *
          (χ₁ x * ZMod.stdAddChar x) * (χ₂ y * ZMod.stdAddChar y) := by
    intro x y
    rw [hχ (e (x, y))]
    have hc1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (e (x, y)) = (q₂ : ZMod q₁) * x := by
      simp only [e, Equiv.coe_fn_mk, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero]
    have hc2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (e (x, y)) = (q₁ : ZMod q₂) * y := by
      simp only [e, Equiv.coe_fn_mk, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, zero_add]
    rw [hc1, hc2, map_mul, map_mul]
    have hadd : ZMod.stdAddChar (e (x, y)) = ZMod.stdAddChar x * ZMod.stdAddChar y := by
      simp only [e, Equiv.coe_fn_mk]; rw [AddChar.map_add_eq_mul]
      have h1 : ZMod.stdAddChar ((q₂ : ZMod (q₁ * q₂)) * (x.val : ZMod (q₁ * q₂))) = ZMod.stdAddChar x := by
        have hval : ((q₂ : ZMod (q₁ * q₂)) * (x.val : ZMod (q₁ * q₂))) = (((q₂ * x.val : ℕ) : ZMod (q₁ * q₂))) := by
          push_cast; rfl
        rw [hval, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
        have hx1 := ZMod.toCircle_intCast (N := q₁ * q₂) ((q₂ * x.val : ℕ) : ℤ)
        have hx2 := ZMod.toCircle_intCast (N := q₁) (x.val : ℤ)
        rw [Int.cast_natCast] at hx1 hx2
        conv_rhs => rw [← ZMod.natCast_zmod_val x]
        rw [hx1, hx2]; congr 1
        have hq1_ne : (q₁ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q₁
        have hq2_ne : (q₂ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q₂
        push_cast; field_simp [hq1_ne, hq2_ne]
      have h2 : ZMod.stdAddChar ((q₁ : ZMod (q₁ * q₂)) * (y.val : ZMod (q₁ * q₂))) = ZMod.stdAddChar y := by
        have hval : ((q₁ : ZMod (q₁ * q₂)) * (y.val : ZMod (q₁ * q₂))) = (((q₁ * y.val : ℕ) : ZMod (q₁ * q₂))) := by
          push_cast; rfl
        rw [hval, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
        have hy1 := ZMod.toCircle_intCast (N := q₁ * q₂) ((q₁ * y.val : ℕ) : ℤ)
        have hy2 := ZMod.toCircle_intCast (N := q₂) (y.val : ℤ)
        rw [Int.cast_natCast] at hy1 hy2
        conv_rhs => rw [← ZMod.natCast_zmod_val y]
        rw [hy1, hy2]; congr 1
        have hq1_ne : (q₁ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q₁
        have hq2_ne : (q₂ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q₂
        push_cast; field_simp [hq1_ne, hq2_ne]
      rw [h1, h2]
    rw [hadd]; ring
  simp_rw [hterm]
  calc ∑ x : ZMod q₁, ∑ y : ZMod q₂,
        χ₁ (q₂ : ZMod q₁) * χ₂ (q₁ : ZMod q₂) * (χ₁ x * ZMod.stdAddChar x) * (χ₂ y * ZMod.stdAddChar y)
      = χ₁ (q₂ : ZMod q₁) * χ₂ (q₁ : ZMod q₂) *
          ∑ x : ZMod q₁, ∑ y : ZMod q₂, (χ₁ x * ZMod.stdAddChar x) * (χ₂ y * ZMod.stdAddChar y) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    _ = χ₁ (q₂ : ZMod q₁) * χ₂ (q₁ : ZMod q₂) *
          ((∑ x : ZMod q₁, χ₁ x * ZMod.stdAddChar x) * (∑ y : ZMod q₂, χ₂ y * ZMod.stdAddChar y)) := by
        rw [Finset.sum_mul_sum]
    _ = _ := by ring

/-- **Gauss's Sign Theorem for odd squarefree moduli**:
for every odd squarefree `u ≥ 1`, `gaussSum (jacobiDirichletChar u) ZMod.stdAddChar = eps4 u * √u`. -/
theorem gaussSum_jacobiDirichletChar_oddSqf :
    ∀ (u : ℕ) [NeZero u], Odd u → Squarefree u →
      gaussSum (jacobiDirichletChar u) ZMod.stdAddChar = eps4 u * (Real.sqrt (u : ℝ) : ℂ) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro _ hodd hsqf
    have hu_pos : 0 < u := NeZero.pos u
    by_cases hu1 : u = 1
    · subst hu1
      unfold gaussSum eps4
      have hcard : (Finset.univ : Finset (ZMod 1)) = {0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x 0
      rw [hcard, Finset.sum_singleton]
      have h1 : jacobiDirichletChar 1 (0 : ZMod 1) = 1 := by
        rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
      have h2 : ZMod.stdAddChar (0 : ZMod 1) = 1 := AddChar.map_zero_eq_one ZMod.stdAddChar
      rw [h1, h2]; simp
    · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hu1
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; rcases hp_dvd with ⟨k, rfl⟩; rcases hodd with ⟨t, ht⟩; omega
      set v := u / p
      have hu_eq : u = p * v := (Nat.mul_div_cancel' hp_dvd).symm
      have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hu_pos hp_dvd) hp.pos
      have hv_lt : v < u := Nat.div_lt_self hu_pos hp.one_lt
      have hcop : Nat.Coprime p v := hp.coprime_iff_not_dvd.mpr (fun hpv =>
        hp.not_isUnit (hsqf p (by rcases hpv with ⟨k, hk⟩; exact ⟨k, by rw [hu_eq, hk]; ring⟩)))
      have hv_odd : Odd v := by
        rcases hodd with ⟨t, ht⟩; rw [Nat.odd_iff]
        by_contra he
        have hv2 : 2 ∣ v := by omega
        rcases hv2 with ⟨k, hk⟩
        have : u = 2 * (p * k) := by rw [hu_eq, hk]; ring
        omega
      have hv_sqf : Squarefree v := hsqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero v := ⟨hv_pos.ne'⟩
      have hχ_split : ∀ a : ZMod (p * v),
          jacobiDirichletChar (p * v) a =
            jacobiDirichletChar p (ZMod.castHom (dvd_mul_right p v) (ZMod p) a) *
            jacobiDirichletChar v (ZMod.castHom (dvd_mul_left v p) (ZMod v) a) := by
        intro a
        have ha : a = (a.val : ZMod (p * v)) := (ZMod.natCast_zmod_val a).symm
        conv_lhs => rw [ha]
        conv_rhs => rw [ha]
        simp only [map_natCast, jacobiDirichletChar_natCast]
        rw [jacobiSym.mul_right, Int.cast_mul]
      have hfac := gaussSum_mul_coprime hcop (jacobiDirichletChar p) (jacobiDirichletChar v)
        (jacobiDirichletChar (p * v)) hχ_split
      have hgp := gaussSum_jacobiDirichletChar_prime hp hp2
      have hgv := ih v hv_lt hv_odd hv_sqf
      rw [jacobiDirichletChar_natCast, jacobiDirichletChar_natCast, hgp, hgv] at hfac
      have hrec : (jacobiSym (v : ℤ) p : ℂ) * (jacobiSym (p : ℤ) v : ℂ) =
          (if p % 4 = 3 ∧ v % 4 = 3 then (-1 : ℂ) else 1) := by
        have h1 := jacobiSym_reciprocity_mod4 (hp.odd_of_ne_two hp2) hv_odd
        have hsq1 : jacobiSym (p : ℤ) v ^ 2 = 1 := by
          apply jacobiSym.sq_one; simpa [Int.gcd_def, Int.natAbs_natCast] using hcop
        have hprod : jacobiSym (v : ℤ) p * jacobiSym (p : ℤ) v =
            (if p % 4 = 3 ∧ v % 4 = 3 then (-1 : ℤ) else 1) := by
          rw [h1, mul_assoc, ← sq, hsq1, mul_one]
        have := congr_arg (fun z : ℤ => (z : ℂ)) hprod
        push_cast at this
        simpa only [apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] using this
      have heps_mul : (if p % 4 = 3 ∧ v % 4 = 3 then (-1 : ℂ) else 1) * eps4 p * eps4 v = eps4 (p * v) := by
        have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩; omega
        have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by rcases hv_odd with ⟨k, hk⟩; omega
        unfold eps4
        rcases hp4 with hp1 | hp3 <;> rcases hv4 with hv1 | hv3
        · have hmul4 : (p * v) % 4 = 1 := by rw [Nat.mul_mod, hp1, hv1]
          simp [hp1, hv1, hmul4]
        · have hmul4 : (p * v) % 4 = 3 := by rw [Nat.mul_mod, hp1, hv3]
          simp [hp1, hv3, hmul4]
        · have hmul4 : (p * v) % 4 = 3 := by rw [Nat.mul_mod, hp3, hv1]
          simp [hp3, hv1, hmul4]
        · have hmul4 : (p * v) % 4 = 1 := by rw [Nat.mul_mod, hp3, hv3]
          simp [hp3, hv3, hmul4]
      have hsqrt_mul : (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (v : ℝ) : ℂ) =
          (Real.sqrt ((p * v : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg p), Nat.cast_mul]
      have hrew : ∀ (a b : ℕ) [NeZero a] [NeZero b], a = b →
          gaussSum (jacobiDirichletChar a) ZMod.stdAddChar =
            gaussSum (jacobiDirichletChar b) ZMod.stdAddChar := by
        rintro a _ _ _ rfl; rfl
      rw [hrew u (p * v) hu_eq, hfac, hu_eq]
      calc (jacobiSym (v : ℤ) p : ℂ) * (jacobiSym (p : ℤ) v : ℂ) *
            (eps4 p * (Real.sqrt (p : ℝ) : ℂ)) * (eps4 v * (Real.sqrt (v : ℝ) : ℂ))
          = ((jacobiSym (v : ℤ) p : ℂ) * (jacobiSym (p : ℤ) v : ℂ) * eps4 p * eps4 v) *
              ((Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (v : ℝ) : ℂ)) := by ring
        _ = eps4 (p * v) * (Real.sqrt ((p * v : ℕ) : ℝ) : ℂ) := by rw [hrec, heps_mul, hsqrt_mul]

private def chi4Val (a : ZMod 4) : ℤ :=
  if a.val = 1 then 1 else if a.val = 3 then -1 else 0

private lemma chi4Val_mul (a b : ZMod 4) : chi4Val (a * b) = chi4Val a * chi4Val b := by
  decide +revert

/-- The unique primitive Dirichlet character mod `4`: `χ₄(1) = 1, χ₄(3) = -1, χ₄(0) = χ₄(2) = 0`. -/
def chi4Char : DirichletCharacter ℂ 4 where
  toFun a := (chi4Val a : ℂ)
  map_one' := by
    have : chi4Val (1 : ZMod 4) = 1 := by decide
    simp [this]
  map_mul' a b := by
    simp only [chi4Val_mul, Int.cast_mul]
  map_nonunit' a ha := by
    have h02 : a = 0 ∨ a = 2 := by
      fin_cases a
      · exact Or.inl rfl
      · exact absurd isUnit_one ha
      · exact Or.inr rfl
      · exact absurd ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)) ha
    rcases h02 with rfl | rfl
    · have : chi4Val (0 : ZMod 4) = 0 := by decide
      simp [this]
    · have : chi4Val (2 : ZMod 4) = 0 := by decide
      simp [this]

lemma chi4Char_natCast (n : ℕ) :
    chi4Char (n : ZMod 4) = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  change ((if (n : ZMod 4).val = 1 then (1 : ℤ) else if (n : ZMod 4).val = 3 then -1 else 0 : ℤ) : ℂ) = _
  rw [ZMod.val_natCast]
  split_ifs <;> simp

lemma gaussSum_chi4Char : gaussSum chi4Char ZMod.stdAddChar = 2 * Complex.I := by
  unfold gaussSum
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hsum : ∑ a : ZMod 4, chi4Char a * ZMod.stdAddChar a =
      ZMod.stdAddChar (1 : ZMod 4) - ZMod.stdAddChar (3 : ZMod 4) := by
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 4) ≠ 3 by decide,
      show (1 : ZMod 4) ≠ 2 by decide, show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
      or_self, not_false_eq_true]
    have h0 : chi4Char (0 : ZMod 4) = 0 := by simpa using chi4Char_natCast 0
    have h1 : chi4Char (1 : ZMod 4) = 1 := by simp
    have h2 : chi4Char (2 : ZMod 4) = 0 := by simpa using chi4Char_natCast 2
    have h3 : chi4Char (3 : ZMod 4) = -1 := by simpa using chi4Char_natCast 3
    rw [h0, h1, h2, h3]; ring
  rw [hsum]
  have hs1 : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
    rw [ZMod.stdAddChar_apply]
    have htc := ZMod.toCircle_intCast (N := 4) 1
    have h1 : ((1 : ℤ) : ZMod 4) = (1 : ZMod 4) := by norm_num
    rw [h1] at htc
    change ((ZMod.toCircle (1 : ZMod 4) : Circle) : ℂ) = Complex.I
    rw [htc]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp
  have hs3 : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
    rw [ZMod.stdAddChar_apply]
    have htc := ZMod.toCircle_intCast (N := 4) 3
    have h3 : ((3 : ℤ) : ZMod 4) = (3 : ZMod 4) := by norm_num
    rw [h3] at htc
    change ((ZMod.toCircle (3 : ZMod 4) : Circle) : ℂ) = -Complex.I
    rw [htc]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) = (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hcos : Complex.cos ((3 * Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero, Complex.ofReal_zero]
    have hsin : Complex.sin ((3 * Real.pi / 2 : ℝ) : ℂ) = -1 := by
      rw [← Complex.ofReal_sin, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]; simp
    rw [hcos, hsin]; ring
  rw [hs1, hs3]; ring

/-- For odd `u ≥ 1`, the even quadratic character `ψ_u = χ₄ · χ_u` modulo `4u`. -/
def psiMod4Char (u : ℕ) [NeZero u] : DirichletCharacter ℂ (4 * u) where
  toFun a := chi4Char (ZMod.castHom (dvd_mul_right 4 u) (ZMod 4) a) *
    jacobiDirichletChar u (ZMod.castHom (dvd_mul_left u 4) (ZMod u) a)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul]; ring
  map_nonunit' a ha := by
    have hnc : ¬ Nat.Coprime a.val (4 * u) := by
      intro hcop; apply ha; rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime a.val (4 * u)).mpr hcop
    rw [Nat.coprime_mul_iff_right] at hnc
    by_cases h4 : Nat.Coprime a.val 4
    · have hu : ¬ Nat.Coprime a.val u := fun hu => hnc ⟨h4, hu⟩
      have hnu : ¬ IsUnit (ZMod.castHom (dvd_mul_left u 4) (ZMod u) a) := by
        intro his; apply hu
        rw [← ZMod.natCast_zmod_val a, map_natCast] at his
        exact (ZMod.isUnit_iff_coprime a.val u).mp his
      rw [MulChar.map_nonunit _ hnu, mul_zero]
    · have hnu : ¬ IsUnit (ZMod.castHom (dvd_mul_right 4 u) (ZMod 4) a) := by
        intro his; apply h4
        rw [← ZMod.natCast_zmod_val a, map_natCast] at his
        exact (ZMod.isUnit_iff_coprime a.val 4).mp his
      rw [MulChar.map_nonunit _ hnu, zero_mul]

lemma psiMod4Char_natCast (u : ℕ) [NeZero u] (n : ℕ) :
    psiMod4Char u (n : ZMod (4 * u)) =
      (if n % 4 = 1 then (1 : ℂ) else if n % 4 = 3 then -1 else 0) * (jacobiSym (n : ℤ) u : ℂ) := by
  change chi4Char (ZMod.castHom (dvd_mul_right 4 u) (ZMod 4) (n : ZMod (4 * u))) *
    jacobiDirichletChar u (ZMod.castHom (dvd_mul_left u 4) (ZMod u) (n : ZMod (4 * u))) = _
  simp only [map_natCast, chi4Char_natCast, jacobiDirichletChar_natCast]

/-- For odd squarefree `u ≡ 3 (mod 4)`, `psiMod4Char u` is primitive of modulus `4u`,
is even (`ψ(-1) = 1`), and has positive real Gauss sum `2 * √u = √(4u)`. -/
theorem gaussSum_psiMod4Char {u : ℕ} [NeZero u] (hodd : Odd u) (hsqf : Squarefree u)
    (hu3 : u % 4 = 3) :
    (psiMod4Char u).IsPrimitive ∧
    psiMod4Char u (-1 : ZMod (4 * u)) = 1 ∧
    gaussSum (psiMod4Char u) ZMod.stdAddChar = (Real.sqrt ((4 * u : ℕ) : ℝ) : ℂ) := by
  have hcop4u : Nat.Coprime 4 u := by
    have h2 : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2; rcases h2 with ⟨k, rfl⟩; rcases hodd with ⟨t, ht⟩; omega)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
  have hgs : gaussSum (psiMod4Char u) ZMod.stdAddChar = (Real.sqrt ((4 * u : ℕ) : ℝ) : ℂ) := by
    have hfac := gaussSum_mul_coprime hcop4u chi4Char (jacobiDirichletChar u) (psiMod4Char u)
      (fun _ => rfl)
    rw [gaussSum_chi4Char, gaussSum_jacobiDirichletChar_oddSqf u hodd hsqf,
      chi4Char_natCast, jacobiDirichletChar_natCast] at hfac
    have h4jac : jacobiSym ((4 : ℕ) : ℤ) u = 1 := by
      have : ((4 : ℕ) : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [this]; apply jacobiSym.sq_one'
      have h2 : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2; rcases h2 with ⟨k, rfl⟩; rcases hodd with ⟨t, ht⟩; omega)
      simpa [Int.gcd_def] using h2
    have heps : eps4 u = Complex.I := by unfold eps4; simp [hu3]
    rw [hu3, h4jac, heps] at hfac
    simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Int.cast_one, mul_one] at hfac
    rw [hfac]
    have hsqrt4 : (Real.sqrt ((4 * u : ℕ) : ℝ) : ℂ) = 2 * (Real.sqrt (u : ℝ) : ℂ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by norm_num, Complex.ofReal_mul]; norm_num
    rw [hsqrt4]; linear_combination -2 * (Real.sqrt (u : ℝ) : ℂ) * Complex.I_sq
  have heven : psiMod4Char u (-1 : ZMod (4 * u)) = 1 := by
    have hmap : psiMod4Char u (-1 : ZMod (4 * u)) =
        chi4Char (-1 : ZMod 4) * jacobiDirichletChar u (-1 : ZMod u) := by
      change chi4Char (ZMod.castHom (dvd_mul_right 4 u) (ZMod 4) (-1)) *
        jacobiDirichletChar u (ZMod.castHom (dvd_mul_left u 4) (ZMod u) (-1)) = _
      simp
    rw [hmap]
    have hc4 : chi4Char (-1 : ZMod 4) = -1 := by
      rw [show (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide, chi4Char_natCast]; norm_num
    have hju : jacobiDirichletChar u (-1 : ZMod u) = -1 := by
      have hu_pos : 0 < u := NeZero.pos u
      have hcast : (-1 : ZMod u) = ((u - 1 : ℕ) : ZMod u) := by
        rw [Nat.cast_sub (by omega : 1 ≤ u), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hcast, jacobiDirichletChar_natCast]
      have hmod : ((u - 1 : ℕ) : ℤ) % (u : ℤ) = (-1 : ℤ) % (u : ℤ) := by
        have h1 : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
        rw [h1, show (u : ℤ) - 1 = (-1 : ℤ) + (u : ℤ) * 1 by ring, Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four hu3]
      simp
    rw [hc4, hju]; ring
  have hprim : (psiMod4Char u).IsPrimitive := by
    have : NeZero (4 * u) := ⟨mul_ne_zero (by decide) (NeZero.ne u)⟩
    rw [DirichletCharacter.isPrimitive_def]
    set d := (psiMod4Char u).conductor
    have hdvd : d ∣ 4 * u := DirichletCharacter.conductor_dvd_level _
    have hd_split : d = Nat.gcd d 4 * Nat.gcd d u := by
      have hcop_g := (hcop4u.coprime_dvd_left (Nat.gcd_dvd_right d 4)).coprime_dvd_right (Nat.gcd_dvd_right d u)
      apply Nat.dvd_antisymm
      · have h1 : d ∣ Nat.gcd d 4 * u := by
          have h2 : d ∣ Nat.gcd (d * u) (4 * u) := Nat.dvd_gcd (dvd_mul_right d u) hdvd
          rwa [Nat.gcd_mul_right] at h2
        have h2 : d ∣ Nat.gcd (Nat.gcd d 4 * d) (Nat.gcd d 4 * u) := Nat.dvd_gcd (dvd_mul_left d _) h1
        rwa [Nat.gcd_mul_left] at h2
      · exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d 4) (Nat.gcd_dvd_left d u)
    have h4_eq : Nat.gcd d 4 = 4 := by
      by_contra hne4
      have hle2 : Nat.gcd d 4 ∣ 2 := by
        have hmem : Nat.gcd d 4 ∈ (4 : ℕ).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d 4, by decide⟩
        have h4d : (4 : ℕ).divisors = {1, 2, 4} := by decide
        rw [h4d] at hmem; simp at hmem
        rcases hmem with h | h | h
        · rw [h]; exact one_dvd 2
        · rw [h]
        · exact absurd h hne4
      obtain ⟨x, hx4, hxu⟩ := Nat.chineseRemainder hcop4u 3 1
      have hcop_x : Nat.Coprime x (4 * u) := by
        rw [Nat.coprime_mul_iff_right]
        exact ⟨by rw [Nat.Coprime, Nat.ModEq.gcd_eq hx4]; decide,
               by rw [Nat.Coprime, Nat.ModEq.gcd_eq hxu, Nat.gcd_one_left]⟩
      have hx_d : x ≡ 1 [MOD d] := by
        rw [hd_split]
        have hcop_g := (hcop4u.coprime_dvd_left (Nat.gcd_dvd_right d 4)).coprime_dvd_right (Nat.gcd_dvd_right d u)
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop_g]
        exact ⟨((hx4.of_dvd (by decide : 2 ∣ 4)).trans (by decide : 3 ≡ 1 [MOD 2])).of_dvd hle2,
               hxu.of_dvd (Nat.gcd_dvd_right d u)⟩
      rcases (psiMod4Char u).factorsThrough_conductor with ⟨hd', ψ, hψ⟩
      rcases (ZMod.isUnit_iff_coprime x (4 * u)).mpr hcop_x with ⟨ux, hux⟩
      have h1 : psiMod4Char u (x : ZMod (4 * u)) = 1 := by
        rw [hψ, ← hux, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd' ux]
        have hcast : ((ux : ZMod (4 * u)).cast : ZMod d) = 1 := by
          rw [← ZMod.castHom_apply (h := hd') (R := ZMod d), hux, map_natCast]
          simpa using (ZMod.natCast_eq_natCast_iff x 1 d).mpr hx_d
        rw [hcast, map_one]
      rw [psiMod4Char_natCast] at h1
      have hmod4 : x % 4 = 3 := hx4
      have hjac1 : jacobiSym (x : ℤ) u = 1 := by
        rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hxu), Nat.cast_one, jacobiSym.one_left]
      rw [hmod4, hjac1] at h1; norm_num at h1
    have hu_eq : Nat.gcd d u = u := by
      have hdu_dvd : Nat.gcd d u ∣ u := Nat.gcd_dvd_right d u
      by_contra hneu
      have hquot : u / Nat.gcd d u ≠ 1 := by
        intro h1; have hm := Nat.mul_div_cancel' hdu_dvd; rw [h1, mul_one] at hm; exact hneu hm
      obtain ⟨p, hp, hp_dvd_q⟩ := Nat.exists_prime_and_dvd hquot
      have hp_dvd_u : p ∣ u := hp_dvd_q.trans (Nat.div_dvd_of_dvd hdu_dvd)
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; rcases hp_dvd_u with ⟨k, rfl⟩; rcases hodd with ⟨t, ht⟩; omega
      have hp_ndvd : ¬ p ∣ Nat.gcd d u := by
        intro hpd; rcases hpd with ⟨k₁, hk₁⟩; rcases hp_dvd_q with ⟨k₂, hk₂⟩
        have hm := Nat.mul_div_cancel' hdu_dvd; rw [hk₂, hk₁] at hm
        exact hp.not_isUnit (hsqf p ⟨k₁ * k₂, by linarith⟩)
      set v := u / p
      have huv : u = p * v := (Nat.mul_div_cancel' hp_dvd_u).symm
      have hcop_pv : Nat.Coprime p v := hp.coprime_iff_not_dvd.mpr (fun hpv =>
        hp.not_isUnit (hsqf p (by rcases hpv with ⟨k, hk⟩; exact ⟨k, by rw [huv, hk]; ring⟩)))
      have hcop_p4v : Nat.Coprime p (4 * v) := by
        rw [Nat.coprime_mul_iff_right]
        exact ⟨hp.coprime_iff_not_dvd.mpr (by
          intro h
          have hle4 : p ≤ 4 := Nat.le_of_dvd (by decide) h
          have hge2 : 2 ≤ p := hp.two_le
          have hne3 : p ≠ 3 := by intro h3; subst h3; omega
          have hne4 : p ≠ 4 := by intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hp
          omega), hcop_pv⟩
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨w, hw⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
      set r₁ : ℕ := ((w.val : ℤ) % p).toNat
      obtain ⟨x, hxp, hx4v⟩ := Nat.chineseRemainder hcop_p4v r₁ 1
      have hjac_p : jacobiSym (x : ℤ) p = -1 := by
        have hmod : (x : ℤ) % (p : ℤ) = (w.val : ℤ) % (p : ℤ) := by
          have h1 : (r₁ : ℤ) ≡ (w.val : ℤ) [ZMOD (p : ℤ)] := by
            dsimp only [r₁]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))]
            exact Int.mod_modEq _ _
          exact (Int.natCast_modEq_iff.mpr hxp).trans h1
        rw [jacobiSym.mod_left' hmod, ← jacobiSym.legendreSym.to_jacobiSym]
        change quadraticChar (ZMod p) ((w.val : ℤ) : ZMod p) = -1
        simpa [ZMod.natCast_zmod_val] using hw
      have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd (NeZero.pos u) hp_dvd_u) hp.pos
      have : NeZero v := ⟨hv_pos.ne'⟩
      have hjac_v : jacobiSym (x : ℤ) v = 1 := by
        rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (hx4v.of_dvd (dvd_mul_left v 4))), Nat.cast_one, jacobiSym.one_left]
      have hjac_u : jacobiSym (x : ℤ) u = -1 := by
        rw [huv, jacobiSym.mul_right, hjac_p, hjac_v, mul_one]
      have hx_mod4 : x % 4 = 1 := hx4v.of_dvd (dvd_mul_right 4 v)
      have hcop_x : Nat.Coprime x (4 * u) := by
        rw [Nat.coprime_mul_iff_right]
        refine ⟨by rw [Nat.Coprime, Nat.ModEq.gcd_eq (hx4v.of_dvd (dvd_mul_right 4 v)), Nat.gcd_one_left], ?_⟩
        by_contra hnc
        have h0 : jacobiSym (x : ℤ) u = 0 := by
          rw [jacobiSym.eq_zero_iff]
          exact ⟨NeZero.ne u, fun hc => hnc (by simpa [Int.gcd_def, Int.natAbs_natCast] using hc)⟩
        omega
      have hd_dvd_4v : d ∣ 4 * v := by
        rw [hd_split, h4_eq]
        apply Nat.mul_dvd_mul_left 4
        exact (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm.dvd_of_dvd_mul_left (by rwa [← huv])
      have hx_d : x ≡ 1 [MOD d] := hx4v.of_dvd hd_dvd_4v
      rcases (psiMod4Char u).factorsThrough_conductor with ⟨hd', ψ, hψ⟩
      rcases (ZMod.isUnit_iff_coprime x (4 * u)).mpr hcop_x with ⟨ux, hux⟩
      have h1 : psiMod4Char u (x : ZMod (4 * u)) = 1 := by
        rw [hψ, ← hux, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd' ux]
        have hcast : ((ux : ZMod (4 * u)).cast : ZMod d) = 1 := by
          rw [← ZMod.castHom_apply (h := hd') (R := ZMod d), hux, map_natCast]
          simpa using (ZMod.natCast_eq_natCast_iff x 1 d).mpr hx_d
        rw [hcast, map_one]
      rw [psiMod4Char_natCast, hx_mod4, hjac_u] at h1; norm_num at h1
    rw [hd_split, h4_eq, hu_eq]
  exact ⟨hprim, heven, hgs⟩

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
