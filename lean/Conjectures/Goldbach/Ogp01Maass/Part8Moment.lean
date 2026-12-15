import Conjectures.Goldbach.Ogp01Maass.Part1Core
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

open Finset Filter
noncomputable section
namespace MaassReduction

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

private lemma fourth_term (H : LocalBounds a) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ‖a (p^(j+2))‖^4 / (p:ℝ)^(j+2) ≤
      ((j:ℝ)+3)^4 * ((2:ℝ)^(-(9/16:ℝ)))^j / (p:ℝ)^(9/8:ℝ) := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₁ : (1:ℝ) ≤ p := by linarith
  have hp₀ : (0:ℝ) < p := by linarith
  have hb := H.bound (p^(j+2)) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
  rw [Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_pow] at hb
  push_cast at hb
  rw [show (j:ℝ)+2+1 = j+3 by ring, ← Real.rpow_natCast_mul hp₀.le,
    mul_comm ((↑(j+2:ℕ)):ℝ), Real.rpow_mul_natCast hp₀.le] at hb
  have hs : ((p:ℝ)^(7/64:ℝ))^4 / p ≤ (p:ℝ)^(-(9/16:ℝ)) := by
    rw [← Real.rpow_mul_natCast hp₀.le, ← Real.rpow_sub_one hp₀.ne']
    exact Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
  have ht := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 2) hp₂
    (by norm_num : -(9/16:ℝ) ≤ 0)
  calc
    _ ≤ (((j:ℝ)+3) * ((p:ℝ)^(7/64:ℝ))^(j+2))^4 / (p:ℝ)^(j+2) := by gcongr
    _ = ((j:ℝ)+3)^4 * (((p:ℝ)^(7/64:ℝ))^4 / p)^(j+2) := by
      rw [mul_pow, div_pow, ← pow_mul, mul_comm (j+2) 4, pow_mul, mul_div_assoc]
    _ ≤ ((j:ℝ)+3)^4 * ((p:ℝ)^(-(9/16:ℝ)))^(j+2) := by gcongr
    _ = ((j:ℝ)+3)^4 * ((p:ℝ)^(-(9/16:ℝ)))^j / (p:ℝ)^(9/8:ℝ) := by
      rw [pow_add _ j 2, ← mul_assoc, ← Real.rpow_mul_natCast hp₀.le _ 2,
        show -(9/16:ℝ) * (↑(2:ℕ):ℝ) = -(9/8:ℝ) by norm_num,
        Real.rpow_neg hp₀.le (9/8:ℝ), ← div_eq_mul_inv]
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
private lemma fourth_majorant (H : LocalBounds a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℕ, p.Prime →
      Summable (fun j : ℕ => ‖(‖a (p^j)‖^4 / ((p^j:ℕ):ℝ))‖) ∧
      (∑' j : ℕ, ‖a (p^j)‖^4 / ((p^j:ℕ):ℝ)) ≤
        Real.exp (‖a p‖^4 / (p:ℝ) + K * (1 / (p:ℝ)^(9/8:ℝ))) := by
  let r := (2:ℝ)^(-(9/16:ℝ))
  let b (j : ℕ) := ((j:ℝ)+3)^4 * r^j
  have hr : 0 < r := by unfold r; positivity
  have hr' : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hb : Summable b := by
    have hs := ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^4 * r^n) 3).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 4 hr')).div_const (r^3)
    refine hs.congr fun j => ?_
    unfold b
    rw [Nat.cast_add, Nat.cast_ofNat, pow_add]
    field_simp
  refine ⟨∑' j, b j, tsum_nonneg (fun j => by unfold b; positivity), ?_⟩
  intro p hp
  let t (j : ℕ) := ‖a (p^j)‖^4 / (p:ℝ)^j
  have hn (j : ℕ) : 0 ≤ t j := by unfold t; positivity
  have hd := hb.div_const ((p:ℝ)^(9/8:ℝ))
  have hs : Summable (fun j : ℕ => t (j+2)) :=
    Summable.of_nonneg_of_le (fun j => hn (j+2)) (fourth_term H hp) hd
  have ht : Summable t := (summable_nat_add_iff (f := t) 2).mp hs
  simp only [Nat.cast_pow]
  constructor
  · exact ht.norm
  · change ∑' j, t j ≤ _
    rw [← ht.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one,
      show t 0 = 1 by simp [t,H.one], show t 1 = ‖a p‖^4 / (p:ℝ) by simp [t]]
    have htail := hs.tsum_le_tsum (fourth_term H hp) hd
    change (∑' j, t (j+2)) ≤ ∑' j, b j / (p:ℝ)^(9/8:ℝ) at htail
    rw [tsum_div_const] at htail
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [← mul_div_assoc, mul_one]
    linarith only [htail]

-- The adjoint Rankin-Selberg estimate at the primes.
def PrimeInput : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
  Form χ f a →
    ∃ A : ℝ, ∀ᶠ X : ℝ in atTop,
      ∑ p ∈ (⌊X⌋₊+1).primesBelow, ‖a p‖^4 / (p:ℝ) ≤ A * Real.log (Real.log X)

open scoped Topology
open AnalyticNumberTheory.PrimeDistribution

-- Dickson polynomials record the powers of the two reciprocal eigenvalues
-- in the adjoint representation. No temperedness is needed here.
def adjointTrace (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) (p k : ℕ) : ℂ :=
  1 + (Polynomial.dickson 1 (1 : ℂ) k).eval (a p ^ 2 / χ p - 2)

private lemma fourth_char {p : ℕ} (hp : Nat.Prime p) (hn : ¬p ∣ N) (χ : DirichletCharacter ℂ N) :
    ‖χ p‖ = 1 := by
  have hu := (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hn)
  exact χ.unit_norm_eq_one hu.unit

lemma adjointTrace_eq {p : ℕ} (hp : p.Prime) (hn : ¬p ∣ N)
    {u v : ℂ} (hs : u + v = a p) (hm : u * v = χ p) (k : ℕ) :
    adjointTrace χ a p k = 1 + ((u / v)^k + (v / u)^k) := by
  have hne : u * v ≠ 0 := by
    rw [hm, ← norm_ne_zero_iff, fourth_char hp hn χ]
    norm_num
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hne
  have he : (u + v)^2 / (u * v) - 2 = u / v + v / u := by field_simp; ring
  rw [adjointTrace, ← hs, ← hm, he, Polynomial.dickson_one_one_eval_add_inv _ _
    (show (u / v) * (v / u) = 1 by field_simp)]

private lemma fourth_local (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ)
    {p : ℕ} (hp : p.Prime) (hn : ¬p ∣ N) :
    ‖a p‖^4 ≤ 2 + 2 * ‖adjointTrace χ a p 1‖^2 := by
  have h : ‖a p‖^2 ≤ 1 + ‖adjointTrace χ a p 1‖ := by
    have he : 1 + adjointTrace χ a p 1 = a p ^ 2 / χ p := by
      rw [adjointTrace, Polynomial.dickson_one, Polynomial.eval_X]
      ring
    have ht := norm_add_le (1 : ℂ) (adjointTrace χ a p 1)
    rwa [he, norm_div, norm_pow, fourth_char hp hn χ, div_one, norm_one] at ht
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (1 - ‖adjointTrace χ a p 1‖)]

-- Index (p,j) denotes the power p^(j+1). Omit all primes dividing N.
def adjointLogTerm (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) (s : ℝ)
    (i : ℕ × ℕ) : ℝ :=
  if i.1.Prime ∧ ¬i.1 ∣ N then
    ‖adjointTrace χ a i.1 (i.2 + 1)‖^2 /
      (((i.2:ℝ) + 1) * ((i.1:ℝ)^s)^(i.2 + 1))
  else 0

-- The incomplete self-product need only be meromorphic at one.
def AdjointProduct (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, MeromorphicAt L 1 ∧
    ∀ᶠ s : ℝ in 𝓝[>] 1, HasSum (adjointLogTerm χ a s) (Real.log ‖L s‖)

private def fourthSigma (X : ℝ) := 1 + (Real.log X)⁻¹

private lemma fourthSigma_limit : Tendsto fourthSigma atTop (𝓝[>] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · unfold fourthSigma
    simpa only [Pi.inv_apply, add_zero] using
      (Real.tendsto_log_atTop.inv_tendsto_atTop.const_add 1)
  · filter_upwards [eventually_gt_atTop 1] with X hx
    change 1 < 1 + (Real.log X)⁻¹
    exact lt_add_of_pos_right 1 (inv_pos.mpr (Real.log_pos hx))

private lemma fourth_pole_bound {L : ℂ → ℂ} (h : MeromorphicAt L 1) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, Real.log ‖L (fourthSigma X)‖ ≤
      C * Real.log (Real.log X) := by
  obtain ⟨m, hm⟩ := h
  let g := fun z : ℂ => (z - 1)^m • L z
  let B := ‖g 1‖ + 1
  have hb : 0 < B := by unfold B; positivity
  have ht : Tendsto (fun X => (fourthSigma X : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp
      (fourthSigma_limit.mono_right nhdsWithin_le_nhds)
  have hg : Tendsto (fun X => ‖g (fourthSigma X)‖) atTop (𝓝 ‖g 1‖) :=
    (hm.continuousAt.tendsto.comp ht).norm
  refine ⟨(m:ℝ) + |Real.log B|, ?_⟩
  filter_upwards [eventually_gt_atTop 1, hg.eventually_lt_const (show ‖g 1‖ < B by
    unfold B; linarith), (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with X hx hX hy
  change 1 ≤ Real.log (Real.log X) at hy
  have hl := Real.log_pos hx
  by_cases hz : ‖L (fourthSigma X)‖ = 0
  · rw [hz, Real.log_zero]
    exact mul_nonneg (by positivity) (zero_le_one.trans hy)
  have he : ‖(fourthSigma X : ℂ) - 1‖ = (Real.log X)⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, fourthSigma, add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]
  rw [show ‖g (fourthSigma X)‖ = ((Real.log X)⁻¹)^m * ‖L (fourthSigma X)‖ by
    unfold g; rw [norm_smul, norm_pow, he]] at hX
  have hlog := Real.log_le_log (mul_pos (by positivity) (lt_of_le_of_ne
    (norm_nonneg _) (Ne.symm hz))) hX.le
  rw [Real.log_mul (by positivity) hz, Real.log_pow, Real.log_inv] at hlog
  rw [add_mul]
  linarith only [hlog, le_abs_self (Real.log B), le_mul_of_one_le_right
    (abs_nonneg (Real.log B)) hy]

open scoped ComplexConjugate

-- Only the sum over all ordered pairs has to be nonnegative.
-- Indices may repeat a constituent, and any pair may have a pole at one.
def rankinPairTerm {r : ℕ} (N : ℕ) (t : Fin r → ℕ → ℕ → ℂ)
    (s : ℝ) (ij : Fin r × Fin r) (i : ℕ × ℕ) : ℝ :=
  if i.1.Prime ∧ ¬i.1 ∣ N then
    (t ij.1 i.1 (i.2 + 1) * conj (t ij.2 i.1 (i.2 + 1))).re /
      (((i.2:ℝ) + 1) * ((i.1:ℝ)^s)^(i.2 + 1))
  else 0

lemma adjointProduct_of_constituents {r : ℕ} (t : Fin r → ℕ → ℕ → ℂ)
    (ht : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ k : ℕ, 0 < k →
      adjointTrace χ a p k = ∑ i, t i p k)
    (L : Fin r × Fin r → ℂ → ℂ) (hm : ∀ ij, MeromorphicAt (L ij) 1)
    (hs : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ ij, L ij s ≠ 0 ∧
      HasSum (rankinPairTerm N t s ij) (Real.log ‖L ij s‖)) :
    AdjointProduct χ a := by
  refine ⟨fun z => ∏ ij, L ij z, MeromorphicAt.fun_prod (fun ij _ => hm ij), ?_⟩
  filter_upwards [hs] with s h
  rw [norm_prod, Real.log_prod (fun ij _ => norm_ne_zero_iff.mpr (h ij).1)]
  refine (hasSum_sum (s := univ) (f := rankinPairTerm N t s)
    (a := fun ij => Real.log ‖L ij s‖) (fun ij _ => (h ij).2)).congr_fun ?_
  intro i
  simp only [adjointLogTerm, rankinPairTerm, sum_ite_irrel, sum_const_zero]
  split
  · rename_i hi
    rw [ht _ hi.1 hi.2 _ (Nat.succ_pos _), ← sum_div, ← Complex.re_sum,
      Fintype.sum_prod_type, ← sum_mul_sum univ univ (fun x => t x i.1 (i.2 + 1))
        (fun y => conj (t y i.1 (i.2 + 1))), ← map_sum, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rfl

private lemma fourth_shift {X p b : ℝ} (hx : 1 < X) (hp : 0 < p)
    (hle : p ≤ X) (hb : 0 ≤ b) :
    b / p ≤ Real.exp 1 * (b / p ^ fourthSigma X) := by
  have hl := Real.log_pos hx
  have he : p ^ (Real.log X)⁻¹ ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hp, Real.exp_le_exp, ← div_eq_mul_inv, div_le_iff₀ hl, one_mul]
    exact Real.log_le_log hp hle
  rw [fourthSigma, Real.rpow_add hp, Real.rpow_one, ← mul_div_assoc,
    div_le_div_iff₀ hp (by positivity)]
  calc
    _ = (p ^ (Real.log X)⁻¹ * b) * p := by ring
    _ ≤ _ := by gcongr

private lemma fourth_good (h : AdjointProduct χ a) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
      ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p => ¬p ∣ N),
        ‖adjointTrace χ a p 1‖^2 / (p:ℝ) ≤ C * Real.log (Real.log X) := by
  obtain ⟨L, hm, hs⟩ := h
  obtain ⟨C,hC⟩ := fourth_pole_bound hm
  refine ⟨Real.exp 1 * C, ?_⟩
  filter_upwards [hC, fourthSigma_limit.eventually hs, eventually_gt_atTop 1] with X hX hS hx
  let P := (Nat.primesLE ⌊X⌋₊).filter (fun p => ¬p ∣ N)
  have h0 (i : ℕ × ℕ) : 0 ≤ adjointLogTerm χ a (fourthSigma X) i := by
    unfold adjointLogTerm
    split <;> positivity
  have hsum := (hS.summable.sum_le_tsum (P ×ˢ {0}) (fun i _ => h0 i)).trans_eq hS.tsum_eq
  rw [sum_product] at hsum
  simp only [sum_singleton] at hsum
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum.trans hX) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hmem,hd⟩ := mem_filter.mp hp
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hmem
  simp only [adjointLogTerm, ite_eq_left (And.intro hp hd), Nat.cast_zero, zero_add,
    one_mul, pow_one]
  exact fourth_shift hx (Nat.cast_pos.mpr hp.pos)
    ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))) (sq_nonneg _)

private lemma fourth_reciprocal :
    ∀ᶠ X : ℝ in atTop, ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p:ℝ)⁻¹ ≤
      2 * Real.log (Real.log X) := by
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (meisselMertensConstant + 2 * mertensOneBound)] with X hx hl hll
  change meisselMertensConstant + 2 * mertensOneBound ≤ Real.log (Real.log X) at hll
  have hu := (abs_le.mp (abs_mertens_two_sub_le hx)).2.trans
    (div_le_self (mul_nonneg (by norm_num) mertensOneBound_pos.le) hl)
  linarith only [hu,hll]

-- A change of level or a twist only needs comparison of norms off the
-- exceptional primes. The values of the U eigenvalues there are unrestricted.
lemma fourth_prime_log_transfer {b : ℕ → ℂ} (hN : 0 < N)
    (hmatch : ∀ p : ℕ, p.Prime → ¬p ∣ N → ‖a p‖ ≤ ‖b p‖)
    (hb : ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
      ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p => ¬p ∣ N), ‖b p‖^4 / (p:ℝ) ≤
        C * Real.log (Real.log X)) :
    ∃ A : ℝ, ∀ᶠ X : ℝ in atTop,
      ∑ p ∈ (⌊X⌋₊+1).primesBelow, ‖a p‖^4 / (p:ℝ) ≤ A * Real.log (Real.log X) := by
  obtain ⟨C,hC⟩ := hb
  let w (p : ℕ) := ‖a p‖^4 / (p:ℝ)
  let B := ∑ p ∈ N.primeFactors, w p
  refine ⟨1 + C, ?_⟩
  filter_upwards [hC, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop B]
    with X hgood hB
  change B ≤ Real.log (Real.log X) at hB
  let P := Nat.primesLE ⌊X⌋₊
  have hbad : ∑ p ∈ P.filter (fun p => p ∣ N), w p ≤ B := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by unfold w; positivity)
    intro p hp
    obtain ⟨hmem,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hmem,hd,hN.ne'⟩
  change ∑ p ∈ P, w p ≤ _
  rw [← sum_filter_add_sum_filter_not P (fun p => p ∣ N) w, add_mul, one_mul]
  refine add_le_add (hbad.trans hB) (le_trans ?_ hgood)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hmem,hd⟩ := mem_filter.mp hp
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (hmatch p (Nat.prime_of_mem_primesLE hmem) hd) 4) (Nat.cast_nonneg _)

lemma fourth_prime_log_of_bound (hN : 0 < N) {K : ℝ}
    (hk : ∀ p : ℕ, p.Prime → ¬p ∣ N → ‖a p‖ ≤ K) :
    ∃ A : ℝ, ∀ᶠ X : ℝ in atTop,
      ∑ p ∈ (⌊X⌋₊+1).primesBelow, ‖a p‖^4 / (p:ℝ) ≤ A * Real.log (Real.log X) := by
  apply fourth_prime_log_transfer (b := fun _ => (K:ℂ)) hN
    (fun p hp hd => (hk p hp hd).trans (by simp [le_abs_self]))
  refine ⟨‖(K:ℂ)‖^4 * 2, ?_⟩
  filter_upwards [fourth_reciprocal] with X hX
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hX (by positivity))
  rw [Finset.mul_sum]
  simp only [div_eq_mul_inv]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

lemma fourth_prime_log_of_product (hN : 0 < N) (h : AdjointProduct χ a) :
    ∃ A : ℝ, ∀ᶠ X : ℝ in atTop,
      ∑ p ∈ (⌊X⌋₊+1).primesBelow, ‖a p‖^4 / (p:ℝ) ≤ A * Real.log (Real.log X) := by
  apply fourth_prime_log_transfer (b := a) hN (fun _ _ _ => le_rfl)
  obtain ⟨C,hC⟩ := fourth_good h
  refine ⟨4 + 2*C, ?_⟩
  filter_upwards [hC, fourth_reciprocal] with X hgood hrec
  let G := (Nat.primesLE ⌊X⌋₊).filter (fun p => ¬p ∣ N)
  have hG : ∑ p ∈ G, (p:ℝ)⁻¹ ≤ 2 * Real.log (Real.log X) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans hrec
  calc
    _ ≤ 2 * (∑ p ∈ G, (p:ℝ)⁻¹) + 2 * (∑ p ∈ G, ‖adjointTrace χ a p 1‖^2 / (p:ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hmem,hd⟩ := mem_filter.mp hp
      rw [← div_eq_mul_inv, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (fourth_local χ a (Nat.prime_of_mem_primesLE hmem) hd)
        (Nat.cast_nonneg _)
    _ ≤ 2 * (2 * Real.log (Real.log X)) + 2 * (C * Real.log (Real.log X)) := add_le_add (mul_le_mul_of_nonneg_left hG (by norm_num))
        (mul_le_mul_of_nonneg_left hgood (by norm_num))
    _ = _ := by ring

theorem fourth_prime_log_of_adjoint (lift :
    ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
      Form χ f a → AdjointProduct χ a) : PrimeInput := by
  intro N χ f a H
  exact fourth_prime_log_of_product H.level (lift H)

private lemma fourth_absorb (A E : ℝ) :
    ∀ᶠ X : ℝ in atTop, Real.exp (A * Real.log (Real.log X) + E) ≤ ceilingZ X := by
  have hy := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1, hy.eventually_ge_atTop 1,
    hy.eventually ((Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop (A+|E|))]
    with X hx hu hv
  let y := Real.log (Real.log X)
  change 1 ≤ y at hu
  change A + |E| ≤ Real.exp y / y^3 at hv
  have hy₀ := zero_lt_one.trans_le hu
  change Real.exp (A*y+E) ≤ Real.exp (Real.log X / y^2)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (A+|E|)*y := by
      rw [add_mul]
      exact add_le_add_right ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hu)) _
    _ ≤ Real.exp y / y^3 * y := mul_le_mul_of_nonneg_right hv hy₀.le
    _ = Real.log X / y^2 := by
      rw [show Real.exp y = Real.log X from Real.exp_log (Real.log_pos hx)]
      field_simp

set_option maxHeartbeats 800000 in
lemma fourth_euler (hb : LocalBounds a) :
    ∃ E : ℝ, ∀ M : ℕ, ∑ n ∈ Icc 1 M, ‖a n‖^4 / (n:ℝ) ≤
      Real.exp ((∑ p ∈ (M+1).primesBelow, ‖a p‖^4 / (p:ℝ)) + E) := by
  classical
  obtain ⟨K,hK,hp⟩ := fourth_majorant hb
  let t (n : ℕ) := ‖a n‖^4 / (n:ℝ)
  have hn (n : ℕ) : 0 ≤ t n := by unfold t; positivity
  have h1 : t 1 = 1 := by simp [t,hb.one]
  have hmul {m n : ℕ} (h : m.Coprime n) : t (m*n) = t m * t n := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [t]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [t]
    simp [t,hb.mult _ _ hm hn h,div_mul_div_comm,mul_pow]
  let u (n : ℕ) := 1 / (n:ℝ)^(9/8:ℝ)
  have hu : Summable u := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨K * ∑' n, u n, fun M => ?_⟩
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := t) h1 (fun {_ _} h => hmul h) (fun {p} h => (hp p h).1) (M+1)).2
  have hsm (n : ℕ) (h : n ∈ Icc 1 M) : n ∈ (M+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Icc.mp h).1 (Nat.lt_succ_of_le (mem_Icc.mp h).2)
  calc
    _ = ∑ n ∈ (Icc 1 M).subtype (· ∈ (M+1).smoothNumbers), t n :=
      (sum_subtype_of_mem t hsm).symm
    _ ≤ ∑' n : (M+1).smoothNumbers, t n :=
      hs.summable.sum_le_tsum _ (fun n _ => hn n)
    _ = ∏ p ∈ (M+1).primesBelow, ∑' j : ℕ, t (p^j) := hs.tsum_eq
    _ ≤ ∏ p ∈ (M+1).primesBelow, Real.exp (t p + K * u p) :=
      prod_le_prod₀ (fun _ _ => tsum_nonneg fun _ => hn _)
        (fun p h => (hp p (Nat.prime_of_mem_primesBelow h)).2)
    _ ≤ _ := by
      rw [← Real.exp_sum, sum_add_distrib, ← Finset.mul_sum]
      apply Real.exp_le_exp.mpr
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (hu.sum_le_tsum _ (fun i _ => by unfold u; positivity)) hK) _

theorem fourth_moment (primes : PrimeInput) (H : Form χ f a) (hb : LocalBounds a) :
    ∀ᶠ X : ℝ in atTop, ∑ n ∈ Icc 1 ⌊X⌋₊, ‖a n‖^4 ≤ X * ceilingZ X := by
  obtain ⟨A,ha⟩ := primes H
  obtain ⟨E,he⟩ := fourth_euler hb
  filter_upwards [ha, fourth_absorb A E, eventually_gt_atTop 1] with X hp hg hx
  have hx₀ := zero_lt_one.trans hx
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, X * (‖a n‖^4 / (n:ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      have h₁ : (n:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx₀.le)
      rw [← mul_div_assoc, le_div_iff₀ h₀, mul_comm X]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ X * ceilingZ X := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((he _).trans (le_trans ?_ hg)) hx₀.le
      exact Real.exp_le_exp.mpr (add_le_add_left hp _)

end MaassReduction
end

