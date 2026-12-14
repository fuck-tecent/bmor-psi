import Mathlib
import Conjectures.Erdos.SmoothTriplesCofactorEulerProduct
import Conjectures.Erdos.SmoothTriplesBinomialJensenExtraction

open Filter Topology

namespace BinomialDefect

private lemma growth :
    Tendsto (fun r : ℝ => r / (20 * Real.log r)) atTop atTop := by
  have h : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    exact div_pos (Real.log_pos hr) (by linarith)
  have h' := h.inv_tendsto_nhdsGT_zero.atTop_div_const (by norm_num : (0:ℝ) < 20)
  apply h'.congr'
  filter_upwards with r
  simp only [Pi.inv_apply, inv_div]
  ring

private noncomputable def primes (t : ℝ) :=
  (Finset.Icc 2 ⌊Real.exp t⌋₊).filter Nat.Prime

-- The same bound is needed on both sides of v = 1.
private lemma euler (M C t v : ℝ) (ht : 1 ≤ t) (hv : |v-1| ≤ 1) (hc : 0 < C)
    (hm : ∀ x : ℝ, 2 ≤ x →
      |SmoothTriplesMertens.primeRecipSum x - (Real.log (Real.log x) + M)| ≤ C / Real.log x) :
    Real.log 2 * (∏ p ∈ primes t, (1 + (v-1) / (p:ℝ))) ≤
      Real.exp (|M| + C) * Real.exp ((v-1) * Real.log t) := by
  let S := ∑ p ∈ primes t, (1:ℝ) / p
  have hS : |S - Real.log t| ≤ |M| + C := by
    have hset : primes t = (Finset.range (⌊Real.exp t⌋₊ + 1)).filter Nat.Prime := by
      ext p
      simp only [primes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩
    have hh := hm (Real.exp t) ((by linarith : 2 ≤ t+1).trans (Real.add_one_le_exp _))
    rw [Real.log_exp] at hh
    unfold S
    rw [hset]
    apply abs_le.mpr
    have hx := abs_le.mp (hh.trans (div_le_self hc.le ht))
    unfold SmoothTriplesMertens.primeRecipSum at hx
    constructor <;> linarith [le_abs_self M, neg_le_abs M]
  have hp (p : ℕ) (h : p ∈ primes t) : 0 ≤ 1 + (v-1) / (p:ℝ) := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp h).2.two_le
    have h3 : -1 ≤ (v-1) / (p:ℝ) :=
      (le_div_iff₀ (by linarith : (0:ℝ) < p)).mpr (by linarith [(abs_le.mp hv).1])
    linarith
  calc
    _ ≤ ∏ p ∈ primes t, (1 + (v-1) / (p:ℝ)) :=
      mul_le_of_le_one_left (Finset.prod_nonneg hp) (by linarith [Real.log_two_lt_d9])
    _ ≤ Real.exp (∑ p ∈ primes t, (v-1) / (p:ℝ)) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ hp (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = Real.exp ((v-1) * S) := by simp only [S, Finset.mul_sum, mul_one_div]
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hh := mul_le_mul hv hS (abs_nonneg _) zero_le_one
      rw [← abs_mul, one_mul] at hh
      linarith only [(abs_le.mp hh).2]

private lemma eulerError (t v H : ℝ) (ht : 1 ≤ t) (hv : |v-1| ≤ 1) (hH : 0 < H) :
    H / t^10 ≤ H * Real.exp ((v-1) * Real.log t) := by
  have ht0 : 0 < t := by linarith
  calc
    _ ≤ H / t := div_le_div_of_nonneg_left hH.le ht0 (le_self_pow₀ ht (by norm_num))
    _ = H * Real.exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log ht0, div_eq_mul_inv]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hH.le
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hv).1 (Real.log_nonneg ht)]

private lemma expand {K : Type} [Field K] [CharZero K] (N n : ℕ) (hn : n ≤ N) (z : K) :
    ∑ j ∈ Finset.range (N+1), (n.choose j : K) * z^j = (1+z)^n := by
  rw [add_comm (1:K), add_pow]
  simp only [one_pow, mul_one]
  simp_rw [mul_comm (z^_)]
  exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) (by
    intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (show n < i by omega)])).symm

private noncomputable def coeff (N : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (B : ℕ → ℝ) (X : ℝ)
    (j : ℕ) := (∑ p ∈ P, ∑ q ∈ Finset.Icc 1 (N/p), ((w q).choose j:ℝ) * B (p*q)) / X

private lemma coeff_bound (N : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (B : ℕ → ℝ) (X : ℝ)
    (hw : ∀ q, w q ≤ q) (hb : ∀ n, |B n| ≤ 1) (hx : 0 < X) (u : ℝ) (hu : 0 ≤ u) :
    ∑ j ∈ Finset.range (N+1), |coeff N P w B X j| * u ^ j ≤
    (∑ p ∈ P, ∑ q ∈ Finset.Icc 1 (N/p), (1+u)^w q) / X := by
  simp only [coeff, abs_div, abs_of_pos hx, div_mul_eq_mul_div, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hx.le
  refine le_trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hu j)) ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  refine le_trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hu j)) ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [← expand N (w q) ((hw q).trans ((Finset.mem_Icc.mp hq).2.trans (Nat.div_le_self _ _)))]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu j)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) (hb _)

private lemma circle (N : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (B : ℕ → ℝ) (X : ℝ)
    (hw : ∀ q, w q ≤ q) (hb : ∀ n, |B n| ≤ 1) (hx : 0 < X) (z : ℂ) :
    ‖∑ j ∈ Finset.range (N+1), (coeff N P w B X j : ℂ) * z ^ j‖ ≤
    (∑ p ∈ P, ∑ q ∈ Finset.Icc 1 (N/p), ‖1+z‖^w q) / X := by
  simp only [coeff, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [norm_div, Complex.norm_of_nonneg hx.le, Finset.sum_comm]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hx.le
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  simp_rw [mul_right_comm _ (B (p*q) : ℂ), ← Finset.sum_mul]
  rw [expand N (w q) ((hw q).trans ((Finset.mem_Icc.mp hq).2.trans (Nat.div_le_self _ _))),
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (hb _)


end BinomialDefect

open BinomialDefect

theorem Conjectures.Erdos.SmoothTriplesBinomialToDefect : (by
  classical
  exact
    let s : ℝ := 1 - Real.log 2
    let B := fun (X : ℝ) (n : ℕ) =>
      let S := fun m : ℕ =>
        if 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → ((p ^ 2 : ℕ) : ℝ) ≤ X then (1 : ℝ) else 0
      (S (n - 1) - s) * (S (n + 1) - s)
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let P := fun X : ℝ => (Finset.Icc 2 (N X)).filter
      (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
    let R := fun X : ℝ => Real.log (Real.log X)
    let T := fun X : ℝ => R X / (20 * Real.log (R X))
    let W := fun X : ℝ => Real.log (T X)
    let ω := fun (X : ℝ) (q : ℕ) =>
      (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card
    let b := fun (X : ℝ) (j : ℕ) =>
      (∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X / p),
        ((Nat.choose (ω X q) j : ℕ) : ℝ) * B X (p * q)) / X
    let J := fun X : ℝ => (Finset.range (N X + 1)).filter
      (fun j : ℕ => 17 * W X / 2500 < (j : ℝ) ∧ (j : ℝ) < 17 * W X / 1250)
    let M := fun X : ℝ => ⌈W X / 32⌉₊
    let wt := fun (X : ℝ) (k j : ℕ) =>
      if j ≤ k then ((Nat.choose (M X) (k - j) : ℕ) : ℝ) / 2 ^ (M X) else 0
    let K := fun X : ℝ => ∑ k ∈ Finset.range (N X + M X + 1),
      (∑ j ∈ J X, wt X k j * (b X j / 100 ^ j)) ^ 2
    let D := fun X : ℝ =>
      (∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X / p), B X (p*q)) / X
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      K X ≤ C * Real.exp (473 * W X / 25000)) →
      Filter.Tendsto D Filter.atTop (nhds 0)) := by
  classical
  intro s B N P R T W ω b J M wt K D h
  obtain ⟨C, hC, hK⟩ := h
  obtain ⟨m, c, hc, hm⟩ := SmoothTriplesMertens.mertens_reciprocal_sum
  obtain ⟨H, hH, hG⟩ := Conjectures.Erdos.SmoothTriplesCofactorEulerProduct
  let A := Real.exp (|m| + c) + H + C + 1
  have ha : 0 < A := by unfold A; positivity
  have hR : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hT : Tendsto T atTop atTop := growth.comp hR
  have hW : Tendsto W atTop atTop := Real.tendsto_log_atTop.comp hT
  have hlim : Tendsto (fun X => 20 * A * Real.exp (-W X / 500000)) atTop (𝓝 0) := by
    have hh : Tendsto (fun X => -W X / 500000) atTop atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp (hW.atTop_div_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp hh).const_mul (20*A)
  apply (tendsto_zero_iff_abs_tendsto_zero D).mpr
  refine squeeze_zero' (Eventually.of_forall fun x => abs_nonneg _) ?_ hlim
  filter_upwards [hK, hG, hT.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0:ℝ)]
    with X hk hg ht hx
  have hw : ∀ q, ω X q ≤ q := by
    intro q
    have hi : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_of_mem_primeFactors hp⟩
    exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card hi).trans (by simp))
  have hb (n : ℕ) : |B X n| ≤ 1 := by
    unfold B s
    dsimp only
    rw [abs_mul]
    refine (mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul (1:ℝ)) <;> split <;> rw [abs_le] <;>
      constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  have hgen (v : ℝ) (hv : |v-1| ≤ 1) :
      (∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X/p), v ^ ω X q) / X ≤
        A * Real.exp ((v-1) * W X) := by
    have hv' : ‖(v:ℂ) - 1‖ ≤ 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hdiff : |(∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X/p), v ^ ω X q) / X -
        Real.log 2 * ∏ p ∈ primes (T X), (1 + (v-1) / (p:ℝ))| ≤ H / T X^10 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      exact hg v hv'
    have h1 := (abs_le.mp hdiff).2.trans (eulerError _ _ H ht hv hH)
    have h2 := euler m c (T X) v ht hv hc hm
    change _ ≤ A * Real.exp ((v-1) * Real.log (T X))
    unfold A
    linarith only [h1, h2, mul_pos hC (Real.exp_pos ((v-1) * Real.log (T X))),
      Real.exp_pos ((v-1) * Real.log (T X))]
  have hD : D X = b X 0 := by simp [D, b]
  change |D X| ≤ _
  rw [hD]
  apply Conjectures.Erdos.SmoothTriplesBinomialJensenExtraction (N X) (b X) (W X) A
    (Real.log_nonneg ht) ha
  · intro u hu
    have hu' : 0 ≤ u ∧ u ≤ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> norm_num
    refine (coeff_bound (N X) (P X) (ω X) (B X) X hw hb hx u hu'.1).trans ?_
    simpa only [add_sub_cancel_left] using hgen (1+u) (by
      rw [add_sub_cancel_left, abs_of_nonneg hu'.1]; exact hu'.2)
  · intro t
    let z := Complex.exp ((t:ℂ) * Complex.I) / 100
    have hzz : |‖1 + z‖ - 1| ≤ 1 := by
      have hh := abs_norm_sub_norm_le (1+z) (1:ℂ)
      rw [norm_one, add_sub_cancel_left] at hh
      apply hh.trans
      unfold z
      rw [norm_div, Complex.norm_exp_ofReal_mul_I]
      norm_num
    refine (circle (N X) (P X) (ω X) (B X) X hw hb hx z).trans ?_
    rw [mul_comm (W X)]
    exact hgen _ hzz
  · have hh : C ≤ A^2 := by
      have h0 : C+1 ≤ A := by unfold A; linarith [Real.exp_pos (|m| + c)]
      nlinarith [sq_nonneg (A-1)]
    refine le_trans ?_ (hk.trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le))
    apply le_of_eq
    refine Finset.sum_congr rfl fun k _ => congrArg (fun r : ℝ => r^2) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if j ≤ k then b X j * ((1:ℝ)/100)^j * ((M X).choose (k-j):ℝ) / 2^M X else 0)
      = wt X k j * (b X j / 100^j)
    unfold wt
    split
    · rw [div_pow, one_pow]
      field_simp
    · rw [zero_mul]
