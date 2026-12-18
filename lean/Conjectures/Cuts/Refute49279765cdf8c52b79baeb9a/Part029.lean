import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part028

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open scoped BigOperators

theorem norm_cubeProduct_le {A : Type*} [Add A] (d : ℕ)
    (f : A → ℂ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B)
    (x : A) (h : Fin d → A) :
    ‖cubeProduct d f x h‖ ≤ B ^ (2 ^ d : ℕ) := by
  induction d generalizing x with
  | zero => simpa [cubeProduct] using hf x
  | succ d ih =>
    rw [cubeProduct, norm_mul, Complex.norm_conj, pow_succ (2 : ℕ), pow_mul, pow_two]
    exact mul_le_mul (ih _ _) (ih _ _) (norm_nonneg _) (pow_nonneg hB _)

theorem intervalCubeSum_le_support (d X : ℕ) (w : ℤ → ℝ) (S : Finset (Fin X))
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ n, ‖intervalWeight X w n‖ ≤ B)
    (hs : ∀ i ∉ S, intervalWeight X w (intervalEndpoint i) = 0) :
    intervalCubeSum d X w ≤ (S.card : ℝ) * (X : ℝ) ^ d * B ^ (2 ^ d : ℕ) := by
  classical
  let P (i : Fin X) (h : Fin d → Fin X) :=
    cubeProduct d (intervalWeight X w) (intervalEndpoint i)
      (fun j => intervalEndpoint (h j) - intervalEndpoint i)
  unfold intervalCubeSum
  change (∑ a : Fin X × (Fin d → Fin X), (P a.1 a.2).re) ≤ _
  rw [Fintype.sum_prod_type' (fun i h => (P i h).re)]
  have hz (i : Fin X) (hi : i ∉ S) (h : Fin d → Fin X) : P i h = 0 := by
    apply cubeProduct_eq_zero_of_vertex _ _ _ _ (fun _ => false)
    simpa [cubeVertex] using hs i hi
  rw [← Finset.sum_subset (s₂ := Finset.univ) (Finset.subset_univ S) (by
    intro i _ hi
    simp only [hz i hi, Complex.zero_re, Finset.sum_const_zero])]
  calc
    _ ≤ ∑ i ∈ S, ∑ _ : Fin d → Fin X, B ^ (2 ^ d : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro h _
      exact (Complex.re_le_norm _).trans (norm_cubeProduct_le d _ hB hw _ _)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem pow_le_intervalCubes_card (d X M : ℕ) (hMX : (d + 1) * M ≤ X) :
    M ^ (d + 1) ≤ (intervalCubes d X).card := by
  classical
  have hM : M ≤ (d + 1) * M := by
    simpa using Nat.mul_le_mul_right M (show 1 ≤ d + 1 by omega)
  let start (a : Fin M × (Fin d → Fin M)) : Fin X :=
    ⟨a.1.val, a.1.isLt.trans_le (hM.trans hMX)⟩
  let single (a : Fin M × (Fin d → Fin M)) (i : Fin d) : Fin X :=
    ⟨a.1.val + (a.2 i).val, by
      have hi := i.isLt
      have hs := Nat.mul_le_mul_right M (show 2 ≤ d + 1 by omega)
      have ha := a.1.isLt
      have hb := (a.2 i).isLt
      omega⟩
  let lift (a : Fin M × (Fin d → Fin M)) := (start a, single a)
  have hlift : Function.Injective lift := by
    intro a b hab
    have ha := congrArg (fun v : Fin X × (Fin d → Fin X) => v.1.val) hab
    change a.1.val = b.1.val at ha
    refine Prod.ext (Fin.ext ha) ?_
    funext i
    apply Fin.ext
    have h := congrArg (fun v : Fin X × (Fin d → Fin X) => (v.2 i).val) hab
    change a.1.val + (a.2 i).val = b.1.val + (b.2 i).val at h
    omega
  have hmem (a : Fin M × (Fin d → Fin M)) : lift a ∈ intervalCubes d X := by
    rw [intervalCubes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro v
    have hstart : intervalEndpoint (start a) = (a.1.val : ℤ) + 1 := rfl
    have hstep (i : Fin d) :
        intervalEndpoint (single a i) - intervalEndpoint (start a) = ((a.2 i).val : ℤ) := by
      change ((a.1.val + (a.2 i).val : ℕ) : ℤ) + 1 - ((a.1.val : ℤ) + 1) = _
      push_cast
      ring
    simp only [lift, cubeVertex, hstep]
    rw [hstart]
    have hnonneg : 0 ≤ ∑ i : Fin d, if v i then ((a.2 i).val : ℤ) else 0 := by
      apply Finset.sum_nonneg
      intro i _
      split <;> positivity
    have hsum : (∑ i : Fin d, if v i then ((a.2 i).val : ℤ) else 0) ≤ (d : ℤ) * M := by
      calc
        _ ≤ ∑ _ : Fin d, (M : ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          split
          · exact_mod_cast (a.2 i).isLt.le
          · positivity
        _ = _ := by simp
    have hb : (a.1.val : ℤ) + 1 ≤ (M : ℤ) := by
      exact_mod_cast (Nat.succ_le_of_lt a.1.isLt)
    have hMX' : ((d : ℤ) + 1) * M ≤ (X : ℤ) := by exact_mod_cast hMX
    refine ⟨by omega, ?_⟩
    calc
      _ ≤ (M : ℤ) + (d : ℤ) * M := add_le_add hb hsum
      _ = ((d : ℤ) + 1) * M := by ring
      _ ≤ _ := hMX'
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin M × (Fin d → Fin M))))
    lift (fun a _ => hmem a) hlift.injOn
  simpa [pow_succ, Nat.mul_comm] using hcard

theorem intervalCubeSum_one_ge {d X : ℕ} (hX : 2 * (d + 1) ≤ X) :
    (X : ℝ) ^ (d + 1) ≤ (2 * ((d : ℝ) + 1)) ^ (d + 1) *
      intervalCubeSum d X (fun _ => 1) := by
  let M := X / (d + 1)
  have hMX : (d + 1) * M ≤ X := Nat.mul_div_le X (d + 1)
  have hM₁ : 1 ≤ M := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by omega)
  have hrem : X % (d + 1) ≤ (d + 1) * M :=
    (Nat.mod_lt X (Nat.succ_pos d)).le.trans (by
      simpa using Nat.mul_le_mul_left (d + 1) hM₁)
  have hdiv := Nat.div_add_mod X (d + 1)
  change (d + 1) * M + X % (d + 1) = X at hdiv
  have hbound : (X : ℝ) ≤ (2 * ((d : ℝ) + 1)) * M := by
    have h := calc
      X = (d + 1) * M + X % (d + 1) := hdiv.symm
      _ ≤ (d + 1) * M + (d + 1) * M := Nat.add_le_add_left hrem _
      _ = 2 * (d + 1) * M := by ring
    exact_mod_cast h
  have hcard : (M : ℝ) ^ (d + 1) ≤ intervalCubeSum d X (fun _ => 1) := by
    rw [intervalCubeSum_one_eq_card]
    exact_mod_cast pow_le_intervalCubes_card d X M hMX
  calc
    _ ≤ ((2 * ((d : ℝ) + 1)) * M) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hbound _
    _ = (2 * ((d : ℝ) + 1)) ^ (d + 1) * (M : ℝ) ^ (d + 1) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)

end PrimeUniformity

end

section
namespace PrimeUniformity

private theorem cramerPrimeSet_at_prime {p : ℕ} (hp : p.Prime) :
    cramerPrimeSet p = insert p (cramerPrimeSet (p - 1)) := by
  classical
  have hp₀ := hp.pos
  ext q
  simp only [cramerPrimeSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hq, hprime⟩
    by_cases he : q = p
    · exact Or.inl he
    · exact Or.inr ⟨by omega, hprime⟩
  · rintro (rfl | ⟨hq, hprime⟩)
    · exact ⟨Nat.lt_succ_self _, hp⟩
    · exact ⟨by omega, hprime⟩

private theorem one_lt_real_of_prime {p : ℕ} (hp : p.Prime) : 1 < (p : ℝ) := by
  exact_mod_cast hp.one_lt

theorem cramerNormalization_at_prime {p : ℕ} (hp : p.Prime) :
    cramerNormalization p = ((p : ℝ) / ((p : ℝ) - 1)) * cramerNormalization (p - 1) := by
  classical
  have hp₀ := hp.pos
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne'
  have hnot : p ∉ cramerPrimeSet (p - 1) := by
    simp only [cramerPrimeSet, Finset.mem_filter, Finset.mem_range]
    omega
  unfold cramerNormalization
  rw [cramerPrimeSet_at_prime hp, Finset.prod_insert hnot]
  have he : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by
    field_simp [hp']
  rw [he, inv_div]

theorem cramerWeight_at_prime {p : ℕ} (hp : p.Prime) (n : ℤ) :
    cramerWeight p n = if (p : ℤ) ∣ n then 0
      else ((p : ℝ) / ((p : ℝ) - 1)) * cramerWeight (p - 1) n := by
  classical
  unfold cramerWeight
  simp only [cramerPrimeSet_at_prime hp, cramerNormalization_at_prime hp, Finset.forall_mem_insert]
  by_cases hd : (p : ℤ) ∣ n
  · simp [hd]
  · by_cases hgood : ∀ q ∈ cramerPrimeSet (p - 1), ¬(q : ℤ) ∣ n <;> simp [hd, hgood]

noncomputable def cramerPrimeSparseError (p : ℕ) (n : ℤ) : ℝ :=
  if (p : ℤ) ∣ n then ((p : ℝ) / ((p : ℝ) - 1)) * cramerWeight (p - 1) n else 0

theorem cramerWeight_previous_sub_at_prime {p : ℕ} (hp : p.Prime) (n : ℤ) :
    cramerWeight (p - 1) n - cramerWeight p n =
      -(cramerWeight (p - 1) n / ((p : ℝ) - 1)) + cramerPrimeSparseError p n := by
  have hp₁ : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (one_lt_real_of_prime hp)).ne'
  rw [cramerWeight_at_prime hp]
  by_cases hd : (p : ℤ) ∣ n
  · simp only [hd, if_true, cramerPrimeSparseError, sub_zero]
    field_simp [hp₁]
    ring
  · simp only [hd, if_false, cramerPrimeSparseError, add_zero]
    field_simp [hp₁]
    ring

def intervalMultipleEndpoints (X p : ℕ) : Finset (Fin X) :=
  Finset.univ.filter fun i => p ∣ i.val + 1

private theorem intervalEndpoint_divisible {X p : ℕ} (i : Fin X) :
    ((p : ℤ) ∣ intervalEndpoint i) ↔ p ∣ i.val + 1 := by
  rw [show intervalEndpoint i = ((i.val + 1 : ℕ) : ℤ) by simp [intervalEndpoint]]
  exact Int.natCast_dvd_natCast

theorem card_intervalMultipleEndpoints_le (X p : ℕ) (hp : 0 < p) :
    (intervalMultipleEndpoints X p).card ≤ X / p := by
  classical
  have hdiv (i : Fin X) (hi : i ∈ intervalMultipleEndpoints X p) : p ∣ i.val + 1 := by
    simpa [intervalMultipleEndpoints] using hi
  have hpos (i : Fin X) (hi : i ∈ intervalMultipleEndpoints X p) :
      1 ≤ (i.val + 1) / p :=
    (Nat.le_div_iff_mul_le hp).mpr (by
      simpa only [one_mul] using Nat.le_of_dvd (Nat.succ_pos _) (hdiv i hi))
  have hcount : (intervalMultipleEndpoints X p).card ≤ (Finset.range (X / p)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin X => (i.val + 1) / p - 1)
    · intro i hi
      apply Finset.mem_range.mpr
      change (i.val + 1) / p - 1 < X / p
      have hup : (i.val + 1) / p ≤ X / p := Nat.div_le_div_right i.isLt
      have hlo := hpos i hi
      omega
    · intro i hi j hj hij
      change (i.val + 1) / p - 1 = (j.val + 1) / p - 1 at hij
      have heq : (i.val + 1) / p = (j.val + 1) / p := by
        have hii := hpos i hi
        have hjj := hpos j hj
        omega
      have hval : i.val + 1 = j.val + 1 := by
        simpa only [Nat.div_mul_cancel (hdiv i hi), Nat.div_mul_cancel (hdiv j hj)]
          using congrArg (fun k : ℕ => k * p) heq
      exact Fin.ext (Nat.add_right_cancel hval)
  simpa only [Finset.card_range] using hcount

private theorem intervalCubeSum_cramerBoundary_uniform_le
    (d X p : ℕ) (hp : p.Prime) {B : ℝ} (hB : 0 ≤ B)
    (hweight : ∀ n : ℤ, 1 ≤ n → n ≤ (X : ℤ) → |cramerWeight (p - 1) n| ≤ B) :
    intervalCubeSum d X (fun n => -(cramerWeight (p - 1) n / ((p : ℝ) - 1))) ≤
      (X : ℝ) ^ (d + 1) * (B / ((p : ℝ) - 1)) ^ (2 ^ d : ℕ) := by
  have hp₁ : 0 < (p : ℝ) - 1 := sub_pos.mpr (one_lt_real_of_prime hp)
  have hB' := div_nonneg hB hp₁.le
  have h := intervalCubeSum_le_support d X
    (fun n => -(cramerWeight (p - 1) n / ((p : ℝ) - 1))) Finset.univ hB'
    (by
      intro n
      by_cases hn : 1 ≤ n ∧ n ≤ (X : ℤ)
      · simp only [intervalWeight, if_pos hn, Complex.norm_real, Real.norm_eq_abs,
          abs_neg, abs_div, abs_of_pos hp₁]
        exact div_le_div_of_nonneg_right (hweight n hn.1 hn.2) hp₁.le
      · simpa only [intervalWeight, if_neg hn, norm_zero] using hB')
    (fun i hi => (hi (Finset.mem_univ i)).elim)
  simpa only [Finset.card_univ, Fintype.card_fin, pow_succ'] using h

private theorem intervalCubeSum_cramerBoundary_sparse_le
    (d X p : ℕ) (hp : p.Prime) {B : ℝ} (hB : 0 ≤ B)
    (hweight : ∀ n : ℤ, 1 ≤ n → n ≤ (X : ℤ) → |cramerWeight (p - 1) n| ≤ B) :
    intervalCubeSum d X (cramerPrimeSparseError p) ≤
      ((X / p : ℕ) : ℝ) * (X : ℝ) ^ d * (2 * B) ^ (2 ^ d : ℕ) := by
  have hp₁ : 0 < (p : ℝ) - 1 := sub_pos.mpr (one_lt_real_of_prime hp)
  have h₂ : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hk₂ : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
    apply (div_le_iff₀ hp₁).mpr
    linarith
  have hk₀ : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hp₁.le
  have hB' : 0 ≤ 2 * B := mul_nonneg (by norm_num) hB
  refine (intervalCubeSum_le_support d X (cramerPrimeSparseError p)
    (intervalMultipleEndpoints X p) hB' ?_ ?_).trans ?_
  · intro n
    by_cases hn : 1 ≤ n ∧ n ≤ (X : ℤ)
    · by_cases hd : (p : ℤ) ∣ n
      · simp only [intervalWeight, if_pos hn, cramerPrimeSparseError, if_pos hd,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk₀]
        exact mul_le_mul hk₂ (hweight n hn.1 hn.2) (abs_nonneg _) (by norm_num)
      · simpa only [intervalWeight, if_pos hn, cramerPrimeSparseError, if_neg hd,
          Complex.ofReal_zero, norm_zero] using hB'
    · simpa only [intervalWeight, if_neg hn, norm_zero] using hB'
  · intro i hi
    have hd : ¬(p : ℤ) ∣ intervalEndpoint i := by
      intro hd
      exact hi (by simpa [intervalMultipleEndpoints] using (intervalEndpoint_divisible i).mp hd)
    simp [intervalWeight, cramerPrimeSparseError, hd]
  · have hcard : ((intervalMultipleEndpoints X p).card : ℝ) ≤ ((X / p : ℕ) : ℝ) := by
      exact_mod_cast card_intervalMultipleEndpoints_le X p hp.pos
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hB' _)

theorem exists_intervalCubeSum_cramerBoundary_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X p : ℕ), p.Prime → ∀ (B : ℝ), 0 ≤ B →
      (∀ n : ℤ, 1 ≤ n → n ≤ (X : ℤ) → |cramerWeight (p - 1) n| ≤ B) →
      |intervalCubeSum d.succ X (fun n => cramerWeight (p - 1) n - cramerWeight p n)| ≤
        C * ((X : ℝ) ^ (d.succ + 1) * (B / ((p : ℝ) - 1)) ^ (2 ^ d.succ : ℕ) +
          ((X / p : ℕ) : ℝ) * (X : ℝ) ^ d.succ * (2 * B) ^ (2 ^ d.succ : ℕ)) := by
  obtain ⟨C, hC, hadd⟩ := exists_intervalCubeSum_succ_add_le d
  refine ⟨C, hC, ?_⟩
  intro X p hp B hB hweight
  rw [abs_of_nonneg (intervalCubeSum_succ_nonneg d X _)]
  simp_rw [cramerWeight_previous_sub_at_prime hp]
  refine (hadd X (fun n => -(cramerWeight (p - 1) n / ((p : ℝ) - 1)))
    (cramerPrimeSparseError p)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (intervalCubeSum_cramerBoundary_uniform_le d.succ X p hp hB hweight)
    (intervalCubeSum_cramerBoundary_sparse_le d.succ X p hp hB hweight)) hC.le

end PrimeUniformity

end

section
namespace PrimeUniformity

open Filter

private theorem eventually_one_le_log : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (X : ℝ) :=
  ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)

private theorem intervalCubeSum_unit_nonneg (d X : ℕ) :
    0 ≤ intervalCubeSum d X (fun _ => 1) := by
  rw [intervalCubeSum_one_eq_card]
  positivity

theorem eventually_exp_mul_log_rpow_le_rpow {c K a : ℝ}
    (hc : c < 1) (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, Real.exp (K * Real.log (X : ℝ) ^ c) ≤ (X : ℝ) ^ a := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ (1 - c)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hc)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (K / a), eventually_one_le_log,
    eventually_ge_atTop (1 : ℕ)] with X hpow hlog hX
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hX)
  let L := Real.log (X : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hsplit : L ^ (1 - c) * L ^ c = L := by
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_one]
  have hcompare := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hpow)
    (Real.rpow_nonneg hL.le c)
  rw [mul_right_comm, hsplit] at hcompare
  rw [Real.rpow_def_of_pos hXpos]
  exact Real.exp_le_exp.mpr hcompare

private theorem natPolynomial_eval_le_scaled_pow (P : Polynomial ℕ) (n : ℕ) {y : ℝ}
    (hy : 1 ≤ y) (hn : (n : ℝ) ≤ y) :
    ((P.eval n : ℕ) : ℝ) ≤ ((P.eval 1 : ℕ) : ℝ) * y ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range n, Polynomial.eval_eq_sum_range (1 : ℕ)]
  push_cast
  simp only [one_pow, mul_one, Finset.sum_mul]
  refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _).trans
    (pow_le_pow_right₀ hy (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem natPolynomial_eval_le_exp (P : Polynomial ℕ) (n : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ Real.exp p) :
    (↑(P.eval n) : ℝ) ≤ Real.exp (↑(P.eval 1) + (P.natDegree : ℝ) * p) := by
  have hC : (↑(P.eval 1) : ℝ) ≤ Real.exp (↑(P.eval 1)) := by
    linarith [Real.add_one_le_exp (↑(P.eval 1))]
  calc
    _ ≤ (↑(P.eval 1) : ℝ) * (Real.exp p) ^ P.natDegree :=
      natPolynomial_eval_le_scaled_pow P n (Real.one_le_exp_iff.mpr hp) hn
    _ ≤ Real.exp (↑(P.eval 1)) * (Real.exp p) ^ P.natDegree :=
      mul_le_mul_of_nonneg_right hC (pow_nonneg (Real.exp_nonneg _) _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

theorem eventually_natPolynomial_eval_le_rpow (P : Polynomial ℕ) (n : ℕ → ℕ)
    {c K a : ℝ} (hc : 0 ≤ c) (hc₁ : c < 1) (hK : 0 ≤ K) (ha : 0 < a)
    (hn : ∀ᶠ X : ℕ in atTop, (n X : ℝ) ≤ Real.exp (K * Real.log (X : ℝ) ^ c)) :
    ∀ᶠ X : ℕ in atTop, ((P.eval (n X) : ℕ) : ℝ) ≤ (X : ℝ) ^ a := by
  let C : ℝ := (P.eval (1 : ℕ) : ℕ)
  let D : ℝ := C + (P.natDegree : ℝ) * K
  have hC : 0 ≤ C := Nat.cast_nonneg _
  filter_upwards [hn, eventually_one_le_log, eventually_exp_mul_log_rpow_le_rpow (K := D) hc₁ ha]
    with X hn hX hbudget
  let S := Real.log (X : ℝ) ^ c
  have hS : 1 ≤ S := Real.one_le_rpow hX hc
  have hK' : 0 ≤ K * S := mul_nonneg hK (zero_le_one.trans hS)
  calc
    _ ≤ Real.exp (C + (P.natDegree : ℝ) * (K * S)) := natPolynomial_eval_le_exp P _ hK' hn
    _ ≤ Real.exp (D * S) := Real.exp_le_exp.mpr (by
      dsimp only [D]
      nlinarith only [le_mul_of_one_le_right hC hS])
    _ ≤ _ := hbudget

theorem eventually_log_pow_le_exp_log_rpow (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ) ^ A ≤ Real.exp (Real.log (X : ℝ) ^ c) := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := ht.eventually ((isLittleO_rpow_exp_atTop ((A : ℝ) / c)).bound one_pos)
  filter_upwards [he, eventually_one_le_log] with X hex hlog
  let L := Real.log (X : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hpow : (L ^ c) ^ ((A : ℝ) / c) = L ^ A := by
    rw [← Real.rpow_mul hL.le, show c * ((A : ℝ) / c) = A by field_simp [hc.ne'],
      Real.rpow_natCast]
  change ‖(L ^ c) ^ ((A : ℝ) / c)‖ ≤ 1 * ‖Real.exp (L ^ c)‖ at hex
  simpa only [hpow, one_mul, Real.norm_of_nonneg (pow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le] using hex

theorem IntervalMomentBound.of_stretched_exponential {d : ℕ} {w : ℕ → ℤ → ℝ}
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ᶠ X : ℕ in atTop,
      intervalCubeSum d X (w X) ≤
        (C * Real.exp (-(Real.log (X : ℝ) ^ c))) * intervalCubeSum d X (fun _ => 1))
    (A : ℕ) : IntervalMomentBound d A w := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_log_pow_le_exp_log_rpow A hc, eventually_one_le_log] with X hX hex hlog
  let L := Real.log (X : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hrate : C * Real.exp (-(L ^ c)) ≤ C / L ^ A := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC.le (pow_pos hL _) hex
  exact hX.trans (mul_le_mul_of_nonneg_right hrate (intervalCubeSum_unit_nonneg d X))

def ExceptionalModulusGrowth (q : ℕ → Option ℕ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, q X = some m → D * Real.log (X : ℝ) ^ B ≤ (m : ℝ)

theorem exceptionalModulusGrowth_of_gap_bounds (q : ℕ → Option ℕ) (gap : ℕ → ℝ)
    {E s : ℝ} (hE : 0 < E) (hs : 0 < s)
    (hupper : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, q X = some m →
      gap X ≤ E / Real.log (X : ℝ) ^ s)
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ m : ℕ, q X = some m → 0 < m ∧ D / (m : ℝ) ^ ε ≤ gap X) :
    ExceptionalModulusGrowth q := by
  intro B hB
  let r := (B + 1) / s
  have hr : 0 < r := div_pos (by linarith) hs
  obtain ⟨D, hD, hlower⟩ := hlower r⁻¹ (inv_pos.mpr hr)
  refine ⟨(D / E) ^ r, Real.rpow_pos_of_pos (div_pos hD hE) _, ?_⟩
  filter_upwards [hupper, hlower, eventually_one_le_log] with X hu hl hL
  intro m hm
  let L := Real.log (X : ℝ)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hmr : 0 < (m : ℝ) := by exact_mod_cast (hl m hm).1
  have hgap := (hl m hm).2.trans (hu m hm)
  have hcmp : (D / E) * L ^ s ≤ (m : ℝ) ^ r⁻¹ := by
    have hineq := (div_le_div_iff₀ (Real.rpow_pos_of_pos hmr _)
      (Real.rpow_pos_of_pos hLpos _)).mp hgap
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hE).mpr (by simpa only [mul_comm] using hineq)
  have hgrow := Real.rpow_le_rpow (by positivity : 0 ≤ (D / E) * L ^ s) hcmp hr.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _),
    ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hmr.le,
    inv_mul_cancel₀ hr.ne', Real.rpow_one] at hgrow
  have hsr : s * r = B + 1 := by dsimp [r]; field_simp [hs.ne']
  rw [hsr] at hgrow
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
    (Real.rpow_nonneg (div_nonneg hD.le hE.le) _)).trans hgrow

theorem IntervalMomentBound.of_modulus_power_saving {d : ℕ} {w : ℕ → ℤ → ℝ}
    {q : ℕ → Option ℕ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hq : ExceptionalModulusGrowth q)
    (h : ∀ᶠ X : ℕ in atTop,
      intervalCubeSum d X (w X) ≤
        (match q X with
        | none => 0
        | some m => C / (m : ℝ) ^ c) * intervalCubeSum d X (fun _ => 1))
    (A : ℕ) : IntervalMomentBound d A w := by
  obtain ⟨D, hD, hq⟩ := hq ((A : ℝ) / c) (div_nonneg (Nat.cast_nonneg _) hc.le)
  refine ⟨C / D ^ c, div_pos hC (Real.rpow_pos_of_pos hD _), ?_⟩
  filter_upwards [h, hq, eventually_one_le_log] with X hX hq hlog
  let L := Real.log (X : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  apply hX.trans
  apply mul_le_mul_of_nonneg_right _ (intervalCubeSum_unit_nonneg d X)
  cases he : q X with
  | none => positivity
  | some m =>
    have hm := hq m he
    have hmpos : 0 < (m : ℝ) := (mul_pos hD (Real.rpow_pos_of_pos hL _)).trans_le hm
    have hpow := Real.rpow_le_rpow
      (by positivity : 0 ≤ D * L ^ ((A : ℝ) / c)) hm hc.le
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le,
      div_mul_cancel₀ _ hc.ne', Real.rpow_natCast] at hpow
    rw [div_div]
    exact div_le_div_of_nonneg_left hC.le (mul_pos (Real.rpow_pos_of_pos hD _) (pow_pos hL _)) hpow

end PrimeUniformity

end
