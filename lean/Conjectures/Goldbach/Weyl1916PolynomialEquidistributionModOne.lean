import Mathlib

noncomputable section

-- Finite shifts change a Cesàro mean by a term tending to zero.
section
open Filter Finset Topology
namespace WeylQual

lemma shift_one_eq (f : ℕ → ℂ) (a N : ℕ) :
    (∑ n ∈ Icc 1 N, f (n + (a + 1))) - (∑ n ∈ Icc 1 N, f (n+a)) =
      f (N + a + 1) - f (a + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    have he : N + 1 + a = N + a + 1 := by omega
    rw [he]
    calc
      _ = ((∑ n ∈ Icc 1 N, f (n + (a + 1))) - ∑ n ∈ Icc 1 N, f (n+a)) +
          f (N + 1 + (a+1)) - f (N+a+1) := by ring
      _ = _ := by
        rw [ih]
        have he2 : N + 1 + (a + 1) = N + 1 + a + 1 := by omega
        rw [he2]
        ring

theorem shift_sub (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (a : ℕ) :
    Tendsto (fun N : ℕ => ((∑ n ∈ Icc 1 N, f (n+a)) - ∑ n ∈ Icc 1 N, f n) / (N : ℂ)) atTop (𝓝 0) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : Tendsto (fun N : ℕ => (f (N+a+1) - f (a+1)) / (N : ℂ)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun N : ℕ => (2 : ℝ) / N)
      · intro N
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (by have ht := norm_sub_le (f (N+a+1)) (f (a+1)); rw [hf, hf] at ht; norm_num at ht ⊢; exact ht) (Nat.cast_nonneg N)
      · exact tendsto_const_div_atTop_nhds_zero_nat 2
    convert h.add ih using 1
    · funext N
      rw [← add_div, ← shift_one_eq]
      congr 1
      ring
    · simp
end WeylQual
end

-- Cauchy–Schwarz bounds the shifted average by a sum of correlations.
section
namespace WeylQual
open Filter Finset Topology Polynomial
open scoped Classical

theorem gram_bound (f : ℕ → ℂ) (H N : ℕ) :
    ‖(∑ a ∈ range H, ∑ n ∈ Icc 1 N, f (n+a)) / (N:ℂ)‖^2 ≤
      ∑ a ∈ range H, ∑ b ∈ range H,
        ((∑ n ∈ Icc 1 N, f (n+a)*star (f (n+b))) / (N:ℂ)).re := by
  let g := fun n : ℕ => ∑ a ∈ range H, f (n+a)
  have he (n : ℕ) : ‖g n‖^2 =
      ∑ a ∈ range H, ∑ b ∈ range H, (f (n+a) * star (f (n+b))).re := by
    have hh : ‖g n‖^2 = (g n * star (g n)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hh]
    simp only [g,star_sum,sum_mul,mul_sum,Complex.re_sum]
    exact sum_comm
  have hc : ‖∑ n ∈ Icc 1 N, g n‖^2 ≤ (N:ℝ) * ∑ n ∈ Icc 1 N, ‖g n‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa [Nat.card_Icc] using sq_sum_le_card_mul_sum_sq (s := Icc 1 N) (f := fun n => ‖g n‖)
  rw [sum_comm, norm_div, Complex.norm_natCast, div_pow]
  calc
    _ ≤ ((N:ℝ) * ∑ n ∈ Icc 1 N, ‖g n‖^2) / (N:ℝ)^2 :=
      div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ = (∑ n ∈ Icc 1 N, ‖g n‖^2) / (N:ℝ) := by
      by_cases h : N = 0
      · simp [h]
      field_simp
    _ = _ := by
      simp only [he,Complex.div_natCast_re,Complex.re_sum,← Finset.sum_div]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun _ _ => sum_comm

end WeylQual
end

-- The diagonal survives, and all distinct pairs of shifts cancel.
section
open Filter Finset Topology
namespace WeylQual

lemma corr_tendsto (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ a b : ℕ, a ≠ b → Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, f (n+a) * star (f (n+b))) / (N : ℂ)) atTop (𝓝 0))
    (a b : ℕ) : Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, f (n+a) * star (f (n+b))) / (N : ℂ))
      atTop (𝓝 (if a = b then 1 else 0)) := by
  by_cases hab : a = b
  · subst b
    have he (n : ℕ) : f (n+a) * starRingEnd ℂ (f (n+a)) = 1 := by
      simpa only [hf, one_pow, Complex.ofReal_one] using Complex.mul_conj' (f (n+a))
    simp only [ite_true]
    apply Tendsto.congr' (f₁ := fun _ : ℕ => (1 : ℂ)) _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simp [he, Nat.card_Icc, ne_of_gt hN]
  · simpa [hab] using hc a b hab

lemma gram_tendsto (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ a b : ℕ, a ≠ b → Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, f (n+a) * star (f (n+b))) / (N : ℂ)) atTop (𝓝 0))
    (H : ℕ) : Tendsto (fun N : ℕ =>
      ∑ a ∈ range H, ∑ b ∈ range H,
        ((∑ n ∈ Icc 1 N, f (n+a) * star (f (n+b))) / (N : ℂ)).re)
      atTop (𝓝 (H : ℝ)) := by
  have h := tendsto_finsetSum (range H) (fun a ha =>
    tendsto_finsetSum (range H) (fun b hb => Complex.continuous_re.continuousAt.tendsto.comp (corr_tendsto f hf hc a b)))
  have hdiag (a b : ℕ) : (if a=b then (1:ℂ) else 0).re = (if a=b then (1:ℝ) else 0) := by
    split_ifs <;> simp
  have hh : (range H).filter (fun x => x < H) = range H :=
    by ext x; simp
  simpa [hdiag, hh] using h

lemma shift_sum_tendsto (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (H : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ a ∈ range H, ∑ n ∈ Icc 1 N, f (n+a)) / (N : ℂ) -
      (H : ℂ) * ((∑ n ∈ Icc 1 N, f n) / (N : ℂ))) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range H) (fun a ha => shift_sub f hf a)
  convert h using 1
  · funext N
    simp only [sub_div, sum_sub_distrib, sum_div, sum_const, card_range, nsmul_eq_mul]
  · simp

set_option maxHeartbeats 800000 in
theorem vdc (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ a b : ℕ, a ≠ b → Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, f (n+a) * star (f (n+b))) / (N : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N : ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (3 / ε))
  have hK2 : (2 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hKε : (3 : ℝ) < K * ε := (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) hK)
  have hg := (gram_tendsto f hf hc (K^2)).eventually
    (gt_mem_nhds (lt_add_one ((K^2 : ℕ) : ℝ)))
  have hs := (shift_sum_tendsto f hf (K^2)).norm.eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ < (1 : ℝ) by simp))
  filter_upwards [hg, hs] with N hG hS
  let A : ℂ := (∑ n ∈ Icc 1 N, f n) / (N : ℂ)
  let B : ℂ := (∑ a ∈ range (K^2), ∑ n ∈ Icc 1 N, f (n+a)) / (N : ℂ)
  have hB : ‖B‖ ^ 2 < (K : ℝ)^2 + 1 := by
    have hb := gram_bound f (K^2) N
    exact lt_of_le_of_lt hb (by simpa only [Nat.cast_pow] using hG)
  have hBn : ‖B‖ < (K : ℝ) + 1 := by nlinarith [norm_nonneg B]
  have htri : ‖((K^2 : ℕ) : ℂ) * A‖ ≤ ‖B‖ + ‖B - ((K^2 : ℕ) : ℂ) * A‖ := by
    calc
      _ = ‖B - (B - ((K^2 : ℕ) : ℂ) * A)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hA : (K : ℝ)^2 * ‖A‖ < (K : ℝ) + 2 := by
    have hS' : ‖B - ((K^2 : ℕ) : ℂ) * A‖ < 1 := hS
    rw [norm_mul, Complex.norm_natCast, Nat.cast_pow] at htri
    linarith
  have hlarge : (K : ℝ) + 2 < (K : ℝ)^2 * ε := by
    have hh := mul_lt_mul_of_pos_left hKε (show (0 : ℝ) < K by linarith)
    nlinarith
  have hnorm : ‖A‖ < ε := by
    have hkpos : (0 : ℝ) < (K : ℝ)^2 := by positivity
    nlinarith
  simpa only [dist_zero_right] using hnorm
end WeylQual
end

-- A common denominator makes the rational higher terms periodic modulo one.
section
namespace WeylQual
open Filter Finset Topology Polynomial
open scoped Classical

def wave (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma wave_sub (x y : ℝ) : wave (x-y) = wave x * star (wave y) := by
  rw [sub_eq_add_neg, wave_add]
  simp only [wave, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

lemma wave_integer (z : ℤ) : wave z = 1 := by
  unfold wave
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨z, ?_⟩
  push_cast
  ring

lemma wave_ne_one {x : ℝ} (hi : Irrational x) : wave x ≠ 1 := by
  intro h
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  apply hi.ne_int z
  have he := congrArg Complex.im hz
  simp at he
  apply mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0)
  linarith

lemma denominator (c : ℕ → ℝ) (s : Finset ℕ) (h : ∀ i ∈ s, ¬ Irrational (c i)) :
    ∃ D : ℕ, 0 < D ∧ ∀ i ∈ s, ∃ z : ℤ, c i * D = (z:ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨D,hD,hd⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    have ha : c a ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp (h a (mem_insert_self _ _))
    obtain ⟨r, hr⟩ := ha
    refine ⟨r.den * D, Nat.mul_pos r.den_pos hD, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · refine ⟨r.num * (D:ℤ), ?_⟩
      rw [← hr, Rat.cast_def]
      have hden : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
      push_cast
      field_simp
    · obtain ⟨z,hz⟩ := hd i hi
      refine ⟨z * (r.den:ℤ), ?_⟩
      push_cast
      rw [← hz]
      ring

lemma periodic_high (p : ℝ[X]) (hr : ∀ i : ℕ, 1 < i → ¬ Irrational (p.coeff i)) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, ∃ z : ℤ,
      p.eval ((n+D:ℕ):ℝ) - p.eval (n:ℝ) = p.coeff 1 * D + z := by
  let s := range (p.natDegree+2)
  obtain ⟨D,hD,hd⟩ := denominator (fun i => p.coeff i) (s.filter (1 < ·))
    (fun i hi => hr i (mem_filter.mp hi).2)
  refine ⟨D,hD,?_⟩
  intro n
  let f := fun i : ℕ => p.coeff i * ((n+D:ℕ):ℝ)^i - p.coeff i * (n:ℝ)^i
  have hz (i : ℕ) (hi : i ∈ s) : ∃ z : ℤ,
      f i = (if i = 1 then p.coeff 1 * (D:ℝ) else 0) + z := by
    rcases i with _|_|i
    · exact ⟨0,by simp [f]⟩
    · exact ⟨0,by simp [f]; ring⟩
    obtain ⟨c,hc⟩ := hd (i+2) (mem_filter.mpr ⟨hi,by omega⟩)
    have hmod : n ≡ n+D [MOD D] := Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl n)
    obtain ⟨b,hb⟩ := Nat.modEq_iff_dvd.mp (hmod.pow (i+2))
    have hh : ((n+D:ℕ):ℝ)^(i+2) - (n:ℝ)^(i+2) = (D:ℝ) * b := by exact_mod_cast hb
    refine ⟨c*b, ?_⟩
    change p.coeff (i+2)*((n+D:ℕ):ℝ)^(i+2)-p.coeff (i+2)*(n:ℝ)^(i+2) =
      (if i+2 = 1 then _ else _) + _
    rw [ite_eq_right (by omega),zero_add,← mul_sub,hh,← mul_assoc,hc,Int.cast_mul]
  choose! z hz using hz
  refine ⟨∑ i ∈ s, z i, ?_⟩
  have ht := sum_congr (s₁ := s) rfl hz
  have h1 : 1 ∈ s := mem_range.mpr (by omega)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left h1, ← Int.cast_sum] at ht
  rw [eval_eq_sum_range' (by omega : p.natDegree < p.natDegree+2),
    eval_eq_sum_range' (by omega : p.natDegree < p.natDegree+2),← sum_sub_distrib]
  exact ht

end WeylQual
end

-- Cancellation for the remaining irrational linear phase.
section
namespace WeylQual
open Filter Finset Topology Polynomial
open scoped Classical

def cancelPoly (p : ℝ[X]) : Prop :=
  Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, wave (p.eval (n:ℝ))) / (N:ℂ)) atTop (𝓝 0)

lemma linear_case (p : ℝ[X]) (hi : Irrational (p.coeff 1))
    (hr : ∀ i : ℕ, 1 < i → ¬ Irrational (p.coeff i)) : cancelPoly p := by
  obtain ⟨D,hD,hd⟩ := periodic_high p hr
  let c := wave (p.coeff 1 * D)
  have hc : c - 1 ≠ 0 := sub_ne_zero.mpr (wave_ne_one (hi.mul_natCast hD.ne'))
  let f := fun n : ℕ => wave (p.eval (n:ℝ))
  have hs (n : ℕ) : f (n+D) = c * f n := by
    obtain ⟨z,hz⟩ := hd n
    unfold f
    rw [sub_eq_iff_eq_add.mp hz,wave_add,wave_add,wave_integer,mul_one]
  have h := (shift_sub f (fun n => wave_norm _) D).div_const (c-1)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with N
  simp_rw [hs]
  rw [← Finset.mul_sum, ← sub_one_mul, mul_div_assoc, mul_div_cancel_left₀ _ hc]

lemma choose_degree (p : ℝ[X]) (j : ℕ) (hj : 1 ≤ j) (hi : Irrational (p.coeff j)) :
    ∃ k : ℕ, 1 ≤ k ∧ Irrational (p.coeff k) ∧ ∀ i : ℕ, k < i → ¬ Irrational (p.coeff i) := by
  let s := p.support.filter fun i => Irrational (p.coeff i)
  have hmem {i} (h : Irrational (p.coeff i)) : i ∈ s := mem_filter.mpr ⟨mem_support_iff.mpr h.ne_zero,h⟩
  have hs : s.Nonempty := ⟨j,hmem hi⟩
  refine ⟨s.max' hs, hj.trans (le_max' _ _ (hmem hi)), (mem_filter.mp (max'_mem s hs)).2, ?_⟩
  intro i hki hir
  exact not_lt_of_ge (le_max' s i (hmem hir)) hki

lemma ofFn_eval {k : ℕ} (a : Fin k → ℝ) (x : ℝ) :
    (Polynomial.ofFn k a).eval x = ∑ i, a i * x ^ i.val := by
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  simp only [eval_monomial]

end WeylQual
end

-- A difference lowers the highest irrational index by exactly one.
section
open Polynomial
namespace WeylQual

private theorem diff_coeff (p : ℝ[X]) (a b i : ℕ) :
    ((taylor (a:ℝ) p - taylor (b:ℝ) p).coeff i) =
      ∑ j ∈ p.support, (j.choose i : ℝ) * p.coeff j * ((a:ℝ)^(j-i) - (b:ℝ)^(j-i)) := by
  simp only [coeff_sub, taylor_coeff, hasseDeriv_apply, eval_finsetSum, eval_monomial,
    Polynomial.sum_def]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem rational_sum {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ j ∈ s, ¬ Irrational (f j)) : ¬ Irrational (∑ j ∈ s, f j) := by
  classical
  choose q hq using fun j hj => exists_rat_of_not_irrational (h j hj)
  have he : (∑ j ∈ s, f j) = ((∑ j ∈ s, if hj : j ∈ s then q j hj else 0 : ℚ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    simp [hj, ← hq j hj]
  rw [he]
  exact Rat.not_irrational _

private theorem rational_term (p : ℝ[X]) (a b i j : ℕ)
    (h : ¬ Irrational (p.coeff j)) :
    ¬ Irrational ((j.choose i : ℝ) * p.coeff j * ((a:ℝ)^(j-i)-(b:ℝ)^(j-i))) := by
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational h
  rw [hq]
  have he : (j.choose i : ℝ) * (q:ℝ) * ((a:ℝ)^(j-i)-(b:ℝ)^(j-i)) =
      (((j.choose i : ℚ) * q * ((a:ℚ)^(j-i)-(b:ℚ)^(j-i)) : ℚ):ℝ) := by push_cast; rfl
  rw [he]
  exact Rat.not_irrational _

set_option maxHeartbeats 800000 in
theorem irr_diff (p : ℝ[X]) (k : ℕ) (hk : 1 ≤ k)
    (hi : Irrational (p.coeff (k+1)))
    (hr : ∀ i : ℕ, k+1 < i → ¬ Irrational (p.coeff i))
    (a b : ℕ) (hab : a ≠ b) :
    Irrational (((taylor (a:ℝ) p) - taylor (b:ℝ) p).coeff k) ∧
    ∀ i : ℕ, k < i → ¬ Irrational (((taylor (a:ℝ) p) - taylor (b:ℝ) p).coeff i) := by
  classical
  let f : ℕ → ℕ → ℝ := fun i j =>
    (j.choose i : ℝ) * p.coeff j * ((a:ℝ)^(j-i) - (b:ℝ)^(j-i))
  have low (i j : ℕ) (hji : j ≤ i) : f i j = 0 := by
    dsimp [f]
    rcases lt_or_eq_of_le hji with h | rfl
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp
  have rat (i j : ℕ) (hij : k ≤ i) (hj : j ≠ k+1) : ¬ Irrational (f i j) := by
    by_cases hji : j ≤ i
    · rw [low i j hji]; exact not_irrational_zero
    · exact rational_term p a b i j (hr j (by omega))
  constructor
  · rw [diff_coeff]
    change Irrational (∑ j ∈ p.support, f k j)
    have hmem : k+1 ∈ p.support := by
      rw [mem_support_iff]
      intro hz
      exact not_irrational_zero (hz ▸ hi)
    rw [← Finset.sum_erase_add _ _ hmem]
    obtain ⟨q,hq⟩ := exists_rat_of_not_irrational (rational_sum (fun j hj =>
      rat k j le_rfl (Finset.mem_erase.mp hj).1))
    rw [hq]
    apply Irrational.ratCast_add
    have he : f k (k+1) = p.coeff (k+1) * (((k+1 : ℕ) : ℝ) * ((a:ℝ)-(b:ℝ))) := by
      simp [f, Nat.choose_succ_self_right]
      ring
    rw [he]
    have hc : ((k+1:ℚ) * ((a:ℚ)-(b:ℚ))) ≠ 0 := by
      apply mul_ne_zero
      · positivity
      · exact sub_ne_zero.mpr (by exact_mod_cast hab)
    convert hi.mul_ratCast hc using 1
    push_cast
    rfl
  · intro i hki
    rw [diff_coeff]
    apply rational_sum
    intro j hj
    by_cases he : j = k+1
    · subst j
      change ¬ Irrational (f i (k+1))
      rw [low i (k+1) (by omega)]
      exact not_irrational_zero
    · exact rat i j (by omega) he

end WeylQual
end

-- Fourier approximation and trapezoidal minorants on the circle.
section
namespace WeylQual
open Filter Finset Topology MeasureTheory
open scoped Classical
private lemma integral_fourier_one (m : ℤ) :
    ∫ x in (0 : ℝ)..1, @fourier 1 m (x : AddCircle (1 : ℝ)) =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ite_false]
    have hfn : ∀ x : ℝ, @fourier 1 m (x : AddCircle (1 : ℝ)) =
        Complex.exp (((2 * Real.pi * Complex.I * (m : ℂ)) : ℂ) * (x : ℂ)) := by
      intro x
      rw [fourier_coe_apply]
      congr 1
      simp only [Complex.ofReal_one, div_one]
    simp_rw [hfn]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero
          · norm_num
          · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Complex.I_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I m using 2
      ring
    rw [hexp, sub_self, zero_div]

set_option maxHeartbeats 800000 in
private lemma weyl_continuous_tendsto (x : ℕ → ℝ) (hw : ∀ m : ℤ, m ≠ 0 → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Complex.exp (((2 * Real.pi * ((m:ℝ) * x n) : ℝ) : ℂ) * Complex.I)) / (N : ℂ)) atTop (𝓝 0)) (s : ℝ)
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ p ∈ Finset.Icc 1 N,
          f (((x p - s : ℝ) : AddCircle (1 : ℝ)))) /
          (N : ℂ))
      Filter.atTop
      (nhds (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let μ : ℕ → C(AddCircle (1 : ℝ), ℂ) → ℂ := fun N g =>
    (∑ p ∈ Finset.Icc 1 N,
      g (((x p - s : ℝ) : AddCircle (1 : ℝ)))) /
      (N : ℂ)
  let I : C(AddCircle (1 : ℝ), ℂ) → ℂ := fun g =>
    ∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ))
  have hbasis : ∀ m : ℤ,
      Filter.Tendsto (fun N : ℕ => μ N (@fourier 1 m))
        Filter.atTop (nhds (I (@fourier 1 m))) := by
    intro m
    dsimp only [μ, I]
    rw [integral_fourier_one m]
    by_cases hm : m = 0
    · subst hm
      simp only [ite_true, fourier_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
      have hne : (N : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : N ≠ 0))
      exact (div_self hne).symm
    · simp only [hm, ite_false]
      have hraw := hw m hm
      have hmul := hraw.const_mul (Complex.exp (((2 * Real.pi * (-(m : ℝ) * s) : ℝ) : ℂ) * Complex.I))
      rw [mul_zero] at hmul
      refine hmul.congr fun N => ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [fourier_coe_apply, ← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_one, div_one]
      push_cast
      ring
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      Filter.Tendsto (fun N : ℕ => μ N P) Filter.atTop (nhds (I P)) := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨m, rfl⟩
      exact hbasis m
    · have h0 : ∀ N : ℕ, μ N 0 = 0 := fun N => by simp [μ]
      have hI0 : I 0 = 0 := by simp [I]
      simp only [h0, hI0]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      have hadd : ∀ N : ℕ, μ N (x + y) = μ N x + μ N y := fun N => by
        dsimp only [μ]
        simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
      have hIadd : I (x + y) = I x + I y := by
        dsimp only [I]
        have hxI : IntervalIntegrable (fun t : ℝ => x (t : AddCircle (1 : ℝ))) volume 0 1 :=
          (x.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
        have hyI : IntervalIntegrable (fun t : ℝ => y (t : AddCircle (1 : ℝ))) volume 0 1 :=
          (y.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
        exact intervalIntegral.integral_add hxI hyI
      simp only [hadd, hIadd]
      exact hx.add hy
    · intro c x _ hx
      have hsmul : ∀ N : ℕ, μ N (c • x) = c * μ N x := fun N => by
        dsimp only [μ]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
      have hIsmul : I (c • x) = c * I x := by
        dsimp only [I]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
      simp only [hsmul, hIsmul]
      exact hx.const_mul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_mem : f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  have hf_cl : f ∈ closure (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(AddCircle (1 : ℝ), ℂ)) :=
    hf_mem
  rw [Metric.mem_closure_iff] at hf_cl
  obtain ⟨P, hP_span, hdist_fP⟩ := hf_cl (ε / 3) (by linarith)
  have hpt : ∀ z : AddCircle (1 : ℝ), ‖f z - P z‖ < ε / 3 := by
    intro z
    have hle : dist (f z) (P z) ≤ dist f P := ContinuousMap.dist_apply_le_dist z
    rw [dist_eq_norm] at hle
    exact hle.trans_lt hdist_fP
  have hP_lim := Metric.tendsto_atTop.mp (hspan P hP_span) (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hP_lim
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hμ_diff : ‖μ N f - μ N P‖ ≤ ε / 3 := by
    dsimp only [μ]
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hcard_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (by omega : 0 < N)
    rw [div_le_iff₀ hcard_pos]
    calc ‖∑ p ∈ Finset.Icc 1 N,
            (f (((x p - s : ℝ) : AddCircle (1 : ℝ))) -
              P (((x p - s : ℝ) : AddCircle (1 : ℝ))))‖
        ≤ ∑ p ∈ Finset.Icc 1 N,
            ‖f (((x p - s : ℝ) : AddCircle (1 : ℝ))) -
              P (((x p - s : ℝ) : AddCircle (1 : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ Finset.Icc 1 N, (ε / 3) :=
          Finset.sum_le_sum fun p _ => (hpt _).le
      _ = (ε / 3) * (N : ℝ) := by simp [mul_comm, Nat.card_Icc]
  have hI_diff : ‖I f - I P‖ ≤ ε / 3 := by
    dsimp [I]
    have hfI : IntervalIntegrable (fun t : ℝ => f (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hPI : IntervalIntegrable (fun t : ℝ => P (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (P.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hfI hPI]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 3) (f := fun t : ℝ => f (t : AddCircle (1 : ℝ)) - P (t : AddCircle (1 : ℝ)))
      (fun t _ => (hpt _).le)
    simpa using hbd
  have hP_close : ‖μ N P - I P‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN0
  rw [dist_eq_norm]
  have hsplit : μ N f - I f = (μ N f - μ N P) + (μ N P - I P) + (I P - I f) := by ring
  rw [hsplit]
  have h1 : ‖(μ N f - μ N P) + (μ N P - I P) + (I P - I f)‖ ≤
      ‖μ N f - μ N P‖ + ‖μ N P - I P‖ + ‖I P - I f‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev (I P) (I f)] at h1
  linarith

private noncomputable def trap (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)))

private lemma trap_continuous (a b δ : ℝ) : Continuous (trap a b δ) := by
  unfold trap
  refine continuous_const.max (continuous_const.min (Continuous.min ?_ ?_))
  · exact (continuous_id.sub continuous_const).div_const δ
  · exact (continuous_const.sub continuous_id).div_const δ

private lemma trap_nonneg (a b δ x : ℝ) : 0 ≤ trap a b δ x := le_max_left _ _

private lemma trap_le_one (a b δ x : ℝ) : trap a b δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trap_eq_zero_of_le {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a - δ) :
    trap a b δ x = 0 := by
  unfold trap
  have h1 : (x - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans h1)
  exact max_eq_left h2

private lemma trap_eq_zero_of_ge {a b δ x : ℝ} (hδ : 0 < δ) (hx : b + δ ≤ x) :
    trap a b δ x = 0 := by
  unfold trap
  have h1 : ((b + δ) - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans h1)
  exact max_eq_left h2

private lemma trap_eq_one {a b δ x : ℝ} (hδ : 0 < δ) (hxa : a ≤ x) (hxb : x ≤ b) :
    trap a b δ x = 1 := by
  unfold trap
  have h1 : 1 ≤ (x - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ ((b + δ) - x) / δ := (one_le_div hδ).mpr (by linarith)
  have h3 : min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [h3]
  norm_num

private lemma trap_eq_left_ramp {a b δ x : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hx1 : a - δ ≤ x) (hx2 : x ≤ a) :
    trap a b δ x = (x - (a - δ)) / δ := by
  unfold trap
  have h0 : 0 ≤ (x - (a - δ)) / δ := div_nonneg (by linarith) hδ.le
  have h1 : (x - (a - δ)) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have h2 : 1 ≤ ((b + δ) - x) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_left (h1.trans h2), min_eq_right h1, max_eq_right h0]

private lemma trap_eq_right_ramp {a b δ x : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hx1 : b ≤ x) (hx2 : x ≤ b + δ) :
    trap a b δ x = ((b + δ) - x) / δ := by
  unfold trap
  have h0 : 0 ≤ ((b + δ) - x) / δ := div_nonneg (by linarith) hδ.le
  have h1 : ((b + δ) - x) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have h2 : 1 ≤ (x - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_right (h1.trans h2), min_eq_right h1, max_eq_right h0]

set_option maxHeartbeats 800000 in
private lemma integral_trap {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (h0 : 0 ≤ a - δ) (h1 : b + δ ≤ 1) :
    ∫ x in (0 : ℝ)..1, trap a b δ x = (b - a) + δ := by
  have hint : ∀ r s : ℝ, IntervalIntegrable (trap a b δ) volume r s := fun r s =>
    (trap_continuous a b δ).intervalIntegrable r s
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (a - δ)) (hint (a - δ) 1)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint (a - δ) a) (hint a 1)
  have hsp3 := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)
  have hsp4 := intervalIntegral.integral_add_adjacent_intervals (hint b (b + δ)) (hint (b + δ) 1)
  have hI1 : ∫ x in (0 : ℝ)..(a - δ), trap a b δ x = 0 := by
    have heq : ∫ x in (0 : ℝ)..(a - δ), trap a b δ x = ∫ _x in (0 : ℝ)..(a - δ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h0] at hx
      exact trap_eq_zero_of_le hδ hx.2
    rw [heq]; simp
  have hI2 : ∫ x in (a - δ)..a, trap a b δ x = δ / 2 := by
    have heq : ∫ x in (a - δ)..a, trap a b δ x = ∫ x in (a - δ)..a, (x - (a - δ)) / δ := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith : a - δ ≤ a)] at hx
      exact trap_eq_left_ramp hδ hab hx.1 hx.2
    rw [heq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => a - δ)
        (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hδ.ne']
    ring
  have hI3 : ∫ x in a..b, trap a b δ x = b - a := by
    have heq : ∫ x in a..b, trap a b δ x = ∫ _x in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab] at hx
      exact trap_eq_one hδ hx.1 hx.2
    rw [heq]
    simp
  have hI4 : ∫ x in b..(b + δ), trap a b δ x = δ / 2 := by
    have heq : ∫ x in b..(b + δ), trap a b δ x = ∫ x in b..(b + δ), ((b + δ) - x) / δ := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith : b ≤ b + δ)] at hx
      exact trap_eq_right_ramp hδ hab hx.1 hx.2
    rw [heq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun _ : ℝ => b + δ) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hδ.ne']
    ring
  have hI5 : ∫ x in (b + δ)..1, trap a b δ x = 0 := by
    have heq : ∫ x in (b + δ)..1, trap a b δ x = ∫ _x in (b + δ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h1] at hx
      exact trap_eq_zero_of_ge hδ hx.1
    rw [heq]; simp
  linarith

set_option maxHeartbeats 800000 in
private lemma weyl_trap_tendsto (x : ℕ → ℝ) (hw : ∀ m : ℤ, m ≠ 0 → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Complex.exp (((2 * Real.pi * ((m:ℝ) * x n) : ℝ) : ℂ) * Complex.I)) / (N : ℂ)) atTop (𝓝 0)) (s a b δ : ℝ)
    (hδ : 0 < δ) (hab : a ≤ b) (h0 : 0 ≤ a - δ) (h1 : b + δ ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ p ∈ Finset.Icc 1 N, trap a b δ (Int.fract (x p - s))) /
          (N : ℝ))
      Filter.atTop (nhds ((b - a) + δ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h01 : (trap a b δ 0 : ℂ) = (trap a b δ 1 : ℂ) := by
    rw [trap_eq_zero_of_le hδ h0, trap_eq_zero_of_ge hδ h1]
  have hcont_lift : Continuous (AddCircle.liftIco (1 : ℝ) 0 (fun x => (trap a b δ x : ℂ))) :=
    AddCircle.liftIco_zero_continuous h01
      ((Complex.continuous_ofReal.comp (trap_continuous a b δ)).continuousOn)
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨_, hcont_lift⟩
  have hF_eval : ∀ x : ℝ, F (x : AddCircle (1 : ℝ)) = (trap a b δ (Int.fract x) : ℂ) := by
    intro x
    have hcoe : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq]
      change -x + Int.fract x ∈ AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨-⌊x⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.fract]
      ring
    rw [hcoe]
    exact AddCircle.liftIco_zero_coe_apply (f := fun y : ℝ => (trap a b δ y : ℂ))
      ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hF_int : ∫ x in (0 : ℝ)..1, F (x : AddCircle (1 : ℝ)) = (((b - a) + δ : ℝ) : ℂ) := by
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp
    have heq : ∫ x in (0 : ℝ)..1, F (x : AddCircle (1 : ℝ)) =
        ∫ x in (0 : ℝ)..1, (trap a b δ x : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne1] with x hx hxmem
      rw [Set.uIoc_of_le zero_le_one] at hxmem
      have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxmem.1.le, lt_of_le_of_ne hxmem.2 hx⟩
      exact AddCircle.liftIco_zero_coe_apply (f := fun y : ℝ => (trap a b δ y : ℂ)) hxIco
    rw [heq, intervalIntegral.integral_ofReal, integral_trap hδ hab h0 h1]
  have hlimC := weyl_continuous_tendsto x hw s F
  rw [hF_int] at hlimC
  have hlimR := (Complex.continuous_re.tendsto _).comp hlimC
  simpa only [Complex.ofReal_re] using hlimR.congr fun N => by
    simp only [Function.comp_apply, hF_eval, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]

set_option maxHeartbeats 800000 in
lemma interior_lower (x : ℕ → ℝ) (hw : ∀ m : ℤ, m ≠ 0 → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Complex.exp (((2 * Real.pi * ((m:ℝ) * x n) : ℝ) : ℂ) * Complex.I)) / (N : ℂ)) atTop (𝓝 0)) (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, v - u - ε <
      (((Icc 1 N).filter (fun n => u ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ v)).card : ℝ) / (N : ℝ) := by
  let δ : ℝ := min (ε / 2) ((v - u) / 4)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hde : δ ≤ ε / 2 := min_le_left _ _
  have hdl : δ ≤ (v - u) / 4 := min_le_right _ _
  have hlim := weyl_trap_tendsto x hw 0 (u + δ) (v - δ) δ hd
    (by linarith) (by linarith) (by linarith)
  have hev : ∀ᶠ N : ℕ in atTop, v-u-ε <
      (∑ n ∈ Icc 1 N, trap (u+δ) (v-δ) δ (Int.fract (x n))) / (N : ℝ) := by
    have hl : v-u-ε < ((v-δ)-(u+δ))+δ := by linarith
    simpa only [sub_zero] using hlim.eventually (lt_mem_nhds hl)
  filter_upwards [hev] with N hN
  apply hN.trans_le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hm : u ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ v
  · simp only [hm]
    exact trap_le_one _ _ _ _
  · simp only [hm, ite_false]
    by_cases h : Int.fract (x n) ≤ u
    · rw [trap_eq_zero_of_le hd (by linarith)]
    · have h' : v ≤ Int.fract (x n) := by
        by_contra hh
        exact hm ⟨le_of_not_ge h, le_of_lt (lt_of_not_ge hh)⟩
      rw [trap_eq_zero_of_ge hd (by linarith)]

end WeylQual
end

-- Complementary intervals control both endpoints and singletons.
section
namespace WeylQual
open Filter Finset Topology
open scoped Classical

noncomputable def freq (x : ℕ → ℝ) (u v : ℝ) (N : ℕ) : ℝ :=
  (((Icc 1 N).filter (fun n => u ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ v)).card : ℝ) / (N : ℝ)

lemma freq_nonneg (x : ℕ → ℝ) (u v : ℝ) (N : ℕ) : 0 ≤ freq x u v N := by
  unfold freq
  positivity

lemma freq_mono (x : ℕ → ℝ) {u v a b : ℝ} (ha : u ≤ a) (hb : b ≤ v) (N : ℕ) :
    freq x a b N ≤ freq x u v N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast Finset.card_le_card (show (Icc 1 N).filter (fun n => a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b) ⊆
      (Icc 1 N).filter (fun n => u ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ v) from by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn, hna, hnb⟩
    exact Finset.mem_filter.mpr ⟨hn, ha.trans hna, hnb.trans hb⟩)

set_option maxHeartbeats 800000 in
lemma weak_lower (x : ℕ → ℝ) (hw : ∀ m : ℤ, m ≠ 0 → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Complex.exp (((2 * Real.pi * ((m:ℝ) * x n) : ℝ) : ℂ) * Complex.I)) / (N : ℂ)) atTop (𝓝 0)) (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, v-u-ε < freq x u v N := by
  by_cases h : v-u < ε
  · exact Eventually.of_forall fun N => lt_of_lt_of_le (by linarith) (freq_nonneg x u v N)
  · have hh : ε ≤ v-u := le_of_not_gt h
    have hl := interior_lower x hw (u+ε/4) (v-ε/4) (by linarith) (by linarith) (by linarith)
      (ε/4) (by linarith)
    filter_upwards [hl] with N hN
    have hm := freq_mono x (u := u) (v := v) (a := u+ε/4) (b := v-ε/4)
      (by linarith) (by linarith) N
    change (v-ε/4)-(u+ε/4)-ε/4 < freq x (u+ε/4) (v-ε/4) N at hN
    linarith

lemma freq_three (x : ℕ → ℝ) (u v δ : ℝ) (huv : u ≤ v) (hd : 0 < δ) (N : ℕ) (hN : 1 ≤ N) :
    freq x 0 (u-δ) N + freq x u v N + freq x (v+δ) 1 N ≤ 1 := by
  have hsum :
      (((Icc 1 N).filter (fun n => 0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ u-δ)).card : ℝ) +
      (((Icc 1 N).filter (fun n => u ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ v)).card : ℝ) +
      (((Icc 1 N).filter (fun n => v+δ ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ 1)).card : ℝ) ≤ (N : ℝ) := by
    simp only [← Finset.sum_boole]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        split_ifs <;> simp_all <;> linarith
      _ = (N : ℝ) := by simp [Nat.card_Icc]
  unfold freq
  rw [← add_div, ← add_div]
  exact (div_le_one (by exact_mod_cast hN : (0 : ℝ) < N)).mpr hsum

set_option maxHeartbeats 800000 in
theorem criterion (x : ℕ → ℝ) (hw : ∀ m : ℤ, m ≠ 0 → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Complex.exp (((2 * Real.pi * ((m:ℝ) * x n) : ℝ) : ℂ) * Complex.I)) / (N : ℂ)) atTop (𝓝 0)) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n => u ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ v)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (v-u)) := by
  change Tendsto (freq x u v) atTop (𝓝 (v-u))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo := weak_lower x hw u v hu hv ε hε
  have hleft := weak_lower x hw 0 (u-ε/4) (by norm_num) (by linarith) (ε/4) (by linarith)
  have hright := weak_lower x hw (v+ε/4) 1 (by linarith) (by norm_num) (ε/4) (by linarith)
  have hall : ∀ᶠ N : ℕ in atTop, dist (freq x u v N) (v-u) < ε := by
    filter_upwards [hlo, hleft, hright, eventually_ge_atTop (1 : ℕ)] with N hl ha hb hN
    have hs := freq_three x u v (ε/4) huv (by linarith) N hN
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hall
end WeylQual
end

-- Apply the difference argument to every nonzero Fourier frequency.
section
namespace WeylQual
open Filter Finset Topology Polynomial
open scoped Classical

variable (vd : ∀ (f : ℕ → ℂ), (∀ n, ‖f n‖ = 1) →
  (∀ a b : ℕ, a ≠ b → Tendsto (fun N : ℕ =>
    (∑ n ∈ Icc 1 N, f (n+a) * star (f (n+b))) / (N : ℂ)) atTop (𝓝 0)) →
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N : ℂ)) atTop (𝓝 0))

include vd in
lemma descend (k : ℕ) (hk : 1 ≤ k) (p : ℝ[X])
    (hi : Irrational (p.coeff k)) (hr : ∀ i : ℕ, k < i → ¬ Irrational (p.coeff i)) :
    cancelPoly p := by
  induction k, hk using Nat.le_induction generalizing p with
  | base => exact linear_case p hi hr
  | succ k hk ih =>
    apply vd (fun n => wave (p.eval (n:ℝ))) (fun _ => wave_norm _)
    intro a b hab
    obtain ⟨h₁,h₂⟩ := irr_diff p k hk hi hr a b hab
    have hc := ih _ h₁ h₂
    unfold cancelPoly at hc
    simpa only [eval_sub, taylor_eval, wave_sub, Nat.cast_add] using hc

include vd in
theorem equidist {k : ℕ} (a : Fin k → ℝ)
    (hir : ∃ j : Fin k, 1 ≤ j.val ∧ Irrational (a j)) (u v : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter (fun n : ℕ =>
        let y := ∑ j : Fin k, a j * (n:ℝ)^j.val
        u ≤ Int.fract y ∧ Int.fract y ≤ v)).card : ℝ) / (N:ℝ)) atTop (𝓝 (v-u)) := by
  apply criterion (fun n : ℕ => ∑ j : Fin k, a j * (n:ℝ)^j.val) _ u v hu huv hv
  intro m hm
  obtain ⟨j,hj,hij⟩ := hir
  let p := C (m:ℝ) * Polynomial.ofFn k a
  have hp : Irrational (p.coeff j.val) := by
    unfold p
    rw [coeff_C_mul, ofFn_coeff_eq_val_of_lt _ j.isLt]
    exact hij.intCast_mul hm
  obtain ⟨r,hr,hi,hq⟩ := choose_degree p j.val hj hp
  have hc := descend vd r hr p hi hq
  unfold cancelPoly p at hc
  simp only [eval_mul,eval_C,ofFn_eval] at hc
  exact hc

end WeylQual
end

end

theorem Conjectures.Goldbach.Weyl1916PolynomialEquidistributionModOne : (letI := Classical.propDecidable;
∀ k : ℕ, 1 ≤ k →
  ∀ coeffs : Fin (k + 1) → ℝ,
    (∃ j : Fin (k + 1), 1 ≤ j.val ∧ Irrational (coeffs j)) →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      Filter.Tendsto
        (fun N : ℕ =>
          ((((Finset.Icc 1 N).filter (fun n : ℕ =>
            let val : ℝ := Finset.sum Finset.univ (fun j : Fin (k + 1) =>
              coeffs j * ((n : ℝ) ^ j.val))
            u ≤ Int.fract val ∧ Int.fract val ≤ v)).card : ℝ) / (N : ℝ)))
        Filter.atTop (nhds (v - u))) := by
  classical
  intro k _ coeffs hir u v hu huv hv
  refine (WeylQual.equidist WeylQual.vdc coeffs hir u v hu huv hv).congr'
    (Filter.Eventually.of_forall fun N => ?_)
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (N : ℝ))
  ext n
  simp only [Finset.mem_filter]
