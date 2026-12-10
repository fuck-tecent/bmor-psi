import Mathlib
import Conjectures.Goldbach.KcOmegaWindowPoisson

namespace KcOmegaPoissonTvProof

private noncomputable def pois (lam : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ r / (Nat.factorial r : ℝ)

private lemma pois_nonneg {lam : ℝ} (hl : 0 ≤ lam) (r : ℕ) : 0 ≤ pois lam r := by
  unfold pois
  positivity

private lemma hasSum_pow_div_fact (lam : ℝ) :
    HasSum (fun r : ℕ => lam ^ r / (Nat.factorial r : ℝ)) (Real.exp lam) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) lam
  rw [← Real.exp_eq_exp_ℝ] at h
  refine h.congr_fun fun r => ?_
  simp [div_eq_mul_inv]

private lemma pois_hasSum_one (lam : ℝ) : HasSum (pois lam) 1 := by
  have h := (hasSum_pow_div_fact lam).mul_left (Real.exp (-lam))
  have h1 : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at h
  refine h.congr_fun fun r => ?_
  unfold pois
  ring

private lemma pois_summable (lam : ℝ) : Summable (pois lam) :=
  (pois_hasSum_one lam).summable

private lemma pois_hasSum_mean (lam : ℝ) :
    HasSum (fun r : ℕ => (r : ℝ) * pois lam r) lam := by
  have hshift : HasSum (fun k : ℕ => lam * pois lam k) lam := by
    simpa only [mul_one] using (pois_hasSum_one lam).mul_left lam
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hshift.congr_fun fun k => ?_
  unfold pois
  rw [Nat.factorial_succ]
  push_cast
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hk1]
  ring

private lemma pois_hasSum_fall2 (lam : ℝ) :
    HasSum (fun r : ℕ => (r : ℝ) * ((r : ℝ) - 1) * pois lam r) (lam ^ 2) := by
  have hshift : HasSum (fun k : ℕ => lam ^ 2 * pois lam k) (lam ^ 2) := by
    simpa only [mul_one] using (pois_hasSum_one lam).mul_left (lam ^ 2)
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, sub_self, mul_zero, add_zero, sub_zero]
  refine hshift.congr_fun fun k => ?_
  unfold pois
  rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hfac, hk1, hk2]
  ring

private lemma pois_hasSum_var (lam : ℝ) :
    HasSum (fun r : ℕ => ((r : ℝ) - lam) ^ 2 * pois lam r) lam := by
  have h1 := pois_hasSum_fall2 lam
  have h2 := (pois_hasSum_mean lam).mul_left (1 - 2 * lam)
  have h3 := (pois_hasSum_one lam).mul_left (lam ^ 2)
  have hsum := (h1.add h2).add h3
  have hval : lam ^ 2 + (1 - 2 * lam) * lam + lam ^ 2 * 1 = lam := by ring
  rw [hval] at hsum
  refine hsum.congr_fun fun r => ?_
  ring

private lemma pois_tail_chebyshev {lam K : ℝ} (hl : 0 < lam) (hK : 0 < K) :
    (∑' r : ℕ, if |(r : ℝ) - lam| ≤ K * Real.sqrt lam then 0 else pois lam r) ≤ 1 / K ^ 2 := by
  have hvar := pois_hasSum_var lam
  have hK2l : 0 < K ^ 2 * lam := by positivity
  have hdom : ∀ r : ℕ,
      (if |(r : ℝ) - lam| ≤ K * Real.sqrt lam then 0 else K ^ 2 * lam * pois lam r) ≤
        ((r : ℝ) - lam) ^ 2 * pois lam r := by
    intro r
    split_ifs with h
    · exact mul_nonneg (sq_nonneg _) (pois_nonneg hl.le r)
    · have hgt : K * Real.sqrt lam < |(r : ℝ) - lam| := lt_of_not_ge h
      have h1 : 0 ≤ K * Real.sqrt lam := by positivity
      have hsq_abs : (K * Real.sqrt lam) ^ 2 ≤ |(r : ℝ) - lam| ^ 2 := by nlinarith
      have hsq : K ^ 2 * lam ≤ ((r : ℝ) - lam) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hl.le, sq_abs] at hsq_abs
        exact hsq_abs
      exact mul_le_mul_of_nonneg_right hsq (pois_nonneg hl.le r)
  have hsum_tail : Summable (fun r : ℕ => if |(r : ℝ) - lam| ≤ K * Real.sqrt lam then 0 else pois lam r) := by
    refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) (pois_summable lam)
    · split_ifs
      · exact le_rfl
      · exact pois_nonneg hl.le r
    · split_ifs
      · exact pois_nonneg hl.le r
      · exact le_rfl
  have hmul : K ^ 2 * lam * (∑' r : ℕ, if |(r : ℝ) - lam| ≤ K * Real.sqrt lam then 0 else pois lam r) =
      ∑' r : ℕ, if |(r : ℝ) - lam| ≤ K * Real.sqrt lam then 0 else K ^ 2 * lam * pois lam r := by
    rw [← tsum_mul_left]
    congr 1
    ext r
    split_ifs <;> ring
  have hle : (∑' r : ℕ, if |(r : ℝ) - lam| ≤ K * Real.sqrt lam then 0 else K ^ 2 * lam * pois lam r) ≤ lam := by
    calc (∑' r : ℕ, if |(r : ℝ) - lam| ≤ K * Real.sqrt lam then 0 else K ^ 2 * lam * pois lam r)
        ≤ ∑' r : ℕ, ((r : ℝ) - lam) ^ 2 * pois lam r := by
          refine Summable.tsum_le_tsum hdom ?_ hvar.summable
          have hmul_sum := hsum_tail.mul_left (K ^ 2 * lam)
          refine hmul_sum.congr fun r => ?_
          split_ifs <;> ring
      _ = lam := hvar.tsum_eq
  rw [← hmul] at hle
  rw [le_div_iff₀ (pow_pos hK 2)]
  have hmul' : (∑' r : ℕ, if |(r : ℝ) - lam| ≤ K * Real.sqrt lam then 0 else pois lam r) * K ^ 2 * lam ≤ 1 * lam := by
    linarith
  exact le_of_mul_le_mul_right hmul' hl

private lemma two_pow_length_le_prod : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (two_pow_length_le_prod l fun p hp => h p (by simp [hp]))

private lemma cardFactors_le_self (n : ℕ) : ArithmeticFunction.cardFactors n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h2 : 2 ^ ArithmeticFunction.cardFactors n ≤ n := by
      have hprod := Nat.prod_primeFactorsList hn
      rw [ArithmeticFunction.cardFactors_apply]
      calc 2 ^ n.primeFactorsList.length
          ≤ n.primeFactorsList.prod :=
            two_pow_length_le_prod n.primeFactorsList fun p hp =>
              (Nat.prime_of_mem_primeFactorsList hp).two_le
        _ = n := hprod
    exact le_trans Nat.lt_two_pow_self.le h2

private lemma sum_pib_le_pi (b : ℤ) (x M : ℕ) :
    (∑ j ∈ Finset.range M,
      (((Finset.range (x + 1)).filter
        (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ)) ≤
      (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) := by
  norm_cast
  let f : ℕ → Finset ℕ := fun j =>
    (Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) f := by
    intro i _ j _ hij
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [f, Finset.mem_filter] at hpi hpj
    exact hij (hpi.2.2.symm.trans hpj.2.2)
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_biUnion, f, Finset.mem_filter] at hp ⊢
  obtain ⟨_, _, h1, h2, _⟩ := hp
  exact ⟨h1, h2⟩

private lemma scheffe_tv_bound
    (pib P : ℕ → ℝ) (inW : ℕ → Prop) [DecidablePred inW] (pi_x ε' tailB : ℝ)
    (hpi : 0 ≤ pi_x) (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1) (ht0 : 0 ≤ tailB)
    (hpib_nonneg : ∀ r, 0 ≤ pib r) (hpib_sum : Summable pib) (hpib_tot : (∑' r, pib r) ≤ pi_x)
    (hP_nonneg : ∀ r, 0 ≤ P r) (hP_one : HasSum P 1)
    (hP_tail : (∑' r, if inW r then 0 else P r) ≤ tailB)
    (hwin : ∀ r, inW r → |pib r - pi_x * P r| ≤ ε' * (pi_x * P r)) :
    (∑' r, |pib r - pi_x * P r|) ≤ (2 * ε' + 2 * tailB) * pi_x := by
  have hP_sum : Summable P := hP_one.summable
  have hP_in_sum : Summable (fun r => if inW r then P r else 0) :=
    Summable.of_nonneg_of_le (fun r => by by_cases h : inW r <;> simp [h, hP_nonneg r])
      (fun r => by by_cases h : inW r <;> simp [h, hP_nonneg r]) hP_sum
  have hP_out_sum : Summable (fun r => if inW r then 0 else P r) :=
    Summable.of_nonneg_of_le (fun r => by by_cases h : inW r <;> simp [h, hP_nonneg r])
      (fun r => by by_cases h : inW r <;> simp [h, hP_nonneg r]) hP_sum
  have hP_split : (∑' r, if inW r then P r else 0) + (∑' r, if inW r then 0 else P r) = 1 := by
    rw [← hP_in_sum.tsum_add hP_out_sum]
    have heq : (fun r => (if inW r then P r else 0) + (if inW r then 0 else P r)) = P := by
      ext r; by_cases h : inW r <;> simp [h]
    rw [heq, hP_one.tsum_eq]
  have hP_in_le : (∑' r, if inW r then P r else 0) ≤ 1 := by
    have h0 : 0 ≤ ∑' r, if inW r then 0 else P r :=
      tsum_nonneg fun r => by by_cases h : inW r <;> simp [h, hP_nonneg r]
    linarith
  have hP_in_ge : 1 - tailB ≤ ∑' r, if inW r then P r else 0 := by linarith
  have hpib_in_sum : Summable (fun r => if inW r then pib r else 0) :=
    Summable.of_nonneg_of_le (fun r => by by_cases h : inW r <;> simp [h, hpib_nonneg r])
      (fun r => by by_cases h : inW r <;> simp [h, hpib_nonneg r]) hpib_sum
  have hpib_out_sum : Summable (fun r => if inW r then 0 else pib r) :=
    Summable.of_nonneg_of_le (fun r => by by_cases h : inW r <;> simp [h, hpib_nonneg r])
      (fun r => by by_cases h : inW r <;> simp [h, hpib_nonneg r]) hpib_sum
  have hpib_split : (∑' r, if inW r then pib r else 0) + (∑' r, if inW r then 0 else pib r) =
      ∑' r, pib r := by
    rw [← hpib_in_sum.tsum_add hpib_out_sum]
    congr 1; ext r; by_cases h : inW r <;> simp [h]
  have hpib_in_ge : (1 - ε') * pi_x * (∑' r, if inW r then P r else 0) ≤
      ∑' r, if inW r then pib r else 0 := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun r => ?_) (hP_in_sum.mul_left ((1 - ε') * pi_x)) hpib_in_sum
    by_cases h : inW r
    · simp only [ite_eq_left h]
      have hab := abs_sub_le_iff.mp (hwin r h)
      linarith
    · simp [h]
  have hpib_out_le : (∑' r, if inW r then 0 else pib r) ≤ (ε' + tailB) * pi_x := by
    have h1 : (1 - ε') * (1 - tailB) * pi_x ≤ (1 - ε') * pi_x * (∑' r, if inW r then P r else 0) := by
      have h1e : 0 ≤ (1 - ε') * pi_x := mul_nonneg (by linarith) hpi
      have := mul_le_mul_of_nonneg_left hP_in_ge h1e
      linarith
    have h2 : (1 - ε' - tailB) * pi_x ≤ (1 - ε') * (1 - tailB) * pi_x := by
      have hterm : 0 ≤ ε' * tailB * pi_x := by positivity
      nlinarith
    linarith
  have hF_in_sum : Summable (fun r => if inW r then |pib r - pi_x * P r| else 0) :=
    Summable.of_nonneg_of_le
      (fun r => by by_cases h : inW r <;> simp [h, abs_nonneg])
      (fun r => by
        by_cases h : inW r
        · simp only [ite_eq_left h]
          have := hwin r h
          linarith
        · simp [h])
      (hP_in_sum.mul_left (ε' * pi_x))
  have hF_out_sum : Summable (fun r => if inW r then 0 else |pib r - pi_x * P r|) :=
    Summable.of_nonneg_of_le
      (fun r => by by_cases h : inW r <;> simp [h, abs_nonneg])
      (fun r => by
        by_cases h : inW r
        · simp [h]
        · simp only [ite_eq_right h]
          calc |pib r - pi_x * P r|
              ≤ |pib r| + |pi_x * P r| := abs_sub _ _
            _ = pib r + pi_x * P r := by
                rw [abs_of_nonneg (hpib_nonneg r), abs_of_nonneg (mul_nonneg hpi (hP_nonneg r))])
      (hpib_out_sum.add (hP_out_sum.mul_left pi_x))
  have hF_split : (∑' r, |pib r - pi_x * P r|) =
      (∑' r, if inW r then |pib r - pi_x * P r| else 0) +
      (∑' r, if inW r then 0 else |pib r - pi_x * P r|) := by
    rw [← hF_in_sum.tsum_add hF_out_sum]
    congr 1; ext r; by_cases h : inW r <;> simp [h]
  have hF_in_le : (∑' r, if inW r then |pib r - pi_x * P r| else 0) ≤ ε' * pi_x := by
    calc (∑' r, if inW r then |pib r - pi_x * P r| else 0)
        ≤ ∑' r, (ε' * pi_x) * (if inW r then P r else 0) := by
          refine Summable.tsum_le_tsum (fun r => ?_) hF_in_sum (hP_in_sum.mul_left (ε' * pi_x))
          by_cases h : inW r
          · simp only [ite_eq_left h]; linarith [hwin r h]
          · simp [h]
      _ = (ε' * pi_x) * (∑' r, if inW r then P r else 0) := tsum_mul_left
      _ ≤ (ε' * pi_x) * 1 := mul_le_mul_of_nonneg_left hP_in_le (mul_nonneg hε'0 hpi)
      _ = ε' * pi_x := mul_one _
  have hF_out_le : (∑' r, if inW r then 0 else |pib r - pi_x * P r|) ≤ (ε' + 2 * tailB) * pi_x := by
    calc (∑' r, if inW r then 0 else |pib r - pi_x * P r|)
        ≤ ∑' r, ((if inW r then 0 else pib r) + pi_x * (if inW r then 0 else P r)) := by
          refine Summable.tsum_le_tsum (fun r => ?_) hF_out_sum
            (hpib_out_sum.add (hP_out_sum.mul_left pi_x))
          by_cases h : inW r
          · simp [h]
          · simp only [ite_eq_right h]
            calc |pib r - pi_x * P r|
                ≤ |pib r| + |pi_x * P r| := abs_sub _ _
              _ = pib r + pi_x * P r := by
                  rw [abs_of_nonneg (hpib_nonneg r), abs_of_nonneg (mul_nonneg hpi (hP_nonneg r))]
      _ = (∑' r, if inW r then 0 else pib r) + pi_x * (∑' r, if inW r then 0 else P r) := by
          rw [hpib_out_sum.tsum_add (hP_out_sum.mul_left pi_x), tsum_mul_left]
      _ ≤ (ε' + tailB) * pi_x + pi_x * tailB := by gcongr
      _ = (ε' + 2 * tailB) * pi_x := by ring
  rw [hF_split]
  linarith

end KcOmegaPoissonTvProof

theorem Conjectures.Goldbach.KcOmegaPoissonTv : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℤ → ℕ := fun b => if Even b then 0 else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
    let pi : ℕ → ℕ := fun x => ((Finset.range (x+1)).filter Nat.Prime).card
    ∀ b : ℤ, b ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      let L2 : ℝ := Real.log (Real.log (x:ℝ))
      (∑' j : ℕ, if 1 + varpi b ≤ j then |(pib b j x : ℝ) - (pi x : ℝ) * Real.exp (-L2) * L2^(j - 1 - varpi b) / ((Nat.factorial (j - 1 - varpi b) : ℝ))| else 0) ≤ ε * (pi x : ℝ)) := by
  classical
  dsimp only
  intro b hb ε hε
  obtain ⟨_, _, hwin⟩ := Conjectures.Goldbach.KcOmegaWindowPoisson b hb
  let varpi : ℕ := if Even b then 0 else 1
  let v : ℕ := 1 + varpi
  let ε' : ℝ := min (ε / 4) (1 / 2)
  have hε' : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_le : ε' ≤ ε / 4 := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  let K : ℝ := max 1 (2 / Real.sqrt ε)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK2 : 1 / K ^ 2 ≤ ε / 4 := by
    have hKge : 2 / Real.sqrt ε ≤ K := le_max_right _ _
    have hsq : (2 / Real.sqrt ε) ^ 2 ≤ K ^ 2 := by
      have hpos : 0 ≤ 2 / Real.sqrt ε := by positivity
      nlinarith
    have hval : (2 / Real.sqrt ε) ^ 2 = 4 / ε := by
      rw [div_pow, Real.sq_sqrt hε.le]; norm_num
    rw [hval] at hsq
    rw [div_le_div_iff₀ (pow_pos hK 2) (by norm_num)]
    have h1 : 4 ≤ K ^ 2 * ε := (div_le_iff₀ hε).mp hsq
    linarith
  obtain ⟨x₁, hx₁⟩ := hwin K hK ε' hε'
  refine ⟨max x₁ 16, fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  let L2 : ℝ := Real.log (Real.log (x : ℝ))
  have hL2 : 0 < L2 := by
    have hx_gt : Real.exp (Real.exp 0) < (x : ℝ) := by
      rw [Real.exp_zero]
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hxR : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx16
      linarith
    have hlogx : Real.exp 0 < Real.log (x : ℝ) := by
      rw [Real.exp_zero] at hx_gt ⊢
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hx_gt
    exact Real.log_pos (by simpa [Real.exp_zero] using hlogx)
  let pi_x : ℝ := (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ)
  have hpi_nonneg : 0 ≤ pi_x := Nat.cast_nonneg _
  let pib_r : ℕ → ℝ := fun r =>
    (((Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + v)).card : ℝ)
  let P : ℕ → ℝ := KcOmegaPoissonTvProof.pois L2
  have hP_nonneg : ∀ r, 0 ≤ P r := KcOmegaPoissonTvProof.pois_nonneg hL2.le
  have hP_hasSum : HasSum P 1 := KcOmegaPoissonTvProof.pois_hasSum_one L2
  have hP_summable : Summable P := hP_hasSum.summable
  let inW : ℕ → Prop := fun r => |(r : ℝ) - L2| ≤ K * Real.sqrt L2
  -- Shift the tsum from j ≥ v to r : ℕ
  let F : ℕ → ℝ := fun r => |pib_r r - pi_x * P r|
  have hpib_summable : Summable pib_r := by
    refine summable_of_ne_finset_zero (s := Finset.range (x + b.natAbs + 2)) fun r hr => ?_
    simp only [Finset.mem_range, not_lt] at hr
    simp only [pib_r, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨_, hcf⟩
    have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hle1 := KcOmegaPoissonTvProof.cardFactors_le_self (Int.natAbs ((p : ℤ) - b))
    have hle2 : Int.natAbs ((p : ℤ) - b) ≤ p + b.natAbs := by
      have := Int.natAbs_sub_le (p : ℤ) b; simpa using this
    omega
  have hF_summable : Summable F := by
    refine Summable.of_nonneg_of_le (fun r => abs_nonneg _) (fun r => ?_)
      (hpib_summable.add (hP_summable.mul_left pi_x))
    calc F r = |pib_r r - pi_x * P r| := rfl
      _ ≤ |pib_r r| + |pi_x * P r| := abs_sub _ _
      _ = pib_r r + pi_x * P r := by
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (mul_nonneg hpi_nonneg (hP_nonneg r))]
  have hshift :
      (∑' j : ℕ, if 1 + varpi ≤ j then
        |(((Finset.range (x + 1)).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) -
          pi_x * Real.exp (-L2) * L2 ^ (j - 1 - varpi) / ((Nat.factorial (j - 1 - varpi) : ℝ))| else 0) =
      ∑' r : ℕ, F r := by
    have hhas : HasSum (fun j : ℕ =>
        if 1 + varpi ≤ j then
          |(((Finset.range (x + 1)).filter
            (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) -
            pi_x * Real.exp (-L2) * L2 ^ (j - 1 - varpi) / ((Nat.factorial (j - 1 - varpi) : ℝ))| else 0)
        (∑' r : ℕ, F r) := by
      rw [← hasSum_nat_add_iff' v]
      have hzero : ∑ j ∈ Finset.range v,
          (if 1 + varpi ≤ j then
            |(((Finset.range (x + 1)).filter
              (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) -
              pi_x * Real.exp (-L2) * L2 ^ (j - 1 - varpi) / ((Nat.factorial (j - 1 - varpi) : ℝ))| else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hlt : j < 1 + varpi := Finset.mem_range.mp hj
        rw [ite_eq_right (by omega)]
      rw [hzero, sub_zero]
      refine hF_summable.hasSum.congr_fun fun r => ?_
      rw [ite_eq_left (by omega : 1 + varpi ≤ r + v)]
      have hsub : r + v - 1 - varpi = r := by omega
      rw [hsub]
      simp only [F, pib_r, P, KcOmegaPoissonTvProof.pois]
      congr 2
      ring
    exact hhas.tsum_eq
  dsimp only [L2] at hshift ⊢
  change (∑' j : ℕ, if 1 + varpi ≤ j then
      |(((Finset.range (x + 1)).filter
        (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) -
        pi_x * Real.exp (-L2) * L2 ^ (j - 1 - varpi) / ((Nat.factorial (j - 1 - varpi) : ℝ))| else 0) ≤ ε * pi_x
  rw [hshift]
  have hpib_total_le : (∑' r : ℕ, pib_r r) ≤ pi_x := by
    let M := x + b.natAbs + 2
    have hts : (∑' r : ℕ, pib_r r) = ∑ r ∈ Finset.range M, pib_r r := by
      apply tsum_eq_sum
      intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      simp only [pib_r, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp ⟨_, hcf⟩
      have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hle1 := KcOmegaPoissonTvProof.cardFactors_le_self (Int.natAbs ((p : ℤ) - b))
      have hle2 : Int.natAbs ((p : ℤ) - b) ≤ p + b.natAbs := by
        have := Int.natAbs_sub_le (p : ℤ) b; simpa using this
      omega
    rw [hts]
    have hshift_sum : (∑ r ∈ Finset.range M, pib_r r) ≤
        ∑ j ∈ Finset.range (M + v),
          (((Finset.range (x + 1)).filter
            (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) := by
      have hbij : (∑ r ∈ Finset.range M, pib_r r) =
          ∑ j ∈ (Finset.range M).image (· + v),
            (((Finset.range (x + 1)).filter
              (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
    exact le_trans hshift_sum (KcOmegaPoissonTvProof.sum_pib_le_pi b x (M + v))
  have hwin_r : ∀ r : ℕ, inW r → |pib_r r - pi_x * P r| ≤ ε' * (pi_x * P r) := by
    intro r hr
    have h1v : 1 + (if Even b then 0 else 1) ≤ r + v := by dsimp [v, varpi]; omega
    have hwin_cond : |((r + v : ℕ) : ℝ) - 1 - ((if Even b then 0 else 1 : ℕ) : ℝ) - Real.log (Real.log (x : ℝ))| ≤
        K * Real.sqrt (Real.log (Real.log (x : ℝ))) := by
      have heq : ((r + v : ℕ) : ℝ) - 1 - ((if Even b then 0 else 1 : ℕ) : ℝ) = (r : ℝ) := by
        dsimp [v, varpi]; push_cast; ring
      rw [heq]
      exact hr
    have hcall := (hx₁ x hx1 (r + v) h1v hwin_cond).1
    have hsub : r + v - 1 - (if Even b then 0 else 1) = r := by dsimp [v, varpi]; omega
    have hMeq : pi_x * Real.exp (-L2) * L2 ^ r / (Nat.factorial r : ℝ) = pi_x * P r := by
      simp only [P, KcOmegaPoissonTvProof.pois]; ring
    dsimp only at hcall
    rw [hsub] at hcall
    simpa only [pib_r, pi_x, L2, hMeq] using hcall
  have hbound := KcOmegaPoissonTvProof.scheffe_tv_bound pib_r P inW pi_x ε' (1 / K ^ 2)
    hpi_nonneg hε'.le (by linarith) (by positivity)
    (fun _ => Nat.cast_nonneg _) hpib_summable hpib_total_le
    hP_nonneg hP_hasSum (KcOmegaPoissonTvProof.pois_tail_chebyshev hL2 hK) hwin_r
  have hfinal : (2 * ε' + 2 * (1 / K ^ 2)) * pi_x ≤ ε * pi_x := by
    apply mul_le_mul_of_nonneg_right _ hpi_nonneg
    linarith
  exact le_trans hbound hfinal
