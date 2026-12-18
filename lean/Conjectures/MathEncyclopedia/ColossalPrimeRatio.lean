import Mathlib
import Conjectures.MathEncyclopedia.AlaogluRationalPrimePowers

-- Rational prime powers from The-Little-Bee (4683ef92a80c786cc7045433fab935d3bc066a7f).
-- Imported from the verified project module.

private noncomputable def bee_score (x : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1+x)

private def bee_best (x : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 < k → bee_score x k ≤ bee_score x n

private def bee_ca (n : ℕ) : Prop :=
  1 < n ∧ ∃ x : ℝ, 0 < x ∧ bee_best x n

private theorem bee_score_nonneg (x : ℝ) (k : ℕ) : 0 ≤ bee_score x k :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem bee_score_cont {k : ℕ} (hk : 1 < k) :
    Continuous (fun x => bee_score x k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  exact continuous_const.div ((Real.continuous_const_rpow hk'.ne').comp
    (continuous_const.add continuous_id)) (fun _ => (Real.rpow_pos_of_pos hk' _).ne')

private theorem bee_score_shift (x y : ℝ) {k : ℕ} (hk : 1 < k) :
    bee_score x k = bee_score y k * (k : ℝ) ^ (y - x) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  apply (div_eq_iff (Real.rpow_pos_of_pos hk' (y - x)).ne').mp
  unfold bee_score
  rw [← div_mul_eq_div_div, ← Real.rpow_add hk', add_assoc, add_comm x (y - x),
    sub_add_cancel]

/- A score comparison with a smaller argument persists when the exponent decreases. -/
private theorem bee_score_down {x y : ℝ} {k m : ℕ} (hxy : x ≤ y)
    (hk : 1 < k) (hkm : k ≤ m) (h : bee_score y k ≤ bee_score y m) :
    bee_score x k ≤ bee_score x m := by
  rw [bee_score_shift x y hk, bee_score_shift x y (hk.trans_le hkm)]
  exact mul_le_mul h (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkm)
    (sub_nonneg.mpr hxy)) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (bee_score_nonneg _ _)

/- The reverse comparison persists when the exponent increases. -/
private theorem bee_score_up {x y : ℝ} {n k : ℕ} (hxy : x ≤ y)
    (hn : 1 < n) (hnk : n ≤ k) (h : bee_score x k ≤ bee_score x n) :
    bee_score y k ≤ bee_score y n := by
  rw [bee_score_shift x y (hn.trans_le hnk), bee_score_shift x y hn] at h
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (hn.trans_le hnk)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hk' (y - x))
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnk) (sub_nonneg.mpr hxy))
    (bee_score_nonneg _ _))

/- At a crossing of adjacent maximizers, neither outside tail can improve on
   the common value. A better point in the finite middle interval would
   therefore be a new maximizer strictly between the two. -/
private theorem bee_tie {m n : ℕ} (hmn : m < n) (hm : bee_ca m) (hn : bee_ca n)
    (gap : ∀ k : ℕ, m < k → k < n → ¬ bee_ca k) :
    ∃ x : ℝ, 0 < x ∧ bee_best x m ∧ bee_best x n := by
  obtain ⟨hm', a, ha, hma⟩ := hm
  obtain ⟨hn', b, hb, hnb⟩ := hn
  rcases le_total a b with hab | hba
  · exact ⟨a, ha, hma, fun k hk =>
      (hma k hk).trans (bee_score_down hab hm' hmn.le (hnb m hm'))⟩
  have hc := (bee_score_cont hm').sub (bee_score_cont hn')
  obtain ⟨x, ⟨hbx, hxa⟩, hx⟩ := intermediate_value_Icc hba hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (bee_score b m - bee_score b n) (bee_score a m - bee_score a n)
      from ⟨sub_nonpos.mpr (hnb m hm'), sub_nonneg.mpr (hma n hn')⟩)
  have ht : bee_score x m = bee_score x n := sub_eq_zero.mp hx
  have hxpos := hb.trans_le hbx
  have hmem : m ∈ Finset.Icc m n := Finset.mem_Icc.mpr ⟨le_rfl, hmn.le⟩
  obtain ⟨j, hj, hjmax⟩ := (Finset.Icc m n).exists_max_image (bee_score x) ⟨m, hmem⟩
  have hjbest : bee_best x j := by
    intro k hk
    rcases le_total k m with hkm | hmk
    · exact (bee_score_down hxa hk hkm (hma k hk)).trans (hjmax m hmem)
    rcases le_total n k with hnk | hkn
    · exact (bee_score_up hbx hn' hnk (hnb k hk)).trans
        (hjmax n (Finset.mem_Icc.mpr ⟨hmn.le, le_rfl⟩))
    exact hjmax k (Finset.mem_Icc.mpr ⟨hmk, hkn⟩)
  obtain ⟨hmj, hjn⟩ := Finset.mem_Icc.mp hj
  have htop : bee_score x j = bee_score x m := by
    rcases hmj.eq_or_lt with rfl | hmj'
    · rfl
    rcases hjn.eq_or_lt with rfl | hjn'
    · exact ht.symm
    exact (gap j hmj' hjn' ⟨hm'.trans_le hmj, x, hxpos, hjbest⟩).elim
  exact ⟨x, hxpos, fun k hk => (hjbest k hk).trans_eq htop,
    fun k hk => (hjbest k hk).trans_eq (htop.trans ht)⟩

open ArithmeticFunction

private theorem bee_score_pos {x : ℝ} {n : ℕ} (hn : 1 < n) : 0 < bee_score x n := by
  have h : 0 < sigma 1 n := sigma_pos_iff.mpr (by omega)
  unfold bee_score
  positivity

private theorem bee_score_prime {x : ℝ} {p : ℕ} (hp : p.Prime) :
    bee_score x p = (((p : ℝ)+1) / (p : ℝ)) / (p : ℝ)^x := by
  have hs : sigma 1 p = p + 1 := by
    simpa using (sigma_one_apply_prime_pow (i := 1) hp).trans geom_sum_two
  unfold bee_score
  rw [hs, Real.rpow_add (by exact_mod_cast hp.pos), Real.rpow_one, div_div]
  push_cast
  rfl

private theorem bee_prime_best {x : ℝ} {p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hb : bee_best x p) : p = 2 := by
  have hn := hp.two_le
  by_contra h
  have hp' : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have hpos : 0 < (p : ℝ) := by linarith
  have hq : ((p : ℝ)+1) / (p : ℝ) < ((2 : ℝ)+1) / (2 : ℝ) := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  have hpow : (2 : ℝ)^x ≤ (p : ℝ)^x := Real.rpow_le_rpow (by norm_num) hp'.le hx.le
  apply (not_lt_of_ge (hb 2 (by decide)))
  rw [bee_score_prime hp, bee_score_prime Nat.prime_two]
  push_cast
  exact (div_lt_div_of_pos_right hq (by positivity : 0 < (p : ℝ)^x)).trans_le
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)

private noncomputable def bee_gain (p n : ℕ) : ℝ :=
  (p : ℝ) + 1 / (sigma 1 (p ^ n.factorization p) : ℝ)

private theorem bee_gain_pos {p : ℕ} (hp : p.Prime) (r : ℕ) :
    0 < (sigma 1 (p^r) : ℝ) := by
  exact_mod_cast sigma_pos 1 _ (pow_ne_zero r hp.ne_zero)

private theorem bee_gain_anti {p m k : ℕ} (hp : p.Prime)
    (h : m.factorization p ≤ k.factorization p) : bee_gain p k ≤ bee_gain p m := by
  have hs : sigma 1 (p ^ m.factorization p) ≤ sigma 1 (p ^ k.factorization p) := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ h)) (fun _ _ _ => Nat.zero_le _)
  exact add_le_add_right (one_div_le_one_div_of_le (bee_gain_pos hp _) (by exact_mod_cast hs)) _

private theorem bee_gain_upper {p : ℕ} (hp : p.Prime) (m : ℕ) :
    bee_gain p m < (p : ℝ) ^ (2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ sigma 1 (p ^ m.factorization p) := by
    exact_mod_cast (show 1 ≤ sigma 1 (p ^ m.factorization p) from
      sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1
  unfold bee_gain
  rw [Real.rpow_two]
  rw [div_one] at h
  nlinarith [sq_nonneg ((p : ℝ)-2)]

private theorem bee_gain_rat {p m : ℕ} : ∃ r : ℚ, bee_gain p m = r := by
  refine ⟨(p : ℚ) + 1 / (sigma 1 (p ^ m.factorization p) : ℚ), ?_⟩
  unfold bee_gain
  push_cast
  rfl

private theorem bee_scale {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (x : ℝ) :
    bee_score x (p*n) * (p : ℝ)^(1+x) = bee_score x n * bee_gain p n := by
  let r := n.factorization p
  let v := n / p^r
  have hnv : p^r * v = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcp : p.Coprime v := Nat.coprime_ordCompl hp hn.ne'
  have h1 : sigma 1 n = sigma 1 (p^r) * sigma 1 v :=
    hnv ▸ isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_left r)
  have h2 : sigma 1 (p*n) = (p * sigma 1 (p^r) + 1) * sigma 1 v := by
    have e : p*n = p^(r+1) * v := by rw [pow_succ', mul_assoc, hnv]
    rw [e, isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_left (r+1)),
      sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, geom_sum_succ]
  change ((sigma 1 (p*n) : ℝ) / ((p*n : ℕ) : ℝ) ^ (1+x)) * (p : ℝ) ^ (1+x) =
    ((sigma 1 n : ℝ) / (n : ℝ) ^ (1+x)) * ((p : ℝ) + 1 / (sigma 1 (p^r) : ℝ))
  rw [h2, h1, Nat.cast_mul p n, Real.mul_rpow (by positivity) (by positivity)]
  push_cast
  have hs := bee_gain_pos hp r
  have hpn : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  field_simp

/- The optimum comparison in both directions squeezes p^(1+x) between
   two marginal gains. Their monotonicity forces equality at both ends. -/
private theorem bee_exchange {x : ℝ} {p m n : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hn : 1 < n) (hnp : ¬ n.Prime) (hbm : bee_best x m) (hbn : bee_best x n)
    (h : m.factorization p < n.factorization p) :
    (p : ℝ)^(1+x) = bee_gain p m ∧ bee_best x (p*m) := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  obtain ⟨k, rfl⟩ := (hp.dvd_iff_one_le_factorization hn0.ne').mpr (by omega)
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left hn0
  have hk : 1 < k := by
    by_contra hn'
    have he : k = 1 := by omega
    exact hnp (by rw [he, mul_one]; exact hp)
  have hkm : m.factorization p ≤ k.factorization p := by
    rw [Nat.factorization_mul hp.ne_zero hk0.ne', Finsupp.add_apply, hp.factorization_self] at h
    omega
  have hpp : 0 < (p : ℝ)^(1+x) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have h₁ : bee_gain p m ≤ (p : ℝ)^(1+x) := by
    apply le_of_mul_le_mul_left _ (bee_score_pos (x := x) hm)
    rw [← bee_scale hp hm0]
    exact mul_le_mul_of_nonneg_right (hbm _ (one_lt_mul_of_lt_of_le hp.one_lt hm.le)) hpp.le
  have h₂ : (p : ℝ)^(1+x) ≤ bee_gain p k := by
    apply le_of_mul_le_mul_left _ (bee_score_pos (x := x) hk)
    rw [← bee_scale hp hk0]
    exact mul_le_mul_of_nonneg_right (hbn _ hk) hpp.le
  have he := (h₂.trans (bee_gain_anti hp hkm)).antisymm h₁
  refine ⟨he, ?_⟩
  have he' : bee_score x (p*m) = bee_score x m := by
    apply mul_right_cancel₀ hpp.ne'
    rw [bee_scale hp hm0, he]
  intro l hl
  rw [he']
  exact hbm l hl

/- Adjacent maximizers tie at some exponent. A prime with strictly greater
   multiplicity at the upper maximizer can therefore be added to the lower
   one at no cost. No other prime can change in the reverse direction:
   two rational marginal gains would force the exponent to be an integer. -/
private theorem bee_colossal_from_alaoglu
    (alaoglu : (by
  classical
  exact
    ∀ (p q : ℕ) (x : ℝ), p.Prime → q.Prime → p ≠ q → (∃ r : ℚ, (p : ℝ)^x = r) → (∃ s : ℚ, (q : ℝ)^x = s) → ∃ k : ℤ, x = k)) : (by
  classical
  exact
    let A := fun n : ℕ => 1 < n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
     (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1+ε) ≤ (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1+ε)
    ∀ m n : ℕ, (m < n ∧ A m ∧ A n ∧ ∀ k : ℕ, m < k → k < n → ¬ A k) →
     ∃ p : ℕ, p.Prime ∧ n = p * m) := by
  change ∀ m n : ℕ, (m < n ∧ bee_ca m ∧ bee_ca n ∧
    ∀ k : ℕ, m < k → k < n → ¬ bee_ca k) → ∃ p : ℕ, p.Prime ∧ n = p * m
  rintro m n ⟨hmn, hm, hn, gap⟩
  obtain ⟨x, hx, hbm, hbn⟩ := bee_tie hmn hm hn gap
  have hm1 := hm.1
  have hn1 := hn.1
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hnp : ¬ n.Prime := fun h => by
    have := bee_prime_best hx h hbn
    omega
  obtain ⟨p, hp⟩ := Nat.exists_factorization_lt_of_lt hm0.ne' hmn
  have hpr : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime n h] at hp
    omega
  obtain ⟨he, hb⟩ := bee_exchange hpr hm1 hn1 hnp hbm hbn hp
  have hmp : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hpr.one_lt hm0
  have hle : n ≤ p*m := le_of_not_gt fun h =>
    gap _ hmp h ⟨hm1.trans hmp, x, hx, hb⟩
  refine ⟨p, hpr, hle.antisymm ?_⟩
  -- The optimization excludes the competitor 1. If m itself is prime,
  -- m must be 2, so the complementary factor at n already suffices.
  by_cases hmp' : m.Prime
  · have hm2 := bee_prime_best hx hmp' hbm
    obtain ⟨k, hk⟩ := (hpr.dvd_iff_one_le_factorization hn0.ne').mpr (by omega)
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by rwa [← hk])
    have hk1 : k ≠ 1 := fun e => hnp (by rw [hk, e, mul_one]; exact hpr)
    rw [hk, hm2]
    exact Nat.mul_le_mul_left _ (by omega)
  -- In all other cases the increase at p and the absence of any decrease
  -- show that p*m divides n.
  apply Nat.le_of_dvd hn0
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hpr.ne_zero hm0.ne') hn0.ne').mp
  intro q hq
  rw [Nat.factorization_mul hpr.ne_zero hm0.ne', Finsupp.add_apply]
  by_cases hpq : p = q
  · subst q
    rw [hpr.factorization_self]
    omega
  have hz : p.factorization q = 0 := by
    rw [hpr.factorization, Finsupp.single_eq_of_ne (Ne.symm hpq)]
  rw [hz, zero_add]
  by_contra! hq'
  obtain ⟨he', _⟩ := bee_exchange hq hn1 hm1 hmp' hbn hbm hq'
  have rp : ∃ r : ℚ, (p : ℝ)^(1+x) = r := he.symm ▸ bee_gain_rat (p := p) (m := m)
  have rq : ∃ r : ℚ, (q : ℝ)^(1+x) = r := he'.symm ▸ bee_gain_rat (p := q) (m := n)
  obtain ⟨k, hk⟩ := alaoglu p q (1+x) hpr hq hpq rp rq
  have hlt : 1 + x < 2 :=
    (Real.rpow_lt_rpow_left_iff (by exact_mod_cast hpr.one_lt : (1 : ℝ) < p)).mp
      (he.trans_lt (bee_gain_upper hpr m))
  have hlo : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < k by linarith)
  have hhi : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith)
  omega

theorem Conjectures.MathEncyclopedia.ColossalPrimeRatio : (by
  classical
  exact
    let A := fun n : ℕ => 1 < n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
     (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1+ε) ≤ (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1+ε)
    ∀ m n : ℕ, (m < n ∧ A m ∧ A n ∧ ∀ k : ℕ, m < k → k < n → ¬ A k) →
     ∃ p : ℕ, p.Prime ∧ n = p * m) := by
  exact bee_colossal_from_alaoglu Conjectures.MathEncyclopedia.AlaogluRationalPrimePowers
