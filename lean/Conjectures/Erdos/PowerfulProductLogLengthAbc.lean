import Mathlib

private lemma termDvd {n k i p : ℕ} (hi : i ∈ Finset.Icc 1 k) (hp : p.Prime)
    (hpi : p ∣ n + i)
    (hall : p ^ 2 ∣ ∏ j ∈ Finset.Icc 1 k, (n + j)) :
    p ^ 2 ∣ primorial k * (n + i) := by
  by_cases h : p ≤ k
  · rw [sq]
    exact mul_dvd_mul (hp.dvd_primorial_iff.mpr h) hpi
  have hcop : p.Coprime (∏ j ∈ (Finset.Icc 1 k).erase i, (n + j)) := by
    apply Nat.Coprime.prod_right
    intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    rw [Finset.mem_Icc] at hi hj
    apply hp.coprime_iff_not_dvd.mpr
    intro hpj
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · have := Nat.le_of_dvd (by omega : 0 < n+i-(n+j)) (Nat.dvd_sub hpi hpj)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < n+j-(n+i)) (Nat.dvd_sub hpj hpi)
      omega
  rw [← Finset.prod_erase_mul _ (fun j => n+j) hi] at hall
  exact dvd_mul_of_dvd_right ((hcop.pow_left 2).dvd_of_dvd_mul_left hall) _

private lemma initialRad {n k z : ℕ} (hk : 3 ≤ k)
    (hpw : ∀ p : ℕ, p.Prime → p ∣ ∏ j ∈ Finset.Icc 1 k, (n+j) →
        p^2 ∣ ∏ j ∈ Finset.Icc 1 k, (n+j))
    (hz : z = ((n+1)*(n+3)) * (n+2)^2) :
    (z.primeFactors.prod (fun p => p))^2 ≤ primorial k * (n+2)^3 := by
  have hdiv : (z.primeFactors.prod (fun p => p))^2 ∣ primorial k * ((n+1)*(n+3)*(n+2)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_of_isRelPrime ?_ ?_
    · intro p hp q hq h
      exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes 2 2
        (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) h)
    · intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      have ht : ∀ i ∈ Finset.Icc 1 k, p ∣ n+i → p^2 ∣ primorial k * (n+i) := by
        intro i hi hd
        exact termDvd hi h hd (hpw p h (hd.trans (Finset.dvd_prod_of_mem (fun j => n+j) hi)))
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [hz] at hd
      apply dvd_trans _ (dvd_refl _)
      rcases h.dvd_mul.mp hd with h1|h1
      · rcases h.dvd_mul.mp h1 with h2|h2
        · exact (ht 1 (by simp; omega) h2).trans (mul_dvd_mul_left _
            (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
        · exact (ht 3 (by simp [hk]) h2).trans (mul_dvd_mul_left _
            (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
      · exact (ht 2 (by simp; omega) (h.dvd_of_dvd_pow h1)).trans
          (mul_dvd_mul_left _ (dvd_mul_left _ _))
  refine (Nat.le_of_dvd (Nat.mul_pos (primorial_pos k) (by positivity)) hdiv).trans ?_
  apply Nat.mul_le_mul_left
  nlinarith

open Filter Real

theorem Conjectures.Erdos.PowerfulProductLogLengthAbc : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    let powerful := fun n : ℕ => ∀ p : ℕ, Nat.Prime p → p ∣ n → p^2 ∣ n

    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 3 ≤ k →
      powerful (∏ i ∈ Finset.Icc 1 k, (n+i)) →
        (1-ε) * Real.log n ≤ k) := by
  intro rad habc powerful ε he
  let δ := min ε (1/2)
  have hδ : 0 < δ := lt_min he (by norm_num)
  have hδe : δ ≤ ε := min_le_left _ _
  have hδ1 : 0 < 1 - δ := by have : δ ≤ 1/2 := min_le_right _ _; linarith
  obtain ⟨C,hC,abc⟩ := habc (δ/16) (by positivity)
  have hlim : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((Chebyshev.tendsto_theta_div_atTop.comp (hlim.const_mul_atTop hδ1)).eventually
      (gt_mem_nhds (show 1 < 1 + δ/4 by linarith)) |>.and
     ((hlim.const_mul_atTop (show 0 < δ / 4 by positivity)).eventually
       (eventually_gt_atTop (2 * log C))))
  refine ⟨N + 2, ?_⟩
  intro n hn k hk hpw
  let m := n + 2
  let x := (n+1)*(n+3)
  have hx : 0 < x := by unfold x; positivity
  have hm : 1 < m := by unfold m; omega
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hl := log_pos hm'
  have hx1 : x + 1 = m^2 := by unfold m x; ring
  let z := x*1*(x+1)
  have hz : z = ((n+1)*(n+3))*(n+2)^2 := by unfold z; rw [hx1, mul_one]
  have hr : 0 < rad z := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hr' : 0 < (rad z : ℝ) := by exact_mod_cast hr
  have hr2 : (rad z : ℝ)^2 ≤ (primorial k : ℝ) * (m : ℝ)^3 := by
    exact_mod_cast initialRad hk hpw hz
  have hlog := log_le_log (by positivity) hr2
  rw [log_pow, log_mul (by exact_mod_cast primorial_ne_zero k) (by positivity), log_pow,
    ← show Chebyshev.theta k = log (primorial k) by
      rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]] at hlog
  norm_num at hlog
  have ha : (m : ℝ)^2 ≤ C * (rad z : ℝ)^(1+δ/16) := by
    rw [← Nat.cast_pow, ← hx1]
    exact abc x 1 hx Nat.one_pos (Nat.coprime_one_right _)
  have ha' := log_le_log (by positivity) ha
  rw [log_pow,log_mul hC.ne' (by positivity),log_rpow hr'] at ha'
  norm_num at ha'
  by_contra! hsmall
  have hkm : (k : ℝ) ≤ (1-δ)*log m := by
    have hn' : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast Nat.le_add_right n 2
    exact hsmall.le.trans ((mul_le_mul_of_nonneg_right
      (sub_le_sub_left hδe 1) (log_pos hn').le).trans
      (mul_le_mul_of_nonneg_left (log_le_log (by linarith) hnm) hδ1.le))
  obtain ⟨ht,hcc⟩ := hN m (by unfold m; omega)
  change Chebyshev.theta ((1-δ)*log m) / ((1-δ)*log m) < 1+δ/4 at ht
  change 2 * log C < δ / 4 * log m at hcc
  have ht' := (Chebyshev.theta_mono hkm).trans_lt
    ((div_lt_iff₀ (mul_pos hδ1 hl)).mp ht)
  have hδl := mul_pos hδ hl
  have hrl : log (rad z) ≤ 2*log m := by
    nlinarith [mul_nonneg (sq_nonneg δ) hl.le]
  nlinarith [mul_nonneg (sq_nonneg δ) hl.le, mul_le_mul_of_nonneg_left hrl hδ.le]
