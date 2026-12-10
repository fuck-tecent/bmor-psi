import Mathlib

theorem Conjectures.Goldbach.QuadraticFieldsCentralPrivateLogFloor : (by
  classical
  exact
    let C := fun N : ℕ => (Finset.range N).filter (fun p => p.Prime ∧ N<3*p ∧ 3*p<2*N ∧ ¬p∣N)
    let D := fun (N p : ℕ) => p*(N-p)
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, 10≤N₀ ∧ ∀ N≥N₀, Even N →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) →
      ∀ M : ℕ, 0<M →
        (∀ q ∈ C N, ∀ p ∈ (D N q).primeFactors, Odd ((D N q).factorization p) → p∣M) →
          (1/3-ε)*(N : ℝ) ≤ Real.log (M : ℝ)) := by
  classical
  intro C D ε hε
  have asymp (a : ℝ) (ha : 0 < a) :
      Filter.Tendsto (fun x : ℝ => Chebyshev.theta (a*x)/(a*x)) Filter.atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)
  have hi : ∀ᶠ x : ℝ in Filter.atTop, 1-ε < Chebyshev.theta (2/3*x)/(2/3*x) :=
    (asymp (2/3) (by norm_num)).eventually (isOpen_Ioi.mem_nhds (show 1-ε < 1 by linarith))
  have lo : ∀ᶠ x : ℝ in Filter.atTop, Chebyshev.theta (1/3*x)/(1/3*x) < 1+ε :=
    (asymp (1/3) (by norm_num)).eventually (isOpen_Iio.mem_nhds (show 1 < 1+ε by linarith))
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually (hi.and lo))
  refine ⟨max 10 B, le_max_left _ _, ?_⟩
  intro N hN _ hmiss M hM h
  have hn : 10 ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨h1,h2⟩ := hB N (le_trans (le_max_right _ _) hN)
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1' := (lt_div_iff₀ (by positivity : 0 < (2/3:ℝ)*N)).mp h1
  have h2' := (div_lt_iff₀ (by positivity : 0 < (1/3:ℝ)*N)).mp h2
  let primes (x : ℝ) := (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime
  let U := primes ((2/3:ℝ)*N)
  let L := primes ((1/3:ℝ)*N)
  have sub : L ⊆ U := by
    intro p hp
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2.trans (Nat.floor_le_floor (by linarith : (1/3:ℝ)*N ≤ 2/3*N))⟩, hp⟩
  have inc : U \ L ⊆ M.primeFactors := by
    intro p hp
    obtain ⟨hu,hl⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hu
    have hr := (Nat.le_floor_iff (by positivity : 0 ≤ (2/3:ℝ)*N)).mp (Finset.mem_Icc.mp hm).2
    have left : N < 3*p := by
      by_contra! hh
      apply hl
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff (by positivity : 0 ≤ (1/3:ℝ)*N)).mpr ?_⟩, hp⟩
      exact_mod_cast (show (p:ℝ) ≤ 1/3*(N:ℝ) by linarith [show (3:ℝ)*p ≤ N by exact_mod_cast hh])
    have right : 3*p ≤ 2*N := by exact_mod_cast (show (3:ℝ)*p ≤ 2*N by linarith)
    have strict : 3*p < 2*N := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    have pn : p < N := by omega
    have nd : ¬ p ∣ N := by
      rintro ⟨k,hk⟩
      have hk2 : k = 2 := by
        have pp := hp.pos
        by_contra hh
        rcases Nat.lt_or_gt_of_ne hh with less | more
        · have := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
          simp at this
          omega
        · have := Nat.mul_le_mul_left p (show 3 ≤ k by omega)
          omega
      apply hmiss
      exact ⟨p,p,hp,hp,by rw [hk,hk2]; omega⟩
    have diff : ¬ p ∣ N-p := fun hd => nd (by simpa [Nat.add_sub_of_le pn.le, Nat.sub_add_cancel pn.le] using dvd_add hd (dvd_refl p))
    have hnz : N-p ≠ 0 := by omega
    have hpC : p ∈ C N := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr pn,hp,left,strict,nd⟩
    have fac : (D N p).factorization p = 1 := by
      change (p*(N-p)).factorization p = 1
      rw [Nat.factorization_mul hp.ne_zero hnz, Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd diff, add_zero]
    have mem : p ∈ (D N p).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, mul_ne_zero hp.ne_zero hnz⟩
    exact Nat.mem_primeFactors.mpr ⟨hp,h p hpC p mem (by rw [fac]; decide),hM.ne'⟩
  have logbound : (∑ p ∈ U \ L, Real.log (p:ℝ)) ≤ Real.log (M:ℝ) := by
    have hd := (Finset.prod_dvd_prod_of_subset (U \ L) M.primeFactors id inc).trans (Nat.prod_primeFactors_dvd M)
    have prodpos : 0 < ∏ p ∈ U \ L, p := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (inc hp)).pos)
    have hh := Real.log_le_log (by exact_mod_cast prodpos : 0 < ((∏ p ∈ U \ L, p : ℕ) : ℝ))
      (by exact_mod_cast Nat.le_of_dvd hM hd : ((∏ p ∈ U \ L, p : ℕ) : ℝ) ≤ M)
    rwa [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors (inc hp)).ne_zero)] at hh
  have split := Finset.sum_sdiff sub (f := fun p : ℕ => Real.log (p:ℝ))
  change (∑ p ∈ U \ L, Real.log (p:ℝ)) + (∑ p ∈ L, Real.log (p:ℝ)) = ∑ p ∈ U, Real.log (p:ℝ) at split
  have eqU : Chebyshev.theta ((2/3:ℝ)*N) = ∑ p ∈ U, Real.log (p:ℝ) := Chebyshev.theta_eq_sum_Icc _
  have eqL : Chebyshev.theta ((1/3:ℝ)*N) = ∑ p ∈ L, Real.log (p:ℝ) := Chebyshev.theta_eq_sum_Icc _
  rw [eqU] at h1'
  rw [eqL] at h2'
  linarith

