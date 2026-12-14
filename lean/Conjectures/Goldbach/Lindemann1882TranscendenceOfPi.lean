import Mathlib

namespace LindemannPi

open Polynomial

/-- The symmetric polynomial `∑_S g(∑_{j∈S} X_j)`. -/
noncomputable def Qpoly (d : ℕ) (g : ℤ[X]) : MvPolynomial (Fin d) ℤ :=
  ∑ S : Finset (Fin d), aeval (∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin d) ℤ)) g

theorem Qpoly_symm (d : ℕ) (g : ℤ[X]) : (Qpoly d g).IsSymmetric := by
  intro e
  unfold Qpoly
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun S => ?_
  rw [← Polynomial.aeval_algHom_apply, map_sum, Equiv.finsetCongr_apply, Finset.sum_map]
  simp

theorem aeval_Qpoly (d : ℕ) (g : ℤ[X]) (θ : Fin d → ℂ) :
    MvPolynomial.aeval θ (Qpoly d g) = ∑ S : Finset (Fin d), aeval (∑ j ∈ S, θ j) g := by
  unfold Qpoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Polynomial.aeval_algHom_apply, map_sum]
  simp

/-- A symmetric integer polynomial evaluated at numbers whose elementary symmetric functions
are rational is rational. -/
theorem symm_rat (d : ℕ) (θ : Fin d → ℂ)
    (hθ : ∀ k ≤ d, (Finset.univ.val.map θ).esymm k ∈ (algebraMap ℚ ℂ).range)
    (Q : MvPolynomial (Fin d) ℤ) (hQ : Q.IsSymmetric) :
    MvPolynomial.aeval θ Q ∈ (algebraMap ℚ ℂ).range := by
  obtain ⟨H, hH⟩ :=
    (MvPolynomial.esymmAlgEquiv (Fin d) ℤ (Fintype.card_fin d)).surjective ⟨Q, hQ⟩
  have hQ' : Q = MvPolynomial.aeval
      (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i + 1)) H := by
    have h := congrArg Subtype.val hH
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact h.symm
  choose q hq using fun i : Fin d => hθ (i + 1) (by omega)
  rw [hQ', MvPolynomial.comp_aeval_apply]
  have hfun : (fun i : Fin d => MvPolynomial.aeval θ (MvPolynomial.esymm (Fin d) ℤ (i + 1))) =
      algebraMap ℚ ℂ ∘ q := by
    funext i
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    exact (hq i).symm
  rw [hfun, MvPolynomial.aeval_algebraMap_apply]
  exact ⟨_, rfl⟩

theorem int_of_rat_integral (z : ℂ) (hz : z ∈ (algebraMap ℚ ℂ).range) (hi : IsIntegral ℤ z) :
    ∃ n : ℤ, z = (n : ℂ) := by
  obtain ⟨q, rfl⟩ := hz
  have hq : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp hi
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨n, by simp⟩

theorem integral_scaled (a : ℤ) (x : ℂ) (hx : IsIntegral ℤ ((a : ℂ) * x)) (g : ℤ[X]) (D : ℕ)
    (hD : g.natDegree ≤ D) : IsIntegral ℤ ((a : ℂ) ^ D * aeval x g) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hD), Finset.mul_sum]
  refine IsIntegral.sum _ fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk'
  have h : (a : ℂ) ^ (k + e) * (g.coeff k • x ^ k) =
      ((g.coeff k * a ^ e : ℤ) : ℂ) * ((a : ℂ) * x) ^ k := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [h]
  exact (isIntegral_intCast _).mul (hx.pow k)

theorem sum_int (d : ℕ) (θ : Fin d → ℂ) (a : ℤ)
    (hint : ∀ j, IsIntegral ℤ ((a : ℂ) * θ j))
    (hrat : ∀ k ≤ d, (Finset.univ.val.map θ).esymm k ∈ (algebraMap ℚ ℂ).range)
    (g : ℤ[X]) (D : ℕ) (hD : g.natDegree ≤ D) :
    ∃ M : ℤ, (a : ℂ) ^ D * ∑ S : Finset (Fin d), aeval (∑ j ∈ S, θ j) g = (M : ℂ) := by
  apply int_of_rat_integral
  · rw [← aeval_Qpoly]
    refine Subring.mul_mem _ ?_ (symm_rat d θ hrat _ (Qpoly_symm d g))
    exact ⟨(a : ℚ) ^ D, by simp⟩
  · rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun S _ => integral_scaled a _ ?_ g D hD
    rw [Finset.mul_sum]
    exact IsIntegral.sum _ fun j _ => hint j

theorem exists_annih_one (z : ℂ) (hz : IsAlgebraic ℤ z) (h0 : z ≠ 0) :
    ∃ q : ℤ[X], q.eval 0 ≠ 0 ∧ aeval z q = 0 := by
  obtain ⟨q, hq0, hq⟩ := hz
  obtain ⟨q', hq', hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 0
  refine ⟨q', fun h => hnd (dvd_iff_isRoot.mpr h), ?_⟩
  rw [hq', map_mul, map_pow] at hq
  rcases mul_eq_zero.mp hq with h | h
  · exact absurd h (pow_ne_zero _ (by simpa using h0))
  · exact h

theorem exists_annih (s : Finset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℤ z ∧ z ≠ 0) :
    ∃ f : ℤ[X], f.eval 0 ≠ 0 ∧ ∀ z ∈ s, aeval z f = 0 := by
  choose! q hq using fun z (hz : z ∈ s) => exists_annih_one z (hs z hz).1 (hs z hz).2
  refine ⟨∏ z ∈ s, q z, ?_, fun z hz => ?_⟩
  · rw [eval_prod, Finset.prod_ne_zero_iff]
    exact fun z hz => (hq z hz).1
  · rw [map_prod]
    exact Finset.prod_eq_zero hz (hq z hz).2

theorem core (d : ℕ) (θ : Fin d → ℂ) (a : ℤ) (ha : a ≠ 0)
    (halg : ∀ j, IsAlgebraic ℤ (θ j))
    (hint : ∀ j, IsIntegral ℤ ((a : ℂ) * θ j))
    (hrat : ∀ k ≤ d, (Finset.univ.val.map θ).esymm k ∈ (algebraMap ℚ ℂ).range)
    (hexp : ∑ S : Finset (Fin d), Complex.exp (∑ j ∈ S, θ j) = 0) : False := by
  classical
  have hsum_int := sum_int d θ a hint hrat
  set ts : Finset (Fin d) → ℂ := fun S => ∑ j ∈ S, θ j with hts
  change ∑ S : Finset (Fin d), Complex.exp (ts S) = 0 at hexp
  change ∀ (g : ℤ[X]) (D : ℕ), g.natDegree ≤ D →
    ∃ M : ℤ, (a : ℂ) ^ D * ∑ S : Finset (Fin d), aeval (ts S) g = (M : ℂ) at hsum_int
  have hts0 : ts ∅ = 0 := by simp [hts]
  have htalg : ∀ S, IsAlgebraic ℤ (ts S) := fun S =>
    Finset.sum_induction _ (IsAlgebraic ℤ) (fun _ _ h1 h2 => h1.add h2) isAlgebraic_zero
      (fun j _ => halg j)
  clear_value ts
  set T : Finset (Finset (Fin d)) := Finset.univ.filter (fun S => ts S ≠ 0) with hT
  set Z : Finset (Finset (Fin d)) := Finset.univ.filter (fun S => ¬ ts S ≠ 0) with hZ
  set k : ℕ := Z.card with hk
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨∅, by simp [hZ, hts0]⟩
  have hrel : ∑ S ∈ T, Complex.exp (ts S) + (k : ℂ) = 0 := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => ts S ≠ 0)
      (fun S => Complex.exp (ts S))
    have h2 : ∑ S ∈ Z, Complex.exp (ts S) = (k : ℂ) := by
      rw [hk, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have h0 : ts S = 0 := by simpa [hZ] using hS
      rw [h0]; simp
    rw [← h2, h1]; exact hexp
  have hsplit : ∀ g : ℤ[X], ∑ S : Finset (Fin d), aeval (ts S) g =
      ∑ S ∈ T, aeval (ts S) g + (k : ℂ) * (g.coeff 0 : ℂ) := by
    intro g
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => ts S ≠ 0)
      (fun S => aeval (ts S) g)
    have h2 : ∑ S ∈ Z, aeval (ts S) g = (k : ℂ) * (g.coeff 0 : ℂ) := by
      rw [hk, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      have h0 : ts S = 0 := by simpa [hZ] using hS
      rw [h0, ← coeff_zero_eq_aeval_zero']; simp
    rw [← h2, h1]
  obtain ⟨f, hf0, hfz⟩ := exists_annih (T.image ts) (by
    intro z hz
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨htalg S, by simpa [hT] using hS⟩)
  have hfne : f ≠ 0 := by
    rintro rfl
    simp at hf0
  have hroot : ∀ S ∈ T, ts S ∈ f.aroots ℂ := fun S hS =>
    mem_aroots.mpr ⟨hfne, hfz _ (Finset.mem_image_of_mem ts hS)⟩
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set m := f.natDegree with hm
  set B : ℝ := |(a : ℝ)| ^ m * |c| with hB
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul ((T.card : ℝ) * B)
  rw [mul_zero] at hlim
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 1 one_pos)
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes
    (n0 + 1 + (eval 0 f).natAbs + 1 + a.natAbs + 1 + k + 1)
  obtain ⟨n, hn, g, hgdeg, hg⟩ := hc p (by omega) pp
  set D := m * p with hD
  have hgD : g.natDegree ≤ D := by
    rw [hD, mul_comm]; omega
  obtain ⟨M, hM⟩ := hsum_int g D hgD
  rw [hsplit g] at hM
  set N : ℤ := a ^ D * n * k + p * (M - a ^ D * k * g.coeff 0) with hN
  have hNeq : (N : ℂ) = -((a : ℂ) ^ D * ∑ S ∈ T,
      ((n : ℂ) * Complex.exp (ts S) - (p : ℂ) * aeval (ts S) g)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hN]
    push_cast
    linear_combination ((a : ℂ) ^ D * n) * hrel - (p : ℂ) * hM
  have hbound : ‖(N : ℂ)‖ ≤
      |(a : ℝ)| ^ D * ((T.card : ℝ) * (c ^ p / ((p - 1).factorial : ℝ))) := by
    rw [hNeq, norm_neg, norm_mul, norm_pow, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun S hS => ?_
    have h := hg (hroot S hS)
    simpa only [zsmul_eq_mul, nsmul_eq_mul] using h
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel pp.one_le
  have hfac : (0 : ℝ) < ((p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcp : |(a : ℝ)| ^ D * c ^ p ≤ B * B ^ (p - 1) := by
    rw [← pow_succ', hp1, hB, mul_pow, ← pow_mul, ← hD]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc c ^ p ≤ |c ^ p| := le_abs_self _
      _ = |c| ^ p := abs_pow _ _
  have hsmall : ‖(N : ℂ)‖ < 1 := by
    have h1 := hn0 (p - 1) (by omega)
    refine lt_of_le_of_lt (hbound.trans ?_) h1
    have h3 : |(a : ℝ)| ^ D * c ^ p / ((p - 1).factorial : ℝ) ≤
        B * B ^ (p - 1) / ((p - 1).factorial : ℝ) := div_le_div_of_nonneg_right hcp hfac.le
    calc |(a : ℝ)| ^ D * ((T.card : ℝ) * (c ^ p / ((p - 1).factorial : ℝ)))
        = (T.card : ℝ) * (|(a : ℝ)| ^ D * c ^ p / ((p - 1).factorial : ℝ)) := by ring
      _ ≤ (T.card : ℝ) * (B * B ^ (p - 1) / ((p - 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (T.card : ℝ) * B * (B ^ (p - 1) / ((p - 1).factorial : ℝ)) := by ring
  have hN0 : N = 0 := by
    rw [Complex.norm_intCast] at hsmall
    have h : |N| < 1 := by exact_mod_cast hsmall
    exact Int.abs_lt_one_iff.mp h
  have hdvd : (p : ℤ) ∣ a ^ D * n * k := by
    refine ⟨-(M - a ^ D * k * g.coeff 0), ?_⟩
    rw [hN] at hN0
    linarith
  have pp' := Nat.prime_iff_prime_int.mp pp
  rcases pp'.dvd_or_dvd hdvd with h | h
  · rcases pp'.dvd_or_dvd h with h | h
    · have h' := pp'.dvd_of_dvd_pow h
      have h'' := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h')
      omega
    · exact hn h
  · have h'' := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h)
    omega

theorem vieta (P : ℤ[X]) (hP0 : P ≠ 0) (k : ℕ) (hk : k ≤ P.natDegree) :
    (P.aroots ℂ).esymm k ∈ (algebraMap ℚ ℂ).range := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  have hcard : Multiset.card (P.map (algebraMap ℤ ℂ)).roots =
      (P.map (algebraMap ℤ ℂ)).natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hdeg : (P.map (algebraMap ℤ ℂ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective hinj P
  have h := Polynomial.coeff_eq_esymm_roots_of_card hcard (k := P.natDegree - k)
    (by rw [hdeg]; omega)
  rw [hdeg, Nat.sub_sub_self hk, leadingCoeff_map_of_injective hinj, coeff_map] at h
  have ha : (P.leadingCoeff : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP0)
  have hpow : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨(P.coeff (P.natDegree - k) : ℚ) / ((P.leadingCoeff : ℚ) * (-1) ^ k), ?_⟩
  simp only [eq_intCast] at h
  change _ = (P.map (algebraMap ℤ ℂ)).roots.esymm k
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_intCast]
  rw [h]
  field_simp

theorem from_poly (P : ℤ[X]) (hP0 : P ≠ 0)
    (hP : aeval ((Real.pi : ℂ) * Complex.I) P = 0) : False := by
  classical
  set l := (P.aroots ℂ).toList with hl
  have hlc : (l : Multiset ℂ) = P.aroots ℂ := Multiset.coe_toList _
  have hmap : (Finset.univ.val.map l.get) = P.aroots ℂ := by
    rw [Fin.univ_val_map, List.ofFn_get, hlc]
  have hmem : ∀ j, aeval (l.get j) P = 0 := fun j =>
    (mem_aroots.mp (Multiset.mem_toList.mp (List.get_mem l j))).2
  have hlen : l.length = P.natDegree := by
    rw [hl, Multiset.length_toList]
    exact IsAlgClosed.card_roots_map_eq_natDegree_of_injective P (algebraMap ℤ ℂ).injective_int
  obtain ⟨j0, hj0⟩ : ∃ j, l.get j = (Real.pi : ℂ) * Complex.I :=
    List.get_of_mem (Multiset.mem_toList.mpr (mem_aroots.mpr ⟨hP0, hP⟩))
  refine core l.length l.get P.leadingCoeff (leadingCoeff_ne_zero.mpr hP0)
    (fun j => ⟨P, hP0, hmem j⟩) (fun j => ?_) (fun k hk => ?_) ?_
  · have h := isIntegral_leadingCoeff_smul P (l.get j) (hmem j)
    rwa [zsmul_eq_mul] at h
  · rw [hmap]
    exact vieta P hP0 k (hlen ▸ hk)
  · have h1 : ∏ j : Fin l.length, (1 + Complex.exp (l.get j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [hj0, Complex.exp_pi_mul_I]; ring)
    rw [Finset.prod_one_add, Finset.powerset_univ] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun S _ => Complex.exp_sum _ _

end LindemannPi

theorem Conjectures.Goldbach.Lindemann1882TranscendenceOfPi : (letI := Classical.propDecidable;
Transcendental ℚ Real.pi) := by
  intro halg
  have h1 : IsAlgebraic ℚ ((Real.pi : ℝ) : ℂ) := halg.algebraMap
  have h2 : IsAlgebraic ℚ Complex.I := (Complex.isIntegral_I ℚ).isAlgebraic
  have h3 : IsAlgebraic ℤ ((Real.pi : ℂ) * Complex.I) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (h1.mul h2)
  obtain ⟨P, hP0, hP⟩ := h3
  exact LindemannPi.from_poly P hP0 hP
