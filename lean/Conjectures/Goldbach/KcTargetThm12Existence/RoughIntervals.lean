import Conjectures.Goldbach.KcTargetThm12Existence.InteriorComparison

/- The Euler product proof is adapted from zicanc's KcTargetThm12Asymptotic/EdgeSieve.lean,
   verified at d0eb482f7 (Apache-2.0). -/

namespace KcSieveInterior

open Finset KcSieveParameters

/-- The completely multiplicative function `n ↦ 1 / n`. -/
noncomputable def edgeSieve_invHom : ℕ →* ℝ where
  toFun n := ((n : ℝ))⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

theorem edgeSieve_invHom_apply (n : ℕ) : edgeSieve_invHom n = ((n : ℝ))⁻¹ := rfl

/-- The harmonic sum up to `Z` is at most the Euler product over the primes up to `Z`. -/
theorem edgeSieve_harmonic_le (Z : ℕ) :
    ∑ m ∈ Finset.Icc 1 Z, ((m : ℝ))⁻¹ ≤
      ∏ p ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹ := by
  have hnorm : ∀ p : ℕ, p.Prime → ‖edgeSieve_invHom p‖ < 1 := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) ≤ ((p : ℝ))⁻¹ := by positivity
    rw [edgeSieve_invHom_apply, Real.norm_eq_abs, abs_of_nonneg hp0]
    exact inv_lt_one_of_one_lt₀ hp1
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := edgeSieve_invHom) (fun {p} hp => hnorm p hp) (Finset.range (Z + 1))).2
  have h' : HasSum ((Nat.factoredNumbers (Finset.range (Z + 1))).indicator
      (⇑edgeSieve_invHom))
      (∏ p ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - edgeSieve_invHom p)⁻¹) :=
    hasSum_subtype_iff_indicator.mp h
  have hnn : ∀ i : ℕ, 0 ≤ (Nat.factoredNumbers (Finset.range (Z + 1))).indicator
      (⇑edgeSieve_invHom) i := by
    intro i
    refine Set.indicator_nonneg (fun m _ => ?_) i
    rw [edgeSieve_invHom_apply]
    positivity
  have h2 := sum_le_hasSum (Finset.Icc 1 Z) (fun i _ => hnn i) h'
  have h3 : ∑ m ∈ Finset.Icc 1 Z, (Nat.factoredNumbers (Finset.range (Z + 1))).indicator
      (⇑edgeSieve_invHom) m = ∑ m ∈ Finset.Icc 1 Z, ((m : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' := Finset.mem_Icc.mp hm
    have hmem : m ∈ Nat.factoredNumbers (Finset.range (Z + 1)) := by
      rw [Nat.mem_factoredNumbers']
      intro p _ hpm
      have hpm' := Nat.le_of_dvd (by omega) hpm
      exact Finset.mem_range.mpr (by omega)
    rw [Set.indicator_of_mem hmem, edgeSieve_invHom_apply]
  rw [h3] at h2
  exact h2

theorem edgeSieve_inv_le {E x : ℝ} (hE : 0 < E) (hx : 0 < x) (h : x ≤ E⁻¹) : E ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  calc E * x ≤ E * E⁻¹ := mul_le_mul_of_nonneg_left h hE.le
    _ = 1 := mul_inv_cancel₀ hE.ne'

theorem edgeSieve_E_pos (Z : ℕ) :
    0 < ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)) := by
  refine Finset.prod_pos (fun l hl => ?_)
  have hlp : l.Prime := (Finset.mem_filter.mp hl).2
  have h2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlp.two_le
  have h : 1 / (l : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

/-- The product of `1 - 1 / l` over the primes up to `z` is at most `1 / log z`. -/
theorem edgeSieve_euler (z : ℝ) (hz : 1 < z) :
    ∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)) ≤
      1 / Real.log z := by
  have hlog : 0 < Real.log z := Real.log_pos hz
  have h1 : Real.log z ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor z), ((m : ℝ))⁻¹ := by
    have h := log_le_harmonic_floor z (by linarith)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact h
  have h2 := edgeSieve_harmonic_le (Nat.floor z)
  have h3 : (∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)))⁻¹ =
      ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [one_div]
  rw [← h3] at h2
  exact edgeSieve_inv_le (edgeSieve_E_pos _) hlog (h1.trans h2)

/-- All primes that contribute to the one-dimensional rough-number sieve. -/
noncomputable def roughPrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor z + 1)).filter Nat.Prime

theorem mem_roughPrimes {z : ℝ} (hz : 0 ≤ z) {p : ℕ} :
    p ∈ roughPrimes z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  simp [roughPrimes, Nat.le_floor_iff hz, and_comm]

/-- Sifting at every prime up to the cutoff is equivalent to a lower bound on
the smallest prime factor. -/
theorem rough_eq_minFac {n : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    (∀ p ∈ roughPrimes z, ¬ p ∣ n) ↔ n = 1 ∨ z < (n.minFac : ℝ) := by
  constructor
  · intro hf
    by_cases hn : n = 1
    · exact Or.inl hn
    · refine Or.inr (lt_of_not_ge fun hle => ?_)
      exact hf n.minFac ((mem_roughPrimes hz).mpr ⟨Nat.minFac_prime hn, hle⟩) (Nat.minFac_dvd n)
  · rintro (rfl | h)
    · exact fun p hp => (mem_roughPrimes hz).mp hp |>.1.not_dvd_one
    · intro p hp hd
      obtain ⟨hp, hpz⟩ := (mem_roughPrimes hz).mp hp
      have hh : (n.minFac : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hd
      exact (h.trans_le hh).not_ge hpz

/-- Pure sieve estimate for rough numbers in an arbitrary natural interval. The
cutoff depends on the enclosing parameter N, rather than on the interval itself. -/
theorem rough_interval_estimate {ζ ν A : ℝ} {N : ℕ} (E : Estimates ζ ν A N)
    (a b : ℕ) (hab : a ≤ b) :
    |(((Finset.Ioc a b).filter (fun n => n = 1 ∨ zz ζ N < (n.minFac : ℝ))).card : ℝ) -
        ((b - a : ℕ) : ℝ) * (∏ p ∈ roughPrimes (zz ζ N), (1 - 1 / (p : ℝ)))| ≤
      ((b - a : ℕ) : ℝ) * Real.exp (-depth ζ (Real.log (N : ℝ))) + (N : ℝ) ^ ν := by
  let L := Real.log (N : ℝ)
  let z := zz ζ N
  let P := roughPrimes z
  let R := rank ζ L
  let G := depth ζ L
  let X : ℝ := ((b - a : ℕ) : ℝ)
  have hz : 0 ≤ z := Real.exp_nonneg _
  have hL : 1 ≤ L := E.log_large
  have hG0 : 0 ≤ G := Real.rpow_nonneg (zero_le_one.trans hL) _
  have hG : ∑ p ∈ P, 1 / (p : ℝ) ≤ G := by
    apply E.pure_density
    intro p hp
    obtain ⟨hp, hple⟩ := (mem_roughPrimes hz).mp hp
    exact ⟨hp, by exact_mod_cast hple.trans E.cutoff_le_N⟩
  have hGR : 2 * G ≤ (R : ℝ) + 2 := by
    have hr : 16 * G ≤ (R : ℝ) := E.rank_lower
    linarith
  have hlevel : ∀ T : Finset ℕ, T ⊆ P → T.card ≤ R + 1 →
      |(∑ _n ∈ (Finset.Ioc a b).filter (fun n => T ⊆ P.filter (fun p => p ∣ n)), (1 : ℝ)) -
          X * ∏ p ∈ T, (1 : ℝ) / (p : ℝ)| ≤ 1 := by
    intro T hT _
    let d := ∏ p ∈ T, p
    have hp : ∀ p ∈ T, p.Prime := fun p hp => ((mem_roughPrimes hz).mp (hT hp)).1
    have hd : 0 < d := Finset.prod_pos fun p hp' => (hp p hp').pos
    have hf : (Finset.Ioc a b).filter (fun n => T ⊆ P.filter (fun p => p ∣ n)) =
        (Finset.Icc (a + 1) b).filter (fun n => n % d = (0 : ℕ) % d) := by
      have hI : Finset.Ioc a b = Finset.Icc (a + 1) b := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [hI]
      refine Finset.filter_congr fun n _ => ?_
      rw [Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero, sieveM_prod_dvd_iff T hp]
      exact ⟨fun hs p hp => (Finset.mem_filter.mp (hs hp)).2,
        fun hs p hp => Finset.mem_filter.mpr ⟨hT hp, hs p hp⟩⟩
    have hdiv : X * (∏ p ∈ T, (1 : ℝ) / (p : ℝ)) = X / (d : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
      congr 1
      exact (Nat.cast_prod ..).symm
    have herr := sieveM_count_class d 0 (a + 1) b hd (by omega)
    rw [show b + 1 - (a + 1) = b - a by omega] at herr
    simpa only [hf, Finset.sum_const, nsmul_eq_mul, mul_one, hdiv, X] using herr
  have key := brun_pure (Finset.Ioc a b) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    P (fun n => P.filter (fun p => p ∣ n)) (fun _ _ => Finset.filter_subset _ _)
    (fun p => (1 : ℝ) / (p : ℝ)) (fun p _ => by positivity)
    X (Nat.cast_nonneg _) R 1 zero_le_one hlevel G hG hGR
  have hfilter : (Finset.Ioc a b).filter (fun n => P.filter (fun p => p ∣ n) = ∅) =
      (Finset.Ioc a b).filter (fun n => n = 1 ∨ z < (n.minFac : ℝ)) := by
    refine Finset.filter_congr fun n _ => ?_
    rw [Finset.filter_eq_empty_iff]
    exact rough_eq_minFac hz
  have hc : (P.card : ℝ) + 1 ≤ (cutoff ζ L) + 2 * L + 2 := by
    have hh : P.card ≤ Nat.floor z + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hl : (P.card : ℝ) ≤ (Nat.floor z : ℝ) + 1 := by exact_mod_cast hh
    have hzz : z = cutoff ζ L := rfl
    linarith [Nat.floor_le hz]
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at key
  refine key.trans ?_
  calc
    _ = X * (3 * (G ^ (R + 1) / ((R + 1).factorial : ℝ))) + ((P.card : ℝ) + 1) ^ (R + 1) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left E.factorial_tail (Nat.cast_nonneg _))
      (E.subset_cost_of_le (by positivity) hc)

/-- Uniform sharp upper bound for rough support in any interval of length at
most a dyadic size parameter M with M ≥ N^δ. -/
theorem eventually_rough_dyadic_card {ζ δ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a b M : ℕ, a ≤ b → b - a ≤ M →
      (N : ℝ) ^ δ ≤ (M : ℝ) →
      (((Finset.Ioc a b).filter (fun n => n = 1 ∨ zz ζ N < (n.minFac : ℝ))).card : ℝ) ≤
        3 * (M : ℝ) / (Real.log (N : ℝ)) ^ ζ := by
  obtain ⟨N₁, h₁⟩ := Filter.eventually_atTop.mp
    (eventually_estimates (ν := δ / 2) hζ₀ hζ₁ (by positivity) ζ)
  obtain ⟨N₂, h₂⟩ := compare_ev_log_le_rpow (δ / 2) (by positivity) 1
  refine ⟨max N₁ N₂, fun N hN a b M hab hlen hM => ?_⟩
  have E := h₁ N ((le_max_left _ _).trans hN)
  let L := Real.log (N : ℝ)
  let z := zz ζ N
  have hL : 1 ≤ L := E.log_large
  have hLp : 0 < L := by linarith
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by have := E.large; omega)
  have hLz : Real.log z = L ^ ζ := Real.log_exp _
  have hLexp : 0 < L ^ ζ := Real.rpow_pos_of_pos hLp _
  have hz : 1 < z := by dsimp [z, zz, cutoff]; exact Real.one_lt_exp_iff.mpr hLexp
  have hprod : (∏ p ∈ roughPrimes z, (1 - 1 / (p : ℝ))) ≤ 1 / (L ^ ζ) := by
    rw [← hLz]
    exact edgeSieve_euler z hz
  have hn : (N : ℝ) ^ (δ / 2) ≤ (M : ℝ) / L ^ ζ := by
    apply (le_div_iff₀ hLexp).mpr
    have ht : L ^ ζ ≤ (N : ℝ) ^ (δ / 2) :=
      (Real.rpow_le_rpow_of_exponent_le hL hζ₁.le).trans
        (by simpa [L, Real.rpow_one] using h₂ N ((le_max_right _ _).trans hN))
    calc
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (N : ℝ) ^ δ := by rw [← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ _ := hM
  have herr := rough_interval_estimate E a b hab
  have hA := (abs_le.mp herr).2
  have hlen' : ((b - a : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlen
  have hrel : Real.exp (-depth ζ (Real.log (N : ℝ))) ≤ 1 / L ^ ζ := by
    simpa only [Real.rpow_neg hLp.le, one_div, L] using E.logarithmic_tail
  have haux (x : ℝ) (hx : x ≤ 1 / L ^ ζ) : ((b - a : ℕ) : ℝ) * x ≤ (M : ℝ) / L ^ ζ := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hlen' (by positivity))
  change _ - ((b - a : ℕ) : ℝ) * (∏ p ∈ roughPrimes z, (1 - 1 / (p : ℝ))) ≤ _ at hA
  have hm₁ := haux _ hprod
  have hm₂ := haux _ hrel
  rw [mul_div_assoc]
  change _ ≤ 3 * ((M : ℝ) / L ^ ζ)
  linarith only [hA, hm₁, hm₂, hn]

end KcSieveInterior
