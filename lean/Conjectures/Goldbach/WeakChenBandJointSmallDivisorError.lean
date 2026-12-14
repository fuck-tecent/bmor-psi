import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-!
Primes in arithmetic progressions on intervals, from the verified estimate under the
Riemann hypothesis for Dirichlet L-functions, which the pinned library proves.
-/

-- Interval lemmas adapted from Goldbach KcTargetThm12Asymptotic.PrimeAP, c16c29f20.
namespace JointChenAP

open Finset

/-- The verified estimate for the von Mangoldt function in a reduced residue class, with the
hypothesis on the zeros discharged by the pinned library. -/
theorem primeAP_psi : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

/-- The von Mangoldt function over the non-primes up to `X`, from the comparison of the two
Chebyshev functions in Mathlib (`Chebyshev.psi_sub_theta_le`). The same bound for the range
`Finset.range (n + 1)` is `psiNat_sub_thetaNat_bound` of the verified module
`KcOmegaTargetMobiusRate.MertensPnt`. -/
theorem primeAP_nonprime_sum (X : ℕ) (hX : 2 ≤ X) :
    ∑ v ∈ (Finset.Icc 1 X).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v ≤
      4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h1 := Chebyshev.psi_sub_theta_le hX1
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h1
  have hs : 0 ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hX1)
  refine le_trans (le_of_eq ?_) (le_trans h1 (by linarith))
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hv1, hv2⟩, hv3⟩
    exact ⟨⟨by omega, hv2⟩, hv3⟩
  · rintro ⟨⟨hv1, hv2⟩, hv3⟩
    exact ⟨⟨by omega, hv2⟩, hv3⟩

/-- In a residue class, the primes carry the von Mangoldt sum up to the proper prime powers. -/
theorem primeAP_psi_theta (M r x : ℕ) (hx : 2 ≤ x) :
    0 ≤ (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) ∧
    (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) ≤
      4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.range (x + 1)).filter (fun k => k % M = r % M)) Nat.Prime
    (fun k => ArithmeticFunction.vonMangoldt k)
  have hprime : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt k =
      ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
        Real.log (q : ℝ) := by
    refine Finset.sum_congr ?_ ?_
    · ext k
      simp only [Finset.mem_filter]
      tauto
    · intro q hq
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2.1
  have hnn : 0 ≤ ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hle : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k ≤
      ∑ v ∈ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v := by
    have hsub : ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
        (fun k => ¬ k.Prime) ⊆ insert 0 ((Finset.Icc 1 x).filter (fun v => ¬ v.Prime)) := by
      intro k hk
      obtain ⟨hk1, hk3⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, -⟩ := Finset.mem_filter.mp hk1
      have hkx := Finset.mem_range.mp hk2
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h0, by omega⟩, hk3⟩))
    have h0 : (0 : ℕ) ∉ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime) := by
      intro h
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (le_of_eq ?_)
    rw [Finset.sum_insert h0, ArithmeticFunction.map_zero, zero_add]
  have hB := primeAP_nonprime_sum x hx
  constructor <;> linarith

/-- A sum over an interval as a difference of two initial-segment sums. -/
theorem primeAP_Icc_split (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (n₁ m : ℕ)
    (h : n₁ ≤ m + 1) :
    ∑ q ∈ (Finset.Icc n₁ m).filter P, f q =
      ∑ q ∈ (Finset.range (m + 1)).filter P, f q - ∑ q ∈ (Finset.range n₁).filter P, f q := by
  have hIcc : Finset.Icc n₁ m = Finset.Ico n₁ (m + 1) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h3 := Finset.sum_range_add_sum_Ico (fun q => if P q then f q else 0) h
  rw [hIcc]
  simp only [Finset.sum_filter]
  linarith

/-- The arithmetic of the error terms: with `s = √X`, `l = log X`, `a = √x`, `lx = log x` and
`lg = log (2 M x)`. -/
theorem primeAP_arith (C₀ s l a lx lg : ℝ) (hC₀ : 0 ≤ C₀) (hs1 : 1 ≤ s) (hl : 1 / 2 ≤ l)
    (ha : a ≤ s) (hlx0 : 0 ≤ lx) (hlx : lx ≤ l) (hlg0 : 0 ≤ lg) (hlg : lg ≤ 3 * l) :
    C₀ * a * lg ^ 2 + 4 * a * lx + 2 ≤ (9 * C₀ + 16) * s * l ^ 2 := by
  have hl0 : 0 ≤ l := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : a * lg ^ 2 ≤ s * (3 * l) ^ 2 :=
    mul_le_mul ha (pow_le_pow_left₀ hlg0 hlg 2) (pow_nonneg hlg0 2) hs0
  have h2 : a * lx ≤ s * l := mul_le_mul ha hlx hlx0 hs0
  have h3 : 0 ≤ s * l * (2 * l - 1) := mul_nonneg (mul_nonneg hs0 hl0) (by linarith)
  have h4 : 0 ≤ (s - 1) * l ^ 2 := mul_nonneg (by linarith) (sq_nonneg l)
  have h5 : 0 ≤ (l - 1 / 2) * (l + 1 / 2) := mul_nonneg (by linarith) (by linarith)
  have h6 : C₀ * (a * lg ^ 2) ≤ C₀ * (s * (3 * l) ^ 2) := mul_le_mul_of_nonneg_left h1 hC₀
  linarith

/-- Primes of a reduced residue class below `y`, for every `y ≤ X + 1`, with a constant that
does not depend on the modulus `M ≤ X`. -/
theorem primeAP_theta_initial : ∃ C : ℝ, 0 < C ∧ ∀ (M r y X : ℕ), 0 < M → Nat.Coprime r M →
    y ≤ X + 1 → M ≤ X → 2 ≤ X →
    |(∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        (y : ℝ) / (Nat.totient M : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hψ⟩ := primeAP_psi
  refine ⟨9 * C₀ + 16, by positivity, ?_⟩
  intro M r y X hM hr hy hMX hX
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hs1 : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) := by
    have h2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hXr
    have h3 := Real.log_two_gt_d9
    linarith
  have hφn : 1 ≤ Nat.totient M := by
    have h := Nat.totient_pos.mpr hM
    omega
  have hφ : (1 : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast hφn
  have hφ0 : (0 : ℝ) < (Nat.totient M : ℝ) := by linarith
  have hsmall : (2 : ℝ) ≤ (9 * C₀ + 16) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
    have h := primeAP_arith C₀ (Real.sqrt (X : ℝ)) (Real.log (X : ℝ)) 0 0 0 hC₀.le hs1 hl2
      (by linarith) le_rfl (by linarith) le_rfl (by linarith)
    linarith
  rcases Nat.eq_zero_or_pos y with hy0 | hy0
  · subst hy0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.sum_empty, Nat.cast_zero, zero_div,
      sub_zero, abs_zero]
    linarith
  · obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
    have hxX : x ≤ X := by omega
    have hcast : ((x + 1 : ℕ) : ℝ) / (Nat.totient M : ℝ) =
        (x : ℝ) / (Nat.totient M : ℝ) + 1 / (Nat.totient M : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have hinv0 : 0 ≤ 1 / (Nat.totient M : ℝ) := by positivity
    have hinv1 : 1 / (Nat.totient M : ℝ) ≤ 1 := (div_le_one hφ0).mpr hφ
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · have hzero : ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro q hq
        exfalso
        obtain ⟨hq1, hq2, -⟩ := Finset.mem_filter.mp hq
        have h2 := hq2.two_le
        have h3 := Finset.mem_range.mp hq1
        omega
      have hx0 : 0 ≤ (x : ℝ) / (Nat.totient M : ℝ) := by positivity
      have hx1 : (x : ℝ) / (Nat.totient M : ℝ) ≤ 1 := by
        rw [div_le_one hφ0]
        have h : (x : ℝ) ≤ 1 := by exact_mod_cast (by omega : x ≤ 1)
        linarith
      rw [hzero, abs_le]
      constructor <;> linarith
    · have hxr : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
      have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hMX' : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMX
      have hxX' : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
      have hX0 : (0 : ℝ) ≤ (X : ℝ) := by linarith
      have h2M : (2 : ℝ) ≤ 2 * (M : ℝ) := by linarith
      have hprod1 : (1 : ℝ) ≤ 2 * (M : ℝ) * (x : ℝ) := by
        have h := mul_le_mul h2M hxr (by norm_num) (by linarith)
        linarith
      have hprod2 : 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) ^ 3 := by
        have h1 : 2 * (M : ℝ) ≤ (X : ℝ) * (X : ℝ) := mul_le_mul hXr hMX' (by linarith) hX0
        have h2 : 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) :=
          mul_le_mul h1 hxX' (by linarith) (mul_nonneg hX0 hX0)
        calc 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) := h2
          _ = (X : ℝ) ^ 3 := by ring
      have hlg0 : 0 ≤ Real.log (2 * (M : ℝ) * (x : ℝ)) := Real.log_nonneg hprod1
      have hlg : Real.log (2 * (M : ℝ) * (x : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by linarith) hprod2
        have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [Real.log_pow, h3] at h
        exact h
      have hlx0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
      have hprodnn : 0 ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg _) hlx0
      have h1 := hψ M r x hM hr hx2
      obtain ⟨h0, h4⟩ := primeAP_psi_theta M r x hx2
      have hA := primeAP_arith C₀ (Real.sqrt (X : ℝ)) (Real.log (X : ℝ)) (Real.sqrt (x : ℝ))
        (Real.log (x : ℝ)) (Real.log (2 * (M : ℝ) * (x : ℝ))) hC₀.le hs1 hl2
        (Real.sqrt_le_sqrt hxX') hlx0 (Real.log_le_log (by linarith) hxX') hlg0 hlg
      obtain ⟨h1l, h1u⟩ := abs_le.mp h1
      rw [abs_le]
      constructor <;> linarith

/-- The weighted number of primes of an interval in a reduced residue class. -/
theorem theta_ap_interval : ∃ C : ℝ, 0 < C ∧ ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M →
    n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := primeAP_theta_initial
  refine ⟨2 * C, by positivity, ?_⟩
  intro M r n₁ m X hM hr hn hm hMX hX
  have h1 := h M r (m + 1) X hM hr (by omega) hMX hX
  have h2 := h M r n₁ X hM hr (by omega) hMX hX
  have hsplit := primeAP_Icc_split (fun q : ℕ => Real.log (q : ℝ))
    (fun q => q.Prime ∧ q % M = r % M) n₁ m hn
  rw [hsplit, Nat.cast_sub hn, sub_div]
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

/-- The proper prime powers carry little of the von Mangoldt function. -/
theorem vonMangoldt_nonprime_sum (X : ℕ) (hX : 2 ≤ X) :
    ∑ v ∈ (Finset.Icc 1 X).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v ≤
      4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
  primeAP_nonprime_sum X hX

end JointChenAP

open Finset Filter
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.WeakChenBandJointSmallDivisorError : (by
  classical
  exact
    let R := fun N : ℕ => (Finset.Icc 2 N).filter fun r =>
      Nat.Prime r ∧ ¬ r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N

    ∀ b : ℝ, 0 < b → b < 1/42 → ∀ j : ℕ, 1 ≤ j → (j:ℝ)/24+2*b < 1/2 →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      let X := N/4
      let P := (Finset.Ioc X (2*X)).filter Nat.Prime
      let D := (Finset.Icc 1 ⌊(N:ℝ)^(2*b)⌋₊).filter fun d =>
        Squarefree d ∧ Nat.Coprime d N ∧ ∀ p ∈ d.primeFactors, p^42 < N
      let E := fun q : ℕ =>
        (∑ p ∈ P.filter (fun p => q ∣ (N-p)), Real.log p) - (X:ℝ)/Nat.totient q
      (∑ d ∈ D, ∑ T ∈ (R N).powersetCard j, |E (d * T.prod id)|) ≤
        C * X / Real.log X^A) := by
  classical
  intro R b hb _ j _ hj A hA
  obtain ⟨C, hC, hAP⟩ := JointChenAP.theta_ap_interval
  let t := (j:ℝ)/24 + 2*b
  have ht : t < 1/2 := hj
  have he := ((isLittleO_log_rpow_rpow_atTop (2+A) (sub_pos.mpr ht)).eventuallyLE).filter_mono
    (le_refl _)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually he)
  refine ⟨8*C, by positivity, max 8 N₀, ?_⟩
  intro N hN _ X P D E
  have h8 := (le_max_left 8 N₀).trans hN
  have hX : 2 ≤ X := by dsimp [X]; omega
  have hX2 : 2*X ≤ N := by dsimp [X]; omega
  have hX8 : N ≤ 8*X := by dsimp [X]; omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : (0:ℝ) < N := by linarith
  have hXp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hL := Real.log_pos hXp
  have hLN := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hlog := hN₀ N ((le_max_right 8 N₀).trans hN)
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLN _),
    abs_of_pos (Real.rpow_pos_of_pos hNp _)] at hlog
  let U := (N:ℝ)^(1/24:ℝ)
  have hU : 0 < U := by dsimp [U]; positivity
  have hR (r : ℕ) (hr : r ∈ R N) : (r:ℝ) ≤ U := by
    have h24 : r^24 ≤ N := (mem_filter.mp hr).2.2.2.2
    apply le_of_pow_le_pow_left₀ (by decide : (24:ℕ) ≠ 0) hU.le
    have hu : U^24 = (N:ℝ) := by
      simpa [U,one_div] using Real.rpow_inv_natCast_pow (x:=(N:ℝ)) (n:=24) hNp.le (by decide)
    rw [hu]
    exact_mod_cast h24
  have hpow : (N:ℝ)^(2*b) * U^j = (N:ℝ)^t := by
    dsimp [U]
    rw [← Real.rpow_mul_natCast hNp.le, ← Real.rpow_add hNp]
    congr 1
    dsimp [t]
    ring
  have hd (d : ℕ) (hd : d ∈ D) : (d:ℝ) ≤ (N:ℝ)^(2*b) :=
    (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (mem_filter.mp hd).1).2
  have hCardR : ((R N).card:ℝ) ≤ U := by
    have hs : R N ⊆ Icc 1 ⌊U⌋₊ := by
      intro r hr
      exact mem_Icc.mpr ⟨(mem_filter.mp hr).2.1.pos,Nat.le_floor (hR r hr)⟩
    have hc := card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.le_floor_iff hU.le).mp hc
  have hCardT : (((R N).powersetCard j).card:ℝ) ≤ U^j := by
    rw [card_powersetCard]
    exact (show (((R N).card.choose j:ℕ):ℝ) ≤ ((R N).card:ℝ)^j by
      exact_mod_cast Nat.choose_le_pow (R N).card j).trans (pow_le_pow_left₀ (by positivity) hCardR j)
  have hCardD : (D.card:ℝ) ≤ (N:ℝ)^(2*b) := by
    have hc := card_le_card (show D ⊆ Icc 1 ⌊(N:ℝ)^(2*b)⌋₊ from filter_subset _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.le_floor_iff (by positivity)).mp hc
  let W := C * Real.sqrt N * (Real.log N)^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have err (d : ℕ) (hd' : d ∈ D) (T : Finset ℕ) (hT : T ∈ (R N).powersetCard j) :
      |E (d * T.prod id)| ≤ W := by
    obtain ⟨hs,hn⟩ := mem_powersetCard.mp hT
    let q := d * T.prod id
    have hqp : 0 < q := Nat.mul_pos (mem_Icc.mp (mem_filter.mp hd').1).1
      (prod_pos fun r hr => (mem_filter.mp (hs hr)).2.1.pos)
    have hcop : N.Coprime q := by
      apply Nat.Coprime.symm
      apply Nat.Coprime.mul_left (mem_filter.mp hd').2.2.1
      apply Nat.coprime_prod_left_iff.mpr
      intro r hr
      have h := (mem_filter.mp (hs hr)).2
      exact h.1.coprime_iff_not_dvd.mpr h.2.1
    have hp : ((T.prod id:ℕ):ℝ) ≤ U^j := by
      rw [Nat.cast_prod, ← hn, ← prod_const]
      exact Finset.prod_le_prod₀ (fun r _ => Nat.cast_nonneg _) fun r hr => hR r (hs hr)
    have hq : q ≤ N := by
      have hu : (q:ℝ) ≤ (N:ℝ) := calc
        _ = (d:ℝ) * (T.prod id:ℕ) := Nat.cast_mul _ _
        _ ≤ (N:ℝ)^(2*b) * U^j := mul_le_mul (hd d hd') hp (by positivity) (by positivity)
        _ = (N:ℝ)^t := hpow
        _ ≤ (N:ℝ)^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
        _ = _ := Real.rpow_one _
      exact_mod_cast hu
    have hi : P.filter (fun p => q ∣ (N-p)) =
        (Icc (X+1) (2*X)).filter (fun p => p.Prime ∧ p % q = N % q) := by
      ext p
      simp only [P, mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
        exact ⟨⟨h1,h2⟩,h3,(Nat.modEq_iff_dvd' (h2.trans hX2)).mpr h4⟩
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨⟨h1,h2⟩,h3⟩,(Nat.modEq_iff_dvd' (h2.trans hX2)).mp h4⟩
    have hh := hAP q N (X+1) (2*X) N hqp hcop (by omega) hX2 hq (by omega)
    rw [show 2*X+1-(X+1)=X by omega, ← hi] at hh
    exact hh
  calc
    _ ≤ ∑ _d ∈ D, ∑ _T ∈ (R N).powersetCard j, W :=
      sum_le_sum fun d hd' => sum_le_sum fun T hT => err d hd' T hT
    _ = (D.card:ℝ) * (((R N).powersetCard j).card:ℝ) * W := by simp [mul_assoc]
    _ ≤ (N:ℝ)^t * W := by
      rw [← hpow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hCardD hCardT (by positivity) (by positivity)) hW
    _ ≤ _ := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hL A)).mpr
      have hl : Real.log X ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast (show X ≤ N by omega))
      calc
        _ ≤ (N:ℝ)^t * W * (Real.log N)^A :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hl hA.le) (by positivity)
        _ = C * ((N:ℝ)^t * (N:ℝ)^(1/2:ℝ)) * (Real.log N)^((2:ℝ)+A) := by
          rw [Real.rpow_add hLN, Real.rpow_two]
          dsimp [W]
          rw [Real.sqrt_eq_rpow]
          ring
        _ ≤ C * ((N:ℝ)^t * (N:ℝ)^(1/2:ℝ)) * (N:ℝ)^(1/2-t) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = C*N := by
          rw [mul_assoc, ← Real.rpow_add hNp, ← Real.rpow_add hNp,
            show t + 1/2 + (1/2-t) = 1 by ring, Real.rpow_one]
        _ ≤ 8*C*X := by
          have hx : (N:ℝ) ≤ 8*X := by exact_mod_cast hX8
          nlinarith
