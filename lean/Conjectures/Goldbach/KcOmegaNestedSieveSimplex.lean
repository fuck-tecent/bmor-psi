import Mathlib
import Conjectures.Goldbach.KcOmegaNestedSieveSimplex.NestedMertens
import Conjectures.Goldbach.KcOmegaNestedSieveSimplex.SieveBridge

open KcOmegaNested

private lemma nested_simplex_combine
    {η ε x X1 Sstar Mval1 Mval2 betaVal : ℝ} {varpi r' : ℕ}
    (hη0 : 0 < η) (hε : 0 < ε) (hx100 : 100 ≤ x)
    (hSstar1 : 1 ≤ Sstar) (hbeta0 : 0 ≤ betaVal) (hX1lo : η * x ≤ X1)
    {S : ℝ}
    (hs : S ≤
      (4 + ε / 4) * Sstar * X1 / (Real.log x) ^ 2 * Mval1 +
      (ε / 4) *
        ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * (Real.log (Real.log x)) ^ r' /
          ((Nat.factorial r' : ℝ) * (Real.log x) ^ 2)))
    (hM : Mval1 = Mval2)
    (hm : Mval2 ≤
      (1 - betaVal + ε / (8 + ε)) *
        ((1 / (2 : ℝ) ^ varpi) * (Real.log (Real.log x)) ^ r' / (Nat.factorial r' : ℝ))) :
    S ≤ (4 * (1 - betaVal) + ε) *
      ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * (Real.log (Real.log x)) ^ r' /
        ((Nat.factorial r' : ℝ) * (Real.log x) ^ 2)) := by
  subst hM
  have hS0 : 0 ≤ Sstar := by linarith only [hSstar1]
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith only [hx100])
  have hL2pos : 0 < Real.log (Real.log x) := by
    have hLgt1 : 1 < Real.log x := by
      have he : Real.exp 1 < 100 := by
        have := Real.exp_one_lt_d9
        linarith only [this]
      rw [Real.lt_log_iff_exp_lt (by linarith only [hx100])]
      linarith only [he, hx100]
    exact Real.log_pos hLgt1
  have hX1pos : 0 < X1 := by nlinarith only [hη0, hx100, hX1lo]
  have hHnn : 0 ≤ (1 / (2 : ℝ) ^ varpi) * Sstar * X1 * (Real.log (Real.log x)) ^ r' /
      ((Nat.factorial r' : ℝ) * (Real.log x) ^ 2) := by positivity
  have hcoef_le :
      (4 + ε / 4) * (1 - betaVal + ε / (8 + ε)) + ε / 4 ≤ 4 * (1 - betaVal) + ε := by
    have h4ε1 : (4 + ε / 4) * (ε / (8 + ε)) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hε])]
      nlinarith only [hε]
    nlinarith only [hε, hbeta0, h4ε1]
  have hstep1 :
      (4 + ε / 4) * Sstar * X1 / (Real.log x) ^ 2 * Mval1 ≤
      ((4 + ε / 4) * (1 - betaVal + ε / (8 + ε))) *
        ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * (Real.log (Real.log x)) ^ r' /
          ((Nat.factorial r' : ℝ) * (Real.log x) ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ (4 + ε / 4) * Sstar * X1 / (Real.log x) ^ 2)
    refine hmul.trans_eq ?_
    ring
  have hstep2 :
      ((4 + ε / 4) * (1 - betaVal + ε / (8 + ε))) *
        ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * (Real.log (Real.log x)) ^ r' /
          ((Nat.factorial r' : ℝ) * (Real.log x) ^ 2)) +
      (ε / 4) *
        ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * (Real.log (Real.log x)) ^ r' /
          ((Nat.factorial r' : ℝ) * (Real.log x) ^ 2)) ≤
      (4 * (1 - betaVal) + ε) *
        ((1 / (2 : ℝ) ^ varpi) * Sstar * X1 * (Real.log (Real.log x)) ^ r' /
          ((Nat.factorial r' : ℝ) * (Real.log x) ^ 2)) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hcoef_le hHnn
  exact hs.trans ((add_le_add hstep1 le_rfl).trans hstep2)

private lemma ite_dec_eq {p : Prop} {d1 d2 : Decidable p} {a b : ℝ} :
    @ite ℝ p d1 a b = @ite ℝ p d2 a b := by
  by_cases h : p
  · simp only [h]
  · simp only [h, ↓reduceIte]

private lemma MrDef_filter_congr {r : ℕ} {b : ℤ} {s : Finset ℕ} {P : ℕ → Prop}
    {inst1 inst2 : DecidablePred P} :
    KcOMS.MrDef r b (@Finset.filter ℕ P inst1 s) =
    KcOMS.MrDef r b (@Finset.filter ℕ P inst2 s) := by
  congr 1
  ext d
  simp only [Finset.mem_filter]

private lemma varpi_eq_ite {b : ℤ} {inst : Decidable (Even b)} :
    KcOMS.varpiDef b = @ite ℕ (Even b) inst 0 1 := by
  by_cases he : Even b
  · simp only [KcOMS.varpiDef, he, ↓reduceIte]
  · simp only [KcOMS.varpiDef, he, ↓reduceIte]

private lemma beta_congr {K r' : ℕ} {ϑ : ℕ → ℝ}
    {inst : ∀ n : Finset.Icc 7 K → ℕ,
      Decidable ((∑ i : Finset.Icc 7 K, n i ≤ r') ∧
        (∃ k : Finset.Icc 7 K, (k : ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0))} :
    betaNested K r' ϑ =
    ∑ n ∈ Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r' + 1)),
      @ite ℝ _ (inst n)
        ((Nat.factorial r' : ℝ) /
          ((∏ i : Finset.Icc 7 K, (Nat.factorial (n i) : ℝ)) *
            (Nat.factorial (r' - ∑ i : Finset.Icc 7 K, n i) : ℝ)) *
          (∏ i : Finset.Icc 7 K, (if (i : ℕ) = 7 then ϑ 7 else ϑ (i : ℕ) - ϑ ((i : ℕ) - 1)) ^ (n i)) *
          (1 - ϑ K) ^ (r' - ∑ i : Finset.Icc 7 K, n i))
        0 := by
  unfold betaNested
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hc : (∑ i : Finset.Icc 7 K, n i ≤ r') ∧
      (∃ k : Finset.Icc 7 K, (k : ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i : ℕ) ≤ (k : ℕ) then n i else 0)
  · simp only [hc, deltaLayer]
  · simp only [hc, ↓reduceIte]

private lemma Sstar_congr {b : ℤ}
    {inst1 : ∀ p : ℕ, Decidable (Nat.Prime p ∧ 2 < p)}
    {inst2 : ∀ p : ℕ, Decidable (Nat.Prime p ∧ 2 < p)}
    {inst3 : DecidablePred (fun p : ℕ => 2 < p)}
    {inst4 : DecidablePred (fun p : ℕ => 2 < p)} :
    (2 * (∏' p : ℕ, @ite ℝ _ (inst1 p) (1 - 1 / ((p : ℝ) - 1) ^ 2) 1) *
      ∏ p ∈ @Finset.filter ℕ (fun p => 2 < p) inst3 (Int.natAbs b).primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
    (2 * (∏' p : ℕ, @ite ℝ _ (inst2 p) (1 - 1 / ((p : ℝ) - 1) ^ 2) 1) *
      ∏ p ∈ @Finset.filter ℕ (fun p => 2 < p) inst4 (Int.natAbs b).primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  refine congrArg₂ (· * ·)
    (congrArg (2 * ·) (congrArg tprod (funext fun p => by
      by_cases hp : Nat.Prime p ∧ 2 < p
      · simp only [hp]
      · simp only [hp, ↓reduceIte])))
    (Finset.prod_congr (by ext p; simp only [Finset.mem_filter]) fun _ _ => rfl)

theorem Conjectures.Goldbach.KcOmegaNestedSieveSimplex : (by
  classical
  exact
    ∀ (j K : ℕ) (η δ0 C0 : ℝ) (b : ℤ) (σ : ℤ), 7 ≤ K → 1 ≤ j → 0 < η → η ≤ 1/2 → 0 < δ0 → δ0 ≤ 1/4 → 1 ≤ C0 → b ≠ 0 → (σ = 1 ∨ σ = -1) →
      ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        let L : ℝ := Real.log x
        let L2 : ℝ := Real.log L
        (Int.natAbs b : ℝ) ≤ x →
        ∀ (W Wp : ℕ → Finset ℕ) (ϑ : ℕ → ℝ),
          (∀ k ∈ Finset.Icc 7 K, W k ⊆ Wp k) →
          (∀ k ∈ Finset.Icc 7 (K-1), W k ⊆ W (k+1)) →
          (∀ k ∈ Finset.Icc 7 (K-1), Wp k ⊆ Wp (k+1)) →
          (∀ k ∈ Finset.Icc 7 K, ∀ p ∈ Wp k, Nat.Prime p ∧ Odd p ∧ ¬ ((p:ℤ) ∣ b) ∧ L^3 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (L^(1/2:ℝ))) →
          (∀ k ∈ Finset.Icc 7 K, |∑ p ∈ W k, 1/(p:ℝ) - ϑ k * L2| ≤ C0 * Real.log L2) →
          (∀ k ∈ Finset.Icc 7 K, (∑ p ∈ (Wp k).filter (fun p => p ∉ W k), 1/(p:ℝ)) ≤ C0 * Real.log L2) →
          (∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k) → (∀ k ∈ Finset.Icc 7 (K-1), ϑ k ≤ ϑ (k+1)) → ϑ K ≤ 1/2 →
          let varpi : ℕ := if Even b then 0 else 1
          let r : ℕ := j - 1
          let r' : ℕ := r - varpi
          varpi ≤ r →
          let Δ : ℕ → ℝ := fun k => if k = 7 then ϑ 7 else ϑ k - ϑ (k-1)
          let beta : ℝ := ∑ n ∈ Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r'+1)), if (∑ i : Finset.Icc 7 K, n i ≤ r') ∧ (∃ k : Finset.Icc 7 K, (k:ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i:ℕ) ≤ (k:ℕ) then n i else 0) then (Nat.factorial r' : ℝ) / ((∏ i : Finset.Icc 7 K, (Nat.factorial (n i) : ℝ)) * (Nat.factorial (r' - ∑ i : Finset.Icc 7 K, n i) : ℝ)) * (∏ i : Finset.Icc 7 K, (Δ (i:ℕ))^(n i)) * (1 - ϑ K)^(r' - ∑ i : Finset.Icc 7 K, n i) else 0
          let inG : ℕ → Prop := fun d => Squarefree d ∧ (∃ k ∈ Finset.Icc 7 K, (d.primeFactors.filter (fun p => p ∈ W k)).card ≥ k) ∧ (∀ p ∈ d.primeFactors, ∀ p' ∈ d.primeFactors, p ∈ Wp K → p' ∈ Wp K → p < p' → 8 * Real.log (p:ℝ) ≤ Real.log (p':ℝ))
          let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
          let Sstar : ℝ := 2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
          ∀ X1 : ℝ, η * x ≤ X1 → X1 ≤ 3 * x →
            let H : ℝ := (1 / (2:ℝ)^varpi) * Sstar * X1 * L2^r' / ((Nat.factorial r' : ℝ) * L^2)
            (∑ d ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1), if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d:ℝ) * (q:ℝ) ≤ X1 ∧ ArithmeticFunction.cardFactors d = r ∧ ¬ inG d ∧ Nat.Prime (Int.toNat (b + σ * (d:ℤ) * (q:ℤ))) then (1:ℝ) else 0) ≤ (4 * (1 - beta) + ε) * H) := by
  classical
  intro j K η δ0 C0 b σ hK hj hη0 hη1 _hδ0 _hδ1 hC0 hb0 hσ ε hε
  obtain ⟨x1, _, hMr⟩ := nested_Mr_not_inG_upper (j - 1) K C0 (ε / (8 + ε)) hK hC0
    (div_pos hε (by linarith only [hε]))
  obtain ⟨x2, _, hSieve⟩ := double_sum_le_sieve_Mr j η ε b σ hj hη0 hη1 hb0 hσ hε
  refine ⟨max (max x1 x2) 100, fun x hx => ?_⟩
  have hx1 : x1 ≤ x := (le_max_left x1 x2).trans ((le_max_left _ 100).trans hx)
  have hx2 : x2 ≤ x := (le_max_right x1 x2).trans ((le_max_left _ 100).trans hx)
  have hx100 : 100 ≤ x := (le_max_right _ 100).trans hx
  intro L L2 hbx W Wp ϑ hWWp hWmono hWpmono hWp hWsum hWpdiff hϑ0 hϑmono hϑK varpi r r' hvr Δ beta inG C2 Sstar X1 hX1lo hX1hi H
  have hvarpi_eq : KcOMS.varpiDef b = varpi := varpi_eq_ite
  have hvr' : KcOMS.varpiDef b ≤ j - 1 := by rwa [hvarpi_eq]
  have hs_raw := hSieve x hx2 hbx hvr' (fun d => ¬ inGNested K W Wp d) X1 hX1lo hX1hi
  have hm_raw := hMr x hx1 b hb0 hbx W Wp ϑ hWWp hWmono hWpmono hWp hWsum hWpdiff hϑ0 hϑmono hϑK hvr'
  dsimp only at hs_raw hm_raw
  have hcomb := nested_simplex_combine hη0 hε hx100 (Sstar_ge_one b)
    (betaNested_nonneg (r' := j - 1 - KcOMS.varpiDef b) hK hϑ0 hϑmono hϑK) hX1lo hs_raw
    MrDef_filter_congr hm_raw
  refine le_trans (le_of_eq ?_) (hcomb.trans_eq ?_)
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ => ?_
    exact ite_dec_eq
  · have hbeta_eq : betaNested K (j - 1 - KcOMS.varpiDef b) ϑ = beta := by
      rw [hvarpi_eq]
      exact beta_congr
    have hSstar_eq :
        (2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
          ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) = Sstar :=
      Sstar_congr
    exact congrArg₂ (· * ·) (by rw [hbeta_eq]) (by rw [hvarpi_eq, hSstar_eq])
