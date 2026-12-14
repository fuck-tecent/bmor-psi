import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.SixthUnified

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset
open scoped Classical

set_option maxHeartbeats 800000 in
/-- A prime-level factor has the square-root bound whenever the anchor remains
distinct from the other shifts modulo the prime. Otherwise the collision can
be assigned to one of the other shifts, with a weight of at most the prime. -/
theorem sixth_prime_correlation_anchor_le {p B : ℕ} [NeZero p]
    (hp : p.Prime) (χ : DirichletCharacter ℂ p) (hχ : χ.IsPrimitive)
    (w : Fin 6 → Fin B) (i : Fin 6) :
    ‖tupleCorrelation (r := 3) χ w‖ ≤ 6 * Real.sqrt p +
      ∑ j ∈ univ.erase i, if (w j).val ≡ (w i).val [MOD p] then (p : ℝ) else 0 := by
  by_cases h : ∀ j, j ≠ i → ¬ (w j).val ≡ (w i).val [MOD p]
  · have hh := prime_correlation_singleton hp χ (primitive_ne_one hp.two_le hχ)
      (fun j : Fin 6 => shift B (w j)) (fun j => decide (3 ≤ j.val)) i (by
        intro j hj hEq
        apply h j hj
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        have hEq' : ((w j).val : ZMod p) + 1 = ((w i).val : ZMod p) + 1 := by
          simpa [shift] using hEq
        exact add_right_cancel hEq')
    refine hh.trans ?_
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => by split <;> positivity)
  · push Not at h
    obtain ⟨j, hji, hmod⟩ := h
    have hpSum : (p : ℝ) ≤ ∑ j ∈ univ.erase i,
        if (w j).val ≡ (w i).val [MOD p] then (p : ℝ) else 0 := by
      simpa only [ite_eq_left hmod] using single_le_sum
        (f := fun j : Fin 6 => if (w j).val ≡ (w i).val [MOD p] then (p : ℝ) else 0)
        (fun _ _ => by split <;> positivity) (mem_erase.mpr ⟨hji, mem_univ _⟩)
    exact (tupleCorrelation_norm_le_q (r := 3) χ w).trans
      (hpSum.trans (le_add_of_nonneg_left (by positivity)))

/-- Restrict to the same set of tuples at every prime power. In particular,
the anchor can be fixed before expanding the local weights. -/
theorem sixth_correlation_sum_le_stratified_product {q B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (S : Finset (Fin 6 → Fin B))
    (Stratum : ℕ → ℕ → Type*) [∀ p k, Fintype (Stratum p k)]
    (weight : ∀ p k, Stratum p k → ℝ)
    (supported : ∀ p k, Stratum p k → (Fin 6 → Fin B) → Prop)
    (hnonneg : ∀ p k s, 0 ≤ weight p k s)
    (hlocal : ∀ p k : ℕ, p.Prime → 0 < k → ∀ [NeZero (p ^ k)]
      (ψ : DirichletCharacter ℂ (p ^ k)), ψ.IsPrimitive → ∀ w ∈ S,
      ‖tupleCorrelation (r := 3) ψ w‖ ≤ ∑ s, if supported p k s w then weight p k s else 0) :
    ∑ w ∈ S, ‖tupleCorrelation (r := 3) χ w‖ ≤
      ∑ s : (∀ p : q.primeFactors, Stratum p (q.factorization p)),
        (∏ p : q.primeFactors, weight p (q.factorization p) (s p)) *
          (S.filter (fun w => ∀ p : q.primeFactors, supported p (q.factorization p) (s p) w)).card := by
  classical
  let localWeight (w : Fin 6 → Fin B) (p k : ℕ) (s : Stratum p k) : ℝ :=
    if supported p k s w then weight p k s else 0
  have hsum : ∑ w ∈ S, ‖tupleCorrelation (r := 3) χ w‖ ≤
      ∑ w ∈ S, ∏ p ∈ q.primeFactors, ∑ s, localWeight w p (q.factorization p) s := by
    refine sum_le_sum fun w hw => ?_
    exact complete_correlation_norm_le_primePower_product
      (fun j => shift B (w j)) (fun j => decide (3 ≤ j.val)) (fun p k => ∑ s, localWeight w p k s)
      (fun p k => sum_nonneg fun s _ => by unfold localWeight; split_ifs <;> simp [hnonneg])
      (fun p k hp hk _ ψ hψ => hlocal p k hp hk ψ hψ w hw) q χ hχ
  refine hsum.trans (le_of_eq ?_)
  simp_rw [← Finset.prod_coe_sort q.primeFactors, Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [localWeight, Fintype.prod_ite_zero, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Bound the tuples without a singleton by their cardinality and sum over
the six possible anchors for all other tuples. -/
theorem sixth_moment_le_of_anchor_sums {q B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : ℝ)
    (h : ∀ i : Fin 6, ∑ w ∈ (univ : Finset (Fin 6 → Fin B)).filter
      (fun w => ∀ j, j ≠ i → w j ≠ w i), ‖tupleCorrelation (r := 3) χ w‖ ≤ K) :
    (∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod q))‖ ^ 6) ≤
      729 * ((q : ℝ) * (B : ℝ) ^ 3) + 6 * K := by
  classical
  let A (w : Fin 6 → Fin B) (i : Fin 6) : Prop := ∀ j, j ≠ i → w j ≠ w i
  let P (w : Fin 6 → Fin B) : Prop := ∃ i, A w i
  let R (w : Fin 6 → Fin B) := ‖tupleCorrelation (r := 3) χ w‖
  have hBad : ∑ w ∈ univ.filter (fun w => ¬ P w), R w ≤ 729 * ((q : ℝ) * (B : ℝ) ^ 3) := by
    calc
      _ ≤ ∑ _w ∈ univ.filter (fun w => ¬ P w), (q : ℝ) := sum_le_sum fun w _ =>
        tupleCorrelation_norm_le_q (r := 3) χ w
      _ = ((univ.filter (fun w => ¬ P w)).card : ℝ) * q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (729 * (B : ℝ) ^ 3) * q := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc := card_no_singleton_le 3 B (by decide)
        change (univ.filter (fun w => ¬ P w)).card ≤ 729 * B ^ 3 at hc
        exact_mod_cast hc
      _ = _ := by ring
  have hGood : ∑ w ∈ univ.filter P, R w ≤ 6 * K := by
    simp only [sum_filter]
    calc
      _ ≤ ∑ w : Fin 6 → Fin B, ∑ i : Fin 6, if A w i then R w else 0 := by
        refine sum_le_sum fun w _ => ?_
        by_cases hp : P w
        · obtain ⟨i, hi⟩ := hp
          rw [ite_eq_left (show P w from ⟨i, hi⟩)]
          simpa only [ite_eq_left hi] using single_le_sum
            (f := fun j => if A w j then R w else 0)
            (fun _ _ => by split <;> positivity) (mem_univ i)
        · rw [ite_eq_right hp]
          exact sum_nonneg fun _ _ => by split <;> positivity
      _ = ∑ i : Fin 6, ∑ w ∈ univ.filter (fun w => A w i), R w := by rw [sum_comm]; simp [sum_filter]
      _ ≤ ∑ _i : Fin 6, K := sum_le_sum fun i _ => h i
      _ = _ := by simp [nsmul_eq_mul]
  refine (moment_le_sum_correlation_norm (r := 3) χ).trans ?_
  change ∑ w, R w ≤ _
  rw [← sum_filter_add_sum_filter_not univ P R, add_comm]
  exact add_le_add hBad hGood

/-- The terms bounded by the local correlation estimates and the compatible
tuple count can be summed using any uniform bound on the number of strata. -/
theorem sixth_correlation_sum_le_of_stratum_budgets {q B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hB : B ^ 6 ≤ q)
    (S : Finset (Fin 6 → Fin B))
    (Stratum : ℕ → ℕ → Type*) [∀ p k, Fintype (Stratum p k)]
    (weight : ∀ p k, Stratum p k → ℝ)
    (supported : ∀ p k, Stratum p k → (Fin 6 → Fin B) → Prop)
    (hnonneg : ∀ p k s, 0 ≤ weight p k s)
    (hlocal : ∀ p k : ℕ, p.Prime → 0 < k → ∀ [NeZero (p ^ k)]
      (ψ : DirichletCharacter ℂ (p ^ k)), ψ.IsPrimitive → ∀ w ∈ S,
      ‖tupleCorrelation (r := 3) ψ w‖ ≤ ∑ s, if supported p k s w then weight p k s else 0)
    (localFactor countFactor : ℝ) (hLocalFactor : 0 ≤ localFactor)
    (hCountFactor : 0 ≤ countFactor)
    (hbudget : ∀ s : (∀ p : q.primeFactors, Stratum p (q.factorization p)),
      let W := ∏ p : q.primeFactors, weight p (q.factorization p) (s p)
      let N : ℝ := (S.filter
        (fun w => ∀ p : q.primeFactors, supported p (q.factorization p) (s p) w)).card
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
        N ≤ countFactor * ((B : ℝ) ^ 6 / u + (B : ℝ) ^ 5 / v + (B : ℝ) ^ 3) ∧
        W ≤ localFactor * (Real.sqrt q * u) ∧
        W ≤ localFactor * ((q : ℝ) ^ (2 / 3 : ℝ) * v) ∧ W ≤ localFactor * q) :
    ∑ w ∈ S, ‖tupleCorrelation (r := 3) χ w‖ ≤
      (Fintype.card (∀ p : q.primeFactors, Stratum p (q.factorization p)) : ℝ) *
        (3 * (localFactor * countFactor) * ((q : ℝ) * (B : ℝ) ^ 3)) := by
  refine (sixth_correlation_sum_le_stratified_product χ hχ S Stratum weight supported hnonneg hlocal).trans ?_
  calc
    _ ≤ ∑ _s : (∀ p : q.primeFactors, Stratum p (q.factorization p)),
        3 * (localFactor * countFactor) * ((q : ℝ) * (B : ℝ) ^ 3) := by
      refine sum_le_sum fun s _ => ?_
      obtain ⟨u, v, hu, hv, hN, h₁, h₂, h₃⟩ := hbudget s
      exact sixth_moment_stratum_term_le (by positivity) (by positivity) (by exact_mod_cast hB)
        (prod_nonneg fun p _ => hnonneg p _ _) hLocalFactor hCountFactor hu hv hN h₁ h₂ h₃
    _ = _ := by simp [nsmul_eq_mul]

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

/-- A square-root loss at the exceptional primes fits both counting terms
when the eliminated coordinate carries at most their square-root modulus. -/
theorem sixth_moment_anchor_term_le {q b W N C A s m D d : ℝ}
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hB : b ^ 6 ≤ q)
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hs : 0 < s) (hm : 0 < m) (hD : 1 ≤ D) (hd : 0 < d) (hdD : d ≤ Real.sqrt D)
    (hN : N ≤ A * (b ^ 6 / (s * m * D) + b ^ 5 * d / (m * D) + b ^ 3))
    (h₁ : W ≤ C * (Real.sqrt q * (s * m * Real.sqrt D)))
    (h₂ : W ≤ C * (q ^ (2 / 3 : ℝ) * (m * Real.sqrt D)))
    (h₃ : W ≤ C * q) : W * N ≤ 3 * (C * A) * (q * b ^ 3) := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hfirst : 0 < s * m * D := by positivity
  have hsecond : 0 < m * D / d := by positivity
  have hN' : N ≤ A * (b ^ 6 / (s * m * D) + b ^ 5 / (m * D / d) + b ^ 3) := by
    rw [div_div_eq_mul_div]
    exact hN
  have hD₁ : Real.sqrt D ≤ D := (Real.sqrt_le_iff).mpr
    ⟨hDpos.le, by simpa only [pow_two] using le_mul_of_one_le_right hDpos.le hD⟩
  have hD₂ : m * Real.sqrt D ≤ m * D / d := by
    apply (le_div_iff₀ hd).mpr
    calc
      m * Real.sqrt D * d ≤ m * Real.sqrt D * Real.sqrt D := by gcongr
      _ = m * D := by rw [mul_assoc, Real.mul_self_sqrt hDpos.le]
  apply sixth_moment_stratum_term_le hq hb hB hW hC hA hfirst hsecond hN' _ _ h₃
  · exact h₁.trans (by gcongr)
  · exact h₂.trans (by gcongr)

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Polynomial Finset GoldbachBurgessPrimePower
open scoped Classical

set_option maxHeartbeats 1000000 in
/-- A prime-square factor needs the trivial weight only on a deep stationary stratum. -/
theorem sixth_prime_square_correlation_le {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 2)]
    (χ : DirichletCharacter ℂ (p ^ 2)) (hχ : χ.IsPrimitive) (w : Fin 6 → Fin B) :
    ‖tupleCorrelation (r := 3) χ w‖ ≤ 5 * (p : ℝ) +
      if sixthStationaryAt w p true then (p : ℝ) ^ 2 else 0 := by
  classical
  let E := ZMod.castHom (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (ZMod p)
  let v := fun j => (shift B (w j) : ZMod p)
  let u := fun j => (shift B (w j) : ZMod (p ^ 2))
  let f := splitCubic (v 0) (v 1) (v 2)
  let g := splitCubic (v 3) (v 4) (v 5)
  let F := splitCubic (u 0) (u 1) (u 2)
  let G := splitCubic (u 3) (u 4) (u 5)
  have hF : F.map E = f := by simp [F, f, v, u, splitCubic]
  have hG : G.map E = g := by simp [G, g, v, u, splitCubic]
  by_cases he : sixthStationaryAt w p true
  · rw [ite_eq_left he]
    have h := tupleCorrelation_norm_le_q (r := 3) χ w
    exact (by simpa only [Nat.cast_pow] using h : ‖tupleCorrelation (r := 3) χ w‖ ≤ (p : ℝ) ^ 2).trans
      (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right he, add_zero, tupleCorrelation_eq_cube_rational]
  change ‖∑ x : ZMod (p ^ 2), rationalValue χ F G x‖ ≤ _
  by_cases hW : criticalWronskian f g = 0
  · let f₀ : (ZMod p)[X] := splitCubic (w 0).val (w 1).val (w 2).val
    let g₀ : (ZMod p)[X] := splitCubic (w 3).val (w 4).val (w 5).val
    have hf₀ : f₀ = f.comp (X - C 1) := by
      simp [f₀, f, v, shift, splitCubic, mul_comp, add_comp, X_comp]
    have hg₀ : g₀ = g.comp (X - C 1) := by
      simp [g₀, g, v, shift, splitCubic, mul_comp, add_comp, X_comp]
    have hzero : criticalWronskian f₀ g₀ = 0 := by
      have hh : criticalWronskian f₀ g₀ = (criticalWronskian f g).comp (X - C 1) := by
        rw [hf₀, hg₀]
        simp [criticalWronskian, derivative_comp, sub_comp, mul_comp]
      rw [hh, hW, zero_comp]
    have hz (x : ZMod (p ^ 2)) : rationalValue χ F G x = 0 := by
      have hb : ¬ (IsUnit (F.eval x) ∧ IsUnit (G.eval x)) := by
        intro h
        apply he
        apply (sixthStationaryAt_iff_splitCubic w true).mpr
        refine ⟨E x + 1, ?_⟩
        change IsUnit (f₀.eval (E x + 1)) ∧ IsUnit (g₀.eval (E x + 1)) ∧ _
        have hu₁ : IsUnit (f.eval (E x)) := by simpa only [← hF, eval_map_apply] using h.1.map E
        have hu₂ : IsUnit (g.eval (E x)) := by simpa only [← hG, eval_map_apply] using h.2.map E
        have hrest : let W := criticalWronskian f₀ g₀
            W.eval (E x + 1) = 0 ∧ W.derivative.eval (E x + 1) = 0 ∧
              (true = true → W.derivative.derivative.eval (E x + 1) = 0) := by simp [hzero]
        exact ⟨by simpa [hf₀, eval_comp] using hu₁, by simpa [hg₀, eval_comp] using hu₂, hrest⟩
      unfold rationalValue
      by_cases hf : IsUnit (F.eval x)
      · rw [χ⁻¹.map_nonunit (fun h => hb ⟨hf, h⟩), mul_zero]
      · rw [χ.map_nonunit hf, zero_mul]
    simp_rw [hz, sum_const_zero, norm_zero]
    positivity
  · have hmap : (criticalWronskian F G).map E = criticalWronskian f g := by
      simp [criticalWronskian, ← derivative_map, hF, hG]
    have hd : (criticalWronskian f g).natDegree ≤ 5 := by
      simpa [criticalWronskian, wronskian, f, g, mul_comm] using natDegree_cubic_wronskian_le v
    have hh := norm_rational_prime_power_le_roots (a := 1) (b := 1)
      (by decide) (by decide) χ hχ F G E (hmap ▸ hW)
    dsimp only at hh
    rw [hmap] at hh
    refine hh.trans ?_
    simp only [show 1 + 1 - 1 = 1 by decide, pow_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)

end Conjectures.Goldbach.PetrowYoungBurgessAux

open Conjectures.Goldbach.PetrowYoungBurgessAux

section

open Finset
open scoped Classical

private theorem petrow_short_sum_add {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ZMod q) (A B : ℕ) :
    (∑ b ∈ Finset.Icc 1 (A + B), χ (x + (b : ZMod q))) =
      (∑ b ∈ Finset.Icc 1 A, χ (x + (b : ZMod q))) +
      ∑ b ∈ Finset.Icc 1 B, χ (x + (A : ZMod q) + (b : ZMod q)) := by
  have hUnion : Finset.Icc 1 (A + B) = Finset.Icc 1 A ∪ Finset.Ioc A (A + B) := by
    ext b
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hDisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A (A + B)) := by
    refine disjoint_left.mpr (fun b h1 h2 => ?_)
    exact (not_lt_of_ge (mem_Icc.mp h1).2) (mem_Ioc.mp h2).1
  rw [hUnion, sum_union hDisj]
  congr 1
  symm
  refine sum_bij (fun b _ => A + b) (fun b hb => ?_) ?_ ?_ ?_
  · simp only [mem_Icc, mem_Ioc] at hb ⊢
    omega
  · intro a _ b _ hab
    exact Nat.add_left_cancel hab
  · intro h hh
    simp only [mem_Ioc] at hh
    refine ⟨h - A, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro b _
    rw [Nat.cast_add, add_assoc]

private theorem petrow_sixth_moment_add {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A B : ℕ) :
    (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 (A + B), χ (x + (b : ZMod q))‖ ^ 6) ≤
      32 * ((∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 A, χ (x + (b : ZMod q))‖ ^ 6) +
        ∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ 6) := by
  let f (L : ℕ) (x : ZMod q) := ∑ b ∈ Finset.Icc 1 L, χ (x + (b : ZMod q))
  let a : ZMod q := A
  have hadd (x : ZMod q) : f (A + B) x = f A x + f B (x + a) := petrow_short_sum_add χ x A B
  have haddPow (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (u + v) ^ 6 ≤ 32 * (u ^ 6 + v ^ 6) := by
    let h (i : Fin 2) : ℝ := ![u,v] i
    have hh : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ h i := by
      intro i _
      fin_cases i <;> assumption
    simpa [h, Fin.sum_univ_succ, show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_sum_le_card_mul_sum_pow hh 5
  have hshift : (∑ x : ZMod q, ‖f B (x + a)‖ ^ 6) = ∑ x : ZMod q, ‖f B x‖ ^ 6 :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => ‖f B x‖ ^ 6)
  change ∑ x, ‖f (A + B) x‖ ^ 6 ≤ 32 * ((∑ x, ‖f A x‖ ^ 6) + ∑ x, ‖f B x‖ ^ 6)
  calc
    _ ≤ ∑ x : ZMod q, 32 * (‖f A x‖ ^ 6 + ‖f B (x + a)‖ ^ 6) := by
      refine sum_le_sum fun x _ => ?_
      rw [hadd]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 6).trans
        (haddPow _ _ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [← mul_sum, sum_add_distrib, hshift]

theorem petrow_sixth_moment_of_two_short_windows {p k m L B : ℕ} [Fact p.Prime]
    [NeZero m] (hk : 3 ≤ k) (hcop : (p ^ k).Coprime m) (hL : L ≤ p)
    (hLpow : L ^ 6 ≤ p ^ k) (hB : B ≤ 2 * L)
    (χ : DirichletCharacter ℂ (p ^ k * m)) (hχ : χ.IsPrimitive) :
    (∑ x : ZMod (p ^ k * m), ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod (p ^ k * m)))‖ ^ 6) ≤
      28800 * ((p ^ k * m : ℕ) : ℝ) * (B : ℝ) ^ 3 := by
  let : NeZero (p ^ k * m) := ⟨Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (NeZero.ne m)⟩
  have hmom (D : ℕ) (hD : D ≤ L) := primitive_sixth_moment_of_coprime_prime_power
    (p := p) (k := k) (n := m) (B := D) hk hcop χ hχ (hD.trans hL)
    ((Nat.pow_le_pow_left hD 6).trans hLpow)
  by_cases hb : B ≤ L
  · exact (hmom B hb).trans (by gcongr; norm_num)
  · let A := B - L
    have hA : A ≤ L := by dsimp [A]; omega
    have hBA : B = L + A := by dsimp [A]; omega
    have hAr : (B : ℝ) = (L : ℝ) + (A : ℝ) := by exact_mod_cast hBA
    calc
      _ ≤ 32 * ((∑ x : ZMod (p ^ k * m),
            ‖∑ b ∈ Finset.Icc 1 L, χ (x + (b : ZMod (p ^ k * m)))‖ ^ 6) +
          ∑ x : ZMod (p ^ k * m), ‖∑ b ∈ Finset.Icc 1 A, χ (x + (b : ZMod (p ^ k * m)))‖ ^ 6) :=
        hBA ▸ petrow_sixth_moment_add χ L A
      _ ≤ 32 * (900 * ((p ^ k * m : ℕ) : ℝ) * (L : ℝ) ^ 3 +
            900 * ((p ^ k * m : ℕ) : ℝ) * (A : ℝ) ^ 3) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hmom L le_rfl) (hmom A hA)) (by norm_num)
      _ = 28800 * ((p ^ k * m : ℕ) : ℝ) * ((L : ℝ) ^ 3 + (A : ℝ) ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hAr ▸ (by
          nlinarith only [show 0 ≤ (L : ℝ) ^ 2 * (A : ℝ) by positivity,
                          show 0 ≤ (L : ℝ) * (A : ℝ) ^ 2 by positivity])) (by positivity)

end

def PetrowMissingMoments : Prop :=
  ∀ (r : ℕ), 2 ≤ r → r ≤ 3 → ∀ δ : ℝ, 0 < δ →
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ q → χ.IsPrimitive → χ ≠ 1 → (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ q) →
      ∀ B : ℕ, B ^ (2 * r) ≤ q →
        (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r)) ≤
        K * (q : ℝ) ^ δ * ((q : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt q)

def PetrowMissingSixthMoment : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ q → χ.IsPrimitive → χ ≠ 1 → (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ q) →
      ∀ B : ℕ, B ^ 6 ≤ q →
        (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ 6) ≤
          K * (q : ℝ) ^ δ * ((q : ℝ) * (B : ℝ) ^ 3 + (B : ℝ) ^ 6 * Real.sqrt q)

def PetrowRemainingSixthMoment : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ q → χ.IsPrimitive → χ ≠ 1 → (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ q) →
      (¬ ∃ p : ℕ, p.Prime ∧ q = p ^ 3) → ∀ B : ℕ, B ^ 6 ≤ q →
        (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ 6) ≤
          K * (q : ℝ) ^ δ * ((q : ℝ) * (B : ℝ) ^ 3)

def PetrowResidualBound (growth : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    2 ≤ q → χ.IsPrimitive → χ ≠ 1 → (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ q) →
    (¬ ∃ p : ℕ, p.Prime ∧ q = p ^ 3) → ∀ B : ℕ, B ^ 6 ≤ q →
    (¬ ∃ p k m : ℕ, p.Prime ∧ 3 ≤ k ∧ q = p ^ k * m ∧ (p ^ k).Coprime m ∧ B ≤ p ∧ B ^ 6 ≤ p ^ k) →
      (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ 6) ≤
        growth q * ((q : ℝ) * (B : ℝ) ^ 3)

def PetrowResidualSixthMoment : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ PetrowResidualBound (fun q => K * (q : ℝ) ^ δ)

theorem petrow_residual_of_divisor_bound {C : ℝ} (hC : 0 < C) {a : ℕ} (ha : 0 < a)
    (hM : PetrowResidualBound (fun q => C * (q.divisors.card : ℝ) ^ a)) :
    PetrowResidualSixthMoment := by
  intro δ hδ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨D, hD, hτ⟩ := card_divisors_le_rpow (div_pos hδ ha')
  refine ⟨C * D ^ a, by positivity, ?_⟩
  intro q _ χ hq hprim hne hc hnc B hB hr
  have hq' : q ≠ 0 := by omega
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (q.divisors.card : ℝ)) (hτ q hq') a
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (q : ℝ)),
    div_mul_cancel₀ _ ha'.ne'] at h
  refine (hM q χ hq hprim hne hc hnc B hB hr).trans ?_
  dsimp only
  rw [mul_assoc C (D ^ a)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC.le) (by positivity)

theorem petrow_remaining_of_residual (hresidual : PetrowResidualSixthMoment) :
    PetrowRemainingSixthMoment := by
  intro δ hδ
  obtain ⟨K, hK, hbound⟩ := hresidual δ hδ
  refine ⟨max 900 K, hK.trans_le (le_max_right _ _), ?_⟩
  intro q _ χ hq hprim hne hc hnc B hB
  by_cases hf : ∃ p k m : ℕ, p.Prime ∧ 3 ≤ k ∧ q = p ^ k * m ∧ (p ^ k).Coprime m ∧ B ≤ p ∧ B ^ 6 ≤ p ^ k
  · obtain ⟨p, k, m, hp, hk, hqm, hcop, hBp, hshort⟩ := hf
    subst q
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero m := ⟨fun hm => by simp [hm] at hq⟩
    have hq' : (1 : ℝ) ≤ ((p ^ k * m : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ p ^ k * m by omega)
    have hbase : (900 : ℝ) ≤ max 900 K * ((p ^ k * m : ℕ) : ℝ) ^ δ :=
      (le_max_left _ _).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hq' hδ.le))
    refine (primitive_sixth_moment_of_coprime_prime_power hk hcop χ hprim hBp hshort).trans ?_
    rw [mul_assoc 900]
    exact mul_le_mul_of_nonneg_right hbase (by positivity)
  · refine (hbound q χ hq hprim hne hc hnc B hB hf).trans ?_
    dsimp only
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 900 K) (by positivity)) (by positivity)

theorem petrow_sixth_of_remaining (hremaining : PetrowRemainingSixthMoment) :
    PetrowMissingSixthMoment := by
  intro δ hδ
  obtain ⟨K, hK, hbound⟩ := hremaining δ hδ
  refine ⟨max 800 K, (by norm_num : (0 : ℝ) < 800).trans_le (le_max_left _ _), ?_⟩
  intro q _ χ hq hprim hne hc B hB
  by_cases hcube : ∃ p : ℕ, p.Prime ∧ q = p ^ 3
  · obtain ⟨p, hp, rfl⟩ := hcube
    let _ : Fact p.Prime := ⟨hp⟩
    have hq' : (1 : ℝ) ≤ ((p ^ 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p ^ 3 by omega)
    have hbase : (800 : ℝ) ≤ max 800 K * ((p ^ 3 : ℕ) : ℝ) ^ δ :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hq' hδ.le))
    refine (primitive_sixth_moment_prime_cube χ hprim hB).trans ?_
    rw [Nat.cast_pow]
    calc
      _ ≤ (max 800 K * ((p : ℝ) ^ (3 : ℕ)) ^ δ) * ((p : ℝ) ^ 3 * (B : ℝ) ^ 3) := by
        rw [mul_assoc]
        simpa only [Nat.cast_pow] using
          (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ (p : ℝ) ^ 3 * (B : ℝ) ^ 3))
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine (hbound q χ hq hprim hne hc hcube B hB).trans ?_
    calc
      _ ≤ max 800 K * (q : ℝ) ^ δ * ((q : ℝ) * (B : ℝ) ^ 3) := by
        gcongr
        exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem petrow_missing_moments_of_sixth (hsixth : PetrowMissingSixthMoment) :
    PetrowMissingMoments := by
  intro r hr hr3 δ hδ
  have h : r = 2 ∨ r = 3 := by omega
  rcases h with rfl | rfl
  · obtain ⟨K, hK, hbound⟩ := primitive_fourth_moment_Icc hδ
    exact ⟨K, hK, fun q _ χ _ hprim _ _ B _ => hbound q χ hprim B⟩
  · exact hsixth δ hδ

theorem petrow_frozen_reduction (hremaining : PetrowRemainingSixthMoment) : (letI := Classical.propDecidable;
(∀ (r : ℕ) (ε : ℝ), 1 ≤ r → 0 < ε →
  ∃ C_bur : ℝ, 0 < C_bur ∧
    ∀ (q N H : ℕ) (χ : ℕ → ℂ),
      2 ≤ q → 1 ≤ H →
      (r ≤ 3 ∨ ∀ p : ℕ, p.Prime → ¬(p ^ 3 ∣ q)) →
      χ 1 = 1 →
      (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
      (∀ n : ℕ, χ (n + q) = χ n) →
      (∃ n : ℕ, Nat.Coprime n q ∧ χ n ≠ 1) →
      ‖∑ n ∈ Finset.Icc (N + 1) (N + H), χ n‖ ≤
        C_bur * ((H : ℝ) ^ (1 - 1 / (r : ℝ))) *
          ((q : ℝ) ^ ((((r : ℝ) + 1) / (4 * ((r : ℝ) ^ 2))) + ε))) ∧
(∀ (ε : ℝ), 0 < ε →
  ∃ C_py : ℝ, 0 < C_py ∧
    ∀ (q : ℕ) (χ : ℕ → ℂ) (t : ℝ),
      2 ≤ q →
      χ 1 = 1 →
      (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
      (∀ n : ℕ, χ (n + q) = χ n) →
      (∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
        ∃ a b : ℕ, Nat.Coprime a q ∧ Nat.Coprime b q ∧ a % d = b % d ∧ χ a ≠ χ b) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ‖∑ n ∈ Finset.Icc 1 N,
          χ n * (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((t * Real.log (n : ℝ)) : ℝ) : ℂ))‖ ≤
        C_py * (((q : ℝ) * (1 + |t|)) ^ (((1 : ℝ) / 6) + ε)))) := by
  have hmissing := petrow_missing_moments_of_sixth (petrow_sixth_of_remaining hremaining)
  constructor
  · intro r ε hr hε
    by_cases hr1 : r = 1
    · subst r
      obtain ⟨C, hC, hb⟩ := burgess_r_one ε hε
      refine ⟨C, hC, fun q N H χ hq _ _ h1 h0 hm hp hn => ?_⟩
      have heq : ((1 : ℝ) + 1) / (4 * (1 : ℝ) ^ 2) = 1 / 2 := by norm_num
      simpa only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, mul_one, heq] using
        hb q N H χ hq h1 h0 hm hp hn
    have hr2 : 2 ≤ r := by omega
    by_cases hr3 : r ≤ 3
    · obtain ⟨C, hC, hb⟩ := burgess_of_full_moment hr2 (fun _ => True)
          (fun _ _ => trivial) (fun δ hδ => by
            obtain ⟨K, hK, hc⟩ := cube_free_moment r hr δ hδ
            obtain ⟨L, hL, he⟩ := hmissing r hr2 hr3 δ hδ
            refine ⟨max K L, hK.trans_le (le_max_left _ _), ?_⟩
            intro q _ χ hq hprim hne _ B hB
            by_cases hf : ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q
            · exact (hc q χ hq hprim hne hf B hB).trans (by gcongr; exact le_max_left _ _)
            · push Not at hf
              exact (he q χ hq hprim hne hf B hB).trans (by gcongr; exact le_max_right _ _)) hε
      exact ⟨C, hC, fun q N H χ hq hH _ => hb q N H χ hq hH trivial⟩
    · obtain ⟨C, hC, hb⟩ := burgess_cubefree hr2 hε
      refine ⟨C, hC, fun q N H χ hq hH hqcase => ?_⟩
      exact hb q N H χ hq hH (hqcase.resolve_left hr3)
  · exact eventual_weyl_bound

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Polynomial GoldbachBurgessPrimePower

theorem petrow_sixthStationaryAt_of_normalized {p k l μ B : ℕ}
    (hlk : l ≤ k) (w : Fin 6 → Fin B) (deep : Bool) (x : ℤ) (P : ℤ[X]) :
    let f : ℤ[X] := splitCubic (w 0).val (w 1).val (w 2).val
    let g : ℤ[X] := splitCubic (w 3).val (w 4).val (w 5).val
    criticalWronskian f g = C ((p : ℤ) ^ μ) * P →
    IsUnit ((f.eval x : ℤ) : ZMod (p ^ k)) →
    IsUnit ((g.eval x : ℤ) : ZMod (p ^ k)) →
    (p : ℤ) ^ (l - μ) ∣ P.eval x →
    (p : ℤ) ^ (l - μ) ∣ P.derivative.eval x →
    (deep = true → (p : ℤ) ^ (l - μ) ∣ P.derivative.derivative.eval x) →
    sixthStationaryAt w (p ^ l) deep := by
  intro f g hP hf hg h0 h1 h2
  let E := Int.castRingHom (ZMod (p ^ l))
  let φ := ZMod.castHom (Nat.pow_dvd_pow p hlk) (ZMod (p ^ l))
  have hf' : f.map E = splitCubic ((w 0).val : ZMod (p ^ l)) (w 1).val (w 2).val := by simp [f, splitCubic, E]
  have hg' : g.map E = splitCubic ((w 3).val : ZMod (p ^ l)) (w 4).val (w 5).val := by simp [g, splitCubic, E]
  have hWmap : (criticalWronskian f g).map E =
      criticalWronskian (f.map E) (g.map E) := by
    simp only [criticalWronskian, Polynomial.map_sub, Polynomial.map_mul, derivative_map]
  have hzero (a : ℤ) (ha : (p : ℤ) ^ (l - μ) ∣ a) :
      E ((p : ℤ) ^ μ * a) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [Nat.cast_pow]
    exact (pow_dvd_pow _ (show l ≤ μ + (l - μ) by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul_left _ ha)
  apply (sixthStationaryAt_iff_splitCubic w deep).mpr
  refine ⟨(x : ZMod (p ^ l)), ?_⟩
  simp only [← hf', ← hg', ← hWmap,
    ← show E x = (x : ZMod (p ^ l)) from rfl, eval_map_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change IsUnit ((f.eval x : ℤ) : ZMod (p ^ l))
    simpa only [map_intCast] using hf.map φ
  · change IsUnit ((g.eval x : ℤ) : ZMod (p ^ l))
    simpa only [map_intCast] using hg.map φ
  · rw [hP, eval_mul, eval_C]
    exact hzero _ h0
  · rw [derivative_map, eval_map_apply, hP, derivative_C_mul, eval_mul, eval_C]
    exact hzero _ h1
  · intro h
    rw [derivative_map, derivative_map, eval_map_apply, hP, derivative_C_mul,
      derivative_C_mul, eval_mul, eval_C]
    exact hzero _ (h2 h)

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

theorem petrow_tuple_units_of_nonzero {q B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (w : Fin 6 → Fin B) (hne : tupleCorrelation (r := 3) χ w ≠ 0) :
    let f : ℤ[X] := splitCubic (w 0).val (w 1).val (w 2).val
    let g : ℤ[X] := splitCubic (w 3).val (w 4).val (w 5).val
    ∃ x : ℤ, IsUnit ((f.eval x : ℤ) : ZMod q) ∧ IsUnit ((g.eval x : ℤ) : ZMod q) := by
  intro f g
  rw [tupleCorrelation_eq_cube_rational] at hne
  let a (i : Fin 6) := (shift B (w i) : ZMod q)
  let f' := splitCubic (a 0) (a 1) (a 2)
  let g' := splitCubic (a 3) (a 4) (a 5)
  change (∑ x : ZMod q, rationalValue χ f' g' x) ≠ 0 at hne
  have hex : ∃ x : ZMod q, IsUnit (f'.eval x) ∧ IsUnit (g'.eval x) := by
    by_contra! h
    apply hne
    apply sum_eq_zero
    intro x _
    by_cases hf : IsUnit (f'.eval x)
    · have hg := h x hf
      simp [rationalValue, MulChar.map_nonunit _ hg]
    · simp [rationalValue, MulChar.map_nonunit _ hf]
  obtain ⟨x, hf, hg⟩ := hex
  let y : ℤ := (x + 1).val
  have hy : (y : ZMod q) = x + 1 := by simp [y]
  have hf' : ((f.eval y : ℤ) : ZMod q) = f'.eval x := by
    simp only [f, f', a, splitCubic, eval_mul, eval_add, eval_X, eval_C, Int.cast_mul,
      Int.cast_add, Int.cast_natCast, hy, shift, Nat.cast_add, Nat.cast_one]
    ring
  have hg' : ((g.eval y : ℤ) : ZMod q) = g'.eval x := by
    simp only [g, g', a, splitCubic, eval_mul, eval_add, eval_X, eval_C, Int.cast_mul,
      Int.cast_add, Int.cast_natCast, hy, shift, Nat.cast_add, Nat.cast_one]
    ring
  exact ⟨y, hf' ▸ hf, hg' ▸ hg⟩

theorem petrow_tuple_correlation_content_support {p k μ B : ℕ} [NeZero (p ^ k)]
    (hμ : μ ≤ k) (χ : DirichletCharacter ℂ (p ^ k)) (w : Fin 6 → Fin B) (P : ℤ[X]) :
    let f : ℤ[X] := splitCubic (w 0).val (w 1).val (w 2).val
    let g : ℤ[X] := splitCubic (w 3).val (w 4).val (w 5).val
    criticalWronskian f g = C ((p : ℤ) ^ μ) * P →
    ‖tupleCorrelation (r := 3) χ w‖ ≤
      if sixthStationaryAt w (p ^ μ) false ∧ sixthStationaryAt w (p ^ μ) true
      then ((p ^ k : ℕ) : ℝ) else 0 := by
  intro f g hP
  by_cases hz : tupleCorrelation (r := 3) χ w = 0
  · rw [hz, norm_zero]
    split <;> positivity
  · obtain ⟨x, hf, hg⟩ := petrow_tuple_units_of_nonzero χ w hz
    have hstat (deep : Bool) : sixthStationaryAt w (p ^ μ) deep := by
      apply petrow_sixthStationaryAt_of_normalized hμ w deep x P hP hf hg
      · simp
      · simp
      · simp
    rw [ite_eq_left ⟨hstat false, hstat true⟩]
    exact tupleCorrelation_norm_le_q (r := 3) χ w

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

private theorem petrow_norm_integer_low_cell {p k μ e : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hK : 2 ≤ k - μ) (he : e < (k - μ + 1) / 3)
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (f g H : ℤ[X]) (hg : g.natDegree ≤ 3) (hH : H.natDegree ≤ 2) (hg₃ : g.coeff 3 = 1)
    (hfg : f - g = C ((p : ℤ) ^ μ) * H) :
    let K := k - μ
    let j := (K - e) / 2
    let r := (K - e) % 2
    let β := if p ≤ 3 then 1 else 0
    let h := K - j - r - β
    let E := Int.castRingHom (ZMod (p ^ k))
    let P := criticalWronskian H g
    let F (z : ℕ) := rationalValue χ (f.map E) (g.map E) (z : ZMod (p ^ k))
    let cap := if 3 < p ∧ r = 1 then (p : ℝ) ^ (k - j - 1) * Real.sqrt p else (p : ℝ) ^ (k - j)
    ∀ x : Fin (p ^ j),
      (p : ℤ) ^ e ∣ P.derivative.eval (x.val : ℤ) ∧
        ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval (x.val : ℤ) →
      let block := ∑ y : Fin (p ^ (k - j)), F (x.val + p ^ j * y.val)
      block = 0 ∨
        ((IsUnit ((f.eval (x.val : ℤ) : ℤ) : ZMod (p ^ k)) ∧
          IsUnit ((g.eval (x.val : ℤ) : ℤ) : ZMod (p ^ k))) ∧
          (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) ∧ ‖block‖ ≤ cap) := by
  intro K j r β h E P F cap x hx
  let R := ZMod (p ^ k)
  let G := g.map E
  let A := H.map E
  let z : R := x.val
  let W := criticalWronskian A G
  let U := (A.taylor z).coeff 2 * G.eval z - A.eval z * (G.taylor z).coeff 2
  let cut := k - r - β
  let d := e - β
  have hp : p.Prime := Fact.out
  have hj₀ : 0 < j := by dsimp [j, K]; omega
  have hjk : j < k := by dsimp [j, K]; omega
  have hj₃ : k ≤ μ + 3 * j := by dsimp [j, K]; omega
  have hr : r ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hβ : β ≤ 1 := by dsimp [β]; split <;> omega
  have hcut : cut - (μ + j) = h := by dsimp [cut, h, K]; omega
  have h₂j : cut ≤ μ + 2 * j + d := by dsimp [cut, d, j, r, K]; omega
  have hG : G.natDegree ≤ 3 := natDegree_map_le.trans hg
  have hA : A.natDegree ≤ 2 := natDegree_map_le.trans hH
  have hG₃ : G.coeff 3 = 1 := by rw [coeff_map, hg₃, map_one]
  have hf' : f.map E = G + C ((p ^ μ : ℕ) : R) * A := by
    rw [show f = g + C ((p : ℤ) ^ μ) * H from (sub_eq_iff_eq_add.mp hfg).trans (add_comm _ _)]
    simp [G, A, E]
  have hW : W = P.map E := by
    simp only [W, P, G, A, criticalWronskian, Polynomial.map_sub, Polynomial.map_mul, derivative_map]
  have hUiff (n : ℕ) (hn : n ≤ k) :
      p ^ (n - if p = 2 then 1 else 0) ∣ U.val ↔
        (p : ℤ) ^ n ∣ P.derivative.eval (x.val : ℤ) := by
    rw [← petrow_pow_dvd_val_two_mul_iff hp hn, ← petrow_wronskian_first_identity A G z,
      ← show W = criticalWronskian A G from rfl, hW, derivative_map]
    simpa only [z, E, Int.cast_natCast] using petrow_int_phase_value hn P.derivative (x.val : ℤ)
  have hU : p ^ d ∣ U.val := by
    apply dvd_trans _ ((hUiff e (by omega)).mpr hx.1)
    apply Nat.pow_dvd_pow
    dsimp [d, β]
    by_cases hp₂ : p = 2
    · simp [hp₂]
    · simp [hp₂]
  have htop (hp₃ : 3 < p) (hcut' : cut = k - 1) :
      k ≤ μ + 3 * j ∧ ¬ p ^ (k - (μ + 2 * j)) ∣ U.val := by
    have hb : β = 0 := ite_eq_right (by omega)
    have hr' : r = 1 := by dsimp [cut] at hcut'; omega
    have hexp : k - (μ + 2 * j) = e + 1 := by dsimp [j, r, K] at hr' ⊢; omega
    refine ⟨hj₃, ?_⟩
    rw [hexp]
    have heq := hUiff (e + 1) (by omega)
    rw [ite_eq_right (show p ≠ 2 by omega), Nat.sub_zero] at heq
    exact mt heq.mp hx.2
  have hBound := petrow_norm_scaled_content_cell (p := p) (μ := μ) (j := j) (u := cut) (d := d)
    (by omega) hj₀ hjk (by omega) (by dsimp [cut]; omega) h₂j (by dsimp [cut]; omega)
    χ hχ G A z hG hA hG₃ false hU (fun hp hu _ _ => htop hp hu)
  have hSlope :
      p ^ (cut - (μ + j)) ∣ (W.eval z).val ↔ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) := by
    rw [hcut, hW]
    simpa only [z, E, Int.cast_natCast] using petrow_int_phase_value (by dsimp [h, K]; omega) P (x.val : ℤ)
  let C₀ := IsUnit ((f.eval (x.val : ℤ) : ℤ) : R) ∧ IsUnit ((g.eval (x.val : ℤ) : ℤ) : R)
  have huF : IsUnit ((f.map E).eval z) ↔ IsUnit ((f.eval (x.val : ℤ) : ℤ) : R) := by
    exact Iff.of_eq (congrArg (fun a : R => IsUnit a)
      (by simpa only [z, E, Int.cast_natCast] using petrow_int_phase_eval (p := p) (k := k) f (x.val : ℤ)))
  have huG : IsUnit (G.eval z) ↔ IsUnit ((g.eval (x.val : ℤ) : ℤ) : R) := by
    exact Iff.of_eq (congrArg (fun a : R => IsUnit a)
      (by simpa only [G, z, E, Int.cast_natCast] using petrow_int_phase_eval (p := p) (k := k) g (x.val : ℤ)))
  have hcutiff : (3 < p ∧ cut = k - 1) ↔ (3 < p ∧ r = 1) := by
    constructor <;> rintro ⟨hp', h'⟩ <;> refine ⟨hp', ?_⟩
    · have hb : β = 0 := ite_eq_right (by omega)
      dsimp [cut] at h'
      omega
    · have hb : β = 0 := ite_eq_right (by omega)
      dsimp [cut]
      omega
  change ‖∑ y : Fin (p ^ (k - j)), rationalValue χ (G + C ((p ^ μ : ℕ) : R) * A) G
      (z + ((p ^ j : ℕ) : R) * y.val)‖ ≤
      if IsUnit ((G + C ((p ^ μ : ℕ) : R) * A).eval z) ∧ IsUnit (G.eval z) ∧
        p ^ (cut - (μ + j)) ∣ (W.eval z).val then
        if 3 < p ∧ cut = k - 1 then (p : ℝ) ^ (k - j - 1) * Real.sqrt p else (p : ℝ) ^ (k - j)
        else 0 at hBound
  simp only [← hf', huF, huG, hSlope, hcutiff] at hBound
  have hb0 : ‖∑ y : Fin (p ^ (k - j)), F (x.val + p ^ j * y.val)‖ ≤
      (if C₀ ∧ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) then cap else 0) := by
    simpa only [F, C₀, cap, Nat.cast_add, Nat.cast_mul, G, z, and_assoc] using hBound
  by_cases hc : C₀ ∧ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ)
  · exact Or.inr ⟨hc.1, hc.2, by simpa only [ite_eq_left hc] using hb0⟩
  · refine Or.inl (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
    simpa only [ite_eq_right hc] using hb0

end GoldbachBurgessPrimePower

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

private theorem petrow_norm_integer_low_sum {p k μ e B : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hK : 2 ≤ k - μ) (hsmall : p ≤ 3 → 7 ≤ k - μ) (he : e < (k - μ + 1) / 3)
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (w : Fin 6 → Fin B) (H : ℤ[X]) (hH : H.natDegree ≤ 2) :
    let f : ℤ[X] := splitCubic (w 0).val (w 1).val (w 2).val
    let g : ℤ[X] := splitCubic (w 3).val (w 4).val (w 5).val
    let P := criticalWronskian H g
    let E := Int.castRingHom (ZMod (p ^ k))
    let F (z : ℕ) := rationalValue χ (f.map E) (g.map E) (z : ZMod (p ^ k))
    let K := k - μ
    let j := (K - e) / 2
    let r := (K - e) % 2
    let β := if p ≤ 3 then 1 else 0
    let cap := if 3 < p ∧ r = 1 then (p : ℝ) ^ (k - j - 1) * Real.sqrt p else (p : ℝ) ^ (k - j)
    f - g = C ((p : ℤ) ^ μ) * H →
    criticalWronskian f g = C ((p : ℤ) ^ μ) * P →
    ‖∑ x : Fin (p ^ k), if (p : ℤ) ^ e ∣ P.derivative.eval (x.val : ℤ) ∧
      ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval (x.val : ℤ) then F x.val else 0‖ ≤
      if sixthStationaryAt w (p ^ (μ + e)) false ∧ sixthStationaryAt w (p ^ μ) true
      then cap * ((p : ℝ) ^ β * P.natDegree) else 0 := by
  intro f g P E F K j r β cap hfg hW
  have hg₀ : g.Monic := (Monic.mul (monic_X_add_C _) (monic_X_add_C _)).mul (monic_X_add_C _)
  have hg : g.natDegree = 3 := natDegree_splitCubic _ _ _
  have hg₃ : g.coeff 3 = 1 := by rw [← hg]; exact hg₀
  have hμ : μ ≤ k := by omega
  let C₀ (z : ℕ) := IsUnit ((f.eval (z : ℤ) : ℤ) : ZMod (p ^ k)) ∧
    IsUnit ((g.eval (z : ℤ) : ℤ) : ZMod (p ^ k))
  let support := sixthStationaryAt w (p ^ (μ + e)) false ∧ sixthStationaryAt w (p ^ μ) true
  have hcap : 0 ≤ cap := by dsimp [cap]; split <;> positivity
  refine petrow_norm_low_derivative_stratum hK hsmall (Nat.sub_le _ _) he P F C₀ support cap hcap ?_ ?_
  · exact petrow_norm_integer_low_cell hK he χ hχ f g H hg.le hH hg₃ hfg
  · intro x hx hP hE
    refine ⟨?_, ?_⟩
    · have hme : μ + e ≤ k := by omega
      apply petrow_sixthStationaryAt_of_normalized hme w false (x.val : ℤ) P hW hx.1 hx.2
      · rw [Nat.add_sub_cancel_left]
        apply dvd_trans _ hP
        apply pow_dvd_pow
        by_cases hp' : p ≤ 3
        · simp only [ite_eq_left hp']
          have := hsmall hp'
          omega
        · simp only [ite_eq_right hp']
          omega
      · simpa only [Nat.add_sub_cancel_left] using hE.1
      · simp
    · apply petrow_sixthStationaryAt_of_normalized hμ w true (x.val : ℤ) P hW hx.1 hx.2 <;> simp

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

set_option maxHeartbeats 600000 in
private theorem petrow_deep_scaled_content_stratum {p k μ : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hK : 2 ≤ k - μ) (hsmall : p ≤ 3 → 7 ≤ k - μ)
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (g v : ℤ[X]) (hg : g.natDegree ≤ 3) (hv : v.natDegree ≤ 2) (hg₃ : g.coeff 3 = 1)
    (hv₀ : v.map (Int.castRingHom (ZMod p)) ≠ 0)
    (support : Prop) [Decidable support] :
    let K := k - μ
    let j := (K + 1) / 3
    let δ : ℕ := if K % 3 = 1 then 1 else 0
    let β : ℕ := if p ≤ 3 then 1 else 0
    let R := ZMod (p ^ k)
    let f := g + C ((p : ℤ) ^ μ) * v
    let F := f.map (Int.castRingHom R)
    let G := g.map (Int.castRingHom R)
    let P := criticalWronskian v g
    (∀ x : ℕ, IsUnit (F.eval (x : R)) → IsUnit (G.eval (x : R)) →
      (p : ℤ) ^ j ∣ P.eval (x : ℤ) → (p : ℤ) ^ j ∣ P.derivative.eval (x : ℤ) → support) →
    ‖∑ x : Fin (p ^ k), if (p : ℤ) ^ j ∣ P.derivative.eval (x.val : ℤ)
      then rationalValue χ F G (x.val : R) else 0‖ ≤
      if support then
        (if 3 < p ∧ δ = 1 then (p : ℝ) ^ (k - j - 1) * (2 * (p : ℝ) ^ (2 / 3 : ℝ))
          else (p : ℝ) ^ (k - j)) * ((p : ℝ) ^ β * P.derivative.natDegree)
      else 0 := by
  intro K j δ β R f F G P hSupport
  have hp : p.Prime := Fact.out
  let E := Int.castRingHom R
  let V := v.map E
  let d := j - β
  let h := K - j - δ - β
  let u := μ + j + h
  let M := if 3 < p ∧ δ = 1 then (p : ℝ) ^ (k - j - 1) * (2 * (p : ℝ) ^ (2 / 3 : ℝ))
    else (p : ℝ) ^ (k - j)
  have hμ : μ ≤ k := by omega
  have hjk : j < k := by dsimp only [j, K]; omega
  have hj : β + 1 ≤ j := by
    by_cases hs : p ≤ 3
    · have hs' := hsmall hs
      simp only [β, ite_eq_left hs, j, K]; omega
    · simp only [β, ite_eq_right hs, j, K]; omega
  have hJ : j ≤ h := by
    have hbase : 2 ≤ K := hK
    by_cases hs : p ≤ 3
    · have hs' : 7 ≤ K := hsmall hs
      simp only [h, β, ite_eq_left hs, δ, j]
      split <;> omega
    · simp only [h, β, ite_eq_right hs, δ, j]
      split <;> omega
  have hb : β ≤ 1 := by dsimp only [β]; split <;> omega
  have hr : δ ≤ 1 := by dsimp only [δ]; split <;> omega
  have hrK : K ≤ 3 * j + δ := by dsimp only [j, δ]; split <;> omega
  have h4 : k ≤ μ + 4 * j := by dsimp only [j, K]; omega
  have hu : u ≤ k := by dsimp only [u, h, K]; omega
  have h₂ : u ≤ μ + 2 * j + d := by dsimp only [u, h, d]; omega
  have h₃ : u ≤ μ + 3 * j := by dsimp only [u, h]; omega
  have hcut : u - (μ + j) = h := by dsimp only [u]; omega
  have htop : (3 < p ∧ u = k - 1) ↔ (3 < p ∧ δ = 1) := by
    by_cases hp' : 3 < p
    · have hp'' : ¬ p ≤ 3 := by omega
      have hb' : β = 0 := by simp [β, hp'']
      have hK' : K = k - μ := rfl
      dsimp only [u, h]
      rw [hb']
      omega
    · simp [hp']
  have hf : F = G + C ((p ^ μ : ℕ) : R) * V := by
    change (g + C ((p : ℤ) ^ μ) * v).map E = g.map E + C ((p ^ μ : ℕ) : R) * v.map E
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_pow, map_natCast, Nat.cast_pow]
  have hG : G.natDegree ≤ 3 := natDegree_map_le.trans hg
  have hV : V.natDegree ≤ 2 := natDegree_map_le.trans hv
  have hG₃ : G.coeff 3 = 1 := by change (g.map E).coeff 3 = 1; rw [coeff_map, hg₃, map_one]
  have hP : criticalWronskian V G = P.map E := by
    simp only [P, criticalWronskian, V, G, E, Polynomial.map_sub, Polynomial.map_mul, derivative_map]
  let A (x : ℕ) := IsUnit (F.eval (x : R)) ∧ IsUnit (G.eval (x : R))
  have hA (x : ℕ) (hx : IsUnit (G.eval (x : R))) : ¬ (p : ℤ) ∣ g.eval (x : ℤ) := by
    intro hd
    let E₁ := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
    have hx' : IsUnit (E₁ (G.eval (x : R))) := hx.map E₁
    have hz : E₁ (G.eval (x : R)) = 0 := by
      rw [show G.eval (x : R) = ((g.eval (x : ℤ) : ℤ) : R) by
        simpa only [G, Int.cast_natCast] using petrow_int_phase_eval (p := p) (k := k) g (x : ℤ),
        map_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    exact hx'.ne_zero hz
  have hM : 0 ≤ M := by dsimp only [M]; split <;> positivity
  apply petrow_norm_deep_derivative_stratum (j := j) (h := h) hjk.le hj hJ v g hv hg hg₃ hv₀
    (fun x => rationalValue χ F G (x : R)) A (fun x hx => hA x hx.2) support M hM
  · intro x hx
    let z : R := x.val
    let U := (V.taylor z).coeff 2 * G.eval z - V.eval z * (G.taylor z).coeff 2
    let W := criticalWronskian V G
    have hU : p ^ d ∣ U.val := by
      have hW : p ^ j ∣ (W.derivative.eval z).val := by
        rw [show W.derivative = P.derivative.map E by change (criticalWronskian V G).derivative = _; rw [hP, derivative_map]]
        simpa only [z, E, Int.cast_natCast] using
          (petrow_int_phase_value (p := p) (k := k) hjk.le P.derivative (x.val : ℤ)).mpr hx
      rw [petrow_wronskian_first_identity] at hW
      have hz := (petrow_pow_dvd_val_two_mul_iff hp hjk.le U).mp hW
      apply (Nat.pow_dvd_pow p ?_).trans hz
      by_cases h₂ : p = 2
      · subst p; simp [d, β]
      · simp [d, h₂]
    have hSlope : p ^ (u - (μ + j)) ∣ (W.eval z).val ↔ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) := by
      rw [hcut, show W = P.map E from hP]
      simpa only [z, E, Int.cast_natCast] using
        petrow_int_phase_value (p := p) (k := k) (d := h) (by dsimp only [h, K]; omega) P (x.val : ℤ)
    have hCell := petrow_norm_scaled_content_cell (μ := μ) (j := j) (u := u) (d := d)
      (by omega) (by omega) hjk h4 hu h₂ h₃ χ hχ G V z hG hV hG₃ true hU
    have hcell := hCell (by
      intro hp' hu' hs hgz
      have hr' : δ = 1 := (htop.mp ⟨hp', hu'⟩).2
      have hb' : β = 0 := by simp [β, show ¬ p ≤ 3 by omega]
      have hj' : K = 3 * j + 1 := by
        have hh : K % 3 = 1 := by
          by_contra! hn
          simp [δ, hn] at hr'
        dsimp only [j]; omega
      have hroot := hSlope.mp hs
      have htwo : ¬ (p : ℤ) ^ 1 ∣ (2 : ℤ) := by
        rw [pow_one]
        intro hd
        have hh : p ∣ 2 := by exact_mod_cast hd
        have hp₂ := Nat.le_of_dvd (by decide) hh
        omega
      have hprec := petrow_wronskian_second_precision v g (x.val : ℤ) hv hg hg₃ hv₀ (hA x.val hgz)
        (by decide : 0 < 1) htwo
        ((pow_dvd_pow _ (by omega : 1 ≤ h)).trans hroot)
        ((pow_dvd_pow _ (by omega : 1 ≤ j)).trans hx)
      refine ⟨by dsimp only [K] at hj'; omega, ?_, ?_, ?_⟩
      · change IsUnit (V.eval z)
        rw [show V.eval z = ((v.eval (x.val : ℤ) : ℤ) : R) by
          simpa only [V, z, Int.cast_natCast] using petrow_int_phase_eval (p := p) (k := k) v (x.val : ℤ)]
        exact petrow_intCast_primePower_unit hp hprec.1 k
      · exact (dvd_pow_self p (by dsimp only [d]; omega)).trans hU
      · have hv : p ^ h ∣ (W.eval z).val := by rw [hcut] at hs; exact hs
        have hz := (Nat.pow_dvd_pow p (by omega : 1 ≤ h)).trans hv
        simpa only [pow_one] using hz)
    have hn :
        ‖∑ y : Fin (p ^ (k - j)), rationalValue χ F G (↑(x.val + p ^ j * y.val) : R)‖ ≤
          if A x.val ∧ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) then M else 0 := by
      have hSlope' : p ^ (u - (μ + j)) ∣ ((criticalWronskian V G).eval (x.val : R)).val ↔
          (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) := hSlope
      simpa only [hf, Nat.cast_add, Nat.cast_mul, z, A, M, hSlope', htop, ite_true, and_assoc] using hcell
    by_cases ha : A x.val ∧ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ)
    · rw [ite_eq_left ha] at hn
      exact Or.inr ⟨ha.1, ha.2, hn⟩
    · rw [ite_eq_right ha] at hn
      exact Or.inl (norm_le_zero_iff.mp hn)
  · intro x hAx hx hx'
    exact hSupport x.val hAx.1 hAx.2 ((pow_dvd_pow _ hJ).trans hx) hx'

end GoldbachBurgessPrimePower

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

private theorem petrow_tupleCorrelation_integer_cubics {q B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (w : Fin 6 → Fin B) :
    let f : ℤ[X] := splitCubic (w 0).val (w 1).val (w 2).val
    let g : ℤ[X] := splitCubic (w 3).val (w 4).val (w 5).val
    let E := Int.castRingHom (ZMod q)
    tupleCorrelation (r := 3) χ w =
      ∑ x : Fin q, rationalValue χ (f.map E) (g.map E) (x.val : ZMod q) := by
  intro f g E
  rw [tupleCorrelation_eq_cube_rational]
  let a (i : Fin 6) := (shift B (w i) : ZMod q)
  let f' := splitCubic (a 0) (a 1) (a 2)
  let g' := splitCubic (a 3) (a 4) (a 5)
  change (∑ x : ZMod q, rationalValue χ f' g' x) = _
  rw [cube_fin_sum q (rationalValue χ (f.map E) (g.map E))]
  have h (x : ZMod q) : rationalValue χ f' g' x = rationalValue χ (f.map E) (g.map E) (x + 1) := by
    unfold rationalValue
    congr 2 <;> simp [f, g, f', g', a, E, splitCubic, shift] <;> ring
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (rationalValue χ (f.map E) (g.map E))

private theorem petrow_splitCubic_coeff_three (a b c : ℤ) :
    (splitCubic a b c).coeff 3 = 1 := by
  rw [← natDegree_splitCubic a b c]
  exact ((monic_X_add_C a).mul (monic_X_add_C b)).mul (monic_X_add_C c)

end Conjectures.Goldbach.PetrowYoungBurgessAux

open Conjectures.Goldbach.PetrowYoungBurgessAux

section

open Finset Polynomial
open scoped Classical

private theorem petrow_prime_of_index {q : ℕ} (p : q.primeFactors) : p.val.Prime :=
  Nat.prime_of_mem_primeFactors p.property

private theorem petrow_factorization_pos {q : ℕ} (p : q.primeFactors) :
    0 < q.factorization p.val := by
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp p.property)

private theorem petrow_primePower_product {q : ℕ} (e : q.primeFactors → ℕ) :
    0 < ∏ p, p.val ^ e p :=
  prod_pos fun p _ => pow_pos (petrow_prime_of_index p).pos _

private theorem petrow_factorization_product {q : ℕ} (e : q.primeFactors → ℕ) (p : ℕ) :
    (∏ r, r.val ^ e r).factorization p =
      if h : p ∈ q.primeFactors then e ⟨p,h⟩ else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun r _ => pow_ne_zero _ (petrow_prime_of_index r).ne_zero)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with hp
  · rw [sum_eq_single (⟨p,hp⟩ : q.primeFactors)]
    · simp [Nat.Prime.factorization_self (petrow_prime_of_index (⟨p,hp⟩ : q.primeFactors))]
    · intro r _ hr
      have hpr : r.val ≠ p := fun h => hr (Subtype.ext h)
      simp [(petrow_prime_of_index r).factorization, Finsupp.single_eq_of_ne (Ne.symm hpr)]
    · simp
  · apply sum_eq_zero
    intro r _
    have hpr : r.val ≠ p := fun h => hp (h ▸ r.property)
    simp [(petrow_prime_of_index r).factorization, Finsupp.single_eq_of_ne (Ne.symm hpr)]

private theorem petrow_primePower_product_dvd {q : ℕ} (hq : q ≠ 0) (e : q.primeFactors → ℕ)
    (he : ∀ p, e p ≤ q.factorization p.val) :
    (∏ p, p.val ^ e p) ∣ q := by
  refine (Nat.factorization_le_iff_dvd (petrow_primePower_product e).ne' hq).mp ?_
  intro p
  rw [petrow_factorization_product]
  split_ifs with hp
  · exact he ⟨p,hp⟩
  · exact Nat.zero_le _

private theorem petrow_coprime_primePower_products {q : ℕ} (e f : q.primeFactors → ℕ)
    (h : ∀ p, e p = 0 ∨ f p = 0) :
    (∏ p, p.val ^ e p).Coprime (∏ p, p.val ^ f p) := by
  rw [Nat.coprime_prod_left_iff]
  intro p _
  rw [Nat.coprime_prod_right_iff]
  intro r _
  by_cases hr : p = r
  · subst r
    rcases h p with hp | hp <;> simp [hp]
  · have hpr : p.val ≠ r.val := fun h => hr (Subtype.ext h)
    exact ((petrow_prime_of_index p).coprime_iff_not_dvd.mpr fun hd =>
      hpr (((Nat.dvd_prime (petrow_prime_of_index r)).mp hd).resolve_left
        (petrow_prime_of_index p).ne_one)).pow _ _

private theorem petrow_stationary_primePower_product {q B : ℕ} (hq : q ≠ 0)
    (e : q.primeFactors → ℕ) (he : ∀ p, e p ≤ q.factorization p.val)
    {w : Fin 6 → Fin B} {deep : Bool}
    (hw : ∀ p, sixthStationaryAt w (p.val ^ e p) deep) :
    sixthStationaryAt w (∏ p, p.val ^ e p) deep := by
  refine sixthStationaryAt_of_primePowers (petrow_primePower_product e).ne' ?_
  intro p k hp hk hd
  have hpq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p hk.ne').trans (hd.trans (petrow_primePower_product_dvd hq e he)), hq⟩
  have hf := (Nat.factorization_le_iff_dvd (pow_ne_zero k hp.ne_zero)
    (petrow_primePower_product e).ne').mpr hd p
  rw [Nat.factorization_pow_self hp, petrow_factorization_product, dite_eq_left hpq] at hf
  exact sixthStationaryAt_of_dvd (Nat.pow_dvd_pow p hf) (hw ⟨p,hpq⟩)

private theorem petrow_int_dvd_primePower_product {q : ℕ} (e : q.primeFactors → ℕ)
    (z : ℤ) (hz : ∀ p, ((p.val ^ e p : ℕ) : ℤ) ∣ z) :
    ((∏ p, p.val ^ e p : ℕ) : ℤ) ∣ z := by
  have hco : Pairwise (fun p r : q.primeFactors => (p.val ^ e p).Coprime (r.val ^ e r)) := by
    intro p r hpr
    have hpr' : p.val ≠ r.val := fun h => hpr (Subtype.ext h)
    exact ((petrow_prime_of_index p).coprime_iff_not_dvd.mpr fun hd =>
      hpr' (((Nat.dvd_prime (petrow_prime_of_index r)).mp hd).resolve_left
        (petrow_prime_of_index p).ne_one)).pow _ _
  push_cast
  exact Fintype.prod_dvd_of_coprime (fun p r h => (hco h).isCoprime) hz

private theorem petrow_real_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (v : ℝ) :
    (∏ i ∈ s, f i) ^ v = ∏ i ∈ s, f i ^ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Real.mul_rpow (hf i) (prod_nonneg fun j _ => hf j), ih]

private theorem petrow_stationary_swap {B s : ℕ} {w : Fin 6 → Fin B} {deep : Bool}
    (hw : sixthStationaryAt w s deep) :
    sixthStationaryAt (fun i => w (Equiv.swap (1 : Fin 6) 2 i)) s deep := by
  rw [sixthStationaryAt_iff_splitCubic] at hw ⊢
  let π := Equiv.swap (1 : Fin 6) 2
  change ∃ x : ZMod s,
    let f := splitCubic ((w (π 0)).val : ZMod s) (w (π 1)).val (w (π 2)).val
    let g := splitCubic ((w (π 3)).val : ZMod s) (w (π 4)).val (w (π 5)).val
    let W := GoldbachBurgessPrimePower.criticalWronskian f g
    IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ W.eval x = 0 ∧ W.derivative.eval x = 0 ∧
      (deep = true → W.derivative.derivative.eval x = 0)
  have hf : splitCubic ((w 0).val : ZMod s) (w 2).val (w 1).val =
      splitCubic ((w 0).val : ZMod s) (w 1).val (w 2).val := by
    unfold splitCubic
    ac_rfl
  simpa only [show π 0 = 0 by decide, show π 1 = 2 by decide, show π 2 = 1 by decide,
    show π 3 = 3 by decide, show π 4 = 4 by decide, show π 5 = 5 by decide, hf] using hw

private theorem petrow_correlation_perm {q B : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : Fin 6 → Fin B) (π : Equiv.Perm (Fin 6))
    (h : (∀ i, (3 ≤ (π i).val) ↔ 3 ≤ i.val) ∨ (∀ i, (3 ≤ (π i).val) ↔ ¬ 3 ≤ i.val)) :
    ‖tupleCorrelation (r := 3) χ (fun i => w (π i))‖ = ‖tupleCorrelation (r := 3) χ w‖ := by
  simp only [tupleCorrelation, complete_correlation, decide_eq_true_eq]
  rcases h with h | h
  · congr 1
    apply sum_congr rfl
    intro x _
    let f (i : Fin 6) := if 3 ≤ i.val then star (χ (x + (shift B (w i) : ZMod q)))
      else χ (x + (shift B (w i) : ZMod q))
    refine Eq.trans ?_ (Equiv.prod_comp π f)
    apply prod_congr rfl
    intro i _
    simp [f, h i]
  · have heq (x : ZMod q) :
        (∏ i : Fin 6, if 3 ≤ i.val then star (χ (x + (shift B (w (π i)) : ZMod q)))
          else χ (x + (shift B (w (π i)) : ZMod q))) =
        (starRingEnd ℂ) (∏ i : Fin 6, if 3 ≤ i.val then
          star (χ (x + (shift B (w i) : ZMod q))) else χ (x + (shift B (w i) : ZMod q))) := by
      let f (i : Fin 6) := if 3 ≤ i.val then star (χ (x + (shift B (w i) : ZMod q)))
        else χ (x + (shift B (w i) : ZMod q))
      change _ = (starRingEnd ℂ) (∏ i, f i)
      rw [← Equiv.prod_comp π f, map_prod]
      apply prod_congr rfl
      intro i _
      by_cases hi : 3 ≤ i.val <;> simp [f, h i, hi]
    simp_rw [heq, ← map_sum]
    exact Complex.norm_conj _

private theorem petrow_anchor_perm (i : Fin 6) : ∃ π : Equiv.Perm (Fin 6),
    π 0 = i ∧ ((∀ j, (3 ≤ (π j).val) ↔ 3 ≤ j.val) ∨
      (∀ j, (3 ≤ (π j).val) ↔ ¬ 3 ≤ j.val)) := by
  fin_cases i
  · exact ⟨Equiv.refl _, rfl, Or.inl (fun j => Iff.rfl)⟩
  · exact ⟨Equiv.swap 0 1, by decide, Or.inl (by decide)⟩
  · exact ⟨Equiv.swap 0 2, by decide, Or.inl (by decide)⟩
  · exact ⟨(Equiv.swap 0 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 2 5)),
      by decide, Or.inr (by decide)⟩
  · exact ⟨(Equiv.swap 0 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 2 5)),
      by decide, Or.inr (by decide)⟩
  · exact ⟨(Equiv.swap 0 5).trans ((Equiv.swap 1 4).trans (Equiv.swap 2 3)),
      by decide, Or.inr (by decide)⟩

private theorem petrow_anchor_sum_eq {q B : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (i : Fin 6) :
    (∑ w ∈ (univ : Finset (Fin 6 → Fin B)).filter (fun w => ∀ j, j ≠ i → w j ≠ w i),
      ‖tupleCorrelation (r := 3) χ w‖) =
    (∑ w ∈ (univ : Finset (Fin 6 → Fin B)).filter (fun w => ∀ j, j ≠ 0 → w j ≠ w 0),
      ‖tupleCorrelation (r := 3) χ w‖) := by
  classical
  obtain ⟨π, hπ, hsign⟩ := petrow_anchor_perm i
  let π' : (Fin 6 → Fin B) ≃ (Fin 6 → Fin B) := Equiv.arrowCongr π.symm (Equiv.refl _)
  have happ (w : Fin 6 → Fin B) (j : Fin 6) : π' w j = w (π j) := rfl
  simp only [sum_filter]
  rw [← Equiv.sum_comp π' (fun w : Fin 6 → Fin B =>
    if ∀ j, j ≠ 0 → w j ≠ w 0 then ‖tupleCorrelation (r := 3) χ w‖ else 0)]
  apply sum_congr rfl
  intro w _
  have hcond : (∀ j, j ≠ 0 → π' w j ≠ π' w 0) ↔ ∀ j, j ≠ i → w j ≠ w i := by
    simp only [happ, hπ]
    constructor
    · intro h j hj
      have hneq : π.symm j ≠ 0 := fun he => hj (by simpa [hπ] using congrArg π he)
      simpa using h (π.symm j) hneq
    · intro h j hj
      exact h (π j) (fun he => hj (π.injective (he.trans hπ.symm)))
  simp_rw [hcond]
  split_ifs
  · exact (petrow_correlation_perm χ w π hsign).symm
  · rfl

private theorem petrow_anchor_modulus {n : ℕ} (hn : 0 < n) :
    ∃ (s : ℕ) (double : Bool), 0 < s ∧ s ∣ n ∧ n ≤ 2 * s ∧
      (if double then 2 * s else s) = n ∧ (double = false → IsUnit (2 : ZMod s)) := by
  by_cases h : 2 ∣ n
  · obtain ⟨s, hs⟩ := h
    refine ⟨s, true, by omega, ?_, by omega, by simpa using hs.symm, fun h => by cases h⟩
    exact ⟨2, by omega⟩
  · refine ⟨n, false, hn, dvd_refl _, by omega, rfl, fun _ => ?_⟩
    exact (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr h)

private theorem petrow_anchor_count {B s m : ℕ} {d : Fin 6 → ℕ}
    (hs : 0 < s) (hm : 0 < m) (hd : ∀ i, 0 < d i)
    (hCd : ∀ i, s.Coprime (d i)) (hCm : m.Coprime (d 3 * d 4 * d 5))
    (double : Bool) (hTwo : double = false → IsUnit (2 : ZMod s))
    (S : Finset (Fin 6 → Fin B))
    (hS : ∀ w ∈ S, (∀ i, i ≠ 0 → w i ≠ w 0 ∧ (d i : ℤ) ∣ sixthDifference w i) ∧
      sixthStationaryAt w (if double then 2 * s else s) false ∧ sixthStationaryAt w m true) :
    let M := m * (d 3 * d 4 * d 5)
    let D := d 1 * d 2 * d 3 * d 4 * d 5
    (S.card : ℝ) ≤ 96 * (M.divisors.card : ℝ) ^ 2 * (9 : ℝ) ^ s.primeFactors.card *
      ((B : ℝ) ^ 6 / ((s : ℝ) * m * D) +
        (B : ℝ) ^ 5 * (min (d 1) (d 2) : ℕ) / ((m : ℝ) * D)) := by
  intro M D
  classical
  let π : Equiv.Perm (Fin 6) := if d 1 ≤ d 2 then Equiv.refl _ else Equiv.swap 1 2
  let σ : (Fin 6 → Fin B) ≃ (Fin 6 → Fin B) := Equiv.arrowCongr π.symm (Equiv.refl _)
  let T := S.map σ.toEmbedding
  have hπ₀ : π 0 = 0 := by unfold π; split_ifs <;> decide
  have hπ₃ : π 3 = 3 := by unfold π; split_ifs <;> decide
  have hπ₄ : π 4 = 4 := by unfold π; split_ifs <;> decide
  have hπ₅ : π 5 = 5 := by unfold π; split_ifs <;> decide
  have hπmin : d (π 1) = min (d 1) (d 2) := by
    unfold π
    split_ifs with h
    · rw [min_eq_left h]
      rfl
    · rw [min_eq_right (le_of_not_ge h)]
      rw [Equiv.swap_apply_left]
  have hπpair : d (π 1) * d (π 2) = d 1 * d 2 := by
    unfold π
    split_ifs with h
    · rfl
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
  have happ (w : Fin 6 → Fin B) (j : Fin 6) : σ w j = w (π j) := rfl
  have hstation {w : Fin 6 → Fin B} {n : ℕ} {deep : Bool} (h : sixthStationaryAt w n deep) :
      sixthStationaryAt (σ w) n deep := by
    change sixthStationaryAt (fun j => w (π j)) n deep
    unfold π
    split_ifs
    · exact h
    · exact petrow_stationary_swap h
  have hbound := card_sixthStationary_anchor_collisions_le hs hm (hd (π 1)) (hd (π 2))
    (hd 3) (hd 4) (hd 5) (hCd (π 1)) hCm double hTwo T (by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
      obtain ⟨hc, hs', hm'⟩ := hS w hw
      have hj (j : Fin 6) (hj : j ≠ 0) :
          σ w j ≠ σ w 0 ∧ (d (π j) : ℤ) ∣ sixthDifference (σ w) j := by
        have hneq : π j ≠ 0 := fun he => hj (π.injective (he.trans hπ₀.symm))
        simpa only [sixthDifference, happ, hπ₀] using hc (π j) hneq
      exact ⟨(hj 2 (by decide)).1, (hj 3 (by decide)).1, (hj 4 (by decide)).1, (hj 5 (by decide)).1,
        (hj 1 (by decide)).2, (hj 2 (by decide)).2,
        by change (d 3 : ℤ) ∣ sixthDifference (σ w) 3; simpa only [hπ₃] using (hj 3 (by decide)).2,
        by change (d 4 : ℤ) ∣ sixthDifference (σ w) 4; simpa only [hπ₄] using (hj 4 (by decide)).2,
        by change (d 5 : ℤ) ∣ sixthDifference (σ w) 5; simpa only [hπ₅] using (hj 5 (by decide)).2,
        hstation hs', hstation hm'⟩)
  dsimp only at hbound
  rw [hπpair, hπmin] at hbound
  simpa only [T, card_map] using hbound

private abbrev PetrowSixthStratum (_ : ℕ) (k : ℕ) := Fin 6 × Fin (k + 1) × Fin (k + 1)

private noncomputable def petrow_primePower_weight (C : ℝ) (p k : ℕ)
    (a b : Fin (k + 1)) : ℝ :=
  C * min ((p : ℝ) ^ k) (min (Real.sqrt ((p : ℝ) ^ k) * ((p : ℝ) ^ a.val * (p : ℝ) ^ b.val))
    (((p : ℝ) ^ k) ^ (2 / 3 : ℝ) * (p : ℝ) ^ b.val))

private noncomputable def petrow_local_weight (C : ℝ) (p k : ℕ) (r : PetrowSixthStratum p k) : ℝ :=
  if k = 1 then C * (if r.1 = 0 then Real.sqrt p else (p : ℝ))
  else petrow_primePower_weight C p k r.2.1 r.2.2

private def petrow_local_support {B : ℕ} (p k : ℕ)
    (r : PetrowSixthStratum p k) (w : Fin 6 → Fin B) : Prop :=
  if k = 1 then r.1 = 0 ∨ (w r.1).val ≡ (w 0).val [MOD p]
  else sixthStationaryAt w (p ^ r.2.1.val) false ∧ sixthStationaryAt w (p ^ r.2.2.val) true

private theorem petrow_local_weight_nonneg {C : ℝ} (hC : 0 ≤ C) (p k : ℕ)
    (r : PetrowSixthStratum p k) : 0 ≤ petrow_local_weight C p k r := by
  unfold petrow_local_weight petrow_primePower_weight
  split_ifs <;> positivity

private theorem petrow_local_sum {B : ℕ} {C : ℝ} (hC : 6 ≤ C)
    (hlocal : ∀ p k : ℕ, p.Prime → 2 ≤ k → ∀ [NeZero (p ^ k)]
      (ψ : DirichletCharacter ℂ (p ^ k)), ψ.IsPrimitive → ∀ w : Fin 6 → Fin B,
      (∀ j, j ≠ 0 → w j ≠ w 0) →
      ‖tupleCorrelation (r := 3) ψ w‖ ≤ ∑ a : Fin (k+1), ∑ b : Fin (k+1),
        if sixthStationaryAt w (p ^ a.val) false ∧ sixthStationaryAt w (p ^ b.val) true
          then petrow_primePower_weight C p k a b else 0)
    (p k : ℕ) (hp : p.Prime) (hk : 0 < k) [NeZero (p ^ k)]
    (ψ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (w : Fin 6 → Fin B)
    (hw : ∀ j, j ≠ 0 → w j ≠ w 0) :
    ‖tupleCorrelation (r := 3) ψ w‖ ≤
      ∑ r : PetrowSixthStratum p k,
        if petrow_local_support p k r w then petrow_local_weight C p k r else 0 := by
  classical
  simp only [PetrowSixthStratum, Fintype.sum_prod_type]
  by_cases h : k = 1
  · subst k
    have hprime (n : ℕ) [NeZero n] (hn : n = p)
        (ψ : DirichletCharacter ℂ n) (hψ : ψ.IsPrimitive) :
        ‖tupleCorrelation (r := 3) ψ w‖ ≤ 6 * Real.sqrt p + ∑ j ∈ univ.erase (0 : Fin 6),
          if (w j).val ≡ (w 0).val [MOD p] then (p : ℝ) else 0 := by
      subst n
      exact sixth_prime_correlation_anchor_le hp ψ hψ w 0
    let f (j : Fin 6) : ℝ :=
      if j = 0 ∨ (w j).val ≡ (w 0).val [MOD p] then
        C * (if j = 0 then Real.sqrt p else (p : ℝ)) else 0
    calc
      _ ≤ 6 * Real.sqrt p + ∑ j ∈ univ.erase (0 : Fin 6),
          if (w j).val ≡ (w 0).val [MOD p] then (p : ℝ) else 0 :=
        hprime (p ^ 1) (pow_one _) ψ hψ
      _ ≤ (∑ j ∈ univ.erase (0 : Fin 6), f j) + f 0 := by
        rw [add_comm]
        apply add_le_add
        · refine sum_le_sum fun j hj => ?_
          have hj' := (mem_erase.mp hj).1
          simp only [f, hj', false_or, ite_false]
          split_ifs
          · exact le_mul_of_one_le_left (by positivity) (by linarith)
          · rfl
        · simp only [f, true_or, ite_true]
          exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)
      _ = ∑ j, f j := sum_erase_add univ f (mem_univ _)
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        simp only [petrow_local_support, petrow_local_weight]
        change f j ≤ ∑ _a : Fin (1 + 1), ∑ _b : Fin (1 + 1), f j
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        have hf : 0 ≤ f j := by simp only [f]; split_ifs <;> positivity
        linarith
  · have h' : 2 ≤ k := by omega
    refine (hlocal p k hp h' ψ hψ w hw).trans ?_
    have hsum := single_le_sum (f := fun j : Fin 6 => ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
      if petrow_local_support p k (j, a, b) w then petrow_local_weight C p k (j, a, b) else 0)
      (fun j _ => sum_nonneg fun a _ => sum_nonneg fun b _ => by
        split_ifs <;> simp [petrow_local_weight_nonneg (by linarith : 0 ≤ C)]) (mem_univ (0 : Fin 6))
    simpa only [petrow_local_support, petrow_local_weight, h, ite_false] using hsum

private def petrow_sExponent {p k : ℕ} (r : PetrowSixthStratum p k) :=
  if k = 1 then 0 else r.2.1.val

private def petrow_mExponent {p k : ℕ} (r : PetrowSixthStratum p k) :=
  if k = 1 then 0 else r.2.2.val

private def petrow_dExponent {p k : ℕ} (r : PetrowSixthStratum p k) (j : Fin 6) :=
  if k = 1 ∧ r.1 = j ∧ j ≠ 0 then 1 else 0

private def petrow_collisionExponent {p k : ℕ} (r : PetrowSixthStratum p k) :=
  if k = 1 ∧ r.1 ≠ 0 then 1 else 0

private theorem petrow_collisionExponent_sum {p k : ℕ} (r : PetrowSixthStratum p k) :
    petrow_collisionExponent r = petrow_dExponent r 1 + petrow_dExponent r 2 +
      petrow_dExponent r 3 + petrow_dExponent r 4 + petrow_dExponent r 5 := by
  obtain ⟨j,a,b⟩ := r
  by_cases h : k = 1
  · fin_cases j <;> simp [petrow_collisionExponent, petrow_dExponent, h, Fin.reduceFinMk]
  · simp [petrow_collisionExponent, petrow_dExponent, h]

private theorem petrow_local_weight_budget {C : ℝ} (hC : 0 ≤ C)
    {p k : ℕ} (hp : p.Prime) (r : PetrowSixthStratum p k) :
    let Q := (p : ℝ) ^ k
    let s := (p : ℝ) ^ petrow_sExponent r
    let m := (p : ℝ) ^ petrow_mExponent r
    let D := (p : ℝ) ^ petrow_collisionExponent r
    petrow_local_weight C p k r ≤ C * (Real.sqrt Q * s * m * Real.sqrt D) ∧
      petrow_local_weight C p k r ≤ C * (Q ^ (2 / 3 : ℝ) * m * Real.sqrt D) ∧
      petrow_local_weight C p k r ≤ C * Q := by
  dsimp only
  by_cases hk : k = 1
  · subst k
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.two_le.trans' (by decide : 1 ≤ 2)
    have hs : Real.sqrt p ≤ (p : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
    have hp' : Real.sqrt p ≤ (p : ℝ) := by
      calc
        Real.sqrt p = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
        _ = _ := Real.rpow_one _
    by_cases hj : r.1 = 0
    · simp [petrow_local_weight, petrow_sExponent, petrow_mExponent, petrow_collisionExponent, hj]
      exact ⟨mul_le_mul_of_nonneg_left hs hC, mul_le_mul_of_nonneg_left hp' hC⟩
    · simp [petrow_local_weight, petrow_sExponent, petrow_mExponent, petrow_collisionExponent, hj,
        Real.mul_self_sqrt (by positivity : 0 ≤ (p : ℝ))]
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        (p : ℝ) = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  · simp only [petrow_local_weight, petrow_primePower_weight, petrow_sExponent, petrow_mExponent,
      petrow_collisionExponent, hk, false_and, ite_false, pow_zero, Real.sqrt_one, mul_one]
    rw [mul_assoc (Real.sqrt ((p : ℝ) ^ k))]
    exact ⟨mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hC,
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC,
      mul_le_mul_of_nonneg_left (min_le_left _ _) hC⟩

private theorem petrow_stationary_one {B : ℕ} (w : Fin 6 → Fin B) (deep : Bool) :
    sixthStationaryAt w 1 deep :=
  ⟨0, isUnit_of_subsingleton _, isUnit_of_subsingleton _, Subsingleton.elim _ _,
    Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

set_option maxHeartbeats 1500000 in
private theorem petrow_profile_term {q B : ℕ} [NeZero q] {C : ℝ} (hC : 6 ≤ C) (hB : B ^ 6 ≤ q)
    (profile : ∀ p : q.primeFactors, PetrowSixthStratum p.val (q.factorization p.val)) :
    let S := (univ : Finset (Fin 6 → Fin B)).filter (fun w => ∀ j, j ≠ 0 → w j ≠ w 0)
    let N : ℝ := (S.filter (fun w => ∀ p : q.primeFactors,
      petrow_local_support p.val (q.factorization p.val) (profile p) w)).card
    let W := ∏ p : q.primeFactors, petrow_local_weight C p.val (q.factorization p.val) (profile p)
    let A := 96 * (q.divisors.card : ℝ) ^ 2 * (9 : ℝ) ^ q.primeFactors.card
    let L := 2 * C ^ q.primeFactors.card
    W * N ≤ 3 * (L * A) * ((q : ℝ) * (B : ℝ) ^ 3) := by
  classical
  intro S N W A L
  have hC₀ : 0 ≤ C := by linarith
  let T := S.filter (fun w => ∀ p : q.primeFactors,
    petrow_local_support p.val (q.factorization p.val) (profile p) w)
  let e (p : q.primeFactors) := petrow_sExponent (profile p)
  let f (p : q.primeFactors) := petrow_mExponent (profile p)
  let g (i : Fin 6) (p : q.primeFactors) := petrow_dExponent (profile p) i
  let c (p : q.primeFactors) := petrow_collisionExponent (profile p)
  let s₀ : ℕ := ∏ p, p.val ^ e p
  let m : ℕ := ∏ p, p.val ^ f p
  let d (i : Fin 6) : ℕ := ∏ p, p.val ^ g i p
  let D : ℕ := ∏ p, p.val ^ c p
  let M := m * (d 3 * d 4 * d 5)
  have hD : d 1 * d 2 * d 3 * d 4 * d 5 = D := by
    simp only [D, d, ← prod_mul_distrib, ← pow_add, c, g, petrow_collisionExponent_sum]
  have hq := NeZero.ne q
  have hm : 0 < m := petrow_primePower_product f
  have hd (i) : 0 < d i := petrow_primePower_product (g i)
  have hDp : 0 < D := petrow_primePower_product c
  have he (p) : e p ≤ q.factorization p.val := by
    have h := (profile p).2.1.isLt
    unfold e petrow_sExponent
    split_ifs <;> omega
  have hf (p) : f p ≤ q.factorization p.val := by
    have h := (profile p).2.2.isLt
    unfold f petrow_mExponent
    split_ifs <;> omega
  have hM : M ∣ q := by
    dsimp only [M, m, d]
    simp only [← prod_mul_distrib, ← pow_add]
    apply petrow_primePower_product_dvd hq
    intro p
    by_cases hk : q.factorization p.val = 1
    · generalize hj : (profile p).1 = j
      fin_cases j <;> simp [f, g, petrow_mExponent, petrow_dExponent, hk, hj, Fin.reduceFinMk]
    · simpa [g, petrow_dExponent, hk] using hf p
  have hmg (i) : m.Coprime (d i) := by
    apply petrow_coprime_primePower_products
    intro p
    by_cases hk : q.factorization p.val = 1 <;>
      simp [f, g, petrow_mExponent, petrow_dExponent, hk]
  obtain ⟨s, double, hs, hs₀, hs₂, hsEq, hTwo⟩ := petrow_anchor_modulus (petrow_primePower_product e)
  have hsg (i) : s.Coprime (d i) := by
    apply Nat.Coprime.of_dvd_left hs₀
    apply petrow_coprime_primePower_products
    intro p
    by_cases hk : q.factorization p.val = 1 <;>
      simp [e, g, petrow_sExponent, petrow_dExponent, hk]
  have hsupport (w : Fin 6 → Fin B) (hw : w ∈ T) :
      (∀ i, i ≠ 0 → w i ≠ w 0 ∧ (d i : ℤ) ∣ sixthDifference w i) ∧
        sixthStationaryAt w (if double then 2 * s else s) false ∧ sixthStationaryAt w m true := by
    obtain ⟨hw, hloc⟩ := mem_filter.mp hw
    have hanchor := (mem_filter.mp hw).2
    rw [hsEq]
    refine ⟨fun i hi => ⟨hanchor i hi, ?_⟩, ?_, ?_⟩
    · apply petrow_int_dvd_primePower_product
      intro p
      by_cases hh : q.factorization p.val = 1 ∧ (profile p).1 = i ∧ i ≠ 0
      · have hh' := hloc p
        have hd' : (w i).val ≡ (w 0).val [MOD p.val] := by
          simpa [petrow_local_support, hh.1, hh.2.1, hi] using hh'
        simpa only [g, petrow_dExponent, ite_eq_left hh, pow_one, sixthDifference] using hd'.symm.dvd
      · simp [g, petrow_dExponent, hh]
    · apply petrow_stationary_primePower_product hq e he
      intro p
      by_cases hk : q.factorization p.val = 1
      · simpa [e, petrow_sExponent, hk] using petrow_stationary_one w false
      · have hh := hloc p
        rw [petrow_local_support, ite_eq_right hk] at hh
        simpa only [e, petrow_sExponent, ite_eq_right hk] using hh.1
    · apply petrow_stationary_primePower_product hq f hf
      intro p
      by_cases hk : q.factorization p.val = 1
      · simpa [f, petrow_mExponent, hk] using petrow_stationary_one w true
      · have hh := hloc p
        rw [petrow_local_support, ite_eq_right hk] at hh
        simpa only [f, petrow_mExponent, ite_eq_right hk] using hh.2
  let d₀ := min (d 1) (d 2)
  have hd₀ : 0 < d₀ := lt_min (hd 1) (hd 2)
  have hcnt := petrow_anchor_count hs hm hd hsg (((hmg 3).mul_right (hmg 4)).mul_right (hmg 5))
    double hTwo T hsupport
  have hτ : M.divisors.card ≤ q.divisors.card := by
    apply card_le_card
    intro t ht
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors ht).trans hM, hq⟩
  have hω : s.primeFactors.card ≤ q.primeFactors.card :=
    card_le_card (Nat.primeFactors_mono (hs₀.trans (petrow_primePower_product_dvd hq e he)) hq)
  have hs₂' : (s₀ : ℝ) ≤ 2 * s := by exact_mod_cast hs₂
  have hD₀ : (d₀ : ℝ) ≤ Real.sqrt D := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hD' : d₀ ^ 2 ≤ D := by
      rw [← hD, pow_two]
      calc
        _ ≤ d 1 * d 2 := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
        _ ≤ _ := by
          have h₃ : 1 ≤ d 3 := hd 3
          have h₄ : 1 ≤ d 4 := hd 4
          have h₅ : 1 ≤ d 5 := hd 5
          simpa using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (le_refl (d 1 * d 2)) h₃) h₄) h₅
    exact_mod_cast hD'
  have hqprod : (∏ p : q.primeFactors, (p.val : ℝ) ^ q.factorization p.val) = q := by
    exact_mod_cast (show (∏ p : q.primeFactors, p.val ^ q.factorization p.val) = q by
      rw [Finset.prod_coe_sort q.primeFactors (fun p => p ^ q.factorization p)]
      exact Nat.prod_factorization_pow_eq_self hq)
  have hprod (t : q.primeFactors → ℕ) :
      (∏ p, (p.val : ℝ) ^ t p) = ((∏ p, p.val ^ t p : ℕ) : ℝ) := by norm_cast
  have hsqrt (t : q.primeFactors → ℕ) :
      (∏ p, Real.sqrt ((p.val : ℝ) ^ t p)) = Real.sqrt (∏ p, (p.val : ℝ) ^ t p) :=
    (Real.sqrt_prod univ (x := fun p : q.primeFactors => (p.val : ℝ) ^ t p)
      (fun _ _ => by positivity)).symm
  have hrpow :
      (∏ p : q.primeFactors, ((p.val : ℝ) ^ q.factorization p.val) ^ (2 / 3 : ℝ)) =
        (∏ p : q.primeFactors, (p.val : ℝ) ^ q.factorization p.val) ^ (2 / 3 : ℝ) :=
    (petrow_real_rpow_prod univ (fun p : q.primeFactors => (p.val : ℝ) ^ q.factorization p.val)
      (fun _ => by positivity) _).symm
  have h₁ : W ≤ C ^ q.primeFactors.card * (Real.sqrt q * s₀ * m * Real.sqrt D) := by
    dsimp only [W]
    calc
      _ ≤ ∏ p : q.primeFactors, C * (Real.sqrt ((p.val : ℝ) ^ q.factorization p.val) *
          (p.val : ℝ) ^ e p * (p.val : ℝ) ^ f p * Real.sqrt ((p.val : ℝ) ^ c p)) := by
        apply prod_le_prod₀ (fun p _ => petrow_local_weight_nonneg hC₀ _ _ _)
        exact fun p _ => (petrow_local_weight_budget hC₀
          (petrow_prime_of_index p) (profile p)).1
      _ = _ := by
        simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, hsqrt,
          hqprod, hprod, s₀, m, D]
  have h₂ : W ≤ C ^ q.primeFactors.card * ((q : ℝ) ^ (2 / 3 : ℝ) * m * Real.sqrt D) := by
    dsimp only [W]
    calc
      _ ≤ ∏ p : q.primeFactors, C * (((p.val : ℝ) ^ q.factorization p.val) ^ (2 / 3 : ℝ) *
          (p.val : ℝ) ^ f p * Real.sqrt ((p.val : ℝ) ^ c p)) := by
        apply prod_le_prod₀ (fun p _ => petrow_local_weight_nonneg hC₀ _ _ _)
        exact fun p _ => (petrow_local_weight_budget hC₀
          (petrow_prime_of_index p) (profile p)).2.1
      _ = _ := by
        simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, hsqrt, hrpow,
          hqprod, hprod, m, D]
  have h₃ : W ≤ C ^ q.primeFactors.card * q := by
    dsimp only [W]
    calc
      _ ≤ ∏ p : q.primeFactors, C * (p.val : ℝ) ^ q.factorization p.val := by
        apply prod_le_prod₀ (fun p _ => petrow_local_weight_nonneg hC₀ _ _ _)
        exact fun p _ => (petrow_local_weight_budget hC₀
          (petrow_prime_of_index p) (profile p)).2.2
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, hqprod]
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hDp
  have hL : C ^ q.primeFactors.card ≤ L := le_mul_of_one_le_left (by positivity) (by norm_num)
  refine sixth_moment_anchor_term_le (s := s) (m := m) (D := D) (d := d₀)
    (by positivity) (by positivity) (by exact_mod_cast hB)
    (prod_nonneg fun p _ => petrow_local_weight_nonneg hC₀ _ _ _)
    (by dsimp only [L]; positivity) (by dsimp only [A]; positivity)
    (by exact_mod_cast hs) (by exact_mod_cast hm) hD₁ (by exact_mod_cast hd₀) hD₀ ?_ ?_ ?_ ?_
  · have hcast : (96 * (M.divisors.card : ℝ) ^ 2 * (9 : ℝ) ^ s.primeFactors.card) ≤ A := by
      dsimp [A]
      gcongr
      norm_num
    have hc : N ≤ (96 * (M.divisors.card : ℝ) ^ 2 * (9 : ℝ) ^ s.primeFactors.card) *
        ((B : ℝ) ^ 6 / ((s : ℝ) * m * D) + (B : ℝ) ^ 5 * d₀ / ((m : ℝ) * D)) := by
      simpa only [hD] using hcnt
    exact hc.trans ((mul_le_mul_of_nonneg_right hcast (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (by dsimp only [A]; positivity)))
  · refine h₁.trans ?_
    have h : C ^ q.primeFactors.card * (Real.sqrt q * s₀ * m * Real.sqrt D) ≤
        C ^ q.primeFactors.card * (Real.sqrt q * (2 * s) * m * Real.sqrt D) := by gcongr
    exact h.trans (le_of_eq (by dsimp only [L]; ring))
  · rw [← mul_assoc ((q : ℝ) ^ (2 / 3 : ℝ))]
    exact h₂.trans (mul_le_mul_of_nonneg_right hL (by positivity))
  · exact h₃.trans (mul_le_mul_of_nonneg_right hL (by positivity))

private theorem petrow_stratum_card {q : ℕ} (hq : q ≠ 0) :
    (Fintype.card (∀ p : q.primeFactors, PetrowSixthStratum p.val (q.factorization p.val)) : ℝ) ≤
      (q.divisors.card : ℝ) ^ 5 := by
  classical
  suffices Fintype.card (∀ p : q.primeFactors, PetrowSixthStratum p.val (q.factorization p.val)) ≤
      q.divisors.card ^ 5 by exact_mod_cast this
  rw [Fintype.card_pi, Nat.card_divisors hq]
  simp only [PetrowSixthStratum, Fintype.card_prod, Fintype.card_fin, ← prod_pow]
  rw [Finset.prod_coe_sort q.primeFactors
    (fun p => 6 * ((q.factorization p + 1) * (q.factorization p + 1)))]
  apply prod_le_prod
  intro p hp
  let k := q.factorization p + 1
  have hk : 2 ≤ k := Nat.succ_le_succ (petrow_factorization_pos ⟨p,hp⟩)
  change 6 * (k * k) ≤ k ^ 5
  calc
    _ ≤ k ^ 3 * (k * k) := Nat.mul_le_mul_right _ ((by decide : 6 ≤ 2 ^ 3).trans
      (Nat.pow_le_pow_left hk 3))
    _ = _ := by ring

private theorem petrow_residual_from_local_weights {C : ℝ} (hC : 6 ≤ C)
    (hlocal : ∀ (B p k : ℕ), p.Prime → 2 ≤ k → ∀ [NeZero (p ^ k)]
      (ψ : DirichletCharacter ℂ (p ^ k)), ψ.IsPrimitive → ∀ w : Fin 6 → Fin B,
      (∀ j, j ≠ 0 → w j ≠ w 0) →
      ‖tupleCorrelation (r := 3) ψ w‖ ≤ ∑ a : Fin (k+1), ∑ b : Fin (k+1),
        if sixthStationaryAt w (p ^ a.val) false ∧ sixthStationaryAt w (p ^ b.val) true
          then petrow_primePower_weight C p k a b else 0) :
    PetrowResidualSixthMoment := by
  classical
  have hC₀ : 0 ≤ C := by linarith
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine petrow_residual_of_divisor_bound (C := 4185) (a := J + 11) (by norm_num)
    (by omega) ?_
  intro q _ χ _ hχ _ _ _ B hB _
  let ω := q.primeFactors.card
  let τ : ℝ := q.divisors.card
  let X := (q : ℝ) * (B : ℝ) ^ 3
  let S := (univ : Finset (Fin 6 → Fin B)).filter (fun w => ∀ j, j ≠ 0 → w j ≠ w 0)
  have hq := NeZero.ne q
  have hτ : 1 ≤ τ := by
    change (1 : ℝ) ≤ (q.divisors.card : ℝ)
    have ht : 1 ≤ q.divisors.card := Nat.succ_le_iff.mpr (card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd q, hq⟩⟩)
    exact_mod_cast ht
  have hω : (2 : ℝ) ^ ω ≤ τ := by
    change (2 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ)
    exact_mod_cast GoldbachBurgess.pow_card_primeFactors_le_card_divisors hq
  have hCτ : C ^ ω ≤ τ ^ J := by
    calc
      _ ≤ ((2 : ℝ) ^ J) ^ ω := pow_le_pow_left₀ (by linarith) hJ.le _
      _ = ((2 : ℝ) ^ ω) ^ J := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hω _
  have hnine : (9 : ℝ) ^ ω ≤ τ ^ 4 := by
    calc
      _ ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ ω := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((2 : ℝ) ^ ω) ^ (4 : ℕ) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hω _
  have hlocal₀ (p k : ℕ) (hp : p.Prime) (hk : 0 < k) [NeZero (p ^ k)]
      (ψ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) (w : Fin 6 → Fin B) (hw : w ∈ S) :=
    petrow_local_sum hC (hlocal B) p k hp hk ψ hψ w (mem_filter.mp hw).2
  have hbound := sixth_correlation_sum_le_stratified_product χ hχ S PetrowSixthStratum
    (petrow_local_weight C) petrow_local_support (petrow_local_weight_nonneg hC₀) hlocal₀
  have h₀ : ∑ w ∈ S, ‖tupleCorrelation (r := 3) χ w‖ ≤ 576 * τ ^ (J + 11) * X := by
    refine hbound.trans ((sum_le_sum (fun s _ => petrow_profile_term hC hB s)).trans ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul]
    calc
      _ ≤ τ ^ 5 * (3 * ((2 * τ ^ J) * (96 * τ ^ 2 * τ ^ 4)) * X) := by
        gcongr
        exact petrow_stratum_card hq
      _ = _ := by rw [pow_add]; ring
  have hM := sixth_moment_le_of_anchor_sums χ (576 * τ ^ (J + 11) * X) (fun i => by
    rw [petrow_anchor_sum_eq χ i]
    exact h₀)
  refine hM.trans ?_
  have hτ' : 1 ≤ τ ^ (J + 11) := one_le_pow₀ hτ
  change 729 * X + 6 * (576 * τ ^ (J + 11) * X) ≤ (4185 * τ ^ (J + 11)) * X
  nlinarith only [mul_le_mul_of_nonneg_right hτ' (show 0 ≤ X by positivity)]

end

section

open Finset
open scoped Classical

private theorem petrow_sum_row {k t : ℕ} (μ : Fin (k + 1)) (ht : μ.val + t ≤ k)
    (G : Fin (k + 1) → Fin (k + 1) → ℝ) (hG : ∀ a b, 0 ≤ G a b)
    (lo : Fin t → ℝ) (hi : ℝ)
    (hlo : ∀ e : Fin t, lo e ≤ G ⟨μ.val + e.val, by have := e.isLt; omega⟩ μ)
    (hhi : hi ≤ G ⟨μ.val + t, by omega⟩ μ) :
    (∑ e, lo e) + hi ≤ ∑ a, ∑ b, G a b := by
  let I : Fin (t + 1) ↪ Fin (k + 1) :=
    ⟨fun e => ⟨μ.val + e.val, by have := e.isLt; omega⟩,
      fun a b hab => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))⟩
  calc
    _ ≤ (∑ e : Fin t, G (I e.castSucc) μ) + G (I (Fin.last t)) μ := by
      exact add_le_add (sum_le_sum fun e _ => hlo e) hhi
    _ = ∑ e, G (I e) μ := (Fin.sum_univ_castSucc (fun e => G (I e) μ)).symm
    _ = ∑ a ∈ univ.map I, G a μ := (sum_map univ I (fun a => G a μ)).symm
    _ ≤ ∑ a, G a μ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => hG a μ)
    _ ≤ _ := sum_le_sum fun a _ => single_le_sum (fun b _ => hG a b) (mem_univ μ)

end

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

private theorem petrow_100_weight_of_exponents {p k : ℕ} (hp : p.Prime) (a b : Fin (k + 1))
    (M u slack : ℝ) (hM : 0 ≤ M) (hSlack : M * (p : ℝ) ^ slack ≤ 100)
    (h₁ : u ≤ slack + (k : ℝ) / 2 + a.val + b.val)
    (h₂ : u ≤ slack + (k : ℝ) * (2 / 3) + b.val)
    (h₃ : u ≤ slack + k) :
    M * (p : ℝ) ^ u ≤ petrow_primePower_weight 100 p k a b := by
  obtain ⟨h₁', h₂', h₃'⟩ := petrow_power_weight_budgets hp.one_le u slack h₁ h₂ h₃
  simp only [Nat.cast_pow, mul_assoc] at h₁' h₂' h₃'
  unfold petrow_primePower_weight
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 100), le_min_iff,
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 100), le_min_iff]
  exact ⟨(mul_le_mul_of_nonneg_left h₃' hM).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSlack (by positivity)),
    (mul_le_mul_of_nonneg_left h₁' hM).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSlack (by positivity)),
    (mul_le_mul_of_nonneg_left h₂' hM).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSlack (by positivity))⟩

private theorem petrow_trivial_weight_le {p k μ : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hμ : μ ≤ k)
    (h : k - μ ≤ 1 ∨ p ≤ 3 ∧ k - μ ≤ 6) :
    (p : ℝ) ^ k ≤ petrow_primePower_weight 100 p k ⟨μ, by omega⟩ ⟨μ, by omega⟩ := by
  let b : Fin (k + 1) := ⟨μ, by omega⟩
  change (p : ℝ) ^ k ≤ petrow_primePower_weight 100 p k b b
  rw [← Real.rpow_natCast, ← one_mul ((p : ℝ) ^ (k : ℝ))]
  rcases h with h | ⟨hp3, h⟩
  · apply petrow_100_weight_of_exponents hp b b 1 k 0 (by norm_num) (by norm_num)
    all_goals
      try dsimp [b]
      have hm : (k : ℝ) ≤ (μ : ℝ) + 1 := by exact_mod_cast (show k ≤ μ + 1 by omega)
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  · have hs : (1 : ℝ) * (p : ℝ) ^ (3 : ℝ) ≤ 100 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast, one_mul]
      have hpr : (p : ℝ) ≤ 3 := by exact_mod_cast hp3
      calc
        _ ≤ (3 : ℝ) ^ (3 : ℕ) := by gcongr
        _ ≤ _ := by norm_num
    apply petrow_100_weight_of_exponents hp b b 1 k 3 (by norm_num) hs
    all_goals
      try dsimp [b]
      have hm : (k : ℝ) ≤ (μ : ℝ) + 6 := by exact_mod_cast (show k ≤ μ + 6 by omega)
      have hm' : 0 ≤ (μ : ℝ) := by positivity
      linarith

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open GoldbachBurgessPrimePower

private theorem petrow_deep_cap_le_weight {p k μ : ℕ} (hp : p.Prime) (hK : 2 ≤ k - μ)
    (D : ℕ) (hD : D ≤ 4) :
    let K := k - μ
    let j := (K + 1) / 3
    let r : ℕ := if K % 3 = 1 then 1 else 0
    let β : ℕ := if p ≤ 3 then 1 else 0
    (if 3 < p ∧ r = 1 then (p : ℝ) ^ (k - j - 1) * (2 * (p : ℝ) ^ (2 / 3 : ℝ))
      else (p : ℝ) ^ (k - j)) * ((p : ℝ) ^ β * D) ≤
      petrow_primePower_weight 100 p k ⟨μ + j, by omega⟩ ⟨μ, by omega⟩ := by
  intro K j r β
  let E := ((k - j : ℕ) : ℝ) - (r : ℝ) * (1 - β) / 3 + β
  let a : Fin (k + 1) := ⟨μ + j, by dsimp only [j, K]; omega⟩
  let b : Fin (k + 1) := ⟨μ, by omega⟩
  have hμ : μ ≤ k := by omega
  have hjk : j < k := by dsimp only [j, K]; omega
  have hr : r ≤ 1 := by dsimp only [r]; split <;> omega
  have hβ : β ≤ 1 := by dsimp only [β]; split <;> omega
  have hD' : (D : ℝ) ≤ 4 := by exact_mod_cast hD
  have hcast : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hs : (8 : ℝ) * (p : ℝ) ^ (2 * (β : ℝ)) ≤ 100 := by
    by_cases hps : p ≤ 3
    · have hpp : (p : ℝ) ≤ 3 := by exact_mod_cast hps
      have he : (2 * ((β : ℕ) : ℝ)) = 2 := by simp [β, hps]
      rw [he, show (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ (2 : ℕ) from Real.rpow_natCast _ 2]
      calc
        _ ≤ 8 * (3 : ℝ) ^ (2 : ℕ) := by gcongr
        _ ≤ _ := by norm_num
    · norm_num [β, hps]
  obtain ⟨hE₁, hE₂, hE₃⟩ := petrow_deep_real_exponent_budgets hμ hβ hK
  apply le_trans _ (petrow_100_weight_of_exponents hp a b 8 E (2 * (β : ℝ))
    (by norm_num) hs hE₁ hE₂ hE₃)
  by_cases ht : 3 < p ∧ r = 1
  · rw [ite_eq_left ht]
    have hβz : β = 0 := by simp [β, show ¬ p ≤ 3 by omega]
    have he : E = ((k - j : ℕ) : ℝ) - 1 + 2 / 3 := by
      dsimp only [E]
      rw [ht.2, hβz]
      norm_num
      ring
    calc
      _ = (2 * D) * ((p : ℝ) ^ (k - j - 1) * (p : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [hβz, pow_zero, one_mul]
        ring
      _ = (2 * D) * (p : ℝ) ^ E := by
        rw [petrow_last_layer_weight hp.pos (by omega), he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [ite_eq_right ht]
    have hzero : (r : ℝ) * (1 - (β : ℝ)) = 0 := by
      by_cases hps : p ≤ 3
      · simp [β, hps]
      · have hz : r = 0 := by omega
        simp [hz]
    have he : E = ((k - j + β : ℕ) : ℝ) := by
      dsimp only [E]
      rw [hzero, zero_div, sub_zero, Nat.cast_add]
    rw [← mul_assoc, ← pow_add, mul_comm _ (D : ℝ), he, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (hD'.trans (by norm_num)) (by positivity)

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

private theorem petrow_low_cap_weight {p k μ e D : ℕ} (hp : p.Prime) (hμ : μ ≤ k)
    (he : e < (k - μ + 1) / 3) (hD : D ≤ 4) :
    let K := k - μ
    let j := (K - e) / 2
    let r := (K - e) % 2
    let β := if p ≤ 3 then 1 else 0
    let cap := if 3 < p ∧ r = 1 then (p : ℝ) ^ (k - j - 1) * Real.sqrt p else (p : ℝ) ^ (k - j)
    cap * ((p : ℝ) ^ β * D) ≤ petrow_primePower_weight 100 p k ⟨μ + e, by omega⟩ ⟨μ, by omega⟩ := by
  intro K j r β cap
  let u := ((k - j : ℕ) : ℝ) - (r : ℝ) * (1 - β) / 2 + β
  have hβ : β ≤ 1 := by dsimp [β]; split <;> omega
  have hr : r ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hjk : j < k := by dsimp [j, K]; omega
  have hcap : cap * (p : ℝ) ^ β = (p : ℝ) ^ u := by
    by_cases hc : 3 < p ∧ r = 1
    · have hb : β = 0 := ite_eq_right (by omega)
      dsimp only [cap, u]
      rw [ite_eq_left hc, hb, hc.2]
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one, pow_zero, add_zero,
        Real.sqrt_eq_rpow]
      rw [petrow_last_layer_weight (n := k - j) hp.pos (by omega)]
      congr 1
      ring
    · have hz : (r : ℝ) * (1 - β) = 0 := by
        by_cases hs : p ≤ 3
        · simp [β, hs]
        · have hr₀ : r = 0 := by omega
          simp [hr₀]
      dsimp only [cap, u]
      rw [ite_eq_right hc, hz, zero_div, sub_zero, ← Real.rpow_natCast (p : ℝ) (k - j),
        ← Real.rpow_natCast (p : ℝ) β, ← Real.rpow_add hpos]
  have hd : (D : ℝ) ≤ 4 := by exact_mod_cast hD
  have hslack : (D : ℝ) * (p : ℝ) ^ (2 * (β : ℝ)) ≤ 100 := by
    by_cases hs : p ≤ 3
    · have hp' : (p : ℝ) ≤ 3 := by exact_mod_cast hs
      rw [show β = 1 from ite_eq_left hs, Nat.cast_one, mul_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
      calc
        _ ≤ 4 * (3 : ℝ) ^ (2 : ℕ) := by gcongr
        _ ≤ _ := by norm_num
    · simp only [show β = 0 from ite_eq_right hs, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      linarith
  rw [← mul_assoc, hcap, mul_comm]
  obtain ⟨h₁, h₂, h₃⟩ := petrow_shallow_real_exponent_budgets hμ hβ he
  exact petrow_100_weight_of_exponents hp _ _ D u _ (by positivity) hslack h₁ h₂ h₃

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

set_option maxHeartbeats 1500000 in
private theorem petrow_unified_local_prime_power (B p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k)
    [NeZero (p ^ k)] (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (w : Fin 6 → Fin B) :
    ‖tupleCorrelation (r := 3) χ w‖ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
      if sixthStationaryAt w (p ^ a.val) false ∧ sixthStationaryAt w (p ^ b.val) true
      then petrow_primePower_weight 100 p k a b else 0 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p ^ k)
  let E := Int.castRingHom R
  let f : ℤ[X] := splitCubic (w 0).val (w 1).val (w 2).val
  let g : ℤ[X] := splitCubic (w 3).val (w 4).val (w 5).val
  have fm : f.Monic := ((monic_X_add_C _).mul (monic_X_add_C _)).mul (monic_X_add_C _)
  have gm : g.Monic := ((monic_X_add_C _).mul (monic_X_add_C _)).mul (monic_X_add_C _)
  have fd : f.natDegree = 3 := natDegree_splitCubic _ _ _
  have gd : g.natDegree = 3 := natDegree_splitCubic _ _ _
  have g₃ : g.coeff 3 = 1 := by rw [← gd]; exact gm
  obtain ⟨μ, hμ, H, hH, hfg, hW, hP, hH₀⟩ := petrow_normalized_cubic_content (k := k) hp f g fm gm fd gd
  let P := criticalWronskian H g
  let b : Fin (k + 1) := ⟨μ, by omega⟩
  let G (a b : Fin (k + 1)) : ℝ :=
    if sixthStationaryAt w (p ^ a.val) false ∧ sixthStationaryAt w (p ^ b.val) true
    then petrow_primePower_weight 100 p k a b else 0
  have hG (a b : Fin (k + 1)) : 0 ≤ G a b := by
    unfold G petrow_primePower_weight
    split <;> positivity
  change _ ≤ ∑ a, ∑ b, G a b
  by_cases ht : k - μ ≤ 1 ∨ p ≤ 3 ∧ k - μ ≤ 6
  · refine (petrow_tuple_correlation_content_support hμ χ w P hW).trans ?_
    have hterm : (if sixthStationaryAt w (p ^ μ) false ∧ sixthStationaryAt w (p ^ μ) true
        then ((p ^ k : ℕ) : ℝ) else 0) ≤ G b b := by
      dsimp only [G, b]
      split
      · simpa only [Nat.cast_pow] using petrow_trivial_weight_le hp hk hμ ht
      · rfl
    exact hterm.trans ((single_le_sum (fun j _ => hG b j) (mem_univ b)).trans
      (single_le_sum (fun a _ => sum_nonneg fun j _ => hG a j) (mem_univ b)))
  push Not at ht
  have hK : 2 ≤ k - μ := by omega
  have hsmall (hp' : p ≤ 3) : 7 ≤ k - μ := by
    have := ht.2 hp'
    omega
  let t := (k - μ + 1) / 3
  have htK : μ + t ≤ k := by dsimp [t]; omega
  let a : Fin (k + 1) := ⟨μ + t, by omega⟩
  let F (x : Fin (p ^ k)) : ℂ := rationalValue χ (f.map E) (g.map E) (x.val : R)
  let lo (e : Fin t) := ∑ x : Fin (p ^ k), if (p : ℤ) ^ e.val ∣ P.derivative.eval (x.val : ℤ) ∧
    ¬ (p : ℤ) ^ (e.val + 1) ∣ P.derivative.eval (x.val : ℤ) then F x else 0
  let hi := ∑ x : Fin (p ^ k), if (p : ℤ) ^ t ∣ P.derivative.eval (x.val : ℤ) then F x else 0
  rw [petrow_tupleCorrelation_integer_cubics χ w]
  change ‖∑ x, F x‖ ≤ _
  rw [petrow_sum_valuation_partition (p : ℤ) t (fun x => P.derivative.eval (x.val : ℤ)) F]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le _ _) le_rfl).trans ?_)
  change (∑ e, ‖lo e‖) + ‖hi‖ ≤ _
  apply petrow_sum_row b htK G hG
  · intro e
    have he := petrow_norm_integer_low_sum hK hsmall e.isLt χ hχ w H hH hfg hW
    refine he.trans ?_
    dsimp only [G, b]
    by_cases hs : sixthStationaryAt w (p ^ (μ + e.val)) false ∧ sixthStationaryAt w (p ^ μ) true
    · simp only [ite_eq_left hs]
      exact petrow_low_cap_weight hp hμ e.isLt hP
    · simp only [ite_eq_right hs, le_refl]
  · let support := sixthStationaryAt w (p ^ (μ + t)) false ∧ sixthStationaryAt w (p ^ μ) true
    have hf : f = g + Polynomial.C ((p : ℤ) ^ μ) * H := (sub_eq_iff_eq_add.mp hfg).trans (add_comm _ _)
    have hb := petrow_deep_scaled_content_stratum hK hsmall χ hχ g H gd.le hH g₃
      (hH₀ (by omega)) support
    have hwitness (x : ℕ) (hfx : IsUnit ((f.map E).eval (x : R))) (hgx : IsUnit ((g.map E).eval (x : R)))
        (hx : (p : ℤ) ^ t ∣ P.eval (x : ℤ)) (hx' : (p : ℤ) ^ t ∣ P.derivative.eval (x : ℤ)) : support := by
      have hf' : IsUnit ((f.eval (x : ℤ) : ℤ) : R) := by
        rw [← petrow_int_phase_eval]
        simpa only [Int.cast_natCast] using hfx
      have hg' : IsUnit ((g.eval (x : ℤ) : ℤ) : R) := by
        rw [← petrow_int_phase_eval]
        simpa only [Int.cast_natCast] using hgx
      refine ⟨?_, ?_⟩
      · apply petrow_sixthStationaryAt_of_normalized htK w false (x : ℤ) P hW hf' hg'
        · simpa only [Nat.add_sub_cancel_left] using hx
        · simpa only [Nat.add_sub_cancel_left] using hx'
        · simp
      · apply petrow_sixthStationaryAt_of_normalized hμ w true (x : ℤ) P hW hf' hg'
        all_goals simp
    have hb' := hb (fun x hx hx' h₁ h₂ => hwitness x (by rwa [hf]) hx' h₁ h₂)
    have he : ‖hi‖ ≤ if support then
        (if 3 < p ∧ (if (k - μ) % 3 = 1 then (1 : ℕ) else 0) = 1 then
          (p : ℝ) ^ (k - t - 1) * (2 * (p : ℝ) ^ (2 / 3 : ℝ)) else (p : ℝ) ^ (k - t)) *
          ((p : ℝ) ^ (if p ≤ 3 then (1 : ℕ) else 0) * P.derivative.natDegree)
      else 0 := by
      simpa only [hi, F, R, E, t, P, ← hf] using hb'
    refine he.trans ?_
    change _ ≤ G a b
    change _ ≤ if support then petrow_primePower_weight 100 p k a b else 0
    by_cases hs : support
    · simp only [ite_eq_left hs]
      exact petrow_deep_cap_le_weight hp hK P.derivative.natDegree ((natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP))
    · simp only [ite_eq_right hs, le_refl]

end Conjectures.Goldbach.PetrowYoungBurgessAux

theorem Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums : (letI := Classical.propDecidable;
(∀ (r : ℕ) (ε : ℝ), 1 ≤ r → 0 < ε →
  ∃ C_bur : ℝ, 0 < C_bur ∧
    ∀ (q N H : ℕ) (χ : ℕ → ℂ),
      2 ≤ q → 1 ≤ H →
      (r ≤ 3 ∨ ∀ p : ℕ, p.Prime → ¬(p ^ 3 ∣ q)) →
      χ 1 = 1 →
      (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
      (∀ n : ℕ, χ (n + q) = χ n) →
      (∃ n : ℕ, Nat.Coprime n q ∧ χ n ≠ 1) →
      ‖∑ n ∈ Finset.Icc (N + 1) (N + H), χ n‖ ≤
        C_bur * ((H : ℝ) ^ (1 - 1 / (r : ℝ))) *
          ((q : ℝ) ^ ((((r : ℝ) + 1) / (4 * ((r : ℝ) ^ 2))) + ε))) ∧
(∀ (ε : ℝ), 0 < ε →
  ∃ C_py : ℝ, 0 < C_py ∧
    ∀ (q : ℕ) (χ : ℕ → ℂ) (t : ℝ),
      2 ≤ q →
      χ 1 = 1 →
      (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
      (∀ n : ℕ, χ (n + q) = χ n) →
      (∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
        ∃ a b : ℕ, Nat.Coprime a q ∧ Nat.Coprime b q ∧ a % d = b % d ∧ χ a ≠ χ b) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ‖∑ n ∈ Finset.Icc 1 N,
          χ n * (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((t * Real.log (n : ℝ)) : ℝ) : ℂ))‖ ≤
        C_py * (((q : ℝ) * (1 + |t|)) ^ (((1 : ℝ) / 6) + ε)))) := by
  exact petrow_frozen_reduction (petrow_remaining_of_residual
    (petrow_residual_from_local_weights (by norm_num)
      (fun B p k hp hk _ chi hchi w _ => petrow_unified_local_prime_power B p k hp hk chi hchi w)))
