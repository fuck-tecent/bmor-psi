import Mathlib
import Conjectures.Goldbach.F2tChar2StrongGoldbach

/- Changlong Du, OurGoldbachProofs/char2-twin-primes-goldbach, 2e6d1e78.
   Results.uniform_strong_binary_goldbach maps to C2portStrongLimit.
   This wrapper applies SuperPolyChar2.Part64.even_strong_goldbach_asymptotic
   and bridges count, movingPrefixProduct, movingSingular, and scale.
   Upstream MIT (copyright 2026 Changlong Du), Mathlib Apache-2.0.
   All implementation code and its notices remain in the verified dependency. -/

theorem Conjectures.Goldbach.C2portStrongLimit : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let C := fun (n : ℕ) (h : Polynomial K) => (Set.ncard {Q : Polynomial K | M (n-1) Q ∧ Irreducible Q ∧ M n (Q+h) ∧ Irreducible (Q+h)} : ℝ)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    let S := fun h : Polynomial K => ⨅ k : ℕ, pref (h.natDegree+k) h
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ h : Polynomial K, M n h → A h → dist ((n:ℝ)*((n-1:ℕ):ℝ)*C n h/(q^(n-1:ℕ)*S h)) 1 < ε) := by
  classical
  intro K _ _ _ q M A C sigma pref S ε hε
  have hlim := Filter.eventually_atTop.mp (SuperPolyChar2.Part64.even_strong_goldbach_asymptotic K ε hε)
  rcases hlim with ⟨N, hN⟩
  refine ⟨N, fun n hn h hM hA => ?_⟩
  have hadm : SuperPolyChar2.Part64.Admissible n h := ⟨hM.1, hM.2, hA⟩
  have hdist := hN n hn h hadm
  have hC : C n h = (SuperPolyChar2.Part64.count n h : ℝ) := by
    dsimp only [C, M]
    unfold SuperPolyChar2.Part64.count SuperPolyChar2.Part64.shortPrimePairs
    rw [← Set.ncard_coe_finset]
    congr 2
    ext Q
    simp only [Finset.mem_coe, Finset.mem_filter, SuperPolyChar2.Part46h1.mem_monic_layer,
      Set.mem_ofPred_eq, and_assoc]
  have hpref : ∀ d : ℕ, pref d h = SuperPolyChar2.Part63.movingPrefixProduct d h := by
    intro d
    dsimp only [pref, sigma, q]
    unfold SuperPolyChar2.Part63.movingPrefixProduct
      SuperPolyChar2.Part63.EulerRelative.sigma
      SuperPolyChar2.Part63.EulerRelative.size
      GoldbachF2tExp2CorrAux.Part27a1.qK
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := SuperPolyChar2.Part63.movingPrimePrefix K d)]
    · refine Finset.prod_congr rfl fun P hP => ?_
      rw [ite_eq_left (SuperPolyChar2.Part63.mem_movingPrimePrefix.mp hP)]
    · intro P hP
      simp only [Function.mem_mulSupport] at hP
      by_contra hnot
      exact hP (ite_eq_right (mt SuperPolyChar2.Part63.mem_movingPrimePrefix.mpr hnot))
  have hS : S h = SuperPolyChar2.Part63.movingSingular h := by
    dsimp only [S]
    unfold SuperPolyChar2.Part63.movingSingular
    congr 1
    ext k
    exact hpref (h.natDegree + k)
  have hscale : q ^ (n - 1 : ℕ) * S h = SuperPolyChar2.Part64.scale n h := by
    rw [hS]
    rfl
  rw [hC, hscale]
  exact hdist
