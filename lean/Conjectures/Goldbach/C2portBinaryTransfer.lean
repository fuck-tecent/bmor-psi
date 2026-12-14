import Mathlib

/-
  Independent proof of the binary transfer in Changlong Du,
  SuperPolyChar2.Part64ExistenceProjection.strong_goldbach_f2t_of_uniformLimit
  (OurGoldbachProofs/char2-twin-primes-goldbach, 2e6d1e78).
  The radius-one test rules out an empty set, without a lower bound for the denominator.
-/

theorem Conjectures.Goldbach.C2portBinaryTransfer : (by
  classical
  exact
    let K := ZMod 2
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let C := fun (n : ℕ) (h : Polynomial K) => (Set.ncard {Q : Polynomial K | M (n-1) Q ∧ Irreducible Q ∧ M n (Q+h) ∧ Irreducible (Q+h)} : ℝ)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    let S := fun h : Polynomial K => ⨅ k : ℕ, pref (h.natDegree+k) h
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ h : Polynomial K, M n h → A h → dist ((n:ℝ)*((n-1:ℕ):ℝ)*C n h/(q^(n-1:ℕ)*S h)) 1 < ε) → ∃ N : ℕ, ∀ F : Polynomial (ZMod 2), N ≤ F.natDegree → (Polynomial.X^2+Polynomial.X) ∣ F → ∃ P Q : Polynomial (ZMod 2), Irreducible P ∧ Irreducible Q ∧ P.natDegree=F.natDegree ∧ Q.natDegree < F.natDegree ∧ F=P+Q) := by
  classical
  intro K q M A C sigma pref S hu
  obtain ⟨N,hN⟩ := hu 1 zero_lt_one
  refine ⟨max 2 N, ?_⟩
  intro F hF hdiv
  have hn : 2 ≤ F.natDegree := (le_max_left _ _).trans hF
  have hf : F ≠ 0 := by
    intro he
    simp [he] at hn
  have hm : M F.natDegree F :=
    ⟨(show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (Polynomial.leadingCoeff_ne_zero.mpr hf), rfl⟩
  have ha : A F := by
    intro _
    rw [mul_add, mul_one, ← sq]
    exact hdiv
  have h := hN F.natDegree ((le_max_right _ _).trans hF) F hm ha
  have he : ∃ Q : Polynomial K, M (F.natDegree-1) Q ∧ Irreducible Q ∧ M F.natDegree (Q+F) ∧ Irreducible (Q+F) := by
    by_contra hbad
    have hz : C F.natDegree F = 0 := by
      unfold C
      have empty : {Q : Polynomial K | M (F.natDegree-1) Q ∧ Irreducible Q ∧ M F.natDegree (Q+F) ∧ Irreducible (Q+F)} = ∅ := Set.eq_empty_of_forall_notMem (fun Q hQ => hbad ⟨Q,hQ⟩)
      rw [empty, Set.ncard_empty, Nat.cast_zero]
    simp [hz, Real.dist_eq] at h
  obtain ⟨Q, hq, iq, hp, ip⟩ := he
  refine ⟨Q+F,Q,ip,iq,hp.2,hq.2.trans_lt (by omega),?_⟩
  rw [add_right_comm, ← two_smul K, show (2 : K) = 0 by decide, zero_smul, zero_add]
