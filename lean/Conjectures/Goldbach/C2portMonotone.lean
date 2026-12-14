import Mathlib

theorem Conjectures.Goldbach.C2portMonotone : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    ∀ h : Polynomial K, h ≠ 0 → A h → Antitone (fun k : ℕ => pref (h.natDegree+k) h)) := by
  classical
  intro K _ _ _ q A sigma pref h hh hA
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hq2 : (2:ℝ) ≤ q := by
    show (2:ℝ) ≤ (Fintype.card K : ℝ)
    exact_mod_cast hq1
  have hx : ∀ n : ℕ, 1 ≤ n → (2:ℝ) ≤ q ^ n := by
    intro n hn
    calc (2:ℝ) ≤ q := hq2
      _ ≤ q ^ n := le_self_pow₀ (by linarith) (by omega)
  have hsig0 : ∀ (x : ℝ) (b : Prop), 2 ≤ x → 0 ≤ sigma x b := by
    intro x b hx2
    show 0 ≤ (if b then x / (x - 1) else 1 - 1 / (x - 1) ^ 2)
    split_ifs
    · apply div_nonneg <;> linarith
    · have h1 : 1 ≤ (x - 1) ^ 2 := by nlinarith
      have h2 : 1 / (x - 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact h1
      linarith
  have hsig1 : ∀ (x : ℝ) (b : Prop), 2 ≤ x → ¬ b → sigma x b ≤ 1 := by
    intro x b hx2 hb
    show (if b then x / (x - 1) else 1 - 1 / (x - 1) ^ 2) ≤ 1
    rw [if_neg hb]
    have : 0 ≤ 1 / (x - 1) ^ 2 := by positivity
    linarith
  have hdeg : ∀ P : Polynomial K, P.Monic → Irreducible P → 1 ≤ P.natDegree := by
    intro P hm hirr
    by_contra hc
    have h0 : P.natDegree = 0 := by omega
    rw [hm.natDegree_eq_zero] at h0
    exact hirr.not_isUnit (by rw [h0]; exact isUnit_one)
  let F : ℕ → Polynomial K → ℝ := fun d P =>
    if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q ^ P.natDegree) (P ∣ h) else 1
  have hpref : ∀ d, pref d h = ∏ᶠ P, F d P := fun d => rfl
  have hF0 : ∀ d P, 0 ≤ F d P := by
    intro d P
    show 0 ≤ (if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q ^ P.natDegree) (P ∣ h) else 1)
    split_ifs with hc
    · exact hsig0 _ _ (hx _ (hdeg _ hc.1 hc.2.1))
    · norm_num
  have hfin : ∀ D : ℕ, ({P : Polynomial K | P.natDegree ≤ D}).Finite := by
    intro D
    apply Set.Finite.of_finite_image (f := fun P : Polynomial K => fun i : Fin (D+1) => P.coeff i) (Set.toFinite _)
    intro P hP Q hQ hPQ
    have hP' : P.natDegree ≤ D := hP
    have hQ' : Q.natDegree ≤ D := hQ
    ext n
    by_cases hn : n ≤ D
    · have := congrFun hPQ ⟨n, by omega⟩
      simpa using this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hsub : ∀ d D, d ≤ D → Function.mulSupport (F d) ⊆ ((hfin D).toFinset : Set (Polynomial K)) := by
    intro d D hdD P hP
    rw [Function.mem_mulSupport] at hP
    simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    by_contra hc
    apply hP
    show (if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q ^ P.natDegree) (P ∣ h) else 1) = 1
    rw [if_neg]
    intro hc'
    exact hc (by omega)
  have hstep : ∀ d P, h.natDegree ≤ d → F (d+1) P ≤ F d P := by
    intro d P hd
    show (if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d + 1 then sigma (q ^ P.natDegree) (P ∣ h) else 1) ≤ (if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q ^ P.natDegree) (P ∣ h) else 1)
    by_cases hc : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d
    · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, by omega⟩]
    · rw [if_neg hc]
      split_ifs with hc2
      · have hnd : ¬ P.natDegree ≤ d := fun h' => hc ⟨hc2.1, hc2.2.1, h'⟩
        apply hsig1 _ _ (hx _ (hdeg _ hc2.1 hc2.2.1))
        intro hdvd
        have := Polynomial.natDegree_le_of_dvd hdvd hh
        omega
      · exact le_refl _
  apply antitone_nat_of_succ_le
  intro k
  show pref (h.natDegree + k + 1) h ≤ pref (h.natDegree + k) h
  rw [hpref, hpref, finprod_eq_prod_of_mulSupport_subset _ (hsub (h.natDegree + k + 1) (h.natDegree + k + 1) le_rfl), finprod_eq_prod_of_mulSupport_subset _ (hsub (h.natDegree + k) (h.natDegree + k + 1) (by omega))]
  exact Finset.prod_le_prod₀ (fun P _ => hF0 _ P) (fun P _ => hstep _ P (by omega))
