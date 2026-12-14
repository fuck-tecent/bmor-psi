import Mathlib

theorem C2LimAux.pow_cases (q : ℝ) (hq : 2 ≤ q) (n : ℕ) : q ^ n = 1 ∨ 2 ≤ q ^ n := by
  rcases n with _ | n
  · left
    exact pow_zero q
  · right
    exact le_trans hq (le_self_pow₀ (by linarith) (by omega))

theorem C2LimAux.sig_nonneg (x : ℝ) (hx : x = 1 ∨ 2 ≤ x) (b : Prop) {inst : Decidable b} :
    0 ≤ (if b then x / (x - 1) else 1 - 1 / (x - 1) ^ 2) := by
  rcases hx with rfl | hx
  · split_ifs <;> norm_num
  · have h1 : 0 < x - 1 := by linarith
    split_ifs
    · exact div_nonneg (by linarith) h1.le
    · have h2 : 1 ≤ (x - 1) ^ 2 := by nlinarith
      have h3 : 1 / (x - 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact h2
      linarith

theorem C2LimAux.sig_le_one (x : ℝ) (b : Prop) {inst : Decidable b} (hb : ¬b) :
    (if b then x / (x - 1) else 1 - 1 / (x - 1) ^ 2) ≤ 1 := by
  rw [if_neg hb]
  have : 0 ≤ 1 / (x - 1) ^ 2 := by positivity
  linarith

theorem C2LimAux.fin (K : Type) [Field K] [Fintype K] (d : ℕ) :
    {P : Polynomial K | P.natDegree ≤ d}.Finite := by
  have : Finite (Polynomial.degreeLT K (d + 1)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv K (d + 1)).toEquiv.symm
  refine (Set.finite_range (fun x : Polynomial.degreeLT K (d + 1) => (x : Polynomial K))).subset ?_
  intro P hP
  have hmem : P ∈ Polynomial.degreeLT K (d + 1) := by
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  exact ⟨⟨P, hmem⟩, rfl⟩

theorem C2LimAux.fp_le {α : Type} (f g : α → ℝ) (hf : (Function.mulSupport f).Finite)
    (hg : (Function.mulSupport g).Finite) (h0 : ∀ a, 0 ≤ f a) (hle : ∀ a, f a ≤ g a) :
    ∏ᶠ a, f a ≤ ∏ᶠ a, g a := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset ∪ hg.toFinset)
      (by rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
          exact Set.subset_union_left),
    finprod_eq_prod_of_mulSupport_subset g (s := hf.toFinset ∪ hg.toFinset)
      (by rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
          exact Set.subset_union_right)]
  exact Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => hle i)

theorem C2LimAux.anti {α : Type} (f : ℕ → α → ℝ) (N : ℕ)
    (hfin : ∀ d, (Function.mulSupport (f d)).Finite)
    (hnn : ∀ d P, 0 ≤ f d P)
    (hle : ∀ d, N ≤ d → ∀ P, f (d + 1) P ≤ f d P) :
    Filter.Tendsto (fun d => ∏ᶠ P, f d P) Filter.atTop
      (nhds (⨅ k : ℕ, ∏ᶠ P, f (N + k) P)) := by
  have hanti : Antitone (fun k : ℕ => ∏ᶠ P, f (N + k) P) := by
    apply antitone_nat_of_succ_le
    intro k
    exact C2LimAux.fp_le _ _ (hfin _) (hfin _) (hnn _) (hle (N + k) (by omega))
  have hbdd : BddBelow (Set.range (fun k : ℕ => ∏ᶠ P, f (N + k) P)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact finprod_nonneg (hnn _)
  have ht := tendsto_atTop_ciInf hanti hbdd
  refine (Filter.tendsto_add_atTop_iff_nat N).mp ?_
  refine ht.congr ?_
  intro k
  show (∏ᶠ P, f (N + k) P) = ∏ᶠ P, f (k + N) P
  rw [Nat.add_comm]

theorem Conjectures.Goldbach.C2portLimit : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    let S := fun h : Polynomial K => ⨅ k : ℕ, pref (h.natDegree+k) h
    ∀ h : Polynomial K, h ≠ 0 → A h → Filter.Tendsto (fun d => pref d h) Filter.atTop (nhds (S h))) := by
  intro K _ _ _ q A sigma pref S h hh hA
  have hq2 : (2:ℝ) ≤ q := by
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    show (2:ℝ) ≤ (Fintype.card K : ℝ)
    exact_mod_cast h1
  have hx : ∀ n : ℕ, q ^ n = 1 ∨ 2 ≤ q ^ n := fun n => C2LimAux.pow_cases q hq2 n
  refine C2LimAux.anti _ h.natDegree ?_ ?_ ?_
  · intro d
    apply (C2LimAux.fin K d).subset
    intro P hP
    rw [Function.mem_mulSupport] at hP
    show P.natDegree ≤ d
    by_contra hc
    apply hP
    exact if_neg (fun hcon => hc hcon.2.2)
  · intro d P
    beta_reduce
    split_ifs with hc
    · exact C2LimAux.sig_nonneg _ (hx _) _
    · exact zero_le_one
  · intro d hd P
    beta_reduce
    split_ifs with h1 h2 h2
    · exact le_refl _
    · have hgt : d < P.natDegree := by
        by_contra hc
        exact h2 ⟨h1.1, h1.2.1, by omega⟩
      have hnd : ¬ (P ∣ h) := by
        intro hdv
        have := Polynomial.natDegree_le_of_dvd hdv hh
        omega
      exact C2LimAux.sig_le_one _ _ hnd
    · exfalso
      exact h1 ⟨h2.1, h2.2.1, by omega⟩
    · exact le_refl _
