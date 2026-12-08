import Mathlib

namespace Conjectures.Goldbach.R20LaurentAlgclosedFiveTermsObstructionAux

open LaurentPolynomial

private lemma coeff_one_laurent {K : Type} [Field K] (n : ℤ) :
    (1 : LaurentPolynomial K).coeff n = if n = 0 then 1 else 0 := by
  change (Finsupp.single (0 : ℤ) (1 : K)) n = if n = 0 then 1 else 0
  rw [Finsupp.single_apply]
  by_cases h : n = 0 <;> simp [h, eq_comm]

private lemma coeff_C_mul_T_laurent {K : Type} [Field K] (c : K) (k n : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T k).coeff n = if k = n then c else 0 := by
  have h : LaurentPolynomial.C c * LaurentPolynomial.T k = AddMonoidAlgebra.single k c := by
    change AddMonoidAlgebra.single (0 : ℤ) c * AddMonoidAlgebra.single k (1 : K) =
      AddMonoidAlgebra.single k c
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [h]
  exact Finsupp.single_apply

private lemma coeff_T_mul_laurent {K : Type} [Field K] (m : ℤ) (g : LaurentPolynomial K) (k : ℤ) :
    (LaurentPolynomial.T m * g).coeff k = g.coeff (k - m) := by
  rw [AddMonoidAlgebra.coeff_mul]
  have hT : (LaurentPolynomial.T m : LaurentPolynomial K).coeff = Finsupp.single m (1 : K) := rfl
  rw [hT, Finsupp.sum_single_index]
  · simp only [one_mul]
    rw [Finsupp.sum]
    by_cases hmem : k - m ∈ g.coeff.support
    · rw [Finset.sum_eq_single (k - m)]
      · simp
      · intro b _ hb
        have hne : m + b ≠ k := by omega
        simp [hne]
      · intro h
        exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : m + b ≠ k := by
        intro heq
        apply hmem
        have : b = k - m := by omega
        rwa [← this]
      simp [hne]
  · simp

private lemma coeff_toLaurent_nat {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (p.toLaurent).coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply' Set.univ p.coeff (Set.subset_univ _)
    Nat.castEmbedding.injective.injOn (Set.mem_univ n)

private lemma coeff_toLaurent_neg {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (p.toLaurent).coeff (Int.negSucc n) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  exact Int.noConfusion hm

private lemma coeff_mul_min_ne_zero {K : Type} [Field K]
    (u v : LaurentPolynomial K)
    (hu : u.coeff.support.Nonempty) (hv : v.coeff.support.Nonempty) :
    (u * v).coeff (u.coeff.support.min' hu + v.coeff.support.min' hv) ≠ 0 := by
  set a := u.coeff.support.min' hu
  set b := v.coeff.support.min' hv
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hsum : (∑ x ∈ u.coeff.support, v.coeff.sum fun y r₂ =>
      if x + y = a + b then u.coeff x * r₂ else 0) = u.coeff a * v.coeff b := by
    rw [Finset.sum_eq_single a]
    · rw [Finsupp.sum, Finset.sum_eq_single b]
      · simp
      · intro y _ hy
        have hne : a + y ≠ a + b := by omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.min'_mem _ hv) hmem
    · intro x hx hxa
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro y hy
      have hax : a ≤ x := Finset.min'_le _ x hx
      have hby : b ≤ y := Finset.min'_le _ y hy
      have hne : x + y ≠ a + b := by omega
      simp [hne]
    · intro hmem
      exact absurd (Finset.min'_mem _ hu) hmem
  rw [hsum]
  have hua : u.coeff a ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hu)
  have hvb : v.coeff b ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hv)
  exact mul_ne_zero hua hvb

private lemma coeff_mul_max_ne_zero {K : Type} [Field K]
    (u v : LaurentPolynomial K)
    (hu : u.coeff.support.Nonempty) (hv : v.coeff.support.Nonempty) :
    (u * v).coeff (u.coeff.support.max' hu + v.coeff.support.max' hv) ≠ 0 := by
  set a := u.coeff.support.max' hu
  set b := v.coeff.support.max' hv
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hsum : (∑ x ∈ u.coeff.support, v.coeff.sum fun y r₂ =>
      if x + y = a + b then u.coeff x * r₂ else 0) = u.coeff a * v.coeff b := by
    rw [Finset.sum_eq_single a]
    · rw [Finsupp.sum, Finset.sum_eq_single b]
      · simp
      · intro y _ hy
        have hne : a + y ≠ a + b := by omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.max'_mem _ hv) hmem
    · intro x hx hxa
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro y hy
      have hax : x ≤ a := Finset.le_max' _ x hx
      have hby : y ≤ b := Finset.le_max' _ y hy
      have hne : x + y ≠ a + b := by omega
      simp [hne]
    · intro hmem
      exact absurd (Finset.max'_mem _ hu) hmem
  rw [hsum]
  have hua : u.coeff a ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hu)
  have hvb : v.coeff b ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hv)
  exact mul_ne_zero hua hvb

private lemma unit_eq_C_mul_T {K : Type} [Field K] {u : LaurentPolynomial K} (hu : IsUnit u) :
    ∃ (c : K) (k : ℤ), c ≠ 0 ∧ u = LaurentPolynomial.C c * LaurentPolynomial.T k := by
  rcases hu.exists_right_inv with ⟨v, huv⟩
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_mul] at huv
    exact zero_ne_one huv
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at huv
    exact zero_ne_one huv
  have hus : u.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hu0 (AddMonoidAlgebra.ext h)
  have hvs : v.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hv0 (AddMonoidAlgebra.ext h)
  set a := u.coeff.support.min' hus
  set b := u.coeff.support.max' hus
  set c := v.coeff.support.min' hvs
  set d := v.coeff.support.max' hvs
  have hmin_ne := coeff_mul_min_ne_zero u v hus hvs
  have hmax_ne := coeff_mul_max_ne_zero u v hus hvs
  rw [huv] at hmin_ne hmax_ne
  have hac : a + c = 0 := by
    by_contra h
    rw [coeff_one_laurent, ite_eq_right_iff.mpr (fun h0 => absurd h0 h)] at hmin_ne
    exact hmin_ne rfl
  have hbd : b + d = 0 := by
    by_contra h
    rw [coeff_one_laurent, ite_eq_right_iff.mpr (fun h0 => absurd h0 h)] at hmax_ne
    exact hmax_ne rfl
  have hab : a ≤ b := Finset.min'_le _ b (Finset.max'_mem _ hus)
  have hcd : c ≤ d := Finset.min'_le _ d (Finset.max'_mem _ hvs)
  have heq : a = b := by omega
  refine ⟨u.coeff a, a, Finsupp.mem_support_iff.mp (Finset.min'_mem _ hus), ?_⟩
  ext n
  rw [coeff_C_mul_T_laurent]
  by_cases hn : n = a
  · subst hn
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hn)]
    by_contra hne
    have hmem : n ∈ u.coeff.support := Finsupp.mem_support_iff.mpr hne
    have h1' : a ≤ n := Finset.min'_le _ n hmem
    have h2' : n ≤ b := Finset.le_max' _ n hmem
    omega

private lemma support_card_le_two_of_irreducible {K : Type} [Field K] [IsAlgClosed K]
    {g : LaurentPolynomial K} (hg : Irreducible g) :
    g.coeff.support.card ≤ 2 := by
  have hg0 : g ≠ 0 := hg.ne_zero
  have hgs : g.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hg0 (AddMonoidAlgebra.ext h)
  set m := g.coeff.support.min' hgs
  let g' : LaurentPolynomial K := LaurentPolynomial.T (-m) * g
  have hg'_coeff : ∀ k : ℤ, g'.coeff k = g.coeff (k + m) := by
    intro k
    rw [coeff_T_mul_laurent, sub_neg_eq_add]
  have hg'_neg : ∀ k : ℤ, k < 0 → g'.coeff k = 0 := by
    intro k hk
    rw [hg'_coeff]
    by_contra hne
    have hmem : k + m ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hle : m ≤ k + m := Finset.min'_le _ (k + m) hmem
    omega
  let p : Polynomial K := ∑ k ∈ g'.coeff.support, Polynomial.monomial k.toNat (g'.coeff k)
  have hp_laurent : p.toLaurent = g' := by
    ext k
    cases k with
    | ofNat n =>
      change (p.toLaurent).coeff (n : ℤ) = g'.coeff (n : ℤ)
      rw [coeff_toLaurent_nat]
      have hp_sum : p.coeff n = ∑ x ∈ g'.coeff.support, if x.toNat = n then g'.coeff x else 0 := by
        change (Polynomial.lcoeff K n) p = _
        simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [hp_sum]
      by_cases hmem : (n : ℤ) ∈ g'.coeff.support
      · rw [Finset.sum_eq_single (n : ℤ)]
        · simp
        · intro x hx hxn
          have hx_nn : 0 ≤ x := by
            by_contra hlt
            push Not at hlt
            exact (Finsupp.mem_support_iff.mp hx) (hg'_neg x hlt)
          have hne : x.toNat ≠ n := by omega
          simp [hne]
        · intro h
          exact absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem]
        apply Finset.sum_eq_zero
        intro x hx
        have hx_nn : 0 ≤ x := by
          by_contra hlt
          push Not at hlt
          exact (Finsupp.mem_support_iff.mp hx) (hg'_neg x hlt)
        have hne : x.toNat ≠ n := by
          intro heq
          apply hmem
          have : x = (n : ℤ) := by omega
          rwa [← this]
        simp [hne]
    | negSucc n =>
      rw [coeff_toLaurent_neg]
      symm
      exact hg'_neg (Int.negSucc n) (Int.negSucc_lt_zero n)
  have hp0 : p.coeff 0 ≠ 0 := by
    have h := congr_arg (fun x : LaurentPolynomial K => x.coeff 0) hp_laurent
    have h0 : (p.toLaurent).coeff 0 = p.coeff 0 := coeff_toLaurent_nat p 0
    have hgm : g.coeff m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hgs)
    rw [h0, hg'_coeff, zero_add] at h
    exact h.trans_ne hgm
  have hg_eq : g = LaurentPolynomial.T m * p.toLaurent := by
    rw [hp_laurent]
    simp [g', ← mul_assoc]
  have hp_deg_ne_zero : p.degree ≠ 0 := by
    intro hdeg
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg
    have hunit : IsUnit g := by
      rw [hg_eq, hpC, Polynomial.toLaurent_C]
      exact (LaurentPolynomial.isUnit_T m).mul ((Ne.isUnit hp0).map LaurentPolynomial.C)
    exact hg.not_isUnit hunit
  rcases IsAlgClosed.exists_root p hp_deg_ne_zero with ⟨α, hα⟩
  have hα0 : α ≠ 0 := by
    intro h
    subst h
    rw [Polynomial.IsRoot.def] at hα
    rw [Polynomial.coeff_zero_eq_eval_zero] at hp0
    exact hp0 hα
  rcases Polynomial.dvd_iff_isRoot.mpr hα with ⟨q, hq⟩
  have hg_fac : g = (LaurentPolynomial.T m * (Polynomial.X - Polynomial.C α).toLaurent) * q.toLaurent := by
    rw [hg_eq, hq, map_mul, mul_assoc]
  rcases hg.isUnit_or_isUnit hg_fac with hL | hR
  · exfalso
    have hXunit : IsUnit (Polynomial.X - Polynomial.C α).toLaurent := by
      have hmul := (LaurentPolynomial.isUnit_T (-m)).mul hL
      simpa [← mul_assoc] using hmul
    rcases unit_eq_C_mul_T hXunit with ⟨c, k, _, hck⟩
    have hc0 : ((Polynomial.X - Polynomial.C α).toLaurent).coeff 0 = -α := by
      have h0 : ((Polynomial.X - Polynomial.C α).toLaurent).coeff ((0 : ℕ) : ℤ) =
          (Polynomial.X - Polynomial.C α).coeff 0 := coeff_toLaurent_nat _ 0
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, h0]
      simp
    have hc1 : ((Polynomial.X - Polynomial.C α).toLaurent).coeff 1 = 1 := by
      have h1 : ((Polynomial.X - Polynomial.C α).toLaurent).coeff ((1 : ℕ) : ℤ) =
          (Polynomial.X - Polynomial.C α).coeff 1 := coeff_toLaurent_nat _ 1
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, h1]
      simp
    have hk0 : (0 : ℤ) = k := by
      have h := congr_arg (fun x : LaurentPolynomial K => x.coeff 0) hck
      rw [hc0, coeff_C_mul_T_laurent] at h
      by_contra hne
      rw [ite_eq_right_iff.mpr (fun he => absurd he.symm hne)] at h
      exact neg_ne_zero.mpr hα0 h
    have hk1 : (1 : ℤ) = k := by
      have h := congr_arg (fun x : LaurentPolynomial K => x.coeff 1) hck
      rw [hc1, coeff_C_mul_T_laurent] at h
      by_contra hne
      rw [ite_eq_right_iff.mpr (fun he => absurd he.symm hne)] at h
      exact one_ne_zero h
    omega
  · rcases unit_eq_C_mul_T hR with ⟨c, k, _, hck⟩
    have hsub : g.coeff.support ⊆ {m + k + 1, m + k} := by
      intro n hn
      have hne : g.coeff n ≠ 0 := Finsupp.mem_support_iff.mp hn
      rw [hg_fac, hck] at hne
      have hX : (Polynomial.X - Polynomial.C α).toLaurent =
          LaurentPolynomial.T 1 - LaurentPolynomial.C α := by
        simp [Polynomial.toLaurent_X, Polynomial.toLaurent_C]
      rw [hX] at hne
      have hrew : LaurentPolynomial.T m * (LaurentPolynomial.T 1 - LaurentPolynomial.C α) *
          (LaurentPolynomial.C c * LaurentPolynomial.T k) =
          LaurentPolynomial.C c * LaurentPolynomial.T (m + k + 1) -
          LaurentPolynomial.C (c * α) * LaurentPolynomial.T (m + k) := by
        calc LaurentPolynomial.T m * (LaurentPolynomial.T 1 - LaurentPolynomial.C α) *
              (LaurentPolynomial.C c * LaurentPolynomial.T k)
            = LaurentPolynomial.T m * LaurentPolynomial.T 1 * (LaurentPolynomial.C c * LaurentPolynomial.T k) -
              LaurentPolynomial.T m * LaurentPolynomial.C α * (LaurentPolynomial.C c * LaurentPolynomial.T k) := by ring
          _ = LaurentPolynomial.C c * (LaurentPolynomial.T m * LaurentPolynomial.T k * LaurentPolynomial.T 1) -
              (LaurentPolynomial.C c * LaurentPolynomial.C α) * (LaurentPolynomial.T m * LaurentPolynomial.T k) := by ring
          _ = LaurentPolynomial.C c * LaurentPolynomial.T (m + k + 1) -
              LaurentPolynomial.C (c * α) * LaurentPolynomial.T (m + k) := by
                rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← map_mul]
      rw [hrew, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul_T_laurent,
        coeff_C_mul_T_laurent] at hne
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      rw [ite_eq_right_iff.mpr (fun he => absurd he.symm hnot.1),
        ite_eq_right_iff.mpr (fun he => absurd he.symm hnot.2), sub_self] at hne
      exact hne rfl
    calc g.coeff.support.card ≤ ({m + k + 1, m + k} : Finset ℤ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

end Conjectures.Goldbach.R20LaurentAlgclosedFiveTermsObstructionAux

theorem Conjectures.Goldbach.R20LaurentAlgclosedFiveTermsObstruction : (by
    classical
    exact ∀ (K : Type) [Field K] [IsAlgClosed K] (f : LaurentPolynomial K),
      5 ≤ f.coeff.support.card →
        ¬ ∃ g h : LaurentPolynomial K, Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  classical
  intro K _ _ f hf ⟨g, h, hg, hh, hfg⟩
  have hg2 := Conjectures.Goldbach.R20LaurentAlgclosedFiveTermsObstructionAux.support_card_le_two_of_irreducible hg
  have hh2 := Conjectures.Goldbach.R20LaurentAlgclosedFiveTermsObstructionAux.support_card_le_two_of_irreducible hh
  have hsub : f.coeff.support ⊆ g.coeff.support ∪ h.coeff.support := by
    rw [hfg]
    exact Finsupp.support_add
  have hcard : f.coeff.support.card ≤ 4 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le g.coeff.support h.coeff.support
    omega
  omega
