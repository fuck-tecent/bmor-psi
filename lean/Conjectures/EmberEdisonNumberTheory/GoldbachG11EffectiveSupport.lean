import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.GoldbachG11EffectiveSupportFacts

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport :
    ∀ {N m p : ℕ} {ε : ℝ}, (∃ t s q k : ℕ, q.Prime ∧ s.Prime ∧ t.Prime ∧ Nat.Coprime (q * s * t) N ∧ (N : ℝ)^(4 / 53 : ℝ) ≤ (q : ℝ) ∧ q ≤ s ∧ s ≤ t ∧ (t : ℝ) ≤ (N : ℝ)^(4 / 33 : ℝ) ∧ 1 ≤ k ∧ k ≤ N ∧ MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.SurvivesSieve 1 q k ∧ q * s * t * k < N ∧ Nat.Coprime (q * s * t * k) N ∧ ε * (N : ℝ)^(29 / 33 : ℝ) < ((q * s * t * k : ℕ) : ℝ) ∧ ((q * s * t * k : ℕ) : ℝ) < (N : ℝ)^(49 / 53 : ℝ) ∧ m = q * s * t * k) → p.Prime → (N : ℝ)^(4 / 53 : ℝ) ≤ (p : ℝ) → 0 < m * p ∧ (∀ r ∈ (m * p).primeFactors, (N : ℝ)^(4 / 53 : ℝ) ≤ (r : ℝ)) ∧ (m * p).primeFactors.card ≤ 21 := by
  intro N m p ε hm hp hzp
  rcases hm with ⟨t, s, q, k, hq, hs, ht, hqst, hzq, hqs, hst, htb,
    hk1, hkN, hsurv, hbody, hcop, hlo, hhi, rfl⟩
  have hu : (⟨t, s, q, k⟩ : GoldbachG11SwitchedBody) ∈
      goldbachG11SwitchedBodies N ((N : ℝ)^(4 / 53 : ℝ)) ((N : ℝ)^(4 / 33 : ℝ)) :=
    mem_goldbachG11SwitchedBodies_iff.mpr
      ⟨hq, hs, ht, hqst, hzq, hqs, hst, htb, hk1, hkN, hsurv, hbody⟩
  have hgood : (⟨t, s, q, k⟩ : GoldbachG11SwitchedBody) ∈
      goldbachG11GoodSwitchedBodies N ((N : ℝ)^(4 / 53 : ℝ)) ((N : ℝ)^(4 / 33 : ℝ)) :=
    mem_goldbachG11GoodSwitchedBodies_iff.mpr ⟨hu, hcop⟩
  have hsupport : q * s * t * k ∈
      goldbachG11ProductSupport N ((N : ℝ)^(4 / 53 : ℝ)) ((N : ℝ)^(4 / 33 : ℝ)) :=
    mem_goldbachG11ProductSupport_iff.mpr ⟨⟨t, s, q, k⟩, hgood, rfl⟩
  have heffective : q * s * t * k ∈ goldbachG11EffectiveProductSupport N ε := by
    unfold goldbachG11EffectiveProductSupport
    exact Finset.mem_filter.mpr ⟨hsupport, hlo, hhi⟩
  exact goldbachG11_effectiveProduct_mul_prime_factors heffective hp hzp
