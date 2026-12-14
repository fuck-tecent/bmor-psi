import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIRoughWindow
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicFactorizationBridge
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.PrimePairReduction

/-!
# Type II Factorization Lift, Non-Squarefree Excision, and Pair Geometry

Provides the algebraic and geometric bridge between integer Type II sums over `(m, d)` and
canonical `CubicInt` bilinear sums over `(β, γ)`:

1. **Squarefree Unique Canonical Factorization**:
   - `existsUnique_canonDivisor_of_squarefree_norm`: if `z.norm.natAbs = m * d` is squarefree,
     there is a unique canonical `γ | z` with `γ.norm.natAbs = d`.
   - `convDeg1Weight_le_one_of_minFac_sep` & `convDeg1Weight_eq_indicator_of_squarefree`:
     for `S_prev` with `2*D/u < q` for all primes `q | u`, `convDeg1Weight A0 γ <= 1`
     unconditionally on `fundDomainIoc D D`, and equals the exact integer indicator on squarefree
     norms `d = u * p`.
   - `card_fundDomain_norm_eq_le_three_pow`: at most `3^r` canonical elements of squarefree norm `m`.
   - `card_primeProdSet_divisors_le`: at most `2^⌊1/(2*τ)⌋₊` divisors of `n <= X` in
     `primeProdSet r U_lo P_hi` when `U_lo >= X^(2*τ)`.

2. **Non-Squarefree Excision** (at threshold `L >= 5`, used at `L = zStar D - 1`):
   - `card_coprimeBox_sq_prime_dvd_le` (`a`-side),
   - `card_fundDomainFinset_sq_prime_dvd_le` (`b`-side).

3. **Geometry of Lifted Pairs `β * γ = ofPair x y`**:
   - `dot3_revVec_cubicToVec3_eq_c`, `isPrimitive3_of_mul_eq_ofPair`,
     `vec3InfNorm_beta_le_of_mul_eq_ofPair`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Squarefree Canonical Factorization & Multiplicity Bounds -/

/-- Helper: for `z ∈ inFundDomain`, `(z.norm.natAbs : ℝ) = (z.norm : ℝ)`. -/
lemma norm_natAbs_cast_eq_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) :
    (z.norm.natAbs : ℝ) = (z.norm : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (norm_pos_of_inFundDomain hz).le)
  simpa using h

/-- Helper: `z.norm.natAbs = 0 ↔ z = 0`. -/
lemma norm_natAbs_eq_zero_iff (z : CubicInt) : z.norm.natAbs = 0 ↔ z = 0 := by
  rw [Int.natAbs_eq_zero, CubicInt.norm_eq_zero_iff]

/-- Helper: elementary harmonic square tail `∑_{q ∈ Icc (L+1) M} 1 / q^2 ≤ 1 / L`. -/
lemma sum_inv_sq_Icc_le_lift (L M : ℕ) (hL : 1 ≤ L) :
    ∑ q ∈ Finset.Icc (L + 1) M, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
  by_cases hLM : M < L + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hLM
    have hstep : ∀ q ∈ Finset.Icc (L + 1) M,
        (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) := by
      intro q hq
      have hq2 : 2 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
      have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ q)
      rw [hcast] at hq1_pos ⊢
      have hsub_eq : (1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / (((q : ℝ) - 1) * (q : ℝ)) := by
        field_simp [hq1_pos.ne', hq_pos.ne']; ring
      rw [hsub_eq]
      have h1 : (q : ℝ) - 1 ≤ (q : ℝ) := by linarith
      have h2 : ((q : ℝ) - 1) * (q : ℝ) ≤ (q : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h1 hq_pos.le
      exact one_div_le_one_div_of_le (mul_pos hq1_pos hq_pos) h2
    have htele : ∀ k : ℕ, L ≤ k →
        ∑ q ∈ Finset.Icc (L + 1) k, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) =
          1 / (L : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ n ih =>
        by_cases hLn : L = n + 1
        · subst hLn; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        · have hLn' : L ≤ n := by omega
          have hsplit : Finset.Icc (L + 1) (n + 1) = insert (n + 1) (Finset.Icc (L + 1) n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih hLn']
          simp only [Nat.add_sub_cancel]; ring
    have h1 := Finset.sum_le_sum hstep
    rw [htele M (by omega)] at h1
    have hMnn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- Helper: norm of a finset product in `CubicInt`. -/
lemma norm_natAbs_prod_cubicInt {ι : Type*} (S : Finset ι) (f : ι → CubicInt) :
    (∏ i ∈ S, f i).norm.natAbs = ∏ i ∈ S, (f i).norm.natAbs := by
  induction S using Finset.induction_on with
  | empty => simp [CubicInt.norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, CubicInt.norm_mul, Int.natAbs_mul, ih]

/-- Helper: norm of a power in `CubicInt`. -/
lemma norm_natAbs_pow_cubicInt (z : CubicInt) (k : ℕ) :
    (z ^ k).norm.natAbs = z.norm.natAbs ^ k := by
  induction k with
  | zero => simp [CubicInt.norm_one]
  | succ m ih => rw [pow_succ, pow_succ, CubicInt.norm_mul, Int.natAbs_mul, ih]

/-- A canonical prime `π` divides `z ≠ 0` iff `1 ≤ canonMultiplicity π z`. -/
lemma dvd_iff_one_le_canonMultiplicity {π z : CubicInt} (hπ : isCanonPrime π) (hz : z ≠ 0) :
    π ∣ z ↔ 1 ≤ canonMultiplicity π z := by
  constructor
  · intro hdvd
    unfold canonMultiplicity
    obtain ⟨q, hq_mem, hq_assoc⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hz
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hπ.2) hdvd
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => (Multiset.countP_eq_zero.mp h0) q hq_mem hq_assoc.symm
  · intro h1
    unfold canonMultiplicity at h1
    have hne : Multiset.countP (fun q => Associated q π) (UniqueFactorizationMonoid.factors z) ≠ 0 := by omega
    rw [ne_eq, Multiset.countP_eq_zero] at hne
    push Not at hne
    obtain ⟨q, hq_mem, hq_assoc⟩ := hne
    exact hq_assoc.dvd_iff_dvd_left.mp (UniqueFactorizationMonoid.dvd_of_mem_factors hq_mem)

/-- Norm of `z ∈ fundDomainFinset P` equals the product of `N(π)^(v_π(z))` over `canonPrimesLe P`. -/
lemma norm_natAbs_eq_prod_canonPrimesLe {P : ℕ} {z : CubicInt} (hz : z ∈ fundDomainFinset (P : ℝ)) :
    z.norm.natAbs = ∏ π ∈ canonPrimesLe P, π.norm.natAbs ^ canonMultiplicity π z := by
  have hfac := eq_canonRep_prod_canonPrimesLe hz
  calc z.norm.natAbs = (canonRep (∏ π ∈ canonPrimesLe P, π ^ canonMultiplicity π z)).norm.natAbs :=
        congrArg (fun w : CubicInt => w.norm.natAbs) hfac
    _ = (∏ π ∈ canonPrimesLe P, π ^ canonMultiplicity π z).norm.natAbs := canonRep_norm_natAbs _
    _ = ∏ π ∈ canonPrimesLe P, (π ^ canonMultiplicity π z).norm.natAbs := norm_natAbs_prod_cubicInt _ _
    _ = ∏ π ∈ canonPrimesLe P, π.norm.natAbs ^ canonMultiplicity π z :=
        Finset.prod_congr rfl fun π _ => norm_natAbs_pow_cubicInt π _

/-- If `z ≠ 0` has squarefree norm, then every canonical prime `π | z` is degree-1 (`π.norm.natAbs.Prime`)
    and has `canonMultiplicity π z = 1`, and distinct canonical primes dividing `z` have distinct norms. -/
lemma squarefree_norm_canonPrime_props {z : CubicInt} (hz : z ≠ 0) (hsq : Squarefree z.norm.natAbs) :
    (∀ π : CubicInt, isCanonPrime π → π ∣ z →
      π.norm.natAbs.Prime ∧ canonMultiplicity π z = 1) ∧
    (∀ π₁ π₂ : CubicInt, isCanonPrime π₁ → isCanonPrime π₂ →
      π₁ ∣ z → π₂ ∣ z → π₁.norm.natAbs = π₂.norm.natAbs → π₁ = π₂) := by
  have hcz_mem : canonRep z ∈ fundDomainFinset ((z.norm.natAbs : ℕ) : ℝ) := by
    rw [mem_fundDomainFinset]
    refine ⟨canonRep_inFundDomain hz, ?_⟩
    rw [← norm_natAbs_cast_eq_of_inFundDomain (canonRep_inFundDomain hz), canonRep_norm_natAbs]
  have hprod := norm_natAbs_eq_prod_canonPrimesLe hcz_mem
  rw [canonRep_norm_natAbs] at hprod
  have hmult_eq : ∀ π, canonMultiplicity π (canonRep z) = canonMultiplicity π z :=
    fun π => canonMultiplicity_eq_of_associated (canonRep_ne_zero hz) hz (canonRep_associated hz)
  simp_rw [hmult_eq] at hprod
  constructor
  · intro π hπ hdvd
    obtain ⟨p, hp, hπ_over⟩ := (mem_canonPrimesOver_unique hπ).exists
    have hndvd : π.norm.natAbs ∣ z.norm.natAbs := by
      rcases hdvd with ⟨q, hq⟩; exact ⟨q.norm.natAbs, by rw [hq, CubicInt.norm_mul, Int.natAbs_mul]⟩
    have hnorm_p : π.norm.natAbs = p := by
      rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hp hπ_over with h1 | h2 | h3
      · exact h1
      · exfalso; rw [h2] at hndvd
        exact hp.not_isUnit (hsq p (by simpa [sq] using hndvd))
      · exfalso; rw [h3] at hndvd
        have hp2 : p * p ∣ z.norm.natAbs := dvd_trans ⟨p, by ring⟩ hndvd
        exact hp.not_isUnit (hsq p hp2)
    refine ⟨hnorm_p ▸ hp, ?_⟩
    have hge1 := (dvd_iff_one_le_canonMultiplicity hπ hz).mp hdvd
    have hπ_mem : π ∈ canonPrimesLe z.norm.natAbs :=
      mem_canonPrimesLe.mpr ⟨hπ, Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => hz ((norm_natAbs_eq_zero_iff z).mp h0)) hndvd⟩
    have hpow_dvd : π.norm.natAbs ^ canonMultiplicity π z ∣ z.norm.natAbs := by
      rw [hprod]
      exact Finset.dvd_prod_of_mem _ hπ_mem
    by_contra hne1
    have hge2 : 2 ≤ canonMultiplicity π z := by omega
    have hp2 : p * p ∣ z.norm.natAbs := by
      rw [← hnorm_p]
      exact dvd_trans (show π.norm.natAbs * π.norm.natAbs ∣ π.norm.natAbs ^ canonMultiplicity π z by
        rw [← sq]; exact pow_dvd_pow _ hge2) hpow_dvd
    exact hp.not_isUnit (hsq p hp2)
  · intro π₁ π₂ hπ₁ hπ₂ hd₁ hd₂ hneq
    by_contra hne
    have hcop : ¬ Associated π₁ π₂ := fun ha => hne <| by
      have h1 := canonRep_eq_of_associated ha
      rwa [canonRep_eq_self_of_inFundDomain hπ₁.1, canonRep_eq_self_of_inFundDomain hπ₂.1] at h1
    have hmul_dvd : π₁ * π₂ ∣ z := by
      rcases hd₁ with ⟨q, hq⟩
      have h2q : π₂ ∣ q := by
        rcases hπ₂.2.dvd_or_dvd (hq ▸ hd₂) with h21 | h2q
        · exfalso
          rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hπ₁.2).dvd_iff.mp h21 with hu | ha
          · exact hπ₂.2.not_isUnit hu
          · exact hcop ha
        · exact h2q
      rcases h2q with ⟨r, hr⟩
      exact ⟨r, by rw [hq, hr]; ring⟩
    have hndvd : π₁.norm.natAbs * π₂.norm.natAbs ∣ z.norm.natAbs := by
      rcases hmul_dvd with ⟨q, hq⟩
      refine ⟨q.norm.natAbs, ?_⟩
      rw [hq, CubicInt.norm_mul, CubicInt.norm_mul, Int.natAbs_mul, Int.natAbs_mul]
    rw [← hneq] at hndvd
    have hgt1 : 1 < π₁.norm.natAbs := norm_natAbs_gt_one_of_isCanonPrime hπ₁
    have hu1 : π₁.norm.natAbs = 1 := Nat.isUnit_iff.mp (hsq π₁.norm.natAbs hndvd)
    omega

/-- **Unique Canonical Factorization Lift for Squarefree Norms**:
    if `z ≠ 0`, `z.norm.natAbs = m * d`, and `Squarefree (m * d)`, then there exists a UNIQUE
    canonical element `γ` (`inFundDomain γ`) such that `γ ∣ z` and `γ.norm.natAbs = d`. -/
theorem existsUnique_canonDivisor_of_squarefree_norm {z : CubicInt} {m d : ℕ}
    (hz : z ≠ 0) (hn : z.norm.natAbs = m * d) (hsq : Squarefree (m * d)) :
    ∃! γ : CubicInt, inFundDomain γ ∧ γ ∣ z ∧ γ.norm.natAbs = d := by
  have hsqz : Squarefree z.norm.natAbs := hn ▸ hsq
  have ⟨hprops, hinj⟩ := squarefree_norm_canonPrime_props hz hsqz
  have hcz_mem : canonRep z ∈ fundDomainFinset ((z.norm.natAbs : ℕ) : ℝ) := by
    rw [mem_fundDomainFinset]
    refine ⟨canonRep_inFundDomain hz, ?_⟩
    rw [← norm_natAbs_cast_eq_of_inFundDomain (canonRep_inFundDomain hz), canonRep_norm_natAbs]
  have hfac_cz := eq_canonRep_prod_canonPrimesLe hcz_mem
  have hmult_eq : ∀ π, canonMultiplicity π (canonRep z) = canonMultiplicity π z :=
    fun π => canonMultiplicity_eq_of_associated (canonRep_ne_zero hz) hz (canonRep_associated hz)
  set Pz : Finset CubicInt := (canonPrimesLe z.norm.natAbs).filter (fun π => π ∣ z)
  have hz_assoc_prod : Associated (∏ π ∈ Pz, π) z := by
    have h1 : ∏ π ∈ canonPrimesLe z.norm.natAbs, π ^ canonMultiplicity π (canonRep z) = ∏ π ∈ Pz, π := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun π hπ => ?_
      rw [hmult_eq]
      have hcp := (mem_canonPrimesLe.mp hπ).1
      by_cases hd : π ∣ z
      · simp only [hd, ↓reduceIte, (hprops π hcp hd).2, pow_one]
      · simp only [hd, ↓reduceIte]
        have h0 : canonMultiplicity π z = 0 := by
          by_contra hne
          exact hd ((dvd_iff_one_le_canonMultiplicity hcp hz).mpr (Nat.one_le_iff_ne_zero.mpr hne))
        rw [h0, pow_zero]
    have h2 : Associated (∏ π ∈ Pz, π) (canonRep z) := by
      rw [← h1]
      have hprod_ne : (∏ π ∈ canonPrimesLe z.norm.natAbs, π ^ canonMultiplicity π (canonRep z)) ≠ 0 := by
        intro h0
        have := congrArg canonRep h0
        rw [← hfac_cz, canonRep_zero] at this
        exact canonRep_ne_zero hz this
      have hca := canonRep_associated hprod_ne
      rw [← hfac_cz] at hca
      exact hca.symm
    exact h2.trans (canonRep_associated hz)
  set Pd : Finset CubicInt := Pz.filter (fun π => π.norm.natAbs ∣ d)
  set γ0 : CubicInt := ∏ π ∈ Pd, π
  have hγ0_dvd_prod : γ0 ∣ ∏ π ∈ Pz, π :=
    Finset.prod_dvd_prod_of_subset Pd Pz id (Finset.filter_subset _ _)
  have hγ0_dvd_z : γ0 ∣ z := dvd_trans hγ0_dvd_prod hz_assoc_prod.dvd
  have hγ0_ne : γ0 ≠ 0 := fun h0 => hz (by rcases hγ0_dvd_z with ⟨q, hq⟩; rw [hq, h0, zero_mul])
  have hγ0_norm : γ0.norm.natAbs = d := by
    have hPz_norm : ∏ π ∈ Pz, π.norm.natAbs = m * d := by
      rw [← norm_natAbs_prod_cubicInt, norm_natAbs_eq_of_associated hz_assoc_prod, hn]
    have hsplit : (∏ π ∈ Pd, π.norm.natAbs) * (∏ π ∈ Pz.filter (fun π => ¬ π.norm.natAbs ∣ d), π.norm.natAbs) = m * d := by
      rw [← Finset.prod_filter_mul_prod_filter_not Pz (fun π => π.norm.natAbs ∣ d) (fun π => π.norm.natAbs)] at hPz_norm
      exact hPz_norm
    have hA_dvd_d : ∏ π ∈ Pd, π.norm.natAbs ∣ d := by
      have hinj_Pd : Set.InjOn (fun π : CubicInt => π.norm.natAbs) (Pd : Set CubicInt) := by
        intro π₁ h₁ π₂ h₂ heq
        have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1
        have h2' := Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1
        exact hinj π₁ π₂ (mem_canonPrimesLe.mp h1'.1).1 (mem_canonPrimesLe.mp h2'.1).1 h1'.2 h2'.2 heq
      have himg : ∏ q ∈ Pd.image (fun π : CubicInt => π.norm.natAbs), q = ∏ π ∈ Pd, π.norm.natAbs :=
        Finset.prod_image hinj_Pd
      rw [← himg]
      refine Finset.prod_primes_dvd d (fun q hq => ?_) (fun q hq => ?_)
      · obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hq
        have h' := Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1
        exact (hprops π (mem_canonPrimesLe.mp h'.1).1 h'.2).1.prime
      · obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hq
        exact (Finset.mem_filter.mp hπ).2
    have hB_cop_d : Nat.Coprime (∏ π ∈ Pz.filter (fun π => ¬ π.norm.natAbs ∣ d), π.norm.natAbs) d := by
      refine Nat.Coprime.prod_left fun π hπ => ?_
      have h' := Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1
      have hp := (hprops π (mem_canonPrimesLe.mp h'.1).1 h'.2).1
      exact hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hπ).2
    have hd_dvd_A : d ∣ ∏ π ∈ Pd, π.norm.natAbs := by
      have hd_dvd_AB : d ∣ (∏ π ∈ Pd, π.norm.natAbs) * (∏ π ∈ Pz.filter (fun π => ¬ π.norm.natAbs ∣ d), π.norm.natAbs) :=
        ⟨m, by linarith⟩
      exact hB_cop_d.symm.dvd_of_dvd_mul_right hd_dvd_AB
    rw [norm_natAbs_prod_cubicInt]
    exact Nat.dvd_antisymm hA_dvd_d hd_dvd_A
  refine ⟨canonRep γ0, ⟨canonRep_inFundDomain hγ0_ne,
      (canonRep_associated hγ0_ne).dvd_iff_dvd_left.mpr hγ0_dvd_z,
      by rw [canonRep_norm_natAbs, hγ0_norm]⟩, ?_⟩
  intro γ' ⟨hdom', hdvd', hnorm'⟩
  have hγ'_ne : γ' ≠ 0 := ne_zero_of_inFundDomain hdom'
  have hz_norm_pos : 0 < z.norm.natAbs := Nat.pos_of_ne_zero fun h0 => hz ((norm_natAbs_eq_zero_iff z).mp h0)
  have hm1 : 1 ≤ m := by
    by_contra hm0; have : m = 0 := by omega
    subst this; simp at hn; omega
  have hdpos : 0 < d := by
    by_contra hd0; have : d = 0 := by omega
    subst this; simp at hn; omega
  have hγ'_mem : γ' ∈ fundDomainFinset ((z.norm.natAbs : ℕ) : ℝ) := by
    rw [mem_fundDomainFinset]
    refine ⟨hdom', ?_⟩
    rw [← norm_natAbs_cast_eq_of_inFundDomain hdom', hnorm', hn]
    exact_mod_cast Nat.le_mul_of_pos_left d hm1
  have hfac' := eq_canonRep_prod_canonPrimesLe hγ'_mem
  have hprod_eq : ∏ π ∈ canonPrimesLe z.norm.natAbs, π ^ canonMultiplicity π γ' = γ0 := by
    dsimp only [γ0]
    have hfilt : ∏ π ∈ Pd, π = ∏ π ∈ canonPrimesLe z.norm.natAbs, if π ∈ Pd then π else 1 := by
      rw [← Finset.prod_filter]
      congr 1; ext π; simp only [Pd, Pz, Finset.mem_filter]; tauto
    rw [hfilt]
    refine Finset.prod_congr rfl fun π hπ => ?_
    have hcp := (mem_canonPrimesLe.mp hπ).1
    by_cases hπd : π ∣ γ'
    · have hπz : π ∣ z := dvd_trans hπd hdvd'
      have hπ_nd : π.norm.natAbs ∣ d := by
        rcases hπd with ⟨q, hq⟩; exact ⟨q.norm.natAbs, by rw [← hnorm', hq, CubicInt.norm_mul, Int.natAbs_mul]⟩
      have hmem_Pd : π ∈ Pd := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hπ, hπz⟩, hπ_nd⟩
      have hsq_γ' : Squarefree γ'.norm.natAbs := hnorm' ▸ hsq.squarefree_of_dvd (dvd_mul_left d m)
      have hm1' := ((squarefree_norm_canonPrime_props hγ'_ne hsq_γ').1 π hcp hπd).2
      simp only [hmem_Pd, ↓reduceIte, hm1', pow_one]
    · have hm0 : canonMultiplicity π γ' = 0 := by
        by_contra hne
        exact hπd ((dvd_iff_one_le_canonMultiplicity hcp hγ'_ne).mpr (Nat.one_le_iff_ne_zero.mpr hne))
      have hnot_Pd : π ∉ Pd := by
        intro hmem
        have hπz : π ∣ z := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
        have hπ_nd : π.norm.natAbs ∣ d := (Finset.mem_filter.mp hmem).2
        have hπ_p := (hprops π hcp hπz).1
        rcases hdvd' with ⟨w, hw⟩
        have hπw : π ∣ w := (hcp.2.dvd_or_dvd (hw ▸ hπz)).resolve_left hπd
        have hnw : w.norm.natAbs = m := by
          have h1 : d * w.norm.natAbs = m * d := by
            rw [← hnorm', ← Int.natAbs_mul, ← CubicInt.norm_mul, ← hw, hn, hnorm']
          exact Nat.eq_of_mul_eq_mul_right hdpos (by linarith)
        have hπ_nm : π.norm.natAbs ∣ m := by
          rcases hπw with ⟨q, hq⟩; exact ⟨q.norm.natAbs, by rw [← hnw, hq, CubicInt.norm_mul, Int.natAbs_mul]⟩
        have hp2 : π.norm.natAbs * π.norm.natAbs ∣ m * d := Nat.mul_dvd_mul hπ_nm hπ_nd
        exact hπ_p.not_isUnit (hsq π.norm.natAbs hp2)
      simp only [hnot_Pd, ↓reduceIte, hm0, pow_zero]
  rw [hfac', hprod_eq]

/-- Unconditional upper bound `convDeg1Weight A0 γ ≤ 1` whenever every `u ∈ S_prev` satisfies
    `2 * D / u < q` for every prime `q ∣ u`. -/
lemma convDeg1Weight_le_one_of_minFac_sep {D : ℝ} (_hDpos : 0 < D)
    (S_prev : Finset ℕ) (A0 : Finset CubicInt)
    (hA0_spec : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ α₀.norm.natAbs ∈ S_prev)
    (hsep : ∀ u ∈ S_prev, 1 ≤ u ∧ ∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ)) :
    ∀ γ ∈ fundDomainIoc D D, convDeg1Weight A0 γ ≤ 1 := by
  intro γ hγ
  have ⟨hγdom, _, hγhi⟩ := mem_fundDomainIoc_iff.mp hγ
  have hγnat : (γ.norm.natAbs : ℝ) ≤ 2 * D := by
    rw [norm_natAbs_cast_eq_of_inFundDomain hγdom]; linarith
  unfold convDeg1Weight
  have hcard : (A0.filter (fun α₀ => ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun α₁ h₁ α₂ h₂ => ?_
    obtain ⟨hα₁_mem, π₁, hπ₁, hγ₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hα₂_mem, π₂, hπ₂, hγ₂⟩ := Finset.mem_filter.mp h₂
    have ⟨hα₁_dom, hα₁_S⟩ := hA0_spec α₁ hα₁_mem
    have ⟨hα₂_dom, hα₂_S⟩ := hA0_spec α₂ hα₂_mem
    have hnorm₁ : γ.norm.natAbs = α₁.norm.natAbs * π₁.norm.natAbs := by
      conv_lhs => rw [hγ₁]
      rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul]
    have hnorm₂ : γ.norm.natAbs = α₂.norm.natAbs * π₂.norm.natAbs := by
      conv_lhs => rw [hγ₂]
      rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul]
    have hlt₁ : ∀ q : ℕ, q.Prime → q ∣ α₁.norm.natAbs → π₁.norm.natAbs < q := by
      intro q hq hq1
      have hpos1 : (0 : ℝ) < (α₁.norm.natAbs : ℝ) := by exact_mod_cast (hsep _ hα₁_S).1
      have hle1 : (π₁.norm.natAbs : ℝ) ≤ 2 * D / (α₁.norm.natAbs : ℝ) := by
        rw [le_div_iff₀ hpos1]
        have : (π₁.norm.natAbs : ℝ) * (α₁.norm.natAbs : ℝ) = (γ.norm.natAbs : ℝ) := by
          rw [hnorm₁]; push_cast; ring
        linarith
      exact_mod_cast lt_of_le_of_lt hle1 ((hsep _ hα₁_S).2 q hq hq1)
    have hlt₂ : ∀ q : ℕ, q.Prime → q ∣ α₂.norm.natAbs → π₂.norm.natAbs < q := by
      intro q hq hq2
      have hpos2 : (0 : ℝ) < (α₂.norm.natAbs : ℝ) := by exact_mod_cast (hsep _ hα₂_S).1
      have hle2 : (π₂.norm.natAbs : ℝ) ≤ 2 * D / (α₂.norm.natAbs : ℝ) := by
        rw [le_div_iff₀ hpos2]
        have : (π₂.norm.natAbs : ℝ) * (α₂.norm.natAbs : ℝ) = (γ.norm.natAbs : ℝ) := by
          rw [hnorm₂]; push_cast; ring
        linarith
      exact_mod_cast lt_of_le_of_lt hle2 ((hsep _ hα₂_S).2 q hq hq2)
    have hp_eq : π₁.norm.natAbs = π₂.norm.natAbs := by
      have hp1_dvd : π₁.norm.natAbs ∣ α₂.norm.natAbs * π₂.norm.natAbs := ⟨α₁.norm.natAbs, by linarith⟩
      have hp2_dvd : π₂.norm.natAbs ∣ α₁.norm.natAbs * π₁.norm.natAbs := ⟨α₂.norm.natAbs, by linarith⟩
      have h2_le_1 : π₂.norm.natAbs ≤ π₁.norm.natAbs := by
        rcases hπ₁.2.dvd_mul.mp hp1_dvd with h | h
        · exact (hlt₂ _ hπ₁.2 h).le
        · exact (Nat.prime_dvd_prime_iff_eq hπ₁.2 hπ₂.2).mp h |>.ge
      have h1_le_2 : π₁.norm.natAbs ≤ π₂.norm.natAbs := by
        rcases hπ₂.2.dvd_mul.mp hp2_dvd with h | h
        · exact (hlt₁ _ hπ₂.2 h).le
        · exact (Nat.prime_dvd_prime_iff_eq hπ₂.2 hπ₁.2).mp h |>.ge
      omega
    have hπ_eq : π₁ = π₂ := by
      by_contra hne
      have hnot_assoc : ¬ Associated π₁ π₂ := fun ha => hne <| by
        have h := canonRep_eq_of_associated ha
        rwa [canonRep_eq_self_of_inFundDomain hπ₁.1.1, canonRep_eq_self_of_inFundDomain hπ₂.1.1] at h
      have hprod1_ne : α₁ * π₁ ≠ 0 := mul_ne_zero (ne_zero_of_inFundDomain hα₁_dom) (ne_zero_of_inFundDomain hπ₁.1.1)
      have hprod2_ne : α₂ * π₂ ≠ 0 := mul_ne_zero (ne_zero_of_inFundDomain hα₂_dom) (ne_zero_of_inFundDomain hπ₂.1.1)
      have h2_dvd_γ : π₂ ∣ γ := by
        rw [hγ₂]; exact (canonRep_associated hprod2_ne).dvd_iff_dvd_right.mpr (dvd_mul_left π₂ α₂)
      have h2_dvd_α1 : π₂ ∣ α₁ := by
        have h2_prod : π₂ ∣ α₁ * π₁ := (canonRep_associated hprod1_ne).dvd_iff_dvd_right.mp (hγ₁ ▸ h2_dvd_γ)
        rcases hπ₂.1.2.dvd_or_dvd h2_prod with h2a | h2p
        · exact h2a
        · exfalso
          rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hπ₁.1.2).dvd_iff.mp h2p with hu | ha
          · exact hπ₂.1.2.not_isUnit hu
          · exact hnot_assoc ha
      have hp1_dvd_α1 : π₁.norm.natAbs ∣ α₁.norm.natAbs := by
        rw [hp_eq]
        rcases h2_dvd_α1 with ⟨q, hq⟩; exact ⟨q.norm.natAbs, by rw [hq, CubicInt.norm_mul, Int.natAbs_mul]⟩
      exact lt_irrefl _ (hlt₁ _ hπ₁.2 hp1_dvd_α1)
    subst hπ_eq
    have hprod1_ne : α₁ * π₁ ≠ 0 := mul_ne_zero (ne_zero_of_inFundDomain hα₁_dom) (ne_zero_of_inFundDomain hπ₁.1.1)
    have hprod2_ne : α₂ * π₁ ≠ 0 := mul_ne_zero (ne_zero_of_inFundDomain hα₂_dom) (ne_zero_of_inFundDomain hπ₁.1.1)
    have hassoc_prod : Associated (α₁ * π₁) (α₂ * π₁) :=
      (canonRep_associated hprod1_ne).symm.trans (by rw [← hγ₁, hγ₂]; exact canonRep_associated hprod2_ne)
    rcases hassoc_prod with ⟨u, hu⟩
    have hπ_ne : π₁ ≠ 0 := ne_zero_of_inFundDomain hπ₁.1.1
    have hα_eq_u : α₁ * (u : CubicInt) = α₂ :=
      mul_right_cancel₀ hπ_ne (by linear_combination hu)
    have hcr := canonRep_eq_of_associated ⟨u, hα_eq_u⟩
    rwa [canonRep_eq_self_of_inFundDomain hα₁_dom, canonRep_eq_self_of_inFundDomain hα₂_dom] at hcr
  exact_mod_cast hcard

/-- Exact equality `convDeg1Weight A0 γ = 1_{∃ u ∈ S_prev, ∃ p.Prime, γ.norm.natAbs = u * p}`
    on every squarefree-norm `γ ∈ fundDomainIoc D D`, when `A0` contains ALL canonical elements
    with norm in `S_prev`. -/
lemma convDeg1Weight_eq_indicator_of_squarefree {D B_hi : ℝ} (hDpos : 0 < D)
    (S_prev : Finset ℕ) (hS_le : ∀ u ∈ S_prev, (u : ℝ) ≤ B_hi)
    (hsep : ∀ u ∈ S_prev, 1 ≤ u ∧ ∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ)) :
    let A0 := (fundDomainFinset B_hi).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev)
    ∀ γ ∈ fundDomainIoc D D, Squarefree γ.norm.natAbs →
      convDeg1Weight A0 γ =
        if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ γ.norm.natAbs = u * p then 1 else 0 := by
  intro A0 γ hγ hsq
  have hA0_spec : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ α₀.norm.natAbs ∈ S_prev := fun α₀ hα =>
    ⟨(mem_fundDomainFinset.mp (Finset.mem_filter.mp hα).1).1, (Finset.mem_filter.mp hα).2⟩
  have hle1 := convDeg1Weight_le_one_of_minFac_sep hDpos S_prev A0 hA0_spec hsep γ hγ
  have hγdom := (mem_fundDomainIoc_iff.mp hγ).1
  have hγne : γ ≠ 0 := ne_zero_of_inFundDomain hγdom
  split_ifs with hex
  · obtain ⟨u, huS, p, hp, hnorm_eq⟩ := hex
    obtain ⟨α₀, ⟨hα_dom, hα_dvd, hα_norm⟩, _⟩ :=
      existsUnique_canonDivisor_of_squarefree_norm (m := p) (d := u) hγne
        (by rw [hnorm_eq, mul_comm]) (by rw [mul_comm, ← hnorm_eq]; exact hsq)
    rcases hα_dvd with ⟨w, hw⟩
    have hw_ne : w ≠ 0 := fun h0 => hγne (by rw [hw, h0, mul_zero])
    have hw_norm : w.norm.natAbs = p := by
      have h1 : u * w.norm.natAbs = u * p := by
        rw [← hα_norm, ← Int.natAbs_mul, ← CubicInt.norm_mul, ← hw, hnorm_eq, hα_norm]
      exact Nat.eq_of_mul_eq_mul_left (hsep u huS).1 h1
    set π₁ := canonRep w
    have hπ₁_deg1 : isDeg1CanonPrime π₁ := by
      have hpn : π₁.norm.natAbs = p := by rw [canonRep_norm_natAbs, hw_norm]
      exact ⟨⟨canonRep_inFundDomain hw_ne, isPrime_of_norm_natAbs_prime (hpn ▸ hp)⟩, hpn ▸ hp⟩
    have hα₀_mem : α₀ ∈ A0 := by
      refine Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hα_dom, ?_⟩, hα_norm ▸ huS⟩
      rw [← norm_natAbs_cast_eq_of_inFundDomain hα_dom, hα_norm]
      exact hS_le u huS
    have hγ_eq : γ = canonRep (α₀ * π₁) := by
      have hassoc : Associated (α₀ * π₁) γ := by
        rw [hw]; exact (Associated.refl α₀).mul_mul (canonRep_associated hw_ne)
      rw [canonRep_eq_of_associated hassoc, canonRep_eq_self_of_inFundDomain hγdom]
    have hge1 : 1 ≤ convDeg1Weight A0 γ := by
      unfold convDeg1Weight
      have hpos_card : 1 ≤ (A0.filter (fun α => ∃ π, isDeg1CanonPrime π ∧ γ = canonRep (α * π))).card :=
        Finset.card_pos.mpr ⟨α₀, Finset.mem_filter.mpr ⟨hα₀_mem, π₁, hπ₁_deg1, hγ_eq⟩⟩
      exact_mod_cast hpos_card
    linarith
  · unfold convDeg1Weight
    have hempty : A0.filter (fun α₀ => ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro α₀ hα ⟨π₁, hπ₁, hγ_eq⟩
      apply hex
      refine ⟨α₀.norm.natAbs, (Finset.mem_filter.mp hα).2, π₁.norm.natAbs, hπ₁.2, ?_⟩
      conv_lhs => rw [hγ_eq]
      rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul]
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- At most `3^r` canonical elements in `Z[cbrt 2]` have a given squarefree norm `m` with `r` prime factors. -/
lemma card_fundDomain_norm_eq_le_three_pow :
    ∀ (r : ℕ) {m : ℕ}, 1 ≤ m → Squarefree m → m.primeFactors.card = r →
      ((fundDomainFinset (m : ℝ)).filter (fun β => β.norm.natAbs = m)).card ≤ 3 ^ r := by
  intro r
  induction r with
  | zero =>
    intro m hm1 hsq hcard
    have hm_eq1 : m = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, Finset.card_eq_zero.mp hcard, Finset.prod_empty]
    subst hm_eq1
    have hle1 : ((fundDomainFinset ((1 : ℕ) : ℝ)).filter (fun β => β.norm.natAbs = 1)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun β₁ h₁ β₂ h₂ => ?_
      have h1_dom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp h₁).1).1
      have h2_dom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp h₂).1).1
      have hu1 : IsUnit β₁ := (isUnit_iff_norm_natAbs_eq_one β₁).mpr (Finset.mem_filter.mp h₁).2
      have hu2 : IsUnit β₂ := (isUnit_iff_norm_natAbs_eq_one β₂).mpr (Finset.mem_filter.mp h₂).2
      have hassoc : Associated β₁ β₂ := associated_of_dvd_dvd hu1.dvd hu2.dvd
      have hcr := canonRep_eq_of_associated hassoc
      rwa [canonRep_eq_self_of_inFundDomain h1_dom, canonRep_eq_self_of_inFundDomain h2_dom] at hcr
    simpa using hle1
  | succ k ih =>
    intro m hm1 hsq hcard
    have hne_pf : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne_pf
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    set m' : ℕ := m / p
    have hm_eq : m' * p = m := Nat.div_mul_cancel hp_dvd
    have hm'1 : 1 ≤ m' := by
      by_cases hm'0 : m' = 0
      · rw [hm'0, zero_mul] at hm_eq; omega
      · exact Nat.pos_of_ne_zero hm'0
    have hm'_sq : Squarefree m' := hsq.squarefree_of_dvd ⟨p, hm_eq.symm⟩
    have hp_ndvd_m' : ¬ p ∣ m' := fun h => hp.not_isUnit (hsq p (by rw [← hm_eq]; exact Nat.mul_dvd_mul_right h p))
    have hpf_m' : m'.primeFactors = m.primeFactors.erase p := by
      ext q; simp only [Nat.mem_primeFactors, Finset.mem_erase]
      constructor
      · rintro ⟨hq, hqm', _⟩
        refine ⟨fun hqp => hp_ndvd_m' (hqp ▸ hqm'), hq, dvd_trans hqm' ⟨p, hm_eq.symm⟩, by omega⟩
      · rintro ⟨hqp, hq, hqm, _⟩
        refine ⟨hq, ?_, by omega⟩
        rw [← hm_eq] at hqm
        exact (hq.dvd_mul.mp hqm).resolve_right fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
    have hcard_m' : m'.primeFactors.card = k := by
      rw [hpf_m', Finset.card_erase_of_mem hp_mem, hcard]; omega
    set S_m := (fundDomainFinset (m : ℝ)).filter (fun β => β.norm.natAbs = m)
    set S_m' := (fundDomainFinset (m' : ℝ)).filter (fun β => β.norm.natAbs = m')
    have hsub : S_m ⊆ (canonPrimesOver p ×ˢ S_m').image (fun pair => canonRep (pair.1 * pair.2)) := by
      intro β hβ
      have ⟨hβ_fd, hβ_norm⟩ := Finset.mem_filter.mp hβ
      have hβ_dom := (mem_fundDomainFinset.mp hβ_fd).1
      have hβ_ne : β ≠ 0 := ne_zero_of_inFundDomain hβ_dom
      obtain ⟨π, ⟨hπ_dom, ⟨w, hw⟩, hπ_norm⟩, _⟩ :=
        existsUnique_canonDivisor_of_squarefree_norm (m := m') (d := p) hβ_ne
          (by rw [hβ_norm, hm_eq]) (by rw [hm_eq]; exact hsq)
      have hw_ne : w ≠ 0 := fun h0 => hβ_ne (by rw [hw, h0, mul_zero])
      have hw_norm : w.norm.natAbs = m' := by
        have h1 : p * w.norm.natAbs = m' * p := by
          rw [← hπ_norm, ← Int.natAbs_mul, ← CubicInt.norm_mul, ← hw, hβ_norm, ← hm_eq, hπ_norm]
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
      have hπ_over : π ∈ canonPrimesOver p := by
        refine (mem_canonPrimesOver_iff hp).mpr ⟨⟨hπ_dom, isPrime_of_norm_natAbs_prime (hπ_norm ▸ hp)⟩, ?_⟩
        have h1 := CubicInt.mul_cofactor π
        have hnat : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg (norm_pos_of_inFundDomain hπ_dom).le
        exact ⟨π.cofactor, by
          have hc : (p : CubicInt) = (π.norm : CubicInt) := by
            rw [← hπ_norm, ← Int.cast_natCast, hnat]
          exact hc.trans h1.symm⟩
      set β' := canonRep w
      have hβ'_mem : β' ∈ S_m' := by
        have hβ'_dom := canonRep_inFundDomain hw_ne
        have hβ'_norm : β'.norm.natAbs = m' := by rw [canonRep_norm_natAbs, hw_norm]
        refine Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hβ'_dom, ?_⟩, hβ'_norm⟩
        rw [← norm_natAbs_cast_eq_of_inFundDomain hβ'_dom, hβ'_norm]
      refine Finset.mem_image.mpr ⟨(π, β'), Finset.mem_product.mpr ⟨hπ_over, hβ'_mem⟩, ?_⟩
      have hassoc : Associated (π * β') β := by
        rw [hw]; exact (Associated.refl π).mul_mul (canonRep_associated hw_ne)
      rw [canonRep_eq_of_associated hassoc, canonRep_eq_self_of_inFundDomain hβ_dom]
    calc S_m.card ≤ ((canonPrimesOver p ×ˢ S_m').image (fun pair => canonRep (pair.1 * pair.2))).card :=
          Finset.card_le_card hsub
      _ ≤ (canonPrimesOver p ×ˢ S_m').card := Finset.card_image_le
      _ = (canonPrimesOver p).card * S_m'.card := Finset.card_product _ _
      _ ≤ 3 * 3 ^ k := Nat.mul_le_mul (card_canonPrimesOver_le_three hp) (ih hm'1 hm'_sq hcard_m')
      _ = 3 ^ (k + 1) := by ring

/-- Constant bound on the number of divisors of `n ∈ [1, X]` belonging to `primeProdSet r U_lo P_hi`
    when `U_lo ≥ X^(2*τ)`. -/
lemma card_primeProdSet_divisors_le {X τ : ℝ} (hX : 1 ≤ X) (hτ0 : 0 < τ)
    {r U_lo P_hi n : ℕ} (hU : X ^ (2 * τ) ≤ (U_lo : ℝ)) (hn1 : 1 ≤ n) (hnX : (n : ℝ) ≤ X) :
    ((primeProdSet r U_lo P_hi).filter (fun m => m ∣ n)).card ≤ 2 ^ ⌊1 / (2 * τ)⌋₊ := by
  set P_big : Finset ℕ := n.primeFactors.filter (fun p => U_lo ≤ p)
  have hPbig_card : P_big.card ≤ ⌊1 / (2 * τ)⌋₊ := by
    have hXpos : 0 < X := by linarith
    have hpow : (X ^ (2 * τ)) ^ P_big.card ≤ X := by
      calc (X ^ (2 * τ)) ^ P_big.card
          = ∏ _p ∈ P_big, X ^ (2 * τ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ P_big, (p : ℝ) := by
            have hle : ∀ S : Finset ℕ, (∀ p ∈ S, X ^ (2 * τ) ≤ (p : ℝ)) →
                ∏ _p ∈ S, X ^ (2 * τ) ≤ ∏ p ∈ S, (p : ℝ) := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro _; simp
              | insert a s ha ih =>
                intro h
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (h a (Finset.mem_insert_self a s))
                  (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
                  (Finset.prod_nonneg fun _ _ => by positivity) (Nat.cast_nonneg a)
            exact hle P_big fun p hp => le_trans hU (by exact_mod_cast (Finset.mem_filter.mp hp).2)
        _ = ((∏ p ∈ P_big, p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (n : ℝ) := by
            have hdvd : ∏ p ∈ P_big, p ∣ n :=
              Finset.prod_primes_dvd n (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
                (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
            exact_mod_cast Nat.le_of_dvd (by omega) hdvd
        _ ≤ X := hnX
    by_cases hX1 : X = 1
    · subst hX1
      have hn1' : n = 1 := by exact_mod_cast le_antisymm hnX (by exact_mod_cast hn1)
      subst hn1'; simp [P_big]
    · have hXgt1 : 1 < X := lt_of_le_of_ne hX (Ne.symm hX1)
      have hlog_pos : 0 < Real.log X := Real.log_pos hXgt1
      have h1 : (P_big.card : ℝ) * (2 * τ * Real.log X) ≤ Real.log X := by
        have h := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hXpos _) _) hpow
        rw [Real.log_pow, Real.log_rpow hXpos] at h
        linarith
      have h2 : (P_big.card : ℝ) ≤ 1 / (2 * τ) := by
        rw [le_div_iff₀ (by positivity)]
        have : (P_big.card : ℝ) * (2 * τ) * Real.log X ≤ 1 * Real.log X := by linarith
        exact le_of_mul_le_mul_right this hlog_pos
      exact Nat.le_floor h2
  have hmaps : ∀ m ∈ (primeProdSet r U_lo P_hi).filter (fun m => m ∣ n),
      m.primeFactors ∈ P_big.powerset := by
    intro m hm
    have ⟨hmM, hmn⟩ := Finset.mem_filter.mp hm
    have ⟨_, _, _, _, hpf⟩ := mem_primeProdSet_iff.mp hmM
    rw [Finset.mem_powerset]
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd hmn, by omega⟩,
      (hpf p hp).1⟩
  have hinj : Set.InjOn Nat.primeFactors
      (((primeProdSet r U_lo P_hi).filter (fun m => m ∣ n)) : Set ℕ) := by
    intro m₁ h₁ m₂ h₂ heq
    have hsq1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp h₁).1).2.2.1
    have hsq2 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp h₂).1).2.2.1
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  calc ((primeProdSet r U_lo P_hi).filter (fun m => m ∣ n)).card
      ≤ P_big.powerset.card := Finset.card_le_card_of_injOn Nat.primeFactors hmaps hinj
    _ = 2 ^ P_big.card := Finset.card_powerset P_big
    _ ≤ 2 ^ ⌊1 / (2 * τ)⌋₊ := Nat.pow_le_pow_right (by norm_num) hPbig_card

/-! ## Section 2: Non-Squarefree Excision (`a`-Side and `b`-Side) -/

/-- `a`-side non-squarefree excision above threshold `L >= 5`:
    number of coprime pairs `(a, b) ∈ [1, N]^2` with `q^2 ∣ a^3 + 2*b^3` for some prime `q > L`. -/
theorem card_coprimeBox_sq_prime_dvd_le {N L : ℕ} (hN : 1 ≤ N) (hL : 5 ≤ L) :
    let M : ℕ := Nat.sqrt (3 * N ^ 3)
    (((coprimeBox N).filter (fun p =>
        ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ p.1 ^ 3 + 2 * p.2 ^ 3)).card : ℝ) ≤
      12 * (N : ℝ) ^ 2 / (L : ℝ) + 72 * (N : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) + 3 * (M : ℝ) := by
  intro M
  set S := (coprimeBox N).filter (fun p =>
    ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ p.1 ^ 3 + 2 * p.2 ^ 3)
  set LargeSet := ((Finset.Icc (L + 1) M).filter Nat.Prime).biUnion (fun q => coprimeCubicDivSet N (q ^ 2))
  have hsub : S ⊆ LargeSet := by
    intro p hp
    have ⟨hp_cop, q, hq_prime, hLq, hq2⟩ := Finset.mem_filter.mp hp
    have hval_mem := cubic_val_mem_Icc_of_mem_coprimeBox hp_cop
    have hval_pos : 0 < p.1 ^ 3 + 2 * p.2 ^ 3 := (Finset.mem_Icc.mp hval_mem).1
    have hval_le : p.1 ^ 3 + 2 * p.2 ^ 3 ≤ 3 * N ^ 3 := (Finset.mem_Icc.mp hval_mem).2
    have hq2_le : q ^ 2 ≤ 3 * N ^ 3 := le_trans (Nat.le_of_dvd hval_pos hq2) hval_le
    have hq_le_M : q ≤ M := Nat.le_sqrt.mpr (by simpa [sq] using hq2_le)
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_le_M⟩, hq_prime⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp_cop, hq2⟩
  have h1 : (S.card : ℝ) ≤ ∑ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime,
      ((coprimeCubicDivSet N (q ^ 2)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hper : ∀ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime,
      ((coprimeCubicDivSet N (q ^ 2)).card : ℝ) ≤
        12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 + 24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 3 := by
    intro q hq
    have ⟨hq_Icc, hq_prime⟩ := Finset.mem_filter.mp hq
    have hq5 : 5 ≤ q := by have := (Finset.mem_Icc.mp hq_Icc).1; omega
    have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq_prime.ne_zero⟩
    rw [coprimeCubicDivSet_card_eq_sum N (q ^ 2), Nat.cast_sum]
    have hsum_r : ∑ r ∈ cubicCongRoots (q ^ 2), ((coprimeLatticeBoxSet N (q ^ 2) (r.val : ℤ)).card : ℝ) ≤
        ∑ _r ∈ cubicCongRoots (q ^ 2),
          (4 * (N : ℝ) ^ 2 / ((q ^ 2 : ℕ) : ℝ) + 8 * (N : ℝ) / (((q ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) + 1) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_dvd : ((q ^ 2 : ℕ) : ℤ) ∣ (r.val : ℤ) ^ 3 + 2 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mp
        push_cast; rw [ZMod.natCast_zmod_val]; exact (Finset.mem_filter.mp hr).2
      have hsub' : ((coprimeLatticeBoxSet N (q ^ 2) (r.val : ℤ)).card : ℝ) ≤
          ((latticeBoxSet N (q ^ 2) (r.val : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact le_trans hsub' (latticeBoxSet_card_le_rpow (pow_pos hq_prime.pos 2) hr_dvd)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_r
    have hcard3 : ((cubicCongRoots (q ^ 2)).card : ℝ) ≤ 3 := by
      exact_mod_cast card_cubicCongRoots_prime_sq_le hq_prime hq5
    have hq2_rpow : (((q ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) = (q : ℝ) ^ ((2 : ℝ) / 3) := by
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]; norm_num
    have hcast2 : ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 := by push_cast; rfl
    rw [hq2_rpow, hcast2] at hsum_r
    have hnn : 0 ≤ 4 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 + 8 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 1 := by positivity
    calc ∑ r ∈ cubicCongRoots (q ^ 2), ((coprimeLatticeBoxSet N (q ^ 2) (r.val : ℤ)).card : ℝ)
        ≤ ((cubicCongRoots (q ^ 2)).card : ℝ) *
            (4 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 + 8 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 1) := hsum_r
      _ ≤ 3 * (4 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 + 8 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 1) :=
            mul_le_mul_of_nonneg_right hcard3 hnn
      _ = 12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 + 24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 3 := by ring
  have h2 := le_trans h1 (Finset.sum_le_sum hper)
  have h3 : ∑ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime,
        (12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 + 24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 3) ≤
      ∑ q ∈ Finset.Icc (L + 1) M,
        (12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 + 24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) + 3) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  conv_rhs at h3 => rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ q ∈ Finset.Icc (L + 1) M, 12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤ 12 * (N : ℝ) ^ 2 / (L : ℝ) := by
    have hpull : ∑ q ∈ Finset.Icc (L + 1) M, 12 * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 =
        12 * (N : ℝ) ^ 2 * ∑ q ∈ Finset.Icc (L + 1) M, (1 : ℝ) / (q : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    have := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_lift L M (by omega)) (by positivity : (0 : ℝ) ≤ 12 * (N : ℝ) ^ 2)
    linarith [show 12 * (N : ℝ) ^ 2 * (1 / (L : ℝ)) = 12 * (N : ℝ) ^ 2 / (L : ℝ) by ring]
  have hB : ∑ q ∈ Finset.Icc (L + 1) M, 24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) ≤
      72 * (N : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) := by
    have hsub' : Finset.Icc (L + 1) M ⊆ Finset.Icc 1 M := fun x hx => by
      simp only [Finset.mem_Icc] at hx ⊢; omega
    have hpull : ∑ q ∈ Finset.Icc (L + 1) M, 24 * (N : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) =
        24 * (N : ℝ) * ∑ q ∈ Finset.Icc (L + 1) M, (1 : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    have hle1 : ∑ q ∈ Finset.Icc (L + 1) M, (1 : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) ≤
        ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / ((q : ℝ) ^ ((2 : ℝ) / 3)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ => by positivity
    have := mul_le_mul_of_nonneg_left (le_trans hle1 (sum_inv_rpow_two_thirds_le M)) (by positivity : (0 : ℝ) ≤ 24 * (N : ℝ))
    linarith
  have hC : ∑ _q ∈ Finset.Icc (L + 1) M, (3 : ℝ) ≤ 3 * (M : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have : ((M + 1 - (L + 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show M + 1 - (L + 1) ≤ M by omega)
    linarith
  linarith

/-- `b`-side non-squarefree excision above threshold `L >= 1`:
    number of `z ∈ fundDomainFinset X` with `q^2 ∣ z.norm.natAbs` for some prime `q > L`. -/
theorem card_fundDomainFinset_sq_prime_dvd_le :
    ∃ C_sq : ℝ, 0 < C_sq ∧
      ∀ {X : ℝ} {L : ℕ}, 1 ≤ X → 1 ≤ L →
        (((fundDomainFinset X).filter (fun z =>
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ z.norm.natAbs)).card : ℝ) ≤
          C_sq * X / (L : ℝ) := by
  obtain ⟨C_fd, hCfd_pos, hCfd⟩ := card_fundDomainFinset_le_linear
  refine ⟨12 * (C_fd + 1), by positivity, fun {X} {L} hX hL => ?_⟩
  set M : ℕ := Nat.sqrt ⌊X⌋₊
  set S := (fundDomainFinset X).filter (fun z =>
    ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ z.norm.natAbs)
  have hcover : S ⊆ ((Finset.Icc (L + 1) M).filter Nat.Prime).biUnion (fun q =>
      (fundDomainFinset X).filter (fun z => q ^ 2 ∣ z.norm.natAbs)) := by
    intro z hz
    have ⟨hz_fd, q, hq_p, hLq, hq2⟩ := Finset.mem_filter.mp hz
    have ⟨hdom, hz_le⟩ := mem_fundDomainFinset.mp hz_fd
    have hz_pos : 0 < z.norm.natAbs := Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
    have hz_floor : z.norm.natAbs ≤ ⌊X⌋₊ := Nat.le_floor (by rw [norm_natAbs_cast_eq_of_inFundDomain hdom]; exact hz_le)
    have hq_le_M : q ≤ M := Nat.le_sqrt.mpr (by simpa [sq] using le_trans (Nat.le_of_dvd hz_pos hq2) hz_floor)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_le_M⟩, hq_p⟩,
      Finset.mem_filter.mpr ⟨hz_fd, hq2⟩⟩
  have hper : ∀ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime,
      (((fundDomainFinset X).filter (fun z => q ^ 2 ∣ z.norm.natAbs)).card : ℝ) ≤
        12 * (C_fd + 1) * X / (q : ℝ) ^ 2 := by
    intro q hq
    have ⟨hq_Icc, hq_p⟩ := Finset.mem_filter.mp hq
    have hq_pos : 0 < q := hq_p.pos
    have hq2_leX : (q : ℝ) ^ 2 ≤ X := by
      have h1 : q ^ 2 ≤ ⌊X⌋₊ := by
        have := Nat.le_sqrt.mp (Finset.mem_Icc.mp hq_Icc).2; simpa [sq] using this
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    have hXq2_ge1 : 1 ≤ X / (q : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hq2_leX
    set D_set : Finset CubicInt :=
      (canonPrimesOver q).filter (fun π => q ^ 2 ≤ π.norm.natAbs) ∪
      ((canonPrimesOver q ×ˢ canonPrimesOver q).image (fun p => p.1 * p.2))
    have hD_card : D_set.card ≤ 12 := by
      have hc3 := card_canonPrimesOver_le_three hq_p
      calc D_set.card ≤ ((canonPrimesOver q).filter (fun π => q ^ 2 ≤ π.norm.natAbs)).card +
            ((canonPrimesOver q ×ˢ canonPrimesOver q).image (fun p => p.1 * p.2)).card := Finset.card_union_le _ _
        _ ≤ (canonPrimesOver q).card + (canonPrimesOver q ×ˢ canonPrimesOver q).card :=
            Nat.add_le_add (Finset.card_filter_le _ _) Finset.card_image_le
        _ = (canonPrimesOver q).card + (canonPrimesOver q).card * (canonPrimesOver q).card := by rw [Finset.card_product]
        _ ≤ 3 + 3 * 3 := by nlinarith
        _ = 12 := by norm_num
    have hD_norm : ∀ δ ∈ D_set, δ ≠ 0 ∧ q ^ 2 ≤ δ.norm.natAbs := by
      intro δ hδ
      rcases Finset.mem_union.mp hδ with h1 | h2
      · have ⟨ho, hn⟩ := Finset.mem_filter.mp h1
        exact ⟨ne_zero_of_inFundDomain ((mem_canonPrimesOver_iff hq_p).mp ho).1.1, hn⟩
      · obtain ⟨⟨π₁, π₂⟩, hmem, rfl⟩ := Finset.mem_image.mp h2
        have ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        have hcp1 := ((mem_canonPrimesOver_iff hq_p).mp h1).1
        have hcp2 := ((mem_canonPrimesOver_iff hq_p).mp h2).1
        have hge : ∀ π ∈ canonPrimesOver q, q ≤ π.norm.natAbs := fun π hπ => by
          rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hq_p hπ with ha | hb | hc
          · omega
          · rw [hb]; exact Nat.le_self_pow (by norm_num) q
          · rw [hc]; exact Nat.le_self_pow (by norm_num) q
        refine ⟨mul_ne_zero (ne_zero_of_inFundDomain hcp1.1) (ne_zero_of_inFundDomain hcp2.1), ?_⟩
        rw [CubicInt.norm_mul, Int.natAbs_mul, sq]
        exact Nat.mul_le_mul (hge π₁ h1) (hge π₂ h2)
    have hsub_D : (fundDomainFinset X).filter (fun z => q ^ 2 ∣ z.norm.natAbs) ⊆
        D_set.biUnion (fun δ => (fundDomainFinset (X / (q : ℝ) ^ 2)).image (fun w => canonRep (δ * w))) := by
      intro z hz
      have ⟨hz_fd, hq2_z⟩ := Finset.mem_filter.mp hz
      have ⟨hz_dom, hz_le⟩ := mem_fundDomainFinset.mp hz_fd
      have hz_ne : z ≠ 0 := ne_zero_of_inFundDomain hz_dom
      have hex_δ : ∃ δ ∈ D_set, δ ∣ z := by
        have hcz_mem : z ∈ fundDomainFinset ((z.norm.natAbs : ℕ) : ℝ) := by
          rw [mem_fundDomainFinset]
          exact ⟨hz_dom, by rw [← norm_natAbs_cast_eq_of_inFundDomain hz_dom]⟩
        have hprod := norm_natAbs_eq_prod_canonPrimesLe hcz_mem
        have hq_dvd_prod : q ∣ ∏ π ∈ canonPrimesLe z.norm.natAbs, π.norm.natAbs ^ canonMultiplicity π z := by
          rw [← hprod]; exact dvd_trans (dvd_pow_self q (by norm_num)) hq2_z
        obtain ⟨π₁, hπ₁_le, hq_dvd_π₁⟩ := hq_p.prime.exists_mem_finset_dvd hq_dvd_prod
        have hcp₁ := (mem_canonPrimesLe.mp hπ₁_le).1
        have hmult₁_pos : 1 ≤ canonMultiplicity π₁ z := by
          by_contra h0; have hm0 : canonMultiplicity π₁ z = 0 := by omega
          rw [hm0, pow_zero] at hq_dvd_π₁; exact hq_p.not_dvd_one hq_dvd_π₁
        have hπ₁_dvd : π₁ ∣ z := (dvd_iff_one_le_canonMultiplicity hcp₁ hz_ne).mpr hmult₁_pos
        have hπ₁_over : π₁ ∈ canonPrimesOver q := by
          obtain ⟨p', hp', hover'⟩ := (mem_canonPrimesOver_unique hcp₁).exists
          have hq_dvd_p' : q ∣ p' :=
            hq_p.prime.dvd_of_dvd_pow (dvd_trans (hq_p.prime.dvd_of_dvd_pow hq_dvd_π₁)
              (norm_natAbs_dvd_cube_of_mem_canonPrimesOver hp' hover'))
          have heqp : q = p' := (Nat.prime_dvd_prime_iff_eq hq_p hp').mp hq_dvd_p'
          rwa [heqp]
        by_cases hbig : q ^ 2 ≤ π₁.norm.natAbs
        · exact ⟨π₁, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hπ₁_over, hbig⟩), hπ₁_dvd⟩
        · have hn1 : π₁.norm.natAbs = q := by
            rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hq_p hπ₁_over with h | h | h
            · exact h
            · exfalso; omega
            · exfalso; have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq_pos (by norm_num); omega
          rcases hπ₁_dvd with ⟨w, hw⟩
          have hw_ne : w ≠ 0 := fun h0 => hz_ne (by rw [hw, h0, mul_zero])
          have hq_dvd_w : q ∣ w.norm.natAbs := by
            have h1 : q * q ∣ q * w.norm.natAbs := by
              have h2 : z.norm.natAbs = q * w.norm.natAbs := by
                rw [hw, CubicInt.norm_mul, Int.natAbs_mul, hn1]
              rw [← h2]; simpa [sq] using hq2_z
            exact (Nat.mul_dvd_mul_iff_left hq_pos).mp h1
          have hcw_mem : canonRep w ∈ fundDomainFinset ((w.norm.natAbs : ℕ) : ℝ) := by
            rw [mem_fundDomainFinset]
            exact ⟨canonRep_inFundDomain hw_ne, by
              rw [← norm_natAbs_cast_eq_of_inFundDomain (canonRep_inFundDomain hw_ne), canonRep_norm_natAbs]⟩
          have hprod_w := norm_natAbs_eq_prod_canonPrimesLe hcw_mem
          rw [canonRep_norm_natAbs] at hprod_w
          rw [hprod_w] at hq_dvd_w
          obtain ⟨π₂, hπ₂_le, hq_dvd_π₂⟩ := hq_p.prime.exists_mem_finset_dvd hq_dvd_w
          have hcp₂ := (mem_canonPrimesLe.mp hπ₂_le).1
          have hmult₂_pos : 1 ≤ canonMultiplicity π₂ (canonRep w) := by
            by_contra h0; have hm0 : canonMultiplicity π₂ (canonRep w) = 0 := by omega
            rw [hm0, pow_zero] at hq_dvd_π₂; exact hq_p.not_dvd_one hq_dvd_π₂
          have hπ₂_dvd_w : π₂ ∣ w :=
            (canonRep_associated hw_ne).dvd_iff_dvd_right.mp ((dvd_iff_one_le_canonMultiplicity hcp₂ (canonRep_ne_zero hw_ne)).mpr hmult₂_pos)
          have hπ₂_over : π₂ ∈ canonPrimesOver q := by
            obtain ⟨p', hp', hover'⟩ := (mem_canonPrimesOver_unique hcp₂).exists
            have hq_dvd_p' : q ∣ p' :=
              hq_p.prime.dvd_of_dvd_pow (dvd_trans (hq_p.prime.dvd_of_dvd_pow hq_dvd_π₂)
                (norm_natAbs_dvd_cube_of_mem_canonPrimesOver hp' hover'))
            have heqp : q = p' := (Nat.prime_dvd_prime_iff_eq hq_p hp').mp hq_dvd_p'
            rwa [heqp]
          refine ⟨π₁ * π₂, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(π₁, π₂), Finset.mem_product.mpr ⟨hπ₁_over, hπ₂_over⟩, rfl⟩), ?_⟩
          rcases hπ₂_dvd_w with ⟨u, hu⟩
          exact ⟨u, by rw [hw, hu]; ring⟩
      obtain ⟨δ, hδ_mem, w, hw⟩ := hex_δ
      have ⟨hδ_ne, hδ_norm⟩ := hD_norm δ hδ_mem
      have hw_ne : w ≠ 0 := fun h0 => hz_ne (by rw [hw, h0, mul_zero])
      set w' := canonRep w
      have hw'_mem : w' ∈ fundDomainFinset (X / (q : ℝ) ^ 2) := by
        rw [mem_fundDomainFinset]
        refine ⟨canonRep_inFundDomain hw_ne, ?_⟩
        rw [← norm_natAbs_cast_eq_of_inFundDomain (canonRep_inFundDomain hw_ne), canonRep_norm_natAbs]
        rw [le_div_iff₀ (by positivity)]
        have hmul_le : (w.norm.natAbs : ℝ) * (q : ℝ) ^ 2 ≤ (z.norm.natAbs : ℝ) := by
          have : w.norm.natAbs * q ^ 2 ≤ z.norm.natAbs := by
            rw [hw, CubicInt.norm_mul, Int.natAbs_mul, mul_comm]
            exact Nat.mul_le_mul_right _ hδ_norm
          exact_mod_cast this
        linarith [norm_natAbs_cast_eq_of_inFundDomain hz_dom]
      refine Finset.mem_biUnion.mpr ⟨δ, hδ_mem, Finset.mem_image.mpr ⟨w', hw'_mem, ?_⟩⟩
      have hassoc : Associated (δ * w') z := by
        rw [hw]; exact (Associated.refl δ).mul_mul (canonRep_associated hw_ne)
      rw [canonRep_eq_of_associated hassoc, canonRep_eq_self_of_inFundDomain hz_dom]
    have hcard_le : (((fundDomainFinset X).filter (fun z => q ^ 2 ∣ z.norm.natAbs)).card : ℝ) ≤
        12 * ((fundDomainFinset (X / (q : ℝ) ^ 2)).card : ℝ) := by
      have hnat : ((fundDomainFinset X).filter (fun z => q ^ 2 ∣ z.norm.natAbs)).card ≤
          12 * (fundDomainFinset (X / (q : ℝ) ^ 2)).card := by
        calc ((fundDomainFinset X).filter (fun z => q ^ 2 ∣ z.norm.natAbs)).card
            ≤ (D_set.biUnion (fun δ => (fundDomainFinset (X / (q : ℝ) ^ 2)).image (fun w => canonRep (δ * w)))).card :=
              Finset.card_le_card hsub_D
          _ ≤ ∑ δ ∈ D_set, ((fundDomainFinset (X / (q : ℝ) ^ 2)).image (fun w => canonRep (δ * w))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _δ ∈ D_set, (fundDomainFinset (X / (q : ℝ) ^ 2)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = D_set.card * (fundDomainFinset (X / (q : ℝ) ^ 2)).card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 12 * (fundDomainFinset (X / (q : ℝ) ^ 2)).card := Nat.mul_le_mul_right _ hD_card
      exact_mod_cast hnat
    have hfd := hCfd (X / (q : ℝ) ^ 2) hXq2_ge1
    calc (((fundDomainFinset X).filter (fun z => q ^ 2 ∣ z.norm.natAbs)).card : ℝ)
        ≤ 12 * (C_fd * (X / (q : ℝ) ^ 2)) := by linarith
      _ ≤ 12 * (C_fd + 1) * X / (q : ℝ) ^ 2 := by
          have : 0 ≤ X / (q : ℝ) ^ 2 := by positivity
          linarith [show 12 * (C_fd * (X / (q : ℝ) ^ 2)) = 12 * C_fd * (X / (q : ℝ) ^ 2) by ring,
            show 12 * (C_fd + 1) * X / (q : ℝ) ^ 2 = 12 * C_fd * (X / (q : ℝ) ^ 2) + 12 * (X / (q : ℝ) ^ 2) by ring]
  have hS_le : (S.card : ℝ) ≤ ∑ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime,
      (((fundDomainFinset X).filter (fun z => q ^ 2 ∣ z.norm.natAbs)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hsum1 := le_trans hS_le (Finset.sum_le_sum hper)
  have hsum2 : ∑ q ∈ (Finset.Icc (L + 1) M).filter Nat.Prime, 12 * (C_fd + 1) * X / (q : ℝ) ^ 2 ≤
      ∑ q ∈ Finset.Icc (L + 1) M, 12 * (C_fd + 1) * X / (q : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hpull : ∑ q ∈ Finset.Icc (L + 1) M, 12 * (C_fd + 1) * X / (q : ℝ) ^ 2 =
      12 * (C_fd + 1) * X * ∑ q ∈ Finset.Icc (L + 1) M, (1 : ℝ) / (q : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hinv := sum_inv_sq_Icc_le_lift L M hL
  have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 12 * (C_fd + 1) * X)
  linarith [show 12 * (C_fd + 1) * X * (1 / (L : ℝ)) = 12 * (C_fd + 1) * X / (L : ℝ) by ring]

/-! ## Section 3: Geometry of Lifted Pairs `β * γ = ofPair x y` -/

/-- Exact orthogonality: `(β * γ).c = 0` is literally `dot3 (revVec β) (cubicToVec3 γ) = 0`. -/
lemma dot3_revVec_cubicToVec3_eq_c (β γ : CubicInt) :
    dot3 (revVec β) (cubicToVec3 γ) = (β * γ).c := by
  unfold dot3 revVec cubicToVec3
  change β.c * γ.a + β.b * γ.b + β.a * γ.c = β.a * γ.c + β.b * γ.b + β.c * γ.a
  ring

/-- `revVec` and `cubicToVec3` are both primitive whenever `β * γ = ofPair x y` with `Nat.Coprime x y`. -/
lemma isPrimitive3_of_mul_eq_ofPair {x y : ℕ} (hcop : Nat.Coprime x y) {β γ : CubicInt}
    (hmul : β * γ = ofPair x y) :
    isPrimitive3 (revVec β) ∧ isPrimitive3 (cubicToVec3 γ) := by
  have hβ_dvd : β ∣ ofPair x y := ⟨γ, hmul.symm⟩
  have hγ_dvd : γ ∣ ofPair x y := ⟨β, by rw [mul_comm, hmul]⟩
  have h1 := gcd3_revVec_eq_one_of_dvd_ofPair hcop hβ_dvd
  have h2 := gcd3_revVec_eq_one_of_dvd_ofPair hcop hγ_dvd
  have hgcd_rev : ∀ z : CubicInt, t2Gcd3 (revVec z) = 1 → isPrimitive3 (revVec z) ∧ isPrimitive3 (cubicToVec3 z) := by
    intro z hz
    unfold t2Gcd3 revVec at hz
    unfold isPrimitive3 revVec cubicToVec3
    refine ⟨hz, ?_⟩
    rw [← Nat.gcd_assoc, Nat.gcd_comm z.a.natAbs z.b.natAbs, Nat.gcd_assoc,
      Nat.gcd_comm z.a.natAbs z.c.natAbs, ← Nat.gcd_assoc, Nat.gcd_comm z.b.natAbs z.c.natAbs,
      Nat.gcd_assoc]
    exact hz
  exact ⟨(hgcd_rev β h1).1, (hgcd_rev γ h2).2⟩

/-- Automatic `L∞` bound on `β` when `β * γ = ofPair x y`, `1 ≤ x, y ≤ N`, `γ ∈ fundDomainIoc D D`. -/
lemma vec3InfNorm_beta_le_of_mul_eq_ofPair {N x y : ℕ} {D : ℝ} (hDpos : 0 < D)
    (hx : x ≤ N) (hy : y ≤ N) {β γ : CubicInt}
    (hγdom : inFundDomain γ) (hD_le : D ≤ (γ.norm : ℝ)) (hmul : β * γ = ofPair x y) :
    (vec3InfNorm (revVec β) : ℝ) ≤ 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) := by
  have hD13_pos : 0 < D ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hDpos _
  have hNγ_pos : (0 : ℝ) < (γ.norm : ℝ) := by exact_mod_cast norm_pos_of_inFundDomain hγdom
  have hNγ13_ge : D ^ ((1 : ℝ) / 3) ≤ (γ.norm : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hDpos.le hD_le (by norm_num)
  have hu_mem := torusU_mem_Ico_of_inFundDomain hγdom
  have hs0_γ : D ^ ((1 : ℝ) / 3) ≤ sigmaReal γ := by
    rw [sigma0_eq_of_inFundDomain hγdom]
    have he1 : 1 ≤ eps0 ^ torusU γ := Real.one_le_rpow (by linarith [eps0_gt]) hu_mem.1
    nlinarith [Real.rpow_pos_of_pos hNγ_pos ((1 : ℝ) / 3)]
  have hs1_γ : (1 / 2 : ℝ) * D ^ ((1 : ℝ) / 3) ≤ ‖sigma1 γ‖ := by
    rw [norm_sigma1_eq_of_inFundDomain hγdom]
    have heps_lt4 : eps0 < 4 := by rw [eps0_eq]; linarith [cbrt2_lt, cbrt2_sq_lt]
    have he_ge : (1 / 2 : ℝ) ≤ eps0 ^ (-(torusU γ) / 2) := by
      have h1 : eps0 ^ (-((1 : ℝ) / 2)) ≤ eps0 ^ (-(torusU γ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [eps0_gt]) (by linarith [hu_mem.2])
      have h2 : (4 : ℝ) ^ (-((1 : ℝ) / 2)) ≤ eps0 ^ (-((1 : ℝ) / 2)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg eps0_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos eps0_pos _)
          (Real.rpow_le_rpow eps0_pos.le heps_lt4.le (by norm_num))
      have h4 : (4 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num), show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
          rw [← Real.sqrt_eq_rpow]; norm_num]
        norm_num
      linarith
    have hnn := Real.rpow_nonneg hNγ_pos.le ((1 : ℝ) / 3)
    calc (1 / 2 : ℝ) * D ^ ((1 : ℝ) / 3) ≤ (1 / 2 : ℝ) * (γ.norm : ℝ) ^ ((1 : ℝ) / 3) := by linarith
      _ ≤ eps0 ^ (-(torusU γ) / 2) * (γ.norm : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right he_ge hnn
      _ = (γ.norm : ℝ) ^ ((1 : ℝ) / 3) * eps0 ^ (-(torusU γ) / 2) := mul_comm _ _
  have hxR : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx
  have hyR : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy
  have hs0_xy : |sigmaReal (ofPair x y)| ≤ 3 * (N : ℝ) := by
    have heq : sigmaReal (ofPair x y) = (x : ℝ) + (y : ℝ) * cbrt2 := by
      unfold ofPair; simp [sigmaReal, sigma0Fun]
    rw [heq, abs_of_nonneg (by have := cbrt2_pos; positivity)]
    nlinarith [cbrt2_lt]
  have hs1_xy : ‖sigma1 (ofPair x y)‖ ≤ 3 * (N : ℝ) := by
    have hsq : ‖sigma1 (ofPair x y)‖ ^ 2 ≤ (3 * (N : ℝ)) ^ 2 := by
      rw [← sigma1NormSq_eq_norm_sq, sigma1NormSq_eq]
      unfold ofPair sigma1Re sigma1Im
      simp only [Int.cast_natCast, Int.cast_zero, zero_mul, sub_zero]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hexpand : ((x : ℝ) - 1 / 2 * (y : ℝ) * cbrt2 - 1 / 2 * 0 * cbrt2 ^ 2) ^ 2 +
          (Real.sqrt 3 / 2 * ((y : ℝ) * cbrt2)) ^ 2 =
          (x : ℝ) ^ 2 - (x : ℝ) * (y : ℝ) * cbrt2 + (y : ℝ) ^ 2 * cbrt2 ^ 2 := by
        nlinarith [h3]
      rw [hexpand]
      have hxy : 0 ≤ (x : ℝ) * (y : ℝ) * cbrt2 := by have := cbrt2_pos; positivity
      nlinarith [cbrt2_sq_lt, sq_nonneg ((x : ℝ) - (N : ℝ)), sq_nonneg ((y : ℝ) - (N : ℝ))]
    nlinarith [norm_nonneg (sigma1 (ofPair x y)), show (0 : ℝ) ≤ 3 * (N : ℝ) by positivity]
  have hs0_β : |sigmaReal β| ≤ 3 * (N : ℝ) / D ^ ((1 : ℝ) / 3) := by
    have hm := congrArg sigmaReal hmul
    rw [map_mul] at hm
    have habs : |sigmaReal β| * sigmaReal γ = |sigmaReal (ofPair x y)| := by
      rw [← abs_of_pos (lt_of_lt_of_le hD13_pos hs0_γ), ← abs_mul, hm]
    rw [le_div_iff₀ hD13_pos]
    calc |sigmaReal β| * D ^ ((1 : ℝ) / 3) ≤ |sigmaReal β| * sigmaReal γ :=
          mul_le_mul_of_nonneg_left hs0_γ (abs_nonneg _)
      _ = |sigmaReal (ofPair x y)| := habs
      _ ≤ 3 * (N : ℝ) := hs0_xy
  have hs1_β : ‖sigma1 β‖ ≤ 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) := by
    have hm := congrArg sigma1 hmul
    rw [map_mul] at hm
    have hnm : ‖sigma1 β‖ * ‖sigma1 γ‖ = ‖sigma1 (ofPair x y)‖ := by rw [← norm_mul, hm]
    rw [le_div_iff₀ hD13_pos]
    have h1 : ‖sigma1 β‖ * ((1 / 2 : ℝ) * D ^ ((1 : ℝ) / 3)) ≤ 3 * (N : ℝ) := by
      calc ‖sigma1 β‖ * ((1 / 2 : ℝ) * D ^ ((1 : ℝ) / 3)) ≤ ‖sigma1 β‖ * ‖sigma1 γ‖ :=
            mul_le_mul_of_nonneg_left hs1_γ (norm_nonneg _)
        _ = ‖sigma1 (ofPair x y)‖ := hnm
        _ ≤ 3 * (N : ℝ) := hs1_xy
    linarith
  have hsum_le : (|sigmaReal β| + 2 * ‖sigma1 β‖) / 3 ≤ 5 * (N : ℝ) / D ^ ((1 : ℝ) / 3) := by
    linarith [show (3 * (N : ℝ) / D ^ ((1 : ℝ) / 3) + 2 * (6 * (N : ℝ) / D ^ ((1 : ℝ) / 3))) / 3 =
      5 * (N : ℝ) / D ^ ((1 : ℝ) / 3) by ring]
  have ha : |(β.a : ℝ)| ≤ 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) := by
    have := abs_coord_a_le β; have : 0 ≤ (N : ℝ) / D ^ ((1 : ℝ) / 3) := by positivity
    linarith [show 5 * (N : ℝ) / D ^ ((1 : ℝ) / 3) = 5 * ((N : ℝ) / D ^ ((1 : ℝ) / 3)) by ring,
      show 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) = 6 * ((N : ℝ) / D ^ ((1 : ℝ) / 3)) by ring]
  have hb : |(β.b : ℝ)| ≤ 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) := by
    have h1 := abs_coord_b_le β
    have h2 : |(β.b : ℝ)| * 1 ≤ |(β.b : ℝ)| * cbrt2 :=
      mul_le_mul_of_nonneg_left (by linarith [cbrt2_gt]) (abs_nonneg _)
    have : 0 ≤ (N : ℝ) / D ^ ((1 : ℝ) / 3) := by positivity
    linarith [show 5 * (N : ℝ) / D ^ ((1 : ℝ) / 3) = 5 * ((N : ℝ) / D ^ ((1 : ℝ) / 3)) by ring,
      show 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) = 6 * ((N : ℝ) / D ^ ((1 : ℝ) / 3)) by ring]
  have hc : |(β.c : ℝ)| ≤ 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) := by
    have h1 := abs_coord_c_le β
    have h2 : |(β.c : ℝ)| * 1 ≤ |(β.c : ℝ)| * cbrt2 ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith [cbrt2_sq_gt]) (abs_nonneg _)
    have : 0 ≤ (N : ℝ) / D ^ ((1 : ℝ) / 3) := by positivity
    linarith [show 5 * (N : ℝ) / D ^ ((1 : ℝ) / 3) = 5 * ((N : ℝ) / D ^ ((1 : ℝ) / 3)) by ring,
      show 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) = 6 * ((N : ℝ) / D ^ ((1 : ℝ) / 3)) by ring]
  unfold vec3InfNorm revVec
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs]
  exact max_le hc (max_le hb ha)

end

end HeathBrown2001
