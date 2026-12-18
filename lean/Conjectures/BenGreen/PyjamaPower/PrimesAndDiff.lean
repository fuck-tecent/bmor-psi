import Mathlib
import Conjectures.Erdos.Beal55KummerRealization
import Conjectures.BenGreen.PyjamaPower.Defs

/-!
# Module 1: Prime Pickers in Arithmetic Progressions and Discrete Lemma 1.1

Provides:
1. `chebyshev_prime_count_lower`: elementary lower bound `π(X) ≥ X / (16 * log X)` for `X ≥ 100`.
2. `primeMod4_of_beal55`: `Beal55SplitHyp → PrimeMod4Hyp`.
3. `primesMod12_of_beal55`: `Beal55SplitHyp → PrimesMod12Hyp`.
4. `lem_diff_discrete`: discrete finite-grid version of Korsky's Lemma 1.1 (zero measure theory).
-/

noncomputable section

namespace PyjamaUpper

open Finset Real Module NumberField
open scoped BigOperators NumberField

/-! ## Part 1: Elementary Chebyshev Lower Bound on `π(X)` -/

private lemma centralBinom_factor_le (n p : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    p ^ (multiplicity p (Nat.centralBinom n)) ≤ 2 * n := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : multiplicity p (Nat.centralBinom n) ≤ Nat.log p (2 * n) := by
    have hmul : Nat.centralBinom n * (n.factorial * n.factorial) = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at h
      simpa [Nat.centralBinom, mul_assoc] using h
    have hcb_ne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hnf_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
    have hv := congrArg (multiplicity p) hmul
    rw [Nat.multiplicity_mul hcb_ne (mul_ne_zero hnf_ne hnf_ne),
        Nat.multiplicity_mul hnf_ne hnf_ne] at hv
    set L := Nat.log p (2 * n) + 1
    have h2n_lt : Nat.log p (2 * n) < L := Nat.lt_succ_self _
    have hn_lt : Nat.log p n < L :=
      lt_of_le_of_lt (Nat.log_mono_right (by omega)) h2n_lt
    rw [multiplicity_factorial h2n_lt, multiplicity_factorial hn_lt] at hv
    have hterm : ∀ k ∈ Finset.Ico 1 L, (2 * n) / p ^ k ≤ 2 * (n / p ^ k) + 1 := by
      intro k _
      have hpk : 0 < p ^ k := pow_pos hp.pos k
      have hdiv := Nat.div_add_mod n (p ^ k)
      have hmod := Nat.mod_lt n hpk
      have h2 := Nat.div_add_mod (2 * n) (p ^ k)
      have hlt : 2 * n < p ^ k * (2 * (n / p ^ k) + 2) := by nlinarith
      have hq_lt : (2 * n) / p ^ k < 2 * (n / p ^ k) + 2 :=
        (Nat.div_lt_iff_lt_mul hpk).mpr (by nlinarith)
      omega
    have hsum_le : ∑ k ∈ Finset.Ico 1 L, (2 * n) / p ^ k ≤
        2 * (∑ k ∈ Finset.Ico 1 L, n / p ^ k) + (L - 1) := by
      calc ∑ k ∈ Finset.Ico 1 L, (2 * n) / p ^ k
          ≤ ∑ k ∈ Finset.Ico 1 L, (2 * (n / p ^ k) + 1) := Finset.sum_le_sum hterm
        _ = 2 * (∑ k ∈ Finset.Ico 1 L, n / p ^ k) + (Finset.Ico 1 L).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
        _ = 2 * (∑ k ∈ Finset.Ico 1 L, n / p ^ k) + (L - 1) := by simp
    omega
  exact (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by omega))

private lemma four_pow_le_mul_centralBinom (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 4 ^ n := by
    rw [Nat.sum_range_choose, show (2 : ℕ) ^ (2 * n) = (2 ^ 2) ^ n by rw [pow_mul]]
    norm_num
  calc 4 ^ n
      = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := hsum.symm
    _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), Nat.centralBinom n := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [Nat.centralBinom, Nat.mul_div_cancel_left n (by norm_num : 0 < 2)] using
          Nat.choose_le_middle k (2 * n)
    _ = (2 * n + 1) * Nat.centralBinom n := by simp

private lemma centralBinom_le_pow_primeCount (n : ℕ) (hn : 1 ≤ n) :
    Nat.centralBinom n ≤ (2 * n) ^ ((Finset.Icc 2 (2 * n)).filter Nat.Prime).card := by
  have hcb_ne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hfact : ∏ p ∈ (Nat.centralBinom n).primeFactors,
      p ^ ((Nat.centralBinom n).factorization p) = Nat.centralBinom n := by
    have hprod_ne : (∏ p ∈ (Nat.centralBinom n).primeFactors,
        p ^ ((Nat.centralBinom n).factorization p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hfeq : (∏ p ∈ (Nat.centralBinom n).primeFactors,
        p ^ ((Nat.centralBinom n).factorization p)).factorization =
        (Nat.centralBinom n).factorization := by
      have h := Nat.factorization_prod_pow_eq_self (f := (Nat.centralBinom n).factorization)
        (fun p hp => Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp))
      simpa [Finsupp.prod, Nat.support_factorization] using h
    exact Nat.factorization_inj hprod_ne hcb_ne hfeq
  have hsub : (Nat.centralBinom n).primeFactors ⊆ (Finset.Icc 2 (2 * n)).filter Nat.Prime := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Nat.centralBinom n := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ 2 * n := by
      have h1 : p ^ 1 ≤ p ^ multiplicity p (Nat.centralBinom n) := by
        apply Nat.pow_le_pow_right hprime.pos
        have : Fact p.Prime := ⟨hprime⟩
        exact one_le_multiplicity_of_dvd hcb_ne hdvd
      simpa using h1.trans (centralBinom_factor_le n p hprime hn)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, hle⟩, hprime⟩
  calc Nat.centralBinom n
      = ∏ p ∈ (Nat.centralBinom n).primeFactors, p ^ ((Nat.centralBinom n).factorization p) :=
        hfact.symm
    _ ≤ ∏ _p ∈ (Nat.centralBinom n).primeFactors, (2 * n) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hprime := Nat.prime_of_mem_primeFactors hp
        rw [Nat.factorization_def _ hprime]
        exact centralBinom_factor_le n p hprime hn
    _ = (2 * n) ^ (Nat.centralBinom n).primeFactors.card := by simp
    _ ≤ (2 * n) ^ ((Finset.Icc 2 (2 * n)).filter Nat.Prime).card :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
  rw [Real.log_rpow hx0] at h1
  linarith

lemma chebyshev_prime_count_lower {X : ℕ} (hX : 100 ≤ X) :
    (X : ℝ) / (16 * Real.log (X : ℝ)) ≤ (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ) := by
  set n := X / 2
  have hn : 50 ≤ n := by omega
  have h2n_le : 2 * n ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsub : ((Finset.Icc 2 (2 * n)).filter Nat.Prime).card ≤
      ((Finset.Icc 2 X).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans h2n_le⟩, hp.2⟩
  have hnat : 4 ^ n ≤ (2 * n + 1) * X ^ ((Finset.Icc 2 X).filter Nat.Prime).card := by
    calc 4 ^ n
        ≤ (2 * n + 1) * Nat.centralBinom n := four_pow_le_mul_centralBinom n
      _ ≤ (2 * n + 1) * (2 * n) ^ ((Finset.Icc 2 (2 * n)).filter Nat.Prime).card :=
          Nat.mul_le_mul_left _ (centralBinom_le_pow_primeCount n (by omega))
      _ ≤ (2 * n + 1) * X ^ ((Finset.Icc 2 (2 * n)).filter Nat.Prime).card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2n_le _)
      _ ≤ (2 * n + 1) * X ^ ((Finset.Icc 2 X).filter Nat.Prime).card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hsub)
  have hreal : (4 : ℝ) ^ n ≤ ((2 * n + 1 : ℕ) : ℝ) *
      (X : ℝ) ^ ((Finset.Icc 2 X).filter Nat.Prime).card := by
    exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_small : Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have hle : Real.log (((2 * n + 1 : ℕ) : ℝ) / 16) ≤ ((2 * n + 1 : ℕ) : ℝ) / 16 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hle
    have hlog16 : Real.log 16 ≤ 4 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
        exact Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      push_cast
      linarith
    have h2n1 : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
    have hn50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_ge : (X : ℝ) / 3 ≤ (n : ℝ) := by
    have : X ≤ 2 * n + 1 := by omega
    have h1 : (X : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hpi_log : (X : ℝ) / 16 ≤
      (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ) * Real.log (X : ℝ) := by
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## Part 2: Splitting of Primes in `CyclotomicField m ℚ` and Primes mod 4 / mod 12 -/

private lemma exists_natCast_of_pow_prime_eq_self {F : Type*} [Field F] {p : ℕ}
    (hp : p.Prime) [CharP F p] {x : F} (hx : x ^ p = x) :
    ∃ a : ℕ, x = (a : F) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let g : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hg_inj : Function.Injective g := g.injective
  let S : Finset F := Finset.univ.image g
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, ZMod.card]
  let P : Polynomial F := Polynomial.X ^ p - Polynomial.X
  have hP_deg : P.natDegree = p := by
    have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ p : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hp.one_lt
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hP_deg
    rw [h0, Polynomial.natDegree_zero] at this
    exact hp.ne_zero this.symm
  have hS_sub : S.val ⊆ P.roots := by
    intro y hy
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [Finset.mem_val, S, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨a, rfl⟩ := hy
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      ZMod.pow_card, sub_self]
  have hS_le : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    exact hS_sub
  have hcard_le : P.roots.card ≤ p := by
    rw [← hP_deg]
    exact Polynomial.card_roots' P
  have hroots_eq : S.val = P.roots := by
    apply Multiset.eq_of_le_of_card_le hS_le
    rw [← Finset.card_def, hS_card]
    exact hcard_le
  have hx_mem : x ∈ P.roots := by
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
  rw [← hroots_eq, Finset.mem_val, Finset.mem_image] at hx_mem
  obtain ⟨a, _, ha⟩ := hx_mem
  refine ⟨a.val, ?_⟩
  calc x = g a := ha.symm
    _ = g (a.val : ZMod p) := by rw [ZMod.natCast_zmod_val]
    _ = (a.val : F) := map_natCast g a.val

private lemma cyclotomic_split_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {p : ℕ}
    (hp : p.Prime) (hpbig : max 7 m < p) :
    BK.SplitP (CyclotomicField m ℚ) p ↔ p % m = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  have hp7 : 7 ≤ p := by omega
  have hmp : m < p := by omega
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) m :=
    IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  have hdvd_iff : m ∣ p - 1 ↔ p % m = 1 := by
    constructor
    · rintro ⟨q, hq⟩
      have hp1 : 1 ≤ p := hp.one_le
      have : p = m * q + 1 := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro hmod
      have : p - 1 = m * (p / m) := by
        have := Nat.div_add_mod p m
        omega
      exact ⟨p / m, this⟩
  rw [← hdvd_iff]
  constructor
  · intro hsplit
    obtain ⟨ht, _⟩ := BK.ofSplit hp hp7 hsplit
    exact (BK.torsionDvd (by omega) hζ).trans ht
  · intro hdvd
    obtain ⟨P, hP, hmem⟩ := BK.existsP (CyclotomicField m ℚ) hp
    have hne : P ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot, Nat.cast_eq_zero] at hmem
      exact hp.ne_zero hmem
    have : P.IsMaximal := hP.isMaximal hne
    let : Field ((𝓞 (CyclotomicField m ℚ)) ⧸ P) := Ideal.Quotient.field P
    have : CharP ((𝓞 (CyclotomicField m ℚ)) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
      exact hmem)
    let f : 𝓞 (CyclotomicField m ℚ) →+* (𝓞 (CyclotomicField m ℚ)) ⧸ P := Ideal.Quotient.mk P
    let J := fun σ : Gal(CyclotomicField m ℚ / ℚ) =>
      (RingHom.ker f).comap (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ)
    apply BK.splitOfInj hp J
    · intro σ τ heq
      let ζ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
      have hint : IsIntegral ℤ ζ := hζ.isIntegral (by omega)
      let t : 𝓞 (CyclotomicField m ℚ) := ⟨ζ, hint⟩
      have ht_pow : t ^ m = 1 := by
        apply RingOfIntegers.coe_injective
        rw [map_pow, map_one]
        exact hζ.pow_eq_one
      have hm_ne : (m : (𝓞 (CyclotomicField m ℚ)) ⧸ P) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff ((𝓞 (CyclotomicField m ℚ)) ⧸ P) p]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hmp
      have hpow_σ : (f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t)) ^ m = 1 := by
        rw [← map_pow, ← map_pow, ht_pow, map_one, map_one]
      have hnz : f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t) ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega)] at hpow_σ
        exact zero_ne_one hpow_σ
      have hfp1 : (f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t)) ^ (p - 1) = 1 := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, pow_mul, hpow_σ, one_pow]
      have hfp : (f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t)) ^ p =
          f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t) := by
        calc _ = (f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t)) ^ (p - 1 + 1) := by
                rw [Nat.sub_add_cancel hp.pos]
          _ = f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t) := by
                rw [pow_succ, hfp1, one_mul]
      obtain ⟨k, hk⟩ := exists_natCast_of_pow_prime_eq_self hp hfp
      have hker : t - (k : 𝓞 (CyclotomicField m ℚ)) ∈ J σ := by
        simp only [J, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_natCast, hk, sub_self]
      rw [heq] at hker
      simp only [J, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hker
      have hfeq : f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t) =
          f (galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) τ t) :=
        hk.trans hker.symm
      have hteq : galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) σ t =
          galRestrict ℤ ℚ (CyclotomicField m ℚ) (𝓞 (CyclotomicField m ℚ)) τ t :=
        BK.uniqueRoot f hm_ne hnz (by rw [← map_pow, ← map_pow, ht_pow, map_one, map_one]) hfeq
      have hζeq : σ ζ = τ ζ := by
        have hg := congrArg (algebraMap (𝓞 (CyclotomicField m ℚ)) (CyclotomicField m ℚ)) hteq
        rw [algebraMap_galRestrict_apply, algebraMap_galRestrict_apply] at hg
        exact hg
      have hgen : Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField m ℚ)) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
      have halg : σ.toAlgHom = τ.toAlgHom := by
        apply AlgHom.ext_of_adjoin_eq_top hgen
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        subst hy
        exact hζeq
      exact AlgEquiv.ext fun y => DFunLike.congr_fun halg y
    · intro σ
      have := RingHom.ker_isPrime f
      refine ⟨Ideal.comap_isPrime _ _, ?_⟩
      dsimp only [J]
      rw [Ideal.mem_comap, RingHom.mem_ker, map_natCast, map_natCast, CharP.cast_eq_zero _ p]

private lemma beal55_mod_count (hB : Beal55SplitHyp) (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 100 ≤ X →
      |((((Finset.Icc 2 X).filter Nat.Prime).filter (fun p => p % m = 1)).card : ℝ) -
          (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ) / (Nat.totient m : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hmain⟩ := hB
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  have hrank : Module.finrank ℚ (CyclotomicField m ℚ) = Nat.totient m :=
    IsCyclotomicExtension.finrank (CyclotomicField m ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by omega))
  set B : ℕ := max 7 m
  set D : ℝ := |Real.log (|(NumberField.discr (CyclotomicField m ℚ) : ℝ)|)| / (Nat.totient m : ℝ)
  refine ⟨C₀ * (1 + D) + (B : ℝ) + 1, by positivity, fun X hX => ?_⟩
  have hK := hmain (CyclotomicField m ℚ) X hX
  dsimp only at hK
  rw [hrank] at hK
  set P := (Finset.Icc 2 X).filter Nat.Prime
  set S_split := P.filter (fun p : ℕ =>
    ∃ J : Fin (Nat.totient m) → Ideal (𝓞 (CyclotomicField m ℚ)),
      Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p)
  set S_mod := P.filter (fun p : ℕ => p % m = 1)
  have hsymm_card : |((S_mod.card : ℝ) - (S_split.card : ℝ))| ≤ (B : ℝ) := by
    have hdiff1 : (S_mod \ S_split).card ≤ B := by
      have hsub : S_mod \ S_split ⊆ Finset.Icc 1 B := by
        intro p hp
        simp only [S_mod, S_split, P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
        have hp_prime : p.Prime := hp.1.1.2
        have hleB : p ≤ B := by
          by_contra hgt
          push Not at hgt
          have hsp : BK.SplitP (CyclotomicField m ℚ) p :=
            (cyclotomic_split_iff hm hp_prime hgt).mpr hp.1.2
          have hmem : p ∈ S_split := by
            simp only [S_split, P, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨hp.1.1, ?_⟩
            unfold BK.SplitP at hsp
            rw [hrank] at hsp
            exact hsp
          exact hp.2 ⟨hp.1.1, (Finset.mem_filter.mp hmem).2⟩
        exact Finset.mem_Icc.mpr ⟨hp_prime.one_le, hleB⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdiff2 : (S_split \ S_mod).card ≤ B := by
      have hsub : S_split \ S_mod ⊆ Finset.Icc 1 B := by
        intro p hp
        simp only [S_mod, S_split, P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
        have hp_prime : p.Prime := hp.1.1.2
        have hleB : p ≤ B := by
          by_contra hgt
          push Not at hgt
          have hsp : BK.SplitP (CyclotomicField m ℚ) p := by
            unfold BK.SplitP
            rw [hrank]
            exact hp.1.2
          have hmod : p % m = 1 := (cyclotomic_split_iff hm hp_prime hgt).mp hsp
          exact hp.2 ⟨hp.1.1, hmod⟩
        exact Finset.mem_Icc.mpr ⟨hp_prime.one_le, hleB⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have h1 : (S_mod.card : ℝ) - (S_split.card : ℝ) ≤ (B : ℝ) := by
      have hnat : S_mod.card ≤ S_split.card + (S_mod \ S_split).card := by
        have hadd := Finset.card_sdiff_add_card_inter S_mod S_split
        have hinter : (S_mod ∩ S_split).card ≤ S_split.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have : S_mod.card ≤ S_split.card + B := hnat.trans (Nat.add_le_add_left hdiff1 _)
      have hR : (S_mod.card : ℝ) ≤ (S_split.card : ℝ) + (B : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (S_split.card : ℝ) - (S_mod.card : ℝ) ≤ (B : ℝ) := by
      have hnat : S_split.card ≤ S_mod.card + (S_split \ S_mod).card := by
        have hadd := Finset.card_sdiff_add_card_inter S_split S_mod
        have hinter : (S_split ∩ S_mod).card ≤ S_mod.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have : S_split.card ≤ S_mod.card + B := hnat.trans (Nat.add_le_add_left hdiff2 _)
      have hR : (S_split.card : ℝ) ≤ (S_mod.card : ℝ) + (B : ℝ) := by exact_mod_cast this
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by
      have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith [Real.exp_one_lt_d9])
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hK' : |(S_split.card : ℝ) - (P.card : ℝ) / (Nat.totient m : ℝ)| ≤
      C₀ * Real.sqrt (X : ℝ) *
        (Real.log (X : ℝ) +
          Real.log (|(NumberField.discr (CyclotomicField m ℚ) : ℝ)|) / (Nat.totient m : ℝ)) := by
    convert hK using 2
    congr 1
    · congr 1
      congr 1
      ext p; simp [S_split, P]
    · congr 2
      congr 1
      ext p; simp [P]
  have htri : |(S_mod.card : ℝ) - (P.card : ℝ) / (Nat.totient m : ℝ)| ≤
      |(S_mod.card : ℝ) - (S_split.card : ℝ)| +
      |(S_split.card : ℝ) - (P.card : ℝ) / (Nat.totient m : ℝ)| := by
    calc _ = |((S_mod.card : ℝ) - (S_split.card : ℝ)) +
              ((S_split.card : ℝ) - (P.card : ℝ) / (Nat.totient m : ℝ))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hD_le : Real.log (|(NumberField.discr (CyclotomicField m ℚ) : ℝ)|) / (Nat.totient m : ℝ) ≤
      D * Real.log (X : ℝ) := by
    have h1 : Real.log (|(NumberField.discr (CyclotomicField m ℚ) : ℝ)|) / (Nat.totient m : ℝ) ≤ D := by
      dsimp [D]
      exact div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    have hDnn : 0 ≤ D := by dsimp [D]; positivity
    nlinarith
  have hC0_le : C₀ * Real.sqrt (X : ℝ) *
      (Real.log (X : ℝ) +
        Real.log (|(NumberField.discr (CyclotomicField m ℚ) : ℝ)|) / (Nat.totient m : ℝ)) ≤
      C₀ * (1 + D) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have hsq_pos : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
    have hsum : Real.log (X : ℝ) +
        Real.log (|(NumberField.discr (CyclotomicField m ℚ) : ℝ)|) / (Nat.totient m : ℝ) ≤
        (1 + D) * Real.log (X : ℝ) := by linarith
    calc C₀ * Real.sqrt (X : ℝ) *
          (Real.log (X : ℝ) +
            Real.log (|(NumberField.discr (CyclotomicField m ℚ) : ℝ)|) / (Nat.totient m : ℝ))
        ≤ C₀ * Real.sqrt (X : ℝ) * ((1 + D) * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₀.le hsq_pos)
      _ = C₀ * (1 + D) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
  have hB_le : (B : ℝ) ≤ (B : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by nlinarith
    have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h1_le : (0 : ℝ) ≤ 1 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have hsq_pos : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
    have hlog_pos : 0 ≤ Real.log (X : ℝ) := by linarith
    positivity
  calc |(S_mod.card : ℝ) - (P.card : ℝ) / (Nat.totient m : ℝ)|
      ≤ (B : ℝ) + C₀ * (1 + D) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by linarith
    _ ≤ (B : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) +
        C₀ * (1 + D) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) +
        1 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by linarith
    _ = (C₀ * (1 + D) + (B : ℝ) + 1) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

private lemma quad_dom_aux {C q L : ℝ} (hC : 0 < C) (hq : 5000 * (C + 1) ≤ q)
    (hL0 : 0 < L) (hL : L ≤ 4 * q) :
    (q ^ 4 + 2 * C * q ^ 4 * L) * (64 * L) < (q ^ 4) ^ 2 := by
  have hq1 : 1 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq4_pos : 0 < q ^ 4 := by positivity
  have hLsq : L ^ 2 ≤ 16 * q ^ 2 := by nlinarith
  have h1 : 64 * L ≤ 256 * q := by linarith
  have h2 : 128 * C * L ^ 2 ≤ 2048 * C * q ^ 2 := by nlinarith
  have hq_le_q2 : q ≤ q ^ 2 := by nlinarith
  have hcoeff : 256 + 2048 * C < q ^ 2 := by nlinarith
  have hsum_lt : 64 * L + 128 * C * L ^ 2 < q ^ 4 := by nlinarith
  calc (q ^ 4 + 2 * C * q ^ 4 * L) * (64 * L)
      = q ^ 4 * (64 * L + 128 * C * L ^ 2) := by ring
    _ < q ^ 4 * q ^ 4 := mul_lt_mul_of_pos_left hsum_lt hq4_pos
    _ = (q ^ 4) ^ 2 := by ring

private lemma quad_dom_aux12 {C q L : ℝ} (hC : 0 < C) (hq2 : 5000 * (C + 1) ≤ q ^ 2)
    (hL0 : 0 < L) (hL : L ≤ 4 * q) :
    (q ^ 4 + C * q ^ 4 * (2 * L)) * (128 * L) ≤ (q ^ 4) ^ 2 := by
  have hq_pos : 0 < q := by nlinarith
  have hq1 : 1 ≤ q := by nlinarith
  have hq4_pos : 0 < q ^ 4 := by positivity
  have hLsq : L ^ 2 ≤ 16 * q ^ 2 := by nlinarith
  have hq_le_q2 : q ≤ q ^ 2 := by nlinarith
  have h1 : 128 * L + 256 * C * L ^ 2 ≤ 512 * q + 4096 * C * q ^ 2 := by nlinarith
  have h2 : 512 * q + 4096 * C * q ^ 2 ≤ (512 + 4096 * C) * q ^ 2 := by nlinarith
  have h3 : 512 + 4096 * C ≤ q ^ 2 := by linarith
  have h4 : (512 + 4096 * C) * q ^ 2 ≤ q ^ 4 := by nlinarith
  calc (q ^ 4 + C * q ^ 4 * (2 * L)) * (128 * L)
      = q ^ 4 * (128 * L + 256 * C * L ^ 2) := by ring
    _ ≤ q ^ 4 * q ^ 4 := mul_le_mul_of_nonneg_left (by linarith) hq4_pos.le
    _ = (q ^ 4) ^ 2 := by ring

theorem primeMod4_of_beal55 (hB : Beal55SplitHyp) : PrimeMod4Hyp := by
  classical
  obtain ⟨C₄, hC₄, h4⟩ := beal55_mod_count hB 4 (by norm_num)
  have htot4 : (Nat.totient 4 : ℝ) = 2 := by
    have : Nat.totient 4 = 2 := by decide
    exact_mod_cast this
  set X₀ := max 100 (Nat.ceil ((5000 * (C₄ + 1)) ^ 4))
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX100 : 100 ≤ X := (le_max_left _ _).trans hX
  have hX2_100 : 100 ≤ X ^ 2 := by nlinarith
  have h4X2 := h4 (X ^ 2) hX2_100
  rw [htot4] at h4X2
  have hcheb := chebyshev_prime_count_lower hX2_100
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX2 : Real.log ((X ^ 2 : ℕ) : ℝ) = 2 * Real.log (X : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; ring
  have hsqrtX2 : Real.sqrt ((X ^ 2 : ℕ) : ℝ) = (X : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq hX_pos.le]
  have hcnt_X2 : (((Finset.Icc 2 (X ^ 2)).filter Nat.Prime).filter (fun p => p % 4 = 1)).card >
      (((Finset.Icc 2 (X - 1)).filter Nat.Prime).filter (fun p => p % 4 = 1)).card := by
    have hlow : (X : ℝ) ^ 2 / (64 * Real.log (X : ℝ)) - 2 * C₄ * (X : ℝ) * Real.log (X : ℝ) ≤
        ((((Finset.Icc 2 (X ^ 2)).filter Nat.Prime).filter (fun p => p % 4 = 1)).card : ℝ) := by
      have h1 := (abs_le.mp h4X2).1
      rw [hsqrtX2, hlogX2] at h1
      rw [hlogX2, Nat.cast_pow] at hcheb
      have : (X : ℝ) ^ 2 / (64 * Real.log (X : ℝ)) =
          ((X : ℝ) ^ 2 / (16 * (2 * Real.log (X : ℝ)))) / 2 := by ring
      linarith
    have hup : ((((Finset.Icc 2 (X - 1)).filter Nat.Prime).filter (fun p => p % 4 = 1)).card : ℝ) ≤
        (X : ℝ) := by
      have h1 : (((Finset.Icc 2 (X - 1)).filter Nat.Prime).filter (fun p => p % 4 = 1)).card ≤
          (Finset.Icc 2 (X - 1)).card :=
        (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
      have h2 : (Finset.Icc 2 (X - 1)).card ≤ X := by simp; omega
      exact_mod_cast h1.trans h2
    have hstrict : (X : ℝ) <
        (X : ℝ) ^ 2 / (64 * Real.log (X : ℝ)) - 2 * C₄ * (X : ℝ) * Real.log (X : ℝ) := by
      set q := (X : ℝ) ^ ((1 : ℝ) / 4)
      have hq_pos : 0 < q := Real.rpow_pos_of_pos hX_pos _
      have hq_pow : q ^ 4 = (X : ℝ) := by
        dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have hq_big : 5000 * (C₄ + 1) ≤ q := by
        have hXbig : (5000 * (C₄ + 1)) ^ 4 ≤ (X : ℝ) := by
          have : Nat.ceil ((5000 * (C₄ + 1)) ^ 4) ≤ X := (le_max_right _ _).trans hX
          exact (Nat.le_ceil _).trans (by exact_mod_cast this)
        have h4le : (5000 * (C₄ + 1)) ^ 4 ≤ q ^ 4 := by rwa [hq_pow]
        by_contra hlt
        push Not at hlt
        have := pow_lt_pow_left₀ hlt hq_pos.le (by norm_num : 4 ≠ 0)
        linarith
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
      have hdom := quad_dom_aux hC₄ hq_big hlogX_pos (log_le_four_rpow_quarter hX_ge1)
      rwa [hq_pow] at hdom
    have hltR : ((((Finset.Icc 2 (X - 1)).filter Nat.Prime).filter (fun p => p % 4 = 1)).card : ℝ) <
        ((((Finset.Icc 2 (X ^ 2)).filter Nat.Prime).filter (fun p => p % 4 = 1)).card : ℝ) :=
      lt_of_le_of_lt hup (lt_of_lt_of_le hstrict hlow)
    exact_mod_cast hltR
  obtain ⟨P, hP_in, hP_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcnt_X2
  simp only [Finset.mem_filter, Finset.mem_Icc] at hP_in hP_not
  refine ⟨P, hP_in.1.2, hP_in.2, ?_, hP_in.1.1.2⟩
  by_contra hlt
  exact hP_not ⟨⟨⟨hP_in.1.1.1, by omega⟩, hP_in.1.2⟩, hP_in.2⟩

theorem primesMod12_of_beal55 (hB : Beal55SplitHyp) : PrimesMod12Hyp := by
  classical
  obtain ⟨C₄, hC₄, h4⟩ := beal55_mod_count hB 4 (by norm_num)
  obtain ⟨C₃, hC₃, h3⟩ := beal55_mod_count hB 3 (by norm_num)
  obtain ⟨C₁₂, hC₁₂, h12⟩ := beal55_mod_count hB 12 (by norm_num)
  have htot4 : (Nat.totient 4 : ℝ) = 2 := by
    have : Nat.totient 4 = 2 := by decide
    exact_mod_cast this
  have htot3 : (Nat.totient 3 : ℝ) = 2 := by
    have : Nat.totient 3 = 2 := by decide
    exact_mod_cast this
  have htot12 : (Nat.totient 12 : ℝ) = 4 := by
    have : Nat.totient 12 = 4 := by decide
    exact_mod_cast this
  set Csum := C₄ + C₃ + C₁₂ + 20
  have hCsum_pos : 0 < Csum := by dsimp [Csum]; positivity
  set K₀ := max 10 (Nat.ceil ((5000 * (Csum + 1)) ^ 2))
  refine ⟨K₀, le_max_left _ _, fun K hK => ?_⟩
  have hK10 : 10 ≤ K := (le_max_left _ _).trans hK
  set X := K ^ 2
  have hX100 : 100 ≤ X := by dsimp [X]; nlinarith
  set P := (Finset.Icc 2 X).filter Nat.Prime
  set Pbig := P.filter (fun p => 13 ≤ p)
  have hie : (Pbig.filter (fun p => p % 12 = 11)).card +
      (Pbig.filter (fun p => p % 4 = 1)).card +
      (Pbig.filter (fun p => p % 3 = 1)).card =
      Pbig.card + (Pbig.filter (fun p => p % 12 = 1)).card := by
    have hcast : ∀ S : Finset ℕ, S ⊆ Pbig →
        (S.card : ℤ) = ∑ p ∈ Pbig, if p ∈ S then (1 : ℤ) else 0 := by
      intro S hS
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hZ : ((Pbig.filter (fun p => p % 12 = 11)).card : ℤ) +
        ((Pbig.filter (fun p => p % 4 = 1)).card : ℤ) +
        ((Pbig.filter (fun p => p % 3 = 1)).card : ℤ) =
        (Pbig.card : ℤ) + ((Pbig.filter (fun p => p % 12 = 1)).card : ℤ) := by
      rw [hcast _ (Finset.filter_subset _ _), hcast _ (Finset.filter_subset _ _),
          hcast _ (Finset.filter_subset _ _), hcast _ (Finset.filter_subset _ _)]
      have hall : (Pbig.card : ℤ) = ∑ _p ∈ Pbig, (1 : ℤ) := by simp
      rw [hall, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_mem : p ∈ Pbig := hp
      simp only [Pbig, P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_prime : p.Prime := hp.1.2
      have hp13 : 13 ≤ p := hp.2
      have hndvd2 : ¬ 2 ∣ p := by
        intro hd
        rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp hd with rfl
        omega
      have hndvd3 : ¬ 3 ∣ p := by
        intro hd
        rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp hd with rfl
        omega
      have hp2 : p % 2 = 1 := by omega
      have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
      have hp12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
      simp only [Finset.mem_filter, hp_mem, true_and]
      rcases hp12 with h | h | h | h
      · have h4m : p % 4 = 1 := by omega
        have h3m : p % 3 = 1 := by omega
        simp [h, h4m, h3m]
      · have h4m : p % 4 = 1 := by omega
        have h3m : p % 3 = 2 := by omega
        simp [h, h4m, h3m]
      · have h4m : p % 4 = 3 := by omega
        have h3m : p % 3 = 1 := by omega
        simp [h, h4m, h3m]
      · have h4m : p % 4 = 3 := by omega
        have h3m : p % 3 = 2 := by omega
        simp [h, h4m, h3m]
    exact_mod_cast hZ
  have hsmall : P.card ≤ Pbig.card + 13 := by
    have hsub : P \ Pbig ⊆ Finset.Icc 1 12 := by
      intro p hp
      simp only [Pbig, P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
      have h13 : ¬ 13 ≤ p := fun h => hp.2 ⟨hp.1, h⟩
      exact Finset.mem_Icc.mpr ⟨hp.1.2.one_le, by omega⟩
    have hle : (P \ Pbig).card ≤ 12 := (Finset.card_le_card hsub).trans (by simp)
    have hadd : Pbig.card + (P \ Pbig).card = P.card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hge_big : (Pbig.filter (fun p => p % 12 = 11)).card ≤
      (P.filter (fun p => p % 12 = 11)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hle4 : (Pbig.filter (fun p => p % 4 = 1)).card ≤ (P.filter (fun p => p % 4 = 1)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hle3 : (Pbig.filter (fun p => p % 3 = 1)).card ≤ (P.filter (fun p => p % 3 = 1)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have h12_diff : (P.filter (fun p => p % 12 = 1)).card ≤
      (Pbig.filter (fun p => p % 12 = 1)).card + 13 := by
    have hsub_pb : Pbig.filter (fun p => p % 12 = 1) ⊆ P.filter (fun p => p % 12 = 1) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hsub : P.filter (fun p => p % 12 = 1) \ Pbig.filter (fun p => p % 12 = 1) ⊆
        Finset.Icc 1 12 := by
      intro p hp
      simp only [Pbig, P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
      have h13 : ¬ 13 ≤ p := fun h => hp.2 ⟨⟨hp.1.1, h⟩, hp.1.2⟩
      exact Finset.mem_Icc.mpr ⟨hp.1.1.2.one_le, by omega⟩
    have hle : (P.filter (fun p => p % 12 = 1) \ Pbig.filter (fun p => p % 12 = 1)).card ≤ 12 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hadd := Finset.card_sdiff_add_card_eq_card hsub_pb
    omega
  have h4X := h4 X hX100; rw [htot4] at h4X
  have h3X := h3 X hX100; rw [htot3] at h3X
  have h12X := h12 X hX100; rw [htot12] at h12X
  have hcheb := chebyshev_prime_count_lower hX100
  have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by
      have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
      linarith [Real.exp_one_lt_d9])
  have hcomb : (P.card : ℝ) / 4 - Csum * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤
      ((P.filter (fun p => p % 12 = 11)).card : ℝ) := by
    have hieR : ((Pbig.filter (fun p => p % 12 = 11)).card : ℝ) +
        ((Pbig.filter (fun p => p % 4 = 1)).card : ℝ) +
        ((Pbig.filter (fun p => p % 3 = 1)).card : ℝ) =
        (Pbig.card : ℝ) + ((Pbig.filter (fun p => p % 12 = 1)).card : ℝ) := by exact_mod_cast hie
    have hPbig : (P.card : ℝ) - 13 ≤ (Pbig.card : ℝ) := by
      have hR : (P.card : ℝ) ≤ (Pbig.card : ℝ) + 13 := by exact_mod_cast hsmall
      linarith
    have h12R : ((P.filter (fun p => p % 12 = 1)).card : ℝ) - 13 ≤
        ((Pbig.filter (fun p => p % 12 = 1)).card : ℝ) := by
      have hR : ((P.filter (fun p => p % 12 = 1)).card : ℝ) ≤
          ((Pbig.filter (fun p => p % 12 = 1)).card : ℝ) + 13 := by exact_mod_cast h12_diff
      linarith
    have hgeR : ((Pbig.filter (fun p => p % 12 = 11)).card : ℝ) ≤
        ((P.filter (fun p => p % 12 = 11)).card : ℝ) := by exact_mod_cast hge_big
    have hle4R : ((Pbig.filter (fun p => p % 4 = 1)).card : ℝ) ≤
        ((P.filter (fun p => p % 4 = 1)).card : ℝ) := by exact_mod_cast hle4
    have hle3R : ((Pbig.filter (fun p => p % 3 = 1)).card : ℝ) ≤
        ((P.filter (fun p => p % 3 = 1)).card : ℝ) := by exact_mod_cast hle3
    have hb4 := (abs_le.mp h4X).2
    have hb3 := (abs_le.mp h3X).2
    have hb12 := (abs_le.mp h12X).1
    have h26 : (26 : ℝ) ≤ 20 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      have hsq10 : (10 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
        linarith
      nlinarith
    dsimp [Csum]
    linarith
  have hK_le : (K : ℝ) ≤ ((P.filter (fun p => p % 12 = 11)).card : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have hX_eq : (X : ℝ) = (K : ℝ) ^ 2 := by simp [X]
    have hsqrtX : Real.sqrt (X : ℝ) = (K : ℝ) := by
      rw [hX_eq, Real.sqrt_sq hK_pos.le]
    have hlogX : Real.log (X : ℝ) = 2 * Real.log (K : ℝ) := by
      rw [hX_eq, Real.log_pow]; ring
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    set q := (K : ℝ) ^ ((1 : ℝ) / 4)
    have hq_pow : q ^ 4 = (K : ℝ) := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
      norm_num
    have hK_big : (5000 * (Csum + 1)) ^ 2 ≤ (K : ℝ) := by
      have : Nat.ceil ((5000 * (Csum + 1)) ^ 2) ≤ K := (le_max_right _ _).trans hK
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hq2_big : 5000 * (Csum + 1) ≤ q ^ 2 := by
      have hsq : (5000 * (Csum + 1)) ^ 2 ≤ (q ^ 2) ^ 2 := by
        calc _ ≤ (K : ℝ) := hK_big
          _ = q ^ 4 := hq_pow.symm
          _ = (q ^ 2) ^ 2 := by ring
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
      linarith
    have hcheb' : (K : ℝ) ^ 2 / (128 * Real.log (K : ℝ)) ≤ (P.card : ℝ) / 4 := by
      rw [hlogX, hX_eq] at hcheb
      have : (K : ℝ) ^ 2 / (128 * Real.log (K : ℝ)) =
          ((K : ℝ) ^ 2 / (16 * (2 * Real.log (K : ℝ)))) / 4 := by ring
      linarith
    have hneed : (K : ℝ) + Csum * (K : ℝ) * (2 * Real.log (K : ℝ)) ≤
        (K : ℝ) ^ 2 / (128 * Real.log (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hdom := quad_dom_aux12 hCsum_pos hq2_big hlogK_pos (log_le_four_rpow_quarter hK_ge1)
      rwa [hq_pow] at hdom
    rw [hsqrtX, hlogX] at hcomb
    linarith
  have hK_le_nat : K ≤ (P.filter (fun p => p % 12 = 11)).card := by exact_mod_cast hK_le
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hK_le_nat
  refine ⟨S, hS_card, fun ℓ hℓ => ?_⟩
  have hmem := hS_sub hℓ
  simp only [P, Finset.mem_filter, Finset.mem_Icc] at hmem
  exact ⟨hmem.1.2, hmem.2, hmem.1.1.2⟩

/-! ## Part 3: Discrete Lemma 1.1 (`lem_diff_discrete`) -/

private lemma card_same_bin_ge {α : Type*} [Fintype α] (h : ℕ) (hh : 1 ≤ h)
    (b : α → Fin h) :
    ((Fintype.card α : ℝ) ^ 2) / (h : ℝ) ≤
      ((Finset.univ.filter fun p : α × α => b p.1 = b p.2).card : ℝ) := by
  classical
  have hsum_fiber :
      ((Finset.univ.filter fun p : α × α => b p.1 = b p.2).card : ℝ) =
      ∑ j : Fin h, (((Finset.univ.filter fun x : α => b x = j).card : ℝ)) ^ 2 := by
    have hnat : (Finset.univ.filter fun p : α × α => b p.1 = b p.2).card =
        ∑ j : Fin h, ((Finset.univ.filter fun x : α => b x = j).card) ^ 2 := by
      have hpart : (Finset.univ.filter fun p : α × α => b p.1 = b p.2) =
          Finset.univ.biUnion (fun j : Fin h =>
            (Finset.univ.filter fun x : α => b x = j) ×ˢ
            (Finset.univ.filter fun x : α => b x = j)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product]
        constructor
        · intro hxy; exact ⟨b x, rfl, hxy.symm⟩
        · rintro ⟨j, hjx, hjy⟩; exact hjx.trans hjy.symm
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_product, sq]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
    exact_mod_cast hnat
  have hsum_card : ∑ j : Fin h, ((Finset.univ.filter fun x : α => b x = j).card : ℝ) =
      (Fintype.card α : ℝ) := by
    have hnat : ∑ j : Fin h, (Finset.univ.filter fun x : α => b x = j).card =
        Fintype.card α := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := b) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    exact_mod_cast hnat
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin h)))
    (f := fun j : Fin h => ((Finset.univ.filter fun x : α => b x = j).card : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [hsum_card, ← hsum_fiber] at hcs
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  rwa [div_le_iff₀ hhpos, mul_comm]

private lemma diff_self_prob_ge {α : Type*} [Fintype α]
    (Y : α → ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    ((Fintype.card α : ℝ) ^ 2) / ((Nat.ceil (1 / δ) : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun p : α × α => distInt (Y p.1 - Y p.2) ≤ δ).card : ℝ) := by
  classical
  set h := Nat.ceil (1 / δ)
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (1 / δ : ℝ) ≤ (h : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at this
    have : 0 < 1 / δ := by positivity
    linarith)
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_le : 1 / (h : ℝ) ≤ δ := by
    rw [div_le_iff₀ hhpos]
    have : 1 / δ ≤ (h : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ hδ0, mul_comm] at this
  let bin : α → Fin h := fun x =>
    ⟨min (h - 1) (Nat.floor ((h : ℝ) * Int.fract (Y x))), by omega⟩
  have hbin_imp : ∀ x y : α, bin x = bin y → distInt (Y x - Y y) ≤ δ := by
    intro x y hxy
    have hfx0 : 0 ≤ Int.fract (Y x) := Int.fract_nonneg _
    have hfx1 : Int.fract (Y x) < 1 := Int.fract_lt_one _
    have hfy0 : 0 ≤ Int.fract (Y y) := Int.fract_nonneg _
    have hfy1 : Int.fract (Y y) < 1 := Int.fract_lt_one _
    have hflx_lt : Nat.floor ((h : ℝ) * Int.fract (Y x)) < h := by
      rw [Nat.floor_lt (by positivity)]
      nlinarith
    have hfly_lt : Nat.floor ((h : ℝ) * Int.fract (Y y)) < h := by
      rw [Nat.floor_lt (by positivity)]
      nlinarith
    have hval := congrArg Fin.val hxy
    dsimp only [bin] at hval
    rw [min_eq_right (by omega), min_eq_right (by omega)] at hval
    set k := Nat.floor ((h : ℝ) * Int.fract (Y x))
    have hxk1 : (k : ℝ) ≤ (h : ℝ) * Int.fract (Y x) := Nat.floor_le (by positivity)
    have hxk2 : (h : ℝ) * Int.fract (Y x) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hyk1 : (k : ℝ) ≤ (h : ℝ) * Int.fract (Y y) := by
      rw [hval]; exact Nat.floor_le (by positivity)
    have hyk2 : (h : ℝ) * Int.fract (Y y) < (k : ℝ) + 1 := by
      rw [hval]; exact Nat.lt_floor_add_one _
    have habs : |Int.fract (Y x) - Int.fract (Y y)| ≤ 1 / (h : ℝ) := by
      rw [abs_le]
      constructor
      · rw [← neg_div, div_le_iff₀ hhpos]; linarith
      · rw [le_div_iff₀ hhpos]; linarith
    have hdiff_eq : Y x - Y y = (Int.fract (Y x) - Int.fract (Y y)) +
        ((⌊Y x⌋ - ⌊Y y⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Int.fract]
      push_cast
      ring
    rw [hdiff_eq, distInt_add_int]
    exact (distInt_le_abs _).trans (habs.trans hinv_le)
  have hsub : (Finset.univ.filter fun p : α × α => bin p.1 = bin p.2) ⊆
      (Finset.univ.filter fun p : α × α => distInt (Y p.1 - Y p.2) ≤ δ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hbin_imp p.1 p.2 hp
  exact (card_same_bin_ge h hh1 bin).trans (by exact_mod_cast Finset.card_le_card hsub)

private lemma grid_arc_count_ge {Q : ℕ} (hQ : 1 ≤ Q) (φ θ₁ θ₂ : ℝ)
    (hθ1 : 0 ≤ θ₁) (hθ2 : θ₂ ≤ Real.pi) (hθ : θ₁ < θ₂) :
    letI := Classical.propDecidable
    (Q : ℝ) * (θ₂ - θ₁) / (2 * Real.pi) - 1 ≤
      ((Finset.univ.filter fun k : Fin Q =>
        ∃ m : ℤ, θ₁ < 2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ∧
          2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ≤ θ₂).card : ℝ) := by
  classical
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set a : ℝ := (θ₁ - φ) * (Q : ℝ) / (2 * Real.pi)
  set b : ℝ := (θ₂ - φ) * (Q : ℝ) / (2 * Real.pi)
  have hba : b - a = (Q : ℝ) * (θ₂ - θ₁) / (2 * Real.pi) := by
    dsimp [a, b]; ring
  have hba_pos : 0 < b - a := by
    rw [hba]; exact div_pos (mul_pos hQpos (sub_pos.mpr hθ)) h2pi
  have hba_lt_Q : b - a ≤ (Q : ℝ) / 2 := by
    rw [hba]
    have : θ₂ - θ₁ ≤ Real.pi := by linarith
    rw [div_le_div_iff₀ h2pi (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  let S : Finset ℤ := Finset.Ioc ⌊a⌋ ⌊b⌋
  have hS_card : (Q : ℝ) * (θ₂ - θ₁) / (2 * Real.pi) - 1 ≤ (S.card : ℝ) := by
    have hfl_le : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono (by linarith)
    have hcardZ : (S.card : ℤ) = ⌊b⌋ - ⌊a⌋ := by
      simp [S, Int.card_Ioc, max_eq_left (sub_nonneg.mpr hfl_le)]
    have hcardR : (S.card : ℝ) = (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by exact_mod_cast hcardZ
    have ha1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    have hb1 : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
    linarith
  let T : Finset (Fin Q) := Finset.univ.filter fun k : Fin Q =>
    ∃ m : ℤ, θ₁ < 2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ∧
      2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ≤ θ₂
  let f : ℤ → Fin Q := fun n =>
    ⟨(n % (Q : ℤ)).toNat, by
      have hmod0 : 0 ≤ n % (Q : ℤ) := Int.emod_nonneg n (by exact_mod_cast (by omega : Q ≠ 0))
      have hmodQ : n % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast (by omega : 0 < Q))
      omega⟩
  have hf_val : ∀ n : ℤ,
      2 * Real.pi * ((f n).val : ℝ) / (Q : ℝ) + φ -
          2 * Real.pi * ((-(n / (Q : ℤ)) : ℤ) : ℝ) =
        2 * Real.pi * (n : ℝ) / (Q : ℝ) + φ := by
    intro n
    have hmod0 : 0 ≤ n % (Q : ℤ) := Int.emod_nonneg n (by exact_mod_cast (by omega : Q ≠ 0))
    have hZ : (((f n).val : ℤ)) + (Q : ℤ) * (n / (Q : ℤ)) = n := by
      dsimp only [f]
      rw [Int.toNat_of_nonneg hmod0, add_comm]
      exact Int.mul_ediv_add_emod n (Q : ℤ)
    have hdiv : ((f n).val : ℝ) + (Q : ℝ) * ((n / (Q : ℤ) : ℤ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hZ
    push_cast
    have : ((f n).val : ℝ) = (n : ℝ) - (Q : ℝ) * ((n / (Q : ℤ) : ℤ) : ℝ) := by linarith
    rw [this]
    field_simp [hQpos.ne']
    ring
  have hf_mem : ∀ n ∈ S, f n ∈ T := by
    intro n hn
    simp only [S, Finset.mem_Ioc] at hn
    have hn_gt : a < (n : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one a) (by
      have h1 : ⌊a⌋ + 1 ≤ n := by omega
      have h2 : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr h1
      simpa using h2)
    have hn_le : (n : ℝ) ≤ b := (by exact_mod_cast hn.2 : (n : ℝ) ≤ (⌊b⌋ : ℝ)).trans (Int.floor_le b)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨-(n / (Q : ℤ)), ?_, ?_⟩
    · rw [hf_val n]
      have : (θ₁ - φ) < 2 * Real.pi * (n : ℝ) / (Q : ℝ) := by
        dsimp [a] at hn_gt
        rw [div_lt_iff₀ h2pi] at hn_gt
        rw [lt_div_iff₀ hQpos]
        linarith
      linarith
    · rw [hf_val n]
      have : 2 * Real.pi * (n : ℝ) / (Q : ℝ) ≤ (θ₂ - φ) := by
        dsimp [b] at hn_le
        rw [le_div_iff₀ h2pi] at hn_le
        rw [div_le_iff₀ hQpos]
        linarith
      linarith
  have hf_inj : Set.InjOn f S := by
    intro n₁ hn₁ n₂ hn₂ hfeq
    simp only [Finset.mem_coe, S, Finset.mem_Ioc] at hn₁ hn₂
    have hmod_eq : n₁ % (Q : ℤ) = n₂ % (Q : ℤ) := by
      have hv := congrArg Fin.val hfeq
      dsimp only [f] at hv
      have h1 : 0 ≤ n₁ % (Q : ℤ) := Int.emod_nonneg n₁ (by exact_mod_cast (by omega : Q ≠ 0))
      have h2 : 0 ≤ n₂ % (Q : ℤ) := Int.emod_nonneg n₂ (by exact_mod_cast (by omega : Q ≠ 0))
      omega
    have hdiff_dvd : (Q : ℤ) ∣ (n₁ - n₂) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    have hspan : |(n₁ : ℝ) - (n₂ : ℝ)| < (Q : ℝ) := by
      have h1a : a < (n₁ : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one a) (by
        have h1 : ⌊a⌋ + 1 ≤ n₁ := by omega
        have h2 : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ (n₁ : ℝ) := Int.cast_le.mpr h1
        simpa using h2)
      have h1b : (n₁ : ℝ) ≤ b := (by exact_mod_cast hn₁.2 : (n₁ : ℝ) ≤ (⌊b⌋ : ℝ)).trans (Int.floor_le b)
      have h2a : a < (n₂ : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one a) (by
        have h1 : ⌊a⌋ + 1 ≤ n₂ := by omega
        have h2 : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ (n₂ : ℝ) := Int.cast_le.mpr h1
        simpa using h2)
      have h2b : (n₂ : ℝ) ≤ b := (by exact_mod_cast hn₂.2 : (n₂ : ℝ) ≤ (⌊b⌋ : ℝ)).trans (Int.floor_le b)
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨q, hq⟩ := hdiff_dvd
    by_cases hq0 : q = 0
    · subst hq0; omega
    · have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
      have habs : (Q : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
        have hZ : (Q : ℤ) ≤ |n₁ - n₂| := by
          rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (Q : ℤ))]
          nlinarith
        have hR : ((Q : ℤ) : ℝ) ≤ (|n₁ - n₂| : ℤ) := by exact_mod_cast hZ
        simpa [Int.cast_abs] using hR
      linarith
  have hcard_le : S.card ≤ T.card := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  exact hS_card.trans (by exact_mod_cast hcard_le)

/-- Discrete Lemma 1.1: for i.i.d. uniform `X` on finite `Ω` and `k` uniform on `Fin Q`
with `Q ≥ 128 * (r + 1) / δ`, the probability that `distInt (X ω₁ - X ω₂ + r * cos(2πk/Q + φ)) ≤ δ`
is at least `δ / 32`. -/
theorem lem_diff_discrete {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) {r δ : ℝ} (hr : 0 ≤ r) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (φ : ℝ) {Q : ℕ} (hQ : 128 * (r + 1) / δ ≤ (Q : ℝ)) :
    (δ / 32) * ((Fintype.card Ω : ℝ) ^ 2 * (Q : ℝ)) ≤
      ((Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
        distInt (X p.1.1 - X p.1.2 +
          r * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + φ)) ≤ δ).card : ℝ) := by
  classical
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) < (Q : ℝ) := by
      have : 1 < 128 * (r + 1) / δ := by
        rw [one_lt_div hδ0]; linarith
      linarith
    exact_mod_cast this.le
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) ^ 2 := by positivity
  by_cases hr_small : r ≤ δ / 2
  · have hself := diff_self_prob_ge X (by linarith : 0 < δ / 2)
    set h := Nat.ceil (1 / (δ / 2))
    have hh_le : (h : ℝ) ≤ 3 / δ := by
      have h1 : (h : ℝ) < 1 / (δ / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 / (δ / 2) = 2 / δ := by ring
      have h3 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have h4 : 2 / δ + 1 / δ = 3 / δ := by ring
      linarith
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
    have hsub : ((Finset.univ.filter fun p : Ω × Ω => distInt (X p.1 - X p.2) ≤ δ / 2) ×ˢ
        (Finset.univ : Finset (Fin Q))) ⊆
        (Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
          distInt (X p.1.1 - X p.1.2 +
            r * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + φ)) ≤ δ) := by
      rintro ⟨⟨ω₁, ω₂⟩, k⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hcos : |r * Real.cos (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ)| ≤ δ / 2 := by
        rw [abs_mul, abs_of_nonneg hr]
        nlinarith [Real.abs_cos_le_one (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ)]
      exact (distInt_add_le_of_abs _ _).trans (by linarith)
    have hcard_ge := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard_ge
    have hcard_geR : ((Finset.univ.filter fun p : Ω × Ω =>
          distInt (X p.1 - X p.2) ≤ δ / 2).card : ℝ) * (Q : ℝ) ≤
        ((Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
          distInt (X p.1.1 - X p.1.2 +
            r * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + φ)) ≤ δ).card : ℝ) := by
      exact_mod_cast hcard_ge
    have h1 : (δ / 32) * (Fintype.card Ω : ℝ) ^ 2 ≤ (Fintype.card Ω : ℝ) ^ 2 / (h : ℝ) := by
      rw [le_div_iff₀ hh_pos]
      have : (δ / 32) * (h : ℝ) ≤ 1 := by
        calc (δ / 32) * (h : ℝ) ≤ (δ / 32) * (3 / δ) :=
              mul_le_mul_of_nonneg_left hh_le (by positivity)
          _ = 3 / 32 := by field_simp [hδ0.ne']
          _ ≤ 1 := by norm_num
      nlinarith
    calc (δ / 32) * ((Fintype.card Ω : ℝ) ^ 2 * (Q : ℝ))
        = ((δ / 32) * (Fintype.card Ω : ℝ) ^ 2) * (Q : ℝ) := by ring
      _ ≤ ((Fintype.card Ω : ℝ) ^ 2 / (h : ℝ)) * (Q : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hQpos.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right hself hQpos.le).trans hcard_geR
  · push Not at hr_small
    have hr_pos : 0 < r := lt_trans (by positivity) hr_small
    set M : ℕ := Nat.ceil (4 * r / δ)
    have hM2 : 2 ≤ M := by
      have : (2 : ℝ) < 4 * r / δ := by rw [lt_div_iff₀ hδ0]; linarith
      have : (2 : ℝ) < (M : ℝ) := this.trans_le (Nat.le_ceil _)
      exact_mod_cast this.le
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    set w : ℝ := r / (M : ℝ)
    have hw_pos : 0 < w := div_pos hr_pos hMpos
    have hw_le : w ≤ δ / 4 := by
      dsimp [w]
      rw [div_le_iff₀ hMpos]
      have : 4 * r / δ ≤ (M : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hδ0] at this
      linarith
    have hM_le : (M : ℝ) ≤ 4 * (r + 1) / δ := by
      have h1 : (M : ℝ) < 4 * r / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have h3 : 4 * (r + 1) / δ = 4 * r / δ + 4 / δ := by ring
      linarith
    let Y : Ω × Fin M → ℝ := fun p => X p.1 + (p.2.val : ℝ) * w
    have hself := diff_self_prob_ge Y (by linarith : 0 < δ / 2)
    set h := Nat.ceil (1 / (δ / 2))
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
    have hh_le : (h : ℝ) ≤ 3 / δ := by
      have h1 : (h : ℝ) < 1 / (δ / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 / (δ / 2) = 2 / δ := by ring
      have h3 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have h4 : 2 / δ + 1 / δ = 3 / δ := by ring
      linarith
    let Dset : Finset ℤ := Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1)
    let N (d : ℤ) : ℕ :=
      (Finset.univ.filter fun p : Ω × Ω => distInt (X p.1 - X p.2 + (d : ℝ) * w) ≤ δ / 2).card
    have hgroup :
        (Finset.univ.filter fun p : (Ω × Fin M) × (Ω × Fin M) =>
          distInt (Y p.1 - Y p.2) ≤ δ / 2).card ≤
        M * ∑ d ∈ Dset, N d := by
      have hbi : (Finset.univ.filter fun p : (Ω × Fin M) × (Ω × Fin M) =>
          distInt (Y p.1 - Y p.2) ≤ δ / 2) ⊆
          Dset.biUnion (fun d =>
            (Finset.univ.filter fun p : (Ω × Fin M) × (Ω × Fin M) =>
              ((p.1.2.val : ℤ) - (p.2.2.val : ℤ) = d) ∧
              distInt (X p.1.1 - X p.2.1 + (d : ℝ) * w) ≤ δ / 2)) := by
        rintro ⟨⟨ω₁, a₁⟩, ⟨ω₂, a₂⟩⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Dset, Finset.mem_Icc] at hp ⊢
        refine ⟨(a₁.val : ℤ) - (a₂.val : ℤ), ⟨by omega, by omega⟩, rfl, ?_⟩
        have heq : Y (ω₁, a₁) - Y (ω₂, a₂) =
            X ω₁ - X ω₂ + (((a₁.val : ℤ) - (a₂.val : ℤ) : ℤ) : ℝ) * w := by
          dsimp [Y]; push_cast; ring
        rwa [← heq]
      calc _ ≤ ∑ d ∈ Dset, (Finset.univ.filter fun p : (Ω × Fin M) × (Ω × Fin M) =>
              ((p.1.2.val : ℤ) - (p.2.2.val : ℤ) = d) ∧
              distInt (X p.1.1 - X p.2.1 + (d : ℝ) * w) ≤ δ / 2).card :=
            (Finset.card_le_card hbi).trans Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Dset, M * N d := by
            refine Finset.sum_le_sum fun d _ => ?_
            let g : (Ω × Fin M) × (Ω × Fin M) → Fin M × (Ω × Ω) :=
              fun p => (p.1.2, (p.1.1, p.2.1))
            have hsub_img : (Finset.univ.filter fun p : (Ω × Fin M) × (Ω × Fin M) =>
                ((p.1.2.val : ℤ) - (p.2.2.val : ℤ) = d) ∧
                distInt (X p.1.1 - X p.2.1 + (d : ℝ) * w) ≤ δ / 2).image g ⊆
                (Finset.univ : Finset (Fin M)) ×ˢ
                (Finset.univ.filter fun p : Ω × Ω =>
                  distInt (X p.1 - X p.2 + (d : ℝ) * w) ≤ δ / 2) := by
              intro y hy
              rw [Finset.mem_image] at hy
              obtain ⟨p, hp, rfl⟩ := hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, g] at hp ⊢
              exact hp.2
            have hinj : Set.InjOn g (Finset.univ.filter fun p : (Ω × Fin M) × (Ω × Fin M) =>
                ((p.1.2.val : ℤ) - (p.2.2.val : ℤ) = d) ∧
                distInt (X p.1.1 - X p.2.1 + (d : ℝ) * w) ≤ δ / 2) := by
              rintro ⟨⟨ω₁, a₁⟩, ⟨ω₂, a₂⟩⟩ hp₁ ⟨⟨ω₁', a₁'⟩, ⟨ω₂', a₂'⟩⟩ hp₂ hgeq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
              simp only [g, Prod.mk.injEq] at hgeq
              rcases hgeq with ⟨ha1, hω1, hω2⟩
              subst ha1 hω1 hω2
              have ha2 : a₂ = a₂' := Fin.ext (by omega)
              subst ha2; rfl
            calc _ = ((Finset.univ.filter fun p : (Ω × Fin M) × (Ω × Fin M) =>
                    ((p.1.2.val : ℤ) - (p.2.2.val : ℤ) = d) ∧
                    distInt (X p.1.1 - X p.2.1 + (d : ℝ) * w) ≤ δ / 2).image g).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ ((Finset.univ : Finset (Fin M)) ×ˢ
                    (Finset.univ.filter fun p : Ω × Ω =>
                      distInt (X p.1 - X p.2 + (d : ℝ) * w) ≤ δ / 2)).card :=
                  Finset.card_le_card hsub_img
              _ = M * N d := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = M * ∑ d ∈ Dset, N d := by rw [Finset.mul_sum]
    have hsumN : ((Fintype.card Ω : ℝ) ^ 2 * (M : ℝ)) / (h : ℝ) ≤ ∑ d ∈ Dset, (N d : ℝ) := by
      have hcard_prod : (Fintype.card (Ω × Fin M) : ℝ) = (Fintype.card Ω : ℝ) * (M : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      rw [hcard_prod] at hself
      have hgroupR : ((Finset.univ.filter fun p : (Ω × Fin M) × (Ω × Fin M) =>
            distInt (Y p.1 - Y p.2) ≤ δ / 2).card : ℝ) ≤ (M : ℝ) * ∑ d ∈ Dset, (N d : ℝ) := by
        exact_mod_cast hgroup
      have h1 : ((Fintype.card Ω : ℝ) * (M : ℝ)) ^ 2 / (h : ℝ) ≤
          (M : ℝ) * ∑ d ∈ Dset, (N d : ℝ) := hself.trans hgroupR
      have h2 : ((Fintype.card Ω : ℝ) * (M : ℝ)) ^ 2 / (h : ℝ) =
          (M : ℝ) * (((Fintype.card Ω : ℝ) ^ 2 * (M : ℝ)) / (h : ℝ)) := by ring
      rw [h2] at h1
      exact le_of_mul_le_mul_left h1 hMpos
    let Kbin (d : ℤ) : Finset (Fin Q) := Finset.univ.filter fun k : Fin Q =>
      (d : ℝ) * w ≤ r * Real.cos (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ) ∧
      r * Real.cos (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ) < ((d : ℝ) + 1) * w
    have hKbin_ge : ∀ d ∈ Dset, (Q : ℝ) / (8 * (M : ℝ)) ≤ ((Kbin d).card : ℝ) := by
      intro d hd
      simp only [Dset, Finset.mem_Icc] at hd
      set u₁ : ℝ := ((d : ℝ) + 1) / (M : ℝ)
      set u₂ : ℝ := (d : ℝ) / (M : ℝ)
      have hu1_lo : -1 ≤ u₁ := by
        dsimp [u₁]; rw [le_div_iff₀ hMpos]
        have : -(M : ℤ) ≤ d + 1 := by omega
        have hR : ((-(M : ℤ) : ℤ) : ℝ) ≤ ((d + 1 : ℤ) : ℝ) := by exact_mod_cast this
        simpa using hR
      have hu1_hi : u₁ ≤ 1 := by
        dsimp [u₁]; rw [div_le_iff₀ hMpos]
        have : d + 1 ≤ (M : ℤ) := by omega
        have hR : ((d + 1 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
        simpa using hR
      have hu2_lo : -1 ≤ u₂ := by
        dsimp [u₂]; rw [le_div_iff₀ hMpos]
        have : -(M : ℤ) ≤ d := by omega
        have hR : ((-(M : ℤ) : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
        simpa using hR
      have hu2_hi : u₂ ≤ 1 := by
        dsimp [u₂]; rw [div_le_iff₀ hMpos]
        have : d ≤ (M : ℤ) := by omega
        have hR : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
        linarith
      set θ₁ : ℝ := Real.arccos u₁
      set θ₂ : ℝ := Real.arccos u₂
      have hθ1_nn : 0 ≤ θ₁ := Real.arccos_nonneg _
      have hθ2_pi : θ₂ ≤ Real.pi := Real.arccos_le_pi _
      have hcos1 : Real.cos θ₁ = u₁ := Real.cos_arccos hu1_lo hu1_hi
      have hcos2 : Real.cos θ₂ = u₂ := Real.cos_arccos hu2_lo hu2_hi
      have hθ_lt : θ₁ < θ₂ := by
        have hlt : u₂ < u₁ := by dsimp [u₁, u₂]; rw [div_lt_div_iff_of_pos_right hMpos]; linarith
        exact Real.arccos_lt_arccos hu2_lo hlt hu1_hi
      have hgap : 1 / (M : ℝ) ≤ θ₂ - θ₁ := by
        have hlip := Real.abs_cos_sub_cos_le θ₁ θ₂
        rw [hcos1, hcos2] at hlip
        have hu_diff : u₁ - u₂ = 1 / (M : ℝ) := by dsimp [u₁, u₂]; ring
        rw [hu_diff, abs_of_pos (by positivity)] at hlip
        rw [abs_of_neg (by linarith)] at hlip
        linarith
      have harc := grid_arc_count_ge hQ1 φ θ₁ θ₂ hθ1_nn hθ2_pi hθ_lt
      have hsub_bin : (Finset.univ.filter fun k : Fin Q =>
          ∃ m : ℤ, θ₁ < 2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ∧
            2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ≤ θ₂) ⊆ Kbin d := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Kbin] at hk ⊢
        obtain ⟨m, hm1, hm2⟩ := hk
        set ψ := 2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ)
        have hcos_eq : Real.cos (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ) = Real.cos ψ := by
          have : 2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ = ψ + (m : ℝ) * (2 * Real.pi) := by
            dsimp [ψ]; ring
          rw [this, Real.cos_add_int_mul_two_pi]
        rw [hcos_eq]
        have hψ_mem : ψ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
        have hθ1_mem : θ₁ ∈ Set.Icc 0 Real.pi := ⟨hθ1_nn, by linarith⟩
        have hθ2_mem : θ₂ ∈ Set.Icc 0 Real.pi := ⟨by linarith, hθ2_pi⟩
        have hcos_lt : Real.cos ψ < u₁ := by
          rw [← hcos1]
          exact Real.strictAntiOn_cos hθ1_mem hψ_mem hm1
        have hcos_ge : u₂ ≤ Real.cos ψ := by
          rw [← hcos2]
          exact Real.strictAntiOn_cos.antitoneOn hψ_mem hθ2_mem hm2
        constructor
        · have : (d : ℝ) * w = r * u₂ := by dsimp [w, u₂]; ring
          rw [this]; exact mul_le_mul_of_nonneg_left hcos_ge hr_pos.le
        · have : ((d : ℝ) + 1) * w = r * u₁ := by dsimp [w, u₁]; ring
          rw [this]; exact mul_lt_mul_of_pos_left hcos_lt hr_pos
      have hcard_ge : (Q : ℝ) * (θ₂ - θ₁) / (2 * Real.pi) - 1 ≤ ((Kbin d).card : ℝ) := by
        have hcard_nat : (Finset.univ.filter fun k : Fin Q =>
            ∃ m : ℤ, θ₁ < 2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ∧
              2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ≤ θ₂).card ≤
            (Kbin d).card := Finset.card_le_card hsub_bin
        have hcard_R : ((Finset.univ.filter fun k : Fin Q =>
            ∃ m : ℤ, θ₁ < 2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ∧
              2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ - 2 * Real.pi * (m : ℝ) ≤ θ₂).card : ℝ) ≤
            ((Kbin d).card : ℝ) := Nat.cast_le.mpr hcard_nat
        refine harc.trans ?_
        convert hcard_R using 2
      have hQ_over_M : (32 : ℝ) ≤ (Q : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]
        have h32 : 32 * (M : ℝ) ≤ 32 * (4 * (r + 1) / δ) :=
          mul_le_mul_of_nonneg_left hM_le (by norm_num)
        have heq : 32 * (4 * (r + 1) / δ) = 128 * (r + 1) / δ := by ring
        linarith
      have hpi4 : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
      have hstep : (Q : ℝ) / (8 * (M : ℝ)) ≤ (Q : ℝ) * (1 / (M : ℝ)) / (2 * Real.pi) - 1 := by
        set t := (Q : ℝ) / (M : ℝ)
        have h1 : (Q : ℝ) * (1 / (M : ℝ)) / (2 * Real.pi) = t / (2 * Real.pi) := by dsimp [t]; ring
        have h3 : (Q : ℝ) / (8 * (M : ℝ)) = t / 8 := by dsimp [t]; ring
        rw [h1, h3]
        have h2 : t / 6.4 ≤ t / (2 * Real.pi) :=
          div_le_div_of_nonneg_left (by dsimp [t]; positivity) (by positivity) (by linarith)
        have h4 : t / 6.4 - 1 ≥ t / 8 := by
          have : t / 6.4 - t / 8 = t / 32 := by ring
          linarith
        linarith
      have hmono : (Q : ℝ) * (1 / (M : ℝ)) / (2 * Real.pi) - 1 ≤
          (Q : ℝ) * (θ₂ - θ₁) / (2 * Real.pi) - 1 := by
        have : (Q : ℝ) * (1 / (M : ℝ)) ≤ (Q : ℝ) * (θ₂ - θ₁) :=
          mul_le_mul_of_nonneg_left hgap hQpos.le
        have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith
      exact hstep.trans (hmono.trans hcard_ge)
    have hdisj_union : Dset.biUnion (fun d =>
        (Finset.univ.filter fun p : Ω × Ω =>
          distInt (X p.1 - X p.2 + (d : ℝ) * w) ≤ δ / 2) ×ˢ Kbin d) ⊆
        (Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
          distInt (X p.1.1 - X p.1.2 +
            r * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + φ)) ≤ δ) := by
      rintro ⟨⟨ω₁, ω₂⟩, k⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Kbin] at hp ⊢
      obtain ⟨d, _, hd_hit, hk_lo, hk_hi⟩ := hp
      have hdiff : |r * Real.cos (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ) - (d : ℝ) * w| ≤ δ / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have heq : X ω₁ - X ω₂ + r * Real.cos (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ) =
          (X ω₁ - X ω₂ + (d : ℝ) * w) +
          (r * Real.cos (2 * Real.pi * (k.val : ℝ) / (Q : ℝ) + φ) - (d : ℝ) * w) := by ring
      rw [heq]
      exact (distInt_add_le_of_abs _ _).trans (by linarith)
    have hpair_disj : Set.PairwiseDisjoint (Dset : Set ℤ) (fun d =>
        (Finset.univ.filter fun p : Ω × Ω =>
          distInt (X p.1 - X p.2 + (d : ℝ) * w) ≤ δ / 2) ×ˢ Kbin d) := by
      intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨⟨ω₁, ω₂⟩, k⟩ h1 h2
      simp only [Finset.mem_product, Kbin, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (d₁ : ℝ) + 1 ≤ (d₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        have : ((d₁ : ℝ) + 1) * w ≤ (d₂ : ℝ) * w := mul_le_mul_of_nonneg_right hle hw_pos.le
        linarith [h1.2.2, h2.2.1]
      · have hle : (d₂ : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        have : ((d₂ : ℝ) + 1) * w ≤ (d₁ : ℝ) * w := mul_le_mul_of_nonneg_right hle hw_pos.le
        linarith [h2.2.2, h1.2.1]
    have hcard_sum : ∑ d ∈ Dset, (N d : ℝ) * ((Kbin d).card : ℝ) ≤
        ((Finset.univ.filter fun p : (Ω × Ω) × Fin Q =>
          distInt (X p.1.1 - X p.1.2 +
            r * Real.cos (2 * Real.pi * (p.2.val : ℝ) / (Q : ℝ) + φ)) ≤ δ).card : ℝ) := by
      have hnat := Finset.card_le_card hdisj_union
      rw [Finset.card_biUnion hpair_disj] at hnat
      simp_rw [Finset.card_product] at hnat
      exact_mod_cast hnat
    have hchain : ((Q : ℝ) / (8 * (M : ℝ))) * ∑ d ∈ Dset, (N d : ℝ) ≤
        ∑ d ∈ Dset, (N d : ℝ) * ((Kbin d).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hKbin_ge d hd) (Nat.cast_nonneg _)
    have hfinal : (δ / 32) * ((Fintype.card Ω : ℝ) ^ 2 * (Q : ℝ)) ≤
        ((Q : ℝ) / (8 * (M : ℝ))) * (((Fintype.card Ω : ℝ) ^ 2 * (M : ℝ)) / (h : ℝ)) := by
      have hsimp : ((Q : ℝ) / (8 * (M : ℝ))) * (((Fintype.card Ω : ℝ) ^ 2 * (M : ℝ)) / (h : ℝ)) =
          ((Fintype.card Ω : ℝ) ^ 2 * (Q : ℝ)) / (8 * (h : ℝ)) := by
        field_simp [hMpos.ne', hh_pos.ne']
      rw [hsimp, le_div_iff₀ (by positivity)]
      have h32 : (δ / 32) * (8 * (h : ℝ)) ≤ 1 := by
        calc (δ / 32) * (8 * (h : ℝ)) = (δ / 4) * (h : ℝ) := by ring
          _ ≤ (δ / 4) * (3 / δ) := mul_le_mul_of_nonneg_left hh_le (by positivity)
          _ = 3 / 4 := by field_simp [hδ0.ne']
          _ ≤ 1 := by norm_num
      have hprod_nn : 0 ≤ (Fintype.card Ω : ℝ) ^ 2 * (Q : ℝ) := by positivity
      nlinarith
    exact hfinal.trans ((mul_le_mul_of_nonneg_left hsumN (by positivity)).trans (hchain.trans hcard_sum))

end PyjamaUpper
