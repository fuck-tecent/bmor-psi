import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.IncompleteKloosterman
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Range1
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.SmoothPoisson
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeI
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeIIAux

open Finset BigOperators
open scoped ComplexConjugate

namespace SwitchSqrt

/-- Radical of a natural number: product of its distinct prime factors. -/
def rad (e : ℕ) : ℕ := ∏ p ∈ e.primeFactors, p

lemma rad_pos (e : ℕ) : 1 ≤ rad e := by
  unfold rad
  exact Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le

lemma rad_le_self {e : ℕ} (he : 1 ≤ e) : rad e ≤ e :=
  Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd e)

lemma rad_dvd_iff_primeFactors_subset {e d : ℕ} (_he : 1 ≤ e) (hd : 1 ≤ d) :
    rad e ∣ d ↔ e.primeFactors ⊆ d.primeFactors := by
  have hd0 : d ≠ 0 := by omega
  constructor
  · intro hdvd p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_rad : p ∣ rad e := Finset.dvd_prod_of_mem id hp
    exact Nat.mem_primeFactors.mpr ⟨hpr, hp_rad.trans hdvd, hd0⟩
  · intro hsub
    unfold rad
    have hdvd_prod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ d) → (∏ p ∈ s, p) ∣ d := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt]
        have hp := hs p (Finset.mem_insert_self p t)
        have ht := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp.1 (hs q (Finset.mem_insert_of_mem hq)).1).mpr
              (fun h => hpt (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd hp.2 ht
    exact hdvd_prod e.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.mem_primeFactors.mp (hsub hp)).2.1⟩

/-- Monotonicity of finite products of nonnegative reals. -/
private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx := hf x (Finset.mem_insert_self x t)
    have hfgx := hfg x (Finset.mem_insert_self x t)
    have hpt_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfgx hih hpt_nn (hfx.trans hfgx)

/-- Finite product of reals in [0, 1] is at most 1. -/
private lemma real_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using real_prod_le_prod s f (fun _ => 1) hf0 hf1

/-- Elementary finite product inequality: 1 - prod (1 - a_i) <= sum a_i for a_i in [0, 1]. -/
private lemma one_sub_prod_one_sub_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    have hprod_le1 : ∏ i ∈ t, (1 - a i) ≤ 1 :=
      real_prod_le_one t (fun i => 1 - a i)
        (fun i hi => by linarith [ha1 i (Finset.mem_insert_of_mem hi)])
        (fun i hi => by linarith [ha0 i (Finset.mem_insert_of_mem hi)])
    have hprod_nn : 0 ≤ ∏ i ∈ t, (1 - a i) :=
      Finset.prod_nonneg (fun i hi => by linarith [ha1 i (Finset.mem_insert_of_mem hi)])
    have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Finite truncation bound for d / phi(d) expanded over radicals dividing d. -/
lemma div_totient_trunc_bound (d Z : ℕ) (hd : 1 ≤ d) (hZ : 1 ≤ Z) :
    0 ≤ (d : ℝ) / (Nat.totient d : ℝ) -
        ∑ e ∈ (Finset.Icc 1 Z).filter (fun e => rad e ∣ d), (1 : ℝ) / (e : ℝ) ∧
    (d : ℝ) / (Nat.totient d : ℝ) -
        ∑ e ∈ (Finset.Icc 1 Z).filter (fun e => rad e ∣ d), (1 : ℝ) / (e : ℝ) ≤
      ((d : ℝ) / (Nat.totient d : ℝ)) * ((Nat.log 2 d + 1 : ℕ) : ℝ) / (Z : ℝ) +
      ((Nat.divisors d).card : ℝ) ^ 2 / Real.sqrt (Z : ℝ) := by
  classical
  have hd0 : d ≠ 0 := by omega
  let P := d.primeFactors
  let M : ℕ := Nat.log 2 Z + 1
  have h2M_gt : Z < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num) Z
  -- Express d / phi(d) as prod_{p in P} (1 - 1/p)^{-1}.
  have hphi_eq : (d : ℝ) / (Nat.totient d : ℝ) = ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    have hprod : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
      have h := Nat.totient_eq_mul_prod_factors d
      have hq : ((Nat.totient d : ℚ) : ℝ) =
          (((d : ℚ) * ∏ p ∈ P, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by exact_mod_cast h
      simpa [one_div] using hq
    rw [hprod, Finset.prod_inv_distrib]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have hp_ne : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    field_simp [hdR, hp_ne]
  -- Define finite geometric sum product S_M = prod_{p in P} sum_{k < M} p^{-k}.
  let S_M : ℝ := ∏ p ∈ P, ∑ k ∈ Finset.range M, ((1 : ℝ) / (p : ℝ)) ^ k
  have hSM_eq : S_M = ((d : ℝ) / (Nat.totient d : ℝ)) * ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) ^ M)) := by
    rw [hphi_eq, ← Finset.prod_mul_distrib]
    dsimp only [S_M]
    apply Finset.prod_congr rfl; intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : (1 : ℝ) / (p : ℝ) ≠ 1 := by
      intro h; have : (1 : ℝ) = (p : ℝ) := by field_simp at h; linarith
      linarith
    rw [geom_sum_eq hne, one_div_pow]
    have h1 : (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) := by ring
    have h2 : (1 : ℝ) / (p : ℝ) ^ M - 1 = -(1 - (1 : ℝ) / (p : ℝ) ^ M) := by ring
    rw [h1, h2, neg_div_neg_eq, div_eq_inv_mul]
  -- Expand S_M as sum over exponent tuples f : P -> Fin M, mapped injectively into N.
  let Fset : Finset (∀ _p : P, Fin M) := Finset.univ
  let eval (f : ∀ _p : P, Fin M) : ℕ := ∏ p : P, (p.1 : ℕ) ^ (f p : ℕ)
  have heval_pos : ∀ f : ∀ _p : P, Fin M, 1 ≤ eval f := by
    intro f; dsimp only [eval]
    exact Finset.one_le_prod fun p _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors p.2).one_le
  have heval_inj : Set.InjOn eval (Fset : Set (∀ _p : P, Fin M)) := by
    intro f₁ _ f₂ _ heq
    funext q
    apply Fin.ext
    have hfac : (eval f₁).factorization q.1 = (eval f₂).factorization q.1 := by rw [heq]
    have hfac_eval : ∀ f : ∀ _p : P, Fin M, (eval f).factorization q.1 = (f q : ℕ) := by
      intro f
      dsimp only [eval]
      rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero)]
      have hsum_eval : ∀ s : Finset P,
          (∑ p ∈ s, (p.1 ^ (f p : ℕ)).factorization) q.1 = if q ∈ s then (f q : ℕ) else 0 := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert p t hpt ih =>
          rw [Finset.sum_insert hpt, Finsupp.add_apply, ih,
            Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors p.2)]
          by_cases hpq : p = q
          · subst hpq; simp [hpt]
          · have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
            rw [Finsupp.single_eq_of_ne hne.symm]
            simp [Finset.mem_insert, Ne.symm hpq]
      simpa using hsum_eval Finset.univ
    rw [hfac_eval f₁, hfac_eval f₂] at hfac
    exact hfac
  have hSM_expand : S_M = ∑ e ∈ Fset.image eval, (1 : ℝ) / (e : ℝ) := by
    rw [Finset.sum_image (fun f₁ hf₁ f₂ hf₂ h => heval_inj hf₁ hf₂ h)]
    dsimp only [S_M, Fset]
    rw [← Finset.prod_coe_sort P (fun p => ∑ k ∈ Finset.range M, ((1 : ℝ) / (p : ℝ)) ^ k)]
    have hfin : ∀ p : P, ∑ k ∈ Finset.range M, ((1 : ℝ) / (p.1 : ℝ)) ^ k =
        ∑ k : Fin M, ((1 : ℝ) / (p.1 : ℝ)) ^ (k : ℕ) := fun p =>
      (Fin.sum_univ_eq_sum_range (fun k => ((1 : ℝ) / (p.1 : ℝ)) ^ k) M).symm
    simp_rw [hfin]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro f _
    dsimp only [eval]
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro p _
    rw [Nat.cast_pow, one_div_pow, one_div]
  -- Show E_d(Z) subset Fset.image eval.
  let Ed := (Finset.Icc 1 Z).filter (fun e => rad e ∣ d)
  have hEd_sub : Ed ⊆ Fset.image eval := by
    intro e he
    obtain ⟨he_Icc, hrad⟩ := Finset.mem_filter.mp he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_Icc).1
    have heZ : e ≤ Z := (Finset.mem_Icc.mp he_Icc).2
    have hsub : e.primeFactors ⊆ P := (rad_dvd_iff_primeFactors_subset he1 hd).mp hrad
    have hf_lt : ∀ p : P, e.factorization p.1 < M := by
      intro p
      by_cases hmem : p.1 ∈ e.primeFactors
      · have hp2 : 2 ≤ p.1 := (Nat.prime_of_mem_primeFactors p.2).two_le
        have hpow_le : 2 ^ e.factorization p.1 ≤ e := by
          calc 2 ^ e.factorization p.1 ≤ p.1 ^ e.factorization p.1 := Nat.pow_le_pow_left hp2 _
            _ ≤ e := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e p.1)
        have hlt : 2 ^ e.factorization p.1 < 2 ^ M := lt_of_le_of_lt (hpow_le.trans heZ) h2M_gt
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
      · have hf0 : e.factorization p.1 = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [hf0]; omega
    let f : ∀ _p : P, Fin M := fun p => ⟨e.factorization p.1, hf_lt p⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    dsimp only [eval, f]
    have hprod_eq : ∏ p : P, p.1 ^ e.factorization p.1 = ∏ p ∈ P, p ^ e.factorization p :=
      Finset.prod_coe_sort P (fun p => p ^ e.factorization p)
    rw [hprod_eq]
    have hsup : ∏ p ∈ P, p ^ e.factorization p = ∏ p ∈ e.primeFactors, p ^ e.factorization p := by
      symm
      apply Finset.prod_subset hsub
      intro p _ hnot
      have : e.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [this, pow_zero]
    rw [hsup, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (show e ≠ 0 by omega)
  -- Lower bound: sum_{e in Ed} 1/e <= S_M <= d / phi(d).
  have hEd_le_SM : ∑ e ∈ Ed, (1 : ℝ) / (e : ℝ) ≤ S_M := by
    rw [hSM_expand]
    exact Finset.sum_le_sum_of_subset_of_nonneg hEd_sub (fun _ _ _ => by positivity)
  have hSM_le_phi : S_M ≤ (d : ℝ) / (Nat.totient d : ℝ) := by
    rw [hSM_eq]
    have hprod_le1 : ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) ^ M)) ≤ 1 := by
      apply real_prod_le_one
      · intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have h1 : (1 : ℝ) ≤ (p : ℝ) ^ M := one_le_pow₀ (by linarith)
        have h2 : (1 : ℝ) / (p : ℝ) ^ M ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
        linarith
      · intro p hp
        have : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) ^ M) := by positivity
        linarith
    exact mul_le_of_le_one_right (by positivity) hprod_le1
  -- Upper bound part 1: d / phi(d) - S_M <= (d / phi(d)) * (log_2 d + 1) / Z.
  have hpart1 : (d : ℝ) / (Nat.totient d : ℝ) - S_M ≤
      ((d : ℝ) / (Nat.totient d : ℝ)) * ((Nat.log 2 d + 1 : ℕ) : ℝ) / (Z : ℝ) := by
    rw [hSM_eq]
    have heq : (d : ℝ) / (Nat.totient d : ℝ) -
        ((d : ℝ) / (Nat.totient d : ℝ)) * ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) ^ M)) =
        ((d : ℝ) / (Nat.totient d : ℝ)) * (1 - ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) ^ M))) := by ring
    rw [heq]
    have h1 := one_sub_prod_one_sub_le_sum P (fun p => (1 : ℝ) / ((p : ℝ) ^ M))
      (fun _ _ => by positivity)
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
    have h2 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ M) ≤ ((Nat.log 2 d + 1 : ℕ) : ℝ) / (Z : ℝ) := by
      have hcard_le : P.card ≤ Nat.log 2 d := by
        have h2p : 2 ^ P.card ≤ d := by
          calc 2 ^ P.card = ∏ _p ∈ P, 2 := by rw [Finset.prod_const]
            _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
            _ ≤ d := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)
        exact (Nat.le_log_iff_pow_le (by norm_num) hd0).mpr h2p
      calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ M)
          ≤ ∑ _p ∈ P, ((1 : ℝ) / (Z : ℝ)) := by
            apply Finset.sum_le_sum; intro p hp
            have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
            have hZle : Z ≤ p ^ M := h2M_gt.le.trans (Nat.pow_le_pow_left hp2 M)
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hZle)
        _ = (P.card : ℝ) / (Z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ((Nat.log 2 d + 1 : ℕ) : ℝ) / (Z : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Z)
            exact_mod_cast (show P.card ≤ Nat.log 2 d + 1 by omega)
    calc ((d : ℝ) / (Nat.totient d : ℝ)) * (1 - ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) ^ M)))
        ≤ ((d : ℝ) / (Nat.totient d : ℝ)) * (((Nat.log 2 d + 1 : ℕ) : ℝ) / (Z : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = ((d : ℝ) / (Nat.totient d : ℝ)) * ((Nat.log 2 d + 1 : ℕ) : ℝ) / (Z : ℝ) := by ring
  -- Upper bound part 2: S_M - sum_{e in Ed} 1/e <= tau(d)^2 / sqrt(Z).
  have hpart2 : S_M - ∑ e ∈ Ed, (1 : ℝ) / (e : ℝ) ≤
      ((Nat.divisors d).card : ℝ) ^ 2 / Real.sqrt (Z : ℝ) := by
    rw [hSM_expand, ← Finset.sum_sdiff hEd_sub]
    have hdiff : (∑ e ∈ Fset.image eval \ Ed, (1 : ℝ) / (e : ℝ) + ∑ e ∈ Ed, (1 : ℝ) / (e : ℝ)) -
        ∑ e ∈ Ed, (1 : ℝ) / (e : ℝ) = ∑ e ∈ Fset.image eval \ Ed, (1 : ℝ) / (e : ℝ) := by ring
    rw [hdiff]
    have hterm_le : ∀ e ∈ Fset.image eval \ Ed,
        (1 : ℝ) / (e : ℝ) ≤ (1 / Real.sqrt (Z : ℝ)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
      intro e he
      have he_img : e ∈ Fset.image eval := (Finset.mem_sdiff.mp he).1
      have he_not : e ∉ Ed := (Finset.mem_sdiff.mp he).2
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he_img
      have he1 : 1 ≤ eval f := heval_pos f
      have hrad_dvd : rad (eval f) ∣ d := by
        rw [rad_dvd_iff_primeFactors_subset he1 hd]
        intro p hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpdvd : p ∣ ∏ q : P, q.1 ^ (f q : ℕ) := (Nat.mem_primeFactors.mp hp).2.1
        have hex_dvd : ∀ s : Finset P, p ∣ ∏ q ∈ s, q.1 ^ (f q : ℕ) → ∃ q ∈ s, p ∣ q.1 ^ (f q : ℕ) := by
          intro s
          induction s using Finset.induction with
          | empty =>
            intro h1
            exact absurd (Nat.dvd_one.mp (by simpa using h1)) hpr.ne_one
          | insert q t hqt ih =>
            rw [Finset.prod_insert hqt]
            intro hdvd
            rcases hpr.dvd_mul.mp hdvd with hq | ht
            · exact ⟨q, Finset.mem_insert_self q t, hq⟩
            · obtain ⟨q', hq't, hq'd⟩ := ih ht
              exact ⟨q', Finset.mem_insert_of_mem hq't, hq'd⟩
        obtain ⟨q, _, hq_dvd⟩ := hex_dvd Finset.univ hpdvd
        have hp_dvd_q : p ∣ q.1 := hpr.dvd_of_dvd_pow hq_dvd
        have hq_pr : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
        have heq_pq : p = q.1 := (hq_pr.eq_one_or_self_of_dvd p hp_dvd_q).resolve_left hpr.ne_one
        exact heq_pq ▸ q.2
      have hgtZ : Z < eval f := by
        by_contra hle
        exact he_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, by omega⟩, hrad_dvd⟩)
      have hsqZ : Real.sqrt (Z : ℝ) ≤ Real.sqrt (eval f : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hgtZ.le)
      have he_posR : (0 : ℝ) < (eval f : ℝ) := by exact_mod_cast he1
      have hsqe_pos : 0 < Real.sqrt (eval f : ℝ) := Real.sqrt_pos.mpr he_posR
      have hsqZ_pos : 0 < Real.sqrt (Z : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [one_div_mul_one_div, one_div_le_one_div he_posR (mul_pos hsqZ_pos hsqe_pos)]
      calc Real.sqrt (Z : ℝ) * Real.sqrt (eval f : ℝ)
          ≤ Real.sqrt (eval f : ℝ) * Real.sqrt (eval f : ℝ) :=
            mul_le_mul_of_nonneg_right hsqZ hsqe_pos.le
        _ = (eval f : ℝ) := Real.mul_self_sqrt he_posR.le
    have hsqrt_sum : ∑ e ∈ Fset.image eval, (1 : ℝ) / Real.sqrt (e : ℝ) ≤
        ((Nat.divisors d).card : ℝ) ^ 2 := by
      rw [Finset.sum_image (fun f₁ hf₁ f₂ hf₂ h => heval_inj hf₁ hf₂ h)]
      have hprod_eq : ∑ f ∈ Fset, (1 : ℝ) / Real.sqrt (eval f : ℝ) =
          ∏ p ∈ P, ∑ k ∈ Finset.range M, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ k := by
        dsimp only [Fset]
        rw [← Finset.prod_coe_sort P (fun p => ∑ k ∈ Finset.range M, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ k)]
        have hfin : ∀ p : P, ∑ k ∈ Finset.range M, ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ k =
            ∑ k : Fin M, ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (k : ℕ) := fun p =>
          (Fin.sum_univ_eq_sum_range (fun k => ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ k) M).symm
        simp_rw [hfin]
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro f _
        dsimp only [eval]
        rw [Nat.cast_prod, Real.sqrt_prod _ (fun _ _ => by positivity), one_div, ← Finset.prod_inv_distrib]
        apply Finset.prod_congr rfl; intro p _
        have hsq_pow : ∀ n : ℕ, Real.sqrt ((p.1 : ℝ) ^ n) = Real.sqrt (p.1 : ℝ) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
        rw [Nat.cast_pow, hsq_pow, one_div_pow, one_div]
      rw [hprod_eq]
      have hfac_le4 : ∀ p ∈ P, ∑ k ∈ Finset.range M, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ k ≤ 4 := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hsq2 : (5 / 4 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
        have hinv_le : (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 4 / 5 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hne : (1 : ℝ) / Real.sqrt (p : ℝ) ≠ 1 := by linarith
        rw [geom_sum_eq hne]
        have hnum : (1 : ℝ) - ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ M ≤ 1 := by
          have : 0 ≤ ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ M := by positivity
          linarith
        have hden : (1 / 5 : ℝ) ≤ 1 - (1 : ℝ) / Real.sqrt (p : ℝ) := by linarith
        have hrew : (((1 : ℝ) / Real.sqrt (p : ℝ)) ^ M - 1) / ((1 : ℝ) / Real.sqrt (p : ℝ) - 1) =
            (1 - ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ M) / (1 - (1 : ℝ) / Real.sqrt (p : ℝ)) := by
          have h1 : ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ M - 1 = -(1 - ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ M) := by ring
          have h2 : (1 : ℝ) / Real.sqrt (p : ℝ) - 1 = -(1 - (1 : ℝ) / Real.sqrt (p : ℝ)) := by ring
          rw [h1, h2, neg_div_neg_eq]
        rw [hrew]
        -- Even tighter: 1 / (1 - 4/5) = 5? Wait: sqrt 2 > 7/5 = 1.4, so 1 / (1 - 5/7) = 7/2 = 3.5 <= 4!
        have hsq2' : (7 / 5 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
        have hinv_le' : (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 5 / 7 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hden' : (2 / 7 : ℝ) ≤ 1 - (1 : ℝ) / Real.sqrt (p : ℝ) := by linarith
        calc (1 - ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ M) / (1 - (1 : ℝ) / Real.sqrt (p : ℝ))
            ≤ 1 / (2 / 7 : ℝ) := div_le_div₀ (by norm_num) hnum (by norm_num) hden'
          _ ≤ 4 := by norm_num
      have h2P_le_tau : 2 ^ P.card ≤ (Nat.divisors d).card := by
        rw [Nat.card_divisors hd0]
        calc 2 ^ P.card = ∏ _p ∈ P, 2 := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ P, (d.factorization p + 1) := by
              apply Finset.prod_le_prod
              intro p hp
              have h1 : 1 ≤ d.factorization p :=
                Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hd0
                  (Nat.mem_primeFactors.mp hp).2.1
              omega
          _ = ∏ p ∈ d.primeFactors, (d.factorization p + 1) := rfl
      calc ∏ p ∈ P, ∑ k ∈ Finset.range M, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ k
          ≤ ∏ _p ∈ P, (4 : ℝ) := real_prod_le_prod P _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hfac_le4
        _ = ((2 ^ P.card : ℕ) : ℝ) ^ 2 := by
            rw [Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ ((Nat.divisors d).card : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h2P_le_tau) 2
    calc ∑ e ∈ Fset.image eval \ Ed, (1 : ℝ) / (e : ℝ)
        ≤ ∑ e ∈ Fset.image eval \ Ed, (1 / Real.sqrt (Z : ℝ)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (1 / Real.sqrt (Z : ℝ)) * ∑ e ∈ Fset.image eval \ Ed, (1 : ℝ) / Real.sqrt (e : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / Real.sqrt (Z : ℝ)) * ∑ e ∈ Fset.image eval, (1 : ℝ) / Real.sqrt (e : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ (1 / Real.sqrt (Z : ℝ)) * ((Nat.divisors d).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsqrt_sum (by positivity)
      _ = ((Nat.divisors d).card : ℝ) ^ 2 / Real.sqrt (Z : ℝ) := by ring
  exact ⟨by linarith, by linarith⟩

/-- Dispersion Cauchy-Schwarz reduction to smooth (W - 2 V + U) on Dsupp = (Icc 1 (3*D)).filter Odd. -/
theorem dispersion_cs_reduction
    (R₁ R₂ Q₁ Q₂ D : ℕ)
    (hD : 1 ≤ D) (hR : R₁ < R₂) (_hQ : Q₁ < Q₂)
    (hL_small : 2 * (R₂ - R₁) ≤ R₁) (hQ_gt : 3 * D < Q₁) :
    let L := R₂ - R₁
    let R₀ : ℝ := (R₁ : ℝ) - (L : ℝ)
    let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
    let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
    let W_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) *
      ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
        ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
          bumpFun (((r : ℝ) - R₀) / (L : ℝ))
    let V_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
      ∑ q₁ ∈ Jp, ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ))
    let U_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
      ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ))
    (∑ d ∈ (Finset.Icc D (2 * D)).filter (fun d => Odd d ∧ Squarefree d),
      |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d|) ^ 2 ≤
      (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * (W_tot - 2 * V_tot + U_tot) := by
  classical
  intro L R₀ Jp Dsupp W_tot V_tot U_tot
  let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
  let Dset := (Finset.Icc D (2 * D)).filter (fun d => Odd d ∧ Squarefree d)
  let N (d r : ℕ) : ℝ := ((Jp.filter (fun q => (r * q) % d = 2 % d)).card : ℝ)
  let E (d r : ℕ) : ℝ := N d r - (Jp.card : ℝ) / (Nat.totient d : ℝ)
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  -- Every q in Jp is coprime to every d in Dsupp (since q > Q1 > 3*D >= d and q is prime).
  have hq_cop : ∀ d ∈ Dsupp, ∀ q ∈ Jp, Nat.Coprime q d := by
    intro d hd q hq
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_le : d ≤ 3 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_gt : Q₁ < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    exact hq_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos (by omega))
  -- For odd d and (r * q) % d = 2 % d, Coprime r d is automatic.
  have hr_cop_of_mod : ∀ d ∈ Dsupp, ∀ r q : ℕ, (r * q) % d = 2 % d → Nat.Coprime r d := by
    intro d hd r q hmod
    have hodd : Odd d := (Finset.mem_filter.mp hd).2
    have hcop2 : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
    have hcop_rq : Nat.Coprime (r * q) d := by
      have h2 : (r * q) % d = 2 % d := hmod
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h2, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop2.gcd_eq_one
    exact (Nat.coprime_mul_iff_left.mp hcop_rq).1
  -- Step 1: Express disc(primeRect, d) as sum_{r in Ip, Coprime r d} E(d, r).
  have hdisc_eq : ∀ d ∈ Dset,
      disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d =
        ∑ r ∈ Ip.filter (fun r => Nat.Coprime r d), E d r := by
    intro d hd
    have hd_supp : d ∈ Dsupp := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega,
       by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2; omega⟩,
      (Finset.mem_filter.mp hd).2.1⟩
    unfold disc primeRect
    have h1 : (((Ip.product Jp).filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ) =
        ∑ r ∈ Ip.filter (fun r => Nat.Coprime r d), N d r := by
      have hcard : ((Ip ×ˢ Jp).filter (fun v => (v.1 * v.2) % d = 2 % d)).card =
          ∑ r ∈ Ip.filter (fun r => Nat.Coprime r d), (Jp.filter (fun q => (r * q) % d = 2 % d)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter (s := Ip ×ˢ Jp), Finset.sum_product]
        rw [← Finset.sum_subset (Finset.filter_subset (fun r => Nat.Coprime r d) Ip) (by
          intro r _ hnot
          apply Finset.sum_eq_zero; intro q _
          by_cases hmod : (r * q) % d = 2 % d
          · exfalso; exact hnot (Finset.mem_filter.mpr ⟨‹r ∈ Ip›, hr_cop_of_mod d hd_supp r q hmod⟩)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmod)])]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.card_eq_sum_ones, Finset.sum_filter (s := Jp)]
      simpa [N] using congrArg (Nat.cast (R := ℝ)) hcard
    have h2 : (((Ip.product Jp).filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ) =
        ((Ip.filter (fun r => Nat.Coprime r d)).card : ℝ) * (Jp.card : ℝ) := by
      have hfilt : (Ip ×ˢ Jp).filter (fun v => Nat.Coprime (v.1 * v.2) d) =
          (Ip.filter (fun r => Nat.Coprime r d)) ×ˢ Jp := by
        ext ⟨r, q⟩
        simp only [Finset.mem_filter, Finset.mem_product, Nat.coprime_mul_iff_left]
        constructor
        · rintro ⟨⟨hr, hq⟩, hc1, _⟩; exact ⟨⟨hr, hc1⟩, hq⟩
        · rintro ⟨⟨hr, hc1⟩, hq⟩; exact ⟨⟨hr, hq⟩, hc1, hq_cop d hd_supp q hq⟩
      have hcard : ((Ip ×ˢ Jp).filter (fun v => Nat.Coprime (v.1 * v.2) d)).card =
          (Ip.filter (fun r => Nat.Coprime r d)).card * Jp.card := by
        rw [hfilt, Finset.card_product]
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hcard
    rw [h1, h2]
    dsimp only [E]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  -- Step 2: Triangle inequality + Cauchy-Schwarz over (d, r) in (Dset x Ip).filter (Coprime r d).
  let Pairs := (Dset ×ˢ Ip).filter (fun p => Nat.Coprime p.2 p.1)
  have htri : ∑ d ∈ Dset, |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d| ≤
      ∑ p ∈ Pairs, |E p.1 p.2| := by
    have hrew : ∑ p ∈ Pairs, |E p.1 p.2| = ∑ d ∈ Dset, ∑ r ∈ Ip.filter (fun r => Nat.Coprime r d), |E d r| := by
      dsimp only [Pairs]
      rw [Finset.sum_filter (s := Dset ×ˢ Ip), Finset.sum_product]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_filter (s := Ip)]
    rw [hrew]
    apply Finset.sum_le_sum; intro d hd
    rw [hdisc_eq d hd]
    exact Finset.abs_sum_le_sum_abs _ _
  have hCS : (∑ p ∈ Pairs, |E p.1 p.2|) ^ 2 ≤ (Pairs.card : ℝ) * ∑ p ∈ Pairs, E p.1 p.2 ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Pairs (fun _ => (1 : ℝ)) (fun p => |E p.1 p.2|)
    simpa [sq_abs] using h1
  have hPairs_card : (Pairs.card : ℝ) ≤ ((D + 1 : ℕ) : ℝ) * (L : ℝ) := by
    have h1 : Pairs.card ≤ Dset.card * Ip.card :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])
    have hD_card : Dset.card ≤ D + 1 := by
      dsimp only [Dset]
      have hsub := Finset.card_filter_le (Finset.Icc D (2 * D)) (fun d => Odd d ∧ Squarefree d)
      rw [Nat.card_Icc] at hsub; omega
    have hI_card : Ip.card ≤ L := by
      have hsub := Finset.card_filter_le (Finset.Ioc R₁ R₂) Nat.Prime
      rw [Nat.card_Ioc] at hsub; exact hsub
    exact_mod_cast h1.trans (Nat.mul_le_mul hD_card hI_card)
  -- Step 3: Smoothly majorize sum_{p in Pairs} E(p.1, p.2)^2 by W_tot - 2 * V_tot + U_tot.
  have hsmooth_maj : ∑ p ∈ Pairs, E p.1 p.2 ^ 2 ≤ W_tot - 2 * V_tot + U_tot := by
    have hPairs_rew : ∑ p ∈ Pairs, E p.1 p.2 ^ 2 =
        ∑ d ∈ Dset, ∑ r ∈ Ip.filter (fun r => Nat.Coprime r d), E d r ^ 2 := by
      dsimp only [Pairs]; rw [Finset.sum_filter (s := Dset ×ˢ Ip), Finset.sum_product]
      apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_filter (s := Ip)]
    rw [hPairs_rew]
    have hDsub : Dset ⊆ Dsupp := by
      intro d hd
      obtain ⟨hIcc, hodd, _⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hIcc).1; omega,
        by have := (Finset.mem_Icc.mp hIcc).2; omega⟩, hodd⟩
    have hstep1 : ∑ d ∈ Dset, ∑ r ∈ Ip.filter (fun r => Nat.Coprime r d), E d r ^ 2 ≤
        ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) *
          ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
            bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * E d r ^ 2 := by
      calc ∑ d ∈ Dset, ∑ r ∈ Ip.filter (fun r => Nat.Coprime r d), E d r ^ 2
          = ∑ d ∈ Dset, bumpFun ((d : ℝ) / (D : ℝ)) *
              ∑ r ∈ Ip.filter (fun r => Nat.Coprime r d),
                bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * E d r ^ 2 := by
            apply Finset.sum_congr rfl; intro d hd
            have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
            have hd_bump : bumpFun ((d : ℝ) / (D : ℝ)) = 1 := by
              apply bumpFun_eq_one
              · rw [one_le_div (by positivity)]; exact_mod_cast hIcc.1
              · rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by omega : d ≤ 2 * D)
            rw [hd_bump, one_mul]
            apply Finset.sum_congr rfl; intro r hr
            have hr_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
            have hr_bump : bumpFun (((r : ℝ) - R₀) / (L : ℝ)) = 1 := by
              apply bumpFun_eq_one
              · rw [one_le_div (by positivity)]
                dsimp only [R₀, L]; have : (R₁ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_Ioc.1.le
                linarith
              · rw [div_le_iff₀ (by positivity)]
                dsimp only [R₀, L]
                have hcast : (R₂ : ℝ) = (R₁ : ℝ) + ((R₂ - R₁ : ℕ) : ℝ) := by
                  exact_mod_cast (Nat.add_sub_of_le hR.le).symm
                have hr_le : (r : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hr_Ioc.2
                linarith
            rw [hr_bump, one_mul]
        _ ≤ ∑ d ∈ Dset, bumpFun ((d : ℝ) / (D : ℝ)) *
              ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
                bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * E d r ^ 2 := by
            apply Finset.sum_le_sum; intro d _
            apply mul_le_mul_of_nonneg_left _ (bumpFun_nonneg _)
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _))
            intro r hr
            obtain ⟨hr_ip, hcop⟩ := Finset.mem_filter.mp hr
            have hr_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr_ip).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩
        _ ≤ ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) *
              ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
                bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * E d r ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hDsub (fun d _ _ =>
              mul_nonneg (bumpFun_nonneg _) (Finset.sum_nonneg fun r _ =>
                mul_nonneg (bumpFun_nonneg _) (sq_nonneg _)))
    -- Expand E(d, r)^2 = N(d, r)^2 - 2*(#Jp/phi(d))*N(d, r) + (#Jp/phi(d))^2 inside the smooth sum.
    have hexp : (∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) *
          ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
            bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * E d r ^ 2) =
        W_tot - 2 * V_tot + U_tot := by
      have hper_d : ∀ d ∈ Dsupp,
          (∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
            bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * E d r ^ 2) =
          (∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
            ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
              bumpFun (((r : ℝ) - R₀) / (L : ℝ))) -
          2 * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
            (∑ q₁ ∈ Jp, ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
              bumpFun (((r : ℝ) - R₀) / (L : ℝ))) +
          ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
            (∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
              bumpFun (((r : ℝ) - R₀) / (L : ℝ))) := by
        intro d hd
        have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        let : NeZero d := ⟨by omega⟩
        have hsq_exp : ∀ r : ℕ, bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * E d r ^ 2 =
            bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * N d r ^ 2 -
            2 * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) * (bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * N d r) +
            ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 * bumpFun (((r : ℝ) - R₀) / (L : ℝ)) := by
          intro r; dsimp only [E]; ring
        simp_rw [hsq_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1; congr 1
        · -- W term: sum_r w(r) N(d, r)^2 = sum_{q1, q2: q2 % d = q1 % d} sum_{r: r*q1 % d = 2 % d} w(r).
          have hN2 : ∀ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
              bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * N d r ^ 2 =
              ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
                if (r * q₁) % d = 2 % d then bumpFun (((r : ℝ) - R₀) / (L : ℝ)) else 0 := by
            intro r hr
            have hrcop : Nat.Coprime r d := (Finset.mem_filter.mp hr).2
            have hN_sum : N d r = ∑ q ∈ Jp, if (r * q) % d = 2 % d then (1 : ℝ) else 0 := by
              dsimp only [N]; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
            rw [hN_sum, sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q₁ _
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := Jp)]
            apply Finset.sum_congr rfl; intro q₂ _
            have hiff : ((r * q₁) % d = 2 % d ∧ (r * q₂) % d = 2 % d) ↔
                (q₂ % d = q₁ % d ∧ (r * q₁) % d = 2 % d) := by
              constructor
              · rintro ⟨h1, h2⟩
                refine ⟨?_, h1⟩
                have h1z : (r : ZMod d) * (q₁ : ZMod d) = (2 : ZMod d) := by
                  have h := (ZMod.natCast_eq_natCast_iff' (r * q₁) 2 d).mpr h1
                  simpa [Nat.cast_mul] using h
                have h2z : (r : ZMod d) * (q₂ : ZMod d) = (2 : ZMod d) := by
                  have h := (ZMod.natCast_eq_natCast_iff' (r * q₂) 2 d).mpr h2
                  simpa [Nat.cast_mul] using h
                have hu : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hrcop
                have heq : (q₂ : ZMod d) = (q₁ : ZMod d) := hu.mul_left_cancel (h2z.trans h1z.symm)
                exact (ZMod.natCast_eq_natCast_iff' q₂ q₁ d).mp heq
              · rintro ⟨hqm, h1⟩
                refine ⟨h1, ?_⟩
                rw [Nat.mul_mod, hqm, ← Nat.mul_mod]; exact h1
            by_cases h1 : (r * q₁) % d = 2 % d <;> by_cases h2 : q₂ % d = q₁ % d
            · have h3 : (r * q₂) % d = 2 % d := (hiff.mpr ⟨h2, h1⟩).2
              simp [h1, h2, h3]
            · have h3 : ¬ (r * q₂) % d = 2 % d := fun hh => h2 (hiff.mp ⟨h1, hh⟩).1
              simp [h1, h2, h3]
            · simp [h1, h2]
            · simp [h1, h2]
          rw [Finset.sum_congr rfl hN2, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q₁ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q₂ _
          rw [← Finset.sum_filter, Finset.filter_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext r; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hr_cop_of_mod d hd r q₁ h3, h3⟩⟩
        · -- V term: sum_r w(r) N(d, r) = sum_{q1} sum_{r: r*q1 % d = 2 % d} w(r).
          congr 1
          have hN1 : ∀ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
              bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * N d r =
              ∑ q₁ ∈ Jp, if (r * q₁) % d = 2 % d then bumpFun (((r : ℝ) - R₀) / (L : ℝ)) else 0 := by
            intro r _
            have hN_sum : N d r = ∑ q ∈ Jp, if (r * q) % d = 2 % d then (1 : ℝ) else 0 := by
              dsimp only [N]; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
            rw [hN_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q₁ _; split_ifs <;> simp
          rw [Finset.sum_congr rfl hN1, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q₁ _
          rw [← Finset.sum_filter, Finset.filter_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext r; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hr_cop_of_mod d hd r q₁ h3, h3⟩⟩
      calc ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) *
            ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
              bumpFun (((r : ℝ) - R₀) / (L : ℝ)) * E d r ^ 2
          = ∑ d ∈ Dsupp, (bumpFun ((d : ℝ) / (D : ℝ)) *
              (∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
                ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
                  bumpFun (((r : ℝ) - R₀) / (L : ℝ))) -
              2 * (bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
                (∑ q₁ ∈ Jp, ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
                  bumpFun (((r : ℝ) - R₀) / (L : ℝ)))) +
              bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
                (∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
                  bumpFun (((r : ℝ) - R₀) / (L : ℝ)))) := by
            apply Finset.sum_congr rfl; intro d hd
            rw [hper_d d hd]; ring
        _ = W_tot - 2 * V_tot + U_tot := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact hstep1.trans_eq hexp
  have hsum_nn : 0 ≤ ∑ d ∈ Dset, |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE2_nn : 0 ≤ ∑ p ∈ Pairs, E p.1 p.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ d ∈ Dset, |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d|) ^ 2
      ≤ (∑ p ∈ Pairs, |E p.1 p.2|) ^ 2 := pow_le_pow_left₀ hsum_nn htri 2
    _ ≤ (Pairs.card : ℝ) * ∑ p ∈ Pairs, E p.1 p.2 ^ 2 := hCS
    _ ≤ (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * (W_tot - 2 * V_tot + U_tot) :=
        mul_le_mul hPairs_card hsmooth_maj hE2_nn (by positivity)

/-- Dispersion h = 0 main term cancellation and Barban-Davenport-Halberstam bound via
3 dyadic blocks covering [D/2, 5*D/2]. -/
theorem dispersion_MT_bound
    (R₁ R₂ Q₁ Q₂ D F₀ : ℕ) (Msw : ℝ)
    (hD : 4 ≤ D) (_hR : R₁ < R₂) (hQ : Q₁ < Q₂)
    (hF₀ : 2 ≤ F₀) (hFD : 2 * F₀ ≤ D) (hQ_gt : 4 * D < Q₁)
    (hMsw0 : 0 ≤ Msw)
    (hsw : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, χ (q : ZMod f)‖ ≤ Msw) :
    let L := R₂ - R₁
    let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
    let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
    let c₀ : ℝ := (bumpHat 0).re
    let W_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) * c₀ *
      ∑ q₁ ∈ Jp, ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℝ)
    let V_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
      ((L : ℝ) / (d : ℝ)) * c₀ * (Jp.card : ℝ)
    let U_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
      ((L : ℝ) / (d : ℝ)) * c₀ * (Nat.totient d : ℝ)
    W_MT - 2 * V_MT + U_MT ≤
      6 * (L : ℝ) * (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) *
        (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
          ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
            (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
              8 * ((Q₂ - Q₁ : ℕ) : ℝ))) := by
  classical
  intro L Jp Dsupp c₀ W_MT V_MT U_MT
  obtain ⟨c_real, hc_lo, hc_hi, hc_eq⟩ := bumpHat_zero_real
  have hc0_eq : c₀ = c_real := by dsimp only [c₀]; rw [hc_eq, Complex.ofReal_re]
  have hc0_pos : 0 ≤ c₀ := by linarith
  have hc0_le2 : c₀ ≤ 2 := by linarith
  -- Exact algebraic cancellation at each d in Dsupp.
  have hvar_eq : ∀ d ∈ Dsupp,
      (∑ q₁ ∈ Jp, ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℝ)) -
      2 * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) * (Jp.card : ℝ) +
      ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (Nat.totient d : ℝ) =
      ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
        (((Jp.filter (fun q => q % d = a)).card : ℝ) - (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
    intro d hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_le : d ≤ 3 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hq_mod : ∀ q ∈ Jp, q % d ∈ (Finset.range d).filter (fun a => Nat.Coprime a d) := by
      intro q hq
      have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
      have hq_gt : Q₁ < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hcop : Nat.Coprime q d := hq_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos (by omega))
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt q (by omega)), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop.gcd_eq_one
    have hsum_cnt : ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
        ((Jp.filter (fun q => q % d = a)).card : ℝ) = (Jp.card : ℝ) := by
      have hnat : ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          (Jp.filter (fun q => q % d = a)).card = Jp.card := by
        rw [← Finset.card_eq_sum_card_fiberwise hq_mod]
      exact_mod_cast hnat
    have hsum_sq : ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
        ((Jp.filter (fun q => q % d = a)).card : ℝ) ^ 2 =
        ∑ q₁ ∈ Jp, ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℝ) := by
      have hnat : ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          (Jp.filter (fun q => q % d = a)).card ^ 2 =
          ∑ q₁ ∈ Jp, (Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card := by
        calc ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
              (Jp.filter (fun q => q % d = a)).card ^ 2
            = ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
                ∑ q₁ ∈ Jp.filter (fun q => q % d = a), (Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card := by
              apply Finset.sum_congr rfl; intro a _
              have hcongr : ∑ q₁ ∈ Jp.filter (fun q => q % d = a), (Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card =
                  ∑ _q₁ ∈ Jp.filter (fun q => q % d = a), (Jp.filter (fun q₂ => q₂ % d = a)).card :=
                Finset.sum_congr rfl fun q₁ hq₁ => by rw [(Finset.mem_filter.mp hq₁).2]
              rw [hcongr, Finset.sum_const, smul_eq_mul, sq]
          _ = ∑ q₁ ∈ Jp, (Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card :=
              Finset.sum_fiberwise_of_maps_to hq_mod _
      exact_mod_cast hnat
    have hcard_cop : (((Finset.range d).filter (fun a => Nat.Coprime a d)).card : ℝ) = (Nat.totient d : ℝ) := by
      have h1 : ((Finset.range d).filter (fun a => Nat.Coprime a d)).card = Nat.totient d := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext a; simp [Nat.coprime_comm]
      exact_mod_cast h1
    symm
    calc ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          (((Jp.filter (fun q => q % d = a)).card : ℝ) - (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2
        = ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            (((Jp.filter (fun q => q % d = a)).card : ℝ) ^ 2 -
              2 * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) * ((Jp.filter (fun q => q % d = a)).card : ℝ) +
              ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2) := by
          apply Finset.sum_congr rfl; intro a _; ring
      _ = (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            ((Jp.filter (fun q => q % d = a)).card : ℝ) ^ 2) -
          2 * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
            (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
              ((Jp.filter (fun q => q % d = a)).card : ℝ)) +
          (((Finset.range d).filter (fun a => Nat.Coprime a d)).card : ℝ) *
            ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [hsum_sq, hsum_cnt, hcard_cop]; ring
  -- Rewrite W_MT - 2 * V_MT + U_MT and bound bumpFun <= 1, c0 <= 2, restrict support to d >= D/2.
  let Var (d : ℕ) : ℝ :=
    (1 / (d : ℝ)) * ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
      (((Jp.filter (fun q => q % d = a)).card : ℝ) - (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2
  have hVar_nn : ∀ d, 0 ≤ Var d := fun d =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hMT_le : W_MT - 2 * V_MT + U_MT ≤ 2 * (L : ℝ) * ∑ d ∈ Finset.Icc (D / 2) (3 * D), Var d := by
    have hcomb : W_MT - 2 * V_MT + U_MT =
        (L : ℝ) * c₀ * ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * Var d := by
      dsimp only [W_MT, V_MT, U_MT]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hv := hvar_eq d hd
      dsimp only [Var]
      rw [← hv]
      ring
    rw [hcomb]
    have hsupp_cut : ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * Var d ≤
        ∑ d ∈ Finset.Icc (D / 2) (3 * D), Var d := by
      have hcut : ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * Var d =
          ∑ d ∈ Dsupp.filter (fun d => D / 2 ≤ d), bumpFun ((d : ℝ) / (D : ℝ)) * Var d := by
        rw [Finset.sum_filter (s := Dsupp)]
        apply Finset.sum_congr rfl; intro d _
        by_cases hge : D / 2 ≤ d
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
          have hle : (d : ℝ) / (D : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : 2 * d ≤ D := by omega
            exact_mod_cast (by linarith : d * 2 ≤ 1 * D)
          rw [bumpFun_eq_zero_of_le hle, zero_mul]
      rw [hcut]
      calc ∑ d ∈ Dsupp.filter (fun d => D / 2 ≤ d), bumpFun ((d : ℝ) / (D : ℝ)) * Var d
          ≤ ∑ d ∈ Dsupp.filter (fun d => D / 2 ≤ d), Var d := by
            apply Finset.sum_le_sum; intro d _
            exact mul_le_of_le_one_left (hVar_nn d) (bumpFun_le_one _)
        _ ≤ ∑ d ∈ Finset.Icc (D / 2) (3 * D), Var d := by
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hVar_nn d)
            intro d hd
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hd).2,
              (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).2⟩
    calc (L : ℝ) * c₀ * ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * Var d
        ≤ (L : ℝ) * 2 * ∑ d ∈ Finset.Icc (D / 2) (3 * D), Var d :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc0_le2 (Nat.cast_nonneg L)) hsupp_cut
            (Finset.sum_nonneg fun d _ => mul_nonneg (bumpFun_nonneg _) (hVar_nn d)) (by positivity)
      _ = 2 * (L : ℝ) * ∑ d ∈ Finset.Icc (D / 2) (3 * D), Var d := by ring
  -- Cover Icc (D/2) (3*D) by 3 dyadic blocks: [D/2, 2*(D/2)], [D, 2*D], [2*D, 4*D].
  have hcov : Finset.Icc (D / 2) (3 * D) ⊆
      Finset.Icc (D / 2) (2 * (D / 2)) ∪ (Finset.Icc D (2 * D) ∪ Finset.Icc (2 * D) (2 * (2 * D))) := by
    intro d hd
    have hIcc := Finset.mem_Icc.mp hd
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsum3 : ∑ d ∈ Finset.Icc (D / 2) (3 * D), Var d ≤
      (∑ d ∈ Finset.Icc (D / 2) (2 * (D / 2)), Var d) +
      (∑ d ∈ Finset.Icc D (2 * D), Var d) +
      (∑ d ∈ Finset.Icc (2 * D) (2 * (2 * D)), Var d) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun d _ _ => hVar_nn d)
    have h2u := Finset.sum_union_inter (s₁ := Finset.Icc (D / 2) (2 * (D / 2)))
      (s₂ := Finset.Icc D (2 * D) ∪ Finset.Icc (2 * D) (2 * (2 * D))) (f := Var)
    have h2i : 0 ≤ ∑ d ∈ Finset.Icc (D / 2) (2 * (D / 2)) ∩
        (Finset.Icc D (2 * D) ∪ Finset.Icc (2 * D) (2 * (2 * D))), Var d :=
      Finset.sum_nonneg fun d _ => hVar_nn d
    have h3u := Finset.sum_union_inter (s₁ := Finset.Icc D (2 * D))
      (s₂ := Finset.Icc (2 * D) (2 * (2 * D))) (f := Var)
    have h3i : 0 ≤ ∑ d ∈ Finset.Icc D (2 * D) ∩ Finset.Icc (2 * D) (2 * (2 * D)), Var d :=
      Finset.sum_nonneg fun d _ => hVar_nn d
    linarith
  -- Bound each of the 3 dyadic blocks via barban_davenport_halberstam_prime and dominate by the common RHS.
  let B_rhs : ℝ :=
    (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) *
      (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
        ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
          (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
            8 * ((Q₂ - Q₁ : ℕ) : ℝ)))
  have hdyad : ∀ D₁ : ℕ, D / 2 ≤ D₁ → D₁ ≤ 2 * D → ∑ d ∈ Finset.Icc D₁ (2 * D₁), Var d ≤ B_rhs := by
    intro D₁ hD1_lo hD1_hi
    have hD1_pos : 1 ≤ D₁ := by omega
    have hFD1 : F₀ ≤ 2 * D₁ := by omega
    have hQ1 : 2 * D₁ < Q₁ := by omega
    have hbdh := barban_davenport_halberstam_prime D₁ F₀ Q₁ Q₂ Msw hF₀ hFD1 hD1_pos hQ hQ1 hMsw0 hsw
    refine hbdh.trans ?_
    have h2D1_le : 2 * D₁ ≤ 4 * D := by omega
    have hlog_le : Real.log ((2 * D₁ : ℕ) : ℝ) ≤ Real.log ((4 * D : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2D1_le)
    have hlog_nn : 0 ≤ Real.log ((2 * D₁ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * D₁ by omega))
    have hlog2_le : ((Nat.log 2 (2 * D₁) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h2D1_le) 1
    have hD1_R : ((D / 2 : ℕ) : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD1_lo
    have hD2_pos : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D / 2 by omega)
    dsimp only [B_rhs]
    gcongr
  have h1 := hdyad (D / 2) le_rfl (by omega)
  have h2 := hdyad D (Nat.div_le_self D 2) (by omega)
  have h3 := hdyad (2 * D) (by omega) le_rfl
  calc W_MT - 2 * V_MT + U_MT
      ≤ 2 * (L : ℝ) * ∑ d ∈ Finset.Icc (D / 2) (3 * D), Var d := hMT_le
    _ ≤ 2 * (L : ℝ) * (3 * B_rhs) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 6 * (L : ℝ) * B_rhs := by ring
    _ = _ := by dsimp only [B_rhs]; ring

/-- U^{Err1} bound via Ramanujan sum bound (norm_ramanujan_sum_le) and Common.sum_gcd_Icc_le. -/
theorem dispersion_U_err1_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R₁ R₂ Q₁ Q₂ D H : ℕ) (R₀ : ℝ),
      4 ≤ D → R₁ < R₂ → 1 ≤ H →
      let L := R₂ - R₁
      let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
      let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
      let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
      ‖∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
          ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
        ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
          ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))‖ ≤
        C * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (H : ℝ) *
          (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
          (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) := by
  obtain ⟨Ch, hCh_pos, hCh⟩ := bumpHat_decay 0
  obtain ⟨Cτ, hCτ_pos, hCτ⟩ := tau_le_const_rpow (1 / 5000 : ℝ) (by norm_num)
  refine ⟨2000 * Ch * Cτ ^ 2, by positivity, ?_⟩
  intro R₁ R₂ Q₁ Q₂ D H R₀ hD _hR hH L Jp Dsupp Hset
  have hJp_le : (Jp.card : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Ioc Q₁ Q₂) Nat.Prime
    rw [Nat.card_Ioc] at h1; exact_mod_cast h1
  have hlog3D_nn : 0 ≤ Real.log ((3 * D : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D by omega))
  -- For each d in Dsupp with D/2 <= d, bound the d-coefficient and Ramanujan sum.
  have hd_cut : ∀ d ∈ Dsupp, d < D / 2 → bumpFun ((d : ℝ) / (D : ℝ)) = 0 := by
    intro d _ hlt
    apply bumpFun_eq_zero_of_le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show d * 2 ≤ 1 * D by omega)
  -- Swap h outside d and apply sum_gcd_Icc_le.
  have hswap :
      (∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
          ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
        ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
          ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))) =
      ∑ h ∈ Hset, ∑ d ∈ Dsupp,
        ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
          ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
        (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
          ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  have hram : ∀ (d : ℕ) (hd : 1 ≤ d) (h : ℤ),
      ‖∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))‖ ≤
        ((Nat.divisors d).card : ℝ) * (Nat.gcd h.natAbs d : ℝ) := by
    intro d hd h
    let : NeZero d := ⟨by omega⟩
    have hbij : ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) =
        ∑ x : (ZMod d)ˣ, eC (((h : ℝ) * ((x : ZMod d).val : ℝ)) / (d : ℝ)) := by
      symm
      refine Finset.sum_bij (fun x _ => (x : ZMod d).val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x _
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        exact (ZMod.isUnit_iff_coprime _ d).mp (by rw [ZMod.natCast_zmod_val]; exact x.isUnit)
      · intro x₁ _ x₂ _ heq
        apply Units.ext
        rw [← ZMod.natCast_zmod_val (x₁ : ZMod d), ← ZMod.natCast_zmod_val (x₂ : ZMod d), heq]
      · intro a ha
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hcop := (Finset.mem_filter.mp ha).2
        refine ⟨((ZMod.isUnit_iff_coprime a d).mpr hcop).unit, Finset.mem_univ _, ?_⟩
        simpa using ZMod.val_natCast_of_lt hlt
    rw [hbij]
    exact norm_ramanujan_sum_le d h
  have hper_h : ∀ h ∈ Hset,
      ‖∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
          ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
        (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
          ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)))‖ ≤
      1000 * Ch * Cτ ^ 2 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
        (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
        (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) := by
    intro h hh
    have hh_ne : h ≠ 0 := (Finset.mem_filter.mp hh).2
    have hh_pos : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hh_ne
    have hh_le : h.natAbs ≤ H := by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1; omega
    let K_d : ℝ := 108 * Ch * Cτ * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
      (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 3)
    have hpt : ∀ d ∈ Dsupp,
        ‖((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
            ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
          (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
            ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)))‖ ≤
        K_d * (Nat.gcd d h.natAbs : ℝ) := by
      intro d hd
      by_cases hlt : d < D / 2
      · rw [hd_cut d hd hlt]; simp; positivity
      have hd_ge : D / 2 ≤ d := by omega
      have hd_pos : 1 ≤ d := by omega
      have hd_le3 : d ≤ 3 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hd_geD3 : (D : ℝ) / 3 ≤ (d : ℝ) := by
        have h1 : D ≤ 3 * (D / 2) := by omega
        have h2 : (D : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast (h1.trans (Nat.mul_le_mul_left 3 hd_ge))
        linarith
      have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 3 / (D : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hdiv_phi : (d : ℝ) / (Nat.totient d : ℝ) ≤ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) := by
        have h1 := div_totient_le_two_log_add_one d hd_pos
        have h2 : Real.log (d : ℝ) ≤ Real.log ((3 * D : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hd_le3)
        linarith
      have hphi_inv : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ) := by
        have heq : (1 : ℝ) / (Nat.totient d : ℝ) = ((d : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
          field_simp [show (d : ℝ) ≠ 0 by positivity]
        rw [heq]
        calc ((d : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (d : ℝ))
            ≤ (2 * (Real.log ((3 * D : ℕ) : ℝ) + 1)) * (3 / (D : ℝ)) :=
              mul_le_mul hdiv_phi hd_inv (by positivity) (by positivity)
          _ = 6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ) := by ring
      have hcoef : bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 * ((L : ℝ) / (d : ℝ)) ≤
          108 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / ((D : ℝ) ^ 3) := by
        have h1 : ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ≤
            ((Q₂ - Q₁ : ℕ) : ℝ) * (6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul hJp_le hphi_inv (by positivity) (Nat.cast_nonneg _)
        have h2 : ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 ≤
            (((Q₂ - Q₁ : ℕ) : ℝ) * (6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (L : ℝ) / (d : ℝ) ≤ 3 * (L : ℝ) / (D : ℝ) := by
          rw [div_eq_mul_one_div, mul_comm (3 : ℝ), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hd_inv (Nat.cast_nonneg L)
        calc bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 * ((L : ℝ) / (d : ℝ))
            ≤ 1 * (((Q₂ - Q₁ : ℕ) : ℝ) * (6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ))) ^ 2 *
                (3 * (L : ℝ) / (D : ℝ)) := by
              apply mul_le_mul (mul_le_mul (bumpFun_le_one _) h2 (sq_nonneg _) (by norm_num)) h3
                (by positivity) (by positivity)
          _ = 108 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / ((D : ℝ) ^ 3) := by
              ring
      have hhat : ‖bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ))‖ ≤ Ch := by
        simpa using hCh ((h : ℝ) * (L : ℝ) / (d : ℝ))
      have htau : ((Nat.divisors d).card : ℝ) ≤ Cτ * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) :=
        (hCτ d hd_pos).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd_le3) (by norm_num)) hCτ_pos.le)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (bumpFun_nonneg _) (sq_nonneg _)) (by positivity)),
        norm_eC, mul_one]
      have hr := hram d hd_pos h
      rw [Nat.gcd_comm h.natAbs d] at hr
      refine (mul_le_mul hcoef
        (mul_le_mul hhat (hr.trans (mul_le_mul_of_nonneg_right htau (Nat.cast_nonneg _)))
          (norm_nonneg _) hCh_pos.le)
        (by positivity) (by positivity)).trans_eq (by dsimp only [K_d]; ring)
    have hsum_gcd : ∑ d ∈ Dsupp, (Nat.gcd d h.natAbs : ℝ) ≤
        ((3 * D : ℕ) : ℝ) * (Cτ * (H : ℝ) ^ (1 / 5000 : ℝ)) := by
      have hsub : Dsupp ⊆ Finset.Icc 1 (3 * D) := Finset.filter_subset _ _
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
        (sum_gcd_Icc_le (3 * D) h.natAbs hh_pos)
      have h2 : ((Nat.divisors h.natAbs).card : ℝ) ≤ Cτ * (H : ℝ) ^ (1 / 5000 : ℝ) :=
        (hCτ h.natAbs hh_pos).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hh_le) (by norm_num)) hCτ_pos.le)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [← Finset.mul_sum]
    have hDne : (D : ℝ) ≠ 0 := by positivity
    calc K_d * ∑ d ∈ Dsupp, (Nat.gcd d h.natAbs : ℝ)
        ≤ K_d * (((3 * D : ℕ) : ℝ) * (Cτ * (H : ℝ) ^ (1 / 5000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_gcd (by dsimp only [K_d]; positivity)
      _ = 324 * Ch * Cτ ^ 2 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
            (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
            (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) := by
          dsimp only [K_d]; push_cast; field_simp [hDne]; ring
      _ ≤ 1000 * Ch * Cτ ^ 2 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
            (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
            (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) := by
          set X0 := Ch * Cτ ^ 2 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
            (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
            (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2)
          have hX0 : 0 ≤ X0 := by dsimp only [X0]; positivity
          have hL1 : 324 * Ch * Cτ ^ 2 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
              (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
              (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) = 324 * X0 := by dsimp only [X0]; ring
          have hR1 : 1000 * Ch * Cτ ^ 2 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
              (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
              (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) = 1000 * X0 := by dsimp only [X0]; ring
          rw [hL1, hR1]; linarith
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := fun h hh =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (Hset.card : ℝ) * _
      ≤ (2 * (H : ℝ)) * _ := mul_le_mul_of_nonneg_right hH_card (by positivity)
    _ = 2000 * Ch * Cτ ^ 2 * (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (H : ℝ) *
          (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
          (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) := by ring

/-- Inner bound for fixed h in Hset and prime q1 in Jp along odd multiples d = m*(2*t+1) in [D/2, 3*D]. -/
private lemma smooth_d_kloosterman_ap_inner
    {C₀ C₁ C_lip : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC_lip : 0 < C_lip)
    (hwk_bd : ∀ α β u : ℝ, ‖weightKernel α β u‖ ≤ C₀)
    (hlip : ∀ α β u v : ℝ,
      ‖weightKernel α β v - weightKernel α β u‖ ≤ C_lip * (1 + |α| + |β|) * |v - u|)
    {D L H m Q₁ Q₂ : ℕ} {R₀ : ℝ} (p : Fin 2)
    (hD : 4 ≤ D) (hL : 1 ≤ L) (hH : 1 ≤ H) (hm : 1 ≤ m) (hm_odd : Odd m)
    (hQ : Q₁ < Q₂) (hQ_gt : 3 * D < Q₁) (h2H : 2 * H < Q₁) (h2m : 2 * m < Q₁) (hR₀ : 0 ≤ R₀)
    {h : ℤ} (hh_ne : h ≠ 0) (hh_abs : h.natAbs ≤ H)
    {q₁ : ℕ} (hq1_pr : q₁.Prime) (hq1_gt : Q₁ < q₁) (hq1_le : q₁ ≤ Q₂) :
    ‖∑ d ∈ (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ m ∣ d),
        (if p = 0 then (1 : ℂ) else ((1 / (d : ℝ) : ℝ) : ℂ)) *
          weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
          kloosPhase (2 * h) q₁ d‖ ≤
      700 * (C₀ + C₁ + C_lip + 1) * (if p = 0 then (1 : ℝ) else 1 / (D : ℝ)) *
        (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
        Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
  let Dmul := (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ m ∣ d)
  have hlogQ2_nn : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
  have hq1_pos : 1 ≤ q₁ := by omega
  let : NeZero q₁ := ⟨by omega⟩
  let α : ℝ := (h : ℝ) * (L : ℝ) / (D : ℝ)
  let β : ℝ := (h : ℝ) * R₀ / (D : ℝ)
  have hS_le : 1 + |α| + |β| ≤ 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by
    have hhR : |(h : ℝ)| ≤ (H : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hh_abs
    have hα_le : |α| ≤ (H : ℝ) * (L : ℝ) / (D : ℝ) := by
      dsimp only [α]; rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhR (Nat.cast_nonneg L)) (Nat.cast_nonneg D)
    have hβ_le : |β| ≤ (H : ℝ) * R₀ / (D : ℝ) := by
      dsimp only [β]; rw [abs_div, abs_mul, abs_of_nonneg hR₀,
        abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhR hR₀) (Nat.cast_nonneg D)
    have heq : (H : ℝ) * (L : ℝ) / (D : ℝ) + (H : ℝ) * R₀ / (D : ℝ) =
        (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by ring
    linarith
  -- Restrict Dmul to d >= D/2 (since weightKernel vanishes for d/D <= 1/2).
  have hDmul_cut : Dmul.filter (fun d => D / 2 ≤ d) =
      (Finset.Ioc (D / 2 - 1) (3 * D)).filter (fun d => d % (2 * m) = m) := by
    ext d
    simp only [Dmul, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hd1, hd3⟩, hodd, ⟨r, rfl⟩⟩, hge⟩
      have hr_odd : Odd r := by
        rcases Nat.even_or_odd r with ⟨k, hk⟩ | hr
        · exfalso
          have h2 : 2 ∣ m * r := ⟨m * k, by rw [hk]; ring⟩
          obtain ⟨c, hc⟩ := h2
          obtain ⟨j, hj⟩ := hodd
          omega
        · exact hr
      obtain ⟨t, rfl⟩ := hr_odd
      refine ⟨⟨by omega, hd3⟩, ?_⟩
      have : m * (2 * t + 1) = (2 * m) * t + m := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rintro ⟨⟨hlo, hhi⟩, hmod⟩
      have hdm := Nat.div_add_mod d (2 * m)
      rw [hmod] at hdm
      set t := d / (2 * m)
      have hd_eq : d = m * (2 * t + 1) := by linarith
      refine ⟨⟨⟨by omega, hhi⟩, ?_, ⟨2 * t + 1, hd_eq⟩⟩, by omega⟩
      rw [hd_eq]; exact hm_odd.mul ⟨t, rfl⟩
  have hcut_sum : ∑ d ∈ Dmul, (if p = 0 then (1 : ℂ) else ((1 / (d : ℝ) : ℝ) : ℂ)) *
        weightKernel α β ((d : ℝ) / (D : ℝ)) * kloosPhase (2 * h) q₁ d =
      ∑ d ∈ (Finset.Ioc (D / 2 - 1) (3 * D)).filter (fun d => d % (2 * m) = m),
        (if p = 0 then (1 : ℂ) else ((1 / (d : ℝ) : ℝ) : ℂ)) *
          weightKernel α β ((d : ℝ) / (D : ℝ)) * kloosPhase (2 * h) q₁ d := by
    rw [← hDmul_cut, Finset.sum_filter (s := Dmul)]
    apply Finset.sum_congr rfl; intro d _
    by_cases hge : D / 2 ≤ d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      have hle : (d : ℝ) / (D : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show d * 2 ≤ 1 * D by omega)
      rw [weightKernel_eq_zero_of_le hle]; simp
  change ‖∑ d ∈ Dmul, (if p = 0 then (1 : ℂ) else ((1 / (d : ℝ) : ℝ) : ℂ)) *
      weightKernel α β ((d : ℝ) / (D : ℝ)) * kloosPhase (2 * h) q₁ d‖ ≤ _
  rw [hcut_sum]
  rw [filter_Ioc_mod_eq_image_range (D / 2 - 1) (3 * D) (2 * m) m (by omega) (by omega)]
  set b₁ := apStart (D / 2 - 1) (2 * m) m
  set L_ap := apLen (D / 2 - 1) (3 * D) (2 * m) m
  rw [Finset.sum_image (fun t₁ _ t₂ _ heq => ap_map_inj (by omega) heq)]
  by_cases hL0 : L_ap = 0
  · rw [hL0, Finset.range_zero, Finset.sum_empty, norm_zero]
    split_ifs <;> positivity
  -- Every d_t = 2*m*t + b1 in range L_ap lies in [D/2, 3*D] and is coprime to prime q1 > 3*D.
  have hd_in : ∀ t ∈ Finset.range L_ap, D / 2 ≤ 2 * m * t + b₁ ∧ 2 * m * t + b₁ ≤ 3 * D := by
    intro t ht
    have hmem : 2 * m * t + b₁ ∈ (Finset.Ioc (D / 2 - 1) (3 * D)).filter (fun d => d % (2 * m) = m) := by
      rw [filter_Ioc_mod_eq_image_range (D / 2 - 1) (3 * D) (2 * m) m (by omega) (by omega)]
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1
    exact ⟨by omega, hIoc.2⟩
  have hd_cop : ∀ t ∈ Finset.range L_ap, Nat.Coprime (2 * m * t + b₁) q₁ := by
    intro t ht
    have ⟨hlo, hhi⟩ := hd_in t ht
    have hndvd : ¬ q₁ ∣ 2 * m * t + b₁ := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact (hq1_pr.coprime_iff_not_dvd.mpr hndvd).symm
  -- Apply Bezout reciprocity to prime q1.
  let W_ab (t : ℕ) : ℂ :=
    (if p = 0 then (1 : ℂ) else ((1 / ((2 * m * t + b₁ : ℕ) : ℝ) : ℝ) : ℂ)) *
      weightKernel α β (((2 * m * t + b₁ : ℕ) : ℝ) / (D : ℝ)) *
      eC (((2 * h : ℤ) : ℝ) / (((2 * m * t + b₁ : ℕ) : ℝ) * (q₁ : ℝ)))
  let F_os (t : ℕ) : ℂ := kloosPhase (-(2 * h)) (2 * m * t + b₁) q₁
  have hrew : ∑ t ∈ Finset.range L_ap,
        (if p = 0 then (1 : ℂ) else ((1 / ((2 * m * t + b₁ : ℕ) : ℝ) : ℝ) : ℂ)) *
          weightKernel α β (((2 * m * t + b₁ : ℕ) : ℝ) / (D : ℝ)) *
          kloosPhase (2 * h) q₁ (2 * m * t + b₁) =
      ∑ t ∈ Finset.range L_ap, W_ab t * F_os t := by
    apply Finset.sum_congr rfl; intro t ht
    have hpos : 1 ≤ 2 * m * t + b₁ := by have := (hd_in t ht).1; omega
    rw [kloosPhase_reciprocity hpos hq1_pos (hd_cop t ht) (2 * h)]
    dsimp only [W_ab, F_os]; ring
  rw [hrew]
  -- Prefix bound for F_os via incomplete_kloosterman_ap_bound mod prime q1.
  have hcop_2m : Nat.Coprime (2 * m) q₁ :=
    (hq1_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hgcd_2h : Nat.gcd (-(2 * h)).natAbs q₁ = 1 := by
    have habs : (-(2 * h)).natAbs = 2 * h.natAbs := by
      rw [Int.natAbs_neg, Int.natAbs_mul]; norm_num
    have hpos : 0 < (-(2 * h)).natAbs := by rw [habs]; have := Int.natAbs_pos.mpr hh_ne; omega
    have hlt : (-(2 * h)).natAbs < q₁ := by rw [habs]; omega
    exact (hq1_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm.gcd_eq_one
  have htau_q1 : (Nat.divisors q₁).card = 2 := by
    rw [hq1_pr.divisors]; exact Finset.card_pair hq1_pr.ne_one.symm
  have hLap_le : L_ap ≤ 3 * D := by
    have h1 := apLen_le (D / 2 - 1) (3 * D) (2 * m) m (by omega)
    have h2 : (3 * D - (D / 2 - 1)) / (2 * m) ≤ (3 * D) / 2 :=
      (Nat.div_le_div_right (by omega)).trans (Nat.div_le_div_left (by omega) (by norm_num))
    omega
  let M_pref : ℝ := 6 * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)
  have hpref : ∀ j : ℕ, j ≤ L_ap → ‖∑ t ∈ Finset.range j, F_os t‖ ≤ M_pref := by
    intro j hj
    have hF_eq : ∑ t ∈ Finset.range j, F_os t =
        ∑ t ∈ (Finset.range j).filter
            (fun t : ℕ => IsUnit ((((2 * m : ℕ) : ℤ) * (t : ℤ) + (b₁ : ℤ) : ℤ) : ZMod q₁)),
          eC ((0 : ℝ) * (t : ℝ)) *
            eC ((((-(2 * h) : ℤ) : ℝ) *
              ((((((2 * m : ℕ) : ℤ) * (t : ℤ) + (b₁ : ℤ) : ℤ) : ZMod q₁)⁻¹).val : ℝ)) / (q₁ : ℝ)) := by
      have hfilt : (Finset.range j).filter
          (fun t : ℕ => IsUnit ((((2 * m : ℕ) : ℤ) * (t : ℤ) + (b₁ : ℤ) : ℤ) : ZMod q₁)) = Finset.range j := by
        rw [Finset.filter_eq_self]; intro t ht
        have htL : t ∈ Finset.range L_ap := Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) hj)
        have hcast : ((((2 * m : ℕ) : ℤ) * (t : ℤ) + (b₁ : ℤ) : ℤ) : ZMod q₁) = ((2 * m * t + b₁ : ℕ) : ZMod q₁) := by
          push_cast; ring
        rw [hcast]; exact (ZMod.isUnit_iff_coprime _ q₁).mpr (hd_cop t htL)
      rw [hfilt]; apply Finset.sum_congr rfl; intro t _
      dsimp only [F_os]; rw [kloosPhase_eq_eC]
      have hcast : ((((2 * m : ℕ) : ℤ) * (t : ℤ) + (b₁ : ℤ) : ℤ) : ZMod q₁) = ((2 * m * t + b₁ : ℕ) : ZMod q₁) := by
        push_cast; ring
      rw [hcast]; simp [eC_zero]
    rw [hF_eq]
    have hkl := incomplete_kloosterman_ap_bound q₁ j (2 * m) (b₁ : ℤ) (-(2 * h)) 0 hcop_2m
    rw [htau_q1, hgcd_2h] at hkl
    simp only [Nat.cast_ofNat, Nat.cast_one] at hkl
    have hj_div : (j : ℝ) / (q₁ : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (show j ≤ q₁ by omega)
    have hsqrt_q1 : Real.sqrt (q₁ : ℝ) ≤ Real.sqrt (Q₂ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hq1_le)
    have hlog_q1 : Real.log (q₁ : ℝ) ≤ Real.log (Q₂ : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hq1_le)
    have hsqrtQ2_ge1 : (1 : ℝ) ≤ Real.sqrt (Q₂ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ Q₂ by omega))
    refine hkl.trans ?_
    rw [one_mul]
    have h1 : (j : ℝ) / (q₁ : ℝ) * 2 * 1 ≤ 2 := by linarith
    have h2 : 2 * Real.sqrt (q₁ : ℝ) * ((j : ℝ) / (q₁ : ℝ) + 2 * (Real.log (q₁ : ℝ) + 2)) ≤
        4 * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
      calc 2 * Real.sqrt (q₁ : ℝ) * ((j : ℝ) / (q₁ : ℝ) + 2 * (Real.log (q₁ : ℝ) + 2))
          ≤ 2 * Real.sqrt (Q₂ : ℝ) * (2 + 2 * (Real.log (Q₂ : ℝ) + 2)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_q1 (by norm_num))
              (by linarith) (by
                have : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hq1_pos)
                positivity) (by positivity)
        _ = 4 * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by ring
    have h3 : (2 : ℝ) ≤ 2 * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
      calc (2 : ℝ) = 2 * 1 * 1 := by ring
        _ ≤ 2 * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrtQ2_ge1 (by norm_num)) (by linarith)
              (by norm_num) (by positivity)
    dsimp only [M_pref]; linarith
  -- Total variation of W_ab on Finset.range L_ap.
  let sc : ℝ := if p = 0 then (1 : ℝ) else 1 / (D : ℝ)
  have hsc_nn : 0 ≤ sc := by dsimp only [sc]; split_ifs <;> positivity
  have hW_end : ‖W_ab (L_ap - 1)‖ ≤ 3 * C₀ * sc := by
    have ht_mem : L_ap - 1 ∈ Finset.range L_ap := Finset.mem_range.mpr (by omega)
    have ⟨hlo, _⟩ := hd_in (L_ap - 1) ht_mem
    have hd_end_pos : (0 : ℝ) < ((2 * m * (L_ap - 1) + b₁ : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * m * (L_ap - 1) + b₁ by omega)
    dsimp only [W_ab]
    rw [norm_mul, norm_mul, norm_eC, mul_one]
    have hwk := hwk_bd α β (((2 * m * (L_ap - 1) + b₁ : ℕ) : ℝ) / (D : ℝ))
    have hfac : ‖if p = 0 then (1 : ℂ) else ((1 / ((2 * m * (L_ap - 1) + b₁ : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ 3 * sc := by
      dsimp only [sc]
      split_ifs
      · norm_num
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd_end_pos)]
        have h1 : D ≤ 3 * (D / 2) := by omega
        have h2 : (D : ℝ) ≤ 3 * ((2 * m * (L_ap - 1) + b₁ : ℕ) : ℝ) := by
          exact_mod_cast (h1.trans (Nat.mul_le_mul_left 3 hlo))
        rw [mul_one_div, div_le_div_iff₀ hd_end_pos (by positivity)]
        linarith
    exact (mul_le_mul hfac hwk (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hW_var : ∑ t ∈ Finset.range (L_ap - 1), ‖W_ab (t + 1) - W_ab t‖ ≤
      110 * (C₀ + C₁ + C_lip + 1) * sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) := by
    have hstep : ∀ t ∈ Finset.range (L_ap - 1),
        ‖W_ab (t + 1) - W_ab t‖ ≤
          (3 * sc * (C_lip * (1 + |α| + |β|) + 3 * C₀) / (D : ℝ) +
            3 * sc * C₀ * (2 * Real.pi * (2 * (H : ℝ) / (q₁ : ℝ))) *
              (1 / ((2 * m * t + b₁ : ℕ) : ℝ) * (1 / ((2 * m * (t + 1) + b₁ : ℕ) : ℝ)))) *
          ((2 * m : ℕ) : ℝ) := by
      intro t ht
      have ht_lt : t < L_ap - 1 := Finset.mem_range.mp ht
      have ht0 : t ∈ Finset.range L_ap := Finset.mem_range.mpr (by omega)
      have ht1 : t + 1 ∈ Finset.range L_ap := Finset.mem_range.mpr (by omega)
      set d₀ := 2 * m * t + b₁
      set d₁ := 2 * m * (t + 1) + b₁
      have hd0_lo : D / 2 ≤ d₀ := (hd_in t ht0).1
      have hd1_lo : D / 2 ≤ d₁ := (hd_in (t + 1) ht1).1
      have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (show 0 < d₀ by omega)
      have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (show 0 < d₁ by omega)
      have hd0_ge : (D : ℝ) / 3 ≤ (d₀ : ℝ) := by
        have : D ≤ 3 * d₀ := by omega
        have : (D : ℝ) ≤ 3 * (d₀ : ℝ) := by exact_mod_cast this
        linarith
      have hd1_ge : (D : ℝ) / 3 ≤ (d₁ : ℝ) := by
        have : D ≤ 3 * d₁ := by omega
        have : (D : ℝ) ≤ 3 * (d₁ : ℝ) := by exact_mod_cast this
        linarith
      have hdiff_d : (d₁ : ℝ) - (d₀ : ℝ) = ((2 * m : ℕ) : ℝ) := by
        have : d₁ = d₀ + 2 * m := by dsimp only [d₀, d₁]; ring
        rw [this, Nat.cast_add]; ring
      let g (d : ℕ) : ℂ := if p = 0 then (1 : ℂ) else ((1 / (d : ℝ) : ℝ) : ℂ)
      let K (d : ℕ) : ℂ := weightKernel α β ((d : ℝ) / (D : ℝ))
      let E (d : ℕ) : ℂ := eC (((2 * h : ℤ) : ℝ) / ((d : ℝ) * (q₁ : ℝ)))
      have hid : W_ab (t + 1) - W_ab t =
          (g d₁ - g d₀) * K d₁ * E d₁ + g d₀ * (K d₁ - K d₀) * E d₁ + g d₀ * K d₀ * (E d₁ - E d₀) := by
        dsimp only [W_ab, g, K, E, d₀, d₁]; ring
      rw [hid]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      have hg0 : ‖g d₀‖ ≤ 3 * sc := by
        dsimp only [g, sc]; split_ifs
        · norm_num
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd0_pos),
            mul_one_div, div_le_div_iff₀ hd0_pos (by positivity)]
          linarith
      have hdg : ‖g d₁ - g d₀‖ ≤ 9 * sc * ((2 * m : ℕ) : ℝ) / (D : ℝ) := by
        dsimp only [g, sc]; split_ifs
        · simp; positivity
        · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have heq : 1 / (d₁ : ℝ) - 1 / (d₀ : ℝ) = -(((2 * m : ℕ) : ℝ) / ((d₀ : ℝ) * (d₁ : ℝ))) := by
            field_simp [hd0_pos.ne', hd1_pos.ne']; linarith [hdiff_d]
          rw [heq, abs_neg, abs_of_pos (div_pos (by positivity) (mul_pos hd0_pos hd1_pos))]
          have hden : (D : ℝ) ^ 2 / 9 ≤ (d₀ : ℝ) * (d₁ : ℝ) := by
            calc (D : ℝ) ^ 2 / 9 = ((D : ℝ) / 3) * ((D : ℝ) / 3) := by ring
              _ ≤ (d₀ : ℝ) * (d₁ : ℝ) := mul_le_mul hd0_ge hd1_ge (by positivity) (by positivity)
          calc ((2 * m : ℕ) : ℝ) / ((d₀ : ℝ) * (d₁ : ℝ))
              ≤ ((2 * m : ℕ) : ℝ) / ((D : ℝ) ^ 2 / 9) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
            _ = 9 * (1 / (D : ℝ)) * ((2 * m : ℕ) : ℝ) / (D : ℝ) := by field_simp [show (D : ℝ) ≠ 0 by positivity]
      have hK0 : ‖K d₀‖ ≤ C₀ := hwk_bd α β _
      have hK1 : ‖K d₁‖ ≤ C₀ := hwk_bd α β _
      have hdK : ‖K d₁ - K d₀‖ ≤ C_lip * (1 + |α| + |β|) * (((2 * m : ℕ) : ℝ) / (D : ℝ)) := by
        have h1 := hlip α β ((d₀ : ℝ) / (D : ℝ)) ((d₁ : ℝ) / (D : ℝ))
        have h2 : |(d₁ : ℝ) / (D : ℝ) - (d₀ : ℝ) / (D : ℝ)| = ((2 * m : ℕ) : ℝ) / (D : ℝ) := by
          rw [← sub_div, hdiff_d, abs_of_pos (by positivity)]
        rwa [h2] at h1
      have hdE : ‖E d₁ - E d₀‖ ≤ 2 * Real.pi * (2 * (H : ℝ) / (q₁ : ℝ)) *
          (1 / (d₀ : ℝ) * (1 / (d₁ : ℝ))) * ((2 * m : ℕ) : ℝ) := by
        have h1 := norm_eC_sub_le (((2 * h : ℤ) : ℝ) / ((d₀ : ℝ) * (q₁ : ℝ)))
          (((2 * h : ℤ) : ℝ) / ((d₁ : ℝ) * (q₁ : ℝ)))
        have h2 : |((2 * h : ℤ) : ℝ) / ((d₁ : ℝ) * (q₁ : ℝ)) - ((2 * h : ℤ) : ℝ) / ((d₀ : ℝ) * (q₁ : ℝ))| ≤
            (2 * (H : ℝ) / (q₁ : ℝ)) * (1 / (d₀ : ℝ) * (1 / (d₁ : ℝ))) * ((2 * m : ℕ) : ℝ) := by
          have heq : ((2 * h : ℤ) : ℝ) / ((d₁ : ℝ) * (q₁ : ℝ)) - ((2 * h : ℤ) : ℝ) / ((d₀ : ℝ) * (q₁ : ℝ)) =
              -((((2 * h : ℤ) : ℝ) / (q₁ : ℝ)) * (1 / (d₀ : ℝ) * (1 / (d₁ : ℝ))) * ((2 * m : ℕ) : ℝ)) := by
            field_simp [hd0_pos.ne', hd1_pos.ne', show (q₁ : ℝ) ≠ 0 by positivity]
            rw [← hdiff_d]; ring
          rw [heq, abs_neg, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q₁ : ℝ)),
            abs_of_pos (mul_pos (div_pos one_pos hd0_pos) (div_pos one_pos hd1_pos)),
            abs_of_pos (by positivity : (0 : ℝ) < ((2 * m : ℕ) : ℝ))]
          have habs2h : |((2 * h : ℤ) : ℝ)| ≤ 2 * (H : ℝ) := by
            push_cast
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hhR : |(h : ℝ)| ≤ (H : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hh_abs
            linarith
          gcongr
        calc ‖E d₁ - E d₀‖ ≤ 2 * Real.pi * _ := h1
          _ ≤ 2 * Real.pi * ((2 * (H : ℝ) / (q₁ : ℝ)) * (1 / (d₀ : ℝ) * (1 / (d₁ : ℝ))) * ((2 * m : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      have hpart1 : ‖(g d₁ - g d₀) * K d₁ * E d₁‖ ≤ 9 * sc * C₀ * ((2 * m : ℕ) : ℝ) / (D : ℝ) := by
        rw [norm_mul, norm_mul, norm_eC, mul_one]
        exact (mul_le_mul hdg hK1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hpart2 : ‖g d₀ * (K d₁ - K d₀) * E d₁‖ ≤
          3 * sc * C_lip * (1 + |α| + |β|) * ((2 * m : ℕ) : ℝ) / (D : ℝ) := by
        rw [norm_mul, norm_mul, norm_eC, mul_one]
        exact (mul_le_mul hg0 hdK (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hpart3 : ‖g d₀ * K d₀ * (E d₁ - E d₀)‖ ≤
          3 * sc * C₀ * (2 * Real.pi * (2 * (H : ℝ) / (q₁ : ℝ))) *
            (1 / (d₀ : ℝ) * (1 / (d₁ : ℝ))) * ((2 * m : ℕ) : ℝ) := by
        rw [norm_mul, norm_mul]
        exact (mul_le_mul (mul_le_mul hg0 hK0 (norm_nonneg _) (by positivity)) hdE
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hrhs_eq :
          (3 * sc * (C_lip * (1 + |α| + |β|) + 3 * C₀) / (D : ℝ) +
            3 * sc * C₀ * (2 * Real.pi * (2 * (H : ℝ) / (q₁ : ℝ))) *
              (1 / (d₀ : ℝ) * (1 / (d₁ : ℝ)))) * ((2 * m : ℕ) : ℝ) =
          9 * sc * C₀ * ((2 * m : ℕ) : ℝ) / (D : ℝ) +
          3 * sc * C_lip * (1 + |α| + |β|) * ((2 * m : ℕ) : ℝ) / (D : ℝ) +
          3 * sc * C₀ * (2 * Real.pi * (2 * (H : ℝ) / (q₁ : ℝ))) *
            (1 / (d₀ : ℝ) * (1 / (d₁ : ℝ))) * ((2 * m : ℕ) : ℝ) := by ring
      linarith
    have hspan : ((L_ap - 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ≤ 3 * (D : ℝ) := by
      have ht_mem : L_ap - 1 ∈ Finset.range L_ap := Finset.mem_range.mpr (by omega)
      have hhi := (hd_in (L_ap - 1) ht_mem).2
      have : (L_ap - 1) * (2 * m) ≤ 3 * D := by nlinarith
      exact_mod_cast this
    have htel_step : ∀ t ∈ Finset.range (L_ap - 1),
        ‖W_ab (t + 1) - W_ab t‖ ≤
          (3 * sc * (C_lip * (1 + |α| + |β|) + 3 * C₀) / (D : ℝ)) * ((2 * m : ℕ) : ℝ) +
          (24 * sc * C₀) * (1 / ((2 * m * t + b₁ : ℕ) : ℝ) - 1 / ((2 * m * (t + 1) + b₁ : ℕ) : ℝ)) := by
      intro t ht
      have ht_lt : t < L_ap - 1 := Finset.mem_range.mp ht
      have hd0_pos : (0 : ℝ) < ((2 * m * t + b₁ : ℕ) : ℝ) := by
        have := (hd_in t (Finset.mem_range.mpr (by omega))).1
        exact_mod_cast (show 0 < 2 * m * t + b₁ by omega)
      have hd1_pos : (0 : ℝ) < ((2 * m * (t + 1) + b₁ : ℕ) : ℝ) := by
        have := (hd_in (t + 1) (Finset.mem_range.mpr (by omega))).1
        exact_mod_cast (show 0 < 2 * m * (t + 1) + b₁ by omega)
      have hdiff_inv : (1 / ((2 * m * t + b₁ : ℕ) : ℝ) * (1 / ((2 * m * (t + 1) + b₁ : ℕ) : ℝ))) * ((2 * m : ℕ) : ℝ) =
          1 / ((2 * m * t + b₁ : ℕ) : ℝ) - 1 / ((2 * m * (t + 1) + b₁ : ℕ) : ℝ) := by
        have hd_eq : ((2 * m * (t + 1) + b₁ : ℕ) : ℝ) - ((2 * m * t + b₁ : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by
          push_cast; ring
        field_simp [hd0_pos.ne', hd1_pos.ne']; linarith
      have hsub_nn : 0 ≤ 1 / ((2 * m * t + b₁ : ℕ) : ℝ) - 1 / ((2 * m * (t + 1) + b₁ : ℕ) : ℝ) := by
        rw [← hdiff_inv]; positivity
      have hq_ge : (2 * (H : ℝ)) / (q₁ : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (show 2 * H ≤ q₁ by omega)
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      have hcoef_le : 3 * sc * C₀ * (2 * Real.pi * (2 * (H : ℝ) / (q₁ : ℝ))) ≤ 24 * sc * C₀ := by
        calc 3 * sc * C₀ * (2 * Real.pi * (2 * (H : ℝ) / (q₁ : ℝ)))
            ≤ 3 * sc * C₀ * (2 * 4 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hq_ge (by positivity) (by norm_num)) (by positivity)
          _ = 24 * sc * C₀ := by ring
      refine (hstep t ht).trans ?_
      rw [add_mul, mul_assoc (3 * sc * C₀ * (2 * Real.pi * (2 * (H : ℝ) / (q₁ : ℝ)))), hdiff_inv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef_le hsub_nn)
    refine (Finset.sum_le_sum htel_step).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun t => 1 / ((2 * m * t + b₁ : ℕ) : ℝ)) (L_ap - 1)]
    have htel_le : 1 / ((2 * m * 0 + b₁ : ℕ) : ℝ) - 1 / ((2 * m * (L_ap - 1) + b₁ : ℕ) : ℝ) ≤ 1 := by
      have hd00_pos : (0 : ℝ) < ((2 * m * 0 + b₁ : ℕ) : ℝ) := by
        have := (hd_in 0 (Finset.mem_range.mpr (by omega))).1
        exact_mod_cast (show 0 < 2 * m * 0 + b₁ by omega)
      have h1 : 1 / ((2 * m * 0 + b₁ : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hd00_pos]
        exact_mod_cast (show 1 ≤ 2 * m * 0 + b₁ by have := (hd_in 0 (Finset.mem_range.mpr (by omega))).1; omega)
      have h2 : 0 ≤ 1 / ((2 * m * (L_ap - 1) + b₁ : ℕ) : ℝ) := by positivity
      linarith
    have hS1 : (1 : ℝ) ≤ 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by
      have : 0 ≤ (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by positivity
      linarith
    have hDne : (D : ℝ) ≠ 0 := by positivity
    have hfirst : ((L_ap - 1 : ℕ) : ℝ) * ((3 * sc * (C_lip * (1 + |α| + |β|) + 3 * C₀) / (D : ℝ)) * ((2 * m : ℕ) : ℝ)) ≤
        9 * sc * (C_lip + 3 * C₀) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) := by
      have h1 : ((L_ap - 1 : ℕ) : ℝ) * ((3 * sc * (C_lip * (1 + |α| + |β|) + 3 * C₀) / (D : ℝ)) * ((2 * m : ℕ) : ℝ)) =
          (3 * sc * (C_lip * (1 + |α| + |β|) + 3 * C₀) / (D : ℝ)) * (((L_ap - 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ)) := by
        ring
      rw [h1]
      calc _ ≤ (3 * sc * (C_lip * (1 + |α| + |β|) + 3 * C₀) / (D : ℝ)) * (3 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hspan (by positivity)
        _ = 9 * sc * (C_lip * (1 + |α| + |β|) + 3 * C₀) := by field_simp [hDne]; ring
        _ ≤ 9 * sc * ((C_lip + 3 * C₀) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hC0 : 3 * C₀ ≤ 3 * C₀ * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) :=
              le_mul_of_one_le_right (by positivity) hS1
            have hCl : C_lip * (1 + |α| + |β|) ≤ C_lip * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) :=
              mul_le_mul_of_nonneg_left hS_le hC_lip.le
            linarith
        _ = _ := by ring
    have hsecond : 24 * sc * C₀ * (1 / ((2 * m * 0 + b₁ : ℕ) : ℝ) - 1 / ((2 * m * (L_ap - 1) + b₁ : ℕ) : ℝ)) ≤
        24 * sc * C₀ * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) := by
      calc 24 * sc * C₀ * _ ≤ 24 * sc * C₀ * 1 := mul_le_mul_of_nonneg_left htel_le (by positivity)
        _ ≤ 24 * sc * C₀ * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hS1 (by positivity)
    have hcomb : 9 * sc * (C_lip + 3 * C₀) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) +
          24 * sc * C₀ * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ≤
        110 * (C₀ + C₁ + C_lip + 1) * sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) := by
      have hcoef_le : 9 * (C_lip + 3 * C₀) + 24 * C₀ ≤ 110 * (C₀ + C₁ + C_lip + 1) := by linarith
      have hfactor_nn : 0 ≤ sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcoef_le hfactor_nn
      linarith
    linarith
  -- Abel summation
  have habel := abel_range_norm_le L_ap F_os W_ab (by dsimp only [M_pref]; positivity) hpref
  rw [ite_eq_right_of_eq_false _ _ (eq_false hL0)] at habel
  have hS1 : (1 : ℝ) ≤ 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by
    have : 0 ≤ (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by positivity
    linarith
  have hW_end' : ‖W_ab (L_ap - 1)‖ ≤ 3 * C₀ * sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) :=
    hW_end.trans (le_mul_of_one_le_right (by positivity) hS1)
  have htot_coef : 6 * (3 * C₀ + 110 * (C₀ + C₁ + C_lip + 1)) ≤ 700 * (C₀ + C₁ + C_lip + 1) := by linarith
  have hfac_nn : 0 ≤ sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
      Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by positivity
  calc ‖∑ t ∈ Finset.range L_ap, W_ab t * F_os t‖
      ≤ (‖W_ab (L_ap - 1)‖ + ∑ t ∈ Finset.range (L_ap - 1), ‖W_ab (t + 1) - W_ab t‖) * M_pref := habel
    _ ≤ (3 * C₀ * sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) +
          110 * (C₀ + C₁ + C_lip + 1) * sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ))) * M_pref :=
        mul_le_mul_of_nonneg_right (add_le_add hW_end' hW_var) (by dsimp only [M_pref]; positivity)
    _ = (6 * (3 * C₀ + 110 * (C₀ + C₁ + C_lip + 1))) *
          (sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) := by
        dsimp only [M_pref]; ring
    _ ≤ (700 * (C₀ + C₁ + C_lip + 1)) *
          (sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_right htot_coef hfac_nn
    _ = 700 * (C₀ + C₁ + C_lip + 1) * sc * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
          Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by ring

/-- Smooth-in-d Kloosterman sum bound along odd multiples d = m * (2 * t + 1) in [D/2, 3*D],
weighted by either weightKernel(h*L/D, h*R0/D, d/D) (p = 0) or weightKernel(...)/d (p = 1).
Covers both W^{Err1, diag} (m = 1, p = 0) and V^{Err1} (m = rad(e), p = 1). -/
theorem smooth_d_kloosterman_ap_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D L H m Q₁ Q₂ : ℕ) (R₀ : ℝ) (p : Fin 2),
      4 ≤ D → 1 ≤ L → 1 ≤ H → 1 ≤ m → Odd m →
      Q₁ < Q₂ → 3 * D < Q₁ → 2 * H < Q₁ → 2 * m < Q₁ → 0 ≤ R₀ →
      ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        ∑ q₁ ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime,
          ∑ d ∈ ((Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ m ∣ d)),
            (if p = 0 then (1 : ℂ) else ((1 / (d : ℝ) : ℝ) : ℂ)) *
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
              kloosPhase (2 * h) q₁ d‖ ≤
      C * (if p = 0 then (1 : ℝ) else 1 / (D : ℝ)) *
        (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
        (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
  obtain ⟨C₀, C₁, _, hC₀, hC₁, _, hwk_bd⟩ := weightKernel_deriv_bounds
  obtain ⟨C_lip, hC_lip, hlip⟩ := weightKernel_lipschitz
  let C_tot : ℝ := 2000 * (C₀ + C₁ + C_lip + 1)
  refine ⟨C_tot, by positivity, ?_⟩
  intro D L H m Q₁ Q₂ R₀ p hD hL hH hm hm_odd hQ hQ_gt h2H h2m hR₀
  let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
  have hlogQ2_nn : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := fun h hh =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc
  have hJp_card : (Jp.card : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Ioc Q₁ Q₂) Nat.Prime
    rw [Nat.card_Ioc] at h1; exact_mod_cast h1
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => norm_sum_le _ _)).trans ?_
  calc ∑ h ∈ Hset, ∑ q₁ ∈ Jp, _
      ≤ ∑ _h ∈ Hset, ∑ _q₁ ∈ Jp,
          (700 * (C₀ + C₁ + C_lip + 1) * (if p = 0 then (1 : ℝ) else 1 / (D : ℝ)) *
            (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
            Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) := by
        refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun q₁ hq₁ => ?_
        exact smooth_d_kloosterman_ap_inner hC₀ hC₁ hC_lip (fun α β u => (hwk_bd α β u).1) hlip p
          hD hL hH hm hm_odd hQ hQ_gt h2H h2m hR₀
          (Finset.mem_filter.mp hh).2
          (by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1; omega)
          (Finset.mem_filter.mp hq₁).2
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).2
    _ = (Hset.card : ℝ) * (Jp.card : ℝ) *
          (700 * (C₀ + C₁ + C_lip + 1) * (if p = 0 then (1 : ℝ) else 1 / (D : ℝ)) *
            (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
            Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * (H : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (700 * (C₀ + C₁ + C_lip + 1) * (if p = 0 then (1 : ℝ) else 1 / (D : ℝ)) *
            (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
            Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul hH_card hJp_card (Nat.cast_nonneg _) (by positivity))
          (by split_ifs <;> positivity)
    _ ≤ C_tot * (if p = 0 then (1 : ℝ) else 1 / (D : ℝ)) *
          (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
          (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
        dsimp only [C_tot]
        have hnn : 0 ≤ (C₀ + C₁ + C_lip + 1) * (if p = 0 then (1 : ℝ) else 1 / (D : ℝ)) *
            (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
            (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
          split_ifs <;> positivity
        linarith

end SwitchSqrt
