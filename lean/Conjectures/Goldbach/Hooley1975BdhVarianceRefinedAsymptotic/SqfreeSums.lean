import Mathlib
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TotientSums

/-!
# Refined Squarefree Weight Sums for Hooley (1975)

Establishes Euler-constant and power-saving asymptotics for sums of `sqfreeWeight`
and `harmonic` via a multiplicative convolution decomposition and elementary
summation by parts.
-/

namespace Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
noncomputable section

open Finset Filter
open scoped BigOperators Classical Topology
open Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

/-! ### General Elementary Helpers -/

private lemma sum_Ioc_sub_prev (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Ioc a b, (f (d - 1) - f d) = f a - f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      simp
    · have hab' : a ≤ b := by omega
      have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [hIoc, Finset.sum_insert (by simp), ih hab']
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_Ioc_eq_sub_Icc (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Ioc a b, f d =
      (∑ d ∈ Finset.Icc 1 b, f d) - (∑ d ∈ Finset.Icc 1 a, f d) := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have := (Finset.mem_Icc.mp h1).2
    have := (Finset.mem_Ioc.mp h2).1
    omega
  have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext d
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma sum_Icc_sub_prev (d : ℕ) (hd : 1 ≤ d) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 d, f k) - (∑ k ∈ Finset.Icc 1 (d - 1), f k) = f d := by
  have hsub : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : d ∉ Finset.Icc 1 (d - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsub, Finset.sum_insert hnot]
  ring

private lemma cauchy_limit_bound {f r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ m n : ℕ, 1 ≤ m → m ≤ n → |f n - f m| ≤ r m) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
      ∀ m : ℕ, 1 ≤ m → |f m - limUnder atTop f| ≤ r m := by
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hr) (ε / 2) (half_pos hε)
    let N := max N0 1
    refine ⟨N, fun m hm n hn => ?_⟩
    have hN1 : 1 ≤ N := le_max_right N0 1
    have hrN : r N < ε / 2 := by
      have h1 := hN0 N (le_max_left N0 1)
      rw [Real.dist_eq, sub_zero] at h1
      exact (le_abs_self (r N)).trans_lt h1
    have hfm : |f m - f N| ≤ r N := hbound N m hN1 hm
    have hfn : |f n - f N| ≤ r N := hbound N n hN1 hn
    rw [Real.dist_eq]
    have htri : |f m - f n| ≤ |f m - f N| + |f n - f N| := by
      have heq : f m - f n = (f m - f N) - (f n - f N) := by ring
      rw [heq]
      exact abs_sub (f m - f N) (f n - f N)
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_eq : limUnder atTop f = L := hL.limUnder_eq
  rw [hL_eq]
  refine ⟨hL, fun m hm => ?_⟩
  have htend : Tendsto (fun n : ℕ => |f m - f n|) atTop (𝓝 |f m - L|) :=
    ((tendsto_const_nhds.sub hL).abs)
  refine le_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  refine ⟨m, fun n hn => ?_⟩
  rw [abs_sub_comm]
  exact hbound m n hm hn

private lemma rpow_neg_step {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) :
    α * (b - a) * b ^ (-(1 + α)) ≤ a ^ (-α) - b ^ (-α) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlog : (b - a) / b ≤ Real.log (b / a) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : Real.log (a / b) = -Real.log (b / a) := by
      rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
      ring
    have h3 : a / b - 1 = -((b - a) / b) := by
      field_simp
      ring
    linarith
  have hexp : 1 + α * ((b - a) / b) ≤ (b / a) ^ α := by
    have h1 : α * ((b - a) / b) ≤ α * Real.log (b / a) :=
      mul_le_mul_of_nonneg_left hlog hα.le
    have h2 := Real.add_one_le_exp (α * Real.log (b / a))
    have h3 : Real.exp (α * Real.log (b / a)) = (b / a) ^ α := by
      rw [Real.rpow_def_of_pos (div_pos hb ha), mul_comm]
    linarith
  have hba : (b / a) ^ α * b ^ (-α) = a ^ (-α) := by
    rw [Real.div_rpow hb.le ha.le, Real.rpow_neg hb.le, Real.rpow_neg ha.le]
    have hbα : b ^ α ≠ 0 := (Real.rpow_pos_of_pos hb α).ne'
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hb.le (-α))
  rw [hba] at hmul
  have hrpow : b ^ (-α) / b = b ^ (-(1 + α)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one b, ← Real.rpow_add hb]
    congr 1
    ring
  have hrew : (1 + α * ((b - a) / b)) * b ^ (-α) =
      b ^ (-α) + α * (b - a) * b ^ (-(1 + α)) := by
    rw [← hrpow]
    ring
  linarith

private lemma sum_Ioc_rpow_neg_le (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) {α : ℝ} (hα : 0 < α) :
    ∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(1 + α)) ≤ (1 / α) * (M : ℝ) ^ (-α) := by
  have hterm : ∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(1 + α)) ≤
      ∑ d ∈ Finset.Ioc M N,
        (1 / α) * (((d - 1 : ℕ) : ℝ) ^ (-α) - (d : ℝ) ^ (-α)) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hdM : M < d := (Finset.mem_Ioc.mp hd).1
    have hd2 : 2 ≤ d := by omega
    have hdm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : d - 1 ≤ d)
    have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    have hstep := rpow_neg_step hdm hle hα
    rw [hsub, mul_one] at hstep
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα, mul_comm]
    exact hstep
  calc ∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(1 + α))
      ≤ ∑ d ∈ Finset.Ioc M N,
          (1 / α) * (((d - 1 : ℕ) : ℝ) ^ (-α) - (d : ℝ) ^ (-α)) := hterm
    _ = (1 / α) * ∑ d ∈ Finset.Ioc M N,
          (((d - 1 : ℕ) : ℝ) ^ (-α) - (d : ℝ) ^ (-α)) := by
        rw [← Finset.mul_sum]
    _ = (1 / α) * ((M : ℝ) ^ (-α) - (N : ℝ) ^ (-α)) := by
        rw [sum_Ioc_sub_prev M N hMN (fun n : ℕ => (n : ℝ) ^ (-α))]
    _ ≤ (1 / α) * (M : ℝ) ^ (-α) := by
        have hN : (0 : ℝ) ≤ (N : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg N) (-α)
        have hαi : (0 : ℝ) ≤ 1 / α := by positivity
        nlinarith

private lemma tendsto_nat_rpow_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

/-! ### Euler-Mascheroni Constant and Harmonic Asymptotic -/

def eulerGammaConst : ℝ :=
  limUnder atTop (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ))

theorem harmonic_sub_log_asymp (k : ℕ) (hk : 1 ≤ k) :
    |(harmonic k : ℝ) - (Real.log (k : ℝ) + eulerGammaConst)| ≤ 1 / (k : ℝ) := by
  have hmain := cauchy_limit_bound (f := fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ))
    (r := fun n : ℕ => (1 : ℝ) / (n : ℝ))
    tendsto_one_div_atTop_nhds_zero_nat
    (fun m n hm hmn => by
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hm.trans hmn)
      have hlog : Real.log ((n : ℝ) / (m : ℝ)) = Real.log (n : ℝ) - Real.log (m : ℝ) :=
        Real.log_div hnpos.ne' hmpos.ne'
      have hbd := harmonic_sub_log_bound hm hmn
      rw [hlog] at hbd
      have heq : (harmonic n : ℝ) - Real.log (n : ℝ) - ((harmonic m : ℝ) - Real.log (m : ℝ)) =
          (harmonic n : ℝ) - (harmonic m : ℝ) - (Real.log (n : ℝ) - Real.log (m : ℝ)) := by ring
      rw [heq]
      exact hbd)
  have hkbd := hmain.2 k hk
  have heq : (harmonic k : ℝ) - (Real.log (k : ℝ) + eulerGammaConst) =
      (harmonic k : ℝ) - Real.log (k : ℝ) - eulerGammaConst := by ring
  rw [heq]
  exact hkbd

/-! ### Multiplicative Convolution Decomposition for `d * sqfreeWeight d` -/

private def hCorr (a : ℕ) : ℝ :=
  if a = 0 then 0
  else ∏ p ∈ a.primeFactors,
    if a.factorization p = 1 then (1 : ℝ) / ((p : ℝ) - 1)
    else if a.factorization p = 2 then -((p : ℝ) / ((p : ℝ) - 1))
    else 0

private lemma hCorr_zero : hCorr 0 = 0 := by
  simp [hCorr]

private lemma hCorr_one : hCorr 1 = 1 := by
  simp [hCorr]

private lemma hCorr_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    hCorr (p ^ k) =
      if k = 1 then (1 : ℝ) / ((p : ℝ) - 1)
      else if k = 2 then -((p : ℝ) / ((p : ℝ) - 1))
      else 0 := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  unfold hCorr
  rw [ite_eq_right hne, Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

private lemma hCorr_mul {u v : ℕ} (huv : u.Coprime v) :
    hCorr (u * v) = hCorr u * hCorr v := by
  by_cases hu : u = 0
  · subst hu; simp [hCorr_zero]
  by_cases hv : v = 0
  · subst hv; simp [hCorr_zero]
  have huv0 : u * v ≠ 0 := mul_ne_zero hu hv
  unfold hCorr
  rw [ite_eq_right huv0, ite_eq_right hu, ite_eq_right hv, Nat.primeFactors_mul hu hv,
    Finset.prod_union huv.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpv : p ∉ v.primeFactors := Finset.disjoint_left.mp huv.disjoint_primeFactors hp
    have hvf : v.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hpv
    rw [Nat.factorization_mul hu hv, Finsupp.add_apply, hvf, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpu : p ∉ u.primeFactors := Finset.disjoint_right.mp huv.disjoint_primeFactors hp
    have huf : u.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hpu
    rw [Nat.factorization_mul hu hv, Finsupp.add_apply, huf, zero_add]

private lemma hCorr_prod_prime_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℕ) :
    hCorr (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, hCorr (p ^ e p) := by
  induction s using Finset.induction_on with
  | empty => simp [hCorr_one]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hpPrime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hsPrime : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : (p ^ e p).Coprime (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((Nat.coprime_primes hpPrime (hsPrime q hq)).mpr hne).pow (e p) (e q)
    rw [hCorr_mul hcop, ih hsPrime]

private lemma sum_divisors_hCorr (d : ℕ) (hd : 1 ≤ d) :
    ∑ a ∈ d.divisors, hCorr a = (d : ℝ) * sqfreeWeight d := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [hCorr_one, sqfreeWeight_one]
  | prime_pow p k hp hk =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    change ∑ i ∈ Finset.range (k + 1), hCorr (p ^ i) = ((p ^ k : ℕ) : ℝ) * sqfreeWeight (p ^ k)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    by_cases hk1 : k = 1
    · subst hk1
      have hpair : Finset.range 2 = {0, 1} := by decide
      rw [hpair, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hCorr_one,
        show hCorr p = hCorr (p ^ 1) by rw [pow_one], hCorr_prime_pow hp (le_refl 1)]
      simp only [ite_true]
      rw [sqfreeWeight, ite_eq_left hp.squarefree, Nat.totient_prime hp,
        Nat.cast_sub hp.one_le, Nat.cast_one]
      field_simp
      ring
    · have hk2 : 2 ≤ k := by omega
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact Finset.mem_range.mpr (by omega)
      have hsum : ∑ i ∈ Finset.range (k + 1), hCorr (p ^ i) =
          hCorr (p ^ 0) + hCorr (p ^ 1) + hCorr (p ^ 2) := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
          ring
        · intro i _ hni
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
          have hi3 : 3 ≤ i := by omega
          rw [hCorr_prime_pow hp (by omega)]
          simp [show i ≠ 1 by omega, show i ≠ 2 by omega]
      rw [hsum, pow_zero, hCorr_one, hCorr_prime_pow hp (le_refl 1),
        hCorr_prime_pow hp (by omega : 1 ≤ 2)]
      have hnsq : ¬ Squarefree (p ^ k) := by
        intro hsq
        have hdvd : p * p ∣ p ^ k := by
          rw [← sq]
          exact pow_dvd_pow p hk2
        exact hp.not_isUnit (hsq p hdvd)
      rw [sqfreeWeight, ite_eq_right hnsq, mul_zero]
      norm_num
      field_simp
      ring
  | coprime u v hu hv huv iu iv =>
    have hbij : ∑ a ∈ (u * v).divisors, hCorr a =
        ∑ p ∈ u.divisors ×ˢ v.divisors, hCorr (p.1 * p.2) := by
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        exact Nat.mem_divisors.mpr
          ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb),
           (Nat.mul_pos (by omega) (by omega)).ne'⟩
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp h₁
        obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp h₂
        have ha₁' : a₁ ∣ u := Nat.dvd_of_mem_divisors ha₁
        have hb₁' : b₁ ∣ v := Nat.dvd_of_mem_divisors hb₁
        have ha₂' : a₂ ∣ u := Nat.dvd_of_mem_divisors ha₂
        have hb₂' : b₂ ∣ v := Nat.dvd_of_mem_divisors hb₂
        have h12 : a₁.Coprime b₂ := (huv.coprime_dvd_left ha₁').coprime_dvd_right hb₂'
        have h21 : a₂.Coprime b₁ := (huv.coprime_dvd_left ha₂').coprime_dvd_right hb₁'
        have ha : a₁ = a₂ := Nat.dvd_antisymm
          (h12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
          (h21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
        have hb : b₁ = b₂ := Nat.dvd_antisymm
          (h21.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left b₁ a₁))
          (h12.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left b₂ a₂))
        exact Prod.ext ha hb
      · intro a ha
        obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors ha)
        exact ⟨(x, y), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hx, by omega⟩,
           Nat.mem_divisors.mpr ⟨hy, by omega⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hmul : ∑ x ∈ u.divisors, ∑ y ∈ v.divisors, hCorr (x * y) =
        (∑ x ∈ u.divisors, hCorr x) * (∑ y ∈ v.divisors, hCorr y) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have hxy : x.Coprime y :=
        (huv.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hy)
      exact hCorr_mul hxy
    rw [hmul, iu (by omega), iv (by omega), sqfreeWeight_mul huv, Nat.cast_mul]
    ring

/-! ### Smooth Cubefree Euler Products for `hCorr` -/

private def evalProd (P : Finset ℕ) (f : P → Fin 3) : ℕ :=
  ∏ p : P, (p : ℕ) ^ (f p).val

private lemma evalProd_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (f : P → Fin 3) :
    0 < evalProd P f := by
  unfold evalProd
  exact Finset.prod_pos fun p _ => pow_pos (hP p.1 p.2).pos _

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → ℕ →₀ ℕ) (q : ℕ) :
    (∑ x ∈ s, g x) q = ∑ x ∈ s, g x q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma evalProd_factorization (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (f : P → Fin 3) (q : ℕ) :
    (evalProd P f).factorization q =
      if hq : q ∈ P then (f ⟨q, hq⟩).val else 0 := by
  unfold evalProd
  rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ (hP p.1 p.2).ne_zero),
    finsupp_finset_sum_apply]
  have hterm : ∀ p : P, ((p : ℕ) ^ (f p).val).factorization q =
      if p.1 = q then (f p).val else 0 := by
    intro p
    rw [(hP p.1 p.2).factorization_pow, Finsupp.single_apply]
  simp_rw [hterm]
  by_cases hq : q ∈ P
  · simp only [hq, dite_true]
    have hsum : ∑ p : P, (if p.1 = q then (f p).val else 0) =
        ∑ p : P, (if p = ⟨q, hq⟩ then (f p).val else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Subtype.ext_iff]
    rw [hsum, Finset.sum_ite_eq']
    simp
  · simp only [hq, dite_false]
    refine Finset.sum_eq_zero fun p _ => ?_
    refine ite_eq_right ?_
    intro heq
    exact hq (heq ▸ p.2)

private lemma evalProd_injective (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Function.Injective (evalProd P) := by
  intro f₁ f₂ heq
  funext p
  apply Fin.ext
  have h1 := evalProd_factorization P hP f₁ p.1
  have h2 := evalProd_factorization P hP f₂ p.1
  rw [heq] at h1
  simp only [p.2, dite_true, Subtype.coe_eta] at h1 h2
  exact h1.symm.trans h2

private lemma hCorr_evalProd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (f : P → Fin 3) :
    hCorr (evalProd P f) = ∏ p : P, hCorr ((p : ℕ) ^ (f p).val) := by
  let e : ℕ → ℕ := fun q => if hq : q ∈ P then (f ⟨q, hq⟩).val else 0
  have heval : evalProd P f = ∏ q ∈ P, q ^ e q := by
    unfold evalProd
    rw [← Finset.prod_attach (s := P) (f := fun q => q ^ e q)]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [e, p.2]
  rw [heval, hCorr_prod_prime_pow P hP e, ← Finset.prod_attach (s := P)]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [e, p.2]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_evalProd_hCorr_div (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ f : P → Fin 3, hCorr (evalProd P f) / (evalProd P f : ℝ) = 1 := by
  have hrew : ∀ f : P → Fin 3,
      hCorr (evalProd P f) / (evalProd P f : ℝ) =
        ∏ p : P, (hCorr ((p : ℕ) ^ (f p).val) / (((p : ℕ) ^ (f p).val : ℕ) : ℝ)) := by
    intro f
    rw [hCorr_evalProd P hP f, evalProd, Nat.cast_prod, Finset.prod_div_distrib]
  simp_rw [hrew]
  rw [← Fintype.prod_sum
    (fun (p : P) (e : Fin 3) => hCorr ((p : ℕ) ^ e.val) / (((p : ℕ) ^ e.val : ℕ) : ℝ))]
  refine Finset.prod_eq_one fun p _ => ?_
  have hp : p.1.Prime := hP p.1 p.2
  have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp.one_lt
  have hpm1 : (p.1 : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Nat.cast_one,
    hCorr_one, div_one]
  rw [show hCorr p.1 = hCorr (p.1 ^ 1) by rw [pow_one],
    hCorr_prime_pow hp (le_refl 1), hCorr_prime_pow hp (by omega : 1 ≤ 2)]
  norm_num [Nat.cast_pow]
  field_simp
  ring

private lemma sum_evalProd_abs_hCorr_div_rpow (t : ℕ) :
    let P := (Finset.Icc 1 t).filter Nat.Prime
    ∑ f : P → Fin 3,
        |hCorr (evalProd P f)| / (evalProd P f : ℝ) ^ ((2 : ℝ) / 3) ≤ Real.exp 12 := by
  intro P
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hrew : ∀ f : P → Fin 3,
      |hCorr (evalProd P f)| / (evalProd P f : ℝ) ^ ((2 : ℝ) / 3) =
        ∏ p : P,
          (|hCorr ((p : ℕ) ^ (f p).val)| /
            (((p : ℕ) ^ (f p).val : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := by
    intro f
    rw [hCorr_evalProd P hP f, Finset.abs_prod, evalProd, Nat.cast_prod,
      finset_prod_rpow _ _ (fun p _ => Nat.cast_nonneg _), Finset.prod_div_distrib]
  simp_rw [hrew]
  rw [← Fintype.prod_sum
    (fun (p : P) (e : Fin 3) =>
      |hCorr ((p : ℕ) ^ e.val)| / (((p : ℕ) ^ e.val : ℕ) : ℝ) ^ ((2 : ℝ) / 3))]
  have hfactor : ∀ p : P,
      ∑ e : Fin 3,
        |hCorr ((p : ℕ) ^ e.val)| / (((p : ℕ) ^ e.val : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
      Real.exp (4 * (p.1 : ℝ) ^ (-(4 : ℝ) / 3)) := by
    intro p
    have hp : p.1.Prime := hP p.1 p.2
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < (p.1 : ℝ) := by linarith
    have hpm1 : (0 : ℝ) < (p.1 : ℝ) - 1 := by linarith
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Nat.cast_one,
      Real.one_rpow, hCorr_one, abs_one, div_one]
    rw [show hCorr p.1 = hCorr (p.1 ^ 1) by rw [pow_one],
      hCorr_prime_pow hp (le_refl 1), hCorr_prime_pow hp (by omega : 1 ≤ 2)]
    norm_num [Nat.cast_pow]
    rw [abs_of_pos hpm1, abs_of_pos (div_pos hp0 hpm1)]
    have h1 : (1 : ℝ) / ((p.1 : ℝ) - 1) ≤ 2 / (p.1 : ℝ) := by
      rw [div_le_div_iff₀ hpm1 hp0]
      linarith
    have h2 : (p.1 : ℝ) / ((p.1 : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hpm1]
      linarith
    have hrpow2 : ((p.1 : ℝ) ^ 2) ^ ((2 : ℝ) / 3) = (p.1 : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (p.1 : ℝ) 2, ← Real.rpow_mul hp0.le]
      norm_num
    rw [hrpow2]
    have ht1 : ((p.1 : ℝ) - 1)⁻¹ / (p.1 : ℝ) ^ ((2 : ℝ) / 3) ≤
        2 * (p.1 : ℝ) ^ (-(4 : ℝ) / 3) := by
      calc ((p.1 : ℝ) - 1)⁻¹ / (p.1 : ℝ) ^ ((2 : ℝ) / 3)
          = (1 / ((p.1 : ℝ) - 1)) / (p.1 : ℝ) ^ ((2 : ℝ) / 3) := by rw [one_div]
        _ ≤ (2 / (p.1 : ℝ)) / (p.1 : ℝ) ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hp0.le _)
        _ = 2 * ((p.1 : ℝ) ^ (-(1 : ℝ)) * (p.1 : ℝ) ^ (-((2 : ℝ) / 3))) := by
            rw [Real.rpow_neg_one, Real.rpow_neg hp0.le]
            ring
        _ = 2 * (p.1 : ℝ) ^ (-(5 : ℝ) / 3) := by
            rw [← Real.rpow_add hp0]
            congr 2
            ring
        _ ≤ 2 * (p.1 : ℝ) ^ (-(4 : ℝ) / 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have ht2 : (p.1 : ℝ) / ((p.1 : ℝ) - 1) / (p.1 : ℝ) ^ ((4 : ℝ) / 3) ≤
        2 * (p.1 : ℝ) ^ (-(4 : ℝ) / 3) := by
      calc (p.1 : ℝ) / ((p.1 : ℝ) - 1) / (p.1 : ℝ) ^ ((4 : ℝ) / 3)
          ≤ 2 / (p.1 : ℝ) ^ ((4 : ℝ) / 3) :=
            div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hp0.le _)
        _ = 2 * (p.1 : ℝ) ^ (-(4 : ℝ) / 3) := by
            rw [div_eq_mul_inv 2 ((p.1 : ℝ) ^ ((4 : ℝ) / 3)),
              ← Real.rpow_neg hp0.le, ← neg_div]
    have hsum_le : 1 + ((p.1 : ℝ) - 1)⁻¹ / (p.1 : ℝ) ^ ((2 : ℝ) / 3) +
        (p.1 : ℝ) / ((p.1 : ℝ) - 1) / (p.1 : ℝ) ^ ((4 : ℝ) / 3) ≤
        4 * (p.1 : ℝ) ^ (-(4 : ℝ) / 3) + 1 := by linarith
    rw [show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring]
    exact hsum_le.trans (Real.add_one_le_exp _)
  have hprod_le : ∏ p : P,
      ∑ e : Fin 3,
        |hCorr ((p : ℕ) ^ e.val)| / (((p : ℕ) ^ e.val : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
      ∏ p : P, Real.exp (4 * (p.1 : ℝ) ^ (-(4 : ℝ) / 3)) :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun p _ => hfactor p)
  refine hprod_le.trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum_P : ∑ p : P, 4 * (p.1 : ℝ) ^ (-(4 : ℝ) / 3) =
      4 * ∑ p ∈ P, (p : ℝ) ^ (-(4 : ℝ) / 3) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_attach (s := P) (f := fun p : ℕ => (p : ℝ) ^ (-(4 : ℝ) / 3))]
    rfl
  rw [hsum_P]
  by_cases ht : 1 ≤ t
  · have hsub : P ⊆ Finset.Ioc 1 t := by
      intro p hp
      obtain ⟨hpIcc, hpPrime⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Ioc.mpr ⟨hpPrime.one_lt, (Finset.mem_Icc.mp hpIcc).2⟩
    have hle1 : ∑ p ∈ P, (p : ℝ) ^ (-(4 : ℝ) / 3) ≤
        ∑ d ∈ Finset.Ioc 1 t, (d : ℝ) ^ (-(4 : ℝ) / 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)
    have hle2 := sum_Ioc_rpow_neg_le 1 t (le_refl 1) ht (α := (1 : ℝ) / 3) (by norm_num)
    have hexp_eq : -((1 : ℝ) + (1 : ℝ) / 3) = -(4 : ℝ) / 3 := by ring
    rw [hexp_eq] at hle2
    norm_num at hle2
    linarith
  · have ht0 : t = 0 := by omega
    have hPempty : P = ∅ := by
      ext p
      simp [P, ht0]
    rw [hPempty, Finset.sum_empty]
    norm_num

private lemma mem_image_evalProd_of_hCorr_ne_zero {t a : ℕ}
    (ha : a ∈ Finset.Icc 1 t) (hnez : hCorr a ≠ 0) :
    let P := (Finset.Icc 1 t).filter Nat.Prime
    a ∈ (Finset.univ : Finset (P → Fin 3)).image (evalProd P) := by
  intro P
  obtain ⟨ha1, hat⟩ := Finset.mem_Icc.mp ha
  have ha0 : a ≠ 0 := by omega
  have hfac_lt : ∀ p : ℕ, a.factorization p < 3 := by
    intro p
    by_cases hp : p ∈ a.primeFactors
    · by_contra hge
      have hge3 : 3 ≤ a.factorization p := by omega
      apply hnez
      unfold hCorr
      rw [ite_eq_right ha0]
      refine Finset.prod_eq_zero hp ?_
      simp [show a.factorization p ≠ 1 by omega, show a.factorization p ≠ 2 by omega]
    · have hzero : a.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp
      omega
  let f : P → Fin 3 := fun p => ⟨a.factorization p.1, hfac_lt p.1⟩
  refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
  have hsub : a.primeFactors ⊆ P := by
    intro p hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ a := Nat.le_of_dvd (by omega) hpdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPrime.one_le, hple.trans hat⟩, hpPrime⟩
  unfold evalProd
  calc ∏ p : P, (p : ℕ) ^ (f p).val
      = ∏ p ∈ P, p ^ (a.factorization p) := by
        rw [← Finset.prod_attach (s := P) (f := fun p => p ^ (a.factorization p))]
        rfl
    _ = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
        symm
        refine Finset.prod_subset hsub fun p _ hnp => ?_
        have hzero : a.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hnp
        rw [hzero, pow_zero]
    _ = a := by
        rw [← Nat.support_factorization a]
        exact Nat.prod_factorization_pow_eq_self ha0

theorem sum_mul_sqfreeWeight_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      |(∑ d ∈ Finset.Icc 1 t, (d : ℝ) * sqfreeWeight d) - (t : ℝ)| ≤
        C * (t : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨2 * Real.exp 12, by positivity, fun t => ?_⟩
  by_cases ht : t = 0
  · subst ht
    simp [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]
  have ht1 : 1 ≤ t := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  let P := (Finset.Icc 1 t).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let S := (Finset.univ : Finset (P → Fin 3)).image (evalProd P)
  let I := Finset.Icc 1 t
  have hS_sum : ∑ a ∈ S, hCorr a / (a : ℝ) = 1 := by
    rw [Finset.sum_image (fun f _ g _ h => evalProd_injective P hP h)]
    exact sum_evalProd_hCorr_div P hP
  have hS_abs : ∑ a ∈ S, |hCorr a| / (a : ℝ) ^ ((2 : ℝ) / 3) ≤ Real.exp 12 := by
    rw [Finset.sum_image (fun f _ g _ h => evalProd_injective P hP h)]
    exact sum_evalProd_abs_hCorr_div_rpow t
  have hI_eq_inter : ∑ a ∈ I, hCorr a / (a : ℝ) = ∑ a ∈ I ∩ S, hCorr a / (a : ℝ) := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun a haI haNot => ?_
    have haNotS : a ∉ S := fun haS => haNot (Finset.mem_inter.mpr ⟨haI, haS⟩)
    have hzero : hCorr a = 0 := by
      by_contra hnez
      exact haNotS (mem_image_evalProd_of_hCorr_ne_zero haI hnez)
    rw [hzero, zero_div]
  have hI_abs_eq_inter : ∑ a ∈ I, |hCorr a| = ∑ a ∈ I ∩ S, |hCorr a| := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun a haI haNot => ?_
    have haNotS : a ∉ S := fun haS => haNot (Finset.mem_inter.mpr ⟨haI, haS⟩)
    have hzero : hCorr a = 0 := by
      by_contra hnez
      exact haNotS (mem_image_evalProd_of_hCorr_ne_zero haI hnez)
    rw [hzero, abs_zero]
  have hsplitS : ∑ a ∈ S, hCorr a / (a : ℝ) =
      (∑ a ∈ I ∩ S, hCorr a / (a : ℝ)) + (∑ a ∈ S \ I, hCorr a / (a : ℝ)) := by
    rw [← Finset.sum_union]
    · congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    · rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have htail : |1 - ∑ a ∈ I, hCorr a / (a : ℝ)| ≤
      Real.exp 12 * (t : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hdiff : 1 - ∑ a ∈ I, hCorr a / (a : ℝ) = ∑ a ∈ S \ I, hCorr a / (a : ℝ) := by
      linarith [hS_sum, hI_eq_inter, hsplitS]
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ S \ I, |hCorr a / (a : ℝ)|
        ≤ ∑ a ∈ S \ I, (t : ℝ) ^ (-(1 : ℝ) / 3) * (|hCorr a| / (a : ℝ) ^ ((2 : ℝ) / 3)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨haS, haNotI⟩ := Finset.mem_sdiff.mp ha
          obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp haS
          have hapos : 0 < evalProd P f := evalProd_pos P hP f
          have hat : t < evalProd P f := by
            by_contra hle
            exact haNotI (Finset.mem_Icc.mpr ⟨hapos, by omega⟩)
          have haR : (0 : ℝ) < (evalProd P f : ℝ) := by exact_mod_cast hapos
          have hleR : (t : ℝ) ≤ (evalProd P f : ℝ) := by exact_mod_cast hat.le
          rw [abs_div, abs_of_pos haR]
          have hrpow_id : (evalProd P f : ℝ) ^ (-(1 : ℝ) / 3) *
              ((evalProd P f : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (evalProd P f : ℝ)⁻¹ := by
            rw [← Real.rpow_neg haR.le, ← Real.rpow_add haR, ← Real.rpow_neg_one]
            congr 1
            ring
          have hmono : (evalProd P f : ℝ) ^ (-(1 : ℝ) / 3) ≤ (t : ℝ) ^ (-(1 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_nonpos htpos hleR (by norm_num)
          calc |hCorr (evalProd P f)| / (evalProd P f : ℝ)
              = (evalProd P f : ℝ) ^ (-(1 : ℝ) / 3) *
                  (|hCorr (evalProd P f)| / (evalProd P f : ℝ) ^ ((2 : ℝ) / 3)) := by
                rw [div_eq_mul_inv |hCorr (evalProd P f)| (evalProd P f : ℝ),
                  div_eq_mul_inv |hCorr (evalProd P f)| ((evalProd P f : ℝ) ^ ((2 : ℝ) / 3)),
                  ← hrpow_id]
                ring
            _ ≤ (t : ℝ) ^ (-(1 : ℝ) / 3) *
                  (|hCorr (evalProd P f)| / (evalProd P f : ℝ) ^ ((2 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_right hmono (by positivity)
      _ = (t : ℝ) ^ (-(1 : ℝ) / 3) * ∑ a ∈ S \ I, |hCorr a| / (a : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Finset.mul_sum]
      _ ≤ (t : ℝ) ^ (-(1 : ℝ) / 3) * ∑ a ∈ S, |hCorr a| / (a : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity))
            (Real.rpow_nonneg htpos.le _)
      _ ≤ (t : ℝ) ^ (-(1 : ℝ) / 3) * Real.exp 12 :=
          mul_le_mul_of_nonneg_left hS_abs (Real.rpow_nonneg htpos.le _)
      _ = Real.exp 12 * (t : ℝ) ^ (-(1 : ℝ) / 3) := by ring
  have habs_sum : ∑ a ∈ I, |hCorr a| ≤ Real.exp 12 * (t : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hI_abs_eq_inter]
    calc ∑ a ∈ I ∩ S, |hCorr a|
        ≤ ∑ a ∈ I ∩ S, (t : ℝ) ^ ((2 : ℝ) / 3) * (|hCorr a| / (a : ℝ) ^ ((2 : ℝ) / 3)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha1, hat⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp ha).1
          have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
          have hle : (a : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow haR.le (by exact_mod_cast hat) (by norm_num)
          have hmul := mul_le_mul_of_nonneg_right hle
            (div_nonneg (abs_nonneg (hCorr a)) (Real.rpow_nonneg haR.le ((2 : ℝ) / 3)))
          have hcancel : (a : ℝ) ^ ((2 : ℝ) / 3) * (|hCorr a| / (a : ℝ) ^ ((2 : ℝ) / 3)) =
              |hCorr a| := by
            have hne : (a : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos haR _).ne'
            field_simp
          linarith
      _ = (t : ℝ) ^ ((2 : ℝ) / 3) * ∑ a ∈ I ∩ S, |hCorr a| / (a : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Finset.mul_sum]
      _ ≤ (t : ℝ) ^ ((2 : ℝ) / 3) * ∑ a ∈ S, |hCorr a| / (a : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ => by positivity))
            (Real.rpow_nonneg htpos.le _)
      _ ≤ (t : ℝ) ^ ((2 : ℝ) / 3) * Real.exp 12 :=
          mul_le_mul_of_nonneg_left hS_abs (Real.rpow_nonneg htpos.le _)
      _ = Real.exp 12 * (t : ℝ) ^ ((2 : ℝ) / 3) := by ring
  have hswap : ∑ d ∈ I, (d : ℝ) * sqfreeWeight d =
      ∑ a ∈ I, hCorr a * ((t / a : ℕ) : ℝ) := by
    calc ∑ d ∈ I, (d : ℝ) * sqfreeWeight d
        = ∑ d ∈ I, ∑ a ∈ d.divisors, hCorr a := by
          refine Finset.sum_congr rfl fun d hd => ?_
          exact (sum_divisors_hCorr d (Finset.mem_Icc.mp hd).1).symm
      _ = ∑ a ∈ I, ∑ _m ∈ Finset.Icc 1 (t / a), hCorr a :=
          sum_Icc_divisors_swap t (fun a _ => hCorr a)
      _ = ∑ a ∈ I, hCorr a * ((t / a : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have hdecomp : (∑ d ∈ I, (d : ℝ) * sqfreeWeight d) - (t : ℝ) =
      (∑ a ∈ I, hCorr a * (((t / a : ℕ) : ℝ) - (t : ℝ) / (a : ℝ))) -
        (t : ℝ) * (1 - ∑ a ∈ I, hCorr a / (a : ℝ)) := by
    rw [hswap]
    have hmul : (t : ℝ) * (∑ a ∈ I, hCorr a / (a : ℝ)) =
        ∑ a ∈ I, hCorr a * ((t : ℝ) / (a : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hsub : ∑ a ∈ I, hCorr a * (((t / a : ℕ) : ℝ) - (t : ℝ) / (a : ℝ)) =
        (∑ a ∈ I, hCorr a * ((t / a : ℕ) : ℝ)) -
          (∑ a ∈ I, hCorr a * ((t : ℝ) / (a : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  rw [hdecomp]
  have h1 : |∑ a ∈ I, hCorr a * (((t / a : ℕ) : ℝ) - (t : ℝ) / (a : ℝ))| ≤
      Real.exp 12 * (t : ℝ) ^ ((2 : ℝ) / 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a ha => ?_).trans habs_sum
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hle1 : ((t / a : ℕ) : ℝ) ≤ (t : ℝ) / (a : ℝ) := Nat.cast_div_le
    have hge1 : (t : ℝ) / (a : ℝ) - 1 ≤ ((t / a : ℕ) : ℝ) := by
      have hdiv := Nat.div_add_mod t a
      have hmod : Nat.mod t a < a := Nat.mod_lt t ha1
      have hcast : (a : ℝ) * ((t / a : ℕ) : ℝ) + ((Nat.mod t a : ℕ) : ℝ) = (t : ℝ) := by
        exact_mod_cast hdiv
      have hmod' : ((Nat.mod t a : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ ha0]
      linarith
    have hfrac : |((t / a : ℕ) : ℝ) - (t : ℝ) / (a : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul]
    calc |hCorr a| * |((t / a : ℕ) : ℝ) - (t : ℝ) / (a : ℝ)|
        ≤ |hCorr a| * 1 := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = |hCorr a| := mul_one _
  have h2 : |(t : ℝ) * (1 - ∑ a ∈ I, hCorr a / (a : ℝ))| ≤
      Real.exp 12 * (t : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [abs_mul, abs_of_pos htpos]
    calc (t : ℝ) * |1 - ∑ a ∈ I, hCorr a / (a : ℝ)|
        ≤ (t : ℝ) * (Real.exp 12 * (t : ℝ) ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left htail htpos.le
      _ = Real.exp 12 * ((t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / 3)) := by
          rw [Real.rpow_one]
          ring
      _ = Real.exp 12 * (t : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add htpos]
          congr 2
          ring
  have htri := abs_sub
    (∑ a ∈ I, hCorr a * (((t / a : ℕ) : ℝ) - (t : ℝ) / (a : ℝ)))
    ((t : ℝ) * (1 - ∑ a ∈ I, hCorr a / (a : ℝ)))
  linarith

/-! ### Summation by Parts Consequences -/

private def sqfreeErr (n : ℕ) : ℝ :=
  (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * sqfreeWeight d) - (n : ℝ)

private lemma sqfreeErr_sub_prev (d : ℕ) (hd : 1 ≤ d) :
    sqfreeErr d - sqfreeErr (d - 1) = (d : ℝ) * sqfreeWeight d - 1 := by
  unfold sqfreeErr
  have hsum := sum_Icc_sub_prev d hd (fun k => (k : ℝ) * sqfreeWeight k)
  have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  linarith

def sqfreeConst : ℝ :=
  limUnder atTop (fun Y : ℕ => (∑ d ∈ Finset.Icc 1 Y, sqfreeWeight d) - Real.log (Y : ℝ))

theorem sum_sqfreeWeight_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 1 ≤ Y →
      |(∑ d ∈ Finset.Icc 1 Y, sqfreeWeight d) - (Real.log (Y : ℝ) + sqfreeConst)| ≤
        C * (Y : ℝ) ^ (-(1 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := sum_mul_sqfreeWeight_asymp
  have htail : ∀ M N : ℕ, 1 ≤ M → M ≤ N →
      |((∑ d ∈ Finset.Icc 1 N, sqfreeWeight d) - Real.log (N : ℝ)) -
        ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d) - Real.log (M : ℝ))| ≤
        (5 * C₀ + 1) * (M : ℝ) ^ (-(1 : ℝ) / 3) := by
    intro M N hM hMN
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hM.trans hMN)
    have hdiff_harm : (harmonic N : ℝ) - (harmonic M : ℝ) =
        ∑ d ∈ Finset.Ioc M N, (1 : ℝ) / (d : ℝ) := by
      rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
      push_cast
      rw [← sum_Ioc_eq_sub_Icc M N hMN (fun d : ℕ => ((d : ℝ))⁻¹)]
      refine Finset.sum_congr rfl fun d _ => by rw [one_div]
    have hsbp_bound : |∑ d ∈ Finset.Ioc M N, (sqfreeWeight d - (1 : ℝ) / (d : ℝ))| ≤
        5 * C₀ * (M : ℝ) ^ (-(1 : ℝ) / 3) := by
      by_cases hlt : M < N
      · have hrew : ∑ d ∈ Finset.Ioc M N, (sqfreeWeight d - (1 : ℝ) / (d : ℝ)) =
            ∑ d ∈ Finset.Ioc M N, (sqfreeErr d - sqfreeErr (d - 1)) * ((1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          rw [sqfreeErr_sub_prev d hd1]
          field_simp
        rw [hrew, sum_by_parts_Ioc M N sqfreeErr (fun d : ℕ => (1 : ℝ) / (d : ℝ)), ite_eq_left hlt]
        have hbdN : |sqfreeErr N * ((1 : ℝ) / (N : ℝ))| ≤ C₀ * (M : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [abs_mul, abs_of_pos (div_pos one_pos hNpos)]
          calc |sqfreeErr N| * ((1 : ℝ) / (N : ℝ))
              ≤ (C₀ * (N : ℝ) ^ ((2 : ℝ) / 3)) * ((1 : ℝ) / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right (hC₀ N) (by positivity)
            _ = C₀ * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ))) := by
                rw [one_div, Real.rpow_neg_one]
                ring
            _ = C₀ * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
                rw [← Real.rpow_add hNpos]
                congr 2
                ring
            _ ≤ C₀ * (M : ℝ) ^ (-(1 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hMpos (by exact_mod_cast hMN) (by norm_num))
                  hC₀pos.le
        have hbdM : |sqfreeErr M * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ))| ≤
            C₀ * (M : ℝ) ^ (-(1 : ℝ) / 3) := by
          have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
          rw [abs_mul, abs_of_pos (div_pos one_pos hMp)]
          have hinv : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (M : ℝ) :=
            one_div_le_one_div_of_le hMpos (by exact_mod_cast Nat.le_succ M)
          calc |sqfreeErr M| * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ))
              ≤ (C₀ * (M : ℝ) ^ ((2 : ℝ) / 3)) * ((1 : ℝ) / (M : ℝ)) :=
                mul_le_mul (hC₀ M) hinv (by positivity) (by positivity)
            _ = C₀ * ((M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ (-(1 : ℝ))) := by
                rw [one_div, Real.rpow_neg_one]
                ring
            _ = C₀ * (M : ℝ) ^ (-(1 : ℝ) / 3) := by
                rw [← Real.rpow_add hMpos]
                congr 2
                ring
        have hmid : |∑ d ∈ Finset.Ico (M + 1) N,
            sqfreeErr d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ))| ≤
            3 * C₀ * (M : ℝ) ^ (-(1 : ℝ) / 3) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hsub : Finset.Ico (M + 1) N ⊆ Finset.Ioc M N := by
            intro d hd
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hd
            exact Finset.mem_Ioc.mpr ⟨by omega, h2.le⟩
          calc ∑ d ∈ Finset.Ico (M + 1) N,
                |sqfreeErr d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ))|
              ≤ ∑ d ∈ Finset.Ico (M + 1) N, C₀ * (d : ℝ) ^ (-(4 : ℝ) / 3) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd1 : 1 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
                have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
                have hdp : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
                have hgdiff : (1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) =
                    1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
                  push_cast
                  field_simp
                  ring
                rw [hgdiff, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) by positivity)]
                have hinv2 : (1 : ℝ) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤ 1 / (d : ℝ) ^ 2 := by
                  refine one_div_le_one_div_of_le (by positivity) ?_
                  push_cast
                  nlinarith
                calc |sqfreeErr d| * (1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)))
                    ≤ (C₀ * (d : ℝ) ^ ((2 : ℝ) / 3)) * (1 / (d : ℝ) ^ 2) :=
                      mul_le_mul (hC₀ d) hinv2 (by positivity) (by positivity)
                  _ = C₀ * ((d : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ (-(2 : ℝ))) := by
                      rw [one_div, Real.rpow_neg hdpos.le, Real.rpow_two]
                      ring
                  _ = C₀ * (d : ℝ) ^ (-(4 : ℝ) / 3) := by
                      rw [← Real.rpow_add hdpos]
                      congr 2
                      ring
            _ ≤ ∑ d ∈ Finset.Ioc M N, C₀ * (d : ℝ) ^ (-(4 : ℝ) / 3) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = C₀ * ∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(4 : ℝ) / 3) := by
                rw [← Finset.mul_sum]
            _ ≤ C₀ * (3 * (M : ℝ) ^ (-(1 : ℝ) / 3)) := by
                have htel := sum_Ioc_rpow_neg_le M N hM hMN (α := (1 : ℝ) / 3) (by norm_num)
                have hexp1 : -((1 : ℝ) + (1 : ℝ) / 3) = -(4 : ℝ) / 3 := by ring
                have hexp2 : -((1 : ℝ) / 3) = -(1 : ℝ) / 3 := by ring
                have hdiv3 : (1 : ℝ) / ((1 : ℝ) / 3) = 3 := by norm_num
                rw [hexp1, hexp2, hdiv3] at htel
                exact mul_le_mul_of_nonneg_left htel hC₀pos.le
            _ = 3 * C₀ * (M : ℝ) ^ (-(1 : ℝ) / 3) := by ring
        have htr1 := abs_add_le
          (sqfreeErr N * ((1 : ℝ) / (N : ℝ)) - sqfreeErr M * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)))
          (∑ d ∈ Finset.Ico (M + 1) N,
            sqfreeErr d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
        have htr2 := abs_sub
          (sqfreeErr N * ((1 : ℝ) / (N : ℝ)))
          (sqfreeErr M * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)))
        linarith
      · have hemp : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty hlt
        rw [hemp, Finset.sum_empty, abs_zero]
        positivity
    have hharm_bd : |(harmonic N : ℝ) - (harmonic M : ℝ) -
        (Real.log (N : ℝ) - Real.log (M : ℝ))| ≤ (M : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h1 := harmonic_sub_log_bound hM hMN
      rw [Real.log_div hNpos.ne' hMpos.ne'] at h1
      refine h1.trans ?_
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      calc (1 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(1 : ℝ)) := by rw [one_div, Real.rpow_neg_one]
        _ ≤ (M : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hident : ((∑ d ∈ Finset.Icc 1 N, sqfreeWeight d) - Real.log (N : ℝ)) -
        ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d) - Real.log (M : ℝ)) =
        (∑ d ∈ Finset.Ioc M N, (sqfreeWeight d - (1 : ℝ) / (d : ℝ))) +
        ((harmonic N : ℝ) - (harmonic M : ℝ) - (Real.log (N : ℝ) - Real.log (M : ℝ))) := by
      rw [Finset.sum_sub_distrib, ← hdiff_harm, sum_Ioc_eq_sub_Icc M N hMN]
      ring
    rw [hident]
    have htri := abs_add_le
      (∑ d ∈ Finset.Ioc M N, (sqfreeWeight d - (1 : ℝ) / (d : ℝ)))
      ((harmonic N : ℝ) - (harmonic M : ℝ) - (Real.log (N : ℝ) - Real.log (M : ℝ)))
    linarith
  have htend_r : Tendsto (fun M : ℕ => (5 * C₀ + 1) * (M : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h1 := tendsto_nat_rpow_neg (α := (1 : ℝ) / 3) (by norm_num)
    have h2 : (fun M : ℕ => (5 * C₀ + 1) * (M : ℝ) ^ (-(1 : ℝ) / 3)) =
        (fun M : ℕ => (5 * C₀ + 1) * (M : ℝ) ^ (-((1 : ℝ) / 3))) := by
      funext M; rw [neg_div]
    rw [h2]
    simpa using h1.const_mul (5 * C₀ + 1)
  have hlim := cauchy_limit_bound htend_r htail
  refine ⟨5 * C₀ + 1, by linarith, fun Y hY => ?_⟩
  have hYbd := hlim.2 Y hY
  have heq : (∑ d ∈ Finset.Icc 1 Y, sqfreeWeight d) - (Real.log (Y : ℝ) + sqfreeConst) =
      (∑ d ∈ Finset.Icc 1 Y, sqfreeWeight d) - Real.log (Y : ℝ) - sqfreeConst := by ring
  rw [heq]
  exact hYbd

theorem sum_sqfreeWeight_div_tail_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 1 ≤ M → M ≤ N →
      |(∑ d ∈ Finset.Ioc M N, sqfreeWeight d / (d : ℝ)) - (1 / (M : ℝ) - 1 / (N : ℝ))| ≤
        C * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := sum_mul_sqfreeWeight_asymp
  refine ⟨4 * C₀ + 1, by linarith, fun M N hM hMN => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hM.trans hMN)
  by_cases hlt : M < N
  · have hA : |∑ d ∈ Finset.Ioc M N, (sqfreeWeight d / (d : ℝ) - 1 / (d : ℝ) ^ 2)| ≤
        4 * C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
      have hrew : ∑ d ∈ Finset.Ioc M N, (sqfreeWeight d / (d : ℝ) - 1 / (d : ℝ) ^ 2) =
          ∑ d ∈ Finset.Ioc M N, (sqfreeErr d - sqfreeErr (d - 1)) * (1 / (d : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        rw [sqfreeErr_sub_prev d hd1]
        field_simp
      rw [hrew, sum_by_parts_Ioc M N sqfreeErr (fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2), ite_eq_left hlt]
      have hbdN : |sqfreeErr N * ((1 : ℝ) / (N : ℝ) ^ 2)| ≤
          C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < (1 : ℝ) / (N : ℝ) ^ 2 by positivity)]
        calc |sqfreeErr N| * ((1 : ℝ) / (N : ℝ) ^ 2)
            ≤ (C₀ * (N : ℝ) ^ ((2 : ℝ) / 3)) * ((1 : ℝ) / (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (hC₀ N) (by positivity)
          _ = C₀ * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ))) := by
              rw [one_div, Real.rpow_neg hNpos.le, Real.rpow_two]
              ring
          _ = C₀ * (N : ℝ) ^ (-(4 : ℝ) / 3) := by
              rw [← Real.rpow_add hNpos]
              congr 2
              ring
          _ ≤ C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hMpos (by exact_mod_cast hMN) (by norm_num))
                hC₀pos.le
      have hbdM : |sqfreeErr M * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2)| ≤
          C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 by positivity)]
        have hinv : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / (M : ℝ) ^ 2 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact pow_le_pow_left₀ hMpos.le (by exact_mod_cast Nat.le_succ M) 2
        calc |sqfreeErr M| * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2)
            ≤ (C₀ * (M : ℝ) ^ ((2 : ℝ) / 3)) * ((1 : ℝ) / (M : ℝ) ^ 2) :=
              mul_le_mul (hC₀ M) hinv (by positivity) (by positivity)
          _ = C₀ * ((M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ (-(2 : ℝ))) := by
              rw [one_div, Real.rpow_neg hMpos.le, Real.rpow_two]
              ring
          _ = C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
              rw [← Real.rpow_add hMpos]
              congr 2
              ring
      have hmid : |∑ d ∈ Finset.Ico (M + 1) N,
          sqfreeErr d * ((1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2)| ≤
          2 * C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsub : Finset.Ico (M + 1) N ⊆ Finset.Ioc M N := by
          intro d hd
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hd
          exact Finset.mem_Ioc.mpr ⟨by omega, h2.le⟩
        calc ∑ d ∈ Finset.Ico (M + 1) N,
              |sqfreeErr d * ((1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2)|
            ≤ ∑ d ∈ Finset.Ico (M + 1) N, 2 * C₀ * (d : ℝ) ^ (-(7 : ℝ) / 3) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd1 : 1 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
              have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
              have hdiff_nonneg : 0 ≤ (1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
                rw [sub_nonneg]
                refine one_div_le_one_div_of_le (by positivity) ?_
                exact pow_le_pow_left₀ hdpos.le (by exact_mod_cast Nat.le_succ d) 2
              have hdiff_le : (1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 ≤
                  2 / (d : ℝ) ^ 3 := by
                push_cast
                rw [show (1 : ℝ) / (d : ℝ) ^ 2 - 1 / ((d : ℝ) + 1) ^ 2 =
                    (2 * (d : ℝ) + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) by field_simp; ring]
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [sq_nonneg (d : ℝ)]
              rw [abs_mul, abs_of_nonneg hdiff_nonneg]
              calc |sqfreeErr d| * ((1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2)
                  ≤ (C₀ * (d : ℝ) ^ ((2 : ℝ) / 3)) * (2 / (d : ℝ) ^ 3) :=
                    mul_le_mul (hC₀ d) hdiff_le hdiff_nonneg (by positivity)
                _ = 2 * C₀ * ((d : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ (-(3 : ℝ))) := by
                    rw [div_eq_mul_inv, Real.rpow_neg hdpos.le,
                      show (d : ℝ) ^ (3 : ℝ) = (d : ℝ) ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast (d : ℝ) 3]
                    ring
                _ = 2 * C₀ * (d : ℝ) ^ (-(7 : ℝ) / 3) := by
                    rw [← Real.rpow_add hdpos]
                    congr 2
                    ring
          _ ≤ ∑ d ∈ Finset.Ioc M N, 2 * C₀ * (d : ℝ) ^ (-(7 : ℝ) / 3) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = 2 * C₀ * ∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(7 : ℝ) / 3) := by
              rw [← Finset.mul_sum]
          _ ≤ 2 * C₀ * ((3 / 4) * (M : ℝ) ^ (-(4 : ℝ) / 3)) := by
              have htel := sum_Ioc_rpow_neg_le M N hM hMN (α := (4 : ℝ) / 3) (by norm_num)
              have hexp1 : -((1 : ℝ) + (4 : ℝ) / 3) = -(7 : ℝ) / 3 := by ring
              have hexp2 : -((4 : ℝ) / 3) = -(4 : ℝ) / 3 := by ring
              have hdiv4 : (1 : ℝ) / ((4 : ℝ) / 3) = 3 / 4 := by norm_num
              rw [hexp1, hexp2, hdiv4] at htel
              exact mul_le_mul_of_nonneg_left htel (by positivity)
          _ ≤ 2 * C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
              have hMr : 0 ≤ (M : ℝ) ^ (-(4 : ℝ) / 3) := Real.rpow_nonneg hMpos.le _
              nlinarith
      have htr1 := abs_add_le
        (sqfreeErr N * ((1 : ℝ) / (N : ℝ) ^ 2) - sqfreeErr M * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2))
        (∑ d ∈ Finset.Ico (M + 1) N,
          sqfreeErr d * ((1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2))
      have htr2 := abs_sub
        (sqfreeErr N * ((1 : ℝ) / (N : ℝ) ^ 2))
        (sqfreeErr M * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2))
      linarith
    have hB : |(1 / (M : ℝ) - 1 / (N : ℝ)) - ∑ d ∈ Finset.Ioc M N, 1 / (d : ℝ) ^ 2| ≤
        (M : ℝ) ^ (-(4 : ℝ) / 3) := by
      have htel1 : 1 / (M : ℝ) - 1 / (N : ℝ) =
          ∑ d ∈ Finset.Ioc M N, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
        (sum_Ioc_sub_prev M N hMN (fun n : ℕ => (1 : ℝ) / (n : ℝ))).symm
      have htel2 : 1 / (M : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2 =
          ∑ d ∈ Finset.Ioc M N, (1 / ((d - 1 : ℕ) : ℝ) ^ 2 - 1 / (d : ℝ) ^ 2) :=
        (sum_Ioc_sub_prev M N hMN (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).symm
      rw [htel1, ← Finset.sum_sub_distrib]
      have hnonneg : 0 ≤ ∑ d ∈ Finset.Ioc M N,
          ((1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) - 1 / (d : ℝ) ^ 2) := by
        refine Finset.sum_nonneg fun d hd => ?_
        have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hdm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          ring
        have hrew : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) - 1 / (d : ℝ) ^ 2 =
            1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2) := by
          field_simp
          nlinarith
        rw [hrew]
        positivity
      rw [abs_of_nonneg hnonneg]
      have hle2 : ∑ d ∈ Finset.Ioc M N,
          ((1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) - 1 / (d : ℝ) ^ 2) ≤
          ∑ d ∈ Finset.Ioc M N, (1 / ((d - 1 : ℕ) : ℝ) ^ 2 - 1 / (d : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hdm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          ring
        have hrew1 : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) - 1 / (d : ℝ) ^ 2 =
            1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2) := by
          field_simp
          nlinarith
        have hrew2 : 1 / ((d - 1 : ℕ) : ℝ) ^ 2 - 1 / (d : ℝ) ^ 2 =
            (2 * (d : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2) := by
          field_simp
          nlinarith
        rw [hrew1, hrew2, div_le_div_iff₀ (by positivity) (by positivity)]
        have hlin : ((d - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) - 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hlin
          (show (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 by positivity)
        nlinarith
      refine hle2.trans ?_
      rw [← htel2]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      calc 1 / (M : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2
          ≤ 1 / (M : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 := by positivity
            linarith
        _ = (M : ℝ) ^ (-(2 : ℝ)) := by rw [one_div, Real.rpow_neg hMpos.le, Real.rpow_two]
        _ ≤ (M : ℝ) ^ (-(4 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hident : (∑ d ∈ Finset.Ioc M N, sqfreeWeight d / (d : ℝ)) -
        (1 / (M : ℝ) - 1 / (N : ℝ)) =
        (∑ d ∈ Finset.Ioc M N, (sqfreeWeight d / (d : ℝ) - 1 / (d : ℝ) ^ 2)) -
        ((1 / (M : ℝ) - 1 / (N : ℝ)) - ∑ d ∈ Finset.Ioc M N, 1 / (d : ℝ) ^ 2) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hident]
    have htri := abs_sub
      (∑ d ∈ Finset.Ioc M N, (sqfreeWeight d / (d : ℝ) - 1 / (d : ℝ) ^ 2))
      ((1 / (M : ℝ) - 1 / (N : ℝ)) - ∑ d ∈ Finset.Ioc M N, 1 / (d : ℝ) ^ 2)
    linarith
  · have hEq : M = N := by omega
    subst hEq
    simp only [Finset.Ioc_self, Finset.sum_empty, sub_self, abs_zero]
    positivity

/-! ### Logarithmic Sum Constant and Asymptotic -/

private lemma log_div_rpow_four_thirds_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Real.log (N : ℝ) / (N : ℝ) ^ ((4 : ℝ) / 3) ≤
      (1 + Real.log (M : ℝ)) * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hM.trans hMN)
  have hMN_R : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hsplit : Real.log (N : ℝ) = Real.log (M : ℝ) + Real.log ((N : ℝ) / (M : ℝ)) := by
    rw [Real.log_div hNpos.ne' hMpos.ne']
    ring
  have hlog_ratio : Real.log ((N : ℝ) / (M : ℝ)) ≤ (N : ℝ) / (M : ℝ) := by
    have := Real.log_le_sub_one_of_pos (div_pos hNpos hMpos)
    linarith
  have h1 : Real.log (M : ℝ) / (N : ℝ) ^ ((4 : ℝ) / 3) ≤
      Real.log (M : ℝ) * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, neg_div]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hMpos hMN_R (by norm_num)) hlogM
  have h2 : Real.log ((N : ℝ) / (M : ℝ)) / (N : ℝ) ^ ((4 : ℝ) / 3) ≤
      (M : ℝ) ^ (-(4 : ℝ) / 3) := by
    calc Real.log ((N : ℝ) / (M : ℝ)) / (N : ℝ) ^ ((4 : ℝ) / 3)
        ≤ ((N : ℝ) / (M : ℝ)) / (N : ℝ) ^ ((4 : ℝ) / 3) :=
          div_le_div_of_nonneg_right hlog_ratio (Real.rpow_nonneg hNpos.le _)
      _ = (M : ℝ) ^ (-(1 : ℝ)) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 3)) := by
          rw [Real.rpow_one, Real.rpow_neg_one, show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring,
            Real.rpow_neg hNpos.le]
          ring
      _ = (M : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [← Real.rpow_add hNpos]
          congr 2
          ring
      _ ≤ (M : ℝ) ^ (-(1 : ℝ)) * (M : ℝ) ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hMpos hMN_R (by norm_num))
            (Real.rpow_nonneg hMpos.le _)
      _ = (M : ℝ) ^ (-(4 : ℝ) / 3) := by
          rw [← Real.rpow_add hMpos]
          congr 1
          ring
  rw [hsplit, add_div]
  linarith

private lemma sum_Ioc_rpow_log_le (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1) ≤
      8 * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hsplit : ∑ d ∈ Finset.Ioc M N,
      (d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1) =
      (2 * Real.log (M : ℝ) + 1) * (∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(7 : ℝ) / 3)) +
      2 * (∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(7 : ℝ) / 3) * Real.log ((d : ℝ) / (M : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have := (Finset.mem_Ioc.mp hd).1
      exact_mod_cast (by omega : 0 < d)
    rw [Real.log_div hdpos.ne' hMpos.ne']
    ring
  rw [hsplit]
  have hpart1 : ∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(7 : ℝ) / 3) ≤
      (3 / 4) * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
    have htel := sum_Ioc_rpow_neg_le M N hM hMN (α := (4 : ℝ) / 3) (by norm_num)
    have hexp1 : -((1 : ℝ) + (4 : ℝ) / 3) = -(7 : ℝ) / 3 := by ring
    have hexp2 : -((4 : ℝ) / 3) = -(4 : ℝ) / 3 := by ring
    have hdiv4 : (1 : ℝ) / ((4 : ℝ) / 3) = 3 / 4 := by norm_num
    rw [hexp1, hexp2, hdiv4] at htel
    exact htel
  have hpart2 : ∑ d ∈ Finset.Ioc M N,
      (d : ℝ) ^ (-(7 : ℝ) / 3) * Real.log ((d : ℝ) / (M : ℝ)) ≤
      3 * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
    calc ∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(7 : ℝ) / 3) * Real.log ((d : ℝ) / (M : ℝ))
        ≤ ∑ d ∈ Finset.Ioc M N,
            3 * (M : ℝ) ^ (-(1 : ℝ) / 3) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdM : M < d := (Finset.mem_Ioc.mp hd).1
          have hd2 : 2 ≤ d := by omega
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hdm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
          have hlog3 : Real.log ((d : ℝ) / (M : ℝ)) ≤
              3 * ((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) := by
            have ht : 0 < (d : ℝ) / (M : ℝ) := div_pos hdpos hMpos
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ((1 : ℝ) / 3))
            rw [Real.log_rpow ht] at h1
            linarith
          have hinv : 1 / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
            have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
              ring
            rw [show 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) =
                1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) by field_simp; linarith]
            refine one_div_le_one_div_of_le (by positivity) ?_
            nlinarith
          calc (d : ℝ) ^ (-(7 : ℝ) / 3) * Real.log ((d : ℝ) / (M : ℝ))
              ≤ (d : ℝ) ^ (-(7 : ℝ) / 3) * (3 * ((d : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left hlog3 (Real.rpow_nonneg hdpos.le _)
            _ = 3 * (M : ℝ) ^ (-(1 : ℝ) / 3) *
                  ((d : ℝ) ^ (-(7 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 3)) := by
                rw [Real.div_rpow hdpos.le hMpos.le,
                  div_eq_mul_inv ((d : ℝ) ^ ((1 : ℝ) / 3)) ((M : ℝ) ^ ((1 : ℝ) / 3)),
                  ← Real.rpow_neg hMpos.le, ← neg_div]
                ring
            _ = 3 * (M : ℝ) ^ (-(1 : ℝ) / 3) * (1 / (d : ℝ) ^ 2) := by
                rw [← Real.rpow_add hdpos, show -(7 : ℝ) / 3 + (1 : ℝ) / 3 = -(2 : ℝ) by ring,
                  Real.rpow_neg hdpos.le, Real.rpow_two, one_div]
            _ ≤ 3 * (M : ℝ) ^ (-(1 : ℝ) / 3) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 3 * (M : ℝ) ^ (-(1 : ℝ) / 3) *
            ∑ d ∈ Finset.Ioc M N, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = 3 * (M : ℝ) ^ (-(1 : ℝ) / 3) * (1 / (M : ℝ) - 1 / (N : ℝ)) := by
          rw [sum_Ioc_sub_prev M N hMN (fun n : ℕ => (1 : ℝ) / (n : ℝ))]
      _ ≤ 3 * (M : ℝ) ^ (-(1 : ℝ) / 3) * (1 / (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
      _ = 3 * (M : ℝ) ^ (-(4 : ℝ) / 3) := by
          rw [one_div, ← Real.rpow_neg_one (M : ℝ), mul_assoc, ← Real.rpow_add hMpos]
          congr 2
          ring
  have hMr : 0 ≤ (M : ℝ) ^ (-(4 : ℝ) / 3) := Real.rpow_nonneg hMpos.le _
  have h1 : (2 * Real.log (M : ℝ) + 1) * (∑ d ∈ Finset.Ioc M N, (d : ℝ) ^ (-(7 : ℝ) / 3)) ≤
      (2 * Real.log (M : ℝ) + 1) * ((3 / 4) * (M : ℝ) ^ (-(4 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left hpart1 (by linarith)
  nlinarith

def sqfreeLogConst : ℝ :=
  limUnder atTop (fun M : ℕ => ∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))

theorem sum_sqfreeWeight_log_div_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      |(∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) -
        (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ))| ≤
        C * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := sum_mul_sqfreeWeight_asymp
  let T : ℕ → ℝ := fun M =>
    ∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)
  let h : ℕ → ℝ := fun M => (Real.log (M : ℝ) + 1) / (M : ℝ)
  let U : ℕ → ℝ := fun M => T M + h M
  let C₁ : ℝ := 10 * C₀ + 32
  have htail : ∀ M N : ℕ, 1 ≤ M → M ≤ N →
      |U N - U M| ≤ C₁ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by
    intro M N hM hMN
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hM.trans hMN)
    have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    by_cases hlt : M < N
    · have hA : |∑ d ∈ Finset.Ioc M N,
          (sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ) - Real.log (d : ℝ) / (d : ℝ) ^ 2)| ≤
          10 * C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by
        let g : ℕ → ℝ := fun d => Real.log (d : ℝ) / (d : ℝ) ^ 2
        have hrew : ∑ d ∈ Finset.Ioc M N,
            (sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ) - Real.log (d : ℝ) / (d : ℝ) ^ 2) =
            ∑ d ∈ Finset.Ioc M N, (sqfreeErr d - sqfreeErr (d - 1)) * g d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          rw [sqfreeErr_sub_prev d hd1]
          dsimp [g]
          field_simp
        rw [hrew, sum_by_parts_Ioc M N sqfreeErr g, ite_eq_left hlt]
        have hbdN : |sqfreeErr N * g N| ≤
            C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by
          have hgN : 0 ≤ g N :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (hM.trans hMN))) (by positivity)
          rw [abs_mul, abs_of_nonneg hgN]
          calc |sqfreeErr N| * g N
              ≤ (C₀ * (N : ℝ) ^ ((2 : ℝ) / 3)) * (Real.log (N : ℝ) / (N : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (hC₀ N) hgN
            _ = C₀ * (Real.log (N : ℝ) / (N : ℝ) ^ ((4 : ℝ) / 3)) := by
                have hpow : (N : ℝ) ^ ((2 : ℝ) / 3) / (N : ℝ) ^ 2 =
                    1 / (N : ℝ) ^ ((4 : ℝ) / 3) := by
                  rw [div_eq_mul_inv, one_div, ← Real.rpow_two (N : ℝ),
                    ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos,
                    show (2 : ℝ) / 3 + -(2 : ℝ) = -((4 : ℝ) / 3) by ring,
                    Real.rpow_neg hNpos.le]
                calc C₀ * (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (N : ℝ) / (N : ℝ) ^ 2)
                    = C₀ * Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 3) / (N : ℝ) ^ 2) := by ring
                  _ = C₀ * Real.log (N : ℝ) * (1 / (N : ℝ) ^ ((4 : ℝ) / 3)) := by rw [hpow]
                  _ = _ := by ring
            _ ≤ C₀ * ((1 + Real.log (M : ℝ)) * (M : ℝ) ^ (-(4 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left (log_div_rpow_four_thirds_le hM hMN) hC₀pos.le
            _ = C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by ring
        have hbdM : |sqfreeErr M * g (M + 1)| ≤
            C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by
          have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
          have hgM : 0 ≤ g (M + 1) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M + 1))) (by positivity)
          rw [abs_mul, abs_of_nonneg hgM]
          have hle_pow : (M : ℝ) ^ ((2 : ℝ) / 3) ≤ ((M + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow hMpos.le (by exact_mod_cast Nat.le_succ M) (by norm_num)
          calc |sqfreeErr M| * g (M + 1)
              ≤ (C₀ * ((M + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) *
                  (Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ hgM
                exact (hC₀ M).trans (mul_le_mul_of_nonneg_left hle_pow hC₀pos.le)
            _ = C₀ * (Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)) := by
                have hpow : ((M + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / ((M + 1 : ℕ) : ℝ) ^ 2 =
                    1 / ((M + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by
                  rw [div_eq_mul_inv, one_div, ← Real.rpow_two ((M + 1 : ℕ) : ℝ),
                    ← Real.rpow_neg hMp.le, ← Real.rpow_add hMp,
                    show (2 : ℝ) / 3 + -(2 : ℝ) = -((4 : ℝ) / 3) by ring,
                    Real.rpow_neg hMp.le]
                calc C₀ * ((M + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) *
                      (Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2)
                    = C₀ * Real.log ((M + 1 : ℕ) : ℝ) *
                        (((M + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / ((M + 1 : ℕ) : ℝ) ^ 2) := by ring
                  _ = C₀ * Real.log ((M + 1 : ℕ) : ℝ) *
                        (1 / ((M + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)) := by rw [hpow]
                  _ = _ := by ring
            _ ≤ C₀ * ((1 + Real.log (M : ℝ)) * (M : ℝ) ^ (-(4 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left (log_div_rpow_four_thirds_le hM (Nat.le_succ M))
                  hC₀pos.le
            _ = C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by ring
        have hmid : |∑ d ∈ Finset.Ico (M + 1) N, sqfreeErr d * (g d - g (d + 1))| ≤
            8 * C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hsub : Finset.Ico (M + 1) N ⊆ Finset.Ioc M N := by
            intro d hd
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hd
            exact Finset.mem_Ioc.mpr ⟨by omega, h2.le⟩
          calc ∑ d ∈ Finset.Ico (M + 1) N, |sqfreeErr d * (g d - g (d + 1))|
              ≤ ∑ d ∈ Finset.Ico (M + 1) N,
                  C₀ * ((d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd1 : 1 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
                have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
                have hdp : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
                have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
                have hdg : |g d - g (d + 1)| ≤ (2 * Real.log (d : ℝ) + 1) / (d : ℝ) ^ 3 := by
                  have hsplit_g : g d - g (d + 1) =
                      Real.log (d : ℝ) * (1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2) -
                      (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
                    dsimp [g]
                    ring
                  have hdiff1_nonneg : 0 ≤ 1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2 := by
                    rw [sub_nonneg]
                    refine one_div_le_one_div_of_le (by positivity) ?_
                    exact pow_le_pow_left₀ hdpos.le (by exact_mod_cast Nat.le_succ d) 2
                  have hdiff1 : 1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2 ≤
                      2 / (d : ℝ) ^ 3 := by
                    push_cast
                    rw [show (1 : ℝ) / (d : ℝ) ^ 2 - 1 / ((d : ℝ) + 1) ^ 2 =
                        (2 * (d : ℝ) + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) by field_simp; ring]
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]
                    nlinarith [sq_nonneg (d : ℝ)]
                  have hlogstep_nonneg : 0 ≤ Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ) :=
                    sub_nonneg.mpr (Real.log_le_log hdpos (by exact_mod_cast Nat.le_succ d))
                  have hlogstep : Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ) ≤
                      1 / (d : ℝ) := by
                    rw [← Real.log_div hdp.ne' hdpos.ne']
                    refine (Real.log_le_sub_one_of_pos (div_pos hdp hdpos)).trans_eq ?_
                    push_cast
                    field_simp
                    ring
                  have hterm1 : |Real.log (d : ℝ) * (1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2)| ≤
                      2 * Real.log (d : ℝ) / (d : ℝ) ^ 3 := by
                    rw [abs_of_nonneg (mul_nonneg hlogd hdiff1_nonneg)]
                    calc Real.log (d : ℝ) * (1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2)
                        ≤ Real.log (d : ℝ) * (2 / (d : ℝ) ^ 3) :=
                          mul_le_mul_of_nonneg_left hdiff1 hlogd
                      _ = 2 * Real.log (d : ℝ) / (d : ℝ) ^ 3 := by ring
                  have hterm2 : |(Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) /
                      ((d + 1 : ℕ) : ℝ) ^ 2| ≤ 1 / (d : ℝ) ^ 3 := by
                    rw [abs_of_nonneg (div_nonneg hlogstep_nonneg (by positivity))]
                    have hinv2 : 1 / ((d + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (d : ℝ) ^ 2 := by
                      refine one_div_le_one_div_of_le (by positivity) ?_
                      exact pow_le_pow_left₀ hdpos.le (by exact_mod_cast Nat.le_succ d) 2
                    calc (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) ^ 2
                        = (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) *
                            (1 / ((d + 1 : ℕ) : ℝ) ^ 2) := by ring
                      _ ≤ (1 / (d : ℝ)) * (1 / (d : ℝ) ^ 2) :=
                          mul_le_mul hlogstep hinv2 (by positivity) (by positivity)
                      _ = 1 / (d : ℝ) ^ 3 := by ring
                  rw [hsplit_g]
                  have htri := abs_sub
                    (Real.log (d : ℝ) * (1 / (d : ℝ) ^ 2 - 1 / ((d + 1 : ℕ) : ℝ) ^ 2))
                    ((Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) / ((d + 1 : ℕ) : ℝ) ^ 2)
                  linarith [show 2 * Real.log (d : ℝ) / (d : ℝ) ^ 3 + 1 / (d : ℝ) ^ 3 =
                    (2 * Real.log (d : ℝ) + 1) / (d : ℝ) ^ 3 by ring]
                rw [abs_mul]
                calc |sqfreeErr d| * |g d - g (d + 1)|
                    ≤ (C₀ * (d : ℝ) ^ ((2 : ℝ) / 3)) * ((2 * Real.log (d : ℝ) + 1) / (d : ℝ) ^ 3) :=
                      mul_le_mul (hC₀ d) hdg (abs_nonneg _) (by positivity)
                  _ = C₀ * (((d : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ (-(3 : ℝ))) *
                        (2 * Real.log (d : ℝ) + 1)) := by
                      rw [div_eq_mul_inv, Real.rpow_neg hdpos.le,
                        show (d : ℝ) ^ (3 : ℝ) = (d : ℝ) ^ (3 : ℕ) by
                          exact_mod_cast Real.rpow_natCast (d : ℝ) 3]
                      ring
                  _ = C₀ * ((d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1)) := by
                      rw [← Real.rpow_add hdpos]
                      congr 3
                      ring
            _ ≤ ∑ d ∈ Finset.Ioc M N,
                  C₀ * ((d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => by
                  have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
                  have := Real.log_nonneg (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ))
                  positivity)
            _ = C₀ * ∑ d ∈ Finset.Ioc M N,
                  (d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1) := by
                rw [← Finset.mul_sum]
            _ ≤ C₀ * (8 * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ))) :=
                mul_le_mul_of_nonneg_left (sum_Ioc_rpow_log_le M N hM hMN) hC₀pos.le
            _ = 8 * C₀ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by ring
        have htr1 := abs_add_le
          (sqfreeErr N * g N - sqfreeErr M * g (M + 1))
          (∑ d ∈ Finset.Ico (M + 1) N, sqfreeErr d * (g d - g (d + 1)))
        have htr2 := abs_sub (sqfreeErr N * g N) (sqfreeErr M * g (M + 1))
        linarith
      have hB : |(h M - h N) - ∑ d ∈ Finset.Ioc M N, Real.log (d : ℝ) / (d : ℝ) ^ 2| ≤
          32 * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by
        rw [← sum_Ioc_sub_prev M N hMN h, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ d ∈ Finset.Ioc M N, |h (d - 1) - h d - Real.log (d : ℝ) / (d : ℝ) ^ 2|
            ≤ ∑ d ∈ Finset.Ioc M N,
                4 * ((d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
              have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              have hdm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
              have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
              have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
                ring
              have hhalf : (d : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by
                have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
                linarith
              have hrew : h (d - 1) - h d - Real.log (d : ℝ) / (d : ℝ) ^ 2 =
                  Real.log (d : ℝ) / (((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2) +
                  (1 / (d : ℝ) - (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ))) /
                    ((d - 1 : ℕ) : ℝ) := by
                dsimp [h]
                have hdm_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by linarith
                field_simp
                rw [hdm_eq]
                ring
              have ht1 : |Real.log (d : ℝ) / (((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2)| ≤
                  2 * Real.log (d : ℝ) / (d : ℝ) ^ 3 := by
                rw [abs_of_nonneg (div_nonneg hlogd (by positivity)),
                  div_le_div_iff₀ (by positivity) (by positivity)]
                have hmul := mul_le_mul_of_nonneg_left hhalf
                  (show (0 : ℝ) ≤ Real.log (d : ℝ) * (d : ℝ) ^ 2 by positivity)
                nlinarith
              have ht2 : |(1 / (d : ℝ) - (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ))) /
                  ((d - 1 : ℕ) : ℝ)| ≤ 4 / (d : ℝ) ^ 3 := by
                have hlo : 1 / (d : ℝ) ≤ Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ) := by
                  have h1 := Real.log_le_sub_one_of_pos (div_pos hdm hdpos)
                  rw [Real.log_div hdm.ne' hdpos.ne'] at h1
                  have h2 : ((d - 1 : ℕ) : ℝ) / (d : ℝ) - 1 = -(1 / (d : ℝ)) := by
                    field_simp
                    linarith
                  linarith
                have hhi : Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ) ≤
                    1 / ((d - 1 : ℕ) : ℝ) := by
                  rw [← Real.log_div hdpos.ne' hdm.ne']
                  refine (Real.log_le_sub_one_of_pos (div_pos hdpos hdm)).trans_eq ?_
                  field_simp
                  linarith
                have habs_num : |1 / (d : ℝ) - (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ))| ≤
                    1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
                  have hgap : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) =
                      1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
                    field_simp
                    linarith
                  rw [abs_le]
                  constructor <;> linarith
                rw [abs_div, abs_of_pos hdm]
                calc |1 / (d : ℝ) - (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ))| /
                      ((d - 1 : ℕ) : ℝ)
                    ≤ (1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ))) / ((d - 1 : ℕ) : ℝ) :=
                      div_le_div_of_nonneg_right habs_num hdm.le
                  _ = 1 / (((d - 1 : ℕ) : ℝ) ^ 2 * (d : ℝ)) := by ring
                  _ ≤ 4 / (d : ℝ) ^ 3 := by
                      rw [div_le_div_iff₀ (by positivity) (by positivity)]
                      have hsq : (d : ℝ) ^ 2 ≤ 4 * ((d - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
                      have hmul := mul_le_mul_of_nonneg_right hsq hdpos.le
                      nlinarith
              rw [hrew]
              have htri := abs_add_le
                (Real.log (d : ℝ) / (((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2))
                ((1 / (d : ℝ) - (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ))) /
                  ((d - 1 : ℕ) : ℝ))
              have hrpow3 : 1 / (d : ℝ) ^ 3 ≤ (d : ℝ) ^ (-(7 : ℝ) / 3) := by
                have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
                rw [one_div, ← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_neg hdpos.le]
                exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
              have hcomb : (2 * Real.log (d : ℝ) + 4) / (d : ℝ) ^ 3 ≤
                  4 * ((d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1)) := by
                calc (2 * Real.log (d : ℝ) + 4) / (d : ℝ) ^ 3
                    ≤ (4 * (2 * Real.log (d : ℝ) + 1)) * (1 / (d : ℝ) ^ 3) := by
                      rw [mul_one_div]
                      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
                  _ ≤ (4 * (2 * Real.log (d : ℝ) + 1)) * (d : ℝ) ^ (-(7 : ℝ) / 3) :=
                      mul_le_mul_of_nonneg_left hrpow3 (by linarith)
                  _ = _ := by ring
              have hsum_num : 2 * Real.log (d : ℝ) / (d : ℝ) ^ 3 + 4 / (d : ℝ) ^ 3 =
                  (2 * Real.log (d : ℝ) + 4) / (d : ℝ) ^ 3 := by ring
              linarith
          _ = 4 * ∑ d ∈ Finset.Ioc M N,
                (d : ℝ) ^ (-(7 : ℝ) / 3) * (2 * Real.log (d : ℝ) + 1) := by
              rw [← Finset.mul_sum]
          _ ≤ 4 * (8 * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_Ioc_rpow_log_le M N hM hMN) (by norm_num)
          _ = 32 * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)) := by ring
      have hident : U N - U M =
          (∑ d ∈ Finset.Ioc M N,
            (sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ) - Real.log (d : ℝ) / (d : ℝ) ^ 2)) -
          ((h M - h N) - ∑ d ∈ Finset.Ioc M N, Real.log (d : ℝ) / (d : ℝ) ^ 2) := by
        dsimp [U, T]
        rw [Finset.sum_sub_distrib, sum_Ioc_eq_sub_Icc M N hMN]
        ring
      rw [hident]
      have htri := abs_sub
        (∑ d ∈ Finset.Ioc M N,
          (sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ) - Real.log (d : ℝ) / (d : ℝ) ^ 2))
        ((h M - h N) - ∑ d ∈ Finset.Ioc M N, Real.log (d : ℝ) / (d : ℝ) ^ 2)
      dsimp [C₁]
      linarith
    · have hEq : M = N := by omega
      subst hEq
      rw [sub_self, abs_zero]
      have : 0 ≤ C₁ := by dsimp [C₁]; linarith
      positivity
  have htend_r : Tendsto (fun M : ℕ => C₁ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun M : ℕ => 2 * C₁ * (M : ℝ) ^ (-((5 : ℝ) / 6))) atTop (𝓝 0) := by
      simpa using (tendsto_nat_rpow_neg (α := (5 : ℝ) / 6) (by norm_num)).const_mul (2 * C₁)
    refine squeeze_zero' ?_ ?_ hupper
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun M hM => ?_⟩
      have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      have hC1 : 0 ≤ C₁ := by dsimp [C₁]; linarith
      positivity
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun M hM => ?_⟩
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hC1 : 0 ≤ C₁ := by dsimp [C₁]; linarith
      have hlog_le : 1 + Real.log (M : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 := log_add_two_le_two_sqrt hMpos
        rw [Real.sqrt_eq_rpow] at h1
        linarith
      calc C₁ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ))
          ≤ C₁ * (M : ℝ) ^ (-(4 : ℝ) / 3) * (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 2 * C₁ * ((M : ℝ) ^ (-(4 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = 2 * C₁ * (M : ℝ) ^ (-((5 : ℝ) / 6)) := by
            rw [← Real.rpow_add hMpos]
            congr 2
            ring
  have hlimU := cauchy_limit_bound htend_r htail
  have htend_h : Tendsto h atTop (𝓝 0) := by
    have hupper : Tendsto (fun M : ℕ => 2 * (M : ℝ) ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_nat_rpow_neg (α := (1 : ℝ) / 2) (by norm_num)).const_mul 2
    refine squeeze_zero' ?_ ?_ hupper
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun M hM => ?_⟩
      dsimp [h]
      have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      positivity
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun M hM => ?_⟩
      dsimp [h]
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hlog_le : Real.log (M : ℝ) + 1 ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 := log_add_two_le_two_sqrt hMpos
        rw [Real.sqrt_eq_rpow] at h1
        linarith
      calc (Real.log (M : ℝ) + 1) / (M : ℝ)
          ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) / (M : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hMpos.le
        _ = 2 * ((M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(1 : ℝ))) := by
            rw [div_eq_mul_inv, Real.rpow_neg_one]
            ring
        _ = 2 * (M : ℝ) ^ (-((1 : ℝ) / 2)) := by
            rw [← Real.rpow_add hMpos]
            congr 2
            ring
  have htend_T : Tendsto T atTop (𝓝 (limUnder atTop U)) := by
    have heq : T = fun M => U M - h M := by
      funext M
      dsimp [U]
      ring
    rw [heq]
    simpa using hlimU.1.sub htend_h
  have hconst_eq : sqfreeLogConst = limUnder atTop U := htend_T.limUnder_eq
  refine ⟨C₁, by dsimp [C₁]; linarith, fun M hM => ?_⟩
  have hMbd := hlimU.2 M hM
  rw [← hconst_eq] at hMbd
  have heq : T M - (sqfreeLogConst - h M) = U M - sqfreeLogConst := by
    dsimp [U]
    ring
  change |T M - (sqfreeLogConst - h M)| ≤ _
  rw [heq]
  exact hMbd

end
end Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
