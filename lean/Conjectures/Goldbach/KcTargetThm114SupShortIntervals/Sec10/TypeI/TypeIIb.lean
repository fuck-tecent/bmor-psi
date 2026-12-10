import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Interface
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Stmts

/-! Block (c) (owner KTc): the Type II part `T₃(F)` of the Vaughan identity as a sum of the
bilinear sums `BilSum` of block (b) over dyadic boxes, plus the terms with `(d r, N) > 1`. -/

namespace KcSec10.TypeI

open Finset
open Classical

/-- The second coefficient `β_r = c_{V₀}(r) R_z(r) 1_{(r,N)=1} / L` on `(y₁, y₂]`. -/
noncomputable def betaJ (N : ℕ) (z V₀ : ℝ) (y₁ y₂ : ℕ) (r : ℕ) : ℂ :=
  if y₁ < r ∧ r ≤ y₂ ∧ Nat.Coprime r N then cV V₀ r * Rz z r / ((Real.log (N : ℝ) : ℝ) : ℂ)
  else 0

/-- `c(q) = 1_{q prime, q ≤ N} log q / L`. -/
noncomputable def cPr (N : ℕ) (q : ℕ) : ℂ :=
  if q.Prime ∧ q ≤ N then ((Real.log (q : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ) else 0

/-- The intervals `J a` for `a ∈ S`, empty (reversed cell) otherwise. -/
noncomputable def Ihat (S : Finset ℕ) (J T : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ :=
  fun a => if a ∈ S then J a else ((T a).2, (T a).1)

/-- The coprime part of `T₃`. -/
noncomputable def T3cop (z : ℝ) (N U V : ℕ) (V₀ : ℝ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (V + 1) N,
    if Nat.Coprime d N ∧ Nat.Coprime r N then
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rz z d * cV V₀ r * Rz z r * F (d * r)
    else 0

theorem rough_iff_rz (N : ℕ) (ζ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    KcThm114.Rough N ζ m ↔ ∀ p ∈ m.primeFactors, Real.exp (Real.log (N : ℝ) ^ ζ) < (p : ℝ) := by
  unfold KcThm114.Rough
  constructor
  · rintro (h | h) p hp
    · subst h; simp at hp
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have : m.minFac ≤ p := Nat.minFac_le_of_dvd hp'.two_le (Nat.dvd_of_mem_primeFactors hp)
      exact lt_of_lt_of_le h (by exact_mod_cast this)
  · intro h
    by_cases h1 : m = 1
    · exact Or.inl h1
    · right
      exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd m, by omega⟩)

theorem sum_dyadic (f : ℕ → ℂ) (U : ℕ) (K : ℕ) :
    ∑ i ∈ range K, ∑ m ∈ Ioc (U * 2 ^ i) (U * 2 ^ (i + 1)), f m = ∑ m ∈ Ioc U (U * 2 ^ K), f m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, sum_Ioc_consecutive _ (by
        calc U = U * 2 ^ 0 := by ring
          _ ≤ U * 2 ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))]

/-- The decomposition of the coprime part of `T₃` into dyadic bilinear sums. -/
theorem t3cop_eq (N k : ℕ) (lam : ℕ → ℝ) (ζ : ℝ) (U V K : ℕ) (V₀ : ℝ)
    (S : Finset ℕ) (J T : ℕ → ℝ × ℝ)
    (hS : S ⊆ KcThm114.Aset N k lam) (hT : ∀ a, (T a).1 < (T a).2)
    (hUK : N ≤ U * 2 ^ K) (hVK : N ≤ V * 2 ^ K)
    (hL : 0 < Real.log (N : ℝ)) (hV : 0 < KcThm26.Vmass N k lam) :
    T3cop (Real.exp (Real.log (N : ℝ) ^ ζ)) N U V V₀ (Fcells N S J) =
      ((Real.log (N : ℝ) ^ 2 * KcThm26.Vmass N k lam : ℝ) : ℂ) *
        ∑ i ∈ range K, ∑ j ∈ range K,
          BilSum N k lam ζ (U * 2 ^ i) (U * 2 ^ (i + 1)) (V * 2 ^ j) (V * 2 ^ (j + 1))
            (betaJ N (Real.exp (Real.log (N : ℝ) ^ ζ)) V₀ (V * 2 ^ j) (V * 2 ^ (j + 1)))
            (cPr N) (Ihat S J T) := by
  set z := Real.exp (Real.log (N : ℝ) ^ ζ)
  set L := Real.log (N : ℝ)
  set Vm := KcThm26.Vmass N k lam
  -- the summand of BilSum, as a function of (m, n), without the range of n in β
  set G : ℕ → ℕ → ℂ := fun m n =>
    ∑ a ∈ (KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
        (Ihat S J T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (Ihat S J T a).2),
      nuc N ζ m * (if Nat.Coprime n N then cV V₀ n * Rz z n / ((L : ℝ) : ℂ) else 0) *
        cPr N ((N - m * n) / a) / (Vm : ℂ) with hG
  have hbox : ∀ i j, BilSum N k lam ζ (U * 2 ^ i) (U * 2 ^ (i + 1)) (V * 2 ^ j) (V * 2 ^ (j + 1))
      (betaJ N z V₀ (V * 2 ^ j) (V * 2 ^ (j + 1))) (cPr N) (Ihat S J T) =
      ∑ m ∈ Ioc (U * 2 ^ i) (U * 2 ^ (i + 1)), ∑ n ∈ Ioc (V * 2 ^ j) (V * 2 ^ (j + 1)), G m n := by
    intro i j
    unfold BilSum
    refine sum_congr rfl fun m _ => sum_congr rfl fun n hn => sum_congr rfl fun a _ => ?_
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    simp only [betaJ]
    by_cases hc : Nat.Coprime n N
    · rw [if_pos ⟨h1, h2, hc⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.2.2), if_neg hc]
  have hdy : ∑ i ∈ range K, ∑ j ∈ range K,
      ∑ m ∈ Ioc (U * 2 ^ i) (U * 2 ^ (i + 1)), ∑ n ∈ Ioc (V * 2 ^ j) (V * 2 ^ (j + 1)), G m n =
      ∑ m ∈ Ioc U (U * 2 ^ K), ∑ n ∈ Ioc V (V * 2 ^ K), G m n := by
    have hin : ∀ i, ∑ j ∈ range K, ∑ m ∈ Ioc (U * 2 ^ i) (U * 2 ^ (i + 1)),
        ∑ n ∈ Ioc (V * 2 ^ j) (V * 2 ^ (j + 1)), G m n =
        ∑ m ∈ Ioc (U * 2 ^ i) (U * 2 ^ (i + 1)), ∑ n ∈ Ioc V (V * 2 ^ K), G m n := by
      intro i
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_dyadic (G m) V K
    simp_rw [hin]
    exact sum_dyadic (fun m => ∑ n ∈ Ioc V (V * 2 ^ K), G m n) U K
  simp_rw [hbox]
  rw [hdy]
  -- restrict to `[1, N]`
  have hGz : ∀ m n, N ≤ m * n → G m n = 0 := by
    intro m n h
    refine sum_eq_zero fun a ha => ?_
    exact absurd (mem_filter.mp ha).2.1 (by omega)
  have hrestr : ∑ m ∈ Ioc U (U * 2 ^ K), ∑ n ∈ Ioc V (V * 2 ^ K), G m n =
      ∑ m ∈ Icc (U + 1) N, ∑ n ∈ Icc (V + 1) N, G m n := by
    have e1 : Icc (U + 1) N = Ioc U N := by ext x; simp only [mem_Icc, mem_Ioc]; omega
    have e2 : Icc (V + 1) N = Ioc V N := by ext x; simp only [mem_Icc, mem_Ioc]; omega
    rw [e1, e2]
    symm
    refine sum_subset_zero_on_sdiff (Ioc_subset_Ioc_right hUK) ?_ (fun m hmI => ?_)
    · intro m hm
      obtain ⟨hm1, hm2⟩ := mem_sdiff.mp hm
      have hmN : N < m := by
        by_contra h; exact hm2 (mem_Ioc.mpr ⟨(mem_Ioc.mp hm1).1, by omega⟩)
      refine sum_eq_zero fun n hn => hGz m n ?_
      have : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
      nlinarith
    · refine sum_subset_zero_on_sdiff (Ioc_subset_Ioc_right hVK) ?_ (fun n _ => rfl)
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_sdiff.mp hn
      have hnN : N < n := by
        by_contra h; exact hn2 (mem_Ioc.mpr ⟨(mem_Ioc.mp hn1).1, by omega⟩)
      refine hGz m n ?_
      have : 1 ≤ m := by have := (mem_Ioc.mp hmI).1; omega
      nlinarith
  rw [hrestr, mul_sum]
  unfold T3cop
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hm1 : 1 ≤ m := by have := (mem_Icc.mp hm).1; omega
  have hn1 : 1 ≤ n := by have := (mem_Icc.mp hn).1; omega
  have hLc : ((L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hVc : ((Vm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  -- the per-pair identity
  have hrz : Rz z m = if KcThm114.Rough N ζ m then 1 else 0 := by
    unfold Rz
    by_cases h : ∀ p ∈ m.primeFactors, z < (p : ℝ)
    · rw [if_pos h, if_pos ((rough_iff_rz N ζ hm1).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((rough_iff_rz N ζ hm1).mp h'))]
  by_cases hcop : Nat.Coprime m N ∧ Nat.Coprime n N
  · rw [if_pos hcop]
    simp only [hG]
    rw [mul_sum]
    unfold Fcells
    rw [mul_sum]
    -- both sides are sums over multipliers; match them
    symm
    rw [← sum_filter_add_sum_filter_not ((KcThm114.Aset N k lam).filter _) (fun a => a ∈ S)]
    have hnS : ∑ a ∈ ((KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
        (Ihat S J T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (Ihat S J T a).2)).filter
          (fun a => a ∉ S), ((L ^ 2 * Vm : ℝ) : ℂ) *
        (nuc N ζ m * (if Nat.Coprime n N then cV V₀ n * Rz z n / ((L : ℝ) : ℂ) else 0) *
          cPr N ((N - m * n) / a) / (Vm : ℂ)) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
      obtain ⟨_, _, _, h3, h4⟩ := mem_filter.mp ha1
      simp only [Ihat, if_neg ha2] at h3 h4
      have := hT a; linarith
    rw [hnS, add_zero]
    have hset : ((KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
        (Ihat S J T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (Ihat S J T a).2)).filter
          (fun a => a ∈ S) =
        (S.filter (fun a => m * n ≤ N ∧ a ∣ N - m * n ∧ Nat.Prime ((N - m * n) / a) ∧
          (J a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (J a).2)) ∪
        ((S.filter (fun a => m * n < N ∧ a ∣ N - m * n ∧ ¬ Nat.Prime ((N - m * n) / a) ∧
          (J a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (J a).2))) := by
      ext a
      have hI : a ∈ S → Ihat S J T a = J a := fun h => if_pos h
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_union, Finset.mem_filter,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨hA, hlt, hd, h3, h4⟩, haS⟩
        rw [hI haS] at h3 h4
        by_cases hp : Nat.Prime ((N - m * n) / a)
        · exact Or.inl ⟨haS, hlt.le, hd, hp, h3, h4⟩
        · exact Or.inr ⟨haS, hlt, hd, hp, h3, h4⟩
      · rintro (⟨haS, hle, hd, hp, h3, h4⟩ | ⟨haS, hlt, hd, hp, h3, h4⟩)
        · have hlt : m * n < N := by
            rcases Nat.lt_or_ge (m * n) N with h | h
            · exact h
            · exfalso
              have : N - m * n = 0 := by omega
              rw [this, Nat.zero_div] at hp
              exact Nat.not_prime_zero hp
          exact ⟨⟨hS haS, hlt, hd, by rw [hI haS]; exact h3, by rw [hI haS]; exact h4⟩, haS⟩
        · exact ⟨⟨hS haS, hlt, hd, by rw [hI haS]; exact h3, by rw [hI haS]; exact h4⟩, haS⟩
    rw [hset, sum_union]
    · have hzero : ∑ a ∈ S.filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
          ¬ Nat.Prime ((N - m * n) / a) ∧
          (J a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (J a).2), ((L ^ 2 * Vm : ℝ) : ℂ) *
          (nuc N ζ m * (if Nat.Coprime n N then cV V₀ n * Rz z n / ((L : ℝ) : ℂ) else 0) *
            cPr N ((N - m * n) / a) / (Vm : ℂ)) = 0 := by
        refine sum_eq_zero fun a ha => ?_
        have hp := (mem_filter.mp ha).2.2.2.1
        simp [cPr, hp]
      rw [hzero, add_zero]
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨_, hle, _, hp, _, _⟩ := mem_filter.mp ha
      have hqN : (N - m * n) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have hnuc : nuc N ζ m = ((ArithmeticFunction.moebius m : ℤ) : ℂ) * Rz z m := by
        unfold nuc; rw [hrz]
        by_cases hr : KcThm114.Rough N ζ m <;> simp [hr, hcop.1]
      rw [hnuc, if_pos hcop.2]
      simp only [cPr, if_pos (And.intro hp hqN), Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_div]
      have hLc' : ((Real.log (N : ℝ) : ℝ) : ℂ) ≠ 0 := hLc
      simp only [L]
      field_simp
    · rw [disjoint_left]
      intro a h1 h2
      exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h1).2.2.2.1
  · rw [if_neg hcop]
    simp only [hG]
    rw [mul_sum]
    symm
    refine sum_eq_zero fun a _ => ?_
    by_cases hm' : Nat.Coprime m N
    · have hn' : ¬ Nat.Coprime n N := fun h => hcop ⟨hm', h⟩
      simp [hn']
    · simp [nuc, hm']

end KcSec10.TypeI
