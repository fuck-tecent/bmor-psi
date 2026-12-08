import Mathlib
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Sieve
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Mertens

/-! Region H: Hardy-Ramanujan induction on squarefree cofactors, uniform in the coefficient. -/

open Finset

namespace KcSieve
noncomputable section

/-- squarefree m up to Y with exactly k prime factors, coprime to b, with |a m + b| prime -/
def Nf (b : ℤ) (a k Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter (fun m : ℕ => Squarefree m ∧ m.primeFactors.card = k ∧
    Nat.Coprime m b.natAbs ∧ ((a:ℤ) * (m:ℤ) + b).natAbs.Prime)

theorem Nf_rec (b : ℤ) (a k Y : ℕ) :
    k * (Nf b a (k+1) Y).card ≤
      ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
        (Nf b (a * l) k (Y / l)).card := by
  classical
  have h1 : ∀ m ∈ Nf b a (k+1) Y, k ≤ (((Finset.Icc 1 Y).filter
      (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y)).filter (fun l => l ∣ m)).card := by
    intro m hm
    obtain ⟨hmI, hmsq, hmk, hmcop, hmP⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmI
    have hsub : m.primeFactors.filter (fun l => l * l ≤ Y) ⊆
        ((Finset.Icc 1 Y).filter
          (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y)).filter (fun l => l ∣ m) := by
      intro l hl
      obtain ⟨hlm, hlY⟩ := Finset.mem_filter.mp hl
      have hlP := Nat.prime_of_mem_primeFactors hlm
      have hld := Nat.dvd_of_mem_primeFactors hlm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hlP.one_le, (Nat.le_of_dvd (by omega) hld).trans hmY⟩, hlP, ?_, hlY⟩, hld⟩
      intro hlb
      have h3 : l ∣ Nat.gcd m b.natAbs := Nat.dvd_gcd hld hlb
      rw [hmcop] at h3
      exact hlP.one_lt.ne' (Nat.dvd_one.mp h3)
    have hbig : (m.primeFactors.filter (fun l => ¬ l * l ≤ Y)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro l1 hl1 l2 hl2
      obtain ⟨h1m, h1Y⟩ := Finset.mem_filter.mp hl1
      obtain ⟨h2m, h2Y⟩ := Finset.mem_filter.mp hl2
      by_contra hne
      have hP1 := Nat.prime_of_mem_primeFactors h1m
      have hP2 := Nat.prime_of_mem_primeFactors h2m
      have hcop : Nat.Coprime l1 l2 := (Nat.coprime_primes hP1 hP2).mpr hne
      have hd : l1 * l2 ∣ m := hcop.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors h1m) (Nat.dvd_of_mem_primeFactors h2m)
      have hle : l1 * l2 ≤ Y := (Nat.le_of_dvd (by omega) hd).trans hmY
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h4 : l1 * l1 ≤ l1 * l2 := Nat.mul_le_mul_left l1 h.le
        omega
      · have h4 : l2 * l2 ≤ l1 * l2 := Nat.mul_le_mul_right l2 h.le
        omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := m.primeFactors)
      (fun l => l * l ≤ Y)
    have h5 := Finset.card_le_card hsub
    omega
  have h2 : ∑ m ∈ Nf b a (k+1) Y, (((Finset.Icc 1 Y).filter
      (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y)).filter (fun l => l ∣ m)).card =
      ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
        ((Nf b a (k+1) Y).filter (fun m => l ∣ m)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∀ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
      ((Nf b a (k+1) Y).filter (fun m => l ∣ m)).card ≤ (Nf b (a * l) k (Y / l)).card := by
    intro l hl
    obtain ⟨hlI, hlP, hlb, hlY⟩ := Finset.mem_filter.mp hl
    apply Finset.card_le_card_of_injOn (fun m => m / l)
    · intro m hm
      obtain ⟨hmS, hlm⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
      obtain ⟨hmI, hmsq, hmk, hmcop, hmP⟩ := Finset.mem_filter.mp hmS
      obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmI
      obtain ⟨m', rfl⟩ := hlm
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · subst h
          simp at hm1
        · exact h
      have hdiv : l * m' / l = m' := Nat.mul_div_cancel_left m' hlP.pos
      rw [Finset.mem_coe]
      change l * m' / l ∈ Nf b (a * l) k (Y / l)
      rw [hdiv]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'pos, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le hlP.pos, Nat.mul_comm]
        exact hmY
      · exact hmsq.squarefree_of_dvd (Dvd.intro_left l rfl)
      · have hlm' : ¬ l ∣ m' := by
          intro hd
          obtain ⟨t, rfl⟩ := hd
          have h4 : l * l ∣ l * (l * t) := ⟨t, by ring⟩
          have hu := hmsq l h4
          exact hlP.one_lt.ne' (Nat.isUnit_iff.mp hu)
        have hcop : Nat.Coprime l m' := (Nat.Prime.coprime_iff_not_dvd hlP).mpr hlm'
        rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
          hlP.primeFactors, Finset.card_singleton] at hmk
        omega
      · exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left l rfl) hmcop
      · have e : ((a * l : ℕ) : ℤ) * (m' : ℤ) + b = (a:ℤ) * ((l * m' : ℕ) : ℤ) + b := by
          push_cast
          ring
        rw [e]
        exact hmP
    · intro m1 hm1 m2 hm2 heq
      have hd1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm1)).2
      have hd2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm2)).2
      have heq' : m1 / l = m2 / l := heq
      calc m1 = m1 / l * l := (Nat.div_mul_cancel hd1).symm
        _ = m2 / l * l := by rw [heq']
        _ = m2 := Nat.div_mul_cancel hd2
  calc k * (Nf b a (k+1) Y).card = ∑ m ∈ Nf b a (k+1) Y, k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ m ∈ Nf b a (k+1) Y, (((Finset.Icc 1 Y).filter
          (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y)).filter (fun l => l ∣ m)).card :=
        Finset.sum_le_sum h1
    _ = _ := h2
    _ ≤ _ := Finset.sum_le_sum h3

theorem Nf_one_le (b : ℤ) (a Y : ℕ) :
    (Nf b a 1 Y).card ≤ ((Finset.Icc 1 Y).filter
      (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hmI, hmsq, hmk, hmcop, hmP⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hmI, ?_, hmP⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hmk
  have hm_eq : m = p := by
    have h3 := Nat.prod_primeFactors_of_squarefree hmsq
    rw [hp, Finset.prod_singleton] at h3
    exact h3.symm
  have hpm : p ∈ m.primeFactors := by
    rw [hp]
    exact Finset.mem_singleton_self p
  rw [hm_eq]
  exact Nat.prime_of_mem_primeFactors hpm

/-- Region H: the uniform Hardy-Ramanujan bound. -/
theorem hardy (b : ℤ) (hb0 : b ≠ 0) (hbe : Even b) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∃ c : ℝ, 1 ≤ c ∧ ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k+1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y:ℝ) /
        (Real.log ((Y:ℝ) + 16))^2 * (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k /
          (k.factorial : ℝ) := by
  obtain ⟨K1, hK1, hS⟩ := two_linear_upper b hb0 hbe
  obtain ⟨c, hc, hKI⟩ := key_ineq
  have hpar2 : 2 ∣ b.natAbs := by
    obtain ⟨t, ht⟩ := hbe
    refine ⟨t.natAbs, ?_⟩
    omega
  refine ⟨K1, hK1, c, hc, ?_⟩
  intro k
  induction k with
  | zero =>
    intro a Y ha hcop
    have h := hS a Y ha hcop
    have h1 : ((Nf b a 1 Y).card : ℝ) ≤ ((((Finset.Icc 1 Y).filter
        (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ) := by
      exact_mod_cast Nf_one_le b a Y
    simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact h1.trans h
  | succ k ih =>
    intro a Y ha hcop
    have hYn : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
    have h16 := log_sixteen_gt
    have hD2 : 2 < Real.log ((Y:ℝ) + 16) := by
      have : Real.log 16 ≤ Real.log ((Y:ℝ) + 16) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hD0 : 0 < Real.log ((Y:ℝ) + 16) := by linarith
    have hLL0 : 0 ≤ Real.log (Real.log ((Y:ℝ) + 16)) := Real.log_nonneg (by linarith)
    have hsa := CentralSelberg.singular_one_le a
    have hW0 : 0 ≤ (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ) := by
      apply div_nonneg (pow_nonneg (by linarith) k) (Nat.cast_nonneg _)
    have hrec : ((k+1 : ℕ) : ℝ) * ((Nf b a (k+1+1) Y).card : ℝ) ≤
        ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
          ((Nf b (a * l) (k+1) (Y / l)).card : ℝ) := by
      exact_mod_cast Nf_rec b a (k+1) Y
    have hterm : ∀ l ∈ (Finset.Icc 1 Y).filter
        (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
        ((Nf b (a * l) (k+1) (Y / l)).card : ℝ) ≤
          K1 * CentralSelberg.singular a * (Y:ℝ) *
            ((Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ)) *
            ((1 + 1/((l:ℝ) - 2)) / (l:ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16))^2) := by
      intro l hl
      obtain ⟨hlI, hlP, hlb, hlY⟩ := Finset.mem_filter.mp hl
      have hl2 : 2 < l := by
        have h2 := hlP.two_le
        rcases Nat.eq_or_lt_of_le h2 with h | h
        · exfalso
          apply hlb
          rw [← h]
          exact hpar2
        · exact h
      have hl3 : (3:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl2
      have hlpos : (0:ℝ) < (l:ℝ) := by linarith
      have hcop' : Nat.Coprime (a * l) b.natAbs :=
        Nat.Coprime.mul_left hcop ((Nat.Prime.coprime_iff_not_dvd hlP).mpr hlb)
      have h1 := ih (a * l) (Y / l) (Nat.mul_pos ha hlP.pos) hcop'
      have hs1 := singular_mul_le a l (by omega) hlP.ne_zero
      rw [singular_prime l hlP hl2] at hs1
      have hg0 : (0:ℝ) ≤ 1 + 1/((l:ℝ) - 2) := by
        have : (0:ℝ) ≤ 1/((l:ℝ) - 2) := div_nonneg zero_le_one (by linarith)
        linarith
      have hcast : (((Y / l : ℕ) : ℝ)) ≤ (Y:ℝ) / (l:ℝ) := Nat.cast_div_le
      have hy'n : (0:ℝ) ≤ ((Y / l : ℕ) : ℝ) := Nat.cast_nonneg _
      have hD'2 : 2 < Real.log (((Y / l : ℕ) : ℝ) + 16) := by
        have : Real.log 16 ≤ Real.log (((Y / l : ℕ) : ℝ) + 16) :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hD'0 : 0 < Real.log (((Y / l : ℕ) : ℝ) + 16) := by linarith
      have hyle : ((Y / l : ℕ) : ℝ) ≤ (Y:ℝ) := by
        exact_mod_cast Nat.div_le_self Y l
      have hDle : Real.log (((Y / l : ℕ) : ℝ) + 16) ≤ Real.log ((Y:ℝ) + 16) :=
        Real.log_le_log (by linarith) (by linarith)
      have hLLle : Real.log (Real.log (((Y / l : ℕ) : ℝ) + 16)) ≤
          Real.log (Real.log ((Y:ℝ) + 16)) := Real.log_le_log hD'0 hDle
      have hLL'0 : 0 ≤ Real.log (Real.log (((Y / l : ℕ) : ℝ) + 16)) :=
        Real.log_nonneg (by linarith)
      have hpw : (Real.log (Real.log (((Y / l : ℕ) : ℝ) + 16)) + c)^k ≤
          (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      have hfac : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hsal0 : (0:ℝ) ≤ CentralSelberg.singular (a * l) := by
        have := CentralSelberg.singular_one_le (a * l)
        linarith
      calc ((Nf b (a * l) (k+1) (Y / l)).card : ℝ)
          ≤ K1 * CentralSelberg.singular (a * l) * ((Y / l : ℕ) : ℝ) /
            (Real.log (((Y / l : ℕ) : ℝ) + 16))^2 *
            (Real.log (Real.log (((Y / l : ℕ) : ℝ) + 16)) + c)^k / (k.factorial : ℝ) := h1
        _ ≤ K1 * (CentralSelberg.singular a * (1 + 1/((l:ℝ) - 2))) * ((Y:ℝ) / (l:ℝ)) /
            (Real.log (((Y / l : ℕ) : ℝ) + 16))^2 *
            (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ) := by
            gcongr
        _ = _ := by
            field_simp
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have hsub : ∑ l ∈ (Finset.Icc 1 Y).filter
        (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
          ((1 + 1/((l:ℝ) - 2)) / (l:ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16))^2) ≤
        ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          ((1 + 1/((l:ℝ) - 2)) / (l:ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16))^2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        obtain ⟨hlI, hlP, hlb, hlY⟩ := Finset.mem_filter.mp hl
        refine Finset.mem_filter.mpr ⟨hlI, hlP, ?_, hlY⟩
        have h2 := hlP.two_le
        rcases Nat.eq_or_lt_of_le h2 with h | h
        · exfalso
          apply hlb
          rw [← h]
          exact hpar2
        · exact h
      · intro l hl _
        obtain ⟨hlI, hlP, hl2, hlY⟩ := Finset.mem_filter.mp hl
        have hl3 : (3:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl2
        have : (0:ℝ) ≤ 1/((l:ℝ) - 2) := div_nonneg zero_le_one (by linarith)
        apply div_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have hKI' := hKI Y
    have hpre : (0:ℝ) ≤ K1 * CentralSelberg.singular a * (Y:ℝ) *
        ((Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ)) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg hK1.le (by linarith)) hYn) hW0
    have hkey : ((k+1 : ℕ) : ℝ) * ((Nf b a (k+1+1) Y).card : ℝ) ≤
        K1 * CentralSelberg.singular a * (Y:ℝ) *
          ((Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ)) *
          ((Real.log (Real.log ((Y:ℝ) + 16)) + c) / (Real.log ((Y:ℝ) + 16))^2) := by
      calc _ ≤ _ := hrec
        _ ≤ _ := hsum
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsub.trans hKI') hpre
    have hk1 : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    have hfac : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hEq : K1 * CentralSelberg.singular a * (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 *
        (Real.log (Real.log ((Y:ℝ) + 16)) + c)^(k+1) / (((k+1).factorial : ℕ) : ℝ) =
        (K1 * CentralSelberg.singular a * (Y:ℝ) *
          ((Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ)) *
          ((Real.log (Real.log ((Y:ℝ) + 16)) + c) / (Real.log ((Y:ℝ) + 16))^2)) /
            ((k+1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hEq, le_div_iff₀ hk1]
    linarith

end
end KcSieve
