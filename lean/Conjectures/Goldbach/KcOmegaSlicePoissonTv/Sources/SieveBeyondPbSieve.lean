import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

-- Source: KcOmegaSieveBeyondPb.Euler by socralee.
section
open Finset OAI.Problem337

namespace KcSieve
noncomputable section

def ew (Q : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  if (∀ p ∈ d.primeFactors, Q < p) then z^(ArithmeticFunction.cardFactors d) / (d:ℝ)^2 else 0

theorem ew_nonneg (Q : ℕ) (z : ℝ) (hz : 0 ≤ z) (d : ℕ) : 0 ≤ ew Q z d := by
  unfold ew
  split_ifs
  · positivity
  · exact le_rfl

theorem ew_one (Q : ℕ) (z : ℝ) : ew Q z 1 = 1 := by
  unfold ew
  simp

theorem ew_zero (Q : ℕ) (z : ℝ) : ew Q z 0 = 0 := by
  unfold ew
  simp

theorem ew_mul (Q : ℕ) (z : ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    ew Q z (m * n) = ew Q z m * ew Q z n := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [zero_mul, ew_zero, zero_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [mul_zero, ew_zero, mul_zero]
  have hmr : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold ew
  rw [Nat.primeFactors_mul hm.ne' hn.ne', ArithmeticFunction.cardFactors_mul hm.ne' hn.ne']
  by_cases h1 : ∀ p ∈ m.primeFactors, Q < p
  · by_cases h2 : ∀ p ∈ n.primeFactors, Q < p
    · have h12 : ∀ p ∈ m.primeFactors ∪ n.primeFactors, Q < p := by
        intro p hp
        rcases Finset.mem_union.mp hp with h3 | h3
        · exact h1 p h3
        · exact h2 p h3
      rw [if_pos h12, if_pos h1, if_pos h2]
      push_cast
      rw [pow_add]
      field_simp
    · have h12 : ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, Q < p :=
        fun h3 => h2 (fun p hp => h3 p (Finset.mem_union_right _ hp))
      rw [if_neg h12, if_neg h2, mul_zero]
  · have h12 : ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, Q < p :=
      fun h3 => h1 (fun p hp => h3 p (Finset.mem_union_left _ hp))
    rw [if_neg h12, if_neg h1, zero_mul]

theorem ew_prime_pow (Q : ℕ) (z : ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ew Q z (p^j) = if Q < p then (z / (p:ℝ)^2)^j else (if j = 0 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [pow_zero, ew_one]
    simp
  · unfold ew
    rw [Nat.primeFactors_prime_pow hj.ne' hp, ArithmeticFunction.cardFactors_apply_prime_pow hp]
    by_cases hQ : Q < p
    · have h1 : ∀ q ∈ ({p} : Finset ℕ), Q < q := by
        intro q hq
        rw [Finset.mem_singleton.mp hq]
        exact hQ
      rw [if_pos h1, if_pos hQ, div_pow]
      congr 1
      push_cast
      ring
    · have h1 : ¬ ∀ q ∈ ({p} : Finset ℕ), Q < q :=
        fun h => hQ (h p (Finset.mem_singleton_self p))
      rw [if_neg h1, if_neg hQ, if_neg hj.ne']

theorem geom_le (q q0 : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ q0) (h2 : q0 < 1) :
    (1 - q)⁻¹ ≤ 1 + q / (1 - q0) := by
  have hd : 0 < 1 - q := by linarith
  have hd0 : 0 < 1 - q0 := by linarith
  have ht0 : 0 ≤ q / (1 - q0) := div_nonneg h0 hd0.le
  have ht : q / (1 - q0) * (1 - q0) = q := div_mul_cancel₀ q hd0.ne'
  rw [← one_div, div_le_iff₀ hd]
  nlinarith [mul_nonneg ht0 (by linarith : (0:ℝ) ≤ q0 - q)]

theorem ew_local (Q : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz : z < ((Q:ℝ)+1)^2) {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ => ‖ew Q z (p^j)‖) ∧
    ∑' j : ℕ, ew Q z (p^j) ≤ Real.exp (z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹) := by
  have hQ1 : (0:ℝ) < ((Q:ℝ)+1)^2 := by positivity
  have hq1 : z / ((Q:ℝ)+1)^2 < 1 := by
    rw [div_lt_one hQ1]
    exact hz
  have hd0 : 0 < 1 - z / ((Q:ℝ)+1)^2 := by linarith
  have hpp : (0:ℝ) < (p:ℝ)^2 := by
    have : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp.pos
    positivity
  have hκ0 : 0 ≤ z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹ := by positivity
  by_cases hQ : Q < p
  · have hq0 : 0 ≤ z / (p:ℝ)^2 := by positivity
    have hpQ : ((Q:ℝ)+1)^2 ≤ (p:ℝ)^2 := by
      have h3 : (Q:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast hQ
      exact pow_le_pow_left₀ (by positivity) h3 2
    have hq0' : z / (p:ℝ)^2 ≤ z / ((Q:ℝ)+1)^2 := div_le_div_of_nonneg_left hz0 hQ1 hpQ
    have hq : z / (p:ℝ)^2 < 1 := lt_of_le_of_lt hq0' hq1
    have hfun : (fun j : ℕ => ew Q z (p^j)) = fun j => (z / (p:ℝ)^2)^j := by
      funext j
      rw [ew_prime_pow Q z hp j, if_pos hQ]
    constructor
    · have hs0 : Summable (fun j : ℕ => ew Q z (p^j)) := by
        rw [hfun]
        exact summable_geometric_of_lt_one hq0 hq
      exact hs0.norm
    · rw [hfun, tsum_geometric_of_lt_one hq0 hq]
      have h3 := geom_le (z / (p:ℝ)^2) (z / ((Q:ℝ)+1)^2) hq0 hq0' hq1
      have e : z / (p:ℝ)^2 / (1 - z / ((Q:ℝ)+1)^2) =
          z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹ := by
        field_simp
      rw [e] at h3
      have h4 := Real.add_one_le_exp (z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹)
      linarith
  · have hfun : (fun j : ℕ => ew Q z (p^j)) = fun j => if j = 0 then (1:ℝ) else 0 := by
      funext j
      rw [ew_prime_pow Q z hp j, if_neg hQ]
    constructor
    · have hs0 : Summable (fun j : ℕ => ew Q z (p^j)) := by
        rw [hfun]
        apply summable_of_ne_finset_zero (s := {0})
        intro j hj
        rw [Finset.mem_singleton] at hj
        simp [hj]
      exact hs0.norm
    · rw [hfun, tsum_ite_eq]
      exact Real.one_le_exp hκ0

theorem euler_bound (Q : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz : z < ((Q:ℝ)+1)^2) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ,
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, Q < p),
        z^(ArithmeticFunction.cardFactors d) / (d:ℝ)^2 ≤ M := by
  have hQ1 : (0:ℝ) < ((Q:ℝ)+1)^2 := by positivity
  have hq1 : z / ((Q:ℝ)+1)^2 < 1 := by
    rw [div_lt_one hQ1]
    exact hz
  have hd0 : 0 < 1 - z / ((Q:ℝ)+1)^2 := by linarith
  have hκ0 : 0 ≤ z / (1 - z / ((Q:ℝ)+1)^2) := div_nonneg hz0 hd0.le
  refine ⟨Real.exp (z / (1 - z / ((Q:ℝ)+1)^2) * 2), Real.exp_pos _, ?_⟩
  intro N
  have hsm : ∀ d ∈ Finset.Icc 1 N, d ∈ (N+1).smoothNumbers := by
    intro d hd
    have h3 := Finset.mem_Icc.mp hd
    exact Nat.mem_smoothNumbers_of_lt h3.1 (by omega)
  have H := smooth_sum_le_euler_product (ew Q z) (ew_nonneg Q z hz0) (ew_one Q z)
    (fun h => ew_mul Q z h) (fun hp => (ew_local Q z hz0 hz hp).1) (N+1) (Finset.Icc 1 N) hsm
  have hS : ∑ p ∈ (N+1).primesBelow, (((p:ℝ)^2)⁻¹) ≤ 2 := by
    have h3 := sum_Ioo_inv_sq_le (α := ℝ) 0 (N+1)
    have h4 : ∑ p ∈ (N+1).primesBelow, (((p:ℝ)^2)⁻¹) ≤
        ∑ i ∈ Finset.Ioo 0 (N+1), (((i:ℝ)^2)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have h5 := Nat.mem_primesBelow.mp hp
        rw [Finset.mem_Ioo]
        exact ⟨h5.2.pos, h5.1⟩
      · intro i _ _
        positivity
    norm_num at h3
    linarith
  calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, Q < p),
        z^(ArithmeticFunction.cardFactors d) / (d:ℝ)^2
      = ∑ d ∈ Finset.Icc 1 N, ew Q z d := by
        rw [Finset.sum_filter]
        rfl
    _ ≤ ∏ p ∈ (N+1).primesBelow, ∑' j : ℕ, ew Q z (p ^ j) := H
    _ ≤ ∏ p ∈ (N+1).primesBelow,
          Real.exp (z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹) := by
        apply Finset.prod_le_prod₀
        · intro p _
          exact tsum_nonneg (fun j => ew_nonneg Q z hz0 _)
        · intro p hp
          exact (ew_local Q z hz0 hz (Nat.mem_primesBelow.mp hp).2).2
    _ = Real.exp (∑ p ∈ (N+1).primesBelow,
          z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (z / (1 - z / ((Q:ℝ)+1)^2) * 2) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hS hκ0

end
end KcSieve

end

-- Source: KcOmegaSieveBeyondPb.Sieve by socralee.
section
open Finset OAI OAI.Problem337

namespace KcSieve
noncomputable section

theorem singular_mul_le (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    CentralSelberg.singular (m * n) ≤ CentralSelberg.singular m * CentralSelberg.singular n := by
  unfold CentralSelberg.singular
  have hone : ∀ p ∈ n.primeFactors.filter (fun p => 2 < p), (1:ℝ) ≤ 1 + 1/((p:ℝ)-2) := by
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have : (0:ℝ) ≤ 1/((p:ℝ)-2) := by
      apply div_nonneg zero_le_one
      linarith
    linarith
  have hpos : ∀ p ∈ m.primeFactors.filter (fun p => 2 < p), (0:ℝ) ≤ 1 + 1/((p:ℝ)-2) := by
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have : (0:ℝ) ≤ 1/((p:ℝ)-2) := by
      apply div_nonneg zero_le_one
      linarith
    linarith
  rw [Nat.primeFactors_mul hm hn, Finset.filter_union]
  rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg hpos)
  apply Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset
  · intro p hp
    have := hone p (Finset.sdiff_subset hp)
    linarith
  · intro p hp _
    exact hone p hp

theorem singular_prime (l : ℕ) (hl : l.Prime) (h2 : 2 < l) :
    CentralSelberg.singular l = 1 + 1/((l:ℝ)-2) := by
  unfold CentralSelberg.singular
  rw [Nat.Prime.primeFactors hl, Finset.filter_singleton, if_pos h2, Finset.prod_singleton]

def TRoot (a : ℕ) (b : ℤ) (d : ℕ) :=
  {x : ZMod d // x * ((a : ZMod d) * x + (b : ZMod d)) = 0}

def tRootCount (a : ℕ) (b : ℤ) (d : ℕ) : ℕ :=
  Nat.card (TRoot a b d)

def tRootEquiv (a : ℕ) (b : ℤ) (m n : ℕ) (hmn : m.Coprime n) :
    TRoot a b (m * n) ≃ TRoot a b m × TRoot a b n := by
  let e := ZMod.chineseRemainder hmn
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((a : ZMod (m * n)) * x + (b : ZMod (m * n))) = 0 ↔
    (e x).1 * ((a : ZMod m) * (e x).1 + (b : ZMod m)) = 0 ∧
      (e x).2 * ((a : ZMod n) * (e x).2 + (b : ZMod n)) = 0
  have h := e.injective.eq_iff
    (a := x * ((a : ZMod (m * n)) * x + (b : ZMod (m * n)))) (b := 0)
  simpa only [map_mul, map_add, map_natCast, map_intCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.add_def, Prod.fst_natCast, Prod.snd_natCast, Prod.fst_intCast,
    Prod.snd_intCast, Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using h.symm

theorem tRootCount_mul (a : ℕ) (b : ℤ) (m n : ℕ) (hmn : m.Coprime n) :
    tRootCount a b (m * n) = tRootCount a b m * tRootCount a b n := by
  unfold tRootCount
  rw [Nat.card_congr (tRootEquiv a b m n hmn), Nat.card_prod]

theorem tRootCount_one (a : ℕ) (b : ℤ) : tRootCount a b 1 = 1 := by
  unfold tRootCount TRoot
  have e : {x : ZMod 1 // x * ((a : ZMod 1) * x + (b : ZMod 1)) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]

theorem tRootCount_prod_primes (a : ℕ) (b : ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    tRootCount a b (∏ p ∈ s, p) = ∏ p ∈ s, tRootCount a b p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tRootCount_one]
  | @insert p s hp ih =>
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply (Nat.coprime_primes hpp (hsp q hq)).mpr
        intro heq
        exact hp (heq ▸ hq)
      rw [Finset.prod_insert hp, tRootCount_mul a b p _ hcop, ih hsp, Finset.prod_insert hp]

theorem tRootCount_squarefree (a : ℕ) (b : ℤ) (d : ℕ) (hd : Squarefree d) :
    tRootCount a b d = ∏ p ∈ d.primeFactors, tRootCount a b p := by
  calc
    tRootCount a b d = tRootCount a b (∏ p ∈ d.primeFactors, p) := by
          rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, tRootCount a b p :=
      tRootCount_prod_primes a b d.primeFactors
        (fun p hp => (Nat.mem_primeFactors.mp hp).1)

theorem tRootCount_eq_filter_card (a : ℕ) (b : ℤ) (d : ℕ) [NeZero d] :
    tRootCount a b d =
      (Finset.univ.filter
        (fun x : ZMod d => x * ((a : ZMod d) * x + (b : ZMod d)) = 0)).card := by
  classical
  unfold tRootCount TRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem tRootCount_prime (a : ℕ) (b : ℤ) (p : ℕ) (hp : p.Prime)
    (hcop : Nat.Coprime a b.natAbs) :
    tRootCount a b p = if p ∣ a * b.natAbs then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hbz : ((b : ZMod p) = 0) ↔ p ∣ b.natAbs := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  rw [tRootCount_eq_filter_card]
  by_cases ha : p ∣ a
  · have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr ha
    have hb : ¬ p ∣ b.natAbs := by
      intro hb
      have h1 : p ∣ Nat.gcd a b.natAbs := Nat.dvd_gcd ha hb
      rw [hcop] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    have hb0 : (b : ZMod p) ≠ 0 := fun hz => hb (hbz.mp hz)
    have hset : (Finset.univ.filter
        (fun x : ZMod p => x * ((a : ZMod p) * x + (b : ZMod p)) = 0)) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [ha0, zero_mul, zero_add, mul_eq_zero]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h hb0
      · intro h
        exact Or.inl h
    rw [hset, Finset.card_singleton, if_pos (Dvd.dvd.mul_right ha _)]
  · have ha0 : (a : ZMod p) ≠ 0 := fun hz => ha ((ZMod.natCast_eq_zero_iff a p).mp hz)
    by_cases hb : p ∣ b.natAbs
    · have hb0 : (b : ZMod p) = 0 := hbz.mpr hb
      have hset : (Finset.univ.filter
          (fun x : ZMod p => x * ((a : ZMod p) * x + (b : ZMod p)) = 0)) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [hb0, add_zero, mul_eq_zero, mul_eq_zero]
        constructor
        · rintro (h | h | h)
          · exact h
          · exact absurd h ha0
          · exact h
        · intro h
          exact Or.inl h
      rw [hset, Finset.card_singleton, if_pos (Dvd.dvd.mul_left hb _)]
    · have hb0 : (b : ZMod p) ≠ 0 := fun hz => hb (hbz.mp hz)
      have hset : (Finset.univ.filter
          (fun x : ZMod p => x * ((a : ZMod p) * x + (b : ZMod p)) = 0)) =
            {0, -(b : ZMod p) * (a : ZMod p)⁻¹} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, mul_eq_zero]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · right
            have h2 : (a : ZMod p) * x = -(b : ZMod p) := by
              linear_combination h
            calc x = (a : ZMod p)⁻¹ * ((a : ZMod p) * x) := by
                  rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
              _ = -(b : ZMod p) * (a : ZMod p)⁻¹ := by rw [h2, mul_comm]
        · rintro (h | h)
          · exact Or.inl h
          · right
            rw [h]
            calc (a : ZMod p) * (-(b : ZMod p) * (a : ZMod p)⁻¹) + (b : ZMod p)
                = -(b : ZMod p) * ((a : ZMod p) * (a : ZMod p)⁻¹) + (b : ZMod p) := by ring
              _ = 0 := by rw [mul_inv_cancel₀ ha0]; ring
      have hne : (0 : ZMod p) ∉ ({-(b : ZMod p) * (a : ZMod p)⁻¹} : Finset (ZMod p)) := by
        rw [Finset.mem_singleton]
        intro h
        have h3 : -(b : ZMod p) * (a : ZMod p)⁻¹ = 0 := h.symm
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact hb0 (neg_eq_zero.mp h4)
        · exact ha0 (inv_eq_zero.mp h4)
      have hnd : ¬ p ∣ a * b.natAbs := by
        intro hd
        rcases hp.dvd_mul.mp hd with h1 | h1
        · exact ha h1
        · exact hb h1
      rw [hset, Finset.card_insert_of_notMem hne, Finset.card_singleton, if_neg hnd]

theorem tRootCount_eq_goldbach (a : ℕ) (b : ℤ) (d : ℕ) (hcop : Nat.Coprime a b.natAbs)
    (hd : Squarefree d) :
    tRootCount a b d = goldbachSieveRootCount (a * b.natAbs) d := by
  rw [tRootCount_squarefree a b d hd, goldbachSieveRootCount_squarefree (a * b.natAbs) d hd]
  apply Finset.prod_congr rfl
  intro p hp
  rw [tRootCount_prime a b p (Nat.mem_primeFactors.mp hp).1 hcop]

def tpoly (a : ℕ) (b : ℤ) (s : ℕ) : ℕ := s * ((a:ℤ) * (s:ℤ) + b).natAbs

theorem tpoly_dvd_iff (a : ℕ) (b : ℤ) (d s : ℕ) :
    d ∣ tpoly a b s ↔
      (s : ZMod d) * ((a : ZMod d) * (s : ZMod d) + (b : ZMod d)) = 0 := by
  have h1 : (d ∣ tpoly a b s) ↔ ((d:ℤ) ∣ (s:ℤ) * ((a:ℤ) * (s:ℤ) + b)) := by
    unfold tpoly
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
  rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

theorem tpoly_count_discrepancy (a : ℕ) (b : ℤ) (Y d : ℕ) [NeZero d] :
    |(((Finset.Icc 1 Y).filter (fun s : ℕ => d ∣ tpoly a b s)).card : ℝ) -
      (Y:ℝ) * tRootCount a b d / d| ≤ tRootCount a b d := by
  classical
  have hI : Finset.Icc 1 Y = Finset.Ico 1 (1 + Y) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hfilt : (Finset.Icc 1 Y).filter (fun s : ℕ => d ∣ tpoly a b s) =
      (Finset.Ico 1 (1 + Y)).filter
        (fun s : ℕ => (s : ZMod d) * ((a : ZMod d) * (s : ZMod d) + (b : ZMod d)) = 0) := by
    rw [← hI]
    apply Finset.filter_congr
    intro s _
    exact tpoly_dvd_iff a b d s
  rw [hfilt, tRootCount_eq_filter_card]
  exact zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * ((a : ZMod d) * x + (b : ZMod d)) = 0) 1 Y

theorem tpoly_density_discrepancy (a : ℕ) (b : ℤ) (Y d : ℕ) [NeZero d]
    (hcop : Nat.Coprime a b.natAbs) (hd : Squarefree d) :
    |(((Finset.Icc 1 Y).filter (fun s : ℕ => d ∣ tpoly a b s)).card : ℝ) -
      goldbachSieveDensity (a * b.natAbs) d * (Y:ℝ)| ≤
        goldbachSieveRootCount (a * b.natAbs) d := by
  have h := tpoly_count_discrepancy a b Y d
  rw [tRootCount_eq_goldbach a b d hcop hd] at h
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_div_assoc, mul_comm] using h

def tsieve (a : ℕ) (b : ℤ) (Y P : ℕ) (hP : Squarefree P) (hpar : 2 ∣ a * b.natAbs) :
    BoundingSieve where
  support := (Finset.Icc 1 Y).image (tpoly a b)
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := PrimePairSieve.fiberWeight (Finset.Icc 1 Y) (tpoly a b)
  weights_nonneg := fun n => PrimePairSieve.fiberWeight_nonneg _ _ n
  totalMass := (Y : ℝ)
  nu := goldbachSieveDensity (a * b.natAbs)
  nu_mult := goldbachSieveDensity_isMultiplicative (a * b.natAbs)
  nu_pos_of_prime := fun p hp _ => goldbachSieveDensity_prime_pos (a * b.natAbs) p hp
  nu_lt_one_of_prime := fun p hp _ =>
    goldbachSieveDensity_prime_lt_one (a * b.natAbs) p hp (fun _ => hpar)

theorem tsieve_multSum (a : ℕ) (b : ℤ) (Y P : ℕ) (hP : Squarefree P)
    (hpar : 2 ∣ a * b.natAbs) (d : ℕ) :
    (tsieve a b Y P hP hpar).multSum d =
      ((((Finset.Icc 1 Y).filter (fun s : ℕ => d ∣ tpoly a b s)).card : ℕ) : ℝ) :=
  PrimePairSieve.sum_fiberWeight_indicator _ _ (fun y => d ∣ y)

theorem tsieve_siftedSum (a : ℕ) (b : ℤ) (Y P : ℕ) (hP : Squarefree P)
    (hpar : 2 ∣ a * b.natAbs) :
    (tsieve a b Y P hP hpar).siftedSum =
      ((((Finset.Icc 1 Y).filter (fun s : ℕ => P.Coprime (tpoly a b s))).card : ℕ) : ℝ) :=
  PrimePairSieve.sum_fiberWeight_indicator _ _ (fun y => P.Coprime y)

theorem tsieve_rem (a : ℕ) (b : ℤ) (Y P : ℕ) (hP : Squarefree P)
    (hpar : 2 ∣ a * b.natAbs) (d : ℕ) :
    (tsieve a b Y P hP hpar).rem d =
      ((((Finset.Icc 1 Y).filter (fun s : ℕ => d ∣ tpoly a b s)).card : ℕ) : ℝ) -
        goldbachSieveDensity (a * b.natAbs) d * (Y : ℝ) := by
  rw [BoundingSieve.rem, tsieve_multSum]
  rfl

theorem tsieve_normalizer (a : ℕ) (b : ℤ) (Y P z : ℕ) (hP : Squarefree P)
    (hpar : 2 ∣ a * b.natAbs) :
    SelbergOptimal.normalizer (tsieve a b Y P hP hpar) z =
      GoldbachSelberg.denominator (a * b.natAbs) P z := by
  unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
  apply sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl

theorem tsieve_rem_lcm_bound (a : ℕ) (b : ℤ) (Y P : ℕ) (hP : Squarefree P)
    (hpar : 2 ∣ a * b.natAbs) (hcop : Nat.Coprime a b.natAbs)
    (u : ℕ) (hu : u ∈ P.divisors) (v : ℕ) (hv : v ∈ P.divisors) :
    |(tsieve a b Y P hP hpar).rem (Nat.lcm u v)| ≤
      (2 : ℝ) ^ u.primeFactors.card * (2 : ℝ) ^ v.primeFactors.card := by
  let : NeZero u := ⟨(Nat.pos_of_mem_divisors hu).ne'⟩
  let : NeZero v := ⟨(Nat.pos_of_mem_divisors hv).ne'⟩
  let : NeZero (Nat.lcm u v) := ⟨Nat.lcm_ne_zero (NeZero.ne u) (NeZero.ne v)⟩
  have hsq : Squarefree (Nat.lcm u v) :=
    hP.squarefree_of_dvd (Nat.lcm_dvd (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv))
  have hu2 := goldbachSieveRootCount_le_two_pow (a * b.natAbs) u
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hu))
  have hv2 := goldbachSieveRootCount_le_two_pow (a * b.natAbs) v
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv))
  calc
    _ ≤ (goldbachSieveRootCount (a * b.natAbs) (Nat.lcm u v) : ℝ) := by
      rw [tsieve_rem]
      exact tpoly_density_discrepancy a b Y _ hcop hsq
    _ ≤ (goldbachSieveRootCount (a * b.natAbs) u : ℝ) *
          goldbachSieveRootCount (a * b.natAbs) v := by
      exact_mod_cast goldbachSieveRootCount_lcm_le (a * b.natAbs) u v
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul hu2 hv2

theorem tsieve_card_le_sifted (a : ℕ) (b : ℤ) (Y P : ℕ) (hP : Squarefree P)
    (hpar : 2 ∣ a * b.natAbs) (hcop : Nat.Coprime a b.natAbs) {z : ℕ} (hz : 1 ≤ z) :
    ((((Finset.Icc 1 Y).filter (fun s : ℕ => P.Coprime (tpoly a b s))).card : ℕ) : ℝ) ≤
      (Y:ℝ) / GoldbachSelberg.denominator (a * b.natAbs) P z +
        (z:ℝ)^2 * (1 + Real.log z)^4 := by
  have he := SelbergOptimal.siftedSum_le_log_error (tsieve a b Y P hP hpar) hz
    (fun u hu v hv => tsieve_rem_lcm_bound a b Y P hP hpar hcop u hu v hv)
  rw [tsieve_siftedSum, tsieve_normalizer a b Y P z hP hpar] at he
  exact he

theorem tsieve_denominator_pos (a : ℕ) (b : ℤ) (P : ℕ) (hP : Squarefree P)
    (hpar : 2 ∣ a * b.natAbs) {z : ℕ} (hz : 1 ≤ z) :
    0 < GoldbachSelberg.denominator (a * b.natAbs) P z := by
  rw [← tsieve_normalizer a b 1 P z hP hpar]
  exact SelbergOptimal.normalizer_pos _ hz

theorem two_linear_large (b : ℤ) (hb0 : b ≠ 0) (hbe : Even b) :
    ∃ X0 : ℕ, ∀ a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs → X0 ≤ Y →
      ((((Finset.Icc 1 Y).filter
          (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ) *
          (Real.log Y)^2
        ≤ (4096 * CentralSelberg.singular (a * b.natAbs) + 18 + 5 * (b.natAbs : ℝ)) * (Y:ℝ) := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp CentralSelberg.scales
  refine ⟨max X 3, ?_⟩
  intro a Y ha hcop hY
  have hYX : X ≤ Y := (le_max_left X 3).trans hY
  have hY3 : 3 ≤ Y := (le_max_right X 3).trans hY
  obtain ⟨y, hy2, hlog, herr⟩ := hX Y hYX
  have hβ0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hpar2 : 2 ∣ b.natAbs := by
    obtain ⟨k, hk⟩ := hbe
    refine ⟨k.natAbs, ?_⟩
    omega
  have hpar : 2 ∣ a * b.natAbs := Dvd.dvd.mul_left hpar2 a
  have hpos : 0 < a * b.natAbs := Nat.mul_pos ha hβ0
  have hzpos : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hlogYpos : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hone := CentralSelberg.singular_one_le (a * b.natAbs)
  have hEu := CentralSelberg.euler_mass (a * b.natAbs) y hpar hpos
  have hcut := CentralSelberg.retained (a * b.natAbs) y hpar hy2
  change _ ≤ 2*CentralSelberg.singular (a * b.natAbs)*CentralSelberg.mass (a * b.natAbs) y at hEu
  change CentralSelberg.mass (a * b.natAbs) y ≤ 2*_ at hcut
  have hDpos : 0 < GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8) :=
    tsieve_denominator_pos a b _ (squarefree_primorial y) hpar hzpos
  have h1 : (Real.log ((y:ℝ)+1))^2 ≤
      4 * CentralSelberg.singular (a * b.natAbs) *
        GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8) := by
    calc _ ≤ 2*CentralSelberg.singular (a * b.natAbs)*CentralSelberg.mass (a * b.natAbs) y := hEu
      _ ≤ 2*CentralSelberg.singular (a * b.natAbs)*
            (2*GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8)) := by
          apply mul_le_mul_of_nonneg_left hcut
          nlinarith [hone]
      _ = _ := by ring
  have hsq : (Real.log Y)^2 ≤ (32*Real.log ((y:ℝ)+1))^2 :=
    pow_le_pow_left₀ hlogYpos.le hlog 2
  have hDen : (Real.log Y)^2 ≤
      4096 * CentralSelberg.singular (a * b.natAbs) *
        GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8) := by
    calc _ ≤ (32*Real.log ((y:ℝ)+1))^2 := hsq
      _ = 1024 * (Real.log ((y:ℝ)+1))^2 := by ring
      _ ≤ 1024 * (4 * CentralSelberg.singular (a * b.natAbs) *
            GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8)) := by
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = _ := by ring
  have hD0 : GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8) ≠ 0 := hDpos.ne'
  have hfirst : ((Y:ℝ)/GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8)) *
      (Real.log Y)^2 ≤ 4096 * CentralSelberg.singular (a * b.natAbs) * (Y:ℝ) := by
    calc _ ≤ ((Y:ℝ)/GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8)) *
          (4096 * CentralSelberg.singular (a * b.natAbs) *
            GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8)) := by
          exact mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = _ := by field_simp
  have herr' : (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) * (Real.log Y)^2 ≤
      18*(Y:ℝ) := herr
  have hE0 : (0:ℝ) ≤ ((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 := by positivity
  have hy2r : (2:ℝ) ≤ (y:ℝ) := by exact_mod_cast hy2
  have hlogsq : (Real.log Y)^2 ≤ 5 * (Y:ℝ) := by
    have h0 : (0:ℝ) ≤ (Real.log Y)^2 := sq_nonneg _
    have h2 : 4 * (Real.log Y)^2 ≤ 18 * (Y:ℝ) := by
      calc 4 * (Real.log Y)^2 ≤ (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) *
            (Real.log Y)^2 := by
            apply mul_le_mul_of_nonneg_right _ h0
            linarith
        _ ≤ 18 * (Y:ℝ) := herr'
    have hYn : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
    linarith
  have hsub : (Finset.Icc 1 Y).filter
      (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime) ⊆
      ((Finset.Icc 1 Y).filter (fun s : ℕ => (primorial y).Coprime (tpoly a b s))) ∪
        (Finset.Icc 1 y ∪ Finset.Icc 1 (y + b.natAbs)) := by
    intro q hq
    obtain ⟨hqI, hqP, hqQ⟩ := Finset.mem_filter.mp hq
    by_cases hc1 : q ≤ y
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hqP.one_le, hc1⟩))
    by_cases hc2 : ((a:ℤ) * (q:ℤ) + b).natAbs ≤ y
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      rw [Finset.mem_Icc]
      refine ⟨hqP.one_le, ?_⟩
      have hqa : (q:ℤ) ≤ (a:ℤ) * q := by
        have h1a : (1:ℤ) ≤ (a:ℤ) := by exact_mod_cast ha
        have h0q : (0:ℤ) ≤ (q:ℤ) := Int.natCast_nonneg q
        nlinarith
      omega
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hqI, ?_⟩
      have hqy : ¬ (q ∣ primorial y) := by
        intro hd
        have hmem : q ∈ (primorial y).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqP, hd, primorial_ne_zero y⟩
        rw [primeFactors_primorial] at hmem
        have := (Nat.mem_primesLE.mp hmem).1
        omega
      have hQy : ¬ (((a:ℤ) * (q:ℤ) + b).natAbs ∣ primorial y) := by
        intro hd
        have hmem : ((a:ℤ) * (q:ℤ) + b).natAbs ∈ (primorial y).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqQ, hd, primorial_ne_zero y⟩
        rw [primeFactors_primorial] at hmem
        have := (Nat.mem_primesLE.mp hmem).1
        omega
      unfold tpoly
      exact ((hqP.coprime_iff_not_dvd.mpr hqy).symm).mul_right
        ((hqQ.coprime_iff_not_dvd.mpr hQy).symm)
  have hcardN : ((Finset.Icc 1 Y).filter
      (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card ≤
      ((Finset.Icc 1 Y).filter (fun s : ℕ => (primorial y).Coprime (tpoly a b s))).card +
        (y + (y + b.natAbs)) := by
    calc _ ≤ (((Finset.Icc 1 Y).filter (fun s : ℕ => (primorial y).Coprime (tpoly a b s))) ∪
        (Finset.Icc 1 y ∪ Finset.Icc 1 (y + b.natAbs))).card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 Y).filter (fun s : ℕ => (primorial y).Coprime (tpoly a b s))).card +
          (Finset.Icc 1 y ∪ Finset.Icc 1 (y + b.natAbs)).card := Finset.card_union_le _ _
      _ ≤ ((Finset.Icc 1 Y).filter (fun s : ℕ => (primorial y).Coprime (tpoly a b s))).card +
          ((Finset.Icc 1 y).card + (Finset.Icc 1 (y + b.natAbs)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = _ := by simp
  have hsift := tsieve_card_le_sifted a b Y (primorial y) (squarefree_primorial y) hpar hcop hzpos
  have hcardR : ((((Finset.Icc 1 Y).filter
      (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ) ≤
      (Y:ℝ)/GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8) +
        (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) + (b.natAbs : ℝ) := by
    have h2 : ((((Finset.Icc 1 Y).filter
        (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ) ≤
        ((((Finset.Icc 1 Y).filter
          (fun s : ℕ => (primorial y).Coprime (tpoly a b s))).card : ℕ) : ℝ) +
          ((y:ℝ) + ((y:ℝ) + (b.natAbs:ℝ))) := by
      exact_mod_cast hcardN
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcardR (sq_nonneg (Real.log Y))
  have hβr : (0:ℝ) ≤ (b.natAbs : ℝ) := Nat.cast_nonneg _
  have hβlog : (b.natAbs : ℝ) * (Real.log Y)^2 ≤ (b.natAbs : ℝ) * (5 * (Y:ℝ)) :=
    mul_le_mul_of_nonneg_left hlogsq hβr
  calc _ ≤ ((Y:ℝ)/GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8) +
        (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) + (b.natAbs : ℝ)) *
        (Real.log Y)^2 := hmul
    _ = ((Y:ℝ)/GoldbachSelberg.denominator (a * b.natAbs) (primorial y) (y^8)) *
          (Real.log Y)^2 +
        (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) * (Real.log Y)^2 +
        (b.natAbs : ℝ) * (Real.log Y)^2 := by ring
    _ ≤ 4096 * CentralSelberg.singular (a * b.natAbs) * (Y:ℝ) + 18*(Y:ℝ) +
        (b.natAbs : ℝ) * (5 * (Y:ℝ)) := add_le_add (add_le_add hfirst herr') hβlog
    _ = _ := by ring

theorem two_linear_upper (b : ℤ) (hb0 : b ≠ 0) (hbe : Even b) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((((Finset.Icc 1 Y).filter
          (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ)
        ≤ K1 * CentralSelberg.singular a * (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 := by
  obtain ⟨X0, hX0⟩ := two_linear_large b hb0 hbe
  have hβ0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hsβ := CentralSelberg.singular_one_le b.natAbs
  have hβr : (0:ℝ) ≤ (b.natAbs : ℝ) := Nat.cast_nonneg _
  have hApos : (0:ℝ) < 4096 * CentralSelberg.singular b.natAbs + 18 + 5 * (b.natAbs : ℝ) := by
    nlinarith
  refine ⟨4 * (4096 * CentralSelberg.singular b.natAbs + 18 + 5 * (b.natAbs : ℝ)) +
    (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2, by positivity, ?_⟩
  intro a Y ha hcop
  have hYn : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
  have hlog16 : 0 < Real.log ((Y:ℝ)+16) := Real.log_pos (by linarith)
  rw [le_div_iff₀ (pow_pos hlog16 2)]
  have hsa := CentralSelberg.singular_one_le a
  by_cases hcase : Y < max X0 16
  · have hcardT : ((((Finset.Icc 1 Y).filter
        (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ) ≤ (Y : ℝ) := by
      have h1 : ((Finset.Icc 1 Y).filter
          (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card ≤ (Finset.Icc 1 Y).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      exact_mod_cast (h1.trans (by omega))
    have hmono : Real.log ((Y:ℝ)+16) ≤ Real.log (((max X0 16 : ℕ) : ℝ) + 16) := by
      apply Real.log_le_log (by linarith)
      have : (Y:ℝ) ≤ ((max X0 16 : ℕ) : ℝ) := by exact_mod_cast hcase.le
      linarith
    have hsq : (Real.log ((Y:ℝ)+16))^2 ≤ (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2 :=
      pow_le_pow_left₀ hlog16.le hmono 2
    have hL0 : (0:ℝ) ≤ (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2 := sq_nonneg _
    calc _ ≤ (Y:ℝ) * (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2 :=
          mul_le_mul hcardT hsq (sq_nonneg _) hYn
      _ ≤ (4 * (4096 * CentralSelberg.singular b.natAbs + 18 + 5 * (b.natAbs : ℝ)) +
            (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2) * CentralSelberg.singular a * (Y:ℝ) := by
          have h1 : (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2 ≤
              (4 * (4096 * CentralSelberg.singular b.natAbs + 18 + 5 * (b.natAbs : ℝ)) +
              (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2) * CentralSelberg.singular a := by
            nlinarith
          calc (Y:ℝ) * (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2
              = (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2 * (Y:ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 hYn
  · have hY : max X0 16 ≤ Y := not_lt.mp hcase
    have h := hX0 a Y ha hcop ((le_max_left _ _).trans hY)
    have hY16 : 16 ≤ Y := (le_max_right _ _).trans hY
    have hY16r : (16:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY16
    have hmul := singular_mul_le a b.natAbs (by omega) hβ0.ne'
    have hl : Real.log ((Y:ℝ)+16) ≤ 2 * Real.log Y := by
      have h2 : (Y:ℝ) + 16 ≤ (Y:ℝ)^2 := by nlinarith
      calc _ ≤ Real.log ((Y:ℝ)^2) := Real.log_le_log (by linarith) h2
        _ = 2 * Real.log Y := by
            rw [Real.log_pow]
            norm_num
    have hsq : (Real.log ((Y:ℝ)+16))^2 ≤ 4 * (Real.log Y)^2 := by nlinarith
    have hA : 4096 * CentralSelberg.singular (a * b.natAbs) + 18 + 5 * (b.natAbs : ℝ) ≤
        (4096 * CentralSelberg.singular b.natAbs + 18 + 5 * (b.natAbs : ℝ)) *
          CentralSelberg.singular a := by
      nlinarith
    have hL0 : (0:ℝ) ≤ (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2 := sq_nonneg _
    calc _ ≤ ((((Finset.Icc 1 Y).filter
          (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ) *
            (4 * (Real.log Y)^2) := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = 4 * (((((Finset.Icc 1 Y).filter
          (fun q : ℕ => q.Prime ∧ ((a:ℤ) * (q:ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ) *
            (Real.log Y)^2) := by ring
      _ ≤ 4 * ((4096 * CentralSelberg.singular (a * b.natAbs) + 18 + 5 * (b.natAbs : ℝ)) *
            (Y:ℝ)) := by linarith
      _ ≤ 4 * (((4096 * CentralSelberg.singular b.natAbs + 18 + 5 * (b.natAbs : ℝ)) *
          CentralSelberg.singular a) * (Y:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hA hYn
      _ ≤ _ := by
          have h3 : (0:ℝ) ≤ (Real.log (((max X0 16 : ℕ) : ℝ) + 16))^2 *
              CentralSelberg.singular a * (Y:ℝ) := by positivity
          nlinarith

end
end KcSieve

end
