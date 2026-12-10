import Mathlib
import Conjectures.Goldbach.KcOmegaFundamentalSieve
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.MainTerm

/-!
An upper bound of the right order for the number of primes `q` of an interval with
`N - a q` prime, from the verified fundamental lemma of the sieve.

The sieve runs over `t = q - Q` in an interval of length `n`; modulo a prime `l` it removes
the classes of `t` with `l ∣ Q + t` or `a (Q + t) ≡ N`.
-/

namespace KcThm12

open Finset

/-! ### The level of distribution of an interval

The next three results are taken, with their proofs, from the verified module
`Conjectures.Goldbach.KcOmegaTargetMobiusRate.AtypicalPrimes` (only the names are changed).
-/

/-- CRT residue count modulo a squarefree integer `d`. -/
theorem edgeSieve_crt_residue_card (d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
    (hCls : ∀ p ∈ d.primeFactors, (Cls p).card = ρ p ∧ ∀ c ∈ Cls p, c < p) :
    ((Finset.range d).filter (fun r => ∀ p ∈ d.primeFactors, r % p ∈ Cls p)).card =
      ∏ p ∈ d.primeFactors, ρ p := by
  induction n_pf : d.primeFactors.card generalizing d with
  | zero =>
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hd1 : d = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hd.ne_zero⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hd1
    simp
  | succ m ih =>
    have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    obtain ⟨d', hd_eq⟩ := hpdvd
    have hnotdvd : ¬ p ∣ d' := by
      intro hpd'
      have hsq : p * p ∣ d := by rw [hd_eq]; exact mul_dvd_mul_left p hpd'
      exact hp.ne_one (Nat.isUnit_iff.mp (hd p hsq))
    have hcop : p.Coprime d' := hp.coprime_iff_not_dvd.mpr hnotdvd
    have hd'_sq : Squarefree d' := (hd_eq ▸ hd : Squarefree (p * d')).of_mul_right
    have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
      rw [hd_eq, Nat.primeFactors_mul hp.ne_zero hd'_sq.ne_zero, hp.primeFactors]
      simp
    have hp_not_d' : p ∉ d'.primeFactors := fun h => hnotdvd (Nat.dvd_of_mem_primeFactors h)
    have hcard_d' : d'.primeFactors.card = m := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d'] at n_pf
      omega
    have hCls_d' : ∀ q ∈ d'.primeFactors, (Cls q).card = ρ q ∧ ∀ c ∈ Cls q, c < q := by
      intro q hq
      exact hCls q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)
    have ih_d' := ih d' hd'_sq hCls_d' hcard_d'
    -- Bijection between filtered range d and (Cls p) ×ˢ (filtered range d')
    set S_d := (Finset.range d).filter (fun r => ∀ q ∈ d.primeFactors, r % q ∈ Cls q)
    set S_d' := (Finset.range d').filter (fun r => ∀ q ∈ d'.primeFactors, r % q ∈ Cls q)
    have hbij : S_d.card = ((Cls p) ×ˢ S_d').card := by
      refine Finset.card_bij (fun r _ => (r % p, r % d')) ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨hcond p hp_mem, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt r (Nat.pos_of_ne_zero hd'_sq.ne_zero)), fun q hq => ?_⟩⟩
        have hqd' : q ∣ d' := Nat.dvd_of_mem_primeFactors hq
        rw [Nat.mod_mod_of_dvd r hqd']
        exact hcond q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)
      · intro r₁ hr₁ r₂ hr₂ heq
        have hr₁_lt : r₁ < p * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have hr₂_lt : r₂ < p * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have h1 : r₁ ≡ r₂ [MOD p] := (Prod.mk.inj heq).1
        have h2 : r₁ ≡ r₂ [MOD d'] := (Prod.mk.inj heq).2
        have h3 : r₁ ≡ r₂ [MOD p * d'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        change r₁ % (p * d') = r₂ % (p * d') at h3
        rwa [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at h3
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cond⟩
        have ha_lt : ab.1 < p := (hCls p hp_mem).2 ab.1 ha
        have hcrt := Nat.chineseRemainder hcop ab.1 ab.2
        set r := hcrt.1 % (p * d')
        refine ⟨r, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun q hq => ?_⟩
          · rw [hd_eq]; exact Nat.mod_lt _ (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hd'_sq.ne_zero))
          · rw [hpf_eq] at hq
            rcases Finset.mem_insert.mp hq with hqp | hqd'
            · rw [hqp]
              have hmod : r % p = ab.1 := by
                have h1 : r % p = hcrt.1 % p := Nat.mod_mod_of_dvd _ (dvd_mul_right p d')
                rw [h1, hcrt.2.1, Nat.mod_eq_of_lt ha_lt]
              rwa [hmod]
            · have hmod : r % q = ab.2 % q := by
                have h1 : r % d' = hcrt.1 % d' := Nat.mod_mod_of_dvd _ (dvd_mul_left d' p)
                have h2 : r % d' = ab.2 := by
                  rw [h1, hcrt.2.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)]
                rw [← Nat.mod_mod_of_dvd r (Nat.dvd_of_mem_primeFactors hqd'), h2]
              rw [hmod]
              exact hb_cond q hqd'
        · ext
          · dsimp only
            have h1 : r % p = hcrt.1 % p := Nat.mod_mod_of_dvd _ (dvd_mul_right p d')
            rw [h1, hcrt.2.1, Nat.mod_eq_of_lt ha_lt]
          · dsimp only
            have h1 : r % d' = hcrt.1 % d' := Nat.mod_mod_of_dvd _ (dvd_mul_left d' p)
            rw [h1, hcrt.2.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)]
    rw [hbij, Finset.card_product, (hCls p hp_mem).1, ih_d', hpf_eq,
      Finset.prod_insert hp_not_d']

/-- Exact count of `k ∈ Finset.range N` with `k % d = r` deviates from `N / d` by at most `1`. -/
theorem edgeSieve_card_range_mod_err (N d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
  set q := N / d
  set rem := N % d
  have hN : N = q * d + rem := (Nat.div_add_mod' N d).symm
  have hrem_lt : rem < d := Nat.mod_lt N hd
  have hcard : ((Finset.range N).filter (fun k => k % d = r)).card =
      if r < rem then q + 1 else q := by
    set S := (Finset.range N).filter (fun k => k % d = r)
    set T := Finset.range (if r < rem then q + 1 else q)
    have hbij : S.card = T.card := by
      refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkN, hkmod⟩
        have hklt : k < N := Finset.mem_range.mp hkN
        have hkd : k = (k / d) * d + r := by
          have := (Nat.div_add_mod' k d).symm; rwa [hkmod] at this
        refine Finset.mem_range.mpr ?_
        split_ifs with hrr
        · by_contra hge
          have : q + 1 ≤ k / d := by omega
          have : (q + 1) * d ≤ (k / d) * d := Nat.mul_le_mul_right d this
          nlinarith
        · by_contra hge
          have : q ≤ k / d := by omega
          have : q * d ≤ (k / d) * d := Nat.mul_le_mul_right d this
          nlinarith
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        have e1 := (Nat.div_add_mod' k₁ d).symm
        have e2 := (Nat.div_add_mod' k₂ d).symm
        nlinarith
      · intro j hj
        refine ⟨j * d + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · have hjlt := Finset.mem_range.mp hj
          split_ifs at hjlt with hrr
          · have h1 : j ≤ q := by omega
            by_cases hjq : j = q
            · subst hjq; omega
            · have : j + 1 ≤ q := by omega
              have : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d this
              linarith
          · have : j + 1 ≤ q := by omega
            have : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d this
            linarith
        · rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
        · rw [Nat.mul_comm j d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
    rw [hbij, Finset.card_range]
  rw [hcard]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_div : (N : ℝ) / (d : ℝ) = (q : ℝ) + (rem : ℝ) / (d : ℝ) := by
    have hcast : (N : ℝ) = (q : ℝ) * (d : ℝ) + (rem : ℝ) := by exact_mod_cast hN
    rw [hcast]; field_simp [hd_pos.ne']
  have hrem_nn : 0 ≤ (rem : ℝ) / (d : ℝ) := by positivity
  have hrem_le : (rem : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]; exact_mod_cast hrem_lt.le
  rw [hN_div]
  split_ifs
  · push_cast
    rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- Sieve level-of-distribution hypothesis for `K = Finset.Ico (0 : ℤ) (N : ℤ)` and `X = N`. -/
theorem edgeSieve_ico_sieve_level (N d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
    (hCls : ∀ p ∈ d.primeFactors, (Cls p).card = ρ p ∧ ∀ c ∈ Cls p, c < p) :
    ∃ rd : ℝ, |rd| ≤ (∏ p ∈ d.primeFactors, (ρ p : ℝ)) ∧
      ((((Finset.Ico (0 : ℤ) (N : ℤ)).filter
        (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)).card : ℝ) =
        (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) + rd) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  set K := Finset.Ico (0 : ℤ) (N : ℤ)
  set S_int := K.filter (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)
  set S_nat := (Finset.range N).filter (fun k => ∀ p ∈ d.primeFactors, k % p ∈ Cls p)
  have hcard_eq : S_int.card = S_nat.card := by
    refine Finset.card_bij (fun m _ => m.toNat) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmK, hcond⟩
      rcases Finset.mem_Ico.mp hmK with ⟨hm0, hmN⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun p hp => ?_⟩
      have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
      have hmod : (m.toNat % p : ℕ) = Int.toNat (m % (p : ℤ)) := by
        rw [← hcast]
        norm_cast
      rw [hmod]
      exact hcond p hp
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1).1
      omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkN, hcond⟩
      refine ⟨(k : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by
        exact_mod_cast Finset.mem_range.mp hkN⟩, fun p hp => ?_⟩, Int.toNat_natCast k⟩
      have hmod : Int.toNat ((k : ℤ) % (p : ℤ)) = k % p := by norm_cast
      rw [hmod]
      exact hcond p hp
  set R_d := (Finset.range d).filter (fun r => ∀ p ∈ d.primeFactors, r % p ∈ Cls p)
  have hpart : S_nat.card = ∑ r ∈ R_d, ((Finset.range N).filter (fun k => k % d = r)).card := by
    have hdisj : S_nat = R_d.biUnion (fun r => (Finset.range N).filter (fun k => k % d = r)) := by
      ext k
      simp only [S_nat, R_d, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hkN, hcond⟩
        refine ⟨k % d, ⟨Nat.mod_lt k hd_pos, fun p hp => ?_⟩, ⟨hkN, rfl⟩⟩
        rw [Nat.mod_mod_of_dvd k (Nat.dvd_of_mem_primeFactors hp)]
        exact hcond p hp
      · rintro ⟨r, ⟨_, hrcond⟩, ⟨hkN, hkr⟩⟩
        refine ⟨hkN, fun p hp => ?_⟩
        rw [← Nat.mod_mod_of_dvd k (Nat.dvd_of_mem_primeFactors hp), hkr]
        exact hrcond p hp
    rw [hdisj, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => hne ?_
    rw [← (Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2]
  have hRcard : R_d.card = ∏ p ∈ d.primeFactors, ρ p := edgeSieve_crt_residue_card d hd Cls ρ hCls
  let rd : ℝ := (S_int.card : ℝ) - (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ)
  refine ⟨rd, ?_, by dsimp [rd]; ring⟩
  dsimp [rd]
  rw [hcard_eq, hpart, Nat.cast_sum]
  have hRcard_R : (R_d.card : ℝ) = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast hRcard
  have hmain : (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) =
      ∑ _r ∈ R_d, (N : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hRcard_R]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R_d, ((((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ R_d, |(((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R_d, (1 : ℝ) :=
        Finset.sum_le_sum fun r hr => edgeSieve_card_range_mod_err N d r hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = (R_d.card : ℝ) := by simp
    _ = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := hRcard_R


/-! ### The residue classes -/

/-- The residue classes removed modulo `l`: those of `t` with `l ∣ Q + t` or
`a * (Q + t) ≡ N` modulo `l`. -/
def edgeSieve_Cls (N a Q l : ℕ) : Finset ℕ :=
  (Finset.range l).filter (fun t => (Q + t) % l = 0 ∨ (a * (Q + t)) % l = N % l)

theorem edgeSieve_mem_Cls {N a Q l t : ℕ} :
    t ∈ edgeSieve_Cls N a Q l ↔
      t < l ∧ ((Q + t) % l = 0 ∨ (a * (Q + t)) % l = N % l) := by
  unfold edgeSieve_Cls
  rw [Finset.mem_filter, Finset.mem_range]

/-- Some `t < l` has `l ∣ Q + t`. -/
theorem edgeSieve_exists_zero (Q l : ℕ) (hl : 0 < l) : ∃ t, t < l ∧ (Q + t) % l = 0 := by
  have : NeZero l := ⟨hl.ne'⟩
  refine ⟨(-(Q : ZMod l)).val, ZMod.val_lt _, Nat.mod_eq_zero_of_dvd ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
  ring

/-- If the prime `l` does not divide `a`, some `t < l` has `a * (Q + t) ≡ N` modulo `l`. -/
theorem edgeSieve_exists_class (N a Q l : ℕ) (hl : l.Prime) (hla : ¬ l ∣ a) :
    ∃ t, t < l ∧ (a * (Q + t)) % l = N % l := by
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have ha0 : (a : ZMod l) ≠ 0 := by
    intro h
    exact hla ((ZMod.natCast_eq_zero_iff a l).mp h)
  refine ⟨((N : ZMod l) * (a : ZMod l)⁻¹ - (Q : ZMod l)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
  calc (a : ZMod l) * ((Q : ZMod l) + ((N : ZMod l) * (a : ZMod l)⁻¹ - (Q : ZMod l)))
      = (N : ZMod l) * ((a : ZMod l) * (a : ZMod l)⁻¹) := by ring
    _ = (N : ZMod l) := by rw [mul_inv_cancel₀ ha0, mul_one]

/-- At most one `t < l` has `l ∣ Q + t`. -/
theorem edgeSieve_zero_unique {Q l t₁ t₂ : ℕ} (h₁ : t₁ < l) (h₂ : t₂ < l)
    (e₁ : (Q + t₁) % l = 0) (e₂ : (Q + t₂) % l = 0) : t₁ = t₂ := by
  have h : Q + t₁ ≡ Q + t₂ [MOD l] := e₁.trans e₂.symm
  exact (Nat.ModEq.add_left_cancel' Q h).eq_of_lt_of_lt h₁ h₂

/-- At most one `t < l` has `a * (Q + t) ≡ N` modulo the prime `l`, when `a` is prime to `N`. -/
theorem edgeSieve_class_unique {N a Q l t₁ t₂ : ℕ} (hl : l.Prime) (hcop : Nat.Coprime a N)
    (h₁ : t₁ < l) (h₂ : t₂ < l)
    (e₁ : (a * (Q + t₁)) % l = N % l) (e₂ : (a * (Q + t₂)) % l = N % l) : t₁ = t₂ := by
  by_cases hla : l ∣ a
  · exfalso
    have h0 : (a * (Q + t₁)) % l = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hla _)
    have hlN : l ∣ N := Nat.dvd_of_mod_eq_zero (e₁.symm.trans h0)
    exact hl.ne_one (Nat.eq_one_of_dvd_coprimes hcop hla hlN)
  · have hc : Nat.gcd l a = 1 := hl.coprime_iff_not_dvd.mpr hla
    have h : a * (Q + t₁) ≡ a * (Q + t₂) [MOD l] := e₁.trans e₂.symm
    exact (Nat.ModEq.add_left_cancel' Q (Nat.ModEq.cancel_left_of_coprime hc h)).eq_of_lt_of_lt
      h₁ h₂

/-- Every modulus removes at least one class. -/
theorem edgeSieve_one_le_card (N a Q l : ℕ) (hl : 0 < l) :
    1 ≤ (edgeSieve_Cls N a Q l).card := by
  obtain ⟨t, ht, h0⟩ := edgeSieve_exists_zero Q l hl
  exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨t, edgeSieve_mem_Cls.mpr ⟨ht, Or.inl h0⟩⟩)

/-- A prime modulus removes at most two classes. -/
theorem edgeSieve_card_le_two (N a Q l : ℕ) (hl : l.Prime) (hcop : Nat.Coprime a N) :
    (edgeSieve_Cls N a Q l).card ≤ 2 := by
  have h1 : ((Finset.range l).filter (fun t => (Q + t) % l = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    exact edgeSieve_zero_unique ht₁.1 ht₂.1 ht₁.2 ht₂.2
  have h2 : ((Finset.range l).filter (fun t => (a * (Q + t)) % l = N % l)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    exact edgeSieve_class_unique hl hcop ht₁.1 ht₂.1 ht₁.2 ht₂.2
  unfold edgeSieve_Cls
  rw [Finset.filter_or]
  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)

/-- Modulo `2` only one class is removed, when `N` is even and `a` is prime to `N`. -/
theorem edgeSieve_card_two (N a Q : ℕ) (hN : Even N) (hcop : Nat.Coprime a N) :
    (edgeSieve_Cls N a Q 2).card ≤ 1 := by
  have hN2 : N % 2 = 0 := Nat.even_iff.mp hN
  have ha2 : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · exact absurd hcop (Nat.not_coprime_of_dvd_of_dvd (by norm_num)
        (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_of_mod_eq_zero hN2))
    · exact h1
  have key : ∀ t : ℕ, ((Q + t) % 2 = 0 ∨ (a * (Q + t)) % 2 = N % 2) → (Q + t) % 2 = 0 := by
    intro t ht
    rcases ht with h | h
    · exact h
    · rw [hN2, Nat.mul_mod, ha2, one_mul, Nat.mod_mod] at h
      exact h
  rw [Finset.card_le_one]
  intro t₁ ht₁ t₂ ht₂
  rw [edgeSieve_mem_Cls] at ht₁ ht₂
  exact edgeSieve_zero_unique ht₁.1 ht₂.1 (key t₁ ht₁.2) (key t₂ ht₂.2)

/-- The number of classes removed modulo a prime `l` is at most `min 2 (l - 1)`. -/
theorem edgeSieve_card_le_min (N a Q l : ℕ) (hN : Even N) (hl : l.Prime)
    (hcop : Nat.Coprime a N) : (edgeSieve_Cls N a Q l).card ≤ min 2 (l - 1) := by
  have h2le := edgeSieve_card_le_two N a Q l hl hcop
  by_cases h2 : l = 2
  · subst h2
    have h1 := edgeSieve_card_two N a Q hN hcop
    exact le_min h2le (by omega)
  · have h3 : 3 ≤ l := by
      have := hl.two_le
      omega
    exact le_min h2le (by omega)

/-- A prime dividing neither `a` nor `N` removes two classes. -/
theorem edgeSieve_two_le_card (N a Q l : ℕ) (hl : l.Prime) (hla : ¬ l ∣ a) (hlN : ¬ l ∣ N) :
    2 ≤ (edgeSieve_Cls N a Q l).card := by
  obtain ⟨t₁, ht₁, e₁⟩ := edgeSieve_exists_zero Q l hl.pos
  obtain ⟨t₂, ht₂, e₂⟩ := edgeSieve_exists_class N a Q l hl hla
  refine Nat.succ_le_of_lt (Finset.one_lt_card.mpr ⟨t₁, edgeSieve_mem_Cls.mpr ⟨ht₁, Or.inl e₁⟩,
    t₂, edgeSieve_mem_Cls.mpr ⟨ht₂, Or.inr e₂⟩, ?_⟩)
  intro h12
  apply hlN
  apply Nat.dvd_of_mod_eq_zero
  rw [← e₂, ← h12]
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero e₁) a)

/-- A prime dividing `a` is at least `3`, when `N` is even and `a` is prime to `N`. -/
theorem edgeSieve_three_le_of_dvd {N a l : ℕ} (hN : Even N) (hcop : Nat.Coprime a N)
    (hl : l.Prime) (hla : l ∣ a) : 3 ≤ l := by
  have h2 : l ≠ 2 := by
    intro h
    rw [h] at hla
    exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) hla hN.two_dvd hcop
  have := hl.two_le
  omega

/-! ### The survivors of the sieve -/

/-- The primes `q` of the interval with `N - a q` prime are, up to `2 (Z + 1)` exceptions,
among the integers that survive the sieve by the primes up to `Z`. -/
theorem edgeSieve_count_aux (N a Q n Z : ℕ) (ha : 1 ≤ a) (W : Finset ℕ)
    (hW : ∀ q ∈ W, (Q ≤ q ∧ q < Q + n) ∧ q.Prime ∧ (N - a * q).Prime) :
    W.card ≤ ((Finset.Ico (0 : ℤ) (n : ℤ)).filter (fun m =>
        ∀ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
          Int.toNat (m % (l : ℤ)) ∉ edgeSieve_Cls N a Q l)).card + 2 * (Z + 1) := by
  have hsub : W ⊆ (W.filter (fun q => q ≤ Z) ∪ W.filter (fun q => N - a * q ≤ Z)) ∪
      W.filter (fun q => Z < q ∧ Z < N - a * q) := by
    intro q hq
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases h1 : q ≤ Z
    · exact Or.inl (Or.inl ⟨hq, h1⟩)
    · by_cases h2 : N - a * q ≤ Z
      · exact Or.inl (Or.inr ⟨hq, h2⟩)
      · exact Or.inr ⟨hq, by omega, by omega⟩
  have h1 : (W.filter (fun q => q ≤ Z)).card ≤ Z + 1 := by
    have hs : W.filter (fun q => q ≤ Z) ⊆ Finset.range (Z + 1) := by
      intro q hq
      have h := (Finset.mem_filter.mp hq).2
      exact Finset.mem_range.mpr (by omega)
    have h := Finset.card_le_card hs
    rwa [Finset.card_range] at h
  have h2 : (W.filter (fun q => N - a * q ≤ Z)).card ≤ Z + 1 := by
    have h := Finset.card_le_card_of_injOn (s := W.filter (fun q => N - a * q ≤ Z))
      (t := Finset.range (Z + 1)) (fun q => N - a * q)
      (fun q hq => by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
        have h' : N - a * q < Z + 1 := by omega
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr h'))
      (fun q₁ hq₁ q₂ hq₂ heq => by
        have hp₁ := (hW q₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).1).2.2.pos
        have hp₂ := (hW q₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).1).2.2.pos
        have heq' : N - a * q₁ = N - a * q₂ := heq
        have h3 : a * q₁ = a * q₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) h3)
    rwa [Finset.card_range] at h
  have h3 : (W.filter (fun q => Z < q ∧ Z < N - a * q)).card ≤
      ((Finset.Ico (0 : ℤ) (n : ℤ)).filter (fun m =>
        ∀ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
          Int.toNat (m % (l : ℤ)) ∉ edgeSieve_Cls N a Q l)).card := by
    refine Finset.card_le_card_of_injOn (fun q : ℕ => ((q - Q : ℕ) : ℤ)) ?_ ?_
    · intro q hq
      obtain ⟨hqW, hqZ, hqZ'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨⟨hQq, hqn⟩, hqp, hNp⟩ := hW q hqW
      have hm0 : (0 : ℤ) ≤ ((q - Q : ℕ) : ℤ) := Int.natCast_nonneg _
      have hmn : ((q - Q : ℕ) : ℤ) < (n : ℤ) := by omega
      have hav : ∀ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
          Int.toNat (((q - Q : ℕ) : ℤ) % (l : ℤ)) ∉ edgeSieve_Cls N a Q l := by
        intro l hl
        obtain ⟨hlr, hlp⟩ := Finset.mem_filter.mp hl
        have hlZ : l < Z + 1 := Finset.mem_range.mp hlr
        have hmod : Int.toNat (((q - Q : ℕ) : ℤ) % (l : ℤ)) = (q - Q) % l := by
          rw [← Int.natCast_emod, Int.toNat_natCast]
        rw [hmod, edgeSieve_mem_Cls]
        rintro ⟨-, h | h⟩
        · rw [Nat.add_mod_mod, Nat.add_sub_of_le hQq] at h
          have h4 := (Nat.prime_dvd_prime_iff_eq hlp hqp).mp (Nat.dvd_of_mod_eq_zero h)
          omega
        · have e1 : (q - Q) % l ≡ q - Q [MOD l] := Nat.mod_modEq _ _
          have e2 : a * (Q + (q - Q) % l) ≡ a * (Q + (q - Q)) [MOD l] :=
            (e1.add_left Q).mul_left a
          rw [Nat.add_sub_of_le hQq] at e2
          have e3 : a * q ≡ N [MOD l] := e2.symm.trans h
          have haq : a * q ≤ N := by
            have := hNp.pos
            omega
          have h4 := (Nat.prime_dvd_prime_iff_eq hlp hNp).mp ((Nat.modEq_iff_dvd' haq).mp e3)
          omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm0, hmn⟩, hav⟩)
    · intro q₁ hq₁ q₂ hq₂ heq
      have hQ₁ := (hW q₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).1).1.1
      have hQ₂ := (hW q₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).1).1.1
      have heq' : ((q₁ - Q : ℕ) : ℤ) = ((q₂ - Q : ℕ) : ℤ) := heq
      omega
  have e1 := Finset.card_le_card hsub
  have e2 := Finset.card_union_le
    (W.filter (fun q => q ≤ Z) ∪ W.filter (fun q => N - a * q ≤ Z))
    (W.filter (fun q => Z < q ∧ Z < N - a * q))
  have e3 := Finset.card_union_le (W.filter (fun q => q ≤ Z))
    (W.filter (fun q => N - a * q ≤ Z))
  omega

/-! ### The local densities -/

theorem edgeSieve_real_half (r : ℝ) (hr : 1 ≤ r) :
    1 - r / 2 ≤ (1 - 1 / (2 : ℝ)) ^ 2 * 2 := by
  have h : (1 - 1 / (2 : ℝ)) ^ 2 * 2 = 1 / 2 := by norm_num
  rw [h]
  linarith

theorem edgeSieve_real_one (x r : ℝ) (hx : 3 ≤ x) (hr : 1 ≤ r) :
    1 - r / x ≤ (1 - 1 / x) ^ 2 * ((x - 1) / (x - 2)) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x - 2 := by linarith
  have hx0' : x ≠ 0 := hx0.ne'
  have hx2' : x - 2 ≠ 0 := hx2.ne'
  have h1 : 1 - r / x ≤ 1 - 1 / x := by
    have h : 1 / x ≤ r / x := div_le_div_of_nonneg_right hr hx0.le
    linarith
  have h2 : (1 - 1 / x) ^ 2 * ((x - 1) / (x - 2)) - (1 - 1 / x) =
      (1 - 1 / x) / (x * (x - 2)) := by
    field_simp
    ring
  have h3 : 0 ≤ (1 - 1 / x) / (x * (x - 2)) := by
    apply div_nonneg
    · have h : 1 / x ≤ 1 := by
        rw [div_le_one hx0]
        linarith
      linarith
    · exact (mul_pos hx0 hx2).le
  linarith

theorem edgeSieve_real_two (x r : ℝ) (hx : 0 < x) (hr : 2 ≤ r) :
    1 - r / x ≤ (1 - 1 / x) ^ 2 := by
  have h1 : 2 / x ≤ r / x := div_le_div_of_nonneg_right hr hx.le
  have h2 : (1 - 1 / x) ^ 2 = 1 - 2 / x + (1 / x) ^ 2 := by ring
  have h3 : 0 ≤ (1 / x) ^ 2 := sq_nonneg _
  linarith

theorem edgeSieve_ratio_ge_one (p : ℕ) (hp : 3 ≤ p) :
    (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have h : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The local correction factor at the prime `l`. -/
noncomputable def edgeSieve_f (N a l : ℕ) : ℝ :=
  (if l = 2 then (2 : ℝ) else 1) *
    ((if l ∣ a then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) *
      (if l ∣ N then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1))

theorem edgeSieve_f_two (N a : ℕ) (h2a : ¬ 2 ∣ a) : edgeSieve_f N a 2 = 2 := by
  unfold edgeSieve_f
  rw [ite_eq_left rfl, ite_eq_right h2a]
  simp

theorem edgeSieve_f_of_dvd_a (N a l : ℕ) (h2 : l ≠ 2) (hla : l ∣ a) (hlN : ¬ l ∣ N) :
    edgeSieve_f N a l = ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
  unfold edgeSieve_f
  rw [ite_eq_right h2, ite_eq_left hla, ite_eq_right hlN, one_mul, mul_one]

theorem edgeSieve_f_of_dvd_N (N a l : ℕ) (h2 : 2 < l) (hla : ¬ l ∣ a) (hlN : l ∣ N) :
    edgeSieve_f N a l = ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
  have h2' : ¬ l = 2 := by omega
  unfold edgeSieve_f
  rw [ite_eq_right h2', ite_eq_right hla, ite_eq_left hlN, ite_eq_left h2, one_mul, one_mul]

theorem edgeSieve_f_of_not_dvd (N a l : ℕ) (h2 : l ≠ 2) (hla : ¬ l ∣ a) (hlN : ¬ l ∣ N) :
    edgeSieve_f N a l = 1 := by
  unfold edgeSieve_f
  rw [ite_eq_right h2, ite_eq_right hla, ite_eq_right hlN, one_mul, one_mul]

/-- The local density at a prime is nonnegative. -/
theorem edgeSieve_local_nonneg (N a Q l : ℕ) (hl : l.Prime) (hcop : Nat.Coprime a N) :
    0 ≤ 1 - ((edgeSieve_Cls N a Q l).card : ℝ) / (l : ℝ) := by
  have h2 : ((edgeSieve_Cls N a Q l).card : ℝ) ≤ 2 := by
    exact_mod_cast edgeSieve_card_le_two N a Q l hl hcop
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.two_le
  have h : ((edgeSieve_Cls N a Q l).card : ℝ) / (l : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

/-- The local density at a prime against the square of `1 - 1 / l`. -/
theorem edgeSieve_local_le (N a Q l : ℕ) (hN : Even N) (hcop : Nat.Coprime a N)
    (hl : l.Prime) :
    1 - ((edgeSieve_Cls N a Q l).card : ℝ) / (l : ℝ) ≤
      (1 - 1 / (l : ℝ)) ^ 2 * edgeSieve_f N a l := by
  have hr1 : (1 : ℝ) ≤ ((edgeSieve_Cls N a Q l).card : ℝ) := by
    exact_mod_cast edgeSieve_one_le_card N a Q l hl.pos
  by_cases h2 : l = 2
  · subst h2
    have h2a : ¬ 2 ∣ a := fun h =>
      Nat.not_coprime_of_dvd_of_dvd (by norm_num) h hN.two_dvd hcop
    have e : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [edgeSieve_f_two N a h2a, e]
    exact edgeSieve_real_half _ hr1
  · have h3 : 3 ≤ l := by
      have := hl.two_le
      omega
    have hx : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h3
    by_cases hla : l ∣ a
    · have hlN : ¬ l ∣ N := fun h => hl.ne_one (Nat.eq_one_of_dvd_coprimes hcop hla h)
      rw [edgeSieve_f_of_dvd_a N a l h2 hla hlN]
      exact edgeSieve_real_one _ _ hx hr1
    · by_cases hlN : l ∣ N
      · rw [edgeSieve_f_of_dvd_N N a l (by omega) hla hlN]
        exact edgeSieve_real_one _ _ hx hr1
      · rw [edgeSieve_f_of_not_dvd N a l h2 hla hlN, mul_one]
        have hr2 : (2 : ℝ) ≤ ((edgeSieve_Cls N a Q l).card : ℝ) := by
          exact_mod_cast edgeSieve_two_le_card N a Q l hl hla hlN
        exact edgeSieve_real_two _ _ (by linarith) hr2

theorem edgeSieve_prodA_nonneg {N a : ℕ} (hN : Even N) (hcop : Nat.Coprime a N) :
    0 ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
  Finset.prod_nonneg (fun p hp => le_trans zero_le_one (edgeSieve_ratio_ge_one p
    (edgeSieve_three_le_of_dvd hN hcop (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))))

theorem edgeSieve_ite_ge_one (p : ℕ) :
    (1 : ℝ) ≤ (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  by_cases h : 2 < p
  · rw [ite_eq_left h]
    exact edgeSieve_ratio_ge_one p (by omega)
  · rw [ite_eq_right h]

theorem edgeSieve_prodN_nonneg (N : ℕ) :
    0 ≤ ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) :=
  Finset.prod_nonneg (fun p _ => le_trans zero_le_one (edgeSieve_ite_ge_one p))

/-- The product of the local correction factors. -/
theorem edgeSieve_prod_f_le (N a Z : ℕ) (hN : Even N) (hN0 : N ≠ 0) (ha : 1 ≤ a)
    (hcop : Nat.Coprime a N) :
    ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, edgeSieve_f N a l ≤
      2 * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have hga : ∀ l : ℕ, l.Prime →
      (1 : ℝ) ≤ (if l ∣ a then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) := by
    intro l hl
    by_cases h : l ∣ a
    · rw [ite_eq_left h]
      exact edgeSieve_ratio_ge_one l (edgeSieve_three_le_of_dvd hN hcop hl h)
    · rw [ite_eq_right h]
  have hgN : ∀ l : ℕ, (1 : ℝ) ≤
      (if l ∣ N then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1) := by
    intro l
    by_cases h : l ∣ N
    · rw [ite_eq_left h]
      exact edgeSieve_ite_ge_one l
    · rw [ite_eq_right h]
  have h1 : ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (if l = 2 then (2 : ℝ) else 1) ≤ 2 := by
    rw [Finset.prod_ite_eq']
    by_cases h : 2 ∈ (Finset.range (Z + 1)).filter Nat.Prime
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      norm_num
  have h2 : ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
      (if l ∣ a then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) ≤
      ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [← Finset.prod_filter]
    refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hlP, hla⟩ := Finset.mem_filter.mp hl
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hlP).2, hla, by omega⟩
    · intro l hl
      obtain ⟨hlP, hla⟩ := Finset.mem_filter.mp hl
      exact le_trans zero_le_one (edgeSieve_ratio_ge_one l
        (edgeSieve_three_le_of_dvd hN hcop (Finset.mem_filter.mp hlP).2 hla))
    · intro p hp _
      exact edgeSieve_ratio_ge_one p (edgeSieve_three_le_of_dvd hN hcop
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have h3 : ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
      (if l ∣ N then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1) ≤
      ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    rw [← Finset.prod_filter]
    refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hlP, hlN⟩ := Finset.mem_filter.mp hl
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hlP).2, hlN, hN0⟩
    · intro l _
      exact le_trans zero_le_one (edgeSieve_ite_ge_one l)
    · intro p _ _
      exact edgeSieve_ite_ge_one p
  have n2 : 0 ≤ ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
      (if l ∣ a then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) :=
    Finset.prod_nonneg (fun l hl => le_trans zero_le_one (hga l (Finset.mem_filter.mp hl).2))
  have n3 : 0 ≤ ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
      (if l ∣ N then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1) :=
    Finset.prod_nonneg (fun l _ => le_trans zero_le_one (hgN l))
  have na := edgeSieve_prodA_nonneg hN hcop
  unfold edgeSieve_f
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  calc (∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (if l = 2 then (2 : ℝ) else 1)) *
        ((∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
            (if l ∣ a then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1)) *
          ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
            (if l ∣ N then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1))
      ≤ 2 * ((∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) :=
        mul_le_mul h1 (mul_le_mul h2 h3 n3 na) (mul_nonneg n2 n3) (by norm_num)
    _ = 2 * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
        ring

/-- The sieve density is nonnegative. -/
theorem edgeSieve_V_nonneg (N a Q Z : ℕ) (hcop : Nat.Coprime a N) :
    0 ≤ ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
        (1 - ((edgeSieve_Cls N a Q l).card : ℝ) / (l : ℝ)) :=
  Finset.prod_nonneg (fun l hl =>
    edgeSieve_local_nonneg N a Q l (Finset.mem_filter.mp hl).2 hcop)

/-- The sieve density against the square of the product of `1 - 1 / l`. -/
theorem edgeSieve_V_le (N a Q Z : ℕ) (hN : Even N) (hN0 : N ≠ 0) (ha : 1 ≤ a)
    (hcop : Nat.Coprime a N) :
    ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
        (1 - ((edgeSieve_Cls N a Q l).card : ℝ) / (l : ℝ)) ≤
      (∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ))) ^ 2 *
        (2 * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) := by
  have hstep : ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
        (1 - ((edgeSieve_Cls N a Q l).card : ℝ) / (l : ℝ)) ≤
      ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
        ((1 - 1 / (l : ℝ)) ^ 2 * edgeSieve_f N a l) := by
    refine Finset.prod_le_prod₀ (fun l hl => ?_) (fun l hl => ?_)
    · exact edgeSieve_local_nonneg N a Q l (Finset.mem_filter.mp hl).2 hcop
    · exact edgeSieve_local_le N a Q l hN hcop (Finset.mem_filter.mp hl).2
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left (edgeSieve_prod_f_le N a Z hN hN0 ha hcop)
    (sq_nonneg _))

/-! ### The Euler product -/

/-- The completely multiplicative function `n ↦ 1 / n`. -/
noncomputable def edgeSieve_invHom : ℕ →* ℝ where
  toFun n := ((n : ℝ))⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

theorem edgeSieve_invHom_apply (n : ℕ) : edgeSieve_invHom n = ((n : ℝ))⁻¹ := rfl

/-- The harmonic sum up to `Z` is at most the Euler product over the primes up to `Z`. -/
theorem edgeSieve_harmonic_le (Z : ℕ) :
    ∑ m ∈ Finset.Icc 1 Z, ((m : ℝ))⁻¹ ≤
      ∏ p ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹ := by
  have hnorm : ∀ p : ℕ, p.Prime → ‖edgeSieve_invHom p‖ < 1 := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) ≤ ((p : ℝ))⁻¹ := by positivity
    rw [edgeSieve_invHom_apply, Real.norm_eq_abs, abs_of_nonneg hp0]
    exact inv_lt_one_of_one_lt₀ hp1
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := edgeSieve_invHom) (fun {p} hp => hnorm p hp) (Finset.range (Z + 1))).2
  have h' : HasSum ((Nat.factoredNumbers (Finset.range (Z + 1))).indicator
      (⇑edgeSieve_invHom))
      (∏ p ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - edgeSieve_invHom p)⁻¹) :=
    hasSum_subtype_iff_indicator.mp h
  have hnn : ∀ i : ℕ, 0 ≤ (Nat.factoredNumbers (Finset.range (Z + 1))).indicator
      (⇑edgeSieve_invHom) i := by
    intro i
    refine Set.indicator_nonneg (fun m _ => ?_) i
    rw [edgeSieve_invHom_apply]
    positivity
  have h2 := sum_le_hasSum (Finset.Icc 1 Z) (fun i _ => hnn i) h'
  have h3 : ∑ m ∈ Finset.Icc 1 Z, (Nat.factoredNumbers (Finset.range (Z + 1))).indicator
      (⇑edgeSieve_invHom) m = ∑ m ∈ Finset.Icc 1 Z, ((m : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' := Finset.mem_Icc.mp hm
    have hmem : m ∈ Nat.factoredNumbers (Finset.range (Z + 1)) := by
      rw [Nat.mem_factoredNumbers']
      intro p _ hpm
      have hpm' := Nat.le_of_dvd (by omega) hpm
      exact Finset.mem_range.mpr (by omega)
    rw [Set.indicator_of_mem hmem, edgeSieve_invHom_apply]
  rw [h3] at h2
  exact h2

theorem edgeSieve_inv_le {E x : ℝ} (hE : 0 < E) (hx : 0 < x) (h : x ≤ E⁻¹) : E ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  calc E * x ≤ E * E⁻¹ := mul_le_mul_of_nonneg_left h hE.le
    _ = 1 := mul_inv_cancel₀ hE.ne'

theorem edgeSieve_E_pos (Z : ℕ) :
    0 < ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)) := by
  refine Finset.prod_pos (fun l hl => ?_)
  have hlp : l.Prime := (Finset.mem_filter.mp hl).2
  have h2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlp.two_le
  have h : 1 / (l : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

/-- The product of `1 - 1 / l` over the primes up to `z` is at most `1 / log z`. -/
theorem edgeSieve_euler (z : ℝ) (hz : 1 < z) :
    ∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)) ≤
      1 / Real.log z := by
  have hlog : 0 < Real.log z := Real.log_pos hz
  have h1 : Real.log z ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor z), ((m : ℝ))⁻¹ := by
    have h := log_le_harmonic_floor z (by linarith)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact h
  have h2 := edgeSieve_harmonic_le (Nat.floor z)
  have h3 : (∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)))⁻¹ =
      ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [one_div]
  rw [← h3] at h2
  exact edgeSieve_inv_le (edgeSieve_E_pos _) hlog (h1.trans h2)

/-! ### Large `N` -/

theorem edgeSieve_rpow_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 24) :
    x ^ e = (x ^ ((1 : ℝ) / 24)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, he]
  congr 1
  ring

theorem edgeSieve_two_le_rpow (N : ℕ) (hN : 256 ≤ N) :
    (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
  have h1 : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2 : (256 : ℝ) ^ ((1 : ℝ) / 8) = 2 := by
    have h : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have h8 : ((8 : ℕ) : ℝ) * ((1 : ℝ) / 8) = 1 := by norm_num
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), h8, Real.rpow_one]
  calc (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) := h2.symm
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)

/-- The error terms are below `N ^ (1 / 3)` for large `N`. -/
theorem edgeSieve_large (C : ℝ) (hC : 0 ≤ C) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    C * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.log ((N : ℝ) ^ ((1 : ℝ) / 4))) +
      2 * ((N : ℝ) ^ ((1 : ℝ) / 8) + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
  refine ⟨Nat.ceil ((6 * C + 4) ^ 24), fun N hN => ?_⟩
  have hNr : (6 * C + 4) ^ 24 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (N : ℝ) ^ ((1 : ℝ) / 24) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact Real.rpow_nonneg hN0 _
  have hw24 : w ^ 24 = (N : ℝ) := by
    rw [hw, ← edgeSieve_rpow_eq (N : ℝ) hN0 24 1 (by norm_num), Real.rpow_one]
  have hwC : 6 * C + 4 ≤ w := by
    have h : (6 * C + 4) ^ 24 ≤ w ^ 24 := by
      rw [hw24]
      exact hNr
    exact (pow_le_pow_iff_left₀ (by linarith) hw0 (by norm_num)).mp h
  have hw4 : 4 ≤ w := by linarith
  have hlogw : Real.log w ≤ w := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < w)
    linarith
  rw [edgeSieve_rpow_eq (N : ℝ) hN0 6 ((1 : ℝ) / 4) (by norm_num),
    edgeSieve_rpow_eq (N : ℝ) hN0 3 ((1 : ℝ) / 8) (by norm_num),
    edgeSieve_rpow_eq (N : ℝ) hN0 8 ((1 : ℝ) / 3) (by norm_num), ← hw, Real.log_pow]
  have h7 : 0 ≤ w ^ 7 := pow_nonneg hw0 7
  have h6 : 0 ≤ w ^ 6 := pow_nonneg hw0 6
  have e1 : C * (w ^ 6 * (((6 : ℕ) : ℝ) * Real.log w)) ≤ 6 * C * w ^ 7 := by
    have h : w ^ 6 * (((6 : ℕ) : ℝ) * Real.log w) ≤ w ^ 6 * (6 * w) := by
      refine mul_le_mul_of_nonneg_left ?_ h6
      have e6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
      rw [e6]
      linarith
    calc C * (w ^ 6 * (((6 : ℕ) : ℝ) * Real.log w)) ≤ C * (w ^ 6 * (6 * w)) :=
          mul_le_mul_of_nonneg_left h hC
      _ = 6 * C * w ^ 7 := by ring
  have e2 : w ^ 3 ≤ w ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e3 : 1 ≤ w ^ 7 := one_le_pow₀ (by linarith)
  have e4 : (6 * C + 4) * w ^ 7 ≤ w * w ^ 7 := mul_le_mul_of_nonneg_right hwC h7
  have e5 : w * w ^ 7 = w ^ 8 := by ring
  linarith

/-! ### Assembly -/

/-- The arithmetic of the final estimate. -/
theorem edgeSieve_assemble {C C₂ L ρa ρN n V S W z0 y s E T Zf : ℝ}
    (hC : 0 < C) (hC₂ : 0 < C₂) (hρa : 0 ≤ ρa) (hρN : 0 ≤ ρN) (hn : 0 ≤ n)
    (hV0 : 0 ≤ V) (hs : 0 ≤ s) (hE0 : 0 ≤ E) (hE : E ≤ 8 / L)
    (hV : V ≤ E ^ 2 * (2 * ρa * ρN))
    (hsieve : |S - n * V| ≤ C * (n * V * Real.exp (-s) + y * Real.log y))
    (hW : W ≤ S + 2 * (Zf + 1)) (hZ : Zf ≤ z0)
    (hT : C * (y * Real.log y) + 2 * (z0 + 1) ≤ T) :
    W ≤ 64 * (1 + C) / C₂ * ρa * (2 * C₂ * ρN) * n / L ^ 2 + T := by
  have hE2 : E ^ 2 ≤ 64 / L ^ 2 := by
    calc E ^ 2 ≤ (8 / L) ^ 2 := pow_le_pow_left₀ hE0 hE 2
      _ = 64 / L ^ 2 := by
        rw [div_pow]
        norm_num
  have hρ : 0 ≤ 2 * ρa * ρN := mul_nonneg (mul_nonneg (by norm_num) hρa) hρN
  have hVle : V ≤ 64 / L ^ 2 * (2 * ρa * ρN) :=
    hV.trans (mul_le_mul_of_nonneg_right hE2 hρ)
  have hexp : Real.exp (-s) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hnV : 0 ≤ n * V := mul_nonneg hn hV0
  have h2 : n * V * Real.exp (-s) ≤ n * V := by
    calc n * V * Real.exp (-s) ≤ n * V * 1 := mul_le_mul_of_nonneg_left hexp hnV
      _ = n * V := mul_one _
  have h3 : C * (n * V * Real.exp (-s) + y * Real.log y) ≤ C * (n * V + y * Real.log y) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  have h1 := (abs_le.mp hsieve).2
  have hmain : (1 + C) * (n * V) ≤ (1 + C) * (n * (64 / L ^ 2 * (2 * ρa * ρN))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVle hn) (by linarith)
  have hkey : 64 * (1 + C) / C₂ * ρa * (2 * C₂ * ρN) * n / L ^ 2 =
      (1 + C) * (n * (64 / L ^ 2 * (2 * ρa * ρN))) := by
    have h : 64 * (1 + C) / C₂ * C₂ = 64 * (1 + C) := div_mul_cancel₀ _ hC₂.ne'
    calc 64 * (1 + C) / C₂ * ρa * (2 * C₂ * ρN) * n / L ^ 2
        = (64 * (1 + C) / C₂ * C₂) * (ρa * (2 * ρN) * n / L ^ 2) := by ring
      _ = (1 + C) * (n * (64 / L ^ 2 * (2 * ρa * ρN))) := by
        rw [h]
        ring
  rw [hkey]
  linarith

theorem edge_sieve : ∃ CS : ℝ, 0 < CS ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ a Q n : ℕ,
    1 ≤ a → Nat.Coprime a N → 1 ≤ n →
    (((Finset.Ico Q (Q + n)).filter (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) ≤
      CS * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * SN N * (n : ℝ) /
          (Real.log (N : ℝ)) ^ 2 + (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, hC, hS⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  obtain ⟨N₁, hN₁⟩ := edgeSieve_large C hC.le
  have hC₂ := twin_const_pos
  refine ⟨64 * (1 + C) /
      (∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)),
    div_pos (mul_pos (by norm_num) (by linarith)) hC₂, max N₁ 256, ?_⟩
  intro N hN hNeven a Q n ha hcop hn
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN256 : 256 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN256
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : N ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℝ, z0 = (N : ℝ) ^ ((1 : ℝ) / 8) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (N : ℝ) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have hz2 : 2 ≤ z0 := by
    rw [hz0]
    exact edgeSieve_two_le_rpow N hN256
  have hzy : z0 < y := by
    rw [hz0, hy]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  have hlogz : Real.log z0 = Real.log (N : ℝ) / 8 := by
    rw [hz0, Real.log_rpow hN0]
    ring
  have hT : C * (y * Real.log y) + 2 * (z0 + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hy, hz0]
    exact hN₁ N hNN₁
  have hs : 0 ≤ Real.log y / Real.log z0 :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  have hsieve := hS z0 y (fun l => (edgeSieve_Cls N a Q l).card) (edgeSieve_Cls N a Q)
    (Finset.Ico (0 : ℤ) (n : ℤ)) (n : ℝ) hz2 hzy hnpos
    (fun l hl _ => ⟨rfl, edgeSieve_card_le_min N a Q l hNeven hl hcop,
      fun c hc => (edgeSieve_mem_Cls.mp hc).1⟩)
    (fun d hd _ _ => edgeSieve_ico_sieve_level n d hd (edgeSieve_Cls N a Q)
      (fun l => (edgeSieve_Cls N a Q l).card)
      (fun p _ => ⟨rfl, fun c hc => (edgeSieve_mem_Cls.mp hc).1⟩))
  dsimp only at hsieve
  have hE := edgeSieve_euler z0 (by linarith)
  rw [hlogz, one_div_div] at hE
  have hW : (((Finset.Ico Q (Q + n)).filter (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) ≤
      (((Finset.Ico (0 : ℤ) (n : ℤ)).filter (fun m =>
        ∀ l ∈ (Finset.range (Nat.floor z0 + 1)).filter Nat.Prime,
          Int.toNat (m % (l : ℤ)) ∉ edgeSieve_Cls N a Q l)).card : ℝ) +
        2 * ((Nat.floor z0 : ℝ) + 1) := by
    have h := edgeSieve_count_aux N a Q n (Nat.floor z0) ha
      ((Finset.Ico Q (Q + n)).filter (fun q => q.Prime ∧ (N - a * q).Prime))
      (fun q hq => by
        rw [Finset.mem_filter, Finset.mem_Ico] at hq
        exact hq)
    exact_mod_cast h
  unfold SN
  exact edgeSieve_assemble hC hC₂ (edgeSieve_prodA_nonneg hNeven hcop)
    (edgeSieve_prodN_nonneg N) hnpos.le (edgeSieve_V_nonneg N a Q _ hcop) hs
    (edgeSieve_E_pos _).le hE (edgeSieve_V_le N a Q _ hNeven hNne ha hcop) hsieve hW
    (Nat.floor_le (by linarith)) hT

end KcThm12
