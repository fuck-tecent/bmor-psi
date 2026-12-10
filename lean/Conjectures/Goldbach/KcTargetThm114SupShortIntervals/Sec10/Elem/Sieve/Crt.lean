import Mathlib

/-! Block (d), KTd: level of distribution for an interval of integers, for sieving by
residue classes.  Copied verbatim (lemmas `crt_residue_card`, `card_range_mod_err`,
`ico_sieve_level`) from Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.AtypicalPrimes
(goldbach-proofs, origin/main). -/

namespace KcSec10.SieveCrt

open Finset
open scoped BigOperators Classical

/-- CRT residue count modulo a squarefree integer `d`. -/
lemma crt_residue_card (d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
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
lemma card_range_mod_err (N d r : ℕ) (hd : 0 < d) (hr : r < d) :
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
lemma ico_sieve_level (N d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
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
  have hRcard : R_d.card = ∏ p ∈ d.primeFactors, ρ p := crt_residue_card d hd Cls ρ hCls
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
        Finset.sum_le_sum fun r hr => card_range_mod_err N d r hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = (R_d.card : ℝ) := by simp
    _ = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := hRcard_R


end KcSec10.SieveCrt
