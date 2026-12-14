import Mathlib
import Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB
import Conjectures.Goldbach.KcOmegaFundamentalSieve
-- Interval CRT lemmas from Conjectures.Goldbach.KcTargetThm12Asymptotic.EdgeSieve, lines 14–249.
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
end KcThm12
open Finset Real Filter
namespace Band
noncomputable def V (a z : ℕ) := ∏ p ∈ (Ioc a z).filter Nat.Prime, (1 - (1:ℝ)/p)
set_option maxHeartbeats 1000000 in
lemma sieve : ∃ C : ℝ, 0 < C ∧ ∀ a z N : ℕ, 2 ≤ z → 0 < N →
    (((Icc 1 N).filter (fun n => ∀ p ∈ (Ioc a z).filter Nat.Prime, ¬ p ∣ n)).card : ℝ)
    ≤ (N+1:ℝ) * V a z * (1+C) + C * ((z:ℝ)^2 * log ((z:ℝ)^2)) := by
  classical
  obtain ⟨C,hC,H⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  refine ⟨C,hC,?_⟩
  intro a z N hz hN
  let A : ℕ → Finset ℕ := fun p => if a < p then {0} else ∅
  let r := fun p => (A p).card
  have ha (p : ℕ) (hp : p.Prime) : (A p).card = r p ∧ r p ≤ min 2 (p-1) ∧ ∀ c ∈ A p, c < p := by
    have := hp.two_le
    by_cases h : a < p <;> simp [r,A,h] <;> omega
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hs := H z ((z:ℝ)^2) r A (Ico 0 ((N+1:ℕ):ℤ)) ((N+1:ℕ):ℝ) hz'
    (by nlinarith) (by positivity) (fun p hp _ => ha p hp)
    (fun d hd _ _ => KcThm12.edgeSieve_ico_sieve_level (N+1) d hd A r fun p hp =>
      ⟨rfl,(ha p (Nat.prime_of_mem_primeFactors hp)).2.2⟩)
  dsimp only at hs
  rw [Nat.floor_natCast, Nat.cast_add, Nat.cast_one] at hs
  have hv : (∏ p ∈ (range (z+1)).filter Nat.Prime, (1 - (r p:ℝ)/p)) = V a z := by
    unfold V
    symm
    refine prod_subset_one_on_sdiff ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_Ioc, mem_range] at hp ⊢
      exact ⟨by omega,hp.2⟩
    · intro p hp
      have hh := Finset.mem_sdiff.mp hp
      simp only [mem_filter,mem_range,mem_Ioc] at hh
      have : ¬a < p := fun h => hh.2 ⟨⟨h,by omega⟩,hh.1.2⟩
      simp [r,A,this]
    · intro p hp
      simp [r,A,(mem_Ioc.mp (mem_filter.mp hp).1).1]
  rw [hv] at hs
  have hv0 : 0 ≤ V a z := prod_nonneg fun p hp => sub_nonneg.mpr
    (div_le_self (by norm_num) (by exact_mod_cast (mem_filter.mp hp).2.one_le))
  have he : exp (-(log ((z:ℝ)^2) / log z)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (log_nonneg (by nlinarith)) (log_nonneg (by linarith))))
  apply le_trans _ (show _ ≤ _ from (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hs)).trans ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun n : ℕ => (n:ℤ))
    · intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      dsimp only
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      have h3 := mem_range.mp h1
      by_cases h4 : a < p
      · have hh := hp p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h4,by omega⟩,h2⟩)
        simpa only [A,if_pos h4,mem_singleton,← Int.natCast_emod,Int.toNat_natCast,Nat.dvd_iff_mod_eq_zero] using hh
      · simp [A,h4]
    · exact fun _ _ _ _ h => by simpa using h
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ C * ((N:ℝ)+1) * V a z by positivity)]
end Band
open Real Finset Filter
namespace Band
set_option maxHeartbeats 1000000 in
lemma density : ∃ B : ℕ, ∀ Y : ℕ, B ≤ Y → V (Y^200) (2^(Y^8)) * (Y:ℝ)^7 ≤ 1600 := by
  have h := Mertens.E₃.bound''
  unfold Asymptotics.IsEquivalent at h
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h.def (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨B,hB⟩ := exists_nat_gt b
  refine ⟨max B 200, ?_⟩
  intro Y hY
  have hy : 200 ≤ Y := by omega
  have yr : (200:ℝ) ≤ Y := by exact_mod_cast hy
  have y1 : 1 ≤ Y := by omega
  let a := Y^200
  let z := 2^(Y^8)
  have ya : Y ≤ a := Nat.le_self_pow (by decide) _
  have az : a ≤ z := calc
    _ ≤ (2^Y)^200 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2^(Y*200) := (pow_mul _ _ _).symm
    _ ≤ z := Nat.pow_le_pow_right (by decide) (calc
      Y*200 ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hy
      _ ≤ Y^8 := Nat.pow_le_pow_right y1 (by decide))
  let c := exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := exp_pos _
  have est (n : ℕ) (hn : Y ≤ n) :
      c / 2 ≤ V 0 n * log n ∧ V 0 n * log n ≤ 2*c := by
    have hn' : (Y:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < log n := log_pos (by linarith)
    have hh := hb n (hB.le.trans (by exact_mod_cast (show B ≤ n by omega)))
    simp only [Pi.sub_apply,Nat.floor_natCast,Real.norm_eq_abs] at hh
    change |V 0 n - c / log n| ≤ 1/2 * |c / log n| at hh
    rw [abs_of_pos (div_pos hc hl),abs_le] at hh
    field_simp at hh
    constructor <;> nlinarith
  have e := (est a ya).1
  have f := (est z (ya.trans az)).2
  have eq : V 0 z = V 0 a * V a z := by
    unfold V
    rw [← prod_union, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) az]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ioc_disjoint_Ioc.mpr (by omega))
  rw [eq] at f
  have ha : log (a:ℝ) ≤ 200 * Y := by
    unfold a
    rw [Nat.cast_pow,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show 0 < (Y:ℝ) by linarith)]
  have hz : (Y:ℝ)^8 / 2 ≤ log (z:ℝ) := by
    unfold z
    rw [Nat.cast_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]) (show 0 ≤ (Y:ℝ)^8 by positivity)]
  have vp (m n : ℕ) : 0 ≤ V m n := prod_nonneg fun p hp => sub_nonneg.mpr
    (div_le_self (by norm_num) (by exact_mod_cast (mem_filter.mp hp).2.one_le))
  have q := mul_le_mul_of_nonneg_left ha (vp 0 a)
  have r := mul_le_mul_of_nonneg_left hz (mul_nonneg (vp 0 a) (vp a z))
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [mul_le_mul_of_nonneg_right (e.trans q) (mul_nonneg (vp a z) (show 0 ≤ (Y:ℝ)^7 by positivity)), r.trans f]
end Band
open Band
set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.U2BandSieve : (by
  classical
  exact
    ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ X Y : ℕ, Y₀ ≤ Y → 2^(Y^100 : ℕ) ≤ X →
    let P := (Finset.Ioc (Y^200) (2^(Y^8 : ℕ))).filter Nat.Prime
    ((Finset.Icc 1 (3*X)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card * Y^3 ≤ X) := by

  classical
  obtain ⟨B,hB⟩ := density
  obtain ⟨C,hC,H⟩ := sieve
  obtain ⟨D,hD⟩ := exists_nat_gt (12800*(1+C))
  refine ⟨max 10 (max B D),by omega,?_⟩
  intro X Y hY hX
  dsimp only
  let z : ℕ := 2^(Y^8)
  have y : 10 ≤ Y := by omega
  have y1 : 1 ≤ Y := by omega
  have yz : Y ≤ z := (Nat.le_self_pow (by decide : 8 ≠ 0) Y).trans Nat.lt_two_pow_self.le
  have zx : z^8 ≤ X := by
    unfold z
    rw [← pow_mul]
    apply le_trans _ hX
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ Y^8 * Y := Nat.mul_le_mul_left _ (by omega)
      _ = Y^9 := (pow_succ _ _).symm
      _ ≤ Y^100 := Nat.pow_le_pow_right y1 (by decide)
  have x : 1 ≤ X := le_trans (one_le_pow₀ (show 1 ≤ z by omega)) zx
  have xr : (1:ℝ) ≤ X := by exact_mod_cast x
  have yr : (10:ℝ) ≤ Y := by exact_mod_cast y
  have zr : (Y:ℝ) ≤ z := by exact_mod_cast yz
  have big : 12800*(1+C) ≤ (Y:ℝ) := hD.le.trans (by exact_mod_cast (show D ≤ Y by omega))
  have v := hB Y (by omega)
  let w := V (Y^200) z
  change w * (Y:ℝ)^7 ≤ 1600 at v
  have hw : 0 ≤ w := prod_nonneg fun p hp => sub_nonneg.mpr
    (div_le_self (by norm_num) (by exact_mod_cast (mem_filter.mp hp).2.one_le))
  have hmain : ((3:ℝ)*X+1)*w*(1+C)*(Y:ℝ)^3 ≤ X/2 := by
    have h4 : 12800*(1+C) ≤ (Y:ℝ)^4 :=
      big.trans (le_self_pow₀ (by linarith) (by decide))
    apply le_of_mul_le_mul_right _ (show 0 < (Y:ℝ)^4 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ (3*(X:ℝ)+1)*(1+C) by positivity),
      mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) X),
      mul_le_mul_of_nonneg_right xr (show 0 ≤ 1+C by positivity)]
  have herr : C * ((z:ℝ)^2 * log ((z:ℝ)^2)) * (Y:ℝ)^3 ≤ X/2 := by
    have hl : log ((z:ℝ)^2) ≤ (z:ℝ)^2 := by
      linarith [log_le_sub_one_of_pos (show 0 < (z:ℝ)^2 by positivity)]
    have t : (z:ℝ)^8 ≤ X := by exact_mod_cast zx
    have u := pow_le_pow_left₀ (Nat.cast_nonneg Y) zr 3
    nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ C*(z:ℝ)^2*(Y:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left u (show 0 ≤ C*(z:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_right (show 2*C ≤ (z:ℝ) by linarith) (show 0 ≤ (z:ℝ)^7 by positivity),t]
  have h := H (Y^200) z (3*X) (by omega) (by omega)
  push_cast at h
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (Y:ℝ)^3 by positivity)
  rw [add_mul] at hh
  have ans := hh.trans ((add_le_add hmain herr).trans (by linarith : (X:ℝ)/2 + X/2 ≤ X))
  exact_mod_cast ans
